module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.Space.Closure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.SPACETM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget

/-!
# PSPACE-Completeness of Succinct Graph Connectivity and st-Connectivity

This module formalizes undirected succinct graph connectivity (`SuccinctConn`) and undirected
succinct graph $st$-connectivity (`SuccinctSTConn`), where an undirected graph on $2^n$ vertices
$\{0, 1\}^n$ is given succinctly by a De Morgan Boolean circuit over
`Cslib.Circuits.Boolean.signature` with $2n$ inputs and $1$ output, and proves both problems
`PSPACEComplete` under polynomial-time many-one reductions.

## Main definitions

- `PaperLib.Computability.Complexity.SuccinctGraphInstance`,
  `PaperLib.Computability.Complexity.encSuccinctGraph`: succinct undirected graph instances and
  their canonical binary encoding.
- `PaperLib.Computability.Complexity.SuccinctSTGraphInstance`,
  `PaperLib.Computability.Complexity.encSuccinctSTGraph`: succinct $st$-connectivity instances and
  their canonical binary encoding.
- `PaperLib.Computability.Complexity.SuccinctGraphInstance.toSimpleGraph`: the undirected simple
  graph on `Fin g.numBits → Bool` encoded by a succinct graph instance.
- `PaperLib.Computability.Complexity.SuccinctConn`,
  `PaperLib.Computability.Complexity.SuccinctSTConn`: the succinct connectivity and
  $st$-connectivity decision problems.

## Main results

- `PaperLib.Computability.Complexity.SuccinctSTConn_mem_PSPACE`,
  `PaperLib.Computability.Complexity.SuccinctConn_mem_PSPACE`: membership in `PSPACE` via
  Savitch's midpoint reachability algorithm (`Cslib.Reachability.savitch`).
- `PaperLib.Computability.Complexity.SuccinctSTConn_pspaceHard`,
  `PaperLib.Computability.Complexity.SuccinctConn_pspaceHard`: `PSPACE`-hardness via polynomial-time
  reductions from `Cslib.Complexity.SPACETM` compiled uniformly into De Morgan circuits via
  `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`.
- `PaperLib.Computability.Complexity.SuccinctSTConn_pspaceComplete`,
  `PaperLib.Computability.Complexity.SuccinctConn_pspaceComplete`: `PSPACE`-completeness of both
  problems.

## References

- C. H. Papadimitriou and M. Yannakakis, "A note on succinct representations of graphs",
  *Information and Control* 71(3):181–185, 1986.
- J. L. Balcázar, A. Lozano, and J. Torán, "The complexity of algorithmic problems on succinct
  instances", in *Computer Science: Research and Applications*, Plenum Press, 1992, pp. 351–377.
-/

public section

namespace PaperLib.Computability.Complexity

open Cslib Cslib.Circuits Cslib.Complexity Cslib.Reachability
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### 1. Succinct Graph Instances and Decision Problems -/

/-- An instance of succinct undirected graph connectivity: a vertex bit-width `numBits` and a
De Morgan Boolean circuit `circuit` whose inputs encode pairs of vertex bit-strings. -/
@[ext]
structure SuccinctGraphInstance where
  /-- Number of bits per vertex label (`2 ^ numBits` vertices). -/
  numBits : ℕ
  /-- De Morgan Boolean circuit encoding the edge relation. -/
  circuit : Σ m, Circuit Boolean.signature m 1

/-- Canonical binary encoding of `SuccinctGraphInstance`: `numBits` in unary and `circuit` via
`Boolean.encCircuit 1`. -/
enc_structure encSuccinctGraph : SuccinctGraphInstance where
  numBits : encUnary,
  circuit : (Boolean.encCircuit 1)

attribute [fun_prop] encSuccinctGraph_numBits_polyTime
  encSuccinctGraph_circuit_polyTime
  encSuccinctGraph_mk_polyTime

/-- An instance of succinct undirected $st$-connectivity: a succinct graph together with source
and target vertex bit-strings. -/
@[ext]
structure SuccinctSTGraphInstance where
  /-- Underlying succinct graph. -/
  graph : SuccinctGraphInstance
  /-- Source vertex bit-string. -/
  src : List Bool
  /-- Target vertex bit-string. -/
  dst : List Bool

/-- Canonical binary encoding of `SuccinctSTGraphInstance`. -/
enc_structure encSuccinctSTGraph : SuccinctSTGraphInstance where
  graph : encSuccinctGraph,
  src : encBits,
  dst : encBits

attribute [fun_prop] encSuccinctSTGraph_graph_polyTime
  encSuccinctSTGraph_src_polyTime
  encSuccinctSTGraph_dst_polyTime
  encSuccinctSTGraph_mk_polyTime

namespace SuccinctGraphInstance

/-- Raw directed evaluation of the succinct circuit on `(u, v)`. -/
@[expose] def rawAdj (g : SuccinctGraphInstance) (u v : List Bool) : Bool :=
  g.circuit.2.eval Boolean.interpretation (BitString.ofList g.circuit.1 (u ++ v)) 0

/-- Symmetrized undirected edge predicate of `g`. -/
@[expose] def adj (g : SuccinctGraphInstance) (u v : List Bool) : Bool :=
  g.rawAdj u v || g.rawAdj v u

/-- Well-formedness: the circuit expects exactly `2 * g.numBits` input bits. -/
@[expose] def WellFormed (g : SuccinctGraphInstance) : Prop :=
  g.circuit.1 = 2 * g.numBits

instance (g : SuccinctGraphInstance) : Decidable g.WellFormed :=
  inferInstanceAs (Decidable (g.circuit.1 = 2 * g.numBits))

/-- The undirected simple graph on `Fin g.numBits → Bool` encoded by `g`. -/
@[expose] def toSimpleGraph (g : SuccinctGraphInstance) : SimpleGraph (Fin g.numBits → Bool) where
  Adj u v := u ≠ v ∧ g.adj (List.ofFn u) (List.ofFn v) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa [adj, Bool.or_comm] using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_symm (g : SuccinctGraphInstance) (u v : List Bool) : g.adj u v = g.adj v u := by
  simp [adj, Bool.or_comm]

theorem computableInPolyTime_adj :
    ComputableInPolyTime (fun p : SuccinctGraphInstance × List Bool × List Bool =>
      p.1.adj p.2.1 p.2.2) (encEdgeArgs encSuccinctGraph) encBool := by
  unfold adj rawAdj encEdgeArgs
  fun_prop

theorem computableInPolyTime_wellFormed :
    ComputableInPolyTime (fun g : SuccinctGraphInstance => decide g.WellFormed)
      encSuccinctGraph encBool := by
  have hc1 : ComputableInPolyTime (fun g : SuccinctGraphInstance => g.circuit.1)
      encSuccinctGraph encUnary :=
    (ComputableInPolyTime.fst encUnary Boolean.encCode).comp
      ((ComputableInPolyTime.of_eq
        (f := fun c : Σ n, Circuit Boolean.signature n 1 => (c.1, c.2.code))
        (encIn := Boolean.encCircuit 1)
        (encOut := encPair encUnary Boolean.encCode) fun _ => rfl).comp
          (encSuccinctGraph_circuit_polyTime .id'))
  have h2n : ComputableInPolyTime (fun g : SuccinctGraphInstance => 2 * g.numBits)
      encSuccinctGraph encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) (by fun_prop)
  exact ComputableInPolyTime.decide_eq' hc1 h2n

end SuccinctGraphInstance

namespace SuccinctSTGraphInstance

/-- Well-formedness: the graph is well-formed and both `src` and `dst` have length `numBits`. -/
@[expose] def WellFormed (a : SuccinctSTGraphInstance) : Prop :=
  a.graph.WellFormed ∧ a.src.length = a.graph.numBits ∧ a.dst.length = a.graph.numBits

instance (a : SuccinctSTGraphInstance) : Decidable a.WellFormed :=
  inferInstanceAs (Decidable
    (a.graph.WellFormed ∧ a.src.length = a.graph.numBits ∧ a.dst.length = a.graph.numBits))

end SuccinctSTGraphInstance

/-- **Undirected succinct graph $st$-connectivity (`SuccinctSTConn`)**: well-formed instances in
which `dst` is reachable from `src` in `a.graph.toSimpleGraph`. -/
@[expose] def SuccinctSTConn : Set SuccinctSTGraphInstance :=
  {a | a.WellFormed ∧
    a.graph.toSimpleGraph.Reachable
      (BitString.ofList a.graph.numBits a.src)
      (BitString.ofList a.graph.numBits a.dst)}

/-- **Undirected succinct graph connectivity (`SuccinctConn`)**: well-formed instances whose
encoded graph `g.toSimpleGraph` is connected. -/
@[expose] def SuccinctConn : Set SuccinctGraphInstance :=
  {g | g.WellFormed ∧ g.toSimpleGraph.Connected}

/-! ### 2. PSPACE Membership via Savitch's Algorithm -/

private theorem reachable_iff_relatesWithinSteps (g : SuccinctGraphInstance)
    (u v : Fin g.numBits → Bool) :
    g.toSimpleGraph.Reachable u v ↔
      Relation.RelatesWithinSteps
        (fun a b : List Bool => a.length = g.numBits ∧ b.length = g.numBits ∧ g.adj a b = true)
        (List.ofFn u) (List.ofFn v) (2 ^ g.numBits) := by
  set R : List Bool → List Bool → Prop :=
    fun a b => a.length = g.numBits ∧ b.length = g.numBits ∧ g.adj a b = true
  constructor
  · rintro ⟨w⟩
    let p := w.toPath
    have hlen : p.1.length < 2 ^ g.numBits := by
      have hcard : Fintype.card (Fin g.numBits → Bool) = 2 ^ g.numBits := by
        simp [Fintype.card_bool]
      have hlt : p.1.length < Fintype.card (Fin g.numBits → Bool) := by
        have hnodup : p.1.support.Nodup := p.2.support_nodup
        have hle := hnodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hle
        omega
      omega
    have hwalk : ∀ {a b : Fin g.numBits → Bool} (q : g.toSimpleGraph.Walk a b),
        Relation.RelatesWithinSteps R (List.ofFn a) (List.ofFn b) q.length := by
      intro a b q
      induction q with
      | nil => exact ⟨0, Nat.zero_le _, .refl _⟩
      | @cons a b c hadj q ih =>
          rw [SimpleGraph.Walk.length_cons]
          have h1 : R (List.ofFn a) (List.ofFn b) := ⟨by simp, by simp, hadj.2⟩
          obtain ⟨k, hk, hpow⟩ := ih
          exact ⟨k + 1, by omega, Nat.add_comm 1 k ▸ (Relation.RelatesInSteps.single h1).trans hpow⟩
    exact (hwalk p.1).mono hlen.le
  · intro ⟨k, _, hpow⟩
    have hrt : Relation.ReflTransGen R (List.ofFn u) (List.ofFn v) :=
      Relation.RelatesWithinSteps.reflTransGen ⟨k, le_rfl, hpow⟩
    have hstep : ∀ {a b : List Bool}, Relation.ReflTransGen R a b →
        a.length = g.numBits →
        g.toSimpleGraph.Reachable (BitString.ofList g.numBits a)
          (BitString.ofList g.numBits b) := by
      intro a b h ha
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c hprev hbc ih =>
          have hadj : g.toSimpleGraph.Reachable (BitString.ofList g.numBits b)
              (BitString.ofList g.numBits c) := by
            by_cases heq : BitString.ofList g.numBits b = BitString.ofList g.numBits c
            · rw [heq]
            · refine SimpleGraph.Adj.reachable ⟨heq, ?_⟩
              rw [BitString.ofFn_ofList hbc.1, BitString.ofFn_ofList hbc.2.1]
              exact hbc.2.2
          exact ih.trans hadj
    have h := hstep hrt (by simp)
    simpa [BitString.ofList_ofFn] using h

private theorem savitch_eq_true_iff_reachable (g : SuccinctGraphInstance)
    {u v : List Bool} (hu : u.length = g.numBits) (hv : v.length = g.numBits) :
    savitch g.adj g.numBits g.numBits u v = true ↔
      g.toSimpleGraph.Reachable (BitString.ofList g.numBits u)
        (BitString.ofList g.numBits v) := by
  rw [savitch_iff hu hv, reachable_iff_relatesWithinSteps,
    BitString.ofFn_ofList hu, BitString.ofFn_ofList hv]

/-- `SuccinctSTConn` is in `PSPACE` via Savitch's algorithm. -/
theorem SuccinctSTConn_mem_PSPACE : SuccinctSTConn ∈ PSPACE encSuccinctSTGraph := by
  let dec (a : SuccinctSTGraphInstance) : Bool :=
    decide a.WellFormed &&
      savitch a.graph.adj a.graph.numBits a.graph.numBits a.src a.dst
  have hwf : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => decide a.WellFormed)
      encSuccinctSTGraph encBool := by
    have hg := SuccinctGraphInstance.computableInPolyTime_wellFormed.comp
      (encSuccinctSTGraph_graph_polyTime .id')
    have hsrc : ComputableInPolyTime (fun a : SuccinctSTGraphInstance =>
        decide (a.src.length = a.graph.numBits)) encSuccinctSTGraph encBool :=
      ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
    have hdst : ComputableInPolyTime (fun a : SuccinctSTGraphInstance =>
        decide (a.dst.length = a.graph.numBits)) encSuccinctSTGraph encBool :=
      ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_and' hg (ComputableInPolyTime.bool_and' hsrc hdst)
  have hsav : {a : SuccinctSTGraphInstance | a.WellFormed ∧
      savitch a.graph.adj a.graph.numBits a.graph.numBits a.src a.dst = true} ∈
      PSPACE encSuccinctSTGraph := by
    let P : Set SuccinctSTGraphInstance :=
      {a | savitch a.graph.adj a.graph.numBits a.graph.numBits
        ((a.src ++ List.replicate a.graph.numBits false).take a.graph.numBits)
        ((a.dst ++ List.replicate a.graph.numBits false).take a.graph.numBits) = true}
    have hP : P ∈ PSPACE encSuccinctSTGraph := by
      have hg : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => a.graph)
          encSuccinctSTGraph encSuccinctGraph := by fun_prop
      have hn : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => a.graph.numBits)
          encSuccinctSTGraph encUnary := by fun_prop
      have hs : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => a.src)
          encSuccinctSTGraph encBits := by fun_prop
      have hd : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => a.dst)
          encSuccinctSTGraph encBits := by fun_prop
      have hrep := (ComputableInPolyTime.bitsReplicate false).comp hn
      have hps := ComputableInPolyTime.bitsTakeWithInput (hs.bitsAppend hrep) hn
      have hpd := ComputableInPolyTime.bitsTakeWithInput (hd.bitsAppend hrep) hn
      have hin : ComputableInPolyTime (fun a : SuccinctSTGraphInstance =>
          (a.graph, a.graph.numBits, a.graph.numBits,
            (a.src ++ List.replicate a.graph.numBits false).take a.graph.numBits,
            (a.dst ++ List.replicate a.graph.numBits false).take a.graph.numBits))
          encSuccinctSTGraph (encArgs encSuccinctGraph) :=
        hg.prod (hn.prod (hn.prod (hps.prod hpd)))
      obtain ⟨t, s, hsp, hcomp⟩ := exists_polyBounded_space_savitch
        SuccinctGraphInstance.computableInPolyTime_adj hin
        (fun a => by simp) (fun a => by simp)
      exact mem_PSPACE_of_computableInTimeAndSpace hsp hcomp fun _ => Iff.rfl
    have hwfP : {a : SuccinctSTGraphInstance | a.WellFormed} ∈ PSPACE encSuccinctSTGraph :=
      P_subset_PSPACE ⟨_, hwf, fun a => by simp⟩
    have heq : {a : SuccinctSTGraphInstance | a.WellFormed ∧
        savitch a.graph.adj a.graph.numBits a.graph.numBits a.src a.dst = true} =
        {a | a.WellFormed} ∩ P := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, P]
      refine and_congr_right fun h => ?_
      obtain ⟨_, hs_len, hd_len⟩ := h
      have hs1 : (a.src ++ List.replicate a.graph.numBits false).take a.graph.numBits = a.src := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hd1 : (a.dst ++ List.replicate a.graph.numBits false).take a.graph.numBits = a.dst := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [hs1, hd1]
    rw [heq]
    exact inter_mem_PSPACE hwfP hP
  have hset : SuccinctSTConn =
      {a : SuccinctSTGraphInstance | a.WellFormed ∧
        savitch a.graph.adj a.graph.numBits a.graph.numBits a.src a.dst = true} := by
    ext a
    simp only [SuccinctSTConn, Set.mem_ofPred_eq]
    exact and_congr_right fun h => (savitch_eq_true_iff_reachable a.graph h.2.1 h.2.2).symm
  rw [hset]
  exact hsav

/-- `SuccinctConn` is in `PSPACE` by quantifying over target vertices and using Savitch's
algorithm. -/
theorem SuccinctConn_mem_PSPACE : SuccinctConn ∈ PSPACE encSuccinctGraph := by
  let B : Set (SuccinctGraphInstance × List Bool) :=
    {p | savitch p.1.adj p.1.numBits p.1.numBits
      (List.replicate p.1.numBits false)
      ((p.2 ++ List.replicate p.1.numBits false).take p.1.numBits) = false}
  have hB : B ∈ PSPACE (encPair encSuccinctGraph encBits) := by
    have hg : ComputableInPolyTime (fun p : SuccinctGraphInstance × List Bool => p.1)
        (encPair encSuccinctGraph encBits) encSuccinctGraph := ComputableInPolyTime.fst _ _
    have hn : ComputableInPolyTime (fun p : SuccinctGraphInstance × List Bool => p.1.numBits)
        (encPair encSuccinctGraph encBits) encUnary := (by fun_prop :
        ComputableInPolyTime (fun g : SuccinctGraphInstance => g.numBits)
          encSuccinctGraph encUnary).comp hg
    have hw : ComputableInPolyTime (fun p : SuccinctGraphInstance × List Bool => p.2)
        (encPair encSuccinctGraph encBits) encBits := ComputableInPolyTime.snd _ _
    have hrep := (ComputableInPolyTime.bitsReplicate false).comp hn
    have hpw := ComputableInPolyTime.bitsTakeWithInput (hw.bitsAppend hrep) hn
    have hin : ComputableInPolyTime (fun p : SuccinctGraphInstance × List Bool =>
        (p.1, p.1.numBits, p.1.numBits, List.replicate p.1.numBits false,
          (p.2 ++ List.replicate p.1.numBits false).take p.1.numBits))
        (encPair encSuccinctGraph encBits) (encArgs encSuccinctGraph) :=
      hg.prod (hn.prod (hn.prod (hrep.prod hpw)))
    obtain ⟨t, s, hs, hcomp⟩ := exists_polyBounded_space_savitch
      SuccinctGraphInstance.computableInPolyTime_adj hin
      (fun p => by simp) (fun p => by simp)
    have hpos : {p : SuccinctGraphInstance × List Bool |
        savitch p.1.adj p.1.numBits p.1.numBits (List.replicate p.1.numBits false)
          ((p.2 ++ List.replicate p.1.numBits false).take p.1.numBits) = true} ∈
        PSPACE (encPair encSuccinctGraph encBits) :=
      mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun _ => Iff.rfl
    have hcompl := compl_mem_PSPACE hpos
    convert hcompl using 1
    ext p
    simp [B]
  have hex := setOf_exists_mem_PSPACE hB (by fun_prop :
    ComputableInPolyTime (fun g : SuccinctGraphInstance => g.numBits) encSuccinctGraph encUnary)
  have hcompl := compl_mem_PSPACE hex
  have hwfP : {g : SuccinctGraphInstance | g.WellFormed} ∈ PSPACE encSuccinctGraph :=
    P_subset_PSPACE ⟨_, SuccinctGraphInstance.computableInPolyTime_wellFormed, fun g => by simp⟩
  have hset : SuccinctConn = {g | g.WellFormed} ∩
      ({g | ∃ w : List Bool, w.length = g.numBits ∧ (g, w) ∈ B})ᶜ := by
    ext g
    simp only [SuccinctConn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists,
      not_and, B, Bool.not_eq_false]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hconn w hw
      have htake : (w ++ List.replicate g.numBits false).take g.numBits = w := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [htake, savitch_eq_true_iff_reachable g (by simp) hw]
      exact hconn.preconnected _ _
    · intro hall
      refine ⟨fun u v => ?_⟩
      have h0 : ∀ w : Fin g.numBits → Bool,
          g.toSimpleGraph.Reachable (BitString.ofList g.numBits (List.replicate g.numBits false))
            w := fun w => by
        have hw := hall (List.ofFn w) (by simp)
        have htake : (List.ofFn w ++ List.replicate g.numBits false).take g.numBits =
            List.ofFn w := by
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        rw [htake, savitch_eq_true_iff_reachable g (by simp) (by simp),
          BitString.ofList_ofFn] at hw
        exact hw
      exact (h0 u).symm.trans (h0 v)
  rw [hset]
  exact inter_mem_PSPACE hwfP hcompl

/-! ### 3. PSPACE-Hardness via Uniform Circuit Compilation of `SPACETM` -/

section PSPACEHardness

/-- The mutable core of `SpaceLoopState` for a fixed `SPACETMInstance`. -/
private abbrev SimCore : Type := SCfg × List ℕ × List (ℕ × ℕ) × Bool

/-- Canonical encoding of `SimCore`. -/
private abbrev eSimCore : SimCore ↪ List Bool :=
  encPair eCfg (encPair (encList encUnary) (encPair eBounds encBool))

private def cfgDecoder : Decoder eCfg :=
  (Decoder.pair symDecoder (.pair .nat (.list tapeDecoder))).map
    (fun (s, ip, wt) => ⟨s, ip, wt⟩) (fun c => (c.state, c.inputPos, c.workTapes))
    (fun _ => rfl) (fun _ => rfl)

private def simCoreDecoder : Decoder eSimCore :=
  .pair cfgDecoder (.pair (.list .unary) (.pair (.list (.pair .unary .unary)) .bool))

private def coreOfState (st : SpaceLoopState) : SimCore :=
  (st.cfg, st.output, st.bounds, st.withinSpace)

private def stateOfCore (a : SPACETMInstance) (c : SimCore) : SpaceLoopState :=
  ⟨a.machine, a.input.map eBit, a.space, c.1, c.2.1, c.2.2.1, c.2.2.2⟩

private def coreInit (a : SPACETMInstance) : SimCore :=
  coreOfState (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))

private def coreStepRaw (a : SPACETMInstance) (c : SimCore) : SimCore :=
  coreOfState (spaceLoopStep (stateOfCore a c))

private theorem coreStepRaw_iterate (a : SPACETMInstance) (k : ℕ) :
    (coreStepRaw a)^[k] (coreInit a) =
      coreOfState (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0,
        a.space))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hfields :
          ∀ j, let st := spaceLoopStep^[j] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))
            st.desc = a.machine ∧ st.input = a.input.map eBit ∧ st.space = a.space := by
        intro j
        induction j with
        | zero => simp [spaceLoopInit]
        | succ j ihj =>
            rw [Function.iterate_succ_apply']
            dsimp only [spaceLoopStep]
            split_ifs <;> simpa using ihj
      obtain ⟨hd, hi, hs⟩ := hfields k
      dsimp only [coreStepRaw, coreOfState, stateOfCore]
      have hst_eq : SpaceLoopState.mk a.machine (a.input.map eBit) a.space
          (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).cfg
          (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).output
          (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).bounds
          (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0,
            a.space))).withinSpace =
          spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space)) := by
        cases h : spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))
        rw [h] at hd hi hs
        dsimp only at hd hi hs
        rw [← hd, ← hi, ← hs]
      rw [hst_eq]

private def coreAccepts (c : SimCore) : Bool :=
  decide (c.2.1 = [eBit true]) && c.2.2.2 && c.1.state.isNone

private theorem coreAccepts_iterate_iff (a : SPACETMInstance) :
    a ∈ SPACETM ↔ coreAccepts ((coreStepRaw a)^[2 ^ (a.cfgBudget + 1)] (coreInit a)) = true := by
  rw [SPACETM.mem_iff_accepts_clock, SPACETMInstance.accepts_iff_spaceBoundedUniversal,
    coreStepRaw_iterate]
  have hinit :
      spaceLoopInit (a.machine, a.input.map eBit, 2 ^ (a.cfgBudget + 1), a.space) =
        spaceLoopInit (a.machine, a.input.map eBit, 0, a.space) := rfl
  dsimp only [spaceBoundedUniversal, coreAccepts, coreOfState]
  rw [hinit]
  simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Polynomial-time unary upper bound on `(eSimCore c).length` along any run of `a`. -/
private def coreBound (a : SPACETMInstance) : ℕ :=
  let M := descLen a.machine + a.input.length + a.space + 1
  120 * M ^ 2 + 200 * M + 50

private lemma length_eSimCore_iterate_le (a : SPACETMInstance) (k : ℕ) :
    (eSimCore ((coreStepRaw a)^[k] (coreInit a))).length ≤ coreBound a := by
  rw [coreStepRaw_iterate]
  set d := a.machine
  set x := a.input.map eBit
  set s := a.space
  obtain ⟨j, -, ok, hsp, heq⟩ := exists_spaceLoopStep_iterate d x 0 s k
  rw [heq]
  dsimp only [coreOfState, eSimCore]
  set M := descLen d + a.input.length + s + 1
  have hd : descLen d ≤ M := by omega
  have hxlen : x.length = a.input.length := List.length_map _
  have hnat : (encNat (x.length + 1)).length ≤ M + 1 :=
    (length_encNat_le_self (x.length + 1)).trans (by omega)
  have htapes : d.tapes ≤ M := (tapes_le d).trans hd
  have hcfg : (eCfg (run d x j)).length ≤ 12 * M ^ 2 + 41 * M + 6 := by
    rcases hsp with rfl | hsp'
    · exact (length_eCfg_init_le d).trans (by nlinarith)
    · have hsp_le := length_eCfg_le_space d x j
      have hmul : (2 * descLen d + 5) * simSpace d x j ≤ (2 * M + 5) * M :=
        Nat.mul_le_mul (by omega) (hsp'.trans (by omega))
      nlinarith
  have hout : (encList encUnary (((stepOut d x)^[j] (init d, [])).2.take 2)).length ≤
      4 * M + 2 := by
    have h₁ := (length_encList_le encUnary (((stepOut d x)^[j] (init d, [])).2.take 2)
      (b := descLen d) fun o ho => by
        rw [encUnary_apply, List.length_replicate]
        exact (inv_iterate d x j).2.2 o (List.mem_of_mem_take ho)).trans
      (Nat.mul_le_mul_right (2 * descLen d + 1) (List.length_take_le 2 _))
    nlinarith
  have hbounds : (eBounds (boundsAt d x j)).length ≤ 6 * M ^ 2 + 3 * M := by
    have hle_b : ∀ p ∈ boundsAt d x j, p.1 ≤ s ∧ p.2 ≤ s := by
      intro p hp
      rcases hsp with rfl | hsp'
      · simp [List.eq_of_mem_replicate hp]
      · have hle : p.1 + p.2 + 1 ≤ s :=
          (List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => q.1 + q.2 + 1) hp)).trans
            (((boundsSpace_eq_sum_map _).symm.trans (boundsSpace_boundsAt d x j)).trans_le hsp')
        omega
    have h1 := length_encList_le (encPair encUnary encUnary) (boundsAt d x j) (b := 3 * s + 1)
      fun p hp => by
        obtain ⟨h1, h2⟩ := hle_b p hp
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
    rw [length_boundsAt] at h1
    have h2 : d.tapes * (2 * (3 * s + 1) + 1) ≤ M * (6 * M + 3) :=
      Nat.mul_le_mul htapes (by omega)
    nlinarith
  simp only [length_encPair, encBool_apply, List.length_singleton]
  change 2 * (eCfg (run d x j)).length + 1 +
    (2 * (encList encUnary (((stepOut d x)^[j] (init d, [])).2.take 2)).length + 1 +
      (2 * (eBounds (boundsAt d x j)).length + 1 + 1)) ≤
    120 * M ^ 2 + 200 * M + 50
  nlinarith

/-- Clamped step: if `coreStepRaw a c` exceeds `coreBound a` bits, freeze at `c`. -/
private def coreStep (a : SPACETMInstance) (c : SimCore) : SimCore :=
  if decide ((eSimCore (coreStepRaw a c)).length ≤ coreBound a) then coreStepRaw a c else c

private theorem length_eSimCore_coreStep_le (a : SPACETMInstance) {c : SimCore}
    (hc : (eSimCore c).length ≤ coreBound a) :
    (eSimCore (coreStep a c)).length ≤ coreBound a := by
  unfold coreStep
  split_ifs with h
  · exact of_decide_eq_true h
  · exact hc

private theorem coreStep_iterate_eq_raw (a : SPACETMInstance) (k : ℕ) :
    (coreStep a)^[k] (coreInit a) = (coreStepRaw a)^[k] (coreInit a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hle := length_eSimCore_iterate_le a (k + 1)
      rw [Function.iterate_succ_apply'] at hle
      unfold coreStep
      rw [decide_eq_true hle]; rfl

private theorem ofBits_lowBits {w t : ℕ} (ht : t < 2 ^ w) :
    ofBits (BitString.lowBits w t) = t := by
  induction w generalizing t with
  | zero =>
      simp only [pow_zero] at ht
      have ht0 : t = 0 := by omega
      subst ht0; rfl
  | succ w ih =>
      have hhead : BitString.lowBits (w + 1) t =
          t.testBit 0 :: (BitString.lowBits w (t / 2)) := by
        simp only [BitString.lowBits, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        exact Nat.testBit_succ t i
      rw [hhead, ofBits, List.foldr_cons, ← ofBits, ih (by rw [pow_succ] at ht; omega)]
      have := Nat.div_add_mod t 2
      have hbit : t.testBit 0 = decide (t % 2 = 1) := Nat.testBit_zero t
      rw [Nat.bit_val]
      cases hmod : t % 2 with
      | zero => simp [hbit, hmod]; omega
      | succ r =>
          have hr : r = 0 := by omega
          subst hr
          simp [hbit, hmod]; omega

private def timeBits (a : SPACETMInstance) : ℕ := a.cfgBudget + 2

private def clockLimit (a : SPACETMInstance) : ℕ := 2 ^ (a.cfgBudget + 1)

private def coreWidth (a : SPACETMInstance) : ℕ := 2 * coreBound a + 1

private def vertexWidth (a : SPACETMInstance) : ℕ := 2 + timeBits a + coreWidth a

private def vAcc (a : SPACETMInstance) : List Bool :=
  false :: false :: List.replicate (timeBits a + coreWidth a) false

private def vRej (a : SPACETMInstance) : List Bool :=
  false :: true :: List.replicate (timeBits a + coreWidth a) false

private def encClocked (a : SPACETMInstance) (t : ℕ) (c : SimCore) : List Bool :=
  true :: false ::
    (BitString.lowBits (timeBits a) t ++ BitString.padWord (coreBound a) (eSimCore c))

private theorem length_vAcc (a : SPACETMInstance) : (vAcc a).length = vertexWidth a := by
  simp [vAcc, vertexWidth]; omega

private theorem length_vRej (a : SPACETMInstance) : (vRej a).length = vertexWidth a := by
  simp [vRej, vertexWidth]; omega

private theorem length_encClocked (a : SPACETMInstance) (t : ℕ) {c : SimCore}
    (hc : (eSimCore c).length ≤ coreBound a) :
    (encClocked a t c).length = vertexWidth a := by
  have hp := BitString.length_padWord hc
  simp only [encClocked, vertexWidth, coreWidth, List.length_cons, List.length_append,
    BitString.length_lowBits, hp]
  omega

private theorem vAcc_ne_vRej (a : SPACETMInstance) : vAcc a ≠ vRej a := by
  simp [vAcc, vRej]

private theorem encClocked_ne_vAcc (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    encClocked a t c ≠ vAcc a := by
  simp [encClocked, vAcc]

private theorem encClocked_ne_vRej (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    encClocked a t c ≠ vRej a := by
  simp [encClocked, vRej]

private theorem encClocked_inj (a : SPACETMInstance) {t₁ t₂ : ℕ} {c₁ c₂ : SimCore}
    (ht₁ : t₁ ≤ clockLimit a) (ht₂ : t₂ ≤ clockLimit a)
    (h : encClocked a t₁ c₁ = encClocked a t₂ c₂) : t₁ = t₂ ∧ c₁ = c₂ := by
  have h1 : BitString.lowBits (timeBits a) t₁ ++ BitString.padWord (coreBound a) (eSimCore c₁) =
      BitString.lowBits (timeBits a) t₂ ++ BitString.padWord (coreBound a) (eSimCore c₂) := by
    simpa [encClocked] using h
  have hlen : (BitString.lowBits (timeBits a) t₁).length =
      (BitString.lowBits (timeBits a) t₂).length := by simp
  obtain ⟨htb, hcb⟩ := List.append_inj h1 hlen
  have hlt1 : t₁ < 2 ^ timeBits a := by
    calc t₁ ≤ 2 ^ (a.cfgBudget + 1) := ht₁
      _ < 2 ^ (a.cfgBudget + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt2 : t₂ < 2 ^ timeBits a := by
    calc t₂ ≤ 2 ^ (a.cfgBudget + 1) := ht₂
      _ < 2 ^ (a.cfgBudget + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨?_, ?_⟩
  · rw [← ofBits_lowBits hlt1, ← ofBits_lowBits hlt2, htb]
  · exact eSimCore.injective (BitString.word_eq_of_padWord_eq hcb)

private def decodeTime (a : SPACETMInstance) (u : List Bool) : ℕ :=
  ofBits ((u.drop 2).take (timeBits a))

private def decodeCore (a : SPACETMInstance) (u : List Bool) : SimCore :=
  simCoreDecoder.decode (unframe (u.drop (2 + timeBits a)))

private theorem decodeTime_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    (c : SimCore) : decodeTime a (encClocked a t c) = t := by
  unfold decodeTime encClocked
  simp only [List.drop_succ_cons, List.drop_zero,
    List.take_append_of_le_length (by simp : timeBits a ≤
      (BitString.lowBits (timeBits a) t).length),
    List.take_of_length_le (by simp : (BitString.lowBits (timeBits a) t).length ≤ timeBits a)]
  have hlt : t < 2 ^ timeBits a := by
    unfold clockLimit at ht
    unfold timeBits
    exact lt_of_le_of_lt ht (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ofBits_lowBits hlt

private theorem decodeCore_encClocked (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    decodeCore a (encClocked a t c) = c := by
  unfold decodeCore encClocked
  have hdrop : (true :: false :: (BitString.lowBits (timeBits a) t ++
      BitString.padWord (coreBound a) (eSimCore c))).drop (2 + timeBits a) =
      BitString.padWord (coreBound a) (eSimCore c) := by
    change ((true :: false :: BitString.lowBits (timeBits a) t) ++
      BitString.padWord (coreBound a) (eSimCore c)).drop (2 + timeBits a) = _
    have hlen : (true :: false :: BitString.lowBits (timeBits a) t).length = 2 + timeBits a := by
      simp; omega
    rw [← hlen, List.drop_left]
  rw [hdrop, BitString.padWord, unframe_frame_append, simCoreDecoder.decode_enc]

private def isCanonical (a : SPACETMInstance) (u : List Bool) : Bool :=
  let t := decodeTime a u
  let c := decodeCore a u
  decide (t ≤ clockLimit a) && decide (u = encClocked a t c) &&
    decide ((eSimCore c).length ≤ coreBound a)

private theorem isCanonical_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    {c : SimCore} (hc : (eSimCore c).length ≤ coreBound a) :
    isCanonical a (encClocked a t c) = true := by
  unfold isCanonical
  dsimp only
  rw [decodeTime_encClocked a ht c, decodeCore_encClocked a t c, decide_eq_true ht,
    decide_eq_true rfl, decide_eq_true hc]
  rfl

private theorem isCanonical_eq_true_iff (a : SPACETMInstance) (u : List Bool) :
    isCanonical a u = true ↔
      ∃ t c, t ≤ clockLimit a ∧ (eSimCore c).length ≤ coreBound a ∧ u = encClocked a t c := by
  constructor
  · intro h
    simp only [isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨decodeTime a u, decodeCore a u, h.1.1, h.2, h.1.2⟩
  · rintro ⟨t, c, ht, hc, rfl⟩
    exact isCanonical_encClocked a ht hc

private def dirEdgeCanon (a : SPACETMInstance) (u v : List Bool) : Bool :=
  let t := decodeTime a u
  let c := decodeCore a u
  if decide (t < clockLimit a) then
    decide (v = encClocked a (t + 1) (coreStep a c))
  else
    if coreAccepts c then decide (v = vAcc a) else decide (v = vRej a)

private def dirEdge (withBridge : Bool) (a : SPACETMInstance) (u v : List Bool) : Bool :=
  (if isCanonical a u then
    dirEdgeCanon a u v
  else if decide (u = vAcc a) || decide (u = vRej a) then
    false
  else
    decide (v = vRej a)) ||
  (withBridge && decide (u = encClocked a 0 (coreInit a)) && decide (v = vRej a))

private def simEdge (withBridge : Bool) (a : SPACETMInstance) (u v : List Bool) : Bool :=
  dirEdge withBridge a u v || dirEdge withBridge a v u

private theorem computableInPolyTime_coreBound :
    ComputableInPolyTime coreBound encSPACETMInstance encUnary := by
  have hd : ComputableInPolyTime (fun a : SPACETMInstance => descLen a.machine)
      encSPACETMInstance encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.of_eq (encIn := eDesc) (encOut := encBits) fun _ => rfl).comp
        (by fun_prop))
  have hi : ComputableInPolyTime (fun a : SPACETMInstance => a.input.length)
      encSPACETMInstance encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun a : SPACETMInstance => a.space)
      encSPACETMInstance encUnary := by fun_prop
  have hM : ComputableInPolyTime
      (fun a : SPACETMInstance => descLen a.machine + a.input.length + a.space + 1)
      encSPACETMInstance encUnary := by fun_prop
  unfold coreBound
  dsimp only
  fun_prop

private theorem computableInPolyTime_coreInit :
    ComputableInPolyTime coreInit encSPACETMInstance eSimCore := by
  have hmap : ComputableInPolyTime (fun a : SPACETMInstance => a.input.map eBit)
      encSPACETMInstance (encList encUnary) :=
    computableInPolyTime_map_eBit.comp (by fun_prop)
  have hm : ComputableInPolyTime (fun a : SPACETMInstance => a.machine)
      encSPACETMInstance eDesc := by fun_prop
  have hs : ComputableInPolyTime (fun a : SPACETMInstance => a.space)
      encSPACETMInstance encUnary := by fun_prop
  have hin : ComputableInPolyTime
      (fun a : SPACETMInstance => (a.machine, a.input.map eBit, (0 : ℕ), a.space))
      encSPACETMInstance eInS :=
    hm.prod (hmap.prod ((ComputableInPolyTime.const 0).prod hs))
  have hproj : ComputableInPolyTime coreOfState eSpaceLoopState eSimCore := by
    have h1 : ComputableInPolyTime (fun st : SpaceLoopState => st.cfg)
        eSpaceLoopState eCfg := by fun_prop
    have h2 : ComputableInPolyTime (fun st : SpaceLoopState => st.output)
        eSpaceLoopState (encList encUnary) := by fun_prop
    have h3 : ComputableInPolyTime (fun st : SpaceLoopState => st.bounds)
        eSpaceLoopState eBounds := by fun_prop
    have h4 : ComputableInPolyTime (fun st : SpaceLoopState => st.withinSpace)
        eSpaceLoopState encBool := by fun_prop
    exact h1.prod (h2.prod (h3.prod h4))
  exact hproj.comp (computableInPolyTime_spaceLoopInit.comp hin)

private theorem computableInPolyTime_coreStep :
    ComputableInPolyTime (fun q : SPACETMInstance × SimCore => coreStep q.1 q.2)
      (encPair encSPACETMInstance eSimCore) eSimCore := by
  have hcb := computableInPolyTime_coreBound
  have hmap : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => q.1.input.map eBit)
      (encPair encSPACETMInstance eSimCore) (encList encUnary) :=
    computableInPolyTime_map_eBit.comp
      ((by fun_prop : ComputableInPolyTime (fun a : SPACETMInstance => a.input)
        encSPACETMInstance encBits).comp (ComputableInPolyTime.fst _ _))
  have hm : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => q.1.machine)
      (encPair encSPACETMInstance eSimCore) eDesc :=
    (by fun_prop : ComputableInPolyTime (fun a : SPACETMInstance => a.machine)
      encSPACETMInstance eDesc).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => q.1.space)
      (encPair encSPACETMInstance eSimCore) encUnary :=
    (by fun_prop : ComputableInPolyTime (fun a : SPACETMInstance => a.space)
      encSPACETMInstance encUnary).comp (ComputableInPolyTime.fst _ _)
  have hc := ComputableInPolyTime.snd encSPACETMInstance eSimCore
  have hst : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => stateOfCore q.1 q.2)
      (encPair encSPACETMInstance eSimCore) eSpaceLoopState :=
    eSpaceLoopState_mk_polyTime hm hmap hs hc.fst' hc.snd'.fst' hc.snd'.snd'.fst'
      hc.snd'.snd'.snd'
  have hproj : ComputableInPolyTime coreOfState eSpaceLoopState eSimCore := by
    have h1 : ComputableInPolyTime (fun st : SpaceLoopState => st.cfg)
        eSpaceLoopState eCfg := by fun_prop
    have h2 : ComputableInPolyTime (fun st : SpaceLoopState => st.output)
        eSpaceLoopState (encList encUnary) := by fun_prop
    have h3 : ComputableInPolyTime (fun st : SpaceLoopState => st.bounds)
        eSpaceLoopState eBounds := by fun_prop
    have h4 : ComputableInPolyTime (fun st : SpaceLoopState => st.withinSpace)
        eSpaceLoopState encBool := by fun_prop
    exact h1.prod (h2.prod (h3.prod h4))
  have hcoreStepRaw : ComputableInPolyTime
      (fun q : SPACETMInstance × SimCore => coreStepRaw q.1 q.2)
      (encPair encSPACETMInstance eSimCore) eSimCore :=
    hproj.comp (computableInPolyTime_spaceLoopStep.comp hst)
  have hlen : ComputableInPolyTime
      (fun q : SPACETMInstance × SimCore => (eSimCore (coreStepRaw q.1 q.2)).length)
      (encPair encSPACETMInstance eSimCore) encUnary :=
    ComputableInPolyTime.length_bits.comp
      ((ComputableInPolyTime.of_eq (encIn := eSimCore) (encOut := encBits) fun _ => rfl).comp
        hcoreStepRaw)
  have hcmp := ComputableInPolyTime.unary_le' hlen (hcb.comp (ComputableInPolyTime.fst _ _))
  exact hcmp.ite' hcoreStepRaw (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_encClocked :
    ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => encClocked q.1 q.2.1 q.2.2)
      (encPair encSPACETMInstance (encPair encNat eSimCore)) encBits := by
  have hcb := computableInPolyTime_coreBound
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' SPACETMInstance.computableInPolyTime_cfgBudget (.const 2)
  unfold encClocked
  have h1 := htb.comp (ComputableInPolyTime.fst encSPACETMInstance (encPair encNat eSimCore))
  have h2 : ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => q.2.1)
      (encPair encSPACETMInstance (encPair encNat eSimCore)) encNat :=
    (ComputableInPolyTime.snd encSPACETMInstance (encPair encNat eSimCore)).fst'
  have h3 := hcb.comp (ComputableInPolyTime.fst encSPACETMInstance (encPair encNat eSimCore))
  have h4 : ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => eSimCore q.2.2)
      (encPair encSPACETMInstance (encPair encNat eSimCore)) encBits :=
    (ComputableInPolyTime.of_eq (encIn := eSimCore) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.snd encSPACETMInstance (encPair encNat eSimCore)).snd'
  exact ComputableInPolyTime.bitsCons (.const true)
    (ComputableInPolyTime.bitsCons (.const false)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsLow h1 h2)
        (ComputableInPolyTime.bitsPadWord h3 h4)))

private theorem computableInPolyTime_vAcc :
    ComputableInPolyTime vAcc encSPACETMInstance encBits := by
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' SPACETMInstance.computableInPolyTime_cfgBudget (.const 2)
  have hcw : ComputableInPolyTime coreWidth encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) computableInPolyTime_coreBound) (.const 1)
  exact ComputableInPolyTime.bitsCons (.const false)
    (ComputableInPolyTime.bitsCons (.const false)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_add' htb hcw)))

private theorem computableInPolyTime_vRej :
    ComputableInPolyTime vRej encSPACETMInstance encBits := by
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' SPACETMInstance.computableInPolyTime_cfgBudget (.const 2)
  have hcw : ComputableInPolyTime coreWidth encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 2) computableInPolyTime_coreBound) (.const 1)
  exact ComputableInPolyTime.bitsCons (.const false)
    (ComputableInPolyTime.bitsCons (.const true)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_add' htb hcw)))

private theorem computableInPolyTime_isCanonical :
    ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool × List Bool => isCanonical q.1 q.2.1)
      (encEdgeArgs encSPACETMInstance) encBool := by
  have hcb := computableInPolyTime_coreBound
  have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' hcfgB (.const 2)
  have hcl : ComputableInPolyTime clockLimit encSPACETMInstance encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_add' hcfgB (.const 1))
  have hdecT : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool => decodeTime q.1 q.2)
      (encPair encSPACETMInstance encBits) encNat := by
    unfold decodeTime
    have hdrop := ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encSPACETMInstance encBits) (ComputableInPolyTime.const 2)
    have htake := ComputableInPolyTime.bitsTakeWithInput hdrop
      (htb.comp (ComputableInPolyTime.fst _ _))
    exact Decoder.nat.computableInPolyTime.comp htake
  have hdecC : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool => decodeCore q.1 q.2)
      (encPair encSPACETMInstance encBits) eSimCore := by
    unfold decodeCore
    have hdrop := ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encSPACETMInstance encBits)
      (ComputableInPolyTime.unary_add' (.const 2) (htb.comp (ComputableInPolyTime.fst _ _)))
    exact simCoreDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.unframe.comp hdrop)
  have ha : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.1)
      (encEdgeArgs encSPACETMInstance) encSPACETMInstance := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.2.1)
      (encEdgeArgs encSPACETMInstance) encBits := (ComputableInPolyTime.snd _ _).fst'
  have hau := ha.prod hu
  have ht := hdecT.comp hau
  have hc := hdecC.comp hau
  have h1 := ComputableInPolyTime.binary_le' ht (hcl.comp ha)
  have h2 := ComputableInPolyTime.decide_eq' hu
    (computableInPolyTime_encClocked.comp (ha.prod (ht.prod hc)))
  have hlen := ComputableInPolyTime.length_bits.comp
    ((ComputableInPolyTime.of_eq (encIn := eSimCore) (encOut := encBits) fun _ => rfl).comp hc)
  have h3 := ComputableInPolyTime.unary_le' hlen (hcb.comp ha)
  exact (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3).of_enc_eq
    fun q => by dsimp only [isCanonical, Function.comp_apply]; rfl

private theorem computableInPolyTime_dirEdgeCanon :
    ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool × List Bool => dirEdgeCanon q.1 q.2.1 q.2.2)
      (encEdgeArgs encSPACETMInstance) encBool := by
  have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' hcfgB (.const 2)
  have hcl : ComputableInPolyTime clockLimit encSPACETMInstance encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_add' hcfgB (.const 1))
  have hacc : ComputableInPolyTime coreAccepts eSimCore encBool := by
    unfold coreAccepts
    have hisNone : ComputableInPolyTime (fun o : Option ℕ => o.isNone) eSym encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome .id')).of_enc_eq
        fun o => by cases o <;> rfl
    have heq : ComputableInPolyTime (fun l : List ℕ => decide (l = [eBit true]))
        (encList encUnary) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (heq.comp (ComputableInPolyTime.snd _ _).fst')
        (ComputableInPolyTime.snd _ _).snd'.snd')
      (hisNone.comp (eCfg_state_polyTime (ComputableInPolyTime.fst _ _)))
  have hdecT : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool => decodeTime q.1 q.2)
      (encPair encSPACETMInstance encBits) encNat := by
    unfold decodeTime
    have hdrop := ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encSPACETMInstance encBits) (ComputableInPolyTime.const 2)
    have htake := ComputableInPolyTime.bitsTakeWithInput hdrop
      (htb.comp (ComputableInPolyTime.fst _ _))
    exact Decoder.nat.computableInPolyTime.comp htake
  have hdecC : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool => decodeCore q.1 q.2)
      (encPair encSPACETMInstance encBits) eSimCore := by
    unfold decodeCore
    have hdrop := ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encSPACETMInstance encBits)
      (ComputableInPolyTime.unary_add' (.const 2) (htb.comp (ComputableInPolyTime.fst _ _)))
    exact simCoreDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.unframe.comp hdrop)
  have ha : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.1)
      (encEdgeArgs encSPACETMInstance) encSPACETMInstance := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.2.1)
      (encEdgeArgs encSPACETMInstance) encBits := (ComputableInPolyTime.snd _ _).fst'
  have hv : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.2.2)
      (encEdgeArgs encSPACETMInstance) encBits := (ComputableInPolyTime.snd _ _).snd'
  have hau := ha.prod hu
  have ht := hdecT.comp hau
  have hc := hdecC.comp hau
  have hlt := ComputableInPolyTime.binary_lt' ht (hcl.comp ha)
  have hnext := ComputableInPolyTime.decide_eq' hv
    (computableInPolyTime_encClocked.comp (ha.prod
      ((ComputableInPolyTime.binary_add' ht (.const 1)).prod
        (computableInPolyTime_coreStep.comp (ha.prod hc)))))
  have hleaf := (hacc.comp hc).ite'
    (ComputableInPolyTime.decide_eq' hv (computableInPolyTime_vAcc.comp ha))
    (ComputableInPolyTime.decide_eq' hv (computableInPolyTime_vRej.comp ha))
  exact (hlt.ite' hnext hleaf).of_enc_eq fun q => by dsimp only [dirEdgeCanon, Function.comp_apply]

private theorem computableInPolyTime_dirEdge (withBridge : Bool) :
    ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool × List Bool => dirEdge withBridge q.1 q.2.1 q.2.2)
      (encEdgeArgs encSPACETMInstance) encBool := by
  have ha : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.1)
      (encEdgeArgs encSPACETMInstance) encSPACETMInstance := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.2.1)
      (encEdgeArgs encSPACETMInstance) encBits := (ComputableInPolyTime.snd _ _).fst'
  have hv : ComputableInPolyTime (fun q : SPACETMInstance × List Bool × List Bool => q.2.2)
      (encEdgeArgs encSPACETMInstance) encBits := (ComputableInPolyTime.snd _ _).snd'
  have hspec := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.decide_eq' hu (computableInPolyTime_vAcc.comp ha))
    (ComputableInPolyTime.decide_eq' hu (computableInPolyTime_vRej.comp ha))
  have hnoncanon := hspec.ite' (ComputableInPolyTime.const false)
    (ComputableInPolyTime.decide_eq' hv (computableInPolyTime_vRej.comp ha))
  have hbridge := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.const withBridge)
      (ComputableInPolyTime.decide_eq' hu
        (computableInPolyTime_encClocked.comp
          (ha.prod ((ComputableInPolyTime.const 0).prod
            (computableInPolyTime_coreInit.comp ha))))))
    (ComputableInPolyTime.decide_eq' hv (computableInPolyTime_vRej.comp ha))
  have hres := ComputableInPolyTime.bool_or'
    (computableInPolyTime_isCanonical.ite' computableInPolyTime_dirEdgeCanon hnoncanon) hbridge
  exact hres.of_enc_eq fun q => by
    dsimp only [dirEdge, Function.comp_apply]

private theorem computableInPolyTime_simEdge (withBridge : Bool) :
    ComputableInPolyTime (fun p : SPACETMInstance × List Bool =>
      [simEdge withBridge p.1
        (p.2.take (vertexWidth p.1))
        ((p.2.drop (vertexWidth p.1)).take (vertexWidth p.1))])
      (encPair encSPACETMInstance encBits) encBits := by
  have hcb := computableInPolyTime_coreBound
  have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
  have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' hcfgB (.const 2)
  have hcw : ComputableInPolyTime coreWidth encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hcb) (.const 1)
  have hvw : ComputableInPolyTime vertexWidth encSPACETMInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' (.const 2) htb) hcw
  have hdir := computableInPolyTime_dirEdge withBridge
  have ha : ComputableInPolyTime (fun p : SPACETMInstance × List Bool => p.1)
      (encPair encSPACETMInstance encBits) encSPACETMInstance := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime
      (fun p : SPACETMInstance × List Bool => p.2.take (vertexWidth p.1))
      (encPair encSPACETMInstance encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _) (hvw.comp ha)
  have hv : ComputableInPolyTime
      (fun p : SPACETMInstance × List Bool =>
        (p.2.drop (vertexWidth p.1)).take (vertexWidth p.1))
      (encPair encSPACETMInstance encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _) (hvw.comp ha))
      (hvw.comp ha)
  have hsim : ComputableInPolyTime
      (fun p : SPACETMInstance × List Bool =>
        simEdge withBridge p.1 (p.2.take (vertexWidth p.1))
          ((p.2.drop (vertexWidth p.1)).take (vertexWidth p.1)))
      (encPair encSPACETMInstance encBits) encBool :=
    (ComputableInPolyTime.bool_or' (hdir.comp (ha.prod (hu.prod hv)))
      (hdir.comp (ha.prod (hv.prod hu)))).of_enc_eq fun _ => by
        dsimp only [simEdge, Function.comp_apply]
  exact ComputableInPolyTime.bitsCons hsim (ComputableInPolyTime.const [])

/-- Every `SPACETMInstance` compiles in polynomial time to a family of De Morgan circuits computing
`simEdge withBridge a u v`. -/
private theorem exists_simCircuitFamily (withBridge : Bool) :
    ∃ cs : (a : SPACETMInstance) → Circuit Boolean.signature (2 * vertexWidth a) 1,
      ComputableInPolyTime (fun a => (cs a).code) encSPACETMInstance Boolean.encCode ∧
      ∀ a (u v : List Bool), u.length = vertexWidth a → v.length = vertexWidth a →
        (cs a).eval Boolean.interpretation (BitString.ofList (2 * vertexWidth a) (u ++ v)) 0 =
          simEdge withBridge a u v := by
  have h2w : ComputableInPolyTime (fun a : SPACETMInstance => 2 * vertexWidth a)
      encSPACETMInstance encUnary := by
    have hcb := computableInPolyTime_coreBound
    have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
    have hvw : ComputableInPolyTime vertexWidth encSPACETMInstance encUnary := by
      unfold vertexWidth timeBits coreWidth; fun_prop
    exact ComputableInPolyTime.unary_mul' (.const 2) hvw
  obtain ⟨cs, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily
    h2w (.const 1) (computableInPolyTime_simEdge withBridge)
  refine ⟨cs, hcode, fun a u v hu hv => ?_⟩
  have hlen : (u ++ v).length = 2 * vertexWidth a := by simp [hu, hv]; omega
  rw [hsem a (BitString.ofList (2 * vertexWidth a) (u ++ v)) 0, BitString.ofFn_ofList hlen]
  have htake : (u ++ v).take (vertexWidth a) = u := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : ((u ++ v).drop (vertexWidth a)).take (vertexWidth a) = v := by
    rw [List.drop_append_of_le_length (by omega), ← hu, List.drop_length, List.nil_append,
      List.take_of_length_le (by omega)]
  simp [htake, hdrop]

/-- Invariant `R` separating accepting trajectories from rejecting/non-canonical vertices. -/
private def invR (a : SPACETMInstance) (u : List Bool) : Bool :=
  if isCanonical a u then
    let t := decodeTime a u
    let c := decodeCore a u
    coreAccepts ((coreStep a)^[clockLimit a - t] c)
  else
    decide (u = vAcc a)

private theorem invR_vAcc (a : SPACETMInstance) : invR a (vAcc a) = true := by
  have hnc : isCanonical a (vAcc a) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨t, c, -, -, heq⟩ := (isCanonical_eq_true_iff a (vAcc a)).mp h
    exact encClocked_ne_vAcc a t c heq.symm
  simp [invR, hnc]

private theorem invR_vRej (a : SPACETMInstance) : invR a (vRej a) = false := by
  have hnc : isCanonical a (vRej a) = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨t, c, -, -, heq⟩ := (isCanonical_eq_true_iff a (vRej a)).mp h
    exact encClocked_ne_vRej a t c heq.symm
  simp [invR, hnc, (vAcc_ne_vRej a).symm]

private theorem invR_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    {c : SimCore} (hc : (eSimCore c).length ≤ coreBound a) :
    invR a (encClocked a t c) = coreAccepts ((coreStep a)^[clockLimit a - t] c) := by
  simp [invR, isCanonical_encClocked a ht hc, decodeTime_encClocked a ht c,
    decodeCore_encClocked a t c]

private theorem invR_preserved_dirEdge {withBridge : Bool} {a : SPACETMInstance}
    (hrej : withBridge = false ∨ a ∉ SPACETM) {u v : List Bool}
    (h : dirEdge withBridge a u v = true) : invR a u = invR a v := by
  simp only [dirEdge, Bool.or_eq_true] at h
  rcases h with hmain | hbr
  · simp only [dirEdgeCanon] at hmain
    split_ifs at hmain with hcan hlt hacc
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have ht : decodeTime a u ≤ clockLimit a := by
        have := (isCanonical_eq_true_iff a u).mp hcan
        rcases this with ⟨t, c, ht', hc', rfl⟩
        simpa [decodeTime_encClocked a ht' c] using ht'
      have hc : (eSimCore (decodeCore a u)).length ≤ coreBound a := by
        have := (isCanonical_eq_true_iff a u).mp hcan
        rcases this with ⟨t, c, ht', hc', rfl⟩
        simpa [decodeCore_encClocked a t c] using hc'
      have hlt' : decodeTime a u < clockLimit a := of_decide_eq_true hlt
      rw [invR_encClocked a (by omega) (length_eSimCore_coreStep_le a hc)]
      simp only [invR, hcan, ↓reduceIte]
      have hsub : clockLimit a - decodeTime a u = (clockLimit a - (decodeTime a u + 1)) + 1 := by
        omega
      rw [hsub, Function.iterate_succ_apply]
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have hlt' : ¬ decodeTime a u < clockLimit a := by
        intro hc; exact absurd (decide_eq_true hc) hlt
      have ht : decodeTime a u = clockLimit a := by
        have := (isCanonical_eq_true_iff a u).mp hcan
        rcases this with ⟨t, c, ht', _, rfl⟩
        rw [decodeTime_encClocked a ht' c] at hlt' ⊢; omega
      rw [invR_vAcc]
      simp only [invR, hcan, ↓reduceIte, ht, Nat.sub_self, Function.iterate_zero, id_eq, hacc]
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have hlt' : ¬ decodeTime a u < clockLimit a := by
        intro hc; exact absurd (decide_eq_true hc) hlt
      have ht : decodeTime a u = clockLimit a := by
        have := (isCanonical_eq_true_iff a u).mp hcan
        rcases this with ⟨t, c, ht', _, rfl⟩
        rw [decodeTime_encClocked a ht' c] at hlt' ⊢; omega
      rw [invR_vRej]
      simp only [invR, hcan, ↓reduceIte, ht, Nat.sub_self, Function.iterate_zero, id_eq]
      exact Bool.eq_false_iff.mpr hacc
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have hnotAcc : u ≠ vAcc a := by
        rintro rfl; simp_all
      rw [invR_vRej]
      simp [invR, hcan, hnotAcc]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨⟨hwb, rfl⟩, rfl⟩ := hbr
    have hnot : a ∉ SPACETM := hrej.resolve_left (by simp [hwb])
    rw [invR_vRej,
      invR_encClocked a (Nat.zero_le _) (by simpa using length_eSimCore_iterate_le a 0),
      Nat.sub_zero, coreStep_iterate_eq_raw]
    rw [coreAccepts_iterate_iff] at hnot
    exact Bool.eq_false_iff.mpr hnot

private theorem invR_preserved_simEdge {withBridge : Bool} {a : SPACETMInstance}
    (hrej : withBridge = false ∨ a ∉ SPACETM) {u v : List Bool}
    (h : simEdge withBridge a u v = true) : invR a u = invR a v := by
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact invR_preserved_dirEdge hrej h1
  · exact (invR_preserved_dirEdge hrej h2).symm

private theorem reachable_of_dirEdge {withBridge : Bool}
    {g : SuccinctGraphInstance} {a : SPACETMInstance} (hw : g.numBits = vertexWidth a)
    (hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      g.adj u v = simEdge withBridge a u v)
    {u v : List Bool} (hu : u.length = vertexWidth a) (hv : v.length = vertexWidth a)
    (he : dirEdge withBridge a u v = true) :
    g.toSimpleGraph.Reachable (BitString.ofList g.numBits u) (BitString.ofList g.numBits v) := by
  by_cases heq : BitString.ofList g.numBits u = BitString.ofList g.numBits v
  · rw [heq]
  · refine SimpleGraph.Adj.reachable ⟨heq, ?_⟩
    rw [BitString.ofFn_ofList (hw ▸ hu), BitString.ofFn_ofList (hw ▸ hv), hadj u v hu hv]
    simp [simEdge, he]

private theorem canonical_reaches_final {withBridge : Bool}
    {g : SuccinctGraphInstance} {a : SPACETMInstance} (hw : g.numBits = vertexWidth a)
    (hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      g.adj u v = simEdge withBridge a u v) :
    ∀ (d : ℕ) (t : ℕ) (c : SimCore), t + d = clockLimit a →
      (eSimCore c).length ≤ coreBound a →
      g.toSimpleGraph.Reachable
        (BitString.ofList g.numBits (encClocked a t c))
        (BitString.ofList g.numBits
          (if coreAccepts ((coreStep a)^[d] c) then vAcc a else vRej a)) := by
  intro d
  induction d with
  | zero =>
      intro t c ht hc
      have ht' : t = clockLimit a := by omega
      subst ht'
      have hdir : dirEdge withBridge a (encClocked a (clockLimit a) c)
          (if coreAccepts c then vAcc a else vRej a) = true := by
        simp only [dirEdge, dirEdgeCanon, isCanonical_encClocked a le_rfl hc, ↓reduceIte,
          decodeTime_encClocked a le_rfl c, decodeCore_encClocked a (clockLimit a) c,
          lt_irrefl, decide_false, Bool.false_eq_true]
        split_ifs <;> simp
      have hvlen : (if coreAccepts c then vAcc a else vRej a).length = vertexWidth a := by
        split_ifs <;> simp [length_vAcc, length_vRej]
      simp only [Function.iterate_zero, id_eq]
      exact reachable_of_dirEdge hw hadj (length_encClocked a _ hc) hvlen hdir
  | succ d ih =>
      intro t c ht hc
      have htlt : t < clockLimit a := by omega
      have hstep_dir : dirEdge withBridge a (encClocked a t c)
          (encClocked a (t + 1) (coreStep a c)) = true := by
        simp [dirEdge, dirEdgeCanon, isCanonical_encClocked a htlt.le hc,
          decodeTime_encClocked a htlt.le c, decodeCore_encClocked a t c, htlt]
      have h1 := reachable_of_dirEdge hw hadj (length_encClocked a t hc)
        (length_encClocked a (t + 1) (length_eSimCore_coreStep_le a hc)) hstep_dir
      have h2 := ih (t + 1) (coreStep a c) (by omega) (length_eSimCore_coreStep_le a hc)
      rw [Function.iterate_succ_apply]
      exact h1.trans h2

/-- `SuccinctSTConn` is `PSPACE`-hard by reduction from `SPACETM`. -/
theorem SuccinctSTConn_pspaceHard : PSPACEHard encSuccinctSTGraph SuccinctSTConn := by
  apply SPACETM.pspaceComplete.2.trans
  obtain ⟨cs, hcode, hsem⟩ := exists_simCircuitFamily false
  let f (a : SPACETMInstance) : SuccinctSTGraphInstance :=
    ⟨⟨vertexWidth a, ⟨2 * vertexWidth a, cs a⟩⟩,
      encClocked a 0 (coreInit a), vAcc a⟩
  have hf : ComputableInPolyTime f encSPACETMInstance encSuccinctSTGraph := by
    have hcb := computableInPolyTime_coreBound
    have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
    have htb : ComputableInPolyTime timeBits encSPACETMInstance encUnary := by
      unfold timeBits; fun_prop
    have hcw : ComputableInPolyTime coreWidth encSPACETMInstance encUnary := by
      unfold coreWidth; fun_prop
    have hvw : ComputableInPolyTime vertexWidth encSPACETMInstance encUnary := by
      unfold vertexWidth; fun_prop
    have h2w : ComputableInPolyTime (fun a : SPACETMInstance => 2 * vertexWidth a)
        encSPACETMInstance encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) hvw
    have hcirc : ComputableInPolyTime
        (fun a : SPACETMInstance => (⟨2 * vertexWidth a, cs a⟩ : Σ m,
          Circuit Boolean.signature m 1))
        encSPACETMInstance (Boolean.encCircuit 1) :=
      (h2w.prod hcode).of_enc_eq fun _ => rfl
    have hgraph : ComputableInPolyTime (fun a : SPACETMInstance => (f a).graph)
        encSPACETMInstance encSuccinctGraph :=
      encSuccinctGraph_mk_polyTime hvw hcirc
    have hvAcc : ComputableInPolyTime vAcc encSPACETMInstance encBits := by
      unfold vAcc
      exact ComputableInPolyTime.bitsCons (.const false)
        (ComputableInPolyTime.bitsCons (.const false)
          ((ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.unary_add' htb hcw)))
    have hcoreInit := computableInPolyTime_coreInit
    have hsrc : ComputableInPolyTime (fun a : SPACETMInstance => encClocked a 0 (coreInit a))
        encSPACETMInstance encBits := by
      unfold encClocked
      exact ComputableInPolyTime.bitsCons (.const true)
        (ComputableInPolyTime.bitsCons (.const false)
          (ComputableInPolyTime.bitsAppend
            (ComputableInPolyTime.bitsLow htb (.const 0))
            (ComputableInPolyTime.bitsPadWord hcb
              ((ComputableInPolyTime.of_eq (encIn := eSimCore) (encOut := encBits)
                fun _ => rfl).comp hcoreInit))))
    exact encSuccinctSTGraph_mk_polyTime hgraph hsrc hvAcc
  refine ⟨f, hf, fun a => ?_⟩
  have hinitLen : (eSimCore (coreInit a)).length ≤ coreBound a := by
    simpa using length_eSimCore_iterate_le a 0
  have hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      (f a).graph.adj u v = simEdge false a u v := fun u v hu hv => by
    have hraw : (f a).graph.rawAdj u v = simEdge false a u v := hsem a u v hu hv
    have hraw' : (f a).graph.rawAdj v u = simEdge false a v u := hsem a v u hv hu
    simp [SuccinctGraphInstance.adj, hraw, hraw', simEdge, Bool.or_comm]
  have hwf : (f a).WellFormed :=
    ⟨rfl, length_encClocked a 0 hinitLen, length_vAcc a⟩
  simp only [SuccinctSTConn, Set.mem_ofPred_eq, hwf, true_and]
  constructor
  · intro ha
    have hreach := canonical_reaches_final (withBridge := false) (g := (f a).graph) rfl hadj
      (clockLimit a) 0 (coreInit a) (zero_add _) hinitLen
    have hacc : coreAccepts ((coreStep a)^[clockLimit a] (coreInit a)) = true := by
      rw [coreStep_iterate_eq_raw]; exact (coreAccepts_iterate_iff a).mp ha
    simpa [f, hacc] using hreach
  · intro hreach
    have hinv : ∀ {x y : Fin (f a).graph.numBits → Bool},
        (f a).graph.toSimpleGraph.Reachable x y →
        invR a (List.ofFn x) = invR a (List.ofFn y) := by
      rintro x y ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
          have hsim : simEdge false a (List.ofFn x) (List.ofFn y) = true := by
            rw [← hadj _ _ (by simp [f]) (by simp [f])]; exact hxy.2
          exact (invR_preserved_simEdge (Or.inl rfl) hsim).trans ih
    have heq := hinv hreach
    rw [BitString.ofFn_ofList (length_encClocked a 0 hinitLen),
      BitString.ofFn_ofList (length_vAcc a),
      invR_encClocked a (Nat.zero_le _) hinitLen, invR_vAcc,
      Nat.sub_zero, coreStep_iterate_eq_raw] at heq
    exact (coreAccepts_iterate_iff a).mpr heq

/-- `SuccinctConn` is `PSPACE`-hard by reduction from `SPACETM`. -/
theorem SuccinctConn_pspaceHard : PSPACEHard encSuccinctGraph SuccinctConn := by
  apply SPACETM.pspaceComplete.2.trans
  obtain ⟨cs, hcode, hsem⟩ := exists_simCircuitFamily true
  let f (a : SPACETMInstance) : SuccinctGraphInstance :=
    ⟨vertexWidth a, ⟨2 * vertexWidth a, cs a⟩⟩
  have hf : ComputableInPolyTime f encSPACETMInstance encSuccinctGraph := by
    have hcb := computableInPolyTime_coreBound
    have hcfgB := SPACETMInstance.computableInPolyTime_cfgBudget
    have hvw : ComputableInPolyTime vertexWidth encSPACETMInstance encUnary := by
      unfold vertexWidth timeBits coreWidth; fun_prop
    have h2w : ComputableInPolyTime (fun a : SPACETMInstance => 2 * vertexWidth a)
        encSPACETMInstance encUnary :=
      ComputableInPolyTime.unary_mul' (.const 2) hvw
    have hcirc : ComputableInPolyTime
        (fun a : SPACETMInstance => (⟨2 * vertexWidth a, cs a⟩ : Σ m,
          Circuit Boolean.signature m 1))
        encSPACETMInstance (Boolean.encCircuit 1) :=
      (h2w.prod hcode).of_enc_eq fun _ => rfl
    exact encSuccinctGraph_mk_polyTime hvw hcirc
  refine ⟨f, hf, fun a => ?_⟩
  have hinitLen : (eSimCore (coreInit a)).length ≤ coreBound a := by
    simpa using length_eSimCore_iterate_le a 0
  have hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      (f a).adj u v = simEdge true a u v := fun u v hu hv => by
    have hraw : (f a).rawAdj u v = simEdge true a u v := hsem a u v hu hv
    have hraw' : (f a).rawAdj v u = simEdge true a v u := hsem a v u hv hu
    simp [SuccinctGraphInstance.adj, hraw, hraw', simEdge, Bool.or_comm]
  have hwf : (f a).WellFormed := rfl
  simp only [SuccinctConn, Set.mem_ofPred_eq, hwf, true_and]
  constructor
  · intro ha
    have hbridgeDir : dirEdge true a (encClocked a 0 (coreInit a)) (vRej a) = true := by
      simp [dirEdge]
    have hbridge := reachable_of_dirEdge (g := f a) rfl hadj
      (length_encClocked a 0 hinitLen) (length_vRej a) hbridgeDir
    have haccReach := canonical_reaches_final (withBridge := true) (g := f a) rfl hadj
      (clockLimit a) 0 (coreInit a) (zero_add _) hinitLen
    have hacc : coreAccepts ((coreStep a)^[clockLimit a] (coreInit a)) = true := by
      rw [coreStep_iterate_eq_raw]; exact (coreAccepts_iterate_iff a).mp ha
    simp only [hacc, ↓reduceIte] at haccReach
    have hAccRej : (f a).toSimpleGraph.Reachable
        (BitString.ofList (f a).numBits (vAcc a))
        (BitString.ofList (f a).numBits (vRej a)) :=
      haccReach.symm.trans hbridge
    have hall : ∀ u : Fin (f a).numBits → Bool,
        (f a).toSimpleGraph.Reachable u (BitString.ofList (f a).numBits (vRej a)) := fun u => by
      by_cases hcan : isCanonical a (List.ofFn u) = true
      · obtain ⟨t, c, ht, hc, heq⟩ := (isCanonical_eq_true_iff a (List.ofFn u)).mp hcan
        have hstep := canonical_reaches_final (withBridge := true) (g := f a) rfl hadj
          (clockLimit a - t) t c (by omega) hc
        rw [← heq, BitString.ofList_ofFn] at hstep
        split_ifs at hstep
        · exact hstep.trans hAccRej
        · exact hstep
      · by_cases hA : List.ofFn u = vAcc a
        · rw [← BitString.ofList_ofFn u, hA]; exact hAccRej
        · by_cases hR : List.ofFn u = vRej a
          · rw [← BitString.ofList_ofFn u, hR]
          · have hdir : dirEdge true a (List.ofFn u) (vRej a) = true := by
              simp [dirEdge, Bool.eq_false_iff.mpr hcan, hA, hR]
            simpa [BitString.ofList_ofFn] using
              reachable_of_dirEdge (g := f a) rfl hadj (by simp [f]) (length_vRej a) hdir
    exact ⟨fun u v => (hall u).trans (hall v).symm⟩
  · intro hconn
    by_contra hnot
    have hinv : ∀ {x y : Fin (f a).numBits → Bool},
        (f a).toSimpleGraph.Reachable x y →
        invR a (List.ofFn x) = invR a (List.ofFn y) := by
      rintro x y ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
          have hsim : simEdge true a (List.ofFn x) (List.ofFn y) = true := by
            rw [← hadj _ _ (by simp [f]) (by simp [f])]; exact hxy.2
          exact (invR_preserved_simEdge (Or.inr hnot) hsim).trans ih
    have hAR := hinv (hconn.preconnected
      (BitString.ofList (f a).numBits (vAcc a))
      (BitString.ofList (f a).numBits (vRej a)))
    rw [BitString.ofFn_ofList (length_vAcc a), BitString.ofFn_ofList (length_vRej a),
      invR_vAcc, invR_vRej] at hAR
    simp at hAR

end PSPACEHardness

/-! ### 4. PSPACE-Completeness Theorems -/

/-- **Undirected succinct graph $st$-connectivity is `PSPACE`-complete.** -/
theorem SuccinctSTConn_pspaceComplete : PSPACEComplete encSuccinctSTGraph SuccinctSTConn :=
  ⟨SuccinctSTConn_mem_PSPACE, SuccinctSTConn_pspaceHard⟩

/-- **Undirected succinct graph connectivity is `PSPACE`-complete.** -/
theorem SuccinctConn_pspaceComplete : PSPACEComplete encSuccinctGraph SuccinctConn :=
  ⟨SuccinctConn_mem_PSPACE, SuccinctConn_pspaceHard⟩

/-! ### 5. Non-Vacuity Witnesses -/

private def emptyGraphInstance : SuccinctGraphInstance :=
  ⟨1, ⟨2, ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ => Wire.gate 0⟩⟩⟩

example : emptyGraphInstance ∉ SuccinctConn := by
  rintro ⟨_, hconn⟩
  obtain ⟨w⟩ := hconn.preconnected (fun _ => false) (fun _ => true)
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) :=
    fun h => absurd (congrFun h 0) (by decide)
  have hstep : ∀ {u v : Fin 1 → Bool} (p : emptyGraphInstance.toSimpleGraph.Walk u v), u = v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ _ =>
        exfalso; have := hadj.2
        simp only [emptyGraphInstance, SuccinctGraphInstance.adj, SuccinctGraphInstance.rawAdj,
          Bool.or_eq_true] at this
        rcases this with h | h <;>
          (change (Program.empty.gate _).eval _ _ (Fin.last 0) = true at h;
           rw [Program.eval_gate_last] at h;
           change false = true at h;
           exact Bool.false_ne_true h)
  exact hne (hstep w)

end PaperLib.Computability.Complexity
