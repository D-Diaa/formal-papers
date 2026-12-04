module

public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
public import PaperLib.Computability.Complexity.PromiseCSP.PathGadget
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Balanced Height-5 Digraph Template Construction

This module defines the canonical first-order digraph language and vocabulary, standard encoded
digraph utilities, a computable enumeration of `(relation, coordinate)` pairs of a finite
relational vocabulary, and the loopless balanced height-5 template digraph
$\mathbf{D}'(\mathbf{S}) = \mathbf{D}(\mathbf{S}) \sqcup \mathbf{P}_4$ of
Bulín–Krokhin–Opršal / Barto–Bulín–Krokhin–Opršal, together with its structural edge and
functoriality lemmas, all proved under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.digraphLang`, `digraphEdge`, `digraphVocab`, `mkDigraphStruct`,
  `IsLoopless`: the relational language and vocabulary of finite digraphs.
- `PaperLib.Computability.PCSP.emptyDigraph`, `loopDigraph`, `emptyStruct`,
  `extractDigraphEdges`, `encodeDigraph`: standard encoded digraph utilities and polynomial-time
  edge extraction/encoding.
- `PaperLib.Computability.PCSP.pairOffset`, `numPairs`, `pairIndex`: computable bijection
  enumerating `(relation, coordinate)` pairs of a finite vocabulary `v`.
- `PaperLib.Computability.PCSP.DigraphVertex`, `DigraphEdge`, `digraphVertexStruct`: the loopless
  balanced height-5 digraph $\mathbf{D}'(\mathbf{S})$ associated with a relational structure
  $\mathbf{S}$.

## Main results

- `PaperLib.Computability.PCSP.digraphVertex_isLoopless`, `digraphVertex_edge_lvl`,
  `digraphVertexMap`: $\mathbf{D}'$ is loopless, height-5 leveled, and functorial on
  homomorphisms.
- `PaperLib.Computability.PCSP.digraphEdge_pInt_out`, `digraphEdge_pInt_in`,
  `digraphEdge_qInt_out`, `digraphEdge_qInt_in`: interior-component isolation of `pInt` and
  `qInt` vertices in $\mathbf{D}'(\mathbf{S})$.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint satisfaction*,
  Proc. STOC 2019, 602–613, doi:10.1145/3313276.3316300.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open FirstOrder Language Structure Cslib.Logic Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Digraph language, vocabulary, and encoded digraph helpers -/

/-- The first-order relational language of digraphs: a single binary relation symbol. -/
@[expose]
def digraphLang : FirstOrder.Language.{0, 0} where
  Functions _ := PEmpty
  Relations n := match n with | 2 => Unit | _ => PEmpty

instance instIsRelationalDigraphLang : digraphLang.IsRelational :=
  fun _ => ⟨PEmpty.elim⟩

/-- The unique binary relation symbol (directed edge) of `digraphLang`. -/
@[expose]
def digraphEdge : digraphLang.Relations 2 := ()

/-- The canonical 1-symbol vocabulary for `digraphLang`. -/
@[expose]
def digraphVocab : Vocabulary digraphLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, digraphEdge⟩
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => Fin.ext (by omega)
      right_inv := fun ⟨n, r⟩ => by
        cases n with
        | zero => exact PEmpty.elim r
        | succ n =>
          cases n with
          | zero => exact PEmpty.elim r
          | succ n =>
            cases n with
            | zero => cases r; rfl
            | succ n => exact PEmpty.elim r }

/-- Construct a `digraphLang.Structure` from a binary edge predicate `E`. -/
@[expose, instance_reducible]
def mkDigraphStruct (D : Type*) (E : D → D → Prop) : digraphLang.Structure D where
  funMap f := PEmpty.elim f
  RelMap {n} r x := match n, r, x with | 2, (), x => E (x 0) (x 1)

@[simp]
theorem relMap_mkDigraphStruct (D : Type*) (E : D → D → Prop) (x : Fin 2 → D) :
    (mkDigraphStruct D E).RelMap digraphEdge x ↔ E (x 0) (x 1) :=
  Iff.rfl

/-- A digraph structure is **loopless** if no vertex has a self-loop. -/
@[expose]
def IsLoopless (D : Type) [digraphLang.Structure D] : Prop :=
  ∀ d : D, ¬ RelMap digraphEdge (fun _ : Fin 2 => d)

/-- The empty encoded digraph (0 vertices). -/
@[expose]
def emptyDigraph : EncodedStructure := (0, [ [] ])

/-- The 1-vertex encoded digraph with a single self-loop. -/
@[expose]
def loopDigraph : EncodedStructure := (1, [ [true] ])

/-- The empty encoded structure over any vocabulary `v` (all nullary tables `false`). -/
@[expose]
def emptyStruct {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) : EncodedStructure :=
  (0, (List.finRange v.count).map fun i => List.replicate (0 ^ v.arity i) false)

/-- `emptyStruct v` is always a yes-instance of any PCSP template over `v`. -/
theorem emptyStruct_mem_yes {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B)) :
    emptyStruct v ∈ (pcspProblem v A B hAB).yes := by
  rw [mem_yes_pcspProblem]
  refine ⟨?_, ?_⟩
  · refine ⟨by simp [emptyStruct], fun i => ?_⟩
    dsimp only [emptyStruct]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_finRange,
      List.length_replicate]
    rfl
  · let := v.decode (emptyStruct v)
    refine ⟨⟨Fin.elim0, fun f => isEmptyElim f, fun {n} r x => ?_⟩⟩
    intro hrel
    rw [v.relMap_decode] at hrel
    have htbl : v.table (emptyStruct v) ⟨n, r⟩ =
        List.replicate (0 ^ v.arity (v.symbol.symm ⟨n, r⟩)) false := by
      simp [Vocabulary.table, Vocabulary.index, emptyStruct]
    rw [htbl] at hrel
    have hfalse : (List.replicate (0 ^ v.arity (v.symbol.symm ⟨n, r⟩)) false).getD
        (tupleIndex x) false = false := by
      by_cases hlt :
          tupleIndex x < (List.replicate (0 ^ v.arity (v.symbol.symm ⟨n, r⟩)) false).length
      · rw [List.getD_eq_getElem _ _ hlt, List.getElem_replicate]
      · exact List.getD_eq_default _ false (Nat.le_of_not_lt hlt)
    rw [hfalse] at hrel
    exact (Bool.false_ne_true hrel).elim

/-- `emptyDigraph` is always a yes-instance of any digraph PCSP template. -/
theorem emptyDigraph_mem_yes {D₁ D₂ : Type} [digraphLang.Structure D₁] [digraphLang.Structure D₂]
    (hD : Nonempty (D₁ →[digraphLang] D₂)) :
    emptyDigraph ∈ (pcspProblem digraphVocab D₁ D₂ hD).yes := by
  have heq : emptyDigraph = emptyStruct digraphVocab := by
    change ((0 : ℕ), [ [] ]) = (0, [ List.replicate (0 ^ 2) false ])
    rfl
  rw [heq]
  exact emptyStruct_mem_yes digraphVocab hD

/-- `loopDigraph` is a no-instance of any digraph PCSP template with loopless `D₂`. -/
theorem loopDigraph_mem_no_of_isLoopless {D₁ D₂ : Type} [digraphLang.Structure D₁]
    [digraphLang.Structure D₂] (hD : Nonempty (D₁ →[digraphLang] D₂))
    (hloop : IsLoopless D₂) :
    loopDigraph ∈ (pcspProblem digraphVocab D₁ D₂ hD).no := by
  rw [mem_no_pcspProblem]
  refine ⟨⟨by simp [loopDigraph, digraphVocab], fun i => ?_⟩, ?_⟩
  · fin_cases i
    change ([true] : List Bool).length = 1 ^ 2
    norm_num
  · let := digraphVocab.decode loopDigraph
    refine ⟨fun f => ?_⟩
    let z : Fin loopDigraph.1 := ⟨0, Nat.zero_lt_one⟩
    have hrel : (digraphVocab.decode loopDigraph).RelMap digraphEdge (fun _ : Fin 2 => z) := by
      have hd := digraphVocab.relMap_decode loopDigraph digraphEdge (fun _ : Fin 2 => z)
      rw [hd]
      have hti : tupleIndex (fun _ : Fin 2 => z) = 0 := by
        simp [tupleIndex_apply, z]
      rw [hti]
      rfl
    have hmap := f.map_rel digraphEdge (fun _ : Fin 2 => z) hrel
    exact hloop (f z) (by simpa [Function.comp_def] using hmap)

/-- Extract the edge list `(u, w)` of an encoded digraph `g`. -/
def extractDigraphEdges (g : EncodedStructure) : List (ℕ × ℕ) :=
  ((List.range (g.1 * g.1)).filter fun idx => (g.2.getD 0 []).getD idx false).map
    fun idx => (idx % g.1, idx / g.1)

theorem extractDigraphEdges_lt {g : EncodedStructure} {e : ℕ × ℕ}
    (he : e ∈ extractDigraphEdges g) : e.1 < g.1 ∧ e.2 < g.1 := by
  unfold extractDigraphEdges at he
  rw [List.mem_map] at he
  rcases he with ⟨idx, hidx, rfl⟩
  rw [List.mem_filter] at hidx
  have hlt := List.mem_range.mp hidx.1
  have hpos : 0 < g.1 := by
    by_contra h0
    have hg0 : g.1 = 0 := by omega
    rw [hg0] at hlt; omega
  exact ⟨Nat.mod_lt _ hpos, Nat.div_lt_of_lt_mul hlt⟩

theorem mem_extractDigraphEdges_iff {g : EncodedStructure} (x : Fin 2 → Fin g.1) :
    ((x 0).val, (x 1).val) ∈ extractDigraphEdges g ↔
      (digraphVocab.decode g).RelMap digraphEdge x := by
  rw [digraphVocab.relMap_decode]
  have htbl : digraphVocab.table g ⟨2, digraphEdge⟩ = g.2.getD 0 [] := rfl
  rw [htbl]
  have hti : tupleIndex x = (x 0).val + (x 1).val * g.1 := by
    simp [tupleIndex_apply, Fin.sum_univ_two]
  have hlt : tupleIndex x < g.1 * g.1 := by
    have := tupleIndex_lt x; simpa [sq] using this
  have hmod : tupleIndex x % g.1 = (x 0).val := by
    rw [hti, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (x 0).isLt]
  have hdiv : tupleIndex x / g.1 = (x 1).val := by
    have hpos : 0 < g.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
    rw [hti, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (x 0).isLt, Nat.zero_add]
  unfold extractDigraphEdges
  rw [List.mem_map]
  constructor
  · rintro ⟨idx, hidx, hpair⟩
    rw [List.mem_filter] at hidx
    have h1 : idx % g.1 = (x 0).val := congrArg Prod.fst hpair
    have h2 : idx / g.1 = (x 1).val := congrArg Prod.snd hpair
    have hEq : idx = tupleIndex x := by
      have := Nat.mod_add_div idx g.1
      rw [h1, h2] at this
      rw [hti, ← this, Nat.mul_comm]
    rw [← hEq]; exact hidx.2
  · intro hget
    exact ⟨tupleIndex x, List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hget⟩,
      Prod.ext hmod hdiv⟩

/-- Encode a digraph `(V, edges)` into an `EncodedStructure` over `digraphVocab`. -/
@[expose]
def encodeDigraph (V : ℕ) (edges : List (ℕ × ℕ)) : EncodedStructure :=
  (V, [ (List.range (V * V)).map fun idx =>
    edges.any fun e => (e.1 == idx % V) && (e.2 == idx / V) ])

theorem wellFormed_encodeDigraph (V : ℕ) (edges : List (ℕ × ℕ)) :
    digraphVocab.WellFormed (encodeDigraph V edges) := by
  refine ⟨by simp [encodeDigraph, digraphVocab], fun i => ?_⟩
  fin_cases i
  change ((List.range (V * V)).map _).length = V ^ 2
  rw [List.length_map, List.length_range, sq]

theorem relMap_decode_encodeDigraph {V : ℕ} {edges : List (ℕ × ℕ)} (x : Fin 2 → Fin V) :
    (digraphVocab.decode (encodeDigraph V edges)).RelMap digraphEdge x ↔
      ((x 0).val, (x 1).val) ∈ edges := by
  have hdec : (digraphVocab.decode (encodeDigraph V edges)).RelMap digraphEdge x ↔
      (digraphVocab.table (encodeDigraph V edges) ⟨2, digraphEdge⟩).getD (tupleIndex x) false =
        true :=
    digraphVocab.relMap_decode (encodeDigraph V edges) digraphEdge x
  rw [hdec]
  have htbl : digraphVocab.table (encodeDigraph V edges) ⟨2, digraphEdge⟩ =
      (List.range (V * V)).map (fun idx =>
        edges.any fun e => (e.1 == idx % V) && (e.2 == idx / V)) := rfl
  rw [htbl]
  have hti : tupleIndex x = (x 0).val + (x 1).val * V := by
    simp [tupleIndex_apply, Fin.sum_univ_two]
  have hlt : tupleIndex x < V * V := by
    have := tupleIndex_lt x; simpa [sq] using this
  have hmod : tupleIndex x % V = (x 0).val := by
    rw [hti, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (x 0).isLt]
  have hdiv : tupleIndex x / V = (x 1).val := by
    have hpos : 0 < V := Nat.lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
    rw [hti, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (x 0).isLt, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  simp only [hmod, hdiv, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have : e = ((x 0).val, (x 1).val) := Prod.ext h1 h2
    rwa [← this]
  · intro hmem
    exact ⟨((x 0).val, (x 1).val), hmem, rfl, rfl⟩

/-- Polynomial-time computability of fixed unary exponentiation `n ↦ n ^ k`. -/
theorem computableInPolyTime_unary_pow (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ k) encUnary encUnary := by
  induction k with
  | zero => exact const 1
  | succ k ih =>
    simpa only [Nat.pow_succ] using unary_mul' ih id'

/-- Polynomial-time computability of `extractDigraphEdges`. -/
theorem computableInPolyTime_extractDigraphEdges :
    ComputableInPolyTime extractDigraphEdges encStructure
      (encList (encPair encUnary encUnary)) := by
  unfold extractDigraphEdges
  have hV : ComputableInPolyTime (fun g : EncodedStructure => g.1) encStructure encUnary :=
    fst encUnary (encList encBits)
  have htbl : ComputableInPolyTime (fun g : EncodedStructure => g.2.getD 0 [])
      encStructure encBits :=
    (listGetDWithInput (snd encUnary (encList encBits)) (const 0) []).of_enc_eq
      fun _ => rfl
  have hfilt : ComputableInPolyTime
      (fun g : EncodedStructure =>
        (List.range (g.1 * g.1)).filter fun idx => (g.2.getD 0 []).getD idx false)
      encStructure (encList encUnary) :=
    filterWithInput (unary_range' (unary_mul' hV hV))
      (bitsGetDWithInput (htbl.comp (fst encStructure encUnary)) (snd encStructure encUnary) false)
  exact mapWithInput hfilt
    ((unary_mod' (snd encStructure encUnary) (hV.comp (fst encStructure encUnary))).prod
      (unary_div' (snd encStructure encUnary) (hV.comp (fst encStructure encUnary))))

/-- Polynomial-time computability of `encodeDigraph`. -/
theorem computableInPolyTime_encodeDigraph :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => encodeDigraph p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) encStructure := by
  unfold encodeDigraph
  let encP := encPair encUnary (encList (encPair encUnary encUnary))
  have hV : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encP encUnary := fst _ _
  have hedges : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2)
      encP (encList (encPair encUnary encUnary)) := snd _ _
  let encR := encPair encP encUnary
  have hany : ComputableInPolyTime
      (fun r : (ℕ × List (ℕ × ℕ)) × ℕ =>
        r.1.2.any fun e => (e.1 == r.2 % r.1.1) && (e.2 == r.2 / r.1.1))
      encR encBool :=
    anyWithInput (hedges.comp (fst _ _))
      (bool_and'
        (unary_beq ((fst _ _).comp (snd _ _))
          (unary_mod' ((snd _ _).comp (fst _ _)) (hV.comp ((fst _ _).comp (fst _ _)))))
        (unary_beq ((snd _ _).comp (snd _ _))
          (unary_div' ((snd _ _).comp (fst _ _)) (hV.comp ((fst _ _).comp (fst _ _))))))
  have hbits : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        (List.range (p.1 * p.1)).map fun idx =>
          p.2.any fun e => (e.1 == idx % p.1) && (e.2 == idx / p.1))
      encP encBits :=
    (bits_encList_polyTime encBool).2.comp
      (mapWithInput (unary_range' (unary_mul' hV hV)) hany)
  exact hV.prod (cons' hbits (const []))

/-! ### Computable enumeration of `(relation, coordinate)` pairs -/

/-- Prefix sum of relation arities up to symbol index `i`. -/
@[expose]
def pairOffset {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (i : ℕ) : ℕ :=
  ((List.finRange v.count).take i).foldl (fun acc k => acc + v.arity k) 0

/-- Total number of `(relation, coordinate)` pairs `∑ i, v.arity i`. -/
@[expose]
def numPairs {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) : ℕ :=
  pairOffset v v.count

private theorem pairOffset_zero {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    pairOffset v 0 = 0 := rfl

private theorem pairOffset_succ {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {i : ℕ} (hi : i < v.count) :
    pairOffset v (i + 1) = pairOffset v i + v.arity ⟨i, hi⟩ := by
  unfold pairOffset
  have hlen : i < (List.finRange v.count).length := by simp [hi]
  have htake : (List.finRange v.count).take (i + 1) =
      (List.finRange v.count).take i ++ [ (List.finRange v.count)[i] ] :=
    List.take_succ_eq_append_getElem hlen
  rw [htake, List.foldl_append]
  simp

private theorem pairOffset_mono {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ v.count) :
    pairOffset v i ≤ pairOffset v j := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : m < v.count := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hj
    rw [pairOffset_succ v hm']
    exact (ih (Nat.le_of_lt hm')).trans (Nat.le_add_right _ _)

/-- Computable index in `Fin (numPairs v)` for a `(relation, coordinate)` pair `(i, j)`. -/
@[expose]
def pairIndex {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (i : Fin v.count) (j : Fin (v.arity i)) : Fin (numPairs v) :=
  ⟨pairOffset v i.val + j.val, by
    have h1 : pairOffset v i.val + j.val < pairOffset v (i.val + 1) := by
      rw [pairOffset_succ v i.isLt]; exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h1 (pairOffset_mono v i.isLt (le_refl _))⟩

theorem pairIndex_injective {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {i₁ i₂ : Fin v.count} {j₁ : Fin (v.arity i₁)} {j₂ : Fin (v.arity i₂)}
    (h : pairIndex v i₁ j₁ = pairIndex v i₂ j₂) :
    i₁ = i₂ ∧ j₁.val = j₂.val := by
  have hv : pairOffset v i₁.val + j₁.val = pairOffset v i₂.val + j₂.val :=
    congrArg Fin.val h
  by_cases hlt : i₁.val < i₂.val
  · exfalso
    have h1 : pairOffset v i₁.val + j₁.val < pairOffset v (i₁.val + 1) := by
      rw [pairOffset_succ v i₁.isLt]; exact Nat.add_lt_add_left j₁.isLt _
    have h2 : pairOffset v (i₁.val + 1) ≤ pairOffset v i₂.val :=
      pairOffset_mono v hlt (Nat.le_of_lt i₂.isLt)
    omega
  · by_cases hgt : i₂.val < i₁.val
    · exfalso
      have h1 : pairOffset v i₂.val + j₂.val < pairOffset v (i₂.val + 1) := by
        rw [pairOffset_succ v i₂.isLt]; exact Nat.add_lt_add_left j₂.isLt _
      have h2 : pairOffset v (i₂.val + 1) ≤ pairOffset v i₁.val :=
        pairOffset_mono v hgt (Nat.le_of_lt i₁.isLt)
      omega
    · have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi; exact ⟨rfl, by omega⟩

theorem pairIndex_surjective {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (c : Fin (numPairs v)) :
    ∃ (i : Fin v.count) (j : Fin (v.arity i)), pairIndex v i j = c := by
  suffices h : ∀ k ≤ v.count, c.val < pairOffset v k →
      ∃ (i : Fin v.count) (j : Fin (v.arity i)), pairIndex v i j = c from
    h v.count le_rfl c.isLt
  intro k
  induction k with
  | zero => intro _ hc; rw [pairOffset_zero] at hc; omega
  | succ k ih =>
    intro hk hc
    have hlt : k < v.count := by omega
    by_cases hprev : c.val < pairOffset v k
    · exact ih (by omega) hprev
    · rw [pairOffset_succ v hlt] at hc
      refine ⟨⟨k, hlt⟩, ⟨c.val - pairOffset v k, by omega⟩, Fin.ext ?_⟩
      dsimp [pairIndex]; omega

/-! ### The balanced height-5 digraph `D'(S) = D(S) ⊔ P_4` -/

/-- Positive-arity relational tuples of a structure `S` over vocabulary `v`. -/
abbrev PosRel {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (S : Type) [L.Structure S] :=
  Σ i : Fin v.count, { t : Fin (v.arity i) → S // 1 ≤ v.arity i ∧ RelMap (v.symbol i).2 t }

/-- Ordered pairs `(fst, snd)` of distinct `(relation, coordinate)` indices in `Fin (numPairs v)`
with `fst < snd`. -/
@[ext] structure QPair {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) : Type where
  /-- Smaller `(relation, coordinate)` index. -/
  fst : Fin (numPairs v)
  /-- Larger `(relation, coordinate)` index. -/
  snd : Fin (numPairs v)
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

private instance instFintypeQPair {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) :
    Fintype (QPair v) :=
  Fintype.ofEquiv { p : Fin (numPairs v) × Fin (numPairs v) // p.1 < p.2 }
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun q => ⟨(q.fst, q.snd), q.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Vertices of the balanced height-5 digraph $\mathbf{D}'(\mathbf{S}) =
\mathbf{D}(\mathbf{S}) \sqcup \mathbf{P}_4$. -/
inductive DigraphVertex {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (S : Type) [L.Structure S] : Type
  | dom (a : S)
  | rel (r : PosRel v S)
  | pInt (r : PosRel v S) (j : Fin (v.arity r.1)) (k : Fin (10 * numPairs v + 16))
  | qInt (a : S) (r : PosRel v S) (q : QPair v)
      (x y : Fin (10 * numPairs v + 16))
      (hlvl : (gadgetPath (numPairs v) q.fst).lvl (x.val + 1) =
              (gadgetPath (numPairs v) q.snd).lvl (y.val + 1))
  | p4 (ℓ : Fin 5)

/-- Canonical level in `{0, …, 5}` of a vertex of `DigraphVertex v S`. -/
@[expose]
def dgLvl {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S] :
    DigraphVertex v S → ℕ
  | .dom _ => 0
  | .rel _ => 5
  | .pInt r j k => (gadgetPath (numPairs v) (pairIndex v r.1 j)).lvl (k.val + 1)
  | .qInt _ _ q x _ _ => (gadgetPath (numPairs v) q.fst).lvl (x.val + 1)
  | .p4 ℓ => ℓ.val

@[simp] theorem dgLvl_dom {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (a : S) : dgLvl (v := v) (.dom a) = 0 := rfl

@[simp] theorem dgLvl_rel {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (r : PosRel v S) : dgLvl (.rel r) = 5 := rfl

@[simp] theorem dgLvl_pInt {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (r : PosRel v S) (j : Fin (v.arity r.1)) (k : Fin (10 * numPairs v + 16)) :
    dgLvl (.pInt r j k) = (gadgetPath (numPairs v) (pairIndex v r.1 j)).lvl (k.val + 1) := rfl

@[simp] theorem dgLvl_qInt {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (a : S) (r : PosRel v S) (q : QPair v)
    (x y : Fin (10 * numPairs v + 16)) (hl : (gadgetPath (numPairs v) q.fst).lvl (x.val + 1) =
      (gadgetPath (numPairs v) q.snd).lvl (y.val + 1)) :
    dgLvl (.qInt a r q x y hl) = (gadgetPath (numPairs v) q.fst).lvl (x.val + 1) := rfl

@[simp] theorem dgLvl_p4 {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (ℓ : Fin 5) : dgLvl (v := v) (S := S) (.p4 ℓ) = ℓ.val := rfl

theorem pairIndex_val {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (i : Fin v.count) (j : Fin (v.arity i)) :
    (pairIndex v i j).val = pairOffset v i.val + j.val := rfl

/-- Embedding of vertex `i ≤ 10 * numPairs v + 17` of path `P(r, j)` into `DigraphVertex v S`. -/
def pVert {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (r : PosRel v S) (j : Fin (v.arity r.1)) (i : ℕ) : DigraphVertex v S :=
  if i = 0 then .dom (r.2.1 j)
  else if h : i < 10 * numPairs v + 17 then .pInt r j ⟨i - 1, by omega⟩
  else .rel r

theorem pVert_zero {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (r : PosRel v S) (j : Fin (v.arity r.1)) :
    pVert r j 0 = .dom (r.2.1 j) := by
  simp [pVert]

theorem pVert_last {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (r : PosRel v S) (j : Fin (v.arity r.1)) :
    pVert r j (10 * numPairs v + 17) = .rel r := by
  simp [pVert]

theorem pVert_interior {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (r : PosRel v S) (j : Fin (v.arity r.1)) {i : ℕ}
    (h0 : 0 < i) (hL : i < 10 * numPairs v + 17) :
    pVert r j i = .pInt r j ⟨i - 1, by omega⟩ := by
  have hne : i ≠ 0 := by omega
  simp [pVert, hne, hL]

theorem pVert_injective {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (r : PosRel v S) (j : Fin (v.arity r.1)) {a b : ℕ}
    (ha : a ≤ 10 * numPairs v + 17) (hb : b ≤ 10 * numPairs v + 17)
    (h : pVert r j a = pVert r j b) : a = b := by
  unfold pVert at h
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · omega
    · by_cases hbL : b < 10 * numPairs v + 17 <;>
        simp only [ha0, hb0, hbL, ↓reduceIte, ↓reduceDIte] at h <;> cases h
  · by_cases haL : a < 10 * numPairs v + 17
    · by_cases hb0 : b = 0
      · simp only [ha0, haL, hb0, ↓reduceIte, ↓reduceDIte] at h; cases h
      · by_cases hbL : b < 10 * numPairs v + 17
        · simp only [ha0, haL, hb0, hbL, ↓reduceIte, ↓reduceDIte] at h
          injection h with _ _ hk
          have hval : a - 1 = b - 1 := congrArg Fin.val hk
          omega
        · simp only [ha0, haL, hb0, hbL, ↓reduceIte, ↓reduceDIte] at h; cases h
    · by_cases hb0 : b = 0
      · simp only [ha0, haL, hb0, ↓reduceIte, ↓reduceDIte] at h; cases h
      · by_cases hbL : b < 10 * numPairs v + 17
        · simp only [ha0, haL, hb0, hbL, ↓reduceIte, ↓reduceDIte] at h; cases h
        · omega

/-- Embedding of a level-matched vertex pair `(i, j)` of `P(q.1) × P(q.2)` into
`DigraphVertex v S`. -/
def qVert {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (a : S) (r : PosRel v S) (q : QPair v) (i j : ℕ)
    (hi : i ≤ 10 * numPairs v + 17) (hj : j ≤ 10 * numPairs v + 17)
    (hlvl : (gadgetPath (numPairs v) q.fst).lvl i = (gadgetPath (numPairs v) q.snd).lvl j) :
    DigraphVertex v S :=
  if h0 : i = 0 then .dom a
  else if hL : i = 10 * numPairs v + 17 then .rel r
  else
    have hj0 : 0 < j := by
      have hP1 := gadgetPath_isBalanced5 (numPairs v) q.fst
      have hP2 := gadgetPath_isBalanced5 (numPairs v) q.snd
      rw [OrientedPath.isBalanced5_iff] at hP1 hP2
      rw [gadgetPath_len] at hP1 hP2
      have h1 := (hP1.2.2.2.1 i (by omega) (by omega)).1
      by_contra hjz
      have hje : j = 0 := by omega
      rw [hje, hP2.2.1] at hlvl; omega
    have hjL : j < 10 * numPairs v + 17 := by
      have hP1 := gadgetPath_isBalanced5 (numPairs v) q.fst
      have hP2 := gadgetPath_isBalanced5 (numPairs v) q.snd
      rw [OrientedPath.isBalanced5_iff] at hP1 hP2
      rw [gadgetPath_len] at hP1 hP2
      have h1 := (hP1.2.2.2.1 i (by omega) (by omega)).2
      by_contra hjge
      have hje : j = 10 * numPairs v + 17 := by omega
      rw [hje, hP2.2.2.1] at hlvl; omega
    .qInt a r q ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by
      have hi1 : i - 1 + 1 = i := by omega
      have hj1 : j - 1 + 1 = j := by omega
      rw [hi1, hj1]; exact hlvl)

theorem qVert_zero {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (a : S) (r : PosRel v S) (q : QPair v) {j : ℕ}
    (hj : j ≤ 10 * numPairs v + 17)
    (hlvl : (gadgetPath (numPairs v) q.fst).lvl 0 = (gadgetPath (numPairs v) q.snd).lvl j) :
    qVert a r q 0 j (Nat.zero_le _) hj hlvl = .dom a := by
  simp [qVert]

theorem qVert_last {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (a : S) (r : PosRel v S) (q : QPair v) {j : ℕ}
    (hj : j ≤ 10 * numPairs v + 17)
    (hlvl : (gadgetPath (numPairs v) q.fst).lvl (10 * numPairs v + 17) =
      (gadgetPath (numPairs v) q.snd).lvl j) :
    qVert a r q (10 * numPairs v + 17) j le_rfl hj hlvl = .rel r := by
  simp [qVert]

theorem qVert_interior {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (a : S) (r : PosRel v S) (q : QPair v) {i j : ℕ}
    (hi0 : i ≠ 0) (hiL : i ≠ 10 * numPairs v + 17)
    (hi : i ≤ 10 * numPairs v + 17) (hj : j ≤ 10 * numPairs v + 17)
    (hlvl : (gadgetPath (numPairs v) q.fst).lvl i = (gadgetPath (numPairs v) q.snd).lvl j) :
    ∃ (hj0 : 0 < j) (hjL : j < 10 * numPairs v + 17),
      qVert a r q i j hi hj hlvl = .qInt a r q ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩
        (by rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]; exact hlvl) := by
  have hP1 := gadgetPath_isBalanced5 (numPairs v) q.fst
  have hP2 := gadgetPath_isBalanced5 (numPairs v) q.snd
  rw [OrientedPath.isBalanced5_iff] at hP1 hP2
  rw [gadgetPath_len] at hP1 hP2
  have hj0 : 0 < j := by
    have h1 := (hP1.2.2.2.1 i (by omega) (by omega)).1
    by_contra hjz
    have hje : j = 0 := by omega
    rw [hje, hP2.2.1] at hlvl; omega
  have hjL : j < 10 * numPairs v + 17 := by
    have h1 := (hP1.2.2.2.1 i (by omega) (by omega)).2
    by_contra hjge
    have hje : j = 10 * numPairs v + 17 := by omega
    rw [hje, hP2.2.2.1] at hlvl; omega
  refine ⟨hj0, hjL, ?_⟩
  unfold qVert
  simp only [hi0, hiL, ↓reduceDIte]

theorem qVert_injective {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] (a : S) (r : PosRel v S) (q : QPair v) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ ≤ 10 * numPairs v + 17) (ha₂ : a₂ ≤ 10 * numPairs v + 17)
    (hb₁ : b₁ ≤ 10 * numPairs v + 17) (hb₂ : b₂ ≤ 10 * numPairs v + 17)
    (hl₁ : (gadgetPath (numPairs v) q.fst).lvl a₁ = (gadgetPath (numPairs v) q.snd).lvl b₁)
    (hl₂ : (gadgetPath (numPairs v) q.fst).lvl a₂ = (gadgetPath (numPairs v) q.snd).lvl b₂)
    (h : qVert a r q a₁ b₁ ha₁ hb₁ hl₁ = qVert a r q a₂ b₂ ha₂ hb₂ hl₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hP1 := gadgetPath_isBalanced5 (numPairs v) q.fst
  have hP2 := gadgetPath_isBalanced5 (numPairs v) q.snd
  rw [OrientedPath.isBalanced5_iff] at hP1 hP2
  rw [gadgetPath_len] at hP1 hP2
  unfold qVert at h
  by_cases h1 : a₁ = 0
  · by_cases h2 : a₂ = 0
    · subst h1; subst h2
      have hb1 : b₁ = 0 := by
        by_contra hb; rw [hP1.2.1] at hl₁
        by_cases hlt : b₁ < 10 * numPairs v + 17
        · have := (hP2.2.2.2.1 b₁ (by omega) hlt).1; omega
        · have hEq : b₁ = 10 * numPairs v + 17 := by omega
          rw [hEq, hP2.2.2.1] at hl₁; omega
      have hb2 : b₂ = 0 := by
        by_contra hb; rw [hP1.2.1] at hl₂
        by_cases hlt : b₂ < 10 * numPairs v + 17
        · have := (hP2.2.2.2.1 b₂ (by omega) hlt).1; omega
        · have hEq : b₂ = 10 * numPairs v + 17 := by omega
          rw [hEq, hP2.2.2.1] at hl₂; omega
      exact ⟨rfl, hb1.trans hb2.symm⟩
    · by_cases h3 : a₂ = 10 * numPairs v + 17 <;>
        simp only [h1, h2, h3, ↓reduceDIte] at h <;> cases h
  · by_cases h2 : a₁ = 10 * numPairs v + 17
    · by_cases h3 : a₂ = 0
      · simp only [h2, h3, ↓reduceDIte] at h; cases h
      · by_cases h4 : a₂ = 10 * numPairs v + 17
        · subst h2; subst h4
          have hb1 : b₁ = 10 * numPairs v + 17 := by
            by_contra hb; rw [hP1.2.2.1] at hl₁
            by_cases h0' : b₁ = 0
            · rw [h0', hP2.2.1] at hl₁; omega
            · have := (hP2.2.2.2.1 b₁ (by omega) (by omega)).2; omega
          have hb2 : b₂ = 10 * numPairs v + 17 := by
            by_contra hb; rw [hP1.2.2.1] at hl₂
            by_cases h0' : b₂ = 0
            · rw [h0', hP2.2.1] at hl₂; omega
            · have := (hP2.2.2.2.1 b₂ (by omega) (by omega)).2; omega
          exact ⟨rfl, hb1.trans hb2.symm⟩
        · simp only [h2, h3, h4, ↓reduceDIte] at h; cases h
    · by_cases h3 : a₂ = 0
      · simp only [h1, h2, h3, ↓reduceDIte] at h; cases h
      · by_cases h4 : a₂ = 10 * numPairs v + 17
        · simp only [h1, h2, h4, ↓reduceDIte] at h; cases h
        · simp only [h1, h2, h3, h4, ↓reduceDIte] at h
          injection h with _ _ _ hx hy
          have hxv : a₁ - 1 = a₂ - 1 := congrArg Fin.val hx
          have hyv : b₁ - 1 = b₂ - 1 := congrArg Fin.val hy
          have hb1_0 : 0 < b₁ := by
            by_contra hb; have hEq : b₁ = 0 := by omega
            have := (hP1.2.2.2.1 a₁ (by omega) (by omega)).1
            rw [hEq, hP2.2.1] at hl₁; omega
          have hb2_0 : 0 < b₂ := by
            by_contra hb; have hEq : b₂ = 0 := by omega
            have := (hP1.2.2.2.1 a₂ (by omega) (by omega)).1
            rw [hEq, hP2.2.1] at hl₂; omega
          exact ⟨by omega, by omega⟩

theorem dgLvl_pVert {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (r : PosRel v S) (j : Fin (v.arity r.1)) {i : ℕ} (hi : i ≤ 10 * numPairs v + 17) :
    dgLvl (pVert r j i) = (gadgetPath (numPairs v) (pairIndex v r.1 j)).lvl i := by
  have hP := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r.1 j)
  rw [OrientedPath.isBalanced5_iff] at hP
  rw [gadgetPath_len] at hP
  unfold pVert
  split_ifs with h0 hlt
  · subst h0; exact hP.2.1.symm
  · dsimp [dgLvl]; rw [show i - 1 + 1 = i by omega]
  · have hiL : i = 10 * numPairs v + 17 := by omega
    subst hiL; exact hP.2.2.1.symm

theorem dgLvl_qVert {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (a : S) (r : PosRel v S) (q : QPair v) {i j : ℕ}
    (hi : i ≤ 10 * numPairs v + 17) (hj : j ≤ 10 * numPairs v + 17)
    (hlvl : (gadgetPath (numPairs v) q.fst).lvl i = (gadgetPath (numPairs v) q.snd).lvl j) :
    dgLvl (qVert a r q i j hi hj hlvl) = (gadgetPath (numPairs v) q.fst).lvl i := by
  have hP := gadgetPath_isBalanced5 (numPairs v) q.fst
  rw [OrientedPath.isBalanced5_iff] at hP
  rw [gadgetPath_len] at hP
  unfold qVert
  split_ifs with h0 hL
  · subst h0; exact hP.2.1.symm
  · subst hL; exact hP.2.2.1.symm
  · dsimp [dgLvl]; rw [show i - 1 + 1 = i by omega]

/-- Directed edge relation of $\mathbf{D}'(\mathbf{S}) = \mathbf{D}(\mathbf{S}) \sqcup
\mathbf{P}_4$. -/
@[expose]
def DigraphEdge {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S]
    (u w : DigraphVertex v S) : Prop :=
  (∃ (r : PosRel v S) (j : Fin (v.arity r.1)) (i₁ i₂ : ℕ),
    i₁ ≤ 10 * numPairs v + 17 ∧ i₂ ≤ 10 * numPairs v + 17 ∧
    (gadgetPath (numPairs v) (pairIndex v r.1 j)).Edge i₁ i₂ ∧
    u = pVert r j i₁ ∧ w = pVert r j i₂) ∨
  (∃ (a : S) (r : PosRel v S) (q : QPair v) (i₁ i₂ j₁ j₂ : ℕ)
    (hi₁ : i₁ ≤ 10 * numPairs v + 17) (hi₂ : i₂ ≤ 10 * numPairs v + 17)
    (hj₁ : j₁ ≤ 10 * numPairs v + 17) (hj₂ : j₂ ≤ 10 * numPairs v + 17)
    (h₁ : (gadgetPath (numPairs v) q.fst).lvl i₁ = (gadgetPath (numPairs v) q.snd).lvl j₁)
    (h₂ : (gadgetPath (numPairs v) q.fst).lvl i₂ = (gadgetPath (numPairs v) q.snd).lvl j₂),
    (gadgetPath (numPairs v) q.fst).Edge i₁ i₂ ∧
    (gadgetPath (numPairs v) q.snd).Edge j₁ j₂ ∧
    u = qVert a r q i₁ j₁ hi₁ hj₁ h₁ ∧ w = qVert a r q i₂ j₂ hi₂ hj₂ h₂) ∨
  (∃ ℓ : Fin 4, u = .p4 ℓ.castSucc ∧ w = .p4 ℓ.succ)

/-- The `digraphLang.Structure` on `DigraphVertex v S`. -/
@[expose, instance_reducible]
def digraphVertexStruct {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (S : Type) [L.Structure S] : digraphLang.Structure (DigraphVertex v S) :=
  mkDigraphStruct (DigraphVertex v S) DigraphEdge

attribute [local instance] digraphVertexStruct

theorem digraphVertex_lvl_le_five {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L}
    {S : Type} [L.Structure S] (u : DigraphVertex v S) : dgLvl u ≤ 5 := by
  cases u with
  | dom _ => exact Nat.zero_le 5
  | rel _ => exact le_rfl
  | pInt r j k =>
    have hP := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r.1 j)
    rw [OrientedPath.isBalanced5_iff] at hP
    rw [gadgetPath_len] at hP
    have := (hP.2.2.2.1 (k.val + 1) (by omega) (by omega)).2; dsimp [dgLvl]; omega
  | qInt _ _ q x _ _ =>
    have hP := gadgetPath_isBalanced5 (numPairs v) q.fst
    rw [OrientedPath.isBalanced5_iff] at hP
    rw [gadgetPath_len] at hP
    have := (hP.2.2.2.1 (x.val + 1) (by omega) (by omega)).2; dsimp [dgLvl]; omega
  | p4 ℓ => dsimp [dgLvl]; omega

theorem digraphVertex_edge_lvl {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L}
    {S : Type} [L.Structure S] {u w : DigraphVertex v S} (he : DigraphEdge u w) :
    dgLvl w = dgLvl u + 1 := by
  rcases he with ⟨r, j, i₁, i₂, hi₁, hi₂, hedge, rfl, rfl⟩ |
      ⟨a, r, q, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, hedge, _, rfl, rfl⟩ |
      ⟨ℓ, rfl, rfl⟩
  · rw [dgLvl_pVert r j hi₁, dgLvl_pVert r j hi₂]
    exact (gadgetPath_isBalanced5 _ _).lvl_edge hedge
  · rw [dgLvl_qVert a r q hi₁ hj₁ h₁, dgLvl_qVert a r q hi₂ hj₂ h₂]
    exact (gadgetPath_isBalanced5 _ _).lvl_edge hedge
  · rfl

/-- `DigraphVertex v S` is always loopless. -/
theorem digraphVertex_isLoopless {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (S : Type) [L.Structure S] : IsLoopless (DigraphVertex v S) := by
  intro u hu
  have h := digraphVertex_edge_lvl (v := v) (S := S) hu
  dsimp only at h; omega

/-- Predicate identifying vertices belonging to the disjoint `P_4` component. -/
@[expose]
def IsP4Vertex {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type} [L.Structure S] :
    DigraphVertex v S → Prop
  | .p4 _ => True
  | _ => False

theorem isP4Vertex_iff_of_edge {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L}
    {S : Type} [L.Structure S] {u w : DigraphVertex v S} (he : DigraphEdge u w) :
    IsP4Vertex u ↔ IsP4Vertex w := by
  rcases he with ⟨r, j, i₁, i₂, _, _, _, rfl, rfl⟩ |
      ⟨a, r, q, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, _, _, rfl, rfl⟩ |
      ⟨ℓ, rfl, rfl⟩
  · have h1 : ¬ IsP4Vertex (pVert r j i₁) := by unfold pVert; split_ifs <;> simp [IsP4Vertex]
    have h2 : ¬ IsP4Vertex (pVert r j i₂) := by unfold pVert; split_ifs <;> simp [IsP4Vertex]
    exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  · have h1 : ¬ IsP4Vertex (qVert a r q i₁ j₁ hi₁ hj₁ h₁) := by
      unfold qVert; split_ifs <;> simp [IsP4Vertex]
    have h2 : ¬ IsP4Vertex (qVert a r q i₂ j₂ hi₂ hj₂ h₂) := by
      unfold qVert; split_ifs <;> simp [IsP4Vertex]
    exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  · simp [IsP4Vertex]

/-- Any outgoing edge from a `pInt` vertex stays inside the same `P(r, j)` path. -/
theorem digraphEdge_pInt_out {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] {r : PosRel v S} {j : Fin (v.arity r.1)}
    {k : Fin (10 * numPairs v + 16)} {w : DigraphVertex v S}
    (he : DigraphEdge (.pInt r j k) w) :
    ∃ i₂, i₂ ≤ 10 * numPairs v + 17 ∧
      (gadgetPath (numPairs v) (pairIndex v r.1 j)).Edge (k.val + 1) i₂ ∧
      w = pVert r j i₂ := by
  rcases he with ⟨r₀, j₀, i₁, i₂, hi₁, hi₂, hedge, h1, h2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, h1, _⟩
  · unfold pVert at h1
    by_cases ha : i₁ = 0
    · simp only [ha, ↓reduceIte] at h1; cases h1
    · by_cases hb : i₁ < 10 * numPairs v + 17
      · simp only [ha, hb, ↓reduceIte, ↓reduceDIte] at h1
        cases h1
        refine ⟨i₂, hi₂, ?_, h2⟩
        simpa only [show i₁ - 1 + 1 = i₁ by omega] using hedge
      · simp only [ha, hb, ↓reduceIte, ↓reduceDIte] at h1; cases h1
  · unfold qVert at h1; split_ifs at h1
  · cases h1

/-- Any incoming edge into a `pInt` vertex stays inside the same `P(r, j)` path. -/
theorem digraphEdge_pInt_in {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] {r : PosRel v S} {j : Fin (v.arity r.1)}
    {k : Fin (10 * numPairs v + 16)} {u : DigraphVertex v S}
    (he : DigraphEdge u (.pInt r j k)) :
    ∃ i₁, i₁ ≤ 10 * numPairs v + 17 ∧
      (gadgetPath (numPairs v) (pairIndex v r.1 j)).Edge i₁ (k.val + 1) ∧
      u = pVert r j i₁ := by
  rcases he with ⟨r₀, j₀, i₁, i₂, hi₁, hi₂, hedge, h1, h2⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2⟩ | ⟨_, _, h2⟩
  · unfold pVert at h2
    by_cases ha : i₂ = 0
    · simp only [ha, ↓reduceIte] at h2; cases h2
    · by_cases hb : i₂ < 10 * numPairs v + 17
      · simp only [ha, hb, ↓reduceIte, ↓reduceDIte] at h2
        cases h2
        refine ⟨i₁, hi₁, ?_, h1⟩
        simpa only [show i₂ - 1 + 1 = i₂ by omega] using hedge
      · simp only [ha, hb, ↓reduceIte, ↓reduceDIte] at h2; cases h2
  · unfold qVert at h2; split_ifs at h2
  · cases h2

/-- Any outgoing edge from a `qInt` vertex stays inside the same fiber product `Q(a, r, q)`. -/
theorem digraphEdge_qInt_out {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] {a : S} {r : PosRel v S} {q : QPair v}
    {x y : Fin (10 * numPairs v + 16)} {hl} {w : DigraphVertex v S}
    (he : DigraphEdge (.qInt a r q x y hl) w) :
    ∃ (i₂ j₂ : ℕ) (hi₂ : i₂ ≤ 10 * numPairs v + 17) (hj₂ : j₂ ≤ 10 * numPairs v + 17)
      (h₂ : (gadgetPath (numPairs v) q.fst).lvl i₂ = (gadgetPath (numPairs v) q.snd).lvl j₂),
      (gadgetPath (numPairs v) q.fst).Edge (x.val + 1) i₂ ∧
      (gadgetPath (numPairs v) q.snd).Edge (y.val + 1) j₂ ∧
      w = qVert a r q i₂ j₂ hi₂ hj₂ h₂ := by
  rcases he with ⟨_, _, _, _, _, _, _, h1, _⟩ |
      ⟨a₀, r₀, q₀, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, he1, he2, h1, h2⟩ |
      ⟨_, h1, _⟩
  · unfold pVert at h1; split_ifs at h1
  · unfold qVert at h1
    by_cases ha : i₁ = 0
    · simp only [ha, ↓reduceDIte] at h1; cases h1
    · by_cases hb : i₁ = 10 * numPairs v + 17
      · simp only [hb, ↓reduceDIte] at h1; cases h1
      · simp only [ha, hb, ↓reduceDIte] at h1
        have hj1_pos : 0 < j₁ := by
          have hP1 := gadgetPath_isBalanced5 (numPairs v) q₀.fst
          have hP2 := gadgetPath_isBalanced5 (numPairs v) q₀.snd
          rw [OrientedPath.isBalanced5_iff] at hP1 hP2; rw [gadgetPath_len] at hP1 hP2
          have := (hP1.2.2.2.1 i₁ (by omega) (by omega)).1
          by_contra hz; have hEq : j₁ = 0 := by omega
          rw [hEq, hP2.2.1] at h₁; omega
        cases h1
        refine ⟨i₂, j₂, hi₂, hj₂, h₂, ?_, ?_, h2⟩
        · simpa only [show i₁ - 1 + 1 = i₁ by omega] using he1
        · simpa only [show j₁ - 1 + 1 = j₁ by omega] using he2
  · cases h1

/-- Any incoming edge into a `qInt` vertex stays inside the same fiber product `Q(a, r, q)`. -/
theorem digraphEdge_qInt_in {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {S : Type}
    [L.Structure S] {a : S} {r : PosRel v S} {q : QPair v}
    {x y : Fin (10 * numPairs v + 16)} {hl} {u : DigraphVertex v S}
    (he : DigraphEdge u (.qInt a r q x y hl)) :
    ∃ (i₁ j₁ : ℕ) (hi₁ : i₁ ≤ 10 * numPairs v + 17) (hj₁ : j₁ ≤ 10 * numPairs v + 17)
      (h₁ : (gadgetPath (numPairs v) q.fst).lvl i₁ = (gadgetPath (numPairs v) q.snd).lvl j₁),
      (gadgetPath (numPairs v) q.fst).Edge i₁ (x.val + 1) ∧
      (gadgetPath (numPairs v) q.snd).Edge j₁ (y.val + 1) ∧
      u = qVert a r q i₁ j₁ hi₁ hj₁ h₁ := by
  rcases he with ⟨_, _, _, _, _, _, _, _, h2⟩ |
      ⟨a₀, r₀, q₀, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, he1, he2, h1, h2⟩ |
      ⟨_, _, h2⟩
  · unfold pVert at h2; split_ifs at h2
  · unfold qVert at h2
    by_cases ha : i₂ = 0
    · simp only [ha, ↓reduceDIte] at h2; cases h2
    · by_cases hb : i₂ = 10 * numPairs v + 17
      · simp only [hb, ↓reduceDIte] at h2; cases h2
      · simp only [ha, hb, ↓reduceDIte] at h2
        have hj2_pos : 0 < j₂ := by
          have hP1 := gadgetPath_isBalanced5 (numPairs v) q₀.fst
          have hP2 := gadgetPath_isBalanced5 (numPairs v) q₀.snd
          rw [OrientedPath.isBalanced5_iff] at hP1 hP2; rw [gadgetPath_len] at hP1 hP2
          have := (hP1.2.2.2.1 i₂ (by omega) (by omega)).1
          by_contra hz; have hEq : j₂ = 0 := by omega
          rw [hEq, hP2.2.1] at h₂; omega
        cases h2
        refine ⟨i₁, j₁, hi₁, hj₁, h₁, ?_, ?_, h1⟩
        · simpa only [show i₂ - 1 + 1 = i₂ by omega] using he1
        · simpa only [show j₂ - 1 + 1 = j₂ by omega] using he2
  · cases h2

/-- Functorial action of a relational homomorphism `f : A →[L] B` on `DigraphVertex`. -/
def digraphVertexMap {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {A B : Type} [L.Structure A] [L.Structure B] (f : A →[L] B) :
    DigraphVertex v A →[digraphLang] DigraphVertex v B where
  toFun := fun
    | .dom a => .dom (f a)
    | .rel r => .rel ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel (v.symbol r.1).2 r.2.1 r.2.2.2⟩⟩
    | .pInt r j k => .pInt ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ j k
    | .qInt a r q x y h =>
      .qInt (f a) ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ q x y h
    | .p4 ℓ => .p4 ℓ
  map_fun' f' := PEmpty.elim f'
  map_rel' {n} r x hrel := by
    cases n with
    | zero => exact PEmpty.elim r
    | succ n =>
      cases n with
      | zero => exact PEmpty.elim r
      | succ n =>
        cases n with
        | zero =>
          cases r
          have hp : ∀ (r : PosRel v A) (j : Fin (v.arity r.1)) (i : ℕ),
              (match pVert r j i with
                | .dom a => DigraphVertex.dom (f a)
                | .rel r => .rel ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩
                | .pInt r j k => .pInt ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ j k
                | .qInt a r q x y h =>
                  .qInt (f a) ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ q x y h
                | .p4 ℓ => .p4 ℓ) =
              pVert ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ j i := fun r j i => by
            unfold pVert; split_ifs <;> rfl
          have hq : ∀ (a : A) (r : PosRel v A) (q : QPair v) (i j : ℕ) hi hj h,
              (match qVert a r q i j hi hj h with
                | .dom a => DigraphVertex.dom (f a)
                | .rel r => .rel ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩
                | .pInt r j k => .pInt ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ j k
                | .qInt a r q x y h =>
                  .qInt (f a) ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ q x y h
                | .p4 ℓ => .p4 ℓ) =
              qVert (f a) ⟨r.1, ⟨f ∘ r.2.1, r.2.2.1, f.map_rel _ _ r.2.2.2⟩⟩ q i j hi hj h :=
            fun a r q i j hi hj h => by unfold qVert; split_ifs <;> rfl
          rcases hrel with ⟨r₀, j, i₁, i₂, hi₁, hi₂, hedge, h1, h2⟩ |
              ⟨a, r₀, q, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, he1, he2, h1, h2⟩ |
              ⟨ℓ, h1, h2⟩
          · refine Or.inl ⟨⟨r₀.1, ⟨f ∘ r₀.2.1, r₀.2.2.1, f.map_rel _ _ r₀.2.2.2⟩⟩, j,
              i₁, i₂, hi₁, hi₂, hedge, ?_, ?_⟩
            · dsimp only [Function.comp_def]; rw [h1]; exact hp r₀ j i₁
            · dsimp only [Function.comp_def]; rw [h2]; exact hp r₀ j i₂
          · refine Or.inr (Or.inl ⟨f a, ⟨r₀.1, ⟨f ∘ r₀.2.1, r₀.2.2.1, f.map_rel _ _ r₀.2.2.2⟩⟩,
              q, i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, h₁, h₂, he1, he2, ?_, ?_⟩)
            · dsimp only [Function.comp_def]; rw [h1]; exact hq a r₀ q i₁ j₁ hi₁ hj₁ h₁
            · dsimp only [Function.comp_def]; rw [h2]; exact hq a r₀ q i₂ j₂ hi₂ hj₂ h₂
          · refine Or.inr (Or.inr ⟨ℓ, ?_, ?_⟩)
            · dsimp only [Function.comp_def]; rw [h1]
            · dsimp only [Function.comp_def]; rw [h2]
        | succ n => exact PEmpty.elim r

/-- Finiteness of `DigraphVertex v S` when `S` is finite. -/
@[instance_reducible]
noncomputable def digraphVertexFintype {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (S : Type) [Fintype S] [L.Structure S] : Fintype (DigraphVertex v S) := by
  classical
  let e : DigraphVertex v S ≃
      S ⊕ PosRel v S ⊕ (Σ r : PosRel v S, Fin (v.arity r.1) × Fin (10 * numPairs v + 16)) ⊕
      (Σ (q : QPair v) (x y : Fin (10 * numPairs v + 16)),
        PLift ((gadgetPath (numPairs v) q.fst).lvl (x.val + 1) =
               (gadgetPath (numPairs v) q.snd).lvl (y.val + 1)) × S × PosRel v S) ⊕
      Fin 5 :=
    { toFun := fun
        | .dom a => Sum.inl a
        | .rel r => Sum.inr (Sum.inl r)
        | .pInt r j k => Sum.inr (Sum.inr (Sum.inl ⟨r, j, k⟩))
        | .qInt a r q x y h => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨q, x, y, ⟨h⟩, a, r⟩)))
        | .p4 ℓ => Sum.inr (Sum.inr (Sum.inr (Sum.inr ℓ)))
      invFun := fun
        | Sum.inl a => .dom a
        | Sum.inr (Sum.inl r) => .rel r
        | Sum.inr (Sum.inr (Sum.inl ⟨r, j, k⟩)) => .pInt r j k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨q, x, y, ⟨h⟩, a, r⟩))) => .qInt a r q x y h
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr ℓ))) => .p4 ℓ
      left_inv := fun u => by cases u <;> rfl
      right_inv := fun u => by
        rcases u with _ | _ | ⟨_, _, _⟩ | ⟨_, _, _, ⟨_⟩, _, _⟩ | _ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

end PCSP

end Computability

end PaperLib
