module

public import Mathlib.ModelTheory.Basic
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Computability.Complexity.PromiseCSP.Minion
public import PaperLib.Computability.Complexity.PromiseCSP.PathGadget
public import PaperLib.Computability.Complexity.PromiseCSP.DigraphGadget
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
# Forward Polynomial-Time Reduction from Relational PCSPs to Digraph PCSPs

This module formalizes the polynomial-time forward reduction $\mathbf{X} \mapsto
\mathbf{D}'(\mathbf{X})$ from an arbitrary finite-template relational PCSP
$\mathrm{PCSP}(\mathbf{A}, \mathbf{B})$ to the balanced height-5 digraph PCSP
$\mathrm{PCSP}(\mathbf{D}'(\mathbf{A}), \mathbf{D}'(\mathbf{B}))$, proving completeness,
soundness, and polynomial-time computability under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.fwdRelId`, `fwdPIntId`, `fwdNumVerts`, `fwdEdgesFor`,
  `fwdReduce`: the forward polynomial-time reduction replacing every positive-arity tuple
  $(i, t)$ by copies of the orthogonal balanced height-5 paths $P(i, j)$ connecting $t(j)$ to a
  fresh tuple vertex.

## Main results

- `PaperLib.Computability.PCSP.fwdReduce_yes`: completeness of `fwdReduce`.
- `PaperLib.Computability.PCSP.fwdReduce_sound`: soundness of `fwdReduce`.
- `PaperLib.Computability.PCSP.computableInPolyTime_fwdReduce`: polynomial-time computability of
  `fwdReduce`.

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

attribute [local instance] digraphVertexStruct

private theorem relMap_of_symbol_eq {L : FirstOrder.Language.{0, 0}} {B : Type} [L.Structure B]
    {n : ℕ} {r : L.Relations n} {s : Σ k, L.Relations k} (hs : s = ⟨n, r⟩)
    {x : Fin s.1 → B} {y : Fin n → B} (hrel : RelMap s.2 x)
    (hxy : ∀ j : Fin n, y j = x (Fin.cast (congrArg Sigma.fst hs).symm j)) :
    RelMap r y := by
  rcases s with ⟨k, r'⟩; cases hs
  have hEq : y = x := funext hxy
  rwa [hEq]

/-- Relation-tuple vertex index in `fwdReduce`. -/
@[expose]
def fwdRelId (V M I_p : ℕ) (i idx : ℕ) : ℕ :=
  V + (i * V ^ M + idx) * (1 + M * I_p)

/-- Path-interior vertex index in `fwdReduce`. -/
@[expose]
def fwdPIntId (V M I_p : ℕ) (i idx j k : ℕ) : ℕ :=
  fwdRelId V M I_p i idx + 1 + j * I_p + k

/-- Vertex count of `fwdReduce` for a structure with `V` vertices. -/
@[expose]
def fwdNumVerts {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (V : ℕ) : ℕ :=
  V + v.count * V ^ v.maxArity * (1 + v.maxArity * (10 * numPairs v + 16))

/-- Edges contributed by one positive-arity relation symbol `i` in `fwdReduce`. -/
def fwdEdgesFor {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (i : Fin v.count)
    (X : EncodedStructure) : List (ℕ × ℕ) :=
  let V := X.1
  let M := v.maxArity
  let N := numPairs v
  let L_p := 10 * N + 17
  let I_p := 10 * N + 16
  let tbl := X.2.getD i.val []
  if 1 ≤ v.arity i then
    (((List.range (V ^ v.arity i)).filter fun idx => tbl.getD idx false).map fun idx =>
      ((List.finRange (v.arity i)).map fun j =>
        let P := gadgetPath N (pairIndex v i j)
        let vert (pos : ℕ) : ℕ :=
          if pos = 0 then (idx / V ^ j.val) % V
          else if pos < L_p then fwdPIntId V M I_p i.val idx j.val (pos - 1)
          else fwdRelId V M I_p i.val idx
        (List.range L_p).map fun pos =>
          if P.dir pos then (vert pos, vert (pos + 1)) else (vert (pos + 1), vert pos)
      ).flatten).flatten
  else []

/-- Forward reduction mapping an encoded `v`-structure `X` to an encoded digraph. -/
def fwdReduce {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L) (badNull : List Bool)
    (X : EncodedStructure) : EncodedStructure :=
  let nullBad := (List.finRange v.count).any fun i =>
    decide (v.arity i = 0) && badNull.getD i.val false && (X.2.getD i.val []).getD 0 false
  if !v.checkShape X || nullBad then loopDigraph
  else encodeDigraph (fwdNumVerts v X.1)
    (((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten)

/-- `fwdReduce v badNull X` is always a well-formed encoded digraph. -/
@[simp] theorem fwdReduce_wellFormed {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (badNull : List Bool) (X : EncodedStructure) :
    digraphVocab.WellFormed (fwdReduce v badNull X) := by
  unfold fwdReduce
  dsimp only
  split_ifs
  · exact ⟨rfl, fun i => by fin_cases i; rfl⟩
  · exact wellFormed_encodeDigraph _ _

private theorem fwdRelId_lt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {V : ℕ} (hV : 0 < V) {i : Fin v.count} {idx : ℕ} (hidx : idx < V ^ v.arity i) :
    fwdRelId V v.maxArity (10 * numPairs v + 16) i.val idx < fwdNumVerts v V := by
  have hpow : V ^ v.arity i ≤ V ^ v.maxArity :=
    Nat.pow_le_pow_right hV (v.arity_le_maxArity i)
  have hidx' : idx < V ^ v.maxArity := Nat.lt_of_lt_of_le hidx hpow
  have hmul : i.val * V ^ v.maxArity + idx < v.count * V ^ v.maxArity := by
    calc i.val * V ^ v.maxArity + idx
        < i.val * V ^ v.maxArity + V ^ v.maxArity := Nat.add_lt_add_left hidx' _
      _ = (i.val + 1) * V ^ v.maxArity := by ring
      _ ≤ v.count * V ^ v.maxArity := Nat.mul_le_mul_right _ i.isLt
  unfold fwdRelId fwdNumVerts
  have hpos : 0 < 1 + v.maxArity * (10 * numPairs v + 16) := by omega
  have := Nat.mul_lt_mul_of_pos_right hmul hpos
  omega

private theorem fwdPIntId_lt {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    {V : ℕ} (hV : 0 < V) {i : Fin v.count} {idx : ℕ} (hidx : idx < V ^ v.arity i)
    {j : Fin (v.arity i)} {k : ℕ} (hk : k < 10 * numPairs v + 16) :
    fwdPIntId V v.maxArity (10 * numPairs v + 16) i.val idx j.val k < fwdNumVerts v V := by
  have hpow : V ^ v.arity i ≤ V ^ v.maxArity :=
    Nat.pow_le_pow_right hV (v.arity_le_maxArity i)
  have hidx' : idx < V ^ v.maxArity := Nat.lt_of_lt_of_le hidx hpow
  have hmul : i.val * V ^ v.maxArity + idx + 1 ≤ v.count * V ^ v.maxArity := by
    calc i.val * V ^ v.maxArity + idx + 1
        ≤ i.val * V ^ v.maxArity + V ^ v.maxArity := by omega
      _ = (i.val + 1) * V ^ v.maxArity := by ring
      _ ≤ v.count * V ^ v.maxArity := Nat.mul_le_mul_right _ i.isLt
  have hjM : j.val < v.maxArity := Nat.lt_of_lt_of_le j.isLt (v.arity_le_maxArity i)
  have hinner : 1 + j.val * (10 * numPairs v + 16) + k <
      1 + v.maxArity * (10 * numPairs v + 16) := by
    have hjk : j.val * (10 * numPairs v + 16) + k < v.maxArity * (10 * numPairs v + 16) := by
      calc j.val * (10 * numPairs v + 16) + k
          < j.val * (10 * numPairs v + 16) + (10 * numPairs v + 16) := Nat.add_lt_add_left hk _
        _ = (j.val + 1) * (10 * numPairs v + 16) := by ring
        _ ≤ v.maxArity * (10 * numPairs v + 16) := Nat.mul_le_mul_right _ hjM
    omega
  unfold fwdPIntId fwdRelId fwdNumVerts
  set B := 1 + v.maxArity * (10 * numPairs v + 16)
  have hring : (i.val * V ^ v.maxArity + idx + 1) * B =
      (i.val * V ^ v.maxArity + idx) * B + B := by ring
  have h2 : (i.val * V ^ v.maxArity + idx + 1) * B ≤ v.count * V ^ v.maxArity * B :=
    Nat.mul_le_mul_right B hmul
  omega

/-- Completeness of `fwdReduce`: any yes-instance of `PCSP(A, B)` maps to a yes-instance of
`PCSP(D'(A), D'(B))`. -/
theorem fwdReduce_yes {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {A B : Type} [L.Structure A] [L.Structure B] (hAB : Nonempty (A →[L] B))
    (badNull : List Bool)
    (hbad : ∀ (i : Fin v.count) (h : v.arity i = 0),
      badNull.getD i.val false = true ↔
        ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → B))
    {X : EncodedStructure} (hX : X ∈ (pcspProblem v A B hAB).yes) :
    fwdReduce v badNull X ∈
      (pcspProblem digraphVocab (DigraphVertex v A) (DigraphVertex v B)
        ⟨digraphVertexMap v hAB.some⟩).yes := by
  rw [mem_yes_pcspProblem] at hX ⊢
  rcases hX with ⟨hwf, ⟨f⟩⟩
  let := v.decode X
  have hshape : v.checkShape X = true := (v.checkShape_eq_true_iff X).mpr hwf
  have hnull : (List.finRange v.count).any (fun i =>
      decide (v.arity i = 0) && badNull.getD i.val false &&
        (X.2.getD i.val []).getD 0 false) = false := by
    rw [Bool.eq_false_iff]; intro htrue
    rw [List.any_eq_true] at htrue
    rcases htrue with ⟨i, _, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨ha0, hbi⟩, hxi⟩
    have hrelX : (v.decode X).RelMap (v.symbol i).2
        (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1) := by
      have hd := v.relMap_decode X (v.symbol i).2
        (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1)
      rw [hd]
      have hti : tupleIndex (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1) = 0 := by
        simp [tupleIndex_apply, show (v.symbol i).1 = 0 from ha0]
      have hidx : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
      simpa [Vocabulary.table, hidx, hti] using hxi
    have hrelA := f.map_rel (v.symbol i).2
      (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1) hrelX
    have hrelB := hAB.some.map_rel (v.symbol i).2
      (f ∘ (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1)) hrelA
    have hfun : (hAB.some ∘ f ∘ (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.symbol i).1 → Fin X.1)) =
        (Fin.elim0 ∘ Fin.cast ha0 : Fin (v.arity i) → B) :=
      funext fun j => Fin.elim0 (Fin.cast ha0 j)
    rw [hfun] at hrelB
    exact ((hbad i ha0).mp hbi) hrelB
  have hred : fwdReduce v badNull X =
      encodeDigraph (fwdNumVerts v X.1)
        (((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten) := by
    dsimp only [fwdReduce]; rw [hshape, hnull]; rfl
  rw [hred]
  refine ⟨wellFormed_encodeDigraph _ _, ?_⟩
  let V := X.1
  let M := v.maxArity
  let N := numPairs v
  let L_p := 10 * N + 17
  let I_p := 10 * N + 16
  let B_sz := 1 + M * I_p
  have hrelX_of : ∀ (i : Fin v.count) (idx : ℕ) (hidx : idx < V ^ v.arity i),
      (X.2.getD i.val []).getD idx false = true →
      (v.decode X).RelMap (v.symbol i).2
        ((tupleEquiv (Equiv.refl (Fin (v.arity i)))).symm ⟨idx, hidx⟩ :
          Fin (v.symbol i).1 → Fin X.1) := by
    intro i idx hidx htbl
    have hd := v.relMap_decode X (v.symbol i).2
      ((tupleEquiv (Equiv.refl (Fin (v.arity i)))).symm ⟨idx, hidx⟩ :
        Fin (v.symbol i).1 → Fin X.1)
    rw [hd]
    have hidx' : v.index (v.symbol i) = i.val := by simp [Vocabulary.index]
    have hti : tupleIndex ((tupleEquiv (Equiv.refl (Fin (v.arity i)))).symm ⟨idx, hidx⟩) = idx := by
      simpa [tupleEquiv] using tupleIndex_symm (⟨idx, hidx⟩ : Fin (X.1 ^ v.arity i))
    dsimp only [Vocabulary.table]
    rw [hidx']
    change (X.2.getD i.val []).getD
      (tupleIndex ((tupleEquiv (Equiv.refl (Fin (v.arity i)))).symm ⟨idx, hidx⟩)) false = true
    rw [hti]; exact htbl
  let gFun : Fin (fwdNumVerts v V) → DigraphVertex v A := fun u =>
    if hu : u.val < V then .dom (f ⟨u.val, hu⟩)
    else
      let off := u.val - V
      let block := off / B_sz
      let rem := off % B_sz
      let iVal := block / V ^ M
      let idx := block % V ^ M
      if hi : iVal < v.count then
        let i : Fin v.count := ⟨iVal, hi⟩
        if hpos : 1 ≤ v.arity i ∧ idx < V ^ v.arity i ∧ (X.2.getD i.val []).getD idx false = true
        then
          let t : Fin (v.arity i) → Fin V := (tupleEquiv (Equiv.refl _)).symm ⟨idx, hpos.2.1⟩
          let rA : PosRel v A :=
            ⟨i, ⟨f ∘ t, hpos.1, f.map_rel (v.symbol i).2 t (hrelX_of i idx hpos.2.1 hpos.2.2)⟩⟩
          if rem = 0 then .rel rA
          else
            let jVal := (rem - 1) / I_p
            let kVal := (rem - 1) % I_p
            if hj : jVal < v.arity i then .pInt rA ⟨jVal, hj⟩ ⟨kVal, Nat.mod_lt _ (by omega)⟩
            else .p4 0
        else .p4 0
      else .p4 0
  have hg_dom : ∀ (u : ℕ) (hu : u < V),
      gFun ⟨u, by unfold fwdNumVerts; omega⟩ = .dom (f ⟨u, hu⟩) :=
    fun u hu => by simp [gFun, hu]
  have hg_rel : ∀ (i : Fin v.count) (idx : ℕ) (hpos : 1 ≤ v.arity i) (hidx : idx < V ^ v.arity i)
      (htbl : (X.2.getD i.val []).getD idx false = true) (hV : 0 < V),
      gFun ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ =
        .rel ⟨i, ⟨f ∘ (tupleEquiv (Equiv.refl _)).symm ⟨idx, hidx⟩, hpos,
          f.map_rel (v.symbol i).2 _ (hrelX_of i idx hidx htbl)⟩⟩ := by
    intro i idx hpos hidx htbl hV
    have hnot : ¬ (fwdRelId V M I_p i.val idx < V) := by unfold fwdRelId; omega
    have hpow : V ^ v.arity i ≤ V ^ M := Nat.pow_le_pow_right hV (v.arity_le_maxArity i)
    have hidxM : idx < V ^ M := Nat.lt_of_lt_of_le hidx hpow
    have hBpos : 0 < B_sz := by omega
    have hoff : fwdRelId V M I_p i.val idx - V = (i.val * V ^ M + idx) * B_sz := by
      unfold fwdRelId; dsimp only [B_sz]; omega
    have hblk : (fwdRelId V M I_p i.val idx - V) / B_sz = i.val * V ^ M + idx := by
      rw [hoff, Nat.mul_div_cancel _ hBpos]
    have hrem : (fwdRelId V M I_p i.val idx - V) % B_sz = 0 := by
      rw [hoff, Nat.mul_mod_left]
    have hVMpos : 0 < V ^ M := Nat.pow_pos hV
    have hiV : (i.val * V ^ M + idx) / V ^ M = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hVMpos, Nat.div_eq_of_lt hidxM, Nat.zero_add]
    have hidxV : (i.val * V ^ M + idx) % V ^ M = idx := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidxM]
    have hblk' : (fwdRelId V M I_p i.val idx - V) / B_sz / V ^ M = i.val := by rw [hblk, hiV]
    have hidx' : (fwdRelId V M I_p i.val idx - V) / B_sz % V ^ M = idx := by rw [hblk, hidxV]
    dsimp only [gFun]
    simp only [hnot, ↓reduceDIte, hrem, ↓reduceIte]
    generalize (fwdRelId V M I_p i.val idx - V) / B_sz / V ^ M = iv at hblk' ⊢
    generalize (fwdRelId V M I_p i.val idx - V) / B_sz % V ^ M = idx' at hidx' ⊢
    subst hblk'; subst hidx'
    simp only [i.isLt, ↓reduceDIte, Fin.eta, hpos, hidx, htbl, and_self]
  have hg_pInt : ∀ (i : Fin v.count) (idx : ℕ) (hpos : 1 ≤ v.arity i) (hidx : idx < V ^ v.arity i)
      (htbl : (X.2.getD i.val []).getD idx false = true) (hV : 0 < V)
      (j : Fin (v.arity i)) (k : ℕ) (hk : k < I_p),
      gFun ⟨fwdPIntId V M I_p i.val idx j.val k, fwdPIntId_lt v hV hidx hk⟩ =
        .pInt ⟨i, ⟨f ∘ (tupleEquiv (Equiv.refl _)).symm ⟨idx, hidx⟩, hpos,
          f.map_rel (v.symbol i).2 _ (hrelX_of i idx hidx htbl)⟩⟩ j ⟨k, hk⟩ := by
    intro i idx hpos hidx htbl hV j k hk
    have hnot : ¬ (fwdPIntId V M I_p i.val idx j.val k < V) := by
      unfold fwdPIntId fwdRelId; omega
    have hpow : V ^ v.arity i ≤ V ^ M := Nat.pow_le_pow_right hV (v.arity_le_maxArity i)
    have hidxM : idx < V ^ M := Nat.lt_of_lt_of_le hidx hpow
    have hjM : j.val < M := Nat.lt_of_lt_of_le j.isLt (v.arity_le_maxArity i)
    have hrem_lt : 1 + j.val * I_p + k < B_sz := by
      have : j.val * I_p + k < M * I_p := by
        calc j.val * I_p + k < j.val * I_p + I_p := Nat.add_lt_add_left hk _
          _ = (j.val + 1) * I_p := by ring
          _ ≤ M * I_p := Nat.mul_le_mul_right _ hjM
      omega
    have hBpos : 0 < B_sz := by omega
    have hoff : fwdPIntId V M I_p i.val idx j.val k - V =
        (1 + j.val * I_p + k) + (i.val * V ^ M + idx) * B_sz := by
      unfold fwdPIntId fwdRelId; dsimp only [B_sz]; omega
    have hblk : (fwdPIntId V M I_p i.val idx j.val k - V) / B_sz = i.val * V ^ M + idx := by
      rw [hoff, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hrem : (fwdPIntId V M I_p i.val idx j.val k - V) % B_sz = 1 + j.val * I_p + k := by
      rw [hoff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hVMpos : 0 < V ^ M := Nat.pow_pos hV
    have hiV : (i.val * V ^ M + idx) / V ^ M = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hVMpos, Nat.div_eq_of_lt hidxM, Nat.zero_add]
    have hidxV : (i.val * V ^ M + idx) % V ^ M = idx := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidxM]
    have hrem1 : 1 + j.val * I_p + k - 1 = k + j.val * I_p := by omega
    have hIpos : 0 < I_p := by omega
    have hjV : (1 + j.val * I_p + k - 1) / I_p = j.val := by
      rw [hrem1, Nat.add_mul_div_right _ _ hIpos, Nat.div_eq_of_lt hk, Nat.zero_add]
    have hkV : (1 + j.val * I_p + k - 1) % I_p = k := by
      rw [hrem1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have hrem0 : ¬ (1 + j.val * I_p + k = 0) := by omega
    have hblk' : (fwdPIntId V M I_p i.val idx j.val k - V) / B_sz / V ^ M = i.val := by
      rw [hblk, hiV]
    have hidx' : (fwdPIntId V M I_p i.val idx j.val k - V) / B_sz % V ^ M = idx := by
      rw [hblk, hidxV]
    suffices haux : ∀ (iv idx' rem' : ℕ), iv = i.val → idx' = idx → rem' = 1 + j.val * I_p + k →
        (if hi : iv < v.count then
          let i' : Fin v.count := ⟨iv, hi⟩
          if hpos' : 1 ≤ v.arity i' ∧ idx' < V ^ v.arity i' ∧
              (X.2.getD i'.val []).getD idx' false = true then
            let t : Fin (v.arity i') → Fin V := (tupleEquiv (Equiv.refl _)).symm ⟨idx', hpos'.2.1⟩
            let rA : PosRel v A :=
              ⟨i', ⟨f ∘ t, hpos'.1,
                f.map_rel (v.symbol i').2 t (hrelX_of i' idx' hpos'.2.1 hpos'.2.2)⟩⟩
            if rem' = 0 then DigraphVertex.rel rA
            else
              let jVal := (rem' - 1) / I_p
              let kVal := (rem' - 1) % I_p
              if hj : jVal < v.arity i' then
                DigraphVertex.pInt rA ⟨jVal, hj⟩ ⟨kVal, Nat.mod_lt _ (by omega)⟩
              else DigraphVertex.p4 0
          else DigraphVertex.p4 0
        else DigraphVertex.p4 0) =
        DigraphVertex.pInt ⟨i, ⟨f ∘ (tupleEquiv (Equiv.refl _)).symm ⟨idx, hidx⟩, hpos,
          f.map_rel (v.symbol i).2 _ (hrelX_of i idx hidx htbl)⟩⟩ j ⟨k, hk⟩ by
      simpa only [gFun, hnot, ↓reduceDIte] using haux _ _ _ hblk' hidx' hrem
    rintro _ _ _ rfl rfl rfl
    simp only [i.isLt, ↓reduceDIte, Fin.eta, hpos, hidx, htbl, and_self, hrem0, ↓reduceIte,
      hjV, hkV, j.isLt]
  let := digraphVocab.decode (encodeDigraph (fwdNumVerts v X.1)
    (((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten))
  refine ⟨⟨gFun, fun f' => PEmpty.elim f', fun {n} r x hrel => ?_⟩⟩
  cases n with
  | zero => exact PEmpty.elim r
  | succ n =>
    cases n with
    | zero => exact PEmpty.elim r
    | succ n =>
      cases n with
      | zero =>
        cases r
        have hrel' : ((x 0).val, (x 1).val) ∈
            (((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten) :=
          (relMap_decode_encodeDigraph (V := fwdNumVerts v X.1) x).mp hrel
        rw [List.mem_flatten] at hrel'
        rcases hrel' with ⟨l1, hl1, hmem1⟩
        rw [List.mem_map] at hl1
        rcases hl1 with ⟨i, _, rfl⟩
        dsimp only [fwdEdgesFor] at hmem1
        by_cases hpos : 1 ≤ v.arity i
        · simp only [hpos, ↓reduceIte] at hmem1
          rw [List.mem_flatten] at hmem1
          rcases hmem1 with ⟨l2, hl2, hmem2⟩
          rw [List.mem_map] at hl2
          rcases hl2 with ⟨idx, hidx_f, rfl⟩
          rw [List.mem_filter] at hidx_f
          have hidx : idx < V ^ v.arity i := List.mem_range.mp hidx_f.1
          have hV : 0 < V := by
            by_contra h0
            have hV0 : V = 0 := by omega
            rw [hV0, Nat.zero_pow (by omega)] at hidx; omega
          rw [List.mem_flatten] at hmem2
          rcases hmem2 with ⟨l3, hl3, hmem3⟩
          rw [List.mem_map] at hl3
          rcases hl3 with ⟨j, _, rfl⟩
          rw [List.mem_map] at hmem3
          rcases hmem3 with ⟨pos, hpos_r, hpair⟩
          have hpos_lt : pos < L_p := List.mem_range.mp hpos_r
          set t : Fin (v.arity i) → Fin V := (tupleEquiv (Equiv.refl _)).symm ⟨idx, hidx⟩
          have hrelX : (v.decode X).RelMap (v.symbol i).2 t := hrelX_of i idx hidx hidx_f.2
          set rA : PosRel v A := ⟨i, ⟨f ∘ t, hpos, f.map_rel (v.symbol i).2 t hrelX⟩⟩
          have hvert : ∀ (p : ℕ) (hp : p ≤ L_p) (hv : (if p = 0 then (idx / V ^ j.val) % V
              else if p < L_p then fwdPIntId V M I_p i.val idx j.val (p - 1)
              else fwdRelId V M I_p i.val idx) < fwdNumVerts v V),
              gFun ⟨_, hv⟩ = pVert rA j p := fun p hp hv => by
            by_cases hp0 : p = 0
            · subst hp0
              rw [pVert_zero]
              have htj : (t j).val = (idx / V ^ j.val) % V := by
                simp [t]
              have hEq : (⟨(idx / V ^ j.val) % V, Nat.mod_lt _ hV⟩ : Fin V) = t j :=
                Fin.ext htj.symm
              simpa only [↓reduceIte, hEq, rA, Function.comp_def] using
                hg_dom ((idx / V ^ j.val) % V) (Nat.mod_lt _ hV)
            · by_cases hplt : p < L_p
              · rw [pVert_interior rA j (by omega) hplt]
                simpa only [hp0, hplt, ↓reduceIte] using
                  hg_pInt i idx hpos hidx hidx_f.2 hV j (p - 1) (by omega)
              · have hpL : p = L_p := by omega
                subst hpL
                rw [pVert_last]
                simpa only [hp0, hplt, ↓reduceIte] using hg_rel i idx hpos hidx hidx_f.2 hV
          cases hd : (gadgetPath (numPairs v) (pairIndex v i j)).dir pos
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hpair
            have h1 : (x 0).val =
                (if pos + 1 = 0 then (idx / V ^ j.val) % V
                  else if pos + 1 < L_p then fwdPIntId V M I_p i.val idx j.val (pos + 1 - 1)
                  else fwdRelId V M I_p i.val idx) := (congrArg Prod.fst hpair).symm
            have h2 : (x 1).val =
                (if pos = 0 then (idx / V ^ j.val) % V
                  else if pos < L_p then fwdPIntId V M I_p i.val idx j.val (pos - 1)
                  else fwdRelId V M I_p i.val idx) := (congrArg Prod.snd hpair).symm
            have hEq0 : gFun (x 0) = pVert rA j (pos + 1) :=
              (congrArg gFun (Fin.ext h1)).trans (hvert (pos + 1) (by omega) (h1 ▸ (x 0).isLt))
            have hEq1 : gFun (x 1) = pVert rA j pos :=
              (congrArg gFun (Fin.ext h2)).trans (hvert pos (by omega) (h2 ▸ (x 1).isLt))
            exact Or.inl ⟨rA, j, pos + 1, pos, by omega, by omega,
              Or.inr ⟨by rw [gadgetPath_len]; exact hpos_lt, rfl, hd⟩, hEq0, hEq1⟩
          · simp only [hd, ↓reduceIte] at hpair
            have h1 : (x 0).val =
                (if pos = 0 then (idx / V ^ j.val) % V
                  else if pos < L_p then fwdPIntId V M I_p i.val idx j.val (pos - 1)
                  else fwdRelId V M I_p i.val idx) := (congrArg Prod.fst hpair).symm
            have h2 : (x 1).val =
                (if pos + 1 = 0 then (idx / V ^ j.val) % V
                  else if pos + 1 < L_p then fwdPIntId V M I_p i.val idx j.val (pos + 1 - 1)
                  else fwdRelId V M I_p i.val idx) := (congrArg Prod.snd hpair).symm
            have hEq0 : gFun (x 0) = pVert rA j pos :=
              (congrArg gFun (Fin.ext h1)).trans (hvert pos (by omega) (h1 ▸ (x 0).isLt))
            have hEq1 : gFun (x 1) = pVert rA j (pos + 1) :=
              (congrArg gFun (Fin.ext h2)).trans (hvert (pos + 1) (by omega) (h2 ▸ (x 1).isLt))
            exact Or.inl ⟨rA, j, pos, pos + 1, by omega, by omega,
              Or.inl ⟨by rw [gadgetPath_len]; exact hpos_lt, rfl, hd⟩, hEq0, hEq1⟩
        · simp only [hpos, ↓reduceIte] at hmem1; simp at hmem1
      | succ n => exact PEmpty.elim r

private theorem path_to_pInt {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {B : Type}
    [L.Structure B] (c : Fin (numPairs v)) (g : ℕ → DigraphVertex v B) (rB : PosRel v B)
    (hrB : g (10 * numPairs v + 17) = .rel rB)
    (hedge : ∀ u w, (gadgetPath (numPairs v) c).Edge u w → DigraphEdge (g u) (g w))
    (hlvl : ∀ p ≤ 10 * numPairs v + 17, dgLvl (g p) = (gadgetPath (numPairs v) c).lvl p)
    (r' : PosRel v B) (j' : Fin (v.arity r'.1)) (k' : Fin (10 * numPairs v + 16))
    (hpint : g (10 * numPairs v + 16) = .pInt r' j' k') :
    r' = rB ∧ pairIndex v r'.1 j' = c ∧ g 0 = .dom (r'.2.1 j') := by
  let L_p := 10 * numPairs v + 17
  have hP := gadgetPath_isBalanced5 (numPairs v) c
  have hlen : (gadgetPath (numPairs v) c).len = L_p := gadgetPath_len (numPairs v) c
  have hstep_end : (gadgetPath (numPairs v) c).Edge (L_p - 1) L_p := by
    cases hd : (gadgetPath (numPairs v) c).dir (L_p - 1)
    · exfalso
      have h1 := hP.lvl_edge (Or.inr ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩)
      rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
      rw [hP.2.2.1] at h1
      have := (hP.2.2.2.1 (L_p - 1) (by omega) (by omega)).2; omega
    · exact Or.inl ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩
  have hedge_end : DigraphEdge (.pInt r' j' k') (.rel rB) := by
    have he := hedge _ _ hstep_end
    rw [show L_p - 1 = 10 * numPairs v + 16 by omega, hpint, hrB] at he
    exact he
  have hr'_eq : r' = rB := by
    rcases digraphEdge_pInt_out hedge_end with ⟨i₂, hi₂, _, h2⟩
    have h5 := dgLvl_pVert r' j' hi₂; rw [← h2] at h5
    simp only [dgLvl_rel] at h5
    have hP' := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r'.1 j')
    rw [OrientedPath.isBalanced5_iff] at hP'; rw [gadgetPath_len] at hP'
    have hi2_eq : i₂ = L_p := by
      by_contra hne
      by_cases h0' : i₂ = 0
      · rw [h0', hP'.2.1] at h5; omega
      · have := (hP'.2.2.2.1 i₂ (by omega) (by omega)).2; omega
    rw [hi2_eq, pVert_last] at h2; cases h2; rfl
  subst hr'_eq
  have hinv : ∀ p, 0 < p → p < L_p → ∃ k : Fin (10 * numPairs v + 16), g p = .pInt r' j' k := by
    intro p hp hpL
    suffices hback : ∀ d, p + d < L_p →
        ∃ k : Fin (10 * numPairs v + 16), g (L_p - 1 - d) = .pInt r' j' k by
      rcases hback (L_p - 1 - p) (by omega) with ⟨k, hk⟩
      rw [show L_p - 1 - (L_p - 1 - p) = p by omega] at hk
      exact ⟨k, hk⟩
    intro d; induction d with
    | zero => intro _; exact ⟨k', by simpa [L_p] using hpint⟩
    | succ d ih =>
      intro hpd
      rcases ih (by omega) with ⟨kd, hkd⟩
      have hnext : L_p - 1 - d = (L_p - 1 - (d + 1)) + 1 := by omega
      have hlv_d : 1 ≤ dgLvl (g (L_p - 1 - (d + 1))) ∧ dgLvl (g (L_p - 1 - (d + 1))) ≤ 4 := by
        rw [hlvl _ (by omega)]
        rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
        exact hP.2.2.2.1 _ (by omega) (by omega)
      cases hd : (gadgetPath (numPairs v) c).dir (L_p - 1 - (d + 1))
      · have he := hedge _ _ (Or.inr ⟨by rw [hlen]; omega, rfl, hd⟩)
        rw [← hnext, hkd] at he
        rcases digraphEdge_pInt_out he with ⟨i₂, hi₂, _, h2⟩
        have hi2_0 : 0 < i₂ := by
          by_contra h0'; have hEq0 : i₂ = 0 := by omega
          rw [h2, hEq0, pVert_zero] at hlv_d; simp only [dgLvl_dom] at hlv_d; omega
        have hi2_L : i₂ < L_p := by
          by_contra hL'; have hEqL : i₂ = L_p := by omega
          rw [h2, hEqL, pVert_last] at hlv_d; simp only [dgLvl_rel] at hlv_d; omega
        exact ⟨⟨i₂ - 1, by omega⟩, h2.trans (pVert_interior r' j' hi2_0 hi2_L)⟩
      · have he := hedge _ _ (Or.inl ⟨by rw [hlen]; omega, rfl, hd⟩)
        rw [← hnext, hkd] at he
        rcases digraphEdge_pInt_in he with ⟨i₁, hi₁, _, h1⟩
        have hi1_0 : 0 < i₁ := by
          by_contra h0'; have hEq0 : i₁ = 0 := by omega
          rw [h1, hEq0, pVert_zero] at hlv_d; simp only [dgLvl_dom] at hlv_d; omega
        have hi1_L : i₁ < L_p := by
          by_contra hL'; have hEqL : i₁ = L_p := by omega
          rw [h1, hEqL, pVert_last] at hlv_d; simp only [dgLvl_rel] at hlv_d; omega
        exact ⟨⟨i₁ - 1, by omega⟩, h1.trans (pVert_interior r' j' hi1_0 hi1_L)⟩
  let homFun (p : ℕ) : ℕ :=
    if hp0 : p = 0 then 0
    else if hp : p < L_p then (Classical.choose (hinv p (by omega) hp)).val + 1
    else L_p
  have hhom_vert : ∀ p, p ≤ L_p → g p = pVert r' j' (homFun p) := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      rcases hinv 1 (by omega) (by omega) with ⟨k1, hk1⟩
      have hstep0 : (gadgetPath (numPairs v) c).Edge 0 1 := by
        cases hd : (gadgetPath (numPairs v) c).dir 0
        · exfalso
          have := hP.lvl_edge (Or.inr ⟨by rw [hlen]; omega, rfl, hd⟩)
          rw [OrientedPath.isBalanced5_iff] at hP; rw [hP.2.1] at this; omega
        · exact Or.inl ⟨by rw [hlen]; omega, rfl, hd⟩
      have he := hedge 0 1 hstep0
      rw [hk1] at he
      rcases digraphEdge_pInt_in he with ⟨i₁, hi₁, _, h1⟩
      have h0_lvl := hlvl 0 (Nat.zero_le L_p)
      rw [OrientedPath.isBalanced5_iff] at hP
      rw [hP.2.1, h1, dgLvl_pVert r' j' hi₁] at h0_lvl
      have hP' := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r'.1 j')
      rw [OrientedPath.isBalanced5_iff] at hP'; rw [gadgetPath_len] at hP'
      have hi1_0 : i₁ = 0 := by
        by_contra hne
        by_cases hlt : i₁ < L_p
        · have := (hP'.2.2.2.1 i₁ (by omega) hlt).1; omega
        · have hEq : i₁ = L_p := by omega
          rw [hEq, hP'.2.2.1] at h0_lvl; omega
      rw [h1, hi1_0]; simp [homFun]
    · by_cases hpL : p < L_p
      · have hspec := Classical.choose_spec (hinv p (by omega) hpL)
        rw [hspec]
        simp only [homFun, hp0, hpL, ↓reduceDIte]
        rw [pVert_interior r' j' (by omega) (by
          have := (Classical.choose (hinv p (by omega) hpL)).isLt; omega)]
        exact congrArg (DigraphVertex.pInt r' j') (Fin.ext (by dsimp))
      · have hp_eq : p = L_p := by omega
        subst hp_eq
        rw [hrB]
        simp only [homFun, hp0, hpL, ↓reduceDIte]
        exact (pVert_last r' j').symm
  have hhom_le : ∀ p ≤ L_p, homFun p ≤ L_p := fun p _ => by
    simp only [homFun]; split_ifs with a b
    · omega
    · have := (Classical.choose (hinv p (by omega) b)).isLt; omega
    · exact le_rfl
  have hhom : (gadgetPath (numPairs v) c).HasHom
      (gadgetPath (numPairs v) (pairIndex v r'.1 j')) := by
    refine ⟨homFun, rfl, by rw [hlen, gadgetPath_len]; simp [homFun, L_p],
      fun p hp => by rw [hlen] at hp; rw [gadgetPath_len]; exact hhom_le p hp,
      fun u w he => ?_⟩
    have hu : u ≤ L_p := by
      rw [← hlen]; rcases he with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> omega
    have hw : w ≤ L_p := by
      rw [← hlen]; rcases he with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> omega
    have hde := hedge u w he
    rw [hhom_vert u hu, hhom_vert w hw] at hde
    have hP' := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r'.1 j')
    rw [OrientedPath.isBalanced5_iff] at hP'; rw [gadgetPath_len] at hP'
    have hmid : (0 < homFun u ∧ homFun u < L_p) ∨ (0 < homFun w ∧ homFun w < L_p) := by
      have hlv := digraphVertex_edge_lvl hde
      rw [dgLvl_pVert r' j' (hhom_le u hu), dgLvl_pVert r' j' (hhom_le w hw)] at hlv
      by_cases hu0 : homFun u = 0
      · right
        have hw0 : 0 < homFun w := by
          by_contra h; have hEq : homFun w = 0 := by omega
          rw [hu0, hEq] at hlv; omega
        refine ⟨hw0, ?_⟩
        by_contra hge
        have hEq : homFun w = L_p := by have := hhom_le w hw; omega
        rw [hu0, hEq, hP'.2.1, hP'.2.2.1] at hlv; omega
      · by_cases huL : homFun u = L_p
        · rw [huL, hP'.2.2.1] at hlv
          have := digraphVertex_lvl_le_five (pVert r' j' (homFun w))
          rw [dgLvl_pVert r' j' (hhom_le w hw)] at this; omega
        · exact Or.inl ⟨by omega, by have := hhom_le u hu; omega⟩
    rcases hmid with ⟨h0', hL'⟩ | ⟨h0', hL'⟩
    · rw [pVert_interior r' j' h0' hL'] at hde
      rcases digraphEdge_pInt_out hde with ⟨i₂, hi₂, hedge', h2⟩
      have hEq := pVert_injective r' j' (hhom_le w hw) hi₂ h2
      rw [← hEq, show homFun u - 1 + 1 = homFun u by omega] at hedge'
      exact hedge'
    · rw [pVert_interior r' j' h0' hL'] at hde
      rcases digraphEdge_pInt_in hde with ⟨i₁, hi₁, hedge', h1⟩
      have hEq := pVert_injective r' j' (hhom_le u hu) hi₁ h1
      rw [← hEq, show homFun w - 1 + 1 = homFun w by omega] at hedge'
      exact hedge'
  have hpeq := (gadgetPath_hom_iff (numPairs v) _ _).mp hhom
  refine ⟨rfl, hpeq.symm, ?_⟩
  have h0 := hhom_vert 0 (Nat.zero_le L_p)
  simpa [homFun, pVert_zero] using h0

private theorem path_to_qInt_false {L : FirstOrder.Language.{0, 0}} {v : Vocabulary L} {B : Type}
    [L.Structure B] (c : Fin (numPairs v)) (g : ℕ → DigraphVertex v B) (rB : PosRel v B)
    (hrB : g (10 * numPairs v + 17) = .rel rB)
    (hedge : ∀ u w, (gadgetPath (numPairs v) c).Edge u w → DigraphEdge (g u) (g w))
    (hlvl : ∀ p ≤ 10 * numPairs v + 17, dgLvl (g p) = (gadgetPath (numPairs v) c).lvl p)
    (a' : B) (r' : PosRel v B) (q' : QPair v)
    (x₁ y₁ : Fin (10 * numPairs v + 16)) (hl)
    (hqint : g (10 * numPairs v + 16) = .qInt a' r' q' x₁ y₁ hl) : False := by
  let L_p := 10 * numPairs v + 17
  have hP := gadgetPath_isBalanced5 (numPairs v) c
  have hlen : (gadgetPath (numPairs v) c).len = L_p := gadgetPath_len (numPairs v) c
  have hstep_end : (gadgetPath (numPairs v) c).Edge (L_p - 1) L_p := by
    cases hd : (gadgetPath (numPairs v) c).dir (L_p - 1)
    · exfalso
      have h1 := hP.lvl_edge (Or.inr ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩)
      rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
      rw [hP.2.2.1] at h1
      have := (hP.2.2.2.1 (L_p - 1) (by omega) (by omega)).2; omega
    · exact Or.inl ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩
  have hedge_end : DigraphEdge (.qInt a' r' q' x₁ y₁ hl) (.rel rB) := by
    have he := hedge _ _ hstep_end
    rw [show L_p - 1 = 10 * numPairs v + 16 by omega, hqint, hrB] at he
    exact he
  have hr'_eq : r' = rB := by
    rcases digraphEdge_qInt_out hedge_end with ⟨i₂, j₂, hi₂, hj₂, h₂, _, _, h2⟩
    have h5 := dgLvl_qVert a' r' q' hi₂ hj₂ h₂; rw [← h2] at h5
    simp only [dgLvl_rel] at h5
    have hP' := gadgetPath_isBalanced5 (numPairs v) q'.fst
    rw [OrientedPath.isBalanced5_iff] at hP'; rw [gadgetPath_len] at hP'
    have hi2_eq : i₂ = L_p := by
      by_contra hne
      by_cases h0' : i₂ = 0
      · rw [h0', hP'.2.1] at h5; omega
      · have := (hP'.2.2.2.1 i₂ (by omega) (by omega)).2; omega
    subst hi2_eq; rw [qVert_last] at h2; cases h2; rfl
  subst hr'_eq
  have hinv : ∀ p, 0 < p → p < L_p →
      ∃ (xy : Fin (10 * numPairs v + 16) × Fin (10 * numPairs v + 16)),
        ∃ hl₂, g p = .qInt a' r' q' xy.1 xy.2 hl₂ := by
    intro p hp hpL
    suffices hback : ∀ d, p + d < L_p →
        ∃ (xy : Fin (10 * numPairs v + 16) × Fin (10 * numPairs v + 16)),
          ∃ hl₂, g (L_p - 1 - d) = .qInt a' r' q' xy.1 xy.2 hl₂ by
      rcases hback (L_p - 1 - p) (by omega) with ⟨xy, hl₂, hk⟩
      rw [show L_p - 1 - (L_p - 1 - p) = p by omega] at hk
      exact ⟨xy, hl₂, hk⟩
    intro d; induction d with
    | zero => intro _; exact ⟨(x₁, y₁), hl, by simpa [L_p] using hqint⟩
    | succ d ih =>
      intro hpd
      rcases ih (by omega) with ⟨xy, hld, hkd⟩
      have hnext : L_p - 1 - d = (L_p - 1 - (d + 1)) + 1 := by omega
      have hlv_d : 1 ≤ dgLvl (g (L_p - 1 - (d + 1))) ∧ dgLvl (g (L_p - 1 - (d + 1))) ≤ 4 := by
        rw [hlvl _ (by omega)]
        rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
        exact hP.2.2.2.1 _ (by omega) (by omega)
      have hmk : ∀ (i₀ j₀ : ℕ) (hi₀ : i₀ ≤ L_p) (hj₀ : j₀ ≤ L_p) (hl₀),
          g (L_p - 1 - (d + 1)) = qVert a' r' q' i₀ j₀ hi₀ hj₀ hl₀ →
          ∃ (xy : Fin (10 * numPairs v + 16) × Fin (10 * numPairs v + 16)),
            ∃ hl₂, g (L_p - 1 - (d + 1)) = .qInt a' r' q' xy.1 xy.2 hl₂ := by
        intro i₀ j₀ hi₀ hj₀ hl₀ hEq
        have hi0 : i₀ ≠ 0 := by
          intro hz; subst hz; rw [hEq, qVert_zero] at hlv_d; simp only [dgLvl_dom] at hlv_d; omega
        have hiL : i₀ ≠ L_p := by
          intro hL; subst hL; rw [hEq, qVert_last] at hlv_d; simp only [dgLvl_rel] at hlv_d; omega
        rcases qVert_interior a' r' q' hi0 hiL hi₀ hj₀ hl₀ with ⟨_, _, hqv⟩
        exact ⟨(_, _), _, hEq.trans hqv⟩
      cases hd : (gadgetPath (numPairs v) c).dir (L_p - 1 - (d + 1))
      · have he := hedge _ _ (Or.inr ⟨by rw [hlen]; omega, rfl, hd⟩)
        rw [← hnext, hkd] at he
        rcases digraphEdge_qInt_out he with ⟨i₂, j₂, hi₂, hj₂, h₂, _, _, h2⟩
        exact hmk i₂ j₂ hi₂ hj₂ h₂ h2
      · have he := hedge _ _ (Or.inl ⟨by rw [hlen]; omega, rfl, hd⟩)
        rw [← hnext, hkd] at he
        rcases digraphEdge_qInt_in he with ⟨i₁, j₁, hi₁, hj₁, h₁, _, _, h1⟩
        exact hmk i₁ j₁ hi₁ hj₁ h₁ h1
  let xyFun (p : ℕ) (hp : 0 < p ∧ p < L_p) :
      Fin (10 * numPairs v + 16) × Fin (10 * numPairs v + 16) :=
    Classical.choose (hinv p hp.1 hp.2)
  have hxy_spec : ∀ p (hp : 0 < p ∧ p < L_p),
      ∃ hl₂, g p = .qInt a' r' q' (xyFun p hp).1 (xyFun p hp).2 hl₂ :=
    fun p hp => Classical.choose_spec (hinv p hp.1 hp.2)
  let hom1 (p : ℕ) : ℕ :=
    if hp0 : p = 0 then 0
    else if hp : p < L_p then (xyFun p ⟨by omega, hp⟩).1.val + 1
    else L_p
  let hom2 (p : ℕ) : ℕ :=
    if hp0 : p = 0 then 0
    else if hp : p < L_p then (xyFun p ⟨by omega, hp⟩).2.val + 1
    else L_p
  have hhom_le1 : ∀ p ≤ L_p, hom1 p ≤ L_p := fun p _ => by
    simp only [hom1]; split_ifs with a b
    · omega
    · have := (xyFun p ⟨by omega, b⟩).1.isLt; omega
    · exact le_rfl
  have hhom_le2 : ∀ p ≤ L_p, hom2 p ≤ L_p := fun p _ => by
    simp only [hom2]; split_ifs with a b
    · omega
    · have := (xyFun p ⟨by omega, b⟩).2.isLt; omega
    · exact le_rfl
  have hhom_lvl : ∀ p (hp : p ≤ L_p),
      (gadgetPath (numPairs v) q'.fst).lvl (hom1 p) =
        (gadgetPath (numPairs v) q'.snd).lvl (hom2 p) := by
    intro p hp
    have hP1 := gadgetPath_isBalanced5 (numPairs v) q'.fst
    have hP2 := gadgetPath_isBalanced5 (numPairs v) q'.snd
    rw [OrientedPath.isBalanced5_iff] at hP1 hP2; rw [gadgetPath_len] at hP1 hP2
    by_cases hp0 : p = 0
    · simp only [hom1, hom2, hp0, ↓reduceDIte]; rw [hP1.2.1, hP2.2.1]
    · by_cases hpL : p < L_p
      · simp only [hom1, hom2, hp0, hpL, ↓reduceDIte]
        rcases hxy_spec p ⟨by omega, hpL⟩ with ⟨hl₂, _⟩
        exact hl₂
      · simp only [hom1, hom2, hp0, hpL, ↓reduceDIte]; rw [hP1.2.2.1, hP2.2.2.1]
  have hhom_vert : ∀ p (hp : p ≤ L_p),
      g p = qVert a' r' q' (hom1 p) (hom2 p) (hhom_le1 p hp) (hhom_le2 p hp) (hhom_lvl p hp) := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      rcases hinv 1 (by omega) (by omega) with ⟨xy1, hl1, hk1⟩
      have hstep0 : (gadgetPath (numPairs v) c).Edge 0 1 := by
        cases hd : (gadgetPath (numPairs v) c).dir 0
        · exfalso
          have := hP.lvl_edge (Or.inr ⟨by rw [hlen]; omega, rfl, hd⟩)
          rw [OrientedPath.isBalanced5_iff] at hP; rw [hP.2.1] at this; omega
        · exact Or.inl ⟨by rw [hlen]; omega, rfl, hd⟩
      have he := hedge 0 1 hstep0
      rw [hk1] at he
      rcases digraphEdge_qInt_in he with ⟨i₁, j₁, hi₁, hj₁, h₁, _, _, h1⟩
      have h0_lvl := hlvl 0 (Nat.zero_le L_p)
      rw [OrientedPath.isBalanced5_iff] at hP
      rw [hP.2.1, h1, dgLvl_qVert a' r' q' hi₁ hj₁ h₁] at h0_lvl
      have hP1 := gadgetPath_isBalanced5 (numPairs v) q'.fst
      rw [OrientedPath.isBalanced5_iff] at hP1; rw [gadgetPath_len] at hP1
      have hi1_0 : i₁ = 0 := by
        by_contra hne
        by_cases hlt : i₁ < L_p
        · have := (hP1.2.2.2.1 i₁ (by omega) hlt).1; omega
        · have hEq : i₁ = L_p := by omega
          rw [hEq, hP1.2.2.1] at h0_lvl; omega
      subst hi1_0; rw [h1, qVert_zero]; simp only [hom1, ↓reduceDIte, qVert_zero]
    · by_cases hpL : p < L_p
      · rcases hxy_spec p ⟨by omega, hpL⟩ with ⟨hl₂, hspec3⟩
        rw [hspec3]
        have hne0 : (xyFun p ⟨by omega, hpL⟩).1.val + 1 ≠ 0 := by omega
        have hneL : (xyFun p ⟨by omega, hpL⟩).1.val + 1 ≠ L_p := by
          have := (xyFun p ⟨by omega, hpL⟩).1.isLt; omega
        have hle1 : (xyFun p ⟨by omega, hpL⟩).1.val + 1 ≤ L_p := by omega
        have hle2 : (xyFun p ⟨by omega, hpL⟩).2.val + 1 ≤ L_p := by
          have := (xyFun p ⟨by omega, hpL⟩).2.isLt; omega
        rcases qVert_interior a' r' q' hne0 hneL hle1 hle2 hl₂ with ⟨_, _, hqv⟩
        simp only [hom1, hom2, hp0, hpL, ↓reduceDIte]
        rw [hqv]
        have hqeq : ∀ (a b c d : Fin (10 * numPairs v + 16)) h₁ h₂, a = c → b = d →
            DigraphVertex.qInt a' r' q' a b h₁ = .qInt a' r' q' c d h₂ := by
          rintro _ _ _ _ _ _ rfl rfl; rfl
        exact hqeq _ _ _ _ _ _ (Fin.ext (by dsimp)) (Fin.ext (by dsimp))
      · have hp_eq : p = L_p := by omega
        subst hp_eq
        rw [hrB]
        simp only [hom1, hp0, hpL, ↓reduceDIte]
        exact (qVert_last a' r' q' _ _).symm
  have hhom_edges : ∀ u w, (gadgetPath (numPairs v) c).Edge u w →
      (gadgetPath (numPairs v) q'.fst).Edge (hom1 u) (hom1 w) ∧
      (gadgetPath (numPairs v) q'.snd).Edge (hom2 u) (hom2 w) := by
    intro u w he
    have hu : u ≤ L_p := by
      rw [← hlen]; rcases he with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> omega
    have hw : w ≤ L_p := by
      rw [← hlen]; rcases he with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> omega
    have hde := hedge u w he
    rw [hhom_vert u hu, hhom_vert w hw] at hde
    have hP1 := gadgetPath_isBalanced5 (numPairs v) q'.fst
    rw [OrientedPath.isBalanced5_iff] at hP1; rw [gadgetPath_len] at hP1
    have hmid : (hom1 u ≠ 0 ∧ hom1 u ≠ L_p) ∨ (hom1 w ≠ 0 ∧ hom1 w ≠ L_p) := by
      have hlv := digraphVertex_edge_lvl hde
      rw [dgLvl_qVert, dgLvl_qVert] at hlv
      by_cases hu0 : hom1 u = 0
      · right
        have hw0 : hom1 w ≠ 0 := by intro hEq; rw [hu0, hEq] at hlv; omega
        refine ⟨hw0, fun hwL => ?_⟩
        rw [hu0, hwL, hP1.2.1, hP1.2.2.1] at hlv; omega
      · by_cases huL : hom1 u = L_p
        · rw [huL, hP1.2.2.1] at hlv
          have := digraphVertex_lvl_le_five
            (qVert a' r' q' (hom1 w) (hom2 w) (hhom_le1 w hw) (hhom_le2 w hw) (hhom_lvl w hw))
          rw [dgLvl_qVert] at this; omega
        · exact Or.inl ⟨hu0, huL⟩
    rcases hmid with ⟨h0', hL'⟩ | ⟨h0', hL'⟩
    · rcases qVert_interior a' r' q' h0' hL' (hhom_le1 u hu) (hhom_le2 u hu)
        (hhom_lvl u hu) with ⟨hj0, _, hqint⟩
      rw [hqint] at hde
      rcases digraphEdge_qInt_out hde with ⟨i₂, j₂, hi₂, hj₂, h₂, he1, he2, h2⟩
      rcases qVert_injective a' r' q' (hhom_le1 w hw) hi₂ (hhom_le2 w hw) hj₂
        (hhom_lvl w hw) h₂ h2 with ⟨ha2, hb2⟩
      rw [← ha2, show hom1 u - 1 + 1 = hom1 u by omega] at he1
      rw [← hb2, show hom2 u - 1 + 1 = hom2 u by omega] at he2
      exact ⟨he1, he2⟩
    · rcases qVert_interior a' r' q' h0' hL' (hhom_le1 w hw) (hhom_le2 w hw)
        (hhom_lvl w hw) with ⟨hj0, _, hqint⟩
      rw [hqint] at hde
      rcases digraphEdge_qInt_in hde with ⟨i₁, j₁, hi₁, hj₁, h₁, he1, he2, h1⟩
      rcases qVert_injective a' r' q' (hhom_le1 u hu) hi₁ (hhom_le2 u hu) hj₁
        (hhom_lvl u hu) h₁ h1 with ⟨ha1, hb1⟩
      rw [← ha1, show hom1 w - 1 + 1 = hom1 w by omega] at he1
      rw [← hb1, show hom2 w - 1 + 1 = hom2 w by omega] at he2
      exact ⟨he1, he2⟩
  have hh1 : (gadgetPath (numPairs v) c).HasHom (gadgetPath (numPairs v) q'.fst) :=
    ⟨hom1, rfl, by rw [hlen, gadgetPath_len]; simp [hom1, L_p],
      fun p hp => by rw [hlen] at hp; rw [gadgetPath_len]; exact hhom_le1 p hp,
      fun u w he => (hhom_edges u w he).1⟩
  have hh2 : (gadgetPath (numPairs v) c).HasHom (gadgetPath (numPairs v) q'.snd) :=
    ⟨hom2, rfl, by rw [hlen, gadgetPath_len]; simp [hom2, L_p],
      fun p hp => by rw [hlen] at hp; rw [gadgetPath_len]; exact hhom_le2 p hp,
      fun u w he => (hhom_edges u w he).2⟩
  have heq1 := (gadgetPath_hom_iff (numPairs v) _ _).mp hh1
  have heq2 := (gadgetPath_hom_iff (numPairs v) _ _).mp hh2
  have hlt_q := q'.lt
  rw [← heq1, ← heq2] at hlt_q
  exact lt_irrefl _ hlt_q

/-- Soundness of `fwdReduce`: if `fwdReduce v badNull X` admits a homomorphism to `D'(B)` (with
`Nonempty B` and `hbad`), then `X` admits a homomorphism to `B`. -/
theorem fwdReduce_sound {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {B : Type} [L.Structure B] (hB : Nonempty B)
    (badNull : List Bool)
    (hbad : ∀ (i : Fin v.count) (h : v.arity i = 0),
      badNull.getD i.val false = true ↔
        ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h : Fin (v.arity i) → B))
    {X : EncodedStructure} (hwf : v.WellFormed X)
    (hh : let := digraphVocab.decode (fwdReduce v badNull X);
      Nonempty (Fin (fwdReduce v badNull X).1 →[digraphLang] DigraphVertex v B)) :
    let := v.decode X; Nonempty (Fin X.1 →[L] B) := by
  have hshape : v.checkShape X = true := (v.checkShape_eq_true_iff X).mpr hwf
  have hnull : (List.finRange v.count).any (fun i =>
      decide (v.arity i = 0) && badNull.getD i.val false &&
        (X.2.getD i.val []).getD 0 false) = false := by
    by_contra htrue
    have htr : (List.finRange v.count).any (fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false &&
          (X.2.getD i.val []).getD 0 false) = true := Bool.eq_true_of_not_eq_false htrue
    have hred : fwdReduce v badNull X = loopDigraph := by
      dsimp only [fwdReduce]; rw [htr]; simp
    rw [hred] at hh
    have hno := loopDigraph_mem_no_of_isLoopless
      (⟨digraphVertexMap v (Hom.id _ _)⟩ : Nonempty (DigraphVertex v B →[digraphLang] _))
      (digraphVertex_isLoopless v B)
    rw [mem_no_pcspProblem] at hno
    exact hno.2.false hh.some
  have hred : fwdReduce v badNull X =
      encodeDigraph (fwdNumVerts v X.1)
        (((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten) := by
    dsimp only [fwdReduce]; rw [hshape, hnull]; rfl
  rw [hred] at hh
  rcases hh with ⟨h⟩
  let V := X.1
  let M := v.maxArity
  let N := numPairs v
  let L_p := 10 * N + 17
  let I_p := 10 * N + 16
  have hN : N = numPairs v := rfl
  have hLp : L_p = 10 * numPairs v + 17 := rfl
  have hIp : I_p = 10 * numPairs v + 16 := rfl
  let edgesFwd := ((List.finRange v.count).map fun k => fwdEdgesFor v k X).flatten
  let hF : Fin (fwdNumVerts v V) → DigraphVertex v B := h
  have h_edge : ∀ (u w : Fin (fwdNumVerts v V)), (u.val, w.val) ∈ edgesFwd →
      DigraphEdge (hF u) (hF w) := by
    intro u w hm
    let := digraphVocab.decode (encodeDigraph (fwdNumVerts v X.1) edgesFwd)
    exact h.map_rel digraphEdge ![u, w] ((relMap_decode_encodeDigraph ![u, w]).mpr hm)
  let fFun : Fin V → B := fun u =>
    match hF ⟨u.val, by unfold fwdNumVerts; omega⟩ with
    | .dom b => b
    | _ => hB.some
  let := v.decode X
  refine ⟨⟨fFun, fun f' => isEmptyElim f', fun {n} r x hrel => ?_⟩⟩
  let i : Fin v.count := v.symbol.symm ⟨n, r⟩
  have hsym : v.symbol i = ⟨n, r⟩ := v.symbol.apply_symm_apply ⟨n, r⟩
  have har : v.arity i = n := congrArg Sigma.fst hsym
  by_cases h0 : v.arity i = 0
  · have hnotbad : badNull.getD i.val false = false := by
      by_contra hbt
      have hbtr : badNull.getD i.val false = true := Bool.eq_true_of_not_eq_false hbt
      rw [v.relMap_decode] at hrel
      have hidx : v.index ⟨n, r⟩ = i.val := rfl
      have hti : tupleIndex x = 0 := by simp [tupleIndex_apply, har.symm.trans h0]
      have hxi : (X.2.getD i.val []).getD 0 false = true := by
        simpa [Vocabulary.table, hidx, hti] using hrel
      have hany : (List.finRange v.count).any (fun k =>
          decide (v.arity k = 0) && badNull.getD k.val false &&
            (X.2.getD k.val []).getD 0 false) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, by
          simp only [h0, decide_true, hbtr, hxi, Bool.and_self]⟩
      rw [hany] at hnull; exact Bool.false_ne_true hnull.symm
    have hnot : ¬ ¬ RelMap (v.symbol i).2 (Fin.elim0 ∘ Fin.cast h0 : Fin (v.arity i) → B) := by
      intro hneg; rw [(hbad i h0).mpr hneg] at hnotbad; exact Bool.false_ne_true hnotbad.symm
    have hrelB := Classical.not_not.mp hnot
    exact relMap_of_symbol_eq hsym hrelB fun j => Fin.elim0 (Fin.cast (har.symm.trans h0) j)
  · have hpos : 1 ≤ v.arity i := by omega
    have hV : 0 < V := by
      by_contra hVz
      have hV0 : V = 0 := by omega
      exact Fin.elim0 (hV0 ▸ x ⟨0, by omega⟩)
    let x' : Fin (v.arity i) → Fin V := x ∘ Fin.cast har
    set idx := tupleIndex x'
    have hidx : idx < V ^ v.arity i := tupleIndex_lt x'
    have htbl : (X.2.getD i.val []).getD idx false = true := by
      rw [v.relMap_decode] at hrel
      have hti : tupleIndex x' = tupleIndex x := tupleIndex_comp_cast har x
      have hidx' : v.index ⟨n, r⟩ = i.val := rfl
      simpa [Vocabulary.table, hidx', idx, hti] using hrel
    have hmem_path : ∀ (j : Fin (v.arity i)) (pos : ℕ) (hpos_lt : pos < L_p),
        let P := gadgetPath N (pairIndex v i j)
        let vert (p : ℕ) : ℕ :=
          if p = 0 then (idx / V ^ j.val) % V
          else if p < L_p then fwdPIntId V M I_p i.val idx j.val (p - 1)
          else fwdRelId V M I_p i.val idx
        (if P.dir pos then (vert pos, vert (pos + 1)) else (vert (pos + 1), vert pos)) ∈
          (((List.finRange v.count).map fun k => fwdEdgesFor v k X).flatten) := by
      intro j pos hpos_lt
      rw [List.mem_flatten]
      refine ⟨fwdEdgesFor v i X, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      unfold fwdEdgesFor; simp only [hpos, ↓reduceIte]
      rw [List.mem_flatten]
      refine ⟨_, List.mem_map.mpr ⟨idx, List.mem_filter.mpr ⟨List.mem_range.mpr hidx, htbl⟩, rfl⟩,
        ?_⟩
      rw [List.mem_flatten]
      refine ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨pos, List.mem_range.mpr hpos_lt, rfl⟩
    have hvert_lt : ∀ (j : Fin (v.arity i)) (p : ℕ), p ≤ L_p →
        (if p = 0 then (idx / V ^ j.val) % V
         else if p < L_p then fwdPIntId V M I_p i.val idx j.val (p - 1)
         else fwdRelId V M I_p i.val idx) < fwdNumVerts v V := by
      intro j p hp
      split_ifs with hp0 hplt
      · have := Nat.mod_lt (idx / V ^ j.val) hV; unfold fwdNumVerts; omega
      · exact fwdPIntId_lt v hV hidx (by omega)
      · exact fwdRelId_lt v hV hidx
    have hpath_edge : ∀ (j : Fin (v.arity i)) (p₁ p₂ : ℕ),
        (gadgetPath N (pairIndex v i j)).Edge p₁ p₂ →
        ∃ (hp₁ : p₁ ≤ L_p) (hp₂ : p₂ ≤ L_p),
          DigraphEdge (hF ⟨_, hvert_lt j p₁ hp₁⟩) (hF ⟨_, hvert_lt j p₂ hp₂⟩) := by
      intro j p₁ p₂ hedge
      have hlen : (gadgetPath N (pairIndex v i j)).len = L_p := gadgetPath_len N _
      rcases hedge with ⟨hlt, rfl, hd⟩ | ⟨hlt, rfl, hd⟩
      · rw [hlen] at hlt
        refine ⟨by omega, by omega, ?_⟩
        have hm := hmem_path j p₁ hlt; simp only [hd, ↓reduceIte] at hm
        exact h_edge ⟨_, hvert_lt j p₁ (by omega)⟩ ⟨_, hvert_lt j (p₁ + 1) (by omega)⟩ hm
      · rw [hlen] at hlt
        refine ⟨by omega, by omega, ?_⟩
        have hm := hmem_path j p₂ hlt; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
        exact h_edge ⟨_, hvert_lt j (p₂ + 1) (by omega)⟩ ⟨_, hvert_lt j p₂ (by omega)⟩ hm
    have hpath_lvl : ∀ (j : Fin (v.arity i)) (p : ℕ) (hp : p ≤ L_p),
        dgLvl (hF ⟨_, hvert_lt j p hp⟩) = (gadgetPath N (pairIndex v i j)).lvl p := by
      intro j p hp
      have hP := gadgetPath_isBalanced5 N (pairIndex v i j)
      have hlen : (gadgetPath N (pairIndex v i j)).len = L_p := gadgetPath_len N _
      have hstep : ∀ q (hq : q ≤ L_p),
          (dgLvl (hF ⟨_, hvert_lt j q hq⟩) : ℤ) - (gadgetPath N (pairIndex v i j)).lvl q =
          (dgLvl (hF ⟨_, hvert_lt j 0 (Nat.zero_le L_p)⟩) : ℤ) -
            (gadgetPath N (pairIndex v i j)).lvl 0 := by
        intro q hq
        induction q with
        | zero => rfl
        | succ q ih =>
          have hq' : q < L_p := by omega
          have hih := ih (by omega)
          cases hd : (gadgetPath N (pairIndex v i j)).dir q
          · rcases hpath_edge j (q + 1) q (Or.inr ⟨hlen ▸ hq', rfl, hd⟩) with ⟨_, _, he⟩
            have h1 := digraphVertex_edge_lvl he
            have h2 := hP.lvl_edge (Or.inr ⟨hlen ▸ hq', rfl, hd⟩)
            omega
          · rcases hpath_edge j q (q + 1) (Or.inl ⟨hlen ▸ hq', rfl, hd⟩) with ⟨_, _, he⟩
            have h1 := digraphVertex_edge_lvl he
            have h2 := hP.lvl_edge (Or.inl ⟨hlen ▸ hq', rfl, hd⟩)
            omega
      rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
      have hL := hstep L_p le_rfl; rw [hP.2.1, hP.2.2.1] at hL
      have h0le := digraphVertex_lvl_le_five (hF ⟨_, hvert_lt j 0 (Nat.zero_le L_p)⟩)
      have hLle := digraphVertex_lvl_le_five (hF ⟨_, hvert_lt j L_p le_rfl⟩)
      have h0eq : dgLvl (hF ⟨_, hvert_lt j 0 (Nat.zero_le L_p)⟩) = 0 := by omega
      have hq := hstep p hp; rw [hP.2.1, h0eq] at hq; omega
    have hj0 : Fin (v.arity i) := ⟨0, by omega⟩
    have hrel_lvl : dgLvl (hF ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩) = 5 := by
      have h5 := hpath_lvl hj0 L_p le_rfl
      have hP := gadgetPath_isBalanced5 N (pairIndex v i hj0)
      rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
      have hEq : (⟨_, hvert_lt hj0 L_p le_rfl⟩ : Fin (fwdNumVerts v V)) =
          ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ := by
        apply Fin.ext; dsimp; split_ifs <;> omega
      rw [← hEq, h5, hP.2.2.1]
    obtain ⟨rB, hrB⟩ : ∃ rB : PosRel v B,
        hF ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ = .rel rB := by
      cases hval : hF ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ with
      | rel rB => exact ⟨rB, rfl⟩
      | dom _ => rw [hval] at hrel_lvl; simp only [dgLvl_dom] at hrel_lvl; omega
      | pInt r' j' k' =>
        rw [hval, dgLvl_pInt] at hrel_lvl
        have hP := gadgetPath_isBalanced5 (numPairs v) (pairIndex v r'.1 j')
        rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
        have := (hP.2.2.2.1 (k'.val + 1) (by omega) (by omega)).2; omega
      | qInt _ _ q' x' _ _ =>
        rw [hval, dgLvl_qInt] at hrel_lvl
        have hP := gadgetPath_isBalanced5 (numPairs v) q'.fst
        rw [OrientedPath.isBalanced5_iff] at hP; rw [gadgetPath_len] at hP
        have := (hP.2.2.2.1 (x'.val + 1) (by omega) (by omega)).2; omega
      | p4 ℓ => rw [hval] at hrel_lvl; simp only [dgLvl_p4] at hrel_lvl; omega
    have hcoord : ∀ j : Fin (v.arity i),
        ∃ hi_eq : rB.1 = i, fFun (x' j) = rB.2.1 (Fin.cast (congrArg v.arity hi_eq.symm) j) := by
      intro j
      have hP := gadgetPath_isBalanced5 N (pairIndex v i j)
      have hlen : (gadgetPath N (pairIndex v i j)).len = L_p := gadgetPath_len N _
      have hstep_end : (gadgetPath N (pairIndex v i j)).Edge (L_p - 1) L_p := by
        cases hd : (gadgetPath N (pairIndex v i j)).dir (L_p - 1)
        · exfalso
          have h1 := hP.lvl_edge (Or.inr ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩)
          rw [OrientedPath.isBalanced5_iff] at hP; rw [hlen] at hP
          rw [hP.2.2.1] at h1
          have := (hP.2.2.2.1 (L_p - 1) (by omega) (by omega)).2; omega
        · exact Or.inl ⟨by rw [hlen]; omega, show L_p = L_p - 1 + 1 by omega, hd⟩
      have hedge_end : DigraphEdge (hF ⟨_, hvert_lt j (L_p - 1) (by omega)⟩) (.rel rB) := by
        rcases hpath_edge j (L_p - 1) L_p hstep_end with ⟨_, _, he⟩
        have hEq : (⟨_, hvert_lt j L_p le_rfl⟩ : Fin (fwdNumVerts v V)) =
            ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ := by
          apply Fin.ext; dsimp; split_ifs <;> omega
        rwa [hEq, hrB] at he
      have h1_lvl : dgLvl (hF ⟨_, hvert_lt j (L_p - 1) (by omega)⟩) = 4 := by
        have hlv := digraphVertex_edge_lvl hedge_end
        simp only [dgLvl_rel] at hlv
        exact Nat.succ_inj.mp hlv.symm
      let gPath (p : ℕ) : DigraphVertex v B :=
        if hp : p ≤ L_p then hF ⟨_, hvert_lt j p hp⟩ else .rel rB
      have hgPath_end : gPath (10 * numPairs v + 17) = .rel rB := by
        simp only [gPath, show 10 * numPairs v + 17 ≤ L_p from le_rfl, ↓reduceDIte]
        have hEq : (⟨_, hvert_lt j L_p le_rfl⟩ : Fin (fwdNumVerts v V)) =
            ⟨fwdRelId V M I_p i.val idx, fwdRelId_lt v hV hidx⟩ := by
          apply Fin.ext; dsimp; split_ifs <;> omega
        rw [hEq, hrB]
      have hgPath_edge : ∀ u w, (gadgetPath (numPairs v) (pairIndex v i j)).Edge u w →
          DigraphEdge (gPath u) (gPath w) := fun u w he => by
        rcases hpath_edge j u w he with ⟨hu, hw, hde⟩
        simpa only [gPath, hu, hw, ↓reduceDIte] using hde
      have hgPath_lvl : ∀ p ≤ 10 * numPairs v + 17,
          dgLvl (gPath p) = (gadgetPath (numPairs v) (pairIndex v i j)).lvl p := fun p hp => by
        have hp' : p ≤ L_p := hp
        simp only [gPath, hp', ↓reduceDIte]
        exact hpath_lvl j p hp'
      have hgPath_pen : gPath (10 * numPairs v + 16) =
          hF ⟨_, hvert_lt j (L_p - 1) (by omega)⟩ := by
        simp only [gPath, show 10 * numPairs v + 16 ≤ L_p by omega, ↓reduceDIte]
        congr 1
      cases hval : hF ⟨_, hvert_lt j (L_p - 1) (by omega)⟩ with
      | pInt r' j' k' =>
        rcases path_to_pInt (pairIndex v i j) gPath rB hgPath_end hgPath_edge hgPath_lvl
            r' j' k' (hgPath_pen.trans hval) with ⟨hr_eq, hpeq, h0eq⟩
        subst hr_eq
        rcases pairIndex_injective v hpeq with ⟨hi_eq, hj_eq⟩
        refine ⟨hi_eq, ?_⟩
        have hj'_eq : j' = Fin.cast (congrArg v.arity hi_eq.symm) j := Fin.ext hj_eq
        have htj : (x' j).val = (idx / V ^ j.val) % V := by
          have hsym_eq : (tupleEquiv (Equiv.refl (Fin (v.arity i)))).symm ⟨idx, hidx⟩ = x' := by
            apply (tupleEquiv (Equiv.refl (Fin (v.arity i)))).injective
            apply Fin.ext; rw [Equiv.apply_symm_apply, tupleEquiv_apply_val]; rfl
          rw [← hsym_eq]
          exact tupleEquiv_symm_apply_val (Equiv.refl (Fin (v.arity i))) ⟨idx, hidx⟩ j
        have hdom_val : fFun (x' j) = r'.2.1 j' := by
          have h0le : 0 ≤ L_p := Nat.zero_le L_p
          simp only [gPath, h0le, ↓reduceDIte, ↓reduceIte] at h0eq
          have hEq0' : (⟨(idx / V ^ j.val) % V, by
              have := hvert_lt j 0 (Nat.zero_le L_p); simpa using this⟩ :
              Fin (fwdNumVerts v V)) = ⟨(x' j).val, by unfold fwdNumVerts; omega⟩ :=
            Fin.ext htj.symm
          rw [hEq0'] at h0eq
          dsimp [fFun]; rw [h0eq]
        rw [hdom_val, hj'_eq]
      | qInt a' r' q' x₁ y₁ hl =>
        exact (path_to_qInt_false (pairIndex v i j) gPath rB hgPath_end hgPath_edge hgPath_lvl
          a' r' q' x₁ y₁ hl (hgPath_pen.trans hval)).elim
      | dom _ => rw [hval] at h1_lvl; simp only [dgLvl_dom] at h1_lvl; omega
      | rel _ => rw [hval] at h1_lvl; simp only [dgLvl_rel] at h1_lvl; omega
      | p4 _ =>
        have hnp4 : ¬ IsP4Vertex (hF ⟨_, hvert_lt j (L_p - 1) (by omega)⟩) := by
          intro hp4
          cases (isP4Vertex_iff_of_edge hedge_end).mp hp4
        exact (hnp4 (by rw [hval]; trivial)).elim
    have hri : rB.1 = i := (hcoord hj0).1
    have hrelB : RelMap (v.symbol rB.1).2 rB.2.1 := rB.2.2.2
    have hsymB : v.symbol rB.1 = ⟨n, r⟩ := by rw [hri, hsym]
    exact relMap_of_symbol_eq hsymB hrelB fun j => by
      have hcj := (hcoord (Fin.cast har.symm j)).2
      have hx' : x' (Fin.cast har.symm j) = x j := by dsimp [x']
      dsimp only [Function.comp_def]
      rw [← hx', hcj]
      rfl

/-- Polynomial-time computability of `fwdReduce`. -/
theorem computableInPolyTime_fwdReduce {L : FirstOrder.Language.{0, 0}} (v : Vocabulary L)
    (badNull : List Bool) :
    ComputableInPolyTime (fwdReduce v badNull) encStructure encStructure := by
  unfold fwdReduce
  have hshape : ComputableInPolyTime v.checkShape encStructure encBool :=
    v.computableInPolyTime_checkShape
  have hnull : ComputableInPolyTime (fun X : EncodedStructure =>
      (List.finRange v.count).any fun i =>
        decide (v.arity i = 0) && badNull.getD i.val false &&
          (X.2.getD i.val []).getD 0 false) encStructure encBool :=
    anyConst (List.finRange v.count) fun i _ =>
      bool_and' (const (decide (v.arity i = 0) && badNull.getD i.val false))
        (bitsGetDWithInput
          (listGetDWithInput (snd encUnary (encList encBits)) (const i.val) [])
          (const 0) false)
  have hV : ComputableInPolyTime (fun X : EncodedStructure => X.1) encStructure encUnary :=
    fst encUnary (encList encBits)
  have hnumVerts : ComputableInPolyTime (fun X : EncodedStructure => fwdNumVerts v X.1)
      encStructure encUnary := by
    unfold fwdNumVerts
    exact unary_add' hV
      (unary_mul'
        (unary_mul' (const v.count) ((computableInPolyTime_unary_pow v.maxArity).comp hV))
        (const (1 + v.maxArity * (10 * numPairs v + 16))))
  have hfor : ∀ i : Fin v.count, ComputableInPolyTime (fwdEdgesFor v i) encStructure
      (encList (encPair encUnary encUnary)) := fun i => by
    by_cases hpos : 1 ≤ v.arity i
    · have htbl : ComputableInPolyTime (fun X : EncodedStructure => X.2.getD i.val [])
          encStructure encBits :=
        listGetDWithInput (snd encUnary (encList encBits)) (const i.val) []
      have hidxs : ComputableInPolyTime
          (fun X : EncodedStructure =>
            (List.range (X.1 ^ v.arity i)).filter fun idx => (X.2.getD i.val []).getD idx false)
          encStructure (encList encUnary) :=
        filterWithInput (unary_range' ((computableInPolyTime_unary_pow (v.arity i)).comp hV))
          (bitsGetDWithInput (htbl.comp (fst _ _)) (snd _ _) false)
      let fIdx (X : EncodedStructure) (idx : ℕ) : List (ℕ × ℕ) :=
        ((List.finRange (v.arity i)).map fun j =>
          let P := gadgetPath (numPairs v) (pairIndex v i j)
          let vert (pos : ℕ) : ℕ :=
            if pos = 0 then (idx / X.1 ^ j.val) % X.1
            else if pos < 10 * numPairs v + 17 then
              fwdPIntId X.1 v.maxArity (10 * numPairs v + 16) i.val idx j.val (pos - 1)
            else fwdRelId X.1 v.maxArity (10 * numPairs v + 16) i.val idx
          (List.range (10 * numPairs v + 17)).map fun pos =>
            if P.dir pos then (vert pos, vert (pos + 1)) else (vert (pos + 1), vert pos)
        ).flatten
      have hperIdx : ComputableInPolyTime (fun q : EncodedStructure × ℕ => fIdx q.1 q.2)
          (encPair encStructure encUnary) (encList (encPair encUnary encUnary)) := by
        refine (flatten (encPair encUnary encUnary)).comp (mapConst (List.finRange (v.arity i))
          fun j _ => ?_)
        let L_p := 10 * numPairs v + 17
        let I_p := 10 * numPairs v + 16
        let P := gadgetPath (numPairs v) (pairIndex v i j)
        have hV' : ComputableInPolyTime (fun q : EncodedStructure × ℕ => q.1.1)
            (encPair encStructure encUnary) encUnary := hV.comp (fst _ _)
        have hidx' : ComputableInPolyTime (fun q : EncodedStructure × ℕ => q.2)
            (encPair encStructure encUnary) encUnary := snd _ _
        have hrelId : ComputableInPolyTime (fun q : EncodedStructure × ℕ =>
            fwdRelId q.1.1 v.maxArity I_p i.val q.2)
            (encPair encStructure encUnary) encUnary := by
          unfold fwdRelId
          exact unary_add' hV'
            (unary_mul'
              (unary_add' (unary_mul' (const i.val)
                ((computableInPolyTime_unary_pow v.maxArity).comp hV')) hidx')
              (const (1 + v.maxArity * I_p)))
        have hvert : ∀ pos : ℕ, ComputableInPolyTime (fun q : EncodedStructure × ℕ =>
            if pos = 0 then (q.2 / q.1.1 ^ j.val) % q.1.1
            else if pos < L_p then fwdPIntId q.1.1 v.maxArity I_p i.val q.2 j.val (pos - 1)
            else fwdRelId q.1.1 v.maxArity I_p i.val q.2)
            (encPair encStructure encUnary) encUnary := fun pos => by
          split_ifs
          · exact unary_mod' (unary_div' hidx'
              ((computableInPolyTime_unary_pow j.val).comp hV')) hV'
          · unfold fwdPIntId
            exact unary_add' (unary_add' (unary_add' hrelId (const 1)) (const (j.val * I_p)))
              (const (pos - 1))
          · exact hrelId
        exact mapConst (List.range L_p) fun pos _ =>
          ite' (encC := encBool) (const (P.dir pos)) ((hvert pos).prod (hvert (pos + 1)))
            ((hvert (pos + 1)).prod (hvert pos))
      exact ((flatten (encPair encUnary encUnary)).comp (mapWithInput hidxs hperIdx)).of_enc_eq
        fun X => by simp [fwdEdgesFor, hpos, fIdx]
    · exact (const (encOut := encList (encPair encUnary encUnary)) []).of_enc_eq
        fun X => by simp [fwdEdgesFor, hpos]
  have hedges : ComputableInPolyTime
      (fun X : EncodedStructure =>
        ((List.finRange v.count).map fun i => fwdEdgesFor v i X).flatten)
      encStructure (encList (encPair encUnary encUnary)) :=
    (flatten (encPair encUnary encUnary)).comp
      (mapConst (List.finRange v.count) fun i _ => hfor i)
  exact ite' (bool_or' (bool_not.comp hshape) hnull) (const loopDigraph)
    (computableInPolyTime_encodeDigraph.comp (hnumVerts.prod hedges))

end PCSP

end Computability

end PaperLib
