/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.Ordered.QFNumeric
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import PaperLib.Logic.SecondOrder.Krom
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure.Converse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Registers
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Logics.FirstOrder.Ordered.TransitiveClosure
import PaperLib.Logic.SecondOrder.QFInputCursor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Grädel's Theorem (`Σ¹_1-KROM` Captures `NL` Without `BIT`)

This module proves the lower-bound half of Grädel's theorem (1992) and combines it with
`PaperLib.Logic.SecondOrder.Krom` to obtain the complete descriptive complexity characterization:
on canonically ordered finite relational structures equipped with `≤`, successor, `0`, and `max`
(using `FO.Ordered.qfNumericLanguage`, with **no** `BIT` predicate), existential second-order
Krom logic (`Σ¹_1-KROM`) captures nondeterministic logarithmic space (`NL`).

The quantifier-free, `BIT`-free input cursor (`CursorTag`, `cursorMoveQF`, `cursorReadsQF`) is
provided by `PaperLib.Logic.SecondOrder.QFInputCursor`. This module constructs the ternary
work-tape `divPop`/`mulInit`/`mulPhase` micro-loops and the reachability-and-exclusion Krom
clauses simulating any logspace `MultiTapeNTM` deciding the complement query `Kᶜ`.

## Main results

* `PaperLib.Logic.SecondOrder.ESOKromSentence.of_encodedLanguage_mem_NL`: **Grädel's lower
  bound** (`NL ⊆ Σ¹_1-KROM` over `L.sum FO.Ordered.qfNumericLanguage`, without `BIT`).
* `PaperLib.Logic.SecondOrder.qfOrderedKromDefinable_iff_encodedLanguage_mem_NL`: **Grädel's
  theorem** (`Σ¹_1-KROM` captures `NL` on canonically ordered finite structures).

## References

* E. Grädel, *Capturing complexity classes by fragments of second-order logic*, Theoretical
  Computer Science 101 (1992), 35–57. DOI: `10.1016/0304-3975(92)90149-A`.
-/

public section

namespace PaperLib.Logic.SecondOrder

open FirstOrder Language Structure
open Cslib.Logic Cslib.Complexity
open Cslib.Logic.FO.Ordered
open Turing Turing.MultiTapeNTM.ConfigurationGraph
open QFInputCursor

/-! ### Logspace NTM simulation in `Σ¹_1-KROM` (Grädel 1992) -/

section Simulation

variable {L : Language} {v : Vocabulary L} {k K' : ℕ} {State : Type} [Fintype State]

private def symbolOfFin3 : Fin 3 → Option Bool
  | ⟨0, _⟩ => none | ⟨1, _⟩ => some false | ⟨2, _⟩ => some true

private theorem symbolCode_symbolOfFin3 (p : Fin 3) : symbolCode (symbolOfFin3 p) = p.val := by
  fin_cases p <;> rfl

private theorem symbolOfFin3_symbolCode (s : Option Bool) :
    symbolOfFin3 ⟨symbolCode s, symbolCode_lt s⟩ = s := by rcases s with _ | _ | _ <;> rfl

private def outputStepFin3 (o : Fin 3) (b : Option Bool) : Fin 3 :=
  ⟨outputStep o.val b, by
    rcases b with _ | b
    · exact o.isLt
    · dsimp [outputStep]; split_ifs <;> decide⟩

private def writeHead (old : Option Bool) (w : Option (Option Bool)) : Option Bool := w.getD old

private theorem symbolCode_writeHead (old : Option Bool) (w : Option (Option Bool)) :
    symbolCode (writeHead old w) = w.elim (symbolCode old) symbolCode := by cases w <;> rfl

private def popSide : SignType → Bool | .neg => false | _ => true
private def pushSide (d : SignType) : Bool := !popSide d

/-- Slot packing: pack `m` tuples of length `K` into `Fin (m * K)` (`0 < K`). -/
private def packSlots {α : Type*} {m K : ℕ} (hK : 0 < K) (f : Fin m → Fin K → α) :
    Fin (m * K) → α :=
  fun p => f ⟨p.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm K m]; exact p.isLt)⟩
    ⟨p.val % K, Nat.mod_lt _ hK⟩

private def unpackSlots {α : Type*} {m K : ℕ} (g : Fin (m * K) → α) : Fin m → Fin K → α :=
  fun s j => g ⟨K * s.val + j.val, by
    rw [Nat.mul_comm m K]
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left K s.isLt)⟩

private theorem unpackSlots_packSlots {α : Type*} {m K : ℕ} (hK : 0 < K)
    (f : Fin m → Fin K → α) : unpackSlots (packSlots hK f) = f := by
  funext s j; simp only [unpackSlots, packSlots]; congr 1
  · apply Fin.ext; dsimp only; rw [Nat.mul_add_div hK, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Slot index of work tape `i : Fin k` and side `b : Bool` inside `Fin (1 + 2 * k)`. -/
private def stackSlot {k : ℕ} (i : Fin k) (b : Bool) : Fin (1 + 2 * k) :=
  ⟨1 + 2 * i.val + if b then 1 else 0, by have := i.isLt; cases b <;> dsimp <;> omega⟩

private theorem stackSlot_ne_zero {k : ℕ} (i : Fin k) (b : Bool) :
    (stackSlot i b).val ≠ 0 := by
  dsimp [stackSlot]; omega

private theorem stackSlot_decode {k : ℕ} {α : Type*} (f : Fin k → Bool → α) (i : Fin k) (b : Bool) :
    f ⟨((stackSlot i b).val - 1) / 2, by
        dsimp [stackSlot]; have := i.isLt; cases b <;> dsimp <;> omega⟩
      (decide (((stackSlot i b).val - 1) % 2 = 1)) = f i b := by
  have h1 : (stackSlot i b).val - 1 = 2 * i.val + if b then 1 else 0 := by
    dsimp [stackSlot]; omega
  cases b <;> simp [h1, Nat.mul_add_div (by decide : 0 < 2)]

/-- Second-order relation variable index type for simulating a logspace `MultiTapeNTM`. -/
private inductive SimVar (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State) where
  | reach (q : Option State) (o : Fin 3) (heads : Fin k → Option Bool) (cur : CursorTag v)
  | stepTape (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (step : Fin (k + 1))
  | divPop (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (i : Fin k) (phase : Fin 3)
  | mulInit (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (i : Fin k) (rem : Fin 3)
  | mulPhase (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (i : Fin k) (phase : Fin 3)

private noncomputable instance instDecidableEqSimVar (v : Vocabulary L)
    (ntm : MultiTapeNTM k Bool State) : DecidableEq (SimVar v ntm) :=
  Classical.decEq _

private noncomputable instance instFintypeSimVar (v : Vocabulary L)
    (ntm : MultiTapeNTM k Bool State) : Fintype (SimVar v ntm) :=
  let e : SimVar v ntm ≃
      (Option State × Fin 3 × (Fin k → Option Bool) × CursorTag v) ⊕
      (Fin (instructions ntm).length × Fin 3 × (Fin k → Option Bool) × CursorTag v × Fin (k + 1)) ⊕
      (Fin (instructions ntm).length × Fin 3 × (Fin k → Option Bool) × CursorTag v × Fin k ×
        Fin 3 × Fin 3) :=
    ⟨fun | .reach q o h c => .inl (q, o, h, c)
         | .stepTape idx o h c s => .inr (.inl (idx, o, h, c, s))
         | .divPop idx o h c i p => .inr (.inr (idx, o, h, c, i, 0, p))
         | .mulInit idx o h c i p => .inr (.inr (idx, o, h, c, i, 1, p))
         | .mulPhase idx o h c i p => .inr (.inr (idx, o, h, c, i, 2, p)),
     fun | .inl (q, o, h, c) => .reach q o h c
         | .inr (.inl (idx, o, h, c, s)) => .stepTape idx o h c s
         | .inr (.inr (idx, o, h, c, i, ⟨0, _⟩, p)) => .divPop idx o h c i p
         | .inr (.inr (idx, o, h, c, i, ⟨1, _⟩, p)) => .mulInit idx o h c i p
         | .inr (.inr (idx, o, h, c, i, ⟨2, _⟩, p)) => .mulPhase idx o h c i p,
     fun x => by cases x <;> rfl,
     fun x => by
       rcases x with ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _, ⟨_ | _ | _ | _, _⟩, _⟩ <;>
         first | rfl | omega⟩
  Fintype.ofEquiv _ e.symm

private def simArity (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State) (K : ℕ) :
    SimVar v ntm → ℕ
  | .reach _ _ _ _ | .stepTape _ _ _ _ _ => (1 + 2 * k) * K
  | .divPop _ _ _ _ _ _ | .mulInit _ _ _ _ _ _ | .mulPhase _ _ _ _ _ _ => (3 + 2 * k) * K

private abbrev SimWidth (k K : ℕ) : ℕ := (5 + 2 * k) * K

private abbrev SimTerm (L : Language) (k K : ℕ) := (QFLang L).Term (Fin (SimWidth k K))

private def slotT {k K : ℕ} (s : Fin (5 + 2 * k)) (j : Fin K) : SimTerm L k K :=
  .var ⟨K * s.val + j.val, by
    dsimp only [SimWidth]; rw [Nat.mul_comm (5 + 2 * k) K]
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left K s.isLt)⟩

private def cfgArgs {k K : ℕ} (hK : 0 < K) (posT : Fin K → SimTerm L k K)
    (stacksT : Fin k → Bool → Fin K → SimTerm L k K) : Fin ((1 + 2 * k) * K) → SimTerm L k K :=
  packSlots hK fun s =>
    if h0 : s.val = 0 then posT
    else stacksT ⟨(s.val - 1) / 2, by have := s.isLt; omega⟩ (decide ((s.val - 1) % 2 = 1))

private def loopArgs {k K : ℕ} (hK : 0 < K) (posT : Fin K → SimTerm L k K)
    (stacksT : Fin k → Bool → Fin K → SimTerm L k K) (aT bT : Fin K → SimTerm L k K) :
    Fin ((3 + 2 * k) * K) → SimTerm L k K :=
  packSlots hK fun s =>
    if h0 : s.val = 0 then posT
    else if h1 : s.val < 1 + 2 * k then
      stacksT ⟨(s.val - 1) / 2, by omega⟩ (decide ((s.val - 1) % 2 = 1))
    else if s.val = 1 + 2 * k then aT
    else bT

private def cfgVals {k K n : ℕ} (hK : 0 < K) (pos : Fin K → Fin n)
    (stks : Fin k → Bool → Fin K → Fin n) : Fin ((1 + 2 * k) * K) → Fin n :=
  packSlots hK fun s =>
    if h0 : s.val = 0 then pos
    else stks ⟨(s.val - 1) / 2, by have := s.isLt; omega⟩ (decide ((s.val - 1) % 2 = 1))

private def loopVals {k K n : ℕ} (hK : 0 < K) (pos : Fin K → Fin n)
    (stks : Fin k → Bool → Fin K → Fin n) (a b : Fin K → Fin n) :
    Fin ((3 + 2 * k) * K) → Fin n :=
  packSlots hK fun s =>
    if h0 : s.val = 0 then pos
    else if h1 : s.val < 1 + 2 * k then
      stks ⟨(s.val - 1) / 2, by omega⟩ (decide ((s.val - 1) % 2 = 1))
    else if s.val = 1 + 2 * k then a
    else b

private theorem realize_cfgArgs {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] (hK : 0 < K)
    (posT : Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (stacksT : Fin k → Bool → Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (x : Fin (SimWidth k K) → Fin n) :
    (fun p => (cfgArgs hK posT stacksT p).realize x) =
      cfgVals hK (fun j => (posT j).realize x) (fun i b j => (stacksT i b j).realize x) := by
  funext p; dsimp only [cfgArgs, cfgVals, packSlots]; split_ifs <;> rfl

private theorem realize_loopArgs {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] (hK : 0 < K)
    (posT : Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (stacksT : Fin k → Bool → Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (aT bT : Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (x : Fin (SimWidth k K) → Fin n) :
    (fun p => (loopArgs hK posT stacksT aT bT p).realize x) =
      loopVals hK (fun j => (posT j).realize x) (fun i b j => (stacksT i b j).realize x)
        (fun j => (aT j).realize x) (fun j => (bT j).realize x) := by
  funext p; dsimp only [loopArgs, loopVals, packSlots]; split_ifs <;> rfl

private def mkImplClause {v : Vocabulary L} {ntm : MultiTapeNTM k Bool State} {K : ℕ}
    (guard : (QFLang L).Formula (Fin (SimWidth k K))) (hQF : guard.IsQF)
    (src dst : KromAtom (QFLang L) (simArity v ntm K) (Fin (SimWidth k K))) :
    KromClause (QFLang L) (simArity v ntm K) (SimWidth k K) where
  guard := guard
  guard_isQF := hQF
  lits := [{ atom := src, pos := false }, { atom := dst, pos := true }]
  lits_length_le := le_rfl

private theorem realize_mkImplClause {v : Vocabulary L} {ntm : MultiTapeNTM k Bool State}
    {K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)]
    {guard : (QFLang L).Formula (Fin (SimWidth k K))} {hQF : guard.IsQF}
    {src dst : KromAtom (QFLang L) (simArity v ntm K) (Fin (SimWidth k K))}
    (R : ∀ s : SimVar v ntm, Set (Fin (simArity v ntm K s) → Fin n))
    (x : Fin (SimWidth k K) → Fin n) :
    (mkImplClause guard hQF src dst).Realize R x ↔
      (guard.Realize x → src.Realize R x → dst.Realize R x) := by
  simp only [KromClause.realize_iff, mkImplClause, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, KromLit.realize_iff, ↓reduceIte, Bool.false_eq_true]
  tauto

private def updStack {k K : ℕ} {α : Type*} (stks : Fin k → Bool → Fin K → α)
    (i : Fin k) (side : Bool) (val : Fin K → α) : Fin k → Bool → Fin K → α :=
  fun i' b' => if i' = i ∧ b' = side then val else stks i' b'

private def posSlot {k K : ℕ} : Fin K → SimTerm L k K := slotT ⟨0, by omega⟩
private def stacksSlot {k K : ℕ} : Fin k → Bool → Fin K → SimTerm L k K :=
  fun i b => slotT ⟨(stackSlot i b).val, by have := (stackSlot i b).isLt; omega⟩
private def aSlot {k K : ℕ} : Fin K → SimTerm L k K := slotT ⟨1 + 2 * k, by omega⟩
private def bSlot {k K : ℕ} : Fin K → SimTerm L k K := slotT ⟨2 + 2 * k, by omega⟩
private def pos'Slot {k K : ℕ} : Fin K → SimTerm L k K := slotT ⟨3 + 2 * k, by omega⟩
private def b'Slot {k K : ℕ} : Fin K → SimTerm L k K := slotT ⟨4 + 2 * k, by omega⟩
private def zeroTuple {k K : ℕ} : Fin K → SimTerm L k K := fun _ => qfZero

private noncomputable def divPopClauses (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State)
    {K : ℕ} (hKpos : 0 < K) (idx : Fin (instructions ntm).length) (o : Fin 3)
    (h : Fin k → Option Bool) (cur : CursorTag v) (i : Fin k) :
    List (KromClause (QFLang L) (simArity v ntm K) (SimWidth k K)) :=
  let t := (instructions ntm)[idx.val]
  let pSide := popSide (t.action.workTapes i).2
  let hNew : Option Bool := writeHead (t.workTapes i) (t.action.workTapes i).1
  let rem0 : Fin 3 := ⟨symbolCode hNew, symbolCode_lt hNew⟩
  [mkImplClause ⊤ BoundedFormula.isQF_bot.not
      { rel := .stepTape idx o h cur i.castSucc, args := cfgArgs hKpos posSlot stacksSlot }
      { rel := .divPop idx o h cur i 0
        args := loopArgs hKpos posSlot stacksSlot zeroTuple zeroTuple },
   mkImplClause ((qfTupleEq bSlot (stacksSlot i pSide)).not ⊓ qfTupleSucc bSlot b'Slot)
      ((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _))
      { rel := .divPop idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .divPop idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause ((qfTupleEq bSlot (stacksSlot i pSide)).not ⊓ qfTupleSucc bSlot b'Slot)
      ((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _))
      { rel := .divPop idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .divPop idx o h cur i 2, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause ((qfTupleEq bSlot (stacksSlot i pSide)).not ⊓
        qfTupleSucc aSlot pos'Slot ⊓ qfTupleSucc bSlot b'Slot)
      (((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _)).inf (isQF_qfTupleSucc _ _))
      { rel := .divPop idx o h cur i 2, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .divPop idx o h cur i 0, args :=
        loopArgs hKpos posSlot stacksSlot pos'Slot b'Slot }] ++
    ((Finset.univ.toList : List (Fin 3)).map fun ph =>
      mkImplClause (qfTupleEq bSlot (stacksSlot i pSide)) (isQF_qfTupleEq _ _)
        { rel := .divPop idx o h cur i ph, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
        { rel := .mulInit idx o (Function.update h i (symbolOfFin3 ph)) cur i rem0
          args := loopArgs hKpos posSlot (updStack stacksSlot i pSide aSlot) zeroTuple zeroTuple })

private noncomputable def mulClauses (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State)
    {K : ℕ} (hKpos : 0 < K) (idx : Fin (instructions ntm).length) (o : Fin 3)
    (h : Fin k → Option Bool) (cur : CursorTag v) (i : Fin k) :
    List (KromClause (QFLang L) (simArity v ntm K) (SimWidth k K)) :=
  let uSide := pushSide (((instructions ntm)[idx.val]).action.workTapes i).2
  [mkImplClause (qfTupleSucc bSlot b'Slot) (isQF_qfTupleSucc _ _)
      { rel := .mulInit idx o h cur i 2, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulInit idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause (qfTupleSucc bSlot b'Slot) (isQF_qfTupleSucc _ _)
      { rel := .mulInit idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulInit idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause ⊤ BoundedFormula.isQF_bot.not
      { rel := .mulInit idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulPhase idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot },
   mkImplClause (qfTupleEq aSlot (stacksSlot i uSide)) (isQF_qfTupleEq _ _)
      { rel := .mulPhase idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .stepTape idx o h cur i.succ
        args := cfgArgs hKpos posSlot (updStack stacksSlot i uSide bSlot) },
   mkImplClause ((qfTupleEq aSlot (stacksSlot i uSide)).not ⊓ qfTupleSucc bSlot b'Slot)
      ((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _))
      { rel := .mulPhase idx o h cur i 0, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulPhase idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause (qfTupleSucc bSlot b'Slot) (isQF_qfTupleSucc _ _)
      { rel := .mulPhase idx o h cur i 1, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulPhase idx o h cur i 2, args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot },
   mkImplClause (qfTupleSucc aSlot pos'Slot ⊓ qfTupleSucc bSlot b'Slot)
      ((isQF_qfTupleSucc _ _).inf (isQF_qfTupleSucc _ _))
      { rel := .mulPhase idx o h cur i 2, args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
      { rel := .mulPhase idx o h cur i 0, args :=
        loopArgs hKpos posSlot stacksSlot pos'Slot b'Slot }]

private noncomputable def simClauses (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State)
    (K : ℕ) (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K) :
    List (KromClause (QFLang L) (simArity v ntm K) (SimWidth k K)) :=
  have hKpos : 0 < K := by omega
  let startCl : KromClause (QFLang L) (simArity v ntm K) (SimWidth k K) :=
    ⟨⊤, BoundedFormula.isQF_bot.not,
     [{ atom := ⟨.reach (some ntm.q₀) 0 (fun _ => none) (.card false),
                 cfgArgs hKpos zeroTuple (fun _ _ => zeroTuple)⟩, pos := true }], by simp⟩
  let exclCls := (Finset.univ.toList : List ((Fin k → Option Bool) × CursorTag v)).map fun ⟨h, c⟩ =>
    (⟨⊤, BoundedFormula.isQF_bot.not,
      [{ atom := ⟨.reach none 1 h c, cfgArgs hKpos posSlot stacksSlot⟩, pos := false }],
      by simp⟩ : KromClause (QFLang L) (simArity v ntm K) (SimWidth k K))
  let entryCls :=
    (Finset.univ.toList :
      List (Fin (instructions ntm).length × Fin 3 × CursorTag v × CursorTag v)).map
      fun ⟨idx, o, cur, cur'⟩ =>
        let t := (instructions ntm)[idx.val]
        let g := cursorValidQF v cur posSlot ⊓ cursorReadsQF v har cur t.input posSlot ⊓
          cursorMoveQF v t.action.inputTape cur cur' posSlot pos'Slot
        mkImplClause g
          (((isQF_cursorValidQF _ _ _).inf (isQF_cursorReadsQF _ _ _ _ _)).inf
            (isQF_cursorMoveQF _ _ _ _ _ _))
          { rel := .reach (some t.state) o t.workTapes cur
            args := cfgArgs hKpos posSlot stacksSlot }
          { rel := .stepTape idx (outputStepFin3 o t.action.output) t.workTapes cur' 0
            args := cfgArgs hKpos pos'Slot stacksSlot }
  let tapeZeroCls :=
    (Finset.univ.toList :
      List (Fin (instructions ntm).length × Fin 3 × (Fin k → Option Bool) ×
        CursorTag v × Fin k)).filterMap fun ⟨idx, o, h, cur, i⟩ =>
        let t := (instructions ntm)[idx.val]
        if (t.action.workTapes i).2 = .zero then
          let h' := Function.update h i (writeHead (h i) (t.action.workTapes i).1)
          some (mkImplClause ⊤ BoundedFormula.isQF_bot.not
            { rel := .stepTape idx o h cur i.castSucc
              args := cfgArgs hKpos posSlot stacksSlot }
            { rel := .stepTape idx o h' cur i.succ
              args := cfgArgs hKpos posSlot stacksSlot })
        else none
  let tapeMoveCls :=
    (Finset.univ.toList :
      List (Fin (instructions ntm).length × Fin 3 × (Fin k → Option Bool) ×
        CursorTag v × Fin k)).flatMap fun ⟨idx, o, h, cur, i⟩ =>
        if (((instructions ntm)[idx.val]).action.workTapes i).2 = .zero then []
        else divPopClauses v ntm hKpos idx o h cur i ++ mulClauses v ntm hKpos idx o h cur i
  let finishCls :=
    (Finset.univ.toList :
      List (Fin (instructions ntm).length × Fin 3 × (Fin k → Option Bool) × CursorTag v)).map
      fun ⟨idx, o, h, cur⟩ =>
        let t := (instructions ntm)[idx.val]
        mkImplClause ⊤ BoundedFormula.isQF_bot.not
          { rel := .stepTape idx o h cur (Fin.last k)
            args := cfgArgs hKpos posSlot stacksSlot }
          { rel := .reach t.action.state o h cur
            args := cfgArgs hKpos posSlot stacksSlot }
  startCl :: exclCls ++ entryCls ++ tapeZeroCls ++ tapeMoveCls ++ finishCls

private noncomputable def simSentence (v : Vocabulary L) (ntm : MultiTapeNTM k Bool State)
    (K : ℕ) (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K) :
    ESOKromSentence (QFLang L) :=
  ⟨SimVar v ntm, inferInstance, simArity v ntm K, SimWidth k K, simClauses v ntm K hK har⟩

/-- Evaluation helper: build a valuation `x : Fin (SimWidth k K) → Fin n` from the 6 slots. -/
private def mkEnv {k K n : ℕ} (hK : 0 < K) (pos : Fin K → Fin n)
    (stks : Fin k → Bool → Fin K → Fin n) (a b pos' b' : Fin K → Fin n) :
    Fin (SimWidth k K) → Fin n :=
  packSlots hK fun s =>
    if h0 : s.val = 0 then pos
    else if h1 : s.val < 1 + 2 * k then
      stks ⟨(s.val - 1) / 2, by omega⟩ (decide ((s.val - 1) % 2 = 1))
    else if s.val = 1 + 2 * k then a
    else if s.val = 2 + 2 * k then b
    else if s.val = 3 + 2 * k then pos'
    else b'

private theorem eval_posSlot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] (hK : 0 < K)
    (pos : Fin K → Fin n) (stks : Fin k → Bool → Fin K → Fin n) (a b pos' b' : Fin K → Fin n) :
    (fun j => (posSlot (L := L) j).realize (mkEnv hK pos stks a b pos' b')) = pos :=
  funext fun j => by
    simp [posSlot, slotT, mkEnv, packSlots, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem eval_stacksSlot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] (hK : 0 < K)
    (pos : Fin K → Fin n) (stks : Fin k → Bool → Fin K → Fin n) (a b pos' b' : Fin K → Fin n)
    (i : Fin k) (side : Bool) :
    (fun j => (stacksSlot (L := L) i side j).realize (mkEnv hK pos stks a b pos' b')) =
      stks i side := funext fun j => by
  simp only [stacksSlot, slotT, Term.realize_var, mkEnv, packSlots, Nat.mul_add_div hK,
    Nat.div_eq_of_lt j.isLt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
    stackSlot_ne_zero, ↓reduceDIte, (stackSlot i side).isLt]
  exact congrFun (stackSlot_decode stks i side) j

private theorem eval_stacksSlot_fn {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] (hK : 0 < K)
    (pos : Fin K → Fin n) (stks : Fin k → Bool → Fin K → Fin n) (a b pos' b' : Fin K → Fin n) :
    (fun i side j => (stacksSlot (L := L) i side j).realize (mkEnv hK pos stks a b pos' b')) =
      stks :=
  funext fun i => funext fun side => eval_stacksSlot hK pos stks a b pos' b' i side

private theorem eval_aSlot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] {hK : 0 < K}
    {pos a b pos' b' : Fin K → Fin n} {stks : Fin k → Bool → Fin K → Fin n} :
    (fun j => (aSlot (L := L) j).realize (mkEnv hK pos stks a b pos' b')) = a :=
  funext fun j => by simp [aSlot, slotT, mkEnv, packSlots, Nat.mul_add_div hK,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem eval_bSlot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] {hK : 0 < K}
    {pos a b pos' b' : Fin K → Fin n} {stks : Fin k → Bool → Fin K → Fin n} :
    (fun j => (bSlot (L := L) j).realize (mkEnv hK pos stks a b pos' b')) = b :=
  funext fun j => by simp [bSlot, slotT, mkEnv, packSlots, Nat.mul_add_div hK,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem eval_pos'Slot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] {hK : 0 < K}
    {pos a b pos' b' : Fin K → Fin n} {stks : Fin k → Bool → Fin K → Fin n} :
    (fun j => (pos'Slot (L := L) j).realize (mkEnv hK pos stks a b pos' b')) = pos' :=
  funext fun j => by simp [pos'Slot, slotT, mkEnv, packSlots, Nat.mul_add_div hK,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem eval_b'Slot {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)] {hK : 0 < K}
    {pos a b pos' b' : Fin K → Fin n} {stks : Fin k → Bool → Fin K → Fin n} :
    (fun j => (b'Slot (L := L) j).realize (mkEnv hK pos stks a b pos' b')) = b' :=
  funext fun j => by simp [b'Slot, slotT, mkEnv, packSlots, Nat.mul_add_div hK,
    Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

private theorem lt_succ_iff_of_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    (j.val < i.val + 1) ↔ (j.val < i.val) := by
  have := Fin.val_ne_of_ne h; omega

private theorem signType_cases (x : SignType) : x = .neg ∨ x = .zero ∨ x = .pos := by
  cases x <;> simp

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

private theorem eval_updStack {k K n : ℕ} [L.Structure (Fin n)] [Fact (2 ≤ n)]
    (stks : Fin k → Bool → Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (i : Fin k) (side : Bool) (val : Fin K → (QFLang L).Term (Fin (SimWidth k K)))
    (x : Fin (SimWidth k K) → Fin n) :
    (fun i' b' j => (updStack stks i side val i' b' j).realize x) =
      updStack (fun i' b' j => (stks i' b' j).realize x) i side (fun j => (val j).realize x) := by
  funext i' b' j; simp only [updStack]; split_ifs <;> rfl

/-- Check whether `(q, o, heads, cur, pos, stks)` matches the register tuple `r`. -/
private def MatchesReg {L : Language} (v : Vocabulary L) {k K n : ℕ}
    (a : EncodedStructure) (q : Option State) (o : Fin 3) (heads : Fin k → Option Bool)
    (cur : CursorTag v) (pos : Fin K → Fin n) (stks : Fin k → Bool → Fin K → Fin n)
    (r : Register k → ℕ) : Prop :=
  cursorValid v cur pos ∧
  r .inputPos = cursorPos v a cur pos ∧
  r .control = stateCode q ∧
  r .output = o.val ∧
  (∀ i : Fin k, r (.head i) = symbolCode (heads i)) ∧
  (∀ i : Fin k, r (.left i) = lexRank (stks i false)) ∧
  (∀ i : Fin k, r (.right i) = lexRank (stks i true))

private theorem exists_match_of_fits {L : Language} (v : Vocabulary L)
    {k K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K)
    (M : FO.Ordered.Structure L) {ntm : MultiTapeNTM k Bool State}
    {u : FiniteCfg k Bool State}
    (hreach : Relation.ReflTransGen ntm.ViewStep
      (ntm.initView (encStructure (FO.Ordered.encode v M))) u)
    (hfit : Fits (M.size ^ K) (registers u)) :
    ∃ (o : Fin 3) (heads : Fin k → Option Bool) (cur : CursorTag v)
      (pos : Fin K → Fin M.size) (stks : Fin k → Bool → Fin K → Fin M.size),
      MatchesReg v (FO.Ordered.encode v M) u.state o heads cur pos stks (registers u) := by
  have hinp : u.inputPos.val ≤ (encStructure (FO.Ordered.encode v M)).length + 1 := by
    have := u.inputPos.isLt
    have huin : u.input = encStructure (FO.Ordered.encode v M) :=
      (ntm.exists_computationPath_of_viewStep hreach).choose_spec.input
    have hlen : u.input.length = (encStructure (FO.Ordered.encode v M)).length :=
      congrArg List.length huin
    omega
  obtain ⟨cur, pos, hv, hpos⟩ := exists_cursor_of_le_length_succ v hK har M hinp
  have hout : outputCode u.output < 3 := by dsimp [outputCode]; split_ifs <;> decide
  refine ⟨⟨outputCode u.output, hout⟩, fun i => (u.workTapes i).head, cur, pos,
    fun i b => lexEquiv.symm
      ⟨if b then stackCode (u.workTapes i).right else stackCode (u.workTapes i).left,
       by cases b with | false => exact hfit (.left i) | true => exact hfit (.right i)⟩,
    hv, hpos.symm, rfl, rfl, fun _ => rfl,
    fun i => (congrArg Fin.val (lexEquiv.apply_symm_apply
      ⟨stackCode (u.workTapes i).left, hfit (.left i)⟩)).symm,
    fun i => (congrArg Fin.val (lexEquiv.apply_symm_apply
      ⟨stackCode (u.workTapes i).right, hfit (.right i)⟩)).symm⟩

private theorem MatchesReg.unique {L : Language} (v : Vocabulary L)
    {k K : ℕ} (M : FO.Ordered.Structure L)
    {q₁ q₂ : Option State} {o₁ o₂ : Fin 3} {h₁ h₂ : Fin k → Option Bool}
    {cur₁ cur₂ : CursorTag v} {pos₁ pos₂ : Fin K → Fin M.size}
    {st₁ st₂ : Fin k → Bool → Fin K → Fin M.size} {r₁ r₂ : Register k → ℕ}
    (hM₁ : MatchesReg v (FO.Ordered.encode v M) q₁ o₁ h₁ cur₁ pos₁ st₁ r₁)
    (hM₂ : MatchesReg v (FO.Ordered.encode v M) q₂ o₂ h₂ cur₂ pos₂ st₂ r₂)
    (hr : r₁ = r₂) :
    q₁ = q₂ ∧ o₁ = o₂ ∧ h₁ = h₂ ∧ cur₁ = cur₂ ∧ pos₁ = pos₂ ∧ st₁ = st₂ := by
  subst hr
  refine ⟨(Fintype.equivFin (Option State)).injective (Fin.ext (by
      simpa [stateCode] using hM₁.2.2.1.symm.trans hM₂.2.2.1)),
    Fin.ext (hM₁.2.2.2.1.symm.trans hM₂.2.2.2.1),
    funext fun i => symbolCode_injective ((hM₁.2.2.2.2.1 i).symm.trans (hM₂.2.2.2.2.1 i)),
    (cursorPos_eq_iff v M hM₁.1 hM₂.1).mp (hM₁.2.1.symm.trans hM₂.2.1) |>.1,
    (cursorPos_eq_iff v M hM₁.1 hM₂.1).mp (hM₁.2.1.symm.trans hM₂.2.1) |>.2,
    funext fun i => funext fun b => by
      cases b
      · exact lexRank_injective ((hM₁.2.2.2.2.2.1 i).symm.trans (hM₂.2.2.2.2.2.1 i))
      · exact lexRank_injective ((hM₁.2.2.2.2.2.2 i).symm.trans (hM₂.2.2.2.2.2.2 i))⟩

private theorem simSentence_sound {L : Language} [L.IsRelational] (v : Vocabulary L)
    {k K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K)
    (M : FO.Ordered.Structure L) (ntm : MultiTapeNTM k Bool State)
    (hfit : ∀ u, Relation.ReflTransGen ntm.ViewStep
      (ntm.initView (encStructure (FO.Ordered.encode v M))) u →
      Fits (M.size ^ K) (registers u))
    (hsat : (simSentence v ntm K hK har).Realize M) :
    ¬ ntm.Accepts (encStructure (FO.Ordered.encode v M)) := by
  have hKpos : 0 < K := by omega
  let a := FO.Ordered.encode v M
  let w := encStructure a
  rw [ESOKromSentence.realize_iff] at hsat
  dsimp only [simSentence] at hsat
  obtain ⟨R, hR⟩ := hsat
  have hmemCl : ∀ c ∈ simClauses v ntm K hK har, ∀ x, c.Realize R x := hR
  have hlex : ∀ (t : ℕ) (ht : t < M.size ^ K),
      lexRank (lexEquiv.symm ⟨t, ht⟩ : Fin K → Fin M.size) = t :=
    fun t ht => congrArg Fin.val (lexEquiv.apply_symm_apply _)
  have hzero_lex : ∀ (h0 : 0 < M.size ^ K),
      (lexEquiv.symm ⟨0, h0⟩ : Fin K → Fin M.size) = tupleZero := fun h0 =>
    lexRank_injective ((hlex 0 h0).trans lexRank_tupleZero.symm)
  have hzero_eval : ∀ x : Fin (SimWidth k K) → Fin M.size,
      (fun j => (zeroTuple (L := L) (k := k) (K := K) j).realize x) = tupleZero :=
    fun x => funext fun _ => Fin.ext (realize_qfZero_val (n := M.size) x)
  have hreach_R : ∀ u, Relation.ReflTransGen ntm.ViewStep (ntm.initView w) u →
      ∀ o heads cur pos stks,
        MatchesReg v a u.state o heads cur pos stks (registers u) →
        cfgVals hKpos pos stks ∈ R (.reach u.state o heads cur) := by
    intro u hru
    induction hru with
    | refl =>
      intro o heads cur pos stks hM
      obtain ⟨_, hl, hsat0⟩ := hmemCl _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
          (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (.head _)))))))))
        (mkEnv hKpos tupleZero (fun _ _ => tupleZero) tupleZero tupleZero tupleZero tupleZero)
        (by simp)
      simp only [List.mem_singleton] at hl; subst hl
      have hM0 : MatchesReg v a (some ntm.q₀) 0 (fun _ => none) (.card false) tupleZero
          (fun _ _ => tupleZero) (registers (ntm.initView w)) :=
        ⟨cursorValid_card_false v, by rw [cursorPos_card_false v a (K := K) (n := M.size)]; rfl,
         rfl, rfl, fun _ => rfl, fun _ => lexRank_tupleZero.symm, fun _ => lexRank_tupleZero.symm⟩
      obtain ⟨hqEq, hoEq, hhEq, hcEq, hpEq, hsEq⟩ := hM.unique v M hM0 rfl
      rw [hqEq, hoEq, hhEq, hcEq, hpEq, hsEq]
      have hzero3 : (fun (_ : Fin k) (_ : Bool) j =>
          (zeroTuple (L := L) (k := k) (K := K) j).realize
            (mkEnv hKpos tupleZero (fun _ _ => tupleZero) tupleZero tupleZero tupleZero
              tupleZero)) = fun _ _ => (tupleZero : Fin K → Fin M.size) := by
        funext _ _; exact hzero_eval _
      simpa only [KromLit.realize_iff, ↓reduceIte, KromAtom.realize_iff, simArity, realize_cfgArgs,
        hzero_eval, hzero3] using hsat0
    | @tail u u' hru hstep ih =>
      intro o' heads' cur' pos' stks' hM'
      obtain ⟨o, heads, cur, pos, stks, hM⟩ :=
        exists_match_of_fits v hK har M hru (hfit u hru)
      have hR_u := ih o heads cur pos stks hM
      have hRS : RegisterStep ntm w (registers u) (registers u') := by
        have hwu : u.input = w := (ntm.exists_computationPath_of_viewStep hru).choose_spec.input
        rw [← hwu]; exact registerStep_of_viewStep hstep
      rcases hRS with ⟨_, heq⟩ | ⟨q, s, hds, act, htr, hctrl, hread, hhd, hnext⟩
      · obtain ⟨hq', hoEq, hhEq, hcEq, hpEq, hsEq⟩ := hM'.unique v M hM heq
        rw [hq', hoEq, hhEq, hcEq, hpEq, hsEq]; exact hR_u
      · have hq_eq : u.state = some q := (Fintype.equivFin (Option State)).injective
          (Fin.ext (by simpa [registers, stateCode] using hctrl))
        have hheads_eq : heads = hds := funext fun i => symbolCode_injective
          ((hM.2.2.2.2.1 i).symm.trans (hhd i))
        obtain ⟨idx, hidx⟩ :=
          List.mem_iff_getElem.mp ((mem_instructions ntm ⟨q, s, hds, act⟩).mpr htr)
        obtain ⟨idxF, hti⟩ : ∃ idxF : Fin (instructions ntm).length,
            (instructions ntm)[idxF.val] = ⟨q, s, hds, act⟩ := ⟨⟨idx, hidx.1⟩, hidx.2⟩
        have hcur'_pos : cursorPos v a cur' pos' =
            inputMove w.length (cursorPos v a cur pos) act.inputTape := by
          rw [← hM'.2.1, hnext, nextRegisters, hM.2.1]
        let mkEntry (t : Instruction k State) :=
          mkImplClause
            (cursorValidQF v cur posSlot ⊓ cursorReadsQF v har cur t.input posSlot ⊓
              cursorMoveQF v t.action.inputTape cur cur' posSlot pos'Slot)
            (((isQF_cursorValidQF _ _ _).inf (isQF_cursorReadsQF _ _ _ _ _)).inf
              (isQF_cursorMoveQF _ _ _ _ _ _))
            { rel := .reach (some t.state) o t.workTapes cur
              args := cfgArgs hKpos posSlot stacksSlot }
            { rel := .stepTape idxF (outputStepFin3 o t.action.output) t.workTapes cur' 0
              args := cfgArgs hKpos pos'Slot stacksSlot }
        have hentry_in : mkEntry ⟨q, s, hds, act⟩ ∈ simClauses v ntm K hK har := by
          simp only [simClauses, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          left; left; left; right
          exact ⟨(idxF, o, cur, cur'), by
            change mkEntry (instructions ntm)[idxF.val] = mkEntry ⟨q, s, hds, act⟩; rw [hti]⟩
        have hstep0 : cfgVals hKpos pos' stks ∈
            R (.stepTape idxF (outputStepFin3 o act.output) hds cur' 0) := by
          have hcl := (realize_mkImplClause R
            (mkEnv hKpos pos stks tupleZero tupleZero pos' tupleZero)).mp
            (hmemCl _ hentry_in _)
          have hg1 : (cursorValidQF v cur posSlot).Realize
              (mkEnv hKpos pos stks tupleZero tupleZero pos' tupleZero) := by
            rw [realize_cursorValidQF v hK har, eval_posSlot]; exact hM.1
          have hg2 : (cursorReadsQF v har cur s posSlot).Realize
              (mkEnv hKpos pos stks tupleZero tupleZero pos' tupleZero) := by
            rw [realize_cursorReadsQF v har M cur s posSlot _ (by rw [eval_posSlot]; exact hM.1),
              eval_posSlot, ← hM.2.1]; exact hread
          have hg3 : (cursorMoveQF v act.inputTape cur cur' posSlot pos'Slot).Realize
              (mkEnv hKpos pos stks tupleZero tupleZero pos' tupleZero) := by
            rw [realize_cursorMoveQF v hK har M, eval_posSlot, eval_pos'Slot]
            exact ⟨hM.1, hM'.1, hcur'_pos⟩
          have hsrc : cfgVals hKpos pos stks ∈ R (.reach (some q) o hds cur) := by
            rw [← hq_eq, ← hheads_eq]; exact hR_u
          have hdst := hcl (Formula.realize_inf.mpr ⟨Formula.realize_inf.mpr ⟨hg1, hg2⟩, hg3⟩)
            (by simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
              eval_stacksSlot_fn] using hsrc)
          simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_pos'Slot,
            eval_stacksSlot_fn] using hdst
        -- Step through tapes `0..k` by induction on `step : ℕ`
        let oNew := outputStepFin3 o act.output
        let headAt (m : ℕ) (i : Fin k) : Option Bool :=
          if i.val < m then heads' i else hds i
        let stackAt (m : ℕ) (i : Fin k) (b : Bool) : Fin K → Fin M.size :=
          if i.val < m then stks' i b else stks i b
        have hloop : ∀ m : ℕ, (hm : m ≤ k) →
            cfgVals hKpos pos' (stackAt m) ∈
              R (.stepTape idxF oNew (headAt m) cur' ⟨m, Nat.lt_succ_of_le hm⟩) := by
          intro m hm
          induction m with
          | zero =>
            have hh0 : headAt 0 = hds := funext fun i => by simp [headAt]
            have hs0 : stackAt 0 = stks := funext fun i => funext fun b => by simp [stackAt]
            rw [hh0, hs0]; exact hstep0
          | succ m ihm =>
            have hmk : m < k := by omega
            let i : Fin k := ⟨m, hmk⟩
            have hstep_i := ihm (by omega)
            have hhead_i : headAt m i = hds i := by simp [headAt, i]
            have hstack_i : ∀ b, stackAt m i b = stks i b := fun b => by simp [stackAt, i]
            have hhead_upd : headAt (m + 1) = Function.update (headAt m) i (heads' i) := by
              funext j; simp only [headAt, Function.update_apply]
              by_cases hj : j = i
              · subst hj; simp [i]
              · have hlt := lt_succ_iff_of_ne hj; dsimp only [i] at hlt; simp [hj, hlt]
            have hstack_upd2 : ∀ (side : Bool),
                stackAt (m + 1) =
                  updStack (updStack (stackAt m) i side (stks' i side)) i (!side)
                    (stks' i (!side)) := fun side => by
              funext j b; simp only [stackAt, updStack]
              by_cases hj : j = i
              · subst hj; cases side <;> cases b <;> simp [i]
              · have hlt := lt_succ_iff_of_ne hj; dsimp only [i] at hlt; simp [hj, hlt]
            have hreg_l : lexRank (stks i false) = (registers u) (.left i) :=
              (hM.2.2.2.2.2.1 i).symm
            have hreg_r : lexRank (stks i true) = (registers u) (.right i) :=
              (hM.2.2.2.2.2.2 i).symm
            have hreg_l' : lexRank (stks' i false) =
                (tapeStep (act.workTapes i) (symbolCode (hds i), lexRank (stks i false),
                  lexRank (stks i true))).2.1 := by
              rw [hreg_l, hreg_r, ← hM'.2.2.2.2.2.1 i, hnext, nextRegisters, ← hhd i]
            have hreg_r' : lexRank (stks' i true) =
                (tapeStep (act.workTapes i) (symbolCode (hds i), lexRank (stks i false),
                  lexRank (stks i true))).2.2 := by
              rw [hreg_l, hreg_r, ← hM'.2.2.2.2.2.2 i, hnext, nextRegisters, ← hhd i]
            have hreg_h' : symbolCode (heads' i) =
                (tapeStep (act.workTapes i) (symbolCode (hds i), lexRank (stks i false),
                  lexRank (stks i true))).1 := by
              rw [hreg_l, hreg_r, ← hM'.2.2.2.2.1 i, hnext, nextRegisters, ← hhd i]
            cases hdir : (act.workTapes i).2 with
            | zero =>
              have hcl_in : mkImplClause ⊤ BoundedFormula.isQF_bot.not
                  { rel := .stepTape idxF oNew (headAt m) cur' i.castSucc
                    args := cfgArgs hKpos posSlot stacksSlot }
                  { rel := .stepTape idxF oNew
                      (Function.update (headAt m) i
                        (writeHead (headAt m i) (act.workTapes i).1)) cur' i.succ
                    args := cfgArgs hKpos posSlot stacksSlot } ∈ simClauses v ntm K hK har := by
                simp only [simClauses, List.mem_cons, List.mem_append, List.mem_filterMap,
                  Finset.mem_toList, Finset.mem_univ, true_and]
                left; left; right
                refine ⟨(idxF, oNew, headAt m, cur', i), ?_⟩
                dsimp only; generalize (instructions ntm)[idxF.val] = t at hti ⊢; subst hti
                simp [Instruction.action, hdir]
              have hcl := (realize_mkImplClause R
                (mkEnv hKpos pos' (stackAt m) tupleZero tupleZero tupleZero tupleZero)).mp
                (hmemCl _ hcl_in _) (by simp)
              have hstep_i' : cfgVals hKpos pos' (stackAt m) ∈
                  R (.stepTape idxF oNew (headAt m) cur' i.castSucc) := hstep_i
              have hres := hcl (by
                simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
                  eval_stacksSlot_fn] using hstep_i')
              have hhd_eq : writeHead (headAt m i) (act.workTapes i).1 = heads' i :=
                symbolCode_injective (by
                  rw [hhead_i, symbolCode_writeHead, hreg_h']; simp [tapeStep, hdir])
              have hst_eq : stackAt (m + 1) = stackAt m := by
                funext j b; simp only [stackAt]
                by_cases hj : j = i
                · subst hj
                  have h1 : stks' i b = stks i b := by
                    cases b
                    · exact lexRank_injective (by simpa [tapeStep, hdir] using hreg_l')
                    · exact lexRank_injective (by simpa [tapeStep, hdir] using hreg_r')
                  simp [i, h1]
                · have hlt := lt_succ_iff_of_ne hj; dsimp only [i] at hlt; simp [hlt]
              rw [hhead_upd, hst_eq, ← hhd_eq]
              exact (by simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
                eval_stacksSlot_fn] using hres :
                cfgVals hKpos pos' (stackAt m) ∈ R (.stepTape idxF oNew _ cur' i.succ))
            | neg | pos =>
              have hdir_ne : (act.workTapes i).2 ≠ .zero := by rw [hdir]; decide
              let pSide := popSide (act.workTapes i).2
              let uSide := pushSide (act.workTapes i).2
              have hpop_eq : lexRank (stks' i pSide) = lexRank (stks i pSide) / 3 := by
                simp [hdir, pSide, popSide, hreg_l', hreg_r', tapeStep]
              have hrem_eq : symbolCode (heads' i) = lexRank (stks i pSide) % 3 := by
                simp [hdir, pSide, popSide, hreg_h', tapeStep]
              let hNew : Option Bool := writeHead (hds i) (act.workTapes i).1
              have hpush_eq : lexRank (stks' i uSide) =
                  symbolCode hNew + 3 * lexRank (stks i uSide) := by
                simp [hdir, uSide, pushSide, popSide, hNew, symbolCode_writeHead, hreg_l', hreg_r',
                  tapeStep]
              have hdiv_mem : ∀ cl ∈ divPopClauses v ntm hKpos idxF oNew (headAt m) cur' i,
                  ∀ x, cl.Realize R x := by
                intro cl hcl x; refine hmemCl cl ?_ x
                simp only [simClauses, List.mem_cons, List.mem_append, List.mem_flatMap,
                  Finset.mem_toList, Finset.mem_univ, true_and]
                left; right; refine ⟨(idxF, oNew, headAt m, cur', i), ?_⟩
                simp only [hti, Instruction.action, hdir_ne, ↓reduceIte, List.mem_append]
                exact Or.inl hcl
              have hdiv0 : loopVals hKpos pos' (stackAt m) tupleZero tupleZero ∈
                  R (.divPop idxF oNew (headAt m) cur' i 0) := by
                have hcl := (realize_mkImplClause R
                  (mkEnv hKpos pos' (stackAt m) tupleZero tupleZero tupleZero tupleZero)).mp
                  (hdiv_mem _ (List.mem_append.mpr (.inl (List.mem_cons_self ..))) _) (by simp)
                have hstep_i' : cfgVals hKpos pos' (stackAt m) ∈
                    R (.stepTape idxF oNew (headAt m) cur' i.castSucc) := hstep_i
                have hres := hcl (by
                  simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
                    eval_stacksSlot_fn] using hstep_i')
                simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                  eval_stacksSlot_fn, hzero_eval] using hres
              let Lval := lexRank (stks i pSide)
              have hLlt : Lval < M.size ^ K := lexRank_lt _
              have hdiv_all : ∀ (s : ℕ) (hs : s ≤ Lval),
                  loopVals hKpos pos' (stackAt m)
                    (lexEquiv.symm ⟨s / 3,
                      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt hs hLlt)⟩)
                    (lexEquiv.symm ⟨s, lt_of_le_of_lt hs hLlt⟩) ∈
                    R (.divPop idxF oNew (headAt m) cur' i ⟨s % 3, Nat.mod_lt _ (by decide)⟩) := by
                intro s hs
                induction s with
                | zero => simpa [hzero_lex] using hdiv0
                | succ s ihs =>
                  have hprev := ihs (by omega)
                  let aPrev : Fin K → Fin M.size := lexEquiv.symm ⟨s / 3, by omega⟩
                  let bPrev : Fin K → Fin M.size := lexEquiv.symm ⟨s, by omega⟩
                  let aNext : Fin K → Fin M.size := lexEquiv.symm ⟨(s + 1) / 3, by omega⟩
                  let bNext : Fin K → Fin M.size := lexEquiv.symm ⟨s + 1, by omega⟩
                  have hne_b : bPrev ≠ stks i pSide := fun heq => by
                    have := congrArg lexRank heq; rw [hlex] at this; omega
                  have hsucc_b : lexRank bPrev + 1 = lexRank bNext := by rw [hlex, hlex]
                  have hstep01 : ∀ (p₁ p₂ : Fin 3),
                      mkImplClause ((qfTupleEq bSlot (stacksSlot i
                          (popSide (((instructions ntm)[idxF.val]).action.workTapes i).2))).not ⊓
                          qfTupleSucc bSlot b'Slot)
                        ((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _))
                        { rel := .divPop idxF oNew (headAt m) cur' i p₁
                          args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
                        { rel := .divPop idxF oNew (headAt m) cur' i p₂
                          args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot } ∈
                        divPopClauses v ntm hKpos idxF oNew (headAt m) cur' i →
                      loopVals hKpos pos' (stackAt m) aPrev bPrev ∈
                        R (.divPop idxF oNew (headAt m) cur' i p₁) →
                      loopVals hKpos pos' (stackAt m) aPrev bNext ∈
                        R (.divPop idxF oNew (headAt m) cur' i p₂) := by
                    intro p₁ p₂ hcl_m hp
                    have hres := ((realize_mkImplClause R _).mp (hdiv_mem _ hcl_m
                      (mkEnv hKpos pos' (stackAt m) aPrev bPrev tupleZero bNext))) (by
                        rw [Formula.realize_inf, Formula.realize_not, realize_qfTupleEq,
                          realize_qfTupleSucc hKpos, eval_bSlot, eval_b'Slot, eval_stacksSlot,
                          hstack_i]
                        simp only [hti, Instruction.action]; exact ⟨hne_b, hsucc_b⟩)
                      (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs,
                        eval_posSlot, eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hp)
                    simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                      eval_stacksSlot_fn, eval_aSlot, eval_b'Slot] using hres
                  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
                  rcases hmod with hm0 | hm1 | hm2
                  · have haEq : aNext = aPrev := congrArg lexEquiv.symm (Fin.ext (by dsimp; omega))
                    rw [show (⟨(s + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 from
                      Fin.ext (by dsimp; omega)]
                    rw [show (⟨s % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 from
                      Fin.ext hm0] at hprev
                    have h := hstep01 0 1 (List.mem_append.mpr (.inl (.tail _ (.head _)))) hprev
                    dsimp only [aNext, bNext, aPrev] at haEq h ⊢; rwa [haEq]
                  · have haEq : aNext = aPrev := congrArg lexEquiv.symm (Fin.ext (by dsimp; omega))
                    rw [show (⟨(s + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 from
                      Fin.ext (by dsimp; omega)]
                    rw [show (⟨s % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 from
                      Fin.ext hm1] at hprev
                    have h := hstep01 1 2
                      (List.mem_append.mpr (.inl (.tail _ (.tail _ (.head _))))) hprev
                    dsimp only [aNext, bNext, aPrev] at haEq h ⊢; rwa [haEq]
                  · have hsucc_a : lexRank aPrev + 1 = lexRank aNext := by rw [hlex, hlex]; omega
                    rw [show (⟨(s + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 from
                      Fin.ext (by dsimp; omega)]
                    rw [show (⟨s % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 from
                      Fin.ext hm2] at hprev
                    have hres := ((realize_mkImplClause R
                      (mkEnv hKpos pos' (stackAt m) aPrev bPrev aNext bNext)).mp
                      (hdiv_mem _ (List.mem_append.mpr
                        (.inl (.tail _ (.tail _ (.tail _ (.head _)))))) _)) (by
                        rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_not,
                          realize_qfTupleEq, realize_qfTupleSucc hKpos, realize_qfTupleSucc hKpos,
                          eval_aSlot, eval_pos'Slot, eval_bSlot, eval_b'Slot, eval_stacksSlot,
                          hstack_i]
                        simp only [hti, Instruction.action]; exact ⟨⟨hne_b, hsucc_a⟩, hsucc_b⟩)
                      (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs,
                        eval_posSlot, eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hprev)
                    simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                      eval_stacksSlot_fn, eval_pos'Slot, eval_b'Slot] using hres
              let stacksMid := updStack (stackAt m) i pSide (stks' i pSide)
              let headsMid := Function.update (headAt m) i (heads' i)
              have hmulI_start : loopVals hKpos pos' stacksMid tupleZero tupleZero ∈
                  R (.mulInit idxF oNew headsMid cur' i ⟨symbolCode hNew, symbolCode_lt hNew⟩) := by
                have hL := hdiv_all Lval le_rfl
                have haL : (lexEquiv.symm ⟨Lval / 3,
                    lt_of_le_of_lt (Nat.div_le_self _ _) hLlt⟩ :
                    Fin K → Fin M.size) = stks' i pSide :=
                  lexRank_injective ((hlex _ _).trans hpop_eq.symm)
                have hbL : (lexEquiv.symm ⟨Lval, hLlt⟩ : Fin K → Fin M.size) =
                    stks i pSide := lexEquiv.symm_apply_apply _
                have hphL : symbolOfFin3 ⟨Lval % 3, Nat.mod_lt _ (by decide)⟩ = heads' i := by
                  have hfin : (⟨Lval % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
                      ⟨symbolCode (heads' i), symbolCode_lt _⟩ := Fin.ext hrem_eq.symm
                  rw [hfin]; exact symbolOfFin3_symbolCode _
                have hcl := (realize_mkImplClause R
                  (mkEnv hKpos pos' (stackAt m) (stks' i pSide)
                    (stks i pSide) tupleZero tupleZero)).mp
                  (hdiv_mem _ (by
                    simp only [divPopClauses, List.mem_append, List.mem_map, Finset.mem_toList,
                      Finset.mem_univ, true_and, hti, Instruction.workTapes, Instruction.action]
                    exact Or.inr ⟨⟨Lval % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩) _)
                have hg : (qfTupleEq (L := L) bSlot (stacksSlot i pSide)).Realize
                    (mkEnv hKpos pos' (stackAt m) (stks' i pSide)
                      (stks i pSide) tupleZero tupleZero) := by
                  rw [realize_qfTupleEq, eval_bSlot, eval_stacksSlot, hstack_i]
                have hres := hcl hg (by
                  rw [haL, hbL] at hL
                  simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                    eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hL)
                rw [hphL] at hres
                simp only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                  eval_updStack, eval_stacksSlot_fn, eval_aSlot, hzero_eval] at hres
                exact Eq.rec (motive := fun r _ => loopVals hKpos pos' stacksMid tupleZero
                    tupleZero ∈ R (.mulInit idxF oNew headsMid cur' i r))
                  hres (Fin.ext (by simp [hti, hNew]))
              have hmul_mem : ∀ cl ∈ mulClauses v ntm hKpos idxF oNew headsMid cur' i,
                  ∀ x, cl.Realize R x := by
                intro cl hcl x; refine hmemCl cl ?_ x
                simp only [simClauses, List.mem_cons, List.mem_append, List.mem_flatMap,
                  Finset.mem_toList, Finset.mem_univ, true_and]
                left; right; refine ⟨(idxF, oNew, headsMid, cur', i), ?_⟩
                simp only [hti, Instruction.action, hdir_ne, ↓reduceIte, List.mem_append]
                exact Or.inr hcl
              have hfit_push : symbolCode hNew + 3 * lexRank (stks i uSide) < M.size ^ K := by
                rw [← hpush_eq]; exact lexRank_lt _
              have h0pos : 0 < M.size ^ K := by omega
              have hmulP0 : loopVals hKpos pos' stacksMid tupleZero
                  (lexEquiv.symm ⟨symbolCode hNew, by omega⟩) ∈
                  R (.mulPhase idxF oNew headsMid cur' i 0) := by
                have hstep01 : ∀ (c : Fin 3) (t : ℕ) (ht : t + 1 < M.size ^ K), c.val ≠ 0 →
                    loopVals hKpos pos' stacksMid tupleZero (lexEquiv.symm ⟨t, by omega⟩) ∈
                      R (.mulInit idxF oNew headsMid cur' i c) →
                    loopVals hKpos pos' stacksMid tupleZero (lexEquiv.symm ⟨t + 1, ht⟩) ∈
                      R (.mulInit idxF oNew headsMid cur' i ⟨c.val - 1, by omega⟩) := by
                  intro c t ht hc0 hcur_in
                  have hmem_c : mkImplClause (qfTupleSucc bSlot b'Slot) (isQF_qfTupleSucc _ _)
                      { rel := .mulInit idxF oNew headsMid cur' i c
                        args := loopArgs hKpos posSlot stacksSlot aSlot bSlot }
                      { rel := .mulInit idxF oNew headsMid cur' i ⟨c.val - 1, by omega⟩
                        args := loopArgs hKpos posSlot stacksSlot aSlot b'Slot } ∈
                      mulClauses v ntm hKpos idxF oNew headsMid cur' i := by
                    fin_cases c
                    · exact absurd rfl hc0
                    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                    · exact List.mem_cons_self ..
                  have hres := ((realize_mkImplClause R
                    (mkEnv hKpos pos' stacksMid tupleZero (lexEquiv.symm ⟨t, by omega⟩) tupleZero
                      (lexEquiv.symm ⟨t + 1, ht⟩))).mp (hmul_mem _ hmem_c _))
                    (by rw [realize_qfTupleSucc hKpos, eval_bSlot, eval_b'Slot, hlex, hlex])
                    (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                      eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hcur_in)
                  simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                    eval_stacksSlot_fn, eval_aSlot, eval_b'Slot] using hres
                have hfin0 : loopVals hKpos pos' stacksMid tupleZero
                    (lexEquiv.symm ⟨symbolCode hNew, by omega⟩) ∈
                    R (.mulInit idxF oNew headsMid cur' i 0) := by
                  have hstep_gen : ∀ (x : Option Bool) (hx : symbolCode x < M.size ^ K),
                      loopVals hKpos pos' stacksMid tupleZero (lexEquiv.symm ⟨0, h0pos⟩) ∈
                        R (.mulInit idxF oNew headsMid cur' i ⟨symbolCode x, symbolCode_lt x⟩) →
                      loopVals hKpos pos' stacksMid tupleZero (lexEquiv.symm ⟨symbolCode x, hx⟩) ∈
                        R (.mulInit idxF oNew headsMid cur' i 0) := by
                    rintro (_ | _ | _) hx h0' <;> dsimp [symbolCode] at hx h0' ⊢
                    · exact h0'
                    · exact hstep01 1 0 (by omega) (by decide) h0'
                    · exact hstep01 1 1 (by omega) (by decide)
                        (hstep01 2 0 (by omega) (by decide) h0')
                  exact hstep_gen hNew (by omega) (by rw [hzero_lex]; exact hmulI_start)
                have hres := ((realize_mkImplClause R
                  (mkEnv hKpos pos' stacksMid tupleZero
                    (lexEquiv.symm ⟨symbolCode hNew, by omega⟩) tupleZero tupleZero)).mp
                  (hmul_mem _ (.tail _ (.tail _ (.head _))) _) (by simp))
                  (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                    eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hfin0)
                simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                  eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hres
              let Rval := lexRank (stks i uSide)
              have hRlt : Rval < M.size ^ K := lexRank_lt _
              have hstacksMid_u : stacksMid i uSide = stks i uSide := by
                simp [stacksMid, updStack, show uSide ≠ pSide by
                  simp [hdir, uSide, pSide, pushSide, popSide], hstack_i]
              have hmulP_all : ∀ (s : ℕ) (hs : s ≤ Rval),
                  loopVals hKpos pos' stacksMid
                    (lexEquiv.symm ⟨s, lt_of_le_of_lt hs hRlt⟩)
                    (lexEquiv.symm ⟨symbolCode hNew + 3 * s, by omega⟩) ∈
                    R (.mulPhase idxF oNew headsMid cur' i 0) := by
                intro s hs
                induction s with
                | zero => simpa [hzero_lex] using hmulP0
                | succ s ihs =>
                  have hprev := ihs (by omega)
                  let aP : Fin K → Fin M.size := lexEquiv.symm ⟨s, by omega⟩
                  let aN : Fin K → Fin M.size := lexEquiv.symm ⟨s + 1, by omega⟩
                  let b0 : Fin K → Fin M.size := lexEquiv.symm ⟨symbolCode hNew + 3 * s, by omega⟩
                  let b1 : Fin K → Fin M.size :=
                    lexEquiv.symm ⟨symbolCode hNew + 3 * s + 1, by omega⟩
                  let b2 : Fin K → Fin M.size :=
                    lexEquiv.symm ⟨symbolCode hNew + 3 * s + 2, by omega⟩
                  let b3 : Fin K → Fin M.size :=
                    lexEquiv.symm ⟨symbolCode hNew + 3 * (s + 1), by omega⟩
                  have hne_a : aP ≠ stks i uSide := fun heq => by
                    have := congrArg lexRank heq; rw [hlex] at this; omega
                  have h1 : loopVals hKpos pos' stacksMid aP b1 ∈
                      R (.mulPhase idxF oNew headsMid cur' i 1) := by
                    have hres := ((realize_mkImplClause R
                      (mkEnv hKpos pos' stacksMid aP b0 tupleZero b1)).mp
                      (hmul_mem _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _))
                      (by rw [Formula.realize_inf, Formula.realize_not, realize_qfTupleEq,
                            realize_qfTupleSucc hKpos, eval_aSlot, eval_bSlot, eval_b'Slot,
                            eval_stacksSlot]
                          simp only [hti, Instruction.action]; rw [hstacksMid_u]
                          exact ⟨hne_a, by rw [hlex, hlex]⟩)
                      (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs,
                        eval_posSlot, eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hprev)
                    simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                      eval_stacksSlot_fn, eval_aSlot, eval_b'Slot] using hres
                  have h2 : loopVals hKpos pos' stacksMid aP b2 ∈
                      R (.mulPhase idxF oNew headsMid cur' i 2) := by
                    have hres := ((realize_mkImplClause R
                      (mkEnv hKpos pos' stacksMid aP b1 tupleZero b2)).mp
                      (hmul_mem _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) _))
                      (by rw [realize_qfTupleSucc hKpos, eval_bSlot, eval_b'Slot, hlex, hlex])
                      (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs,
                        eval_posSlot, eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using h1)
                    simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                      eval_stacksSlot_fn, eval_aSlot, eval_b'Slot] using hres
                  have hres := ((realize_mkImplClause R
                    (mkEnv hKpos pos' stacksMid aP b2 aN b3)).mp
                    (hmul_mem _
                      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) _))
                    (by rw [Formula.realize_inf, realize_qfTupleSucc hKpos,
                          realize_qfTupleSucc hKpos, eval_aSlot, eval_pos'Slot, eval_bSlot,
                          eval_b'Slot, hlex, hlex, hlex, hlex]
                        exact ⟨rfl, by omega⟩)
                    (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                          eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using h2)
                  simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                    eval_stacksSlot_fn, eval_pos'Slot, eval_b'Slot] using hres
              have hclExit := (realize_mkImplClause R
                (mkEnv hKpos pos' stacksMid (stks i uSide)
                  (stks' i uSide) tupleZero tupleZero)).mp
                (hmul_mem _ (.tail _ (.tail _ (.tail _ (.head _)))) _)
              have hRval := hmulP_all Rval le_rfl
              have haR : (lexEquiv.symm ⟨Rval, hRlt⟩ : Fin K → Fin M.size) =
                  stks i uSide := lexEquiv.symm_apply_apply _
              have hbR : (lexEquiv.symm ⟨symbolCode hNew + 3 * Rval, by omega⟩ :
                  Fin K → Fin M.size) = stks' i uSide :=
                lexRank_injective ((hlex _ _).trans hpush_eq.symm)
              rw [haR, hbR] at hRval
              have hres := hclExit (by
                rw [realize_qfTupleEq, eval_aSlot, eval_stacksSlot]
                simp only [hti, Instruction.action]; rw [hstacksMid_u])
                (by simpa only [KromAtom.realize_iff, simArity, realize_loopArgs, eval_posSlot,
                  eval_stacksSlot_fn, eval_aSlot, eval_bSlot] using hRval)
              rw [hhead_upd, hstack_upd2 pSide]
              have huSide_eq : uSide = !pSide := rfl
              rw [← huSide_eq]
              exact (by simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
                eval_updStack, eval_stacksSlot_fn, eval_bSlot, stacksMid, headsMid, hti,
                Instruction.action] using hres :
                cfgVals hKpos pos' _ ∈ R (.stepTape idxF oNew _ cur' i.succ))
        have hfin_mem : mkImplClause ⊤ BoundedFormula.isQF_bot.not
            { rel := .stepTape idxF oNew (headAt k) cur' (Fin.last k)
              args := cfgArgs hKpos posSlot stacksSlot }
            { rel := .reach act.state oNew (headAt k) cur'
              args := cfgArgs hKpos posSlot stacksSlot } ∈ simClauses v ntm K hK har := by
          simp only [simClauses, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          right; refine ⟨(idxF, oNew, headAt k, cur'), ?_⟩
          dsimp only; generalize (instructions ntm)[idxF.val] = t at hti ⊢; subst hti; rfl
        have hlast_in : cfgVals hKpos pos' (stackAt k) ∈
            R (.stepTape idxF oNew (headAt k) cur' (Fin.last k)) := hloop k le_rfl
        have hres := ((realize_mkImplClause R
          (mkEnv hKpos pos' (stackAt k) tupleZero tupleZero tupleZero tupleZero)).mp
          (hmemCl _ hfin_mem _) (by simp)) (by
            simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
              eval_stacksSlot_fn] using hlast_in)
        have hq'_eq : act.state = u'.state := (Fintype.equivFin (Option State)).injective
          (Fin.ext (by
            simpa [registers, nextRegisters, stateCode] using (congrFun hnext .control).symm))
        have ho'_eq : oNew = o' := Fin.ext (by
          simpa [oNew, outputStepFin3, nextRegisters, hM.2.2.2.1, hM'.2.2.2.1] using
            (congrFun hnext .output).symm)
        have hh'_eq : headAt k = heads' := funext fun i => by simp [headAt, i.isLt]
        have hs'_eq : stackAt k = stks' :=
          funext fun i => funext fun b => by simp [stackAt, i.isLt]
        rw [← hq'_eq, ← ho'_eq, ← hh'_eq, ← hs'_eq]
        simpa only [KromAtom.realize_iff, simArity, realize_cfgArgs, eval_posSlot,
          eval_stacksSlot_fn] using hres
  intro hacc
  obtain ⟨r, hr, hctrl, hout⟩ := accepts_iff_registerStep.mp hacc
  obtain ⟨u, hru, hreg_u⟩ := (reflTransGen_registerStep_iff r).mp hr
  obtain ⟨o, heads, cur, pos, stks, hM⟩ := exists_match_of_fits v hK har M hru (hfit u hru)
  have hR_u := hreach_R u hru o heads cur pos stks hM
  have hu_state : u.state = none := (Fintype.equivFin (Option State)).injective
    (Fin.ext (by rw [← hreg_u] at hctrl; simpa [registers, stateCode] using hctrl))
  have ho_eq : o = 1 := Fin.ext (by have h1 := hM.2.2.2.1; rw [hreg_u, hout] at h1; exact h1.symm)
  rw [hu_state, ho_eq] at hR_u
  have hexcl_in : (⟨⊤, BoundedFormula.isQF_bot.not,
      [{ atom := ⟨.reach none 1 heads cur, cfgArgs hKpos posSlot stacksSlot⟩, pos := false }],
      by simp⟩ : KromClause (QFLang L) (simArity v ntm K) (SimWidth k K)) ∈
      simClauses v ntm K hK har := by
    simp only [simClauses, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
    left; left; left; left; right; exact ⟨(heads, cur), rfl⟩
  obtain ⟨_, hl, hfalse⟩ := hmemCl _ hexcl_in
    (mkEnv hKpos pos stks tupleZero tupleZero tupleZero tupleZero) (by simp)
  simp only [List.mem_singleton] at hl; subst hl
  exact (by simpa only [KromLit.realize_iff, Bool.false_eq_true, ↓reduceIte, KromAtom.realize_iff,
    simArity, realize_cfgArgs, eval_posSlot, eval_stacksSlot_fn] using hfalse :
    cfgVals hKpos pos stks ∉ R (.reach none 1 heads cur)) hR_u

private theorem simSentence_complete {L : Language} [L.IsRelational] (v : Vocabulary L)
    {k K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K)
    (M : FO.Ordered.Structure L) (ntm : MultiTapeNTM k Bool State)
    (hnot : ¬ ntm.Accepts (encStructure (FO.Ordered.encode v M))) :
    (simSentence v ntm K hK har).Realize M := by
  have hKpos : 0 < K := by omega
  let a := FO.Ordered.encode v M
  let w := encStructure a
  -- Predicate for a reachable view `u` and its instruction `idx` having updated tapes `0..step-1`.
  let StepInv (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (step : ℕ) (pos : Fin K → Fin M.size)
      (stks : Fin k → Bool → Fin K → Fin M.size) : Prop :=
    ∃ (u u' : FiniteCfg k Bool State),
      Relation.ReflTransGen ntm.ViewStep (ntm.initView w) u ∧
      ntm.ViewStep u u' ∧ u'.input = w ∧
      let t := (instructions ntm)[idx.val]
      registers u' = nextRegisters w.length (registers u) t.action ∧
      (registers u) .control = stateCode (some t.state) ∧
      inputAt w ((registers u) .inputPos) = t.input ∧
      (∀ i : Fin k, (registers u) (.head i) = symbolCode (t.workTapes i)) ∧
      o = outputStepFin3 ⟨(registers u) .output, by
        dsimp [registers, outputCode]; split_ifs <;> decide⟩ t.action.output ∧
      cursorValid v cur pos ∧
      (registers u') .inputPos = cursorPos v a cur pos ∧
      (∀ i : Fin k, symbolCode (heads i) =
        if i.val < step then (registers u') (.head i) else (registers u) (.head i)) ∧
      (∀ i : Fin k, lexRank (stks i false) =
        if i.val < step then (registers u') (.left i) else (registers u) (.left i)) ∧
      (∀ i : Fin k, lexRank (stks i true) =
        if i.val < step then (registers u') (.right i) else (registers u) (.right i))
  let MidInv (idx : Fin (instructions ntm).length) (o : Fin 3) (heads : Fin k → Option Bool)
      (cur : CursorTag v) (i : Fin k) (pos : Fin K → Fin M.size)
      (stks : Fin k → Bool → Fin K → Fin M.size) : Prop :=
    let pSide := popSide (((instructions ntm)[idx.val]).action.workTapes i).2
    ∃ stacks0 heads0, StepInv idx o heads0 cur i.val pos stacks0 ∧
      heads = Function.update heads0 i (symbolOfFin3 ⟨lexRank (stacks0 i pSide) % 3,
        Nat.mod_lt _ (by decide)⟩) ∧
      stks = updStack stacks0 i pSide (lexEquiv.symm ⟨lexRank (stacks0 i pSide) / 3,
        lt_of_le_of_lt (Nat.div_le_self _ _) (lexRank_lt _)⟩)
  let R : ∀ s : SimVar v ntm, Set (Fin (simArity v ntm K s) → Fin M.size) := fun s =>
    match s with
    | .reach q o heads cur => {cfg | ∃ pos stks, cfg = cfgVals hKpos pos stks ∧
        ∃ u, Relation.ReflTransGen ntm.ViewStep (ntm.initView w) u ∧
          MatchesReg v a q o heads cur pos stks (registers u)}
    | .stepTape idx o heads cur step => {cfg | ∃ pos stks, cfg = cfgVals hKpos pos stks ∧
        StepInv idx o heads cur step.val pos stks}
    | .divPop idx o heads cur i ph => {cfg | ∃ pos stks a0 b0, cfg =
      loopVals hKpos pos stks a0 b0 ∧
        StepInv idx o heads cur i.val pos stks ∧ lexRank b0 = 3 * lexRank a0 + ph.val ∧
        lexRank b0 ≤
          lexRank (stks i (popSide (((instructions ntm)[idx.val]).action.workTapes i).2))}
    | .mulInit idx o heads cur i rem => {cfg | ∃ pos stks a0 b0, cfg =
      loopVals hKpos pos stks a0 b0 ∧
        MidInv idx o heads cur i pos stks ∧ lexRank a0 = 0 ∧
        lexRank b0 + rem.val = symbolCode (writeHead (((instructions ntm)[idx.val]).workTapes i)
          (((instructions ntm)[idx.val]).action.workTapes i).1)}
    | .mulPhase idx o heads cur i ph => {cfg | ∃ pos stks a0 b0, cfg =
      loopVals hKpos pos stks a0 b0 ∧
        MidInv idx o heads cur i pos stks ∧
        lexRank b0 = symbolCode (writeHead (((instructions ntm)[idx.val]).workTapes i)
          (((instructions ntm)[idx.val]).action.workTapes i).1) + 3 * lexRank a0 + ph.val ∧
        let uS := pushSide (((instructions ntm)[idx.val]).action.workTapes i).2
        lexRank a0 ≤ lexRank (stks i uS) ∧ (ph.val ≠ 0 → lexRank a0 < lexRank (stks i uS))}
  have hcfg_inj : ∀ {pos₁ pos₂ : Fin K → Fin M.size}
      {st₁ st₂ : Fin k → Bool → Fin K → Fin M.size},
      cfgVals hKpos pos₁ st₁ = cfgVals hKpos pos₂ st₂ → pos₁ = pos₂ ∧ st₁ = st₂ := by
    intro pos₁ pos₂ st₁ st₂ h
    have hu := congrArg unpackSlots h
    dsimp only [cfgVals] at hu
    rw [unpackSlots_packSlots hKpos, unpackSlots_packSlots hKpos] at hu
    refine ⟨by simpa using congrFun hu ⟨0, by omega⟩, funext fun i => funext fun b => ?_⟩
    have hs := congrFun hu (stackSlot i b)
    simp only [stackSlot_ne_zero, ↓reduceDIte] at hs
    simpa only [stackSlot_decode] using hs
  have hloop_inj : ∀ {pos₁ pos₂ a₁ a₂ b₁ b₂ : Fin K → Fin M.size}
      {st₁ st₂ : Fin k → Bool → Fin K → Fin M.size},
      loopVals hKpos pos₁ st₁ a₁ b₁ = loopVals hKpos pos₂ st₂ a₂ b₂ →
        pos₁ = pos₂ ∧ st₁ = st₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
    intro pos₁ pos₂ a₁ a₂ b₁ b₂ st₁ st₂ h
    have hu := congrArg unpackSlots h
    dsimp only [loopVals] at hu
    rw [unpackSlots_packSlots hKpos, unpackSlots_packSlots hKpos] at hu
    refine ⟨by simpa using congrFun hu ⟨0, by omega⟩, funext fun i => funext fun b => ?_,
      by simpa [lt_irrefl] using congrFun hu ⟨1 + 2 * k, by omega⟩,
      by simpa [show ¬ (2 + 2 * k < 1 + 2 * k) by omega,
        show ¬ (2 + 2 * k = 1 + 2 * k) by omega] using congrFun hu ⟨2 + 2 * k, by omega⟩⟩
    have hs := congrFun hu ⟨(stackSlot i b).val, by have := (stackSlot i b).isLt; omega⟩
    simp only [stackSlot_ne_zero, ↓reduceDIte, (stackSlot i b).isLt] at hs
    simpa only [stackSlot_decode] using hs
  dsimp only [simSentence]
  rw [ESOKromSentence.realize_iff]
  refine ⟨R, fun cl hcl x => ?_⟩
  simp only [simClauses, List.mem_cons, List.mem_append] at hcl
  rcases hcl with ((((rfl | hcl) | hcl) | hcl) | hcl) | hcl
  · intro _; refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    simp only [KromLit.realize_iff, ↓reduceIte, KromAtom.realize_iff, simArity, realize_cfgArgs]
    have hzero : (fun j => (zeroTuple (L := L) (k := k) (K := K) j).realize x) = tupleZero :=
      funext fun _ => Fin.ext (realize_qfZero_val (n := M.size) x)
    refine ⟨tupleZero, fun _ _ => tupleZero, by rw [hzero], ntm.initView w, .refl,
      cursorValid_card_false v, by rw [cursorPos_card_false v a (K := K) (n := M.size)]; rfl, rfl,
      rfl, fun _ => rfl, fun _ => lexRank_tupleZero.symm, fun _ => lexRank_tupleZero.symm⟩
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    obtain ⟨⟨heads, cur⟩, rfl⟩ := hcl; refine fun _ => ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    simp only [KromLit.realize_iff, Bool.false_eq_true, ↓reduceIte, KromAtom.realize_iff, simArity,
      realize_cfgArgs]
    rintro ⟨pos, stks, _, u, hru, hM⟩
    exact hnot (accepts_iff_registerStep.mpr
      ⟨registers u, (reflTransGen_registerStep_iff _).mpr ⟨u, hru, rfl⟩, hM.2.2.1, hM.2.2.2.1⟩)
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    obtain ⟨⟨idx, o, cur, cur'⟩, rfl⟩ := hcl; rw [realize_mkImplClause]; intro hguard hsrc
    rw [Formula.realize_inf, Formula.realize_inf] at hguard; rcases hguard with ⟨⟨hg1, hg2⟩, hg3⟩
    simp only [KromAtom.realize_iff, simArity, realize_cfgArgs] at hsrc ⊢
    obtain ⟨pos, stks, hcfg, u, hru, hM⟩ := hsrc; obtain ⟨hpos_eq, hst_eq⟩ := hcfg_inj hcfg
    rw [realize_cursorValidQF v hK har] at hg1
    rw [realize_cursorReadsQF v har M _ _ _ _ hg1] at hg2
    rw [realize_cursorMoveQF v hK har M] at hg3
    have htr : ntm.Tr (instructions ntm)[idx.val].state (instructions ntm)[idx.val].input
        (instructions ntm)[idx.val].workTapes (instructions ntm)[idx.val].action :=
      (mem_instructions ntm _).mp (List.getElem_mem _)
    have hwu : u.input = w := (ntm.exists_computationPath_of_viewStep hru).choose_spec.input
    have hRS : RegisterStep ntm u.input (registers u)
        (nextRegisters w.length (registers u) (instructions ntm)[idx.val].action) := by
      rw [hwu]; exact Or.inr ⟨_, _, _, _, htr, hM.2.2.1, by rw [hM.2.1, ← hpos_eq]; exact hg2,
        hM.2.2.2.2.1, rfl⟩
    obtain ⟨u', hstep, hwu', hreg'⟩ := exists_viewStep_of_registerStep hRS
    refine ⟨fun j => (pos'Slot j).realize x, fun i b j => (stacksSlot i b j).realize x, rfl,
      u, u', hru, hstep, hwu'.trans hwu, hreg', hM.2.2.1, by rw [hM.2.1, ← hpos_eq]; exact hg2,
      hM.2.2.2.2.1, Fin.ext (by simp [outputStepFin3, hM.2.2.2.1]), hg3.2.1, ?_,
      fun i => by simp [hM.2.2.2.2.1], fun i => by simp [← hst_eq, hM.2.2.2.2.2.1],
      fun i => by simp [← hst_eq, hM.2.2.2.2.2.2]⟩
    rw [hreg', nextRegisters, hM.2.1, ← hpos_eq]; exact hg3.2.2.symm
  · simp only [List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    obtain ⟨⟨idx, o, heads, cur, i⟩, hcond⟩ := hcl
    split_ifs at hcond with hdir
    · cases hcond; rw [realize_mkImplClause]; intro _ hsrc
      simp only [KromAtom.realize_iff, simArity, realize_cfgArgs] at hsrc ⊢
      obtain ⟨pos, stks, hcfg, u, u', hru, hstep, hwu', hreg', hctrl, hread, hhd, ho, hcv, hpos',
        hh, hl, hr⟩ := hsrc
      refine ⟨pos, stks, hcfg, u, u', hru, hstep, hwu', hreg', hctrl, hread, hhd, ho, hcv, hpos',
        fun j => ?_, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · subst hj
          have hhi : symbolCode (heads j) = (registers u) (.head j) := by simpa using hh j
          simp only [Function.update_self, symbolCode_writeHead, hreg', nextRegisters, tapeStep,
            hdir, hhi, Fin.val_succ, Nat.lt_succ_self, ↓reduceIte]
        · simpa [Function.update_of_ne hj, lt_succ_iff_of_ne hj] using hh j
      · by_cases hj : j = i
        · subst hj; simpa [hreg', nextRegisters, tapeStep, hdir] using hl j
        · simpa [lt_succ_iff_of_ne hj] using hl j
      · by_cases hj : j = i
        · subst hj; simpa [hreg', nextRegisters, tapeStep, hdir] using hr j
        · simpa [lt_succ_iff_of_ne hj] using hr j
  · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    obtain ⟨⟨idx, o, heads, cur, i⟩, hcl⟩ := hcl
    let t := (instructions ntm)[idx.val]; let dir := (t.action.workTapes i).2
    by_cases hdir : dir = .zero
    · dsimp only [t, dir] at hdir; simp [hdir] at hcl
    simp only [t, dir, hdir, ↓reduceIte, divPopClauses, mulClauses, List.mem_cons, List.mem_append,
      List.mem_map, List.not_mem_nil, or_false, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    let pSide := popSide dir; let uSide := pushSide dir
    have hzero : (fun j => (zeroTuple (L := L) (k := k) (K := K) j).realize x) = tupleZero :=
      funext fun _ => Fin.ext (realize_qfZero_val (n := M.size) x)
    have hdiv_step : ∀ (p₁ p₂ : Fin 3), p₁.val + 1 = p₂.val →
        (mkImplClause ((qfTupleEq bSlot (stacksSlot i pSide)).not ⊓ qfTupleSucc bSlot b'Slot)
          ((isQF_qfTupleEq _ _).not.inf (isQF_qfTupleSucc _ _))
          { rel := .divPop idx o heads cur i p₁, args :=
            loopArgs hKpos posSlot stacksSlot aSlot bSlot }
          { rel := .divPop idx o heads cur i p₂, args :=
            loopArgs hKpos posSlot stacksSlot aSlot b'Slot }).Realize R x := by
      intro p₁ p₂ hp; rw [realize_mkImplClause]; intro hg hsrc
      rw [Formula.realize_inf] at hg; rcases hg with ⟨hne, hsucc⟩
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [Formula.realize_not, realize_qfTupleEq] at hne; rw [realize_qfTupleSucc hKpos] at hsucc
      obtain ⟨pos, stks, a0, b0, hloop, hinv, hb, hle⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop; rw [hb_eq] at hsucc
      have hlt : lexRank b0 < lexRank (stks i pSide) :=
        lt_of_le_of_ne hle fun heq => hne (hb_eq.trans
          ((lexRank_injective heq).trans (congrFun (congrFun hst_eq.symm i) pSide)))
      dsimp only [pSide, dir, t] at hlt
      exact ⟨pos, stks, a0, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq, ha_eq], hinv, by omega, by omega⟩
    have hmulI_step : ∀ (r₁ r₂ : Fin 3), r₂.val + 1 = r₁.val →
        (mkImplClause (qfTupleSucc bSlot b'Slot) (isQF_qfTupleSucc _ _)
          { rel := .mulInit idx o heads cur i r₁, args :=
            loopArgs hKpos posSlot stacksSlot aSlot bSlot }
          { rel := .mulInit idx o heads cur i r₂, args :=
            loopArgs hKpos posSlot stacksSlot aSlot b'Slot }).Realize R x := by
      intro r₁ r₂ hr; rw [realize_mkImplClause]; intro hsucc hsrc
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [realize_qfTupleSucc hKpos] at hsucc
      obtain ⟨pos, stks, a0, b0, hloop, hmid, ha0, hb0⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      rw [hb_eq] at hsucc
      exact ⟨pos, stks, a0, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq, ha_eq], hmid, ha0, by omega⟩
    rcases hcl with (((rfl | rfl | rfl | rfl) | ⟨ph,
      rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · rw [realize_mkImplClause]; intro _ hsrc
      simp only [KromAtom.realize_iff, simArity, realize_cfgArgs, realize_loopArgs] at hsrc ⊢
      obtain ⟨pos, stks, hcfg, hinv⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq⟩ := hcfg_inj hcfg
      exact ⟨pos, stks, tupleZero, tupleZero, by rw [hpos_eq, hst_eq, hzero],
        hinv, by simp [lexRank_tupleZero], by simp [lexRank_tupleZero]⟩
    · exact hdiv_step 0 1 rfl
    · exact hdiv_step 1 2 rfl
    · rw [realize_mkImplClause]; intro hg hsrc
      rw [Formula.realize_inf, Formula.realize_inf] at hg; rcases hg with ⟨⟨hne, hsuccA⟩, hsuccB⟩
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [Formula.realize_not, realize_qfTupleEq] at hne
      rw [realize_qfTupleSucc hKpos] at hsuccA hsuccB
      obtain ⟨pos, stks, a0, b0, hloop, hinv, hb, hle⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      rw [ha_eq] at hsuccA; rw [hb_eq] at hsuccB
      have hlt : lexRank b0 < lexRank (stks i pSide) :=
        lt_of_le_of_ne hle fun heq => hne (hb_eq.trans
          ((lexRank_injective heq).trans (congrFun (congrFun hst_eq.symm i) pSide)))
      dsimp only [pSide, dir, t] at hlt
      exact ⟨pos, stks, fun j => (pos'Slot j).realize x, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq], hinv, by omega, by omega⟩
    · rw [realize_mkImplClause]; intro heqB hsrc
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [realize_qfTupleEq] at heqB
      obtain ⟨pos, stks, a0, b0, hloop, hinv, hb, _⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      have hbeq : lexRank b0 = lexRank (stks i pSide) := by
        rw [← hb_eq, heqB, congrFun (congrFun hst_eq i) pSide]
      have hdiv : lexRank a0 = lexRank (stks i pSide) / 3 := by omega
      have hmod : ph.val = lexRank (stks i pSide) % 3 := by omega
      have ha0_eq : a0 = lexEquiv.symm ⟨lexRank (stks i pSide) / 3,
          lt_of_le_of_lt (Nat.div_le_self _ _) (lexRank_lt _)⟩ := by
        have hr1 : lexRank (lexEquiv.symm ⟨lexRank (stks i pSide) / 3,
            lt_of_le_of_lt (Nat.div_le_self _ _) (lexRank_lt _)⟩ : Fin K → Fin M.size) =
            lexRank (stks i pSide) / 3 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        exact lexRank_injective (hdiv.trans hr1.symm)
      exact ⟨pos, updStack stks i pSide a0, tupleZero, tupleZero,
        by rw [hpos_eq, eval_updStack, hst_eq, ha_eq, hzero],
        ⟨stks, heads, hinv, by congr 2; exact Fin.ext hmod, by rw [ha0_eq]⟩,
        lexRank_tupleZero, by simp [lexRank_tupleZero]⟩
    · exact hmulI_step 2 1 rfl
    · exact hmulI_step 1 0 rfl
    · rw [realize_mkImplClause]; intro _ hsrc
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      obtain ⟨pos, stks, a0, b0, hloop, hmid, ha0, hb0⟩ := hsrc
      refine ⟨pos, stks, a0, b0, hloop, hmid, by omega,
        by simp [ha0], fun h => absurd rfl h⟩
    · rw [realize_mkImplClause]; intro heqA hsrc
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs, realize_cfgArgs] at hsrc ⊢
      rw [realize_qfTupleEq] at heqA
      obtain ⟨pos, stks, a0, b0, hloop, ⟨stacks0, heads0, hinv, hh_eq, hst_mid⟩, hb0, _, _⟩ :=
        hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      obtain ⟨u, u', hru, hstep, hwu', hreg', hctrl, hread, hhd, ho, hcv, hpos', hh, hl, hr⟩ := hinv
      have ha_val : lexRank a0 = lexRank (stks i uSide) := by
        rw [← ha_eq, heqA, congrFun (congrFun hst_eq i) uSide]
      have hst0_p : lexRank (stacks0 i pSide) =
        (registers u) (if pSide then .right i else .left i) := by
        cases pSide <;> simp [hl, hr]
      have hst0_u : lexRank (stks i uSide) =
        (registers u) (if uSide then .right i else .left i) := by
        have hne : uSide ≠ pSide := by
          cases hd : dir <;> simp [uSide, pSide, pushSide, popSide, hd]
        rw [hst_mid]; dsimp only [updStack, uSide, pSide, dir, t] at hne ⊢
        simp only [hne, and_false, ↓reduceIte]
        rcases bool_cases (pushSide ((instructions ntm)[idx.val].action.workTapes i).2) with
          hb | hb <;> simp [hb, hl, hr]
      have hpush_val : lexRank b0 = (registers u') (if uSide then .right i else .left i) := by
        rw [hb0, ha_val, hst0_u, hreg', symbolCode_writeHead, ← hhd i]
        dsimp only [uSide, dir, t] at hdir ⊢
        rcases signType_cases ((instructions ntm)[idx.val].action.workTapes i).2 with hd | hd | hd
        · simp [pushSide, popSide, nextRegisters, tapeStep, hd]
        · exact absurd hd hdir
        · simp [pushSide, popSide, nextRegisters, tapeStep, hd]
      have hpop_val : lexRank (stks i pSide) =
        (registers u') (if pSide then .right i else .left i) := by
        have hr1 : lexRank (lexEquiv.symm ⟨lexRank (stacks0 i pSide) / 3,
            lt_of_le_of_lt (Nat.div_le_self _ _) (lexRank_lt _)⟩ : Fin K → Fin M.size) =
            lexRank (stacks0 i pSide) / 3 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
        rw [hst_mid]; dsimp only [updStack, pSide, dir, t] at hr1 hdir ⊢
        simp only [and_self, ↓reduceIte]
        rw [hr1, show lexRank (stacks0 i
          (popSide ((instructions ntm)[idx.val].action.workTapes i).2)) =
          (registers u) (if pSide then .right i else .left i) from hst0_p, hreg']
        dsimp only [pSide, dir, t]
        rcases signType_cases ((instructions ntm)[idx.val].action.workTapes i).2 with hd | hd | hd
        · simp [popSide, nextRegisters, tapeStep, hd]
        · exact absurd hd hdir
        · simp [popSide, nextRegisters, tapeStep, hd]
      have hhd_val : symbolCode (heads i) = (registers u') (.head i) := by
        rw [hh_eq, Function.update_self, symbolCode_symbolOfFin3, hst0_p, hreg']
        dsimp only [pSide, dir, t] at hdir ⊢
        rcases signType_cases ((instructions ntm)[idx.val].action.workTapes i).2 with hd | hd | hd
        · simp [popSide, nextRegisters, tapeStep, hd]
        · exact absurd hd hdir
        · simp [popSide, nextRegisters, tapeStep, hd]
      refine ⟨pos, updStack stks i uSide b0,
        by rw [hpos_eq, eval_updStack, hst_eq, hb_eq],
        u, u', hru, hstep, hwu', hreg', hctrl, hread, hhd, ho, hcv, hpos',
        fun j => ?_, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa using hhd_val
        · simp only [hh_eq, Function.update_of_ne hj, Fin.val_succ, lt_succ_iff_of_ne hj]
          exact hh j
      · by_cases hj : j = i
        · subst hj; simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, updStack]
          cases hd : dir with
          | zero => exact absurd hd hdir
          | neg => simpa [uSide, pSide, pushSide, popSide, hd] using hpop_val
          | pos => simpa [uSide, pushSide, popSide, hd] using hpush_val
        · simp only [updStack, hj, false_and, ↓reduceIte, hst_mid, Fin.val_succ,
            lt_succ_iff_of_ne hj]; exact hl j
      · by_cases hj : j = i
        · subst hj; simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte, updStack]
          cases hd : dir with
          | zero => exact absurd hd hdir
          | neg => simpa [uSide, pushSide, popSide, hd] using hpush_val
          | pos => simpa [uSide, pSide, pushSide, popSide, hd] using hpop_val
        · simp only [updStack, hj, false_and, ↓reduceIte, hst_mid, Fin.val_succ,
            lt_succ_iff_of_ne hj]; exact hr j
    · rw [realize_mkImplClause]; intro hg hsrc
      rw [Formula.realize_inf] at hg; rcases hg with ⟨hne, hsucc⟩
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [Formula.realize_not, realize_qfTupleEq] at hne; rw [realize_qfTupleSucc hKpos] at hsucc
      obtain ⟨pos, stks, a0, b0, hloop, hmid, hb0, hle, _⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      rw [hb_eq] at hsucc
      have hlt : lexRank a0 < lexRank (stks i uSide) :=
        lt_of_le_of_ne hle fun heq => hne (ha_eq.trans
          ((lexRank_injective heq).trans (congrFun (congrFun hst_eq.symm i) uSide)))
      exact ⟨pos, stks, a0, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq, ha_eq], hmid, by omega, hle, fun _ => hlt⟩
    · rw [realize_mkImplClause]; intro hsucc hsrc
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [realize_qfTupleSucc hKpos] at hsucc
      obtain ⟨pos, stks, a0, b0, hloop, hmid, hb0, hle, hlt⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      rw [hb_eq] at hsucc
      exact ⟨pos, stks, a0, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq, ha_eq], hmid, by omega, hle, fun _ => hlt (by decide)⟩
    · rw [realize_mkImplClause]; intro hg hsrc
      rw [Formula.realize_inf] at hg; rcases hg with ⟨hsuccA, hsuccB⟩
      simp only [KromAtom.realize_iff, simArity, realize_loopArgs] at hsrc ⊢
      rw [realize_qfTupleSucc hKpos] at hsuccA hsuccB
      obtain ⟨pos, stks, a0, b0, hloop, hmid, hb0, _, hlt⟩ := hsrc
      obtain ⟨hpos_eq, hst_eq, ha_eq, hb_eq⟩ := hloop_inj hloop
      rw [ha_eq] at hsuccA; rw [hb_eq] at hsuccB
      have hlt2 := hlt (by decide)
      exact ⟨pos, stks, fun j => (pos'Slot j).realize x, fun j => (b'Slot j).realize x,
        by rw [hpos_eq, hst_eq], hmid, by omega, by omega, fun h => absurd rfl h⟩
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hcl
    obtain ⟨⟨idx, o, heads, cur⟩, rfl⟩ := hcl
    rw [realize_mkImplClause]; intro _ hsrc
    simp only [KromAtom.realize_iff, simArity, realize_cfgArgs] at hsrc ⊢
    obtain ⟨pos, stks, hcfg, u, u', hru, hstep, _, hreg', _, _, _, ho, hcv, hpos', hh, hl, hr⟩ :=
      hsrc
    exact ⟨pos, stks, hcfg, u', hru.tail hstep, hcv, hpos',
      by rw [hreg', nextRegisters], by rw [hreg', nextRegisters, ho]; rfl,
      fun i => by simpa [i.isLt] using (hh i).symm,
      fun i => by simpa [i.isLt] using (hl i).symm,
      fun i => by simpa [i.isLt] using (hr i).symm⟩

end Simulation

/-! ### Grädel's lower bound and full capturing theorem -/

/-- **Grädel's lower bound (`NL ⊆ Σ¹_1-KROM` without `BIT`)**: every ordered query over a finite
relational vocabulary `v` whose encoded language belongs to `NL` is definable by an existential
second-order Krom sentence over `L.sum FO.Ordered.qfNumericLanguage`. -/
theorem ESOKromSentence.of_encodedLanguage_mem_NL {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : FO.Ordered.Query L}
    (hK : K.encodedLanguage v ∈ NL encStructure) :
    ∃ Φ : ESOKromSentence (L.sum qfNumericLanguage),
      ∀ M : FO.Ordered.Structure L, M ∈ K ↔ Φ.Realize M := by
  have huniv :
      FO.Ordered.Query.encodedLanguage (Set.univ : FO.Ordered.Query L) v ∈ NL encStructure :=
    (FO.Ordered.Definable.posTCDefinable
      (⟨(⊤ : (FO.Ordered.language L).Sentence), fun _ => by simp⟩ :
        FO.Ordered.Definable (Set.univ : FO.Ordered.Query L))).encodedLanguage_mem_NL v
  have hKc : Kᶜ.encodedLanguage v ∈ NL encStructure := by
    have hEq : Kᶜ.encodedLanguage v =
      (K.encodedLanguage v)ᶜ ∩
        FO.Ordered.Query.encodedLanguage (Set.univ : FO.Ordered.Query L) v := by
      ext a
      simp only [FO.Ordered.Query.encodedLanguage, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hwf, hn, hnot⟩ => ⟨fun ⟨_, _, hm⟩ => hnot (by convert hm), hwf, hn, trivial⟩,
        fun ⟨hnot, hwf, hn, _⟩ => ⟨hwf, hn, fun hm => hnot ⟨hwf, hn, hm⟩⟩⟩
    exact hEq ▸ inter_mem_NL (compl_mem_NL hK) huniv
  obtain ⟨k, State, _, ntm, c, hdec⟩ := hKc
  let _ := Fintype.ofFinite State
  classical
  obtain ⟨K', hK', har, hpow⟩ := v.exists_pow_fits State c
  refine ⟨simSentence v ntm K' hK' har, fun M => ?_⟩
  let a := FO.Ordered.encode v M
  obtain ⟨_, hfit⟩ := hpow a (v.wellFormed_encode M (Equiv.refl _)) M.size_ge_two (hdec.1 a).1
  have hmem : M ∈ K ↔ ¬ ntm.Accepts (encStructure a) := by
    have h1 : M ∉ K ↔ ntm.Accepts (encStructure a) := by
      simpa [a] using (FO.Ordered.mem_encodedLanguage_encode v Kᶜ M).symm.trans (hdec.1 a).2
    tauto
  exact hmem.trans ⟨simSentence_complete v hK' har M ntm,
    simSentence_sound v hK' har M ntm hfit⟩

/-- **Grädel's theorem (1992)**: on canonically ordered finite relational structures over a finite
vocabulary `v` (equipped with `≤`, successor, `0`, and `max`, without `BIT`), existential
second-order Krom logic (`Σ¹_1-KROM`) captures `NL`. -/
theorem qfOrderedKromDefinable_iff_encodedLanguage_mem_NL {L : Language} [L.IsRelational]
    (v : Vocabulary L) (K : FO.Ordered.Query L) :
    QFOrderedKromDefinable K ↔ K.encodedLanguage v ∈ NL encStructure :=
  ⟨fun ⟨Φ, hΦ⟩ => by
     have hEq : K = {M : FO.Ordered.Structure L | Φ.Realize M} := Set.ext hΦ
     rw [hEq]; exact Φ.encodedLanguage_mem_NL v,
   ESOKromSentence.of_encodedLanguage_mem_NL v⟩

/-! ### Non-vacuity witness -/

private example : QFOrderedKromDefinable (Set.univ : FO.Ordered.Query Language.empty) :=
  ⟨⟨Empty, inferInstance, Empty.elim, 0, []⟩,
   fun _ => ⟨fun _ => ⟨fun i => i.elim, fun _ hc => nomatch hc⟩, fun _ => trivial⟩⟩

end PaperLib.Logic.SecondOrder

