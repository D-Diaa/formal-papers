module

public import PaperLib.Computability.TuringDegree.Priority.PriorityTree
public import PaperLib.Computability.TuringDegree.CEDegree
public import Mathlib.Combinatorics.Colex
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.SingleOracle.Primrec

import Mathlib.Data.Nat.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Thomason Priority Tree Machine and Invariants

This module defines the binary priority-tree stage machine used in Thomason's (1971) embedding
of the finite-subset lattice `(Finset ℕ, ⊆, ∅, ∪, ∩)` into the computably enumerable Turing
degrees, proves primitive recursiveness of all stage components, and establishes the core stage
transition and node-update invariants.

## Main declarations

- `TuringDegree.ThomasonLattice.State`, `TuringDegree.ThomasonLattice.state`,
  `TuringDegree.ThomasonLattice.stageOutcome`, `TuringDegree.ThomasonLattice.accPath`,
  `TuringDegree.ThomasonLattice.actIdx`, `TuringDegree.ThomasonLattice.enumAt`,
  `TuringDegree.ThomasonLattice.thomasonRawSet`, `TuringDegree.ThomasonLattice.thomasonStageList`:
  priority-tree stage machine and its effective enumerations.
- `TuringDegree.ThomasonLattice.primrec_state`, `TuringDegree.ThomasonLattice.primrec_accPath`,
  `TuringDegree.ThomasonLattice.primrec_enumAt`,
  `TuringDegree.ThomasonLattice.primrec_lengthAgree`,
  `TuringDegree.ThomasonLattice.primrec_evaln_joinAnswers`,
  `TuringDegree.ThomasonLattice.primrec₂_thomasonStageList`: primitive recursion certificates.
- `TuringDegree.ThomasonLattice.initialized`,
  `TuringDegree.ThomasonLattice.node_succ_of_initialized`,
  `TuringDegree.ThomasonLattice.record_succ_of_visit_even`,
  `TuringDegree.ThomasonLattice.odd_node_succ_of_appointAt`,
  `TuringDegree.ThomasonLattice.odd_node_succ_of_actNodeAt`,
  `TuringDegree.ThomasonLattice.entries_testBit_iff_enum`: stage transition and initialization
  lemmas.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Priority

namespace TuringDegree.ThomasonLattice

/-! ### Requirement decoding, finite tree states, and stage machine -/

/-- Binary code of `F_m` for requirement `M_m = (F_m, G_m, e₁, e₂)`. -/
def reqFCode (m : ℕ) : ℕ := m.unpair.1.unpair.1

/-- Binary code of `G_m` for requirement `M_m = (F_m, G_m, e₁, e₂)`. -/
def reqGCode (m : ℕ) : ℕ := m.unpair.1.unpair.2

/-- First oracle code `e₁` of requirement `M_m`. -/
def reqCode1 (m : ℕ) : Code := ofNat Code m.unpair.2.unpair.1

/-- Second oracle code `e₂` of requirement `M_m`. -/
def reqCode2 (m : ℕ) : Code := ofNat Code m.unpair.2.unpair.2

/-- Encode a meet requirement `M_m = (F, G, c₁, c₂)` as a natural number index. -/
def encodeM (F G : Finset ℕ) (c₁ c₂ : Code) : ℕ :=
  Nat.pair (Nat.pair (Finset.equivBitIndices.symm F) (Finset.equivBitIndices.symm G))
    (Nat.pair (encode c₁) (encode c₂))

theorem reqFCode_encodeM (F G : Finset ℕ) (c₁ c₂ : Code) :
    Finset.equivBitIndices (reqFCode (encodeM F G c₁ c₂)) = F := by simp [reqFCode, encodeM]

theorem reqGCode_encodeM (F G : Finset ℕ) (c₁ c₂ : Code) :
    Finset.equivBitIndices (reqGCode (encodeM F G c₁ c₂)) = G := by simp [reqGCode, encodeM]

theorem reqCode1_encodeM (F G : Finset ℕ) (c₁ c₂ : Code) :
    reqCode1 (encodeM F G c₁ c₂) = c₁ := by simp [reqCode1, encodeM]

theorem reqCode2_encodeM (F G : Finset ℕ) (c₁ c₂ : Code) :
    reqCode2 (encodeM F G c₁ c₂) = c₂ := by simp [reqCode2, encodeM]

/-- Target column `i_k` for negative requirement `R_k = (i_k, F_k, e_k)`. -/
def negIdx (k : ℕ) : ℕ := k.unpair.1

/-- Binary code of oracle column set `F_k` for negative requirement `R_k`. -/
def negSetCode (k : ℕ) : ℕ := k.unpair.2.unpair.1

/-- Oracle code `e_k` for negative requirement `R_k`. -/
def negCode (k : ℕ) : Code := ofNat Code k.unpair.2.unpair.2

/-- Encode a diagonalization requirement `R_k = (i, F, c)` as a natural number index. -/
def encodeR (i : ℕ) (F : Finset ℕ) (c : Code) : ℕ :=
  Nat.pair i (Nat.pair (Finset.equivBitIndices.symm F) (encode c))

theorem negIdx_encodeR (i : ℕ) (F : Finset ℕ) (c : Code) :
    negIdx (encodeR i F c) = i := by simp [negIdx, encodeR]

theorem negSetCode_encodeR (i : ℕ) (F : Finset ℕ) (c : Code) :
    Finset.equivBitIndices (negSetCode (encodeR i F c)) = F := by simp [negSetCode, encodeR]

theorem negCode_encodeR (i : ℕ) (F : Finset ℕ) (c : Code) :
    negCode (encodeR i F c) = c := by simp [negCode, encodeR]

theorem negIdx_le (k : ℕ) : negIdx k ≤ k := Nat.unpair_left_le k

/-- Local state stored at a priority tree node. -/
structure NodeState where
  /-- Current length-of-agreement record (used at even-depth nodes). -/
  record : ℕ
  /-- Whether this odd-depth node has already enumerated its witness. -/
  acted : Bool
  /-- Currently appointed witness, if any (used at odd-depth nodes). -/
  witness : Option ℕ
  deriving DecidableEq

/-- Default local state at an unvisited or freshly initialized node. -/
def NodeState.default : NodeState := ⟨0, false, none⟩

instance : Inhabited NodeState := ⟨NodeState.default⟩

/-- Product equivalence witnessing `Primcodable NodeState`. -/
def NodeState.equivProd : NodeState ≃ ℕ × Bool × Option ℕ where
  toFun s := (s.record, s.acted, s.witness)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Primcodable NodeState := Primcodable.ofEquiv _ NodeState.equivProd

/-- Finite stage state: binary bitset `entries` of `{Nat.pair i w | w ∈ A_{i,s}}` and node map. -/
structure State where
  /-- Binary bitset encoding `{Nat.pair i w | w ∈ A_{i, s}}`. -/
  entries : ℕ
  /-- Association list storing local node states. -/
  nodes : List (List Bool × NodeState)
  deriving DecidableEq

/-- Initial stage state at stage `0`. -/
def State.init : State := ⟨0, []⟩

/-- Product equivalence witnessing `Primcodable State`. -/
def State.equivProd : State ≃ ℕ × List (List Bool × NodeState) where
  toFun st := (st.entries, st.nodes)
  invFun p := ⟨p.1, p.2⟩
  left_inv st := by cases st; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

instance : Primcodable State := Primcodable.ofEquiv _ State.equivProd

/-- Look up the local state of node `α` in `st`, defaulting to `NodeState.default`. -/
def State.node (st : State) (α : List Bool) : NodeState :=
  (st.nodes.lookup α).getD NodeState.default

/-- Oracle answers for `X_{F, s}` coded by `entries` and finite set code `fCode`. -/
def joinAnswers (entries fCode z : ℕ) : Option ℕ :=
  some (if fCode.testBit z.unpair.1 && entries.testBit z then 1 else 0)

/-- Whether `c₁` on `X_{F_m, s}` and `c₂` on `X_{G_m, s}` both halt at `x` with equal output. -/
def agreeBoth (entries m s x : ℕ) : Bool :=
  match Code.evaln (joinAnswers entries (reqFCode m)) s (reqCode1 m) x,
        Code.evaln (joinAnswers entries (reqGCode m)) s (reqCode2 m) x with
  | some d₁, some d₂ => decide (d₁.output = d₂.output)
  | _, _ => false

/-- Contiguous length of agreement `ℓ_m(s)` below stage `s`. -/
def lengthAgree (entries m s : ℕ) : ℕ :=
  (List.range s).findIdx fun x => !agreeBoth entries m s x

/-- Outcome rule `g` on `List Bool` (`false < true`) given state `st` and stage `s`. -/
def outcome (st : State) (s : ℕ) (α : List Bool) : Bool :=
  if α.length % 2 = 0 then
    decide (lengthAgree st.entries (α.length / 2) s ≤ (st.node α).record)
  else
    let k := α.length / 2
    if (negSetCode k).testBit (negIdx k) then false else !(st.node α).acted

/-- Single even-prefix record update used when folding over `m < s`. -/
def evenUpdate (entries s : ℕ) (δ : List Bool) (m : ℕ)
    (nodes : List (List Bool × NodeState)) : List (List Bool × NodeState) :=
  if 2 * m < s ∧ δ[2 * m]? = some false then
    let α := δ.take (2 * m)
    let cur := (nodes.lookup α).getD NodeState.default
    (α, ⟨lengthAgree entries m s, cur.acted, cur.witness⟩) :: nodes
  else nodes

/-- Update `record` at every expansionary even prefix `α ++ [false] <+: δ`. -/
def updateRecords (entries s : ℕ) (δ : List Bool)
    (nodes : List (List Bool × NodeState)) : List (List Bool × NodeState) :=
  (List.range s).foldr (evenUpdate entries s δ) nodes

/-- Whether odd-depth node `γ` is eligible to appoint or enumerate at stage `s`. -/
def eligibleOdd (st : State) (s : ℕ) (γ : List Bool) : Bool :=
  let k := γ.length / 2
  !(negSetCode k).testBit (negIdx k) && !(st.node γ).acted &&
    match (st.node γ).witness with
    | none => true
    | some w =>
      match Code.evaln (joinAnswers st.entries (negSetCode k)) s (negCode k) w with
      | some d => decide (d.output = 0)
      | none => false

/-- Shortest odd prefix length `j ≤ s` along `δ` eligible to act at stage `s`. -/
def findActionIdx (st : State) (s : ℕ) (δ : List Bool) : Option ℕ :=
  (List.range (s + 1)).find? fun j => decide (j % 2 = 1) && eligibleOdd st s (δ.take j)

/-- Reset all nodes strictly to the right of `p` (`StrictLeftOf p β`). -/
def initNodes (p : List Bool) (nodes : List (List Bool × NodeState)) :
    List (List Bool × NodeState) :=
  nodes.filter fun e => !decide (StrictLeftOf p e.1)

/-- Accessible path of length `s` computed from state `st`. -/
def accPathOf (st : State) (s : ℕ) : List Bool :=
  accessiblePath (fun _ α => outcome st s α) s

/-- Node map after updating even-node agreement records along `accPathOf st s`. -/
def updateRecordsOf (st : State) (s : ℕ) : List (List Bool × NodeState) :=
  updateRecords st.entries s (accPathOf st s) st.nodes

/-- Selected odd action prefix length for state `st` at stage `s`. -/
def actionIdxOf (st : State) (s : ℕ) : Option ℕ :=
  findActionIdx st s (accPathOf st s)

/-- Action step when an odd prefix of length `j` is selected along `δ`. -/
def stepSome (st : State) (s : ℕ) (δ : List Bool)
    (nodes₁ : List (List Bool × NodeState)) (j : ℕ) : State :=
  let γ := δ.take j
  let cur := (nodes₁.lookup γ).getD NodeState.default
  match cur.witness with
  | none =>
    let nodes₂ := (γ, ⟨cur.record, false, some s⟩) :: nodes₁
    ⟨st.entries, initNodes δ nodes₂⟩
  | some w =>
    let entries₁ := st.entries ||| 2 ^ (Nat.pair (negIdx (j / 2)) w)
    let nodes₂ := initNodes (γ ++ [false]) ((γ, ⟨cur.record, true, some w⟩) :: nodes₁)
    ⟨entries₁, initNodes δ nodes₂⟩

/-- One stage transition of Thomason's priority tree machine. -/
def step (st : State) (s : ℕ) : State :=
  let δ := accPathOf st s
  let nodes₁ := updateRecordsOf st s
  match actionIdxOf st s with
  | none => ⟨st.entries, initNodes δ nodes₁⟩
  | some j => stepSome st s δ nodes₁ j

/-- Stage state `state s` of Thomason's priority tree construction. -/
def state : ℕ → State
  | 0 => State.init
  | s + 1 => step (state s) s

/-- Stage outcome rule of Thomason's priority tree construction. -/
def stageOutcome (s : ℕ) (α : List Bool) : Bool :=
  outcome (state s) s α

/-- Accessible stage path `accPath s` of length `s` in Thomason's priority tree. -/
def accPath (s : ℕ) : List Bool :=
  accessiblePath stageOutcome s

private theorem accessiblePath_step_eq (s : ℕ) :
    accPathOf (state s) s = accPath s := by
  simp only [accPathOf, accPath, accessiblePath_def]
  suffices h : ∀ n, accessiblePrefix (fun _ α => outcome (state s) s α) s n =
      accessiblePrefix stageOutcome s n from h s
  intro n
  induction n with
  | zero => simp [accessiblePrefix_zero]
  | succ n ih => simp [accessiblePrefix_succ, stageOutcome, ih]

/-- Selected acting prefix length `actIdx s` at stage `s`, if any. -/
def actIdx (s : ℕ) : Option ℕ :=
  actionIdxOf (state s) s

/-- Node `γ` appointing witness `some s` at stage `s`, if any. -/
def appointAt (s : ℕ) : Option (List Bool) :=
  (actIdx s).bind fun j =>
    let γ := (accPath s).take j
    match ((state s).node γ).witness with
    | none => some γ
    | some _ => none

/-- Column index and witness `(i, w)` enumerated at stage `s`, if any. -/
def enumAt (s : ℕ) : Option (ℕ × ℕ) :=
  (actIdx s).bind fun j =>
    let γ := (accPath s).take j
    match ((state s).node γ).witness with
    | none => none
    | some w => some (negIdx (j / 2), w)

/-- Acting node, column index, and witness `(γ, i, w)` enumerated at stage `s`, if any. -/
def actNodeAt (s : ℕ) : Option (List Bool × ℕ × ℕ) :=
  (actIdx s).bind fun j =>
    let γ := (accPath s).take j
    match ((state s).node γ).witness with
    | none => none
    | some w => some (γ, negIdx (j / 2), w)

/-! ### Primitive recursiveness of the stage machine -/

section Effectivity

open Primrec

private theorem primrec_nodeState_record : Primrec NodeState.record :=
  (fst.comp (of_equiv (e := NodeState.equivProd))).of_eq fun _ => rfl

private theorem primrec_nodeState_acted : Primrec NodeState.acted :=
  (fst.comp (snd.comp (of_equiv (e := NodeState.equivProd)))).of_eq fun _ => rfl

private theorem primrec_nodeState_witness : Primrec NodeState.witness :=
  (snd.comp (snd.comp (of_equiv (e := NodeState.equivProd)))).of_eq fun _ => rfl

private theorem primrec_nodeState_mk :
    Primrec fun p : ℕ × Bool × Option ℕ => NodeState.mk p.1 p.2.1 p.2.2 :=
  (of_equiv_symm (e := NodeState.equivProd)).of_eq fun _ => rfl

private theorem primrec_state_entries : Primrec State.entries :=
  (fst.comp (of_equiv (e := State.equivProd))).of_eq fun _ => rfl

private theorem primrec_state_nodes : Primrec State.nodes :=
  (snd.comp (of_equiv (e := State.equivProd))).of_eq fun _ => rfl

private theorem primrec₂_state_mk : Primrec₂ State.mk :=
  (of_equiv_symm (e := State.equivProd)).to₂.of_eq fun _ _ => rfl

private theorem lookup_beq_eq {β : Type*} (k : List Bool) (l : List (List Bool × β)) :
    @List.lookup _ _ List.instBEq k l = @List.lookup _ _ instBEqOfDecidableEq k l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.lookup, ih]
    have hbeq : (@BEq.beq _ List.instBEq k p.1) = (@BEq.beq _ instBEqOfDecidableEq k p.1) :=
      Bool.eq_iff_iff.mpr (by change (k == p.1) = true ↔ decide (k = p.1) = true; simp)
    rw [hbeq]

private theorem primrec₂_state_node : Primrec₂ State.node :=
  (option_getD.comp
    (listLookup.comp snd (primrec_state_nodes.comp fst))
    (const NodeState.default)).to₂.of_eq fun st α => by
    simp [State.node, lookup_beq_eq]

private theorem primrec_reqFCode : Primrec reqFCode :=
  fst.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))

private theorem primrec_reqGCode : Primrec reqGCode :=
  snd.comp (Primrec.unpair.comp (fst.comp Primrec.unpair))

private theorem primrec_reqCode1 : Primrec reqCode1 :=
  (Primrec.ofNat Code).comp (fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair)))

private theorem primrec_reqCode2 : Primrec reqCode2 :=
  (Primrec.ofNat Code).comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair)))

private theorem primrec_negIdx : Primrec negIdx := fst.comp Primrec.unpair

private theorem primrec_negSetCode : Primrec negSetCode :=
  fst.comp (Primrec.unpair.comp (snd.comp Primrec.unpair))

private theorem primrec_negCode : Primrec negCode :=
  (Primrec.ofNat Code).comp (snd.comp (Primrec.unpair.comp (snd.comp Primrec.unpair)))

/-- `joinAnswers` is jointly primitive recursive in `(entries, fCode)` and address `z`. -/
theorem primrec_joinAnswers :
    Primrec₂ fun p : ℕ × ℕ => fun z => joinAnswers p.1 p.2 z := by
  have hb : PrimrecPred fun q : (ℕ × ℕ) × ℕ =>
      q.1.2.testBit q.2.unpair.1 = true ∧ q.1.1.testBit q.2 = true :=
    (Primrec.eq.comp (nat_testBit.comp (snd.comp fst) (fst.comp (Primrec.unpair.comp snd)))
      (const true)).and
      (Primrec.eq.comp (nat_testBit.comp (fst.comp fst) snd) (const true))
  exact (option_some.comp (Primrec.ite hb (const 1) (const 0))).to₂.of_eq fun p z => by
    simp [joinAnswers]

/-- Bounded oracle evaluation against `joinAnswers` is primitive recursive. -/
theorem primrec_evaln_joinAnswers :
    Primrec fun q : (ℕ × ℕ) × ℕ × Code × ℕ =>
      Code.evaln (joinAnswers q.1.1 q.1.2) q.2.1 q.2.2.1 q.2.2.2 :=
  Code.primrec_evaln primrec_joinAnswers

private theorem primrec_agreeBoth :
    Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => agreeBoth q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have he : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hm : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.1 := fst.comp (snd.comp fst)
  have hs : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.2.2 := snd.comp (snd.comp fst)
  have hx : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => q.2 := snd
  have h1 := primrec_evaln_joinAnswers.comp
    ((he.pair (primrec_reqFCode.comp hm)).pair
      (hs.pair ((primrec_reqCode1.comp hm).pair hx)))
  have h2 := primrec_evaln_joinAnswers.comp
    ((he.pair (primrec_reqGCode.comp hm)).pair
      (hs.pair ((primrec_reqCode2.comp hm).pair hx)))
  have hout := option_casesOn h1 (const false)
    (option_casesOn (h2.comp fst) (const false)
      (Primrec.eq.comp (Code.Halt.primrec_output.comp (snd.comp fst))
        (Code.Halt.primrec_output.comp snd)).decide.to₂).to₂
  exact hout.of_eq fun q => by
    dsimp only [agreeBoth]
    cases Code.evaln (joinAnswers q.1.1 (reqFCode q.1.2.1)) q.1.2.2 (reqCode1 q.1.2.1) q.2 <;>
      cases Code.evaln (joinAnswers q.1.1 (reqGCode q.1.2.1)) q.1.2.2 (reqCode2 q.1.2.1) q.2 <;>
      rfl

/-- Contiguous length of agreement `lengthAgree` is primitive recursive. -/
theorem primrec_lengthAgree :
    Primrec fun q : ℕ × ℕ × ℕ => lengthAgree q.1 q.2.1 q.2.2 :=
  (list_findIdx (list_range.comp (snd.comp snd))
    (Primrec.not.comp primrec_agreeBoth).to₂).of_eq fun _ => rfl

private theorem primrec_outcome :
    Primrec fun q : (State × ℕ) × List Bool => outcome q.1.1 q.1.2 q.2 := by
  have hst : Primrec fun q : (State × ℕ) × List Bool => q.1.1 := fst.comp fst
  have hs : Primrec fun q : (State × ℕ) × List Bool => q.1.2 := snd.comp fst
  have hα : Primrec fun q : (State × ℕ) × List Bool => q.2 := snd
  have hlen : Primrec fun q : (State × ℕ) × List Bool => q.2.length := list_length.comp hα
  have hdiv := nat_div.comp hlen (const 2)
  have hevenPred : PrimrecPred fun q : (State × ℕ) × List Bool => q.2.length % 2 = 0 :=
    Primrec.eq.comp (nat_mod.comp hlen (const 2)) (const 0)
  have hnode := primrec₂_state_node.comp hst hα
  have hevenVal := (Primrec.nat_le.comp
    (primrec_lengthAgree.comp ((primrec_state_entries.comp hst).pair (hdiv.pair hs)))
    (primrec_nodeState_record.comp hnode)).decide
  have hoddVal := Primrec.ite
    (Primrec.eq.comp
      (nat_testBit.comp (primrec_negSetCode.comp hdiv) (primrec_negIdx.comp hdiv))
      (const true))
    (const false)
    (Primrec.not.comp (primrec_nodeState_acted.comp hnode))
  exact (Primrec.ite hevenPred hevenVal hoddVal).of_eq fun _ => rfl

private theorem primrec_accessiblePrefix_state :
    Primrec₂ fun (p : State × ℕ) (n : ℕ) =>
      accessiblePrefix (fun _ α => outcome p.1 p.2 α) p.2 n := by
  have hstep : Primrec₂ fun (q : (State × ℕ) × ℕ) (r : ℕ × List Bool) =>
      r.2 ++ [outcome q.1.1 q.1.2 r.2] :=
    (list_concat.comp (snd.comp snd)
      (primrec_outcome.comp ((fst.comp fst).pair (snd.comp snd)))).to₂
  have hrec : Primrec fun q : (State × ℕ) × ℕ =>
      Nat.rec (motive := fun _ => List Bool) []
        (fun _ l => l ++ [outcome q.1.1 q.1.2 l]) q.2 :=
    (nat_rec' snd (const ([] : List Bool)) hstep).of_eq fun _ => rfl
  refine hrec.to₂.of_eq fun p n => ?_
  induction n with
  | zero => simp [accessiblePrefix_zero]
  | succ n ih => simp [accessiblePrefix_succ, ih]

private theorem primrec_accessiblePath_state :
    Primrec fun p : State × ℕ => accessiblePath (fun _ α => outcome p.1 p.2 α) p.2 :=
  primrec_accessiblePrefix_state.comp Primrec.id snd

private theorem primrec_updateRecords :
    Primrec fun q : (ℕ × ℕ × List Bool) × List (List Bool × NodeState) =>
      updateRecords q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have he : Primrec fun q : (ℕ × ℕ × List Bool) × List (List Bool × NodeState) => q.1.1 :=
    fst.comp fst
  have hs : Primrec fun q : (ℕ × ℕ × List Bool) × List (List Bool × NodeState) => q.1.2.1 :=
    fst.comp (snd.comp fst)
  have hδ : Primrec fun q : (ℕ × ℕ × List Bool) × List (List Bool × NodeState) => q.1.2.2 :=
    snd.comp (snd.comp fst)
  have hstep : Primrec₂ fun (q : (ℕ × ℕ × List Bool) × List (List Bool × NodeState))
      (p : ℕ × List (List Bool × NodeState)) => evenUpdate q.1.1 q.1.2.1 q.1.2.2 p.1 p.2 := by
    let X := ((ℕ × ℕ × List Bool) × List (List Bool × NodeState)) ×
      (ℕ × List (List Bool × NodeState))
    have hq : Primrec fun x : X => x.1 := fst
    have hm : Primrec fun x : X => x.2.1 := fst.comp snd
    have hacc : Primrec fun x : X => x.2.2 := snd.comp snd
    have h2m := nat_mul.comp (const 2) hm
    have hcond : PrimrecPred fun x : X =>
        2 * x.2.1 < x.1.1.2.1 ∧ x.1.1.2.2[2 * x.2.1]? = some false :=
      (Primrec.nat_lt.comp h2m (hs.comp hq)).and
        (Primrec.eq.comp (list_getElem?.comp (hδ.comp hq) h2m) (const (some false)))
    have hα := list_take.comp h2m (hδ.comp hq)
    have hcur := option_getD.comp (listLookup.comp hα hacc) (const NodeState.default)
    have hrec := primrec_lengthAgree.comp ((he.comp hq).pair (hm.pair (hs.comp hq)))
    have hns := primrec_nodeState_mk.comp
      (hrec.pair ((primrec_nodeState_acted.comp hcur).pair (primrec_nodeState_witness.comp hcur)))
    exact (Primrec.ite hcond (list_cons.comp (hα.pair hns) hacc) hacc).to₂.of_eq fun q p => by
      dsimp only [evenUpdate]
      split_ifs <;> simp [lookup_beq_eq]
  exact (list_foldr (list_range.comp hs) snd hstep).of_eq fun _ => rfl

private theorem primrec_eligibleOdd :
    Primrec fun q : (State × ℕ) × List Bool => eligibleOdd q.1.1 q.1.2 q.2 := by
  have hst : Primrec fun q : (State × ℕ) × List Bool => q.1.1 := fst.comp fst
  have hs : Primrec fun q : (State × ℕ) × List Bool => q.1.2 := snd.comp fst
  have hγ : Primrec fun q : (State × ℕ) × List Bool => q.2 := snd
  have hk := nat_div.comp (list_length.comp hγ) (const 2)
  have hnode := primrec₂_state_node.comp hst hγ
  have hnotmem : PrimrecPred fun q : (State × ℕ) × List Bool =>
      (negSetCode (q.2.length / 2)).testBit (negIdx (q.2.length / 2)) = false :=
    Primrec.eq.comp
      (nat_testBit.comp (primrec_negSetCode.comp hk) (primrec_negIdx.comp hk))
      (const false)
  have hnotacted : PrimrecPred fun q : (State × ℕ) × List Bool =>
      (q.1.1.node q.2).acted = false :=
    Primrec.eq.comp (primrec_nodeState_acted.comp hnode) (const false)
  have hmatch := option_casesOn (primrec_nodeState_witness.comp hnode) (const true) <| by
    have heval := primrec_evaln_joinAnswers.comp
      (((primrec_state_entries.comp (hst.comp fst)).pair
        (primrec_negSetCode.comp (hk.comp fst))).pair
        ((hs.comp fst).pair ((primrec_negCode.comp (hk.comp fst)).pair snd)))
    exact (option_casesOn heval (const false)
      (Primrec.eq.comp (Code.Halt.primrec_output.comp snd) (const 0)).decide.to₂).to₂
  have hpred := hnotmem.and (hnotacted.and (Primrec.eq.comp hmatch (const true)))
  exact hpred.decide.of_eq fun q => by
    dsimp only [eligibleOdd]
    cases h1 : (negSetCode (q.2.length / 2)).testBit (negIdx (q.2.length / 2)) <;>
      cases h2 : (q.1.1.node q.2).acted <;>
      cases h3 : (q.1.1.node q.2).witness with
      | none => simp
      | some w =>
        cases h4 : Code.evaln (joinAnswers q.1.1.entries (negSetCode (q.2.length / 2)))
            q.1.2 (negCode (q.2.length / 2)) w <;>
          simp [h4]

private theorem primrec_findActionIdx :
    Primrec fun q : (State × ℕ) × List Bool => findActionIdx q.1.1 q.1.2 q.2 := by
  have hpred : Primrec₂ fun (q : (State × ℕ) × List Bool) (j : ℕ) =>
      decide (j % 2 = 1) && eligibleOdd q.1.1 q.1.2 (q.2.take j) := by
    have hj : Primrec fun x : ((State × ℕ) × List Bool) × ℕ => x.2 := snd
    have hjodd : Primrec fun x : ((State × ℕ) × List Bool) × ℕ => decide (x.2 % 2 = 1) :=
      (Primrec.eq.comp (nat_mod.comp hj (const 2)) (const 1)).decide
    have helig := primrec_eligibleOdd.comp
      ((fst.comp fst).pair (list_take.comp hj (snd.comp fst)))
    exact (Primrec.ite (Primrec.eq.comp hjodd (const true)) helig (const false)).to₂.of_eq
      fun q j => by cases decide (j % 2 = 1) <;> rfl
  exact (list_find? (list_range.comp (succ.comp (snd.comp fst))) hpred).of_eq fun _ => rfl

private theorem strictLeftOf_bool_iff {α β : List Bool} :
    StrictLeftOf α β ↔
      ∃ k ∈ List.range (min α.length β.length),
        α.take k = β.take k ∧ α[k]? = some false ∧ β[k]? = some true := by
  induction α generalizing β with
  | nil => simp
  | cons a α ih =>
    cases β with
    | nil => simp
    | cons b β =>
      rw [cons_strictLeftOf_cons_iff]
      simp only [List.length_cons, List.mem_range]
      constructor
      · rintro (hab | ⟨rfl, hleft⟩)
        · cases a <;> cases b <;> cases hab
          exact ⟨0, lt_min (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), rfl, rfl, rfl⟩
        · obtain ⟨k, hk, htake, ha, hb⟩ := ih.mp hleft
          have hk' : k < min α.length β.length := List.mem_range.mp hk
          refine ⟨k + 1, lt_min
            (Nat.succ_lt_succ (lt_of_lt_of_le hk' (min_le_left _ _)))
            (Nat.succ_lt_succ (lt_of_lt_of_le hk' (min_le_right _ _))),
            by simp [htake], ha, hb⟩
      · rintro ⟨k, hk, htake, ha, hb⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha hb
          exact Or.inl (by decide)
        | succ k =>
          have hab : a = b := by
            have := congrArg List.head? htake
            simpa using this
          subst hab
          refine Or.inr ⟨rfl, ih.mpr ⟨k, List.mem_range.mpr ?_, ?_, ha, hb⟩⟩
          · exact lt_min (Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hk (min_le_left _ _)))
              (Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hk (min_le_right _ _)))
          · simpa using congrArg List.tail htake

private theorem primrecRel_strictLeftOf : PrimrecRel (StrictLeftOf (Λ := Bool)) := by
  have hR : PrimrecRel fun (k : ℕ) (p : List Bool × List Bool) =>
      p.1.take k = p.2.take k ∧ p.1[k]? = some false ∧ p.2[k]? = some true :=
    (Primrec.eq.comp (list_take.comp fst (fst.comp snd))
      (list_take.comp fst (snd.comp snd))).and
      ((Primrec.eq.comp (list_getElem?.comp (fst.comp snd) fst) (const (some false))).and
        (Primrec.eq.comp (list_getElem?.comp (snd.comp snd) fst) (const (some true))))
  have hmin : Primrec fun p : List Bool × List Bool => min p.1.length p.2.length :=
    (Primrec.ite (Primrec.nat_le.comp (list_length.comp fst) (list_length.comp snd))
      (list_length.comp fst) (list_length.comp snd)).of_eq fun p => by
      by_cases h : p.1.length ≤ p.2.length
      · simp [h]
      · simp [h, Nat.le_of_not_ge h]
  exact (hR.exists_mem_list.comp (list_range.comp hmin) Primrec.id).of_eq fun p =>
    strictLeftOf_bool_iff.symm

private theorem primrec₂_initNodes : Primrec₂ initNodes := by
  have hR : PrimrecRel fun (e : List Bool × NodeState) (p : List Bool) =>
      ¬ StrictLeftOf p e.1 :=
    (primrecRel_strictLeftOf.comp snd (fst.comp fst)).not
  exact (hR.listFilter.comp snd fst).to₂.of_eq fun p nodes => by
    simp [initNodes]

private theorem primrec_accPathOf : Primrec₂ accPathOf :=
  (primrec_accessiblePath_state).to₂.of_eq fun _ _ => rfl

private theorem primrec_updateRecordsOf : Primrec₂ updateRecordsOf :=
  (primrec_updateRecords.comp
    (((primrec_state_entries.comp fst).pair (snd.pair primrec_accPathOf)).pair
      (primrec_state_nodes.comp fst))).to₂.of_eq fun _ _ => rfl

private theorem primrec_actionIdxOf : Primrec₂ actionIdxOf :=
  (primrec_findActionIdx.comp (Primrec.id.pair primrec_accPathOf)).to₂.of_eq fun _ _ => rfl

private theorem primrec_stepSome :
    Primrec fun q : ((State × ℕ) × List Bool × List (List Bool × NodeState)) × ℕ =>
      stepSome q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2 := by
  let Q := ((State × ℕ) × List Bool × List (List Bool × NodeState)) × ℕ
  have hst : Primrec fun q : Q => q.1.1.1 := fst.comp (fst.comp fst)
  have hs : Primrec fun q : Q => q.1.1.2 := snd.comp (fst.comp fst)
  have hδ : Primrec fun q : Q => q.1.2.1 := fst.comp (snd.comp fst)
  have hn₁ : Primrec fun q : Q => q.1.2.2 := snd.comp (snd.comp fst)
  have hj : Primrec fun q : Q => q.2 := snd
  have hγ := list_take.comp hj hδ
  have hcur : Primrec fun q : Q =>
      (@List.lookup _ _ instBEqOfDecidableEq (q.1.2.1.take q.2) q.1.2.2).getD NodeState.default :=
    option_getD.comp (listLookup.comp hγ hn₁) (const NodeState.default)
  have hnone := primrec₂_state_mk.comp (primrec_state_entries.comp hst)
    (primrec₂_initNodes.comp hδ
      (list_cons.comp (hγ.pair (primrec_nodeState_mk.comp
        ((primrec_nodeState_record.comp hcur).pair
          ((const false).pair (option_some.comp hs))))) hn₁))
  have hsomeW : Primrec fun z : Q × ℕ =>
      State.mk (z.1.1.1.1.entries ||| 2 ^ (Nat.pair (negIdx (z.1.2 / 2)) z.2))
        (initNodes z.1.1.2.1
          (initNodes (z.1.1.2.1.take z.1.2 ++ [false])
            ((z.1.1.2.1.take z.1.2,
              ⟨((@List.lookup _ _ instBEqOfDecidableEq (z.1.1.2.1.take z.1.2)
                z.1.1.2.2).getD NodeState.default).record, true, some z.2⟩) :: z.1.1.2.2))) := by
    have hq : Primrec fun z : Q × ℕ => z.1 := fst
    have hw : Primrec fun z : Q × ℕ => z.2 := snd
    have hent : Primrec fun z : Q × ℕ =>
        z.1.1.1.1.entries ||| 2 ^ (Nat.pair (negIdx (z.1.2 / 2)) z.2) :=
      nat_lor.comp (primrec_state_entries.comp (hst.comp hq))
        (nat_pow.comp (const 2)
          (Primrec₂.natPair.comp (primrec_negIdx.comp (nat_div.comp (hj.comp hq) (const 2)))
            hw))
    have hnd := primrec₂_initNodes.comp (hδ.comp hq)
      (primrec₂_initNodes.comp (list_append.comp (hγ.comp hq) (const [false]))
        (list_cons.comp ((hγ.comp hq).pair (primrec_nodeState_mk.comp
          ((primrec_nodeState_record.comp (hcur.comp hq)).pair
            ((const true).pair (option_some.comp hw))))) (hn₁.comp hq)))
    exact (primrec₂_state_mk.comp hent hnd).of_eq fun z => rfl
  refine (option_casesOn (primrec_nodeState_witness.comp hcur) hnone hsomeW.to₂).of_eq fun q => ?_
  dsimp only [stepSome]
  simp only [lookup_beq_eq]
  cases ((@List.lookup _ _ instBEqOfDecidableEq (q.1.2.1.take q.2) q.1.2.2).getD
      NodeState.default).witness <;> rfl

private theorem primrec_step : Primrec₂ step := by
  have hnone := primrec₂_state_mk.comp (primrec_state_entries.comp fst)
    (primrec₂_initNodes.comp primrec_accPathOf primrec_updateRecordsOf)
  have hsome : Primrec₂ fun (p : State × ℕ) (j : ℕ) =>
      stepSome p.1 p.2 (accPathOf p.1 p.2) (updateRecordsOf p.1 p.2) j :=
    (primrec_stepSome.comp
      ((Primrec.id.pair (Primrec.pair primrec_accPathOf primrec_updateRecordsOf)).comp fst |>.pair
        snd)).to₂
  exact (option_casesOn primrec_actionIdxOf hnone hsome).to₂.of_eq fun st s => by
    dsimp only [step]
    cases actionIdxOf st s <;> rfl

/-- The stage sequence `state` is primitive recursive. -/
theorem primrec_state : Primrec state := by
  have hrec : Primrec fun p : Unit × ℕ =>
      Nat.rec (motive := fun _ => State) State.init (fun n ih => step ih n) p.2 :=
    nat_rec' snd (const State.init) (primrec_step.comp (snd.comp snd) (fst.comp snd)).to₂
  refine (hrec.comp ((const ()).pair Primrec.id)).of_eq fun s => ?_
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only [Function.comp_apply, Prod.snd] at ih ⊢
    simp only [id_eq] at ih
    change step (Nat.rec State.init (fun n ih => step ih n) s) s = step (state s) s
    rw [ih]

/-- Reading bit `z` of `(state s).entries` is primitive recursive in `(s, z)`. -/
theorem primrec₂_state_testBit : Primrec₂ fun s z : ℕ => (state s).entries.testBit z :=
  (nat_testBit.comp (primrec_state_entries.comp (primrec_state.comp fst)) snd).to₂

/-- The stage entries code `(state s).entries` is primitive recursive in `s`. -/
theorem primrec_state_entries_at : Primrec fun s : ℕ => (state s).entries :=
  primrec_state_entries.comp primrec_state

/-- The accessible path `accPath` is primitive recursive. -/
theorem primrec_accPath : Primrec accPath :=
  (primrec_accPathOf.comp primrec_state Primrec.id).of_eq fun s =>
    accessiblePath_step_eq s

private theorem primrec_actIdx : Primrec actIdx :=
  (primrec_actionIdxOf.comp primrec_state Primrec.id).of_eq fun _ => rfl

/-- Stage enumeration event `enumAt` is primitive recursive. -/
theorem primrec_enumAt : Primrec enumAt := by
  have hsome : Primrec₂ fun (s : ℕ) (j : ℕ) =>
      let γ := (accPath s).take j
      match ((state s).node γ).witness with
      | none => none
      | some w => some (negIdx (j / 2), w) := by
    have hγ : Primrec fun q : ℕ × ℕ => (accPath q.1).take q.2 :=
      list_take.comp snd (primrec_accPath.comp fst)
    have hnode : Primrec fun q : ℕ × ℕ => (state q.1).node ((accPath q.1).take q.2) :=
      primrec₂_state_node.comp (primrec_state.comp fst) hγ
    have hpair : Primrec₂ fun (q : ℕ × ℕ) (w : ℕ) => some (negIdx (q.2 / 2), w) :=
      (option_some.comp
        ((primrec_negIdx.comp (nat_div.comp (snd.comp fst) (const 2))).pair snd)).to₂
    exact (option_casesOn (primrec_nodeState_witness.comp hnode)
      (const (none : Option (ℕ × ℕ))) hpair).to₂.of_eq fun s j => by
        dsimp only
        cases ((state s).node ((accPath s).take j)).witness <;> rfl
  exact (option_bind primrec_actIdx hsome).of_eq fun _ => rfl

end Effectivity

/-- Raw c.e. set `A_i` enumerated along column `i` by Thomason's priority tree. -/
def thomasonRawSet (i : ℕ) : Set ℕ :=
  {w | ∃ s, enumAt s = some (i, w)}

/-- Definitional unfolding of `thomasonRawSet`. -/
theorem thomasonRawSet_def (i : ℕ) : thomasonRawSet i = {w | ∃ s, enumAt s = some (i, w)} :=
  (rfl)

/-- Finite cumulative enumeration list for `Set.thomasonSet i` through stage `s`. -/
def thomasonStageList (i : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | s + 1 =>
    thomasonStageList i s ++
      match enumAt s with
      | some (j, w) => if j = i then [2 * w, 2 * (s + 1) + 1] else [2 * (s + 1) + 1]
      | none => [2 * (s + 1) + 1]

/-- Base equation for `thomasonStageList`. -/
@[simp] theorem thomasonStageList_zero (i : ℕ) : thomasonStageList i 0 = [1] := by rfl

/-- Step equation for `thomasonStageList`. -/
@[simp] theorem thomasonStageList_succ (i s : ℕ) :
    thomasonStageList i (s + 1) = thomasonStageList i s ++
      match enumAt s with
      | some (j, w) => if j = i then [2 * w, 2 * (s + 1) + 1] else [2 * (s + 1) + 1]
      | none => [2 * (s + 1) + 1] := by rfl

/-- `thomasonStageList` is jointly primitive recursive in `(i, s)`. -/
theorem primrec₂_thomasonStageList : Primrec₂ thomasonStageList := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × List ℕ) =>
      q.2 ++
        match enumAt q.1 with
        | some jw => if jw.1 = p.1 then [2 * jw.2, 2 * (q.1 + 1) + 1] else [2 * (q.1 + 1) + 1]
        | none => [2 * (q.1 + 1) + 1] := by
    let PQ := (ℕ × ℕ) × (ℕ × List ℕ)
    have hp1 : Primrec fun pq : PQ => pq.1.1 := Primrec.fst.comp Primrec.fst
    have hq1 : Primrec fun pq : PQ => pq.2.1 := Primrec.fst.comp Primrec.snd
    have hq2 : Primrec fun pq : PQ => pq.2.2 := Primrec.snd.comp Primrec.snd
    have hs1 := Primrec.succ.comp hq1
    have hodd : Primrec fun pq : PQ => 2 * (pq.2.1 + 1) + 1 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hs1) (Primrec.const 1)
    have henum := primrec_enumAt.comp hq1
    have hnone : Primrec fun pq : PQ => [2 * (pq.2.1 + 1) + 1] :=
      Primrec.list_cons.comp hodd (Primrec.const ([] : List ℕ))
    have hsome : Primrec₂ fun (pq : PQ) (jw : ℕ × ℕ) =>
        if jw.1 = pq.1.1 then [2 * jw.2, 2 * (pq.2.1 + 1) + 1] else [2 * (pq.2.1 + 1) + 1] :=
      Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (hp1.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.snd.comp Primrec.snd))
          (Primrec.list_cons.comp (hodd.comp Primrec.fst) (Primrec.const ([] : List ℕ))))
        (hnone.comp Primrec.fst)
    exact (Primrec.list_append.comp hq2
      (Primrec.option_casesOn henum hnone hsome)).to₂.of_eq fun p q => by
      dsimp only
      cases enumAt q.1 <;> rfl
  have hrec : Primrec fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => List ℕ) [1]
        (fun n (l : List ℕ) => l ++
          match enumAt n with
          | some jw => if jw.1 = p.1 then [2 * jw.2, 2 * (n + 1) + 1] else [2 * (n + 1) + 1]
          | none => [2 * (n + 1) + 1]) p.2 :=
    (Primrec.nat_rec' Primrec.snd (Primrec.const ([1] : List ℕ)) hstep).of_eq fun _ => rfl
  refine hrec.to₂.of_eq fun i s => ?_
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only at ih ⊢
    change (Nat.rec [1] _ s) ++ _ = thomasonStageList i s ++ _
    rw [ih]
    cases enumAt s <;> rfl

/-! ### Stage transition invariants, nested witness intervals, and true-path stabilization -/

section Invariants

/-- Unfolding of `accPath s` in terms of `accessiblePath stageOutcome`. -/
theorem accPath_def (s : ℕ) : accPath s = accessiblePath stageOutcome s := by rfl

/-- Outcome value extracted from an immediate extension `α ++ [b] <+: accPath s`. -/
theorem stageOutcome_of_append_singleton_isPrefix {s : ℕ} {α : List Bool} {b : Bool}
    (h : α ++ [b] <+: accPath s) : stageOutcome s α = b := by
  have hmem : s ∈ visitStages stageOutcome (α ++ [b]) := by
    simpa [mem_visitStages_iff, accPath_def] using h
  exact (mem_visitStages_append_singleton_iff.mp hmem).2.2

/-- Length of the accessible path at stage `s` equals `s`. -/
theorem length_accPath (s : ℕ) : (accPath s).length = s :=
  length_accessiblePath stageOutcome s

/-- At stage `0`, the accessible path is `[]`. -/
@[simp] theorem accPath_zero : accPath 0 = [] :=
  accessiblePath_zero stageOutcome

/-- Stage outcome at even-depth node `α`. -/
theorem stageOutcome_even {s : ℕ} {α : List Bool} (h : α.length % 2 = 0) :
    stageOutcome s α =
      decide (lengthAgree (state s).entries (α.length / 2) s ≤ ((state s).node α).record) := by
  simp [stageOutcome, outcome, h]

/-- Stage outcome at odd-depth node `α`. -/
theorem stageOutcome_odd {s : ℕ} {α : List Bool} (h : α.length % 2 = 1) :
    stageOutcome s α =
      if (negSetCode (α.length / 2)).testBit (negIdx (α.length / 2)) then false
      else !((state s).node α).acted := by
  have hne : α.length % 2 ≠ 0 := by omega
  simp [stageOutcome, outcome, hne]

/-- Characterization of `agreeBoth entries m s x = true`. -/
theorem agreeBoth_true_iff {entries m s x : ℕ} :
    agreeBoth entries m s x = true ↔
      ∃ d₁ d₂,
        Code.evaln (joinAnswers entries (reqFCode m)) s (reqCode1 m) x = some d₁ ∧
        Code.evaln (joinAnswers entries (reqGCode m)) s (reqCode2 m) x = some d₂ ∧
        d₁.output = d₂.output := by
  dsimp only [agreeBoth]
  cases h1 : Code.evaln (joinAnswers entries (reqFCode m)) s (reqCode1 m) x <;>
    cases h2 : Code.evaln (joinAnswers entries (reqGCode m)) s (reqCode2 m) x <;>
    simp

/-- `lengthAgree entries m s ≤ s`. -/
theorem lengthAgree_le (entries m s : ℕ) : lengthAgree entries m s ≤ s := by
  simpa [lengthAgree] using (List.findIdx_le_length (p := fun x => !agreeBoth entries m s x)
    (xs := List.range s))

/-- Every `x < lengthAgree entries m s` satisfies `agreeBoth entries m s x = true`. -/
theorem agreeBoth_of_lt_lengthAgree {entries m s x : ℕ}
    (hx : x < lengthAgree entries m s) : agreeBoth entries m s x = true := by
  have hnot := List.not_of_lt_findIdx (p := fun x => !agreeBoth entries m s x) hx
  simpa using hnot

/-- If `n ≤ s` and `agreeBoth` holds for all `x < n`, then `n ≤ lengthAgree entries m s`. -/
theorem le_lengthAgree_of_forall {entries m s n : ℕ} (hn : n ≤ s)
    (h : ∀ x < n, agreeBoth entries m s x = true) : n ≤ lengthAgree entries m s := by
  by_contra hlt
  have hlt' : lengthAgree entries m s < n := Nat.lt_of_not_ge hlt
  have hls : lengthAgree entries m s < (List.range s).length := by
    simpa using hlt'.trans_le hn
  have hbad : (!agreeBoth entries m s (List.range s)[lengthAgree entries m s]) = true :=
    List.findIdx_getElem (w := hls)
  rw [List.getElem_range, Bool.not_eq_true'] at hbad
  exact absurd (h _ hlt') (by simp [hbad])

/-- Definitional unfolding of `joinAnswers`. -/
theorem joinAnswers_def (entries fCode z : ℕ) :
    joinAnswers entries fCode z =
      some (if fCode.testBit z.unpair.1 && entries.testBit z then 1 else 0) := by rfl

/-- `joinAnswers` agrees with `Code.setAnswers` of the masked stage set. -/
theorem joinAnswers_eq_setAnswers (s : ℕ) (F : Finset ℕ) :
    joinAnswers (state s).entries (Finset.equivBitIndices.symm F) =
      Code.setAnswers {z | z.unpair.1 ∈ F ∧ (state s).entries.testBit z = true} := by
  have hmem : ∀ x : ℕ, (Finset.equivBitIndices.symm F).testBit x = true ↔ x ∈ F := fun x => by
    have := Finset.ext_iff.mp (Finset.equivBitIndices.apply_symm_apply F) x
    simpa only [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices] using this
  funext z
  dsimp only [joinAnswers]
  rw [Code.setAnswers_apply]
  by_cases hF : z.unpair.1 ∈ F <;> by_cases hbit : (state s).entries.testBit z = true
  · rw [(hmem z.unpair.1).mpr hF]
    simp [hF, hbit]
  · simp [hF, hbit]
  · have hfalse : (Finset.equivBitIndices.symm F).testBit z.unpair.1 = false := by
      cases hb : (Finset.equivBitIndices.symm F).testBit z.unpair.1 with
      | false => rfl
      | true => exact absurd ((hmem z.unpair.1).mp hb) hF
    rw [hfalse]
    simp [hF]
  · simp [hF, hbit]

private theorem ite_prop_congr {α : Type*} {p q : Prop} [Decidable p] [Decidable q] {a b : α}
    (h : p ↔ q) : (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem list_lookup_cons_eq {β : Type*} (a b : List Bool) (v : β)
    (l : List (List Bool × β)) :
    ((b, v) :: l).lookup a = if a = b then some v else l.lookup a := by
  by_cases h : a = b
  · subst h
    simp [List.lookup]
  · rw [List.lookup, beq_false_of_ne h]
    simp [h]

/-- Lookup after `initNodes p` removes every node strictly to the right of `p`. -/
theorem lookup_initNodes (p α : List Bool) (l : List (List Bool × NodeState)) :
    (initNodes p l).lookup α = if StrictLeftOf p α then none else l.lookup α := by
  induction l with
  | nil => simp [initNodes]
  | cons e l ih =>
    rcases e with ⟨β, v⟩
    dsimp only [initNodes]
    rw [List.filter_cons]
    by_cases hpβ : StrictLeftOf p β
    · have hf : (!decide (StrictLeftOf p β)) = false := by simp [hpβ]
      rw [hf]
      change (initNodes p l).lookup α = _
      rw [ih, list_lookup_cons_eq]
      by_cases hαβ : α = β <;> simp [*]
    · have ht : (!decide (StrictLeftOf p β)) = true := by simp [hpβ]
      rw [ht]
      change ((β, v) :: initNodes p l).lookup α = _
      rw [list_lookup_cons_eq, list_lookup_cons_eq, ih]
      by_cases hαβ : α = β <;> simp [*]

private theorem lookup_foldr_evenUpdate (entries s : ℕ) (δ : List Bool) (hδ : δ.length = s)
    (L : List ℕ) (hL : L.Nodup) (nodes : List (List Bool × NodeState)) (α : List Bool) :
    (L.foldr (evenUpdate entries s δ) nodes).lookup α =
      if α.length % 2 = 0 ∧ α.length / 2 ∈ L ∧ 2 * (α.length / 2) < s ∧
          δ[2 * (α.length / 2)]? = some false ∧ α = δ.take (2 * (α.length / 2)) then
        let cur := (nodes.lookup α).getD NodeState.default
        some ⟨lengthAgree entries (α.length / 2) s, cur.acted, cur.witness⟩
      else nodes.lookup α := by
  induction L with
  | nil => simp
  | cons m ms ih =>
    rw [List.nodup_cons] at hL
    have hm_nmem : m ∉ ms := hL.1
    have ih' := ih hL.2
    dsimp only [List.foldr_cons, evenUpdate]
    by_cases hstep : 2 * m < s ∧ δ[2 * m]? = some false
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hstep hn)]
      let β := δ.take (2 * m)
      have hβlen : β.length = 2 * m := by
        simp [β, List.length_take, hδ, min_eq_left hstep.1.le]
      rw [list_lookup_cons_eq]
      by_cases hαβ : α = β
      · subst hαβ
        have hdiv : β.length / 2 = m := by omega
        have hmod : β.length % 2 = 0 := by omega
        have ihβ : (ms.foldr (evenUpdate entries s δ) nodes).lookup β = nodes.lookup β := by
          rw [ih']
          exact ite_eq_right_iff.mpr (fun hbad => absurd (hdiv ▸ hbad.2.1) hm_nmem)
        have hcond : β.length % 2 = 0 ∧ β.length / 2 ∈ m :: ms ∧ 2 * (β.length / 2) < s ∧
            δ[2 * (β.length / 2)]? = some false ∧ β = δ.take (2 * (β.length / 2)) :=
          ⟨hmod, by simp [hdiv], hdiv ▸ hstep.1, hdiv ▸ hstep.2, by rw [hdiv]⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        rw [show (ms.foldr (evenUpdate entries s δ) nodes).lookup (δ.take (2 * m)) =
          nodes.lookup β from ihβ, hdiv]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hαβ), ih']
        refine ite_prop_congr ⟨fun h => ⟨h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩, fun h => ?_⟩
        have hne : α.length / 2 ≠ m := fun heq => hαβ (by simpa [β, heq] using h.2.2.2.2)
        exact ⟨h.1, (List.mem_cons.mp h.2.1).resolve_left hne, h.2.2⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hstep), ih']
      refine ite_prop_congr ⟨fun h => ⟨h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩, fun h => ?_⟩
      have hne : α.length / 2 ≠ m := fun heq => hstep ⟨heq ▸ h.2.2.1, heq ▸ h.2.2.2.1⟩
      exact ⟨h.1, (List.mem_cons.mp h.2.1).resolve_left hne, h.2.2⟩

private theorem prefix_append_false_iff_take {δ α : List Bool} {s : ℕ}
    (hδ : δ.length = s) (heven : α.length % 2 = 0) :
    α ++ [false] <+: δ ↔
      2 * (α.length / 2) < s ∧ δ[2 * (α.length / 2)]? = some false ∧
        α = δ.take (2 * (α.length / 2)) := by
  have h2 : 2 * (α.length / 2) = α.length := by omega
  rw [h2]
  constructor
  · rintro ⟨ξ, hξ⟩
    have hlt : α.length < s := by
      have := congrArg List.length hξ
      simp only [List.length_append, List.length_singleton, hδ] at this
      omega
    have htake : α = δ.take α.length := by
      have := congrArg (List.take α.length) hξ
      simpa [List.take_append_of_le_length] using this
    have hget : δ[α.length]? = some false := by
      rw [← hξ, List.append_assoc, List.getElem?_append_right le_rfl]
      simp
    exact ⟨hlt, hget, htake⟩
  · rintro ⟨hlt, hget, htake⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ, δ.take α.length ++ false :: ξ = δ := by
      refine ⟨δ.drop (α.length + 1), ?_⟩
      have hdrop := List.take_append_drop (α.length + 1) δ
      have htake1 : δ.take (α.length + 1) = δ.take α.length ++ [false] := by
        rw [List.take_add_one, hget]
        simp
      simpa [htake1, List.append_assoc] using hdrop
    rw [htake]
    exact ⟨ξ, by simpa [List.append_assoc] using hξ⟩

/-- Effect of `updateRecordsOf (state s) s` on node lookup. -/
theorem lookup_updateRecordsOf (s : ℕ) (α : List Bool) :
    (updateRecordsOf (state s) s).lookup α =
      if α.length % 2 = 0 ∧ α ++ [false] <+: accPath s then
        let cur := (state s).node α
        some ⟨lengthAgree (state s).entries (α.length / 2) s, cur.acted, cur.witness⟩
      else (state s).nodes.lookup α := by
  dsimp only [updateRecordsOf, updateRecords]
  rw [accessiblePath_step_eq s, lookup_foldr_evenUpdate _ _ _ (length_accPath s) _ List.nodup_range]
  refine ite_prop_congr ⟨?_, ?_⟩
  · rintro ⟨heven, -, hlt, hget, htake⟩
    exact ⟨heven, (prefix_append_false_iff_take (length_accPath s) heven).mpr ⟨hlt, hget, htake⟩⟩
  · rintro ⟨heven, hpref⟩
    obtain ⟨hlt, hget, htake⟩ := (prefix_append_false_iff_take (length_accPath s) heven).mp hpref
    exact ⟨heven, List.mem_range.mpr (by omega), hlt, hget, htake⟩

/-- `((updateRecordsOf (state s) s).lookup γ).getD default` equals `(state s).node γ` at odd
nodes `γ`. -/
theorem node_updateRecordsOf_odd {s : ℕ} {γ : List Bool} (hodd : γ.length % 2 = 1) :
    ((updateRecordsOf (state s) s).lookup γ).getD NodeState.default = (state s).node γ := by
  have hne : γ.length % 2 ≠ 0 := by omega
  simp [lookup_updateRecordsOf, hne, State.node]

/-- Node `β` is initialized at stage `s` if `accPath s` lies strictly left of `β` or an acting
node `γ` moves left of `β` (putting `StrictLeftOf (γ ++ [false]) β`). -/
def initialized (s : ℕ) (β : List Bool) : Prop :=
  StrictLeftOf (accPath s) β ∨
    ∃ γ i w, actNodeAt s = some (γ, i, w) ∧ StrictLeftOf (γ ++ [false]) β

theorem initialized_mono_isPrefix {s : ℕ} {α β : List Bool} (h : α <+: β) :
    initialized s α → initialized s β := by
  rintro (hL | ⟨γ, i, w, hact, hL⟩)
  · exact Or.inl (hL.of_isPrefix (List.prefix_refl _) h)
  · exact Or.inr ⟨γ, i, w, hact, hL.of_isPrefix (List.prefix_refl _) h⟩

/-- Characterization of `actIdx s = some j`. -/
theorem actIdx_eq_some_iff {s j : ℕ} :
    actIdx s = some j ↔
      j % 2 = 1 ∧ j ≤ s ∧ eligibleOdd (state s) s ((accPath s).take j) = true ∧
        ∀ j' < j,
          (decide (j' % 2 = 1) && eligibleOdd (state s) s ((accPath s).take j')) = false := by
  dsimp only [actIdx, actionIdxOf, findActionIdx]
  rw [accessiblePath_step_eq s, List.find?_range_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range, Nat.lt_succ_iff,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hj1, helig⟩, hjle, hmin⟩
    exact ⟨hj1, hjle, helig, hmin⟩
  · rintro ⟨hj1, hjle, helig, hmin⟩
    exact ⟨⟨hj1, helig⟩, hjle, hmin⟩

/-- If an odd prefix of length `j ≤ s` is eligible at stage `s`, then `actIdx s = some j'` for
some `j' ≤ j`. -/
theorem exists_actIdx_le_of_eligible {s j : ℕ} (hj : j % 2 = 1) (hjle : j ≤ s)
    (helig : eligibleOdd (state s) s ((accPath s).take j) = true) :
    ∃ j' ≤ j, actIdx s = some j' := by
  have his : (actIdx s).isSome = true := by
    dsimp only [actIdx, actionIdxOf, findActionIdx]
    rw [accessiblePath_step_eq s]
    exact List.find?_isSome.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hjle),
      by simp [hj, helig]⟩
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp his
  refine ⟨j', ?_, hj'⟩
  by_contra hlt
  have hlt' : j < j' := Nat.lt_of_not_ge hlt
  have hfalse := (actIdx_eq_some_iff.mp hj').2.2.2 j hlt'
  simp [hj, helig] at hfalse

/-- `enumAt s = some (i, w)` iff `∃ γ, actNodeAt s = some (γ, i, w)`. -/
theorem enumAt_eq_some_iff {s i w : ℕ} :
    enumAt s = some (i, w) ↔ ∃ γ, actNodeAt s = some (γ, i, w) := by
  dsimp only [enumAt, actNodeAt]
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    cases hw : ((state s).node ((accPath s).take j)).witness with
    | none => simp [hw] at h
    | some w' =>
      simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨(accPath s).take j, j, hj, by simp [hw]⟩
  · rintro ⟨γ, j, hj, h⟩
    cases hw : ((state s).node ((accPath s).take j)).witness with
    | none => simp [hw] at h
    | some w' =>
      simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨j, hj, by simp [hw]⟩

/-- Specification of `actNodeAt s = some (γ, i, w)`. -/
theorem actNodeAt_spec {s : ℕ} {γ : List Bool} {i w : ℕ}
    (h : actNodeAt s = some (γ, i, w)) :
    γ <+: accPath s ∧ γ.length % 2 = 1 ∧ i = negIdx (γ.length / 2) ∧
      (negSetCode (γ.length / 2)).testBit i = false ∧
      ((state s).node γ).acted = false ∧ ((state s).node γ).witness = some w ∧
      ∃ d, Code.evaln (joinAnswers (state s).entries (negSetCode (γ.length / 2))) s
        (negCode (γ.length / 2)) w = some d ∧ d.output = 0 := by
  dsimp only [actNodeAt] at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨j, hj, hbody⟩
  cases hw : ((state s).node ((accPath s).take j)).witness with
  | none => simp [hw] at hbody
  | some w' =>
    simp only [hw, Option.some.injEq, Prod.mk.injEq] at hbody
    rcases hbody with ⟨rfl, rfl, rfl⟩
    obtain ⟨hjodd, hjle, helig, -⟩ := actIdx_eq_some_iff.mp hj
    have hpref : (accPath s).take j <+: accPath s := List.take_prefix j (accPath s)
    have hlen : ((accPath s).take j).length = j := by
      rw [List.length_take, length_accPath]
      exact min_eq_left hjle
    dsimp only [eligibleOdd] at helig
    rw [hlen] at helig
    simp only [Bool.and_eq_true, Bool.not_eq_true', hw] at helig
    rcases helig with ⟨⟨hbit, hacted⟩, heval⟩
    cases hc : Code.evaln (joinAnswers (state s).entries (negSetCode (j / 2))) s
        (negCode (j / 2)) w' with
    | none => simp [hc] at heval
    | some d =>
      simp only [hc, decide_eq_true_eq] at heval
      refine ⟨hpref, by rw [hlen]; exact hjodd, by rw [hlen], by rw [hlen]; exact hbit,
        hacted, hw, d, by rw [hlen]; exact hc, heval⟩

/-- Specification of `appointAt s = some γ`. -/
theorem appointAt_spec {s : ℕ} {γ : List Bool} (h : appointAt s = some γ) :
    γ <+: accPath s ∧ γ.length % 2 = 1 ∧
      (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false ∧
      ((state s).node γ).acted = false ∧ ((state s).node γ).witness = none ∧
      actIdx s = some γ.length := by
  dsimp only [appointAt] at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨j, hj, hbody⟩
  cases hw : ((state s).node ((accPath s).take j)).witness with
  | some _ => simp [hw] at hbody
  | none =>
    simp only [hw, Option.some.injEq] at hbody
    subst hbody
    obtain ⟨hjodd, hjle, helig, -⟩ := actIdx_eq_some_iff.mp hj
    have hlen : ((accPath s).take j).length = j := by
      rw [List.length_take, length_accPath]
      exact min_eq_left hjle
    dsimp only [eligibleOdd] at helig
    rw [hlen] at helig
    simp only [Bool.and_eq_true, Bool.not_eq_true', hw, Bool.and_true] at helig
    exact ⟨List.take_prefix j (accPath s), by rw [hlen]; exact hjodd,
      by rw [hlen]; exact helig.1, helig.2, hw, by rw [hlen]; exact hj⟩

/-- Appointing at stage `s` precludes enumerating at stage `s`. -/
theorem actNodeAt_eq_none_of_appointAt {s : ℕ} {γ : List Bool} (h : appointAt s = some γ) :
    actNodeAt s = none := by
  dsimp only [appointAt] at h
  rw [Option.bind_eq_some_iff] at h
  rcases h with ⟨j, hj, hbody⟩
  cases hw : ((state s).node ((accPath s).take j)).witness with
  | some _ => simp [hw] at hbody
  | none => simp [actNodeAt, hj, hw]

/-- Exact characterization of `((state (s + 1)).entries)` bit updates. -/
theorem state_succ_entries_testBit (s z : ℕ) :
    (state (s + 1)).entries.testBit z = true ↔
      (state s).entries.testBit z = true ∨
        ∃ i w, enumAt s = some (i, w) ∧ z = Nat.pair i w := by
  have hstep : state (s + 1) = step (state s) s := rfl
  rw [hstep]
  dsimp only [step]
  rw [accessiblePath_step_eq s]
  change (match actIdx s with
    | none => (⟨(state s).entries, initNodes (accPath s) (updateRecordsOf (state s) s)⟩ : State)
    | some j => stepSome (state s) s (accPath s) (updateRecordsOf (state s) s) j).entries.testBit
      z = true ↔ _
  cases hact : actIdx s with
  | none => simp [enumAt, hact]
  | some j =>
    dsimp only [stepSome]
    have hjodd : j % 2 = 1 := (actIdx_eq_some_iff.mp hact).1
    have hjle : j ≤ s := (actIdx_eq_some_iff.mp hact).2.1
    have hlen : ((accPath s).take j).length % 2 = 1 := by
      rw [List.length_take, length_accPath, min_eq_left hjle]
      exact hjodd
    have hcur : ((updateRecordsOf (state s) s).lookup ((accPath s).take j)).getD NodeState.default =
        (state s).node ((accPath s).take j) :=
      node_updateRecordsOf_odd hlen
    rw [hcur]
    cases hw : ((state s).node ((accPath s).take j)).witness with
    | none => simp [enumAt, hact, hw]
    | some w =>
      simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
        enumAt, hact, hw, Option.bind_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr ⟨negIdx (j / 2), w, ⟨rfl, rfl⟩, hz.symm⟩
      · rintro (hz | ⟨i, w', ⟨rfl, rfl⟩, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr rfl

/-- Bit `Nat.pair i w` is set in `(state s).entries` iff `(i, w)` was enumerated before stage `s`.
-/
theorem entries_testBit_iff_enum {s i w : ℕ} :
    (state s).entries.testBit (Nat.pair i w) = true ↔ ∃ t < s, enumAt t = some (i, w) := by
  induction s with
  | zero => simp [state, State.init]
  | succ s ih =>
    rw [state_succ_entries_testBit, ih]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨i', w', h, hp⟩)
      · exact ⟨t, Nat.lt_succ_of_lt ht, h⟩
      · have hp' := congrArg Nat.unpair hp
        simp only [Nat.unpair_pair, Prod.mk.injEq] at hp'
        rcases hp' with ⟨rfl, rfl⟩
        exact ⟨s, Nat.lt_succ_self s, h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr ⟨i, w, h, rfl⟩

/-- Entry bitset `(state s).entries` is monotone in `s`. -/
theorem entries_testBit_mono {s₁ s₂ z : ℕ} (h : s₁ ≤ s₂) :
    (state s₁).entries.testBit z = true → (state s₂).entries.testBit z = true := by
  intro hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hb
  | succ d ih =>
    exact (state_succ_entries_testBit (s₁ + d) z).mpr (Or.inl (ih (Nat.le_add_right _ _)))

/-- Only the enumerated bit `Nat.pair i w` changes between stage `s` and `s + 1`. -/
theorem entries_testBit_succ_ne {s z : ℕ}
    (hne : (state (s + 1)).entries.testBit z ≠ (state s).entries.testBit z) :
    ∃ i w, enumAt s = some (i, w) ∧ z = Nat.pair i w := by
  cases h0 : (state s).entries.testBit z with
  | true => exact absurd ((state_succ_entries_testBit s z).mpr (Or.inl h0) |>.trans h0.symm) hne
  | false =>
    have h1 := Bool.eq_true_of_not_eq_false fun hb => hne (hb.trans h0.symm)
    rcases (state_succ_entries_testBit s z).mp h1 with hbad | hex
    · exact absurd (h0.symm.trans hbad) (by decide)
    · exact hex

private theorem node_succ_of_not_init_no_act {s : ℕ} {β : List Bool} (hnot : ¬ initialized s β)
    (hnoapp : appointAt s ≠ some β) (hnoact : ∀ i w, actNodeAt s ≠ some (β, i, w)) :
    (state (s + 1)).node β = ((updateRecordsOf (state s) s).lookup β).getD NodeState.default := by
  have hL1 : ¬ StrictLeftOf (accPath s) β := fun h => hnot (Or.inl h)
  have hstep : state (s + 1) = step (state s) s := rfl
  rw [hstep]
  dsimp only [step]
  rw [accessiblePath_step_eq s, show actionIdxOf (state s) s = actIdx s from rfl]
  cases hidx : actIdx s with
  | none =>
    dsimp only [State.node]
    rw [lookup_initNodes]
    simp [hL1]
  | some j =>
    dsimp only [stepSome]
    have hjodd : j % 2 = 1 := (actIdx_eq_some_iff.mp hidx).1
    have hjle : j ≤ s := (actIdx_eq_some_iff.mp hidx).2.1
    let γ := (accPath s).take j
    have hγlen : γ.length = j := by
      rw [List.length_take, length_accPath]
      exact min_eq_left hjle
    have hcur : ((updateRecordsOf (state s) s).lookup γ).getD NodeState.default =
        (state s).node γ := node_updateRecordsOf_odd (hγlen ▸ hjodd)
    rw [show ((accPath s).take j) = γ from rfl, hcur]
    cases hw : ((state s).node γ).witness with
    | none =>
      have happ : appointAt s = some γ := by
        dsimp only [appointAt]
        rw [hidx, Option.bind_some]
        exact show (match ((state s).node γ).witness with | none => some γ | some _ => none) =
          some γ by rw [hw]
      have hβγ : β ≠ γ := fun h => hnoapp (h ▸ happ)
      dsimp only [State.node]
      rw [lookup_initNodes]
      simp [hL1, List.lookup, beq_false_of_ne hβγ]
    | some w =>
      have hact : actNodeAt s = some (γ, negIdx (j / 2), w) := by
        dsimp only [actNodeAt]
        rw [hidx, Option.bind_some]
        exact show (match ((state s).node γ).witness with
          | none => none | some w => some (γ, negIdx (j / 2), w)) = _ by rw [hw]
      have hL2 : ¬ StrictLeftOf (γ ++ [false]) β := fun h => hnot (Or.inr ⟨γ, _, _, hact, h⟩)
      have hβγ : β ≠ γ := fun h => hnoact (negIdx (j / 2)) w (h ▸ hact)
      dsimp only [State.node]
      rw [lookup_initNodes, lookup_initNodes]
      simp [hL1, hL2, List.lookup, beq_false_of_ne hβγ]

/-- At an initialized node `β`, all state resets to default. -/
theorem node_succ_of_initialized {s : ℕ} {β : List Bool} (hinit : initialized s β) :
    (state (s + 1)).node β = NodeState.default := by
  have hstep : state (s + 1) = step (state s) s := rfl
  rw [hstep]
  dsimp only [step]
  rw [accessiblePath_step_eq s, show actionIdxOf (state s) s = actIdx s from rfl]
  cases hidx : actIdx s with
  | none =>
    have hL : StrictLeftOf (accPath s) β := by
      rcases hinit with h | ⟨γ, i, w, hact, _⟩
      · exact h
      · simp [actNodeAt, hidx] at hact
    dsimp only [State.node]
    rw [lookup_initNodes]
    simp [hL]
  | some j =>
    dsimp only [stepSome]
    have hjodd : j % 2 = 1 := (actIdx_eq_some_iff.mp hidx).1
    have hjle : j ≤ s := (actIdx_eq_some_iff.mp hidx).2.1
    let γ := (accPath s).take j
    have hγlen : γ.length = j := by
      rw [List.length_take, length_accPath]
      exact min_eq_left hjle
    have hcur : ((updateRecordsOf (state s) s).lookup γ).getD NodeState.default =
        (state s).node γ := node_updateRecordsOf_odd (hγlen ▸ hjodd)
    rw [show ((accPath s).take j) = γ from rfl, hcur]
    cases hw : ((state s).node γ).witness with
    | none =>
      have hL : StrictLeftOf (accPath s) β := by
        rcases hinit with h | ⟨γ', i, w, hact, _⟩
        · exact h
        · dsimp only [actNodeAt] at hact
          rw [hidx, Option.bind_some] at hact
          change (match ((state s).node γ).witness with | none => none | some _ => _) = _ at hact
          rw [hw] at hact
          cases hact
      dsimp only [State.node]
      rw [lookup_initNodes]
      simp [hL]
    | some w =>
      dsimp only [State.node]
      rw [lookup_initNodes, lookup_initNodes]
      rcases hinit with hL1 | ⟨γ', i', w', hact, hL2⟩
      · simp [hL1]
      · dsimp only [actNodeAt] at hact
        rw [hidx, Option.bind_some] at hact
        change (match ((state s).node γ).witness with
          | none => none | some w => some (γ, negIdx (j / 2), w)) = _ at hact
        rw [hw] at hact
        simp only [Option.some.injEq, Prod.mk.injEq] at hact
        rcases hact with ⟨rfl, -, -⟩
        simp [hL2]

/-- Update of `record` at an expansionary even node `α` along `accPath s`. -/
theorem record_succ_of_visit_even {s : ℕ} {α : List Bool} (heven : α.length % 2 = 0)
    (hvisit : α ++ [false] <+: accPath s) (hnot : ¬ initialized s α) :
    ((state (s + 1)).node α).record = lengthAgree (state s).entries (α.length / 2) s := by
  have hnoapp : appointAt s ≠ some α := fun h => by
    have := (appointAt_spec h).2.1
    omega
  have hnoact : ∀ i w, actNodeAt s ≠ some (α, i, w) := fun i w h => by
    have := (actNodeAt_spec h).2.1
    omega
  rw [node_succ_of_not_init_no_act hnot hnoapp hnoact, lookup_updateRecordsOf]
  simp [heven, hvisit]

/-- Preservation of `record` at an uninitialized even node `α` not visiting `α ++ [false]`. -/
theorem record_succ_of_not_visit_even {s : ℕ} {α : List Bool} (heven : α.length % 2 = 0)
    (hnotvisit : ¬ (α ++ [false] <+: accPath s)) (hnot : ¬ initialized s α) :
    ((state (s + 1)).node α).record = ((state s).node α).record := by
  have hnoapp : appointAt s ≠ some α := fun h => by
    have := (appointAt_spec h).2.1
    omega
  have hnoact : ∀ i w, actNodeAt s ≠ some (α, i, w) := fun i w h => by
    have := (actNodeAt_spec h).2.1
    omega
  rw [node_succ_of_not_init_no_act hnot hnoapp hnoact, lookup_updateRecordsOf]
  simp [heven, hnotvisit, State.node]

/-- Odd-node witness and acted preservation when neither initialized nor selected at stage `s`. -/
theorem odd_node_succ_preserved {s : ℕ} {γ : List Bool} (hnot : ¬ initialized s γ)
    (hnoapp : appointAt s ≠ some γ) (hnoact : ∀ i w, actNodeAt s ≠ some (γ, i, w)) :
    ((state (s + 1)).node γ).acted = ((state s).node γ).acted ∧
      ((state (s + 1)).node γ).witness = ((state s).node γ).witness := by
  rw [node_succ_of_not_init_no_act hnot hnoapp hnoact]
  rcases Nat.mod_two_eq_zero_or_one γ.length with heven | hodd
  · rw [lookup_updateRecordsOf]
    split_ifs <;> simp [State.node]
  · simp [node_updateRecordsOf_odd hodd]

/-- When `γ` appoints at stage `s`, `witness` becomes `some s` and `acted` becomes `false`. -/
theorem odd_node_succ_of_appointAt {s : ℕ} {γ : List Bool} (happ : appointAt s = some γ) :
    ((state (s + 1)).node γ).acted = false ∧ ((state (s + 1)).node γ).witness = some s := by
  obtain ⟨hpref, hodd, -, -, hw, hidx⟩ := appointAt_spec happ
  have hL : ¬ StrictLeftOf (accPath s) γ := fun h => h.not_isPrefix_symm hpref
  have hstep : state (s + 1) = step (state s) s := rfl
  rw [hstep]
  dsimp only [step]
  rw [accessiblePath_step_eq s, show actionIdxOf (state s) s = actIdx s from rfl, hidx]
  dsimp only [stepSome]
  have htake : (accPath s).take γ.length = γ := by
    rcases hpref with ⟨ξ, hξ⟩
    have := congrArg (List.take γ.length) hξ
    simpa [List.take_append_of_le_length] using this.symm
  have hcur : ((updateRecordsOf (state s) s).lookup γ).getD NodeState.default = (state s).node γ :=
    node_updateRecordsOf_odd hodd
  rw [htake, hcur]
  change ((match ((state s).node γ).witness with
    | none => (⟨(state s).entries, initNodes (accPath s)
        ((γ, ⟨((state s).node γ).record, false, some s⟩) :: updateRecordsOf (state s) s)⟩ : State)
    | some w => _).node γ).acted = false ∧ _
  rw [hw]
  dsimp only [State.node]
  rw [lookup_initNodes]
  simp [hL]

/-- When `γ` enumerates `(γ, i, w)` at stage `s`, `acted` becomes `true` and `witness` stays
`some w`. -/
theorem odd_node_succ_of_actNodeAt {s : ℕ} {γ : List Bool} {i w : ℕ}
    (hact : actNodeAt s = some (γ, i, w)) :
    ((state (s + 1)).node γ).acted = true ∧ ((state (s + 1)).node γ).witness = some w := by
  have hspec := actNodeAt_spec hact
  have hL1 : ¬ StrictLeftOf (accPath s) γ := fun h => h.not_isPrefix_symm hspec.1
  have hL2 : ¬ StrictLeftOf (γ ++ [false]) γ := fun h =>
    h.not_isPrefix_symm (List.prefix_append _ _)
  dsimp only [actNodeAt] at hact
  rw [Option.bind_eq_some_iff] at hact
  rcases hact with ⟨j, hj, hbody⟩
  cases hw : ((state s).node ((accPath s).take j)).witness with
  | none => simp [hw] at hbody
  | some w' =>
    simp only [hw, Option.some.injEq, Prod.mk.injEq] at hbody
    rcases hbody with ⟨rfl, -, rfl⟩
    have hstep : state (s + 1) = step (state s) s := rfl
    rw [hstep]
    dsimp only [step]
    rw [accessiblePath_step_eq s, show actionIdxOf (state s) s = actIdx s from rfl, hj]
    dsimp only [stepSome]
    have hcur : ((updateRecordsOf (state s) s).lookup ((accPath s).take j)).getD NodeState.default =
        (state s).node ((accPath s).take j) := node_updateRecordsOf_odd hspec.2.1
    rw [hcur]
    change ((match ((state s).node ((accPath s).take j)).witness with
      | none => _
      | some w => (⟨_, initNodes (accPath s) (initNodes ((accPath s).take j ++ [false])
          (((accPath s).take j, ⟨((state s).node ((accPath s).take j)).record, true, some w⟩) ::
            updateRecordsOf (state s) s))⟩ : State)).node ((accPath s).take j)).acted = true ∧ _
    rw [hw]
    dsimp only [State.node]
    rw [lookup_initNodes, lookup_initNodes]
    simp [hL1, hL2]

/-- At stage `0`, every node starts in the default state (`record = 0`, `acted = false`,
`witness = none`). -/
@[simp] theorem node_zero (γ : List Bool) :
    ((state 0).node γ).record = 0 ∧ ((state 0).node γ).acted = false ∧
      ((state 0).node γ).witness = none := by
  simp [state, State.init, State.node, NodeState.default]

/-- Reset values at an initialized node at stage `s + 1`. -/
theorem node_succ_of_initialized_fields {s : ℕ} {β : List Bool} (hinit : initialized s β) :
    ((state (s + 1)).node β).record = 0 ∧ ((state (s + 1)).node β).acted = false ∧
      ((state (s + 1)).node β).witness = none := by
  rw [node_succ_of_initialized hinit]
  simp [NodeState.default]

/-- Unfolding characterization of `initialized s β`. -/
theorem initialized_iff (s : ℕ) (β : List Bool) :
    initialized s β ↔
      StrictLeftOf (accPath s) β ∨
        ∃ γ i w, actNodeAt s = some (γ, i, w) ∧ StrictLeftOf (γ ++ [false]) β :=
  Iff.rfl

/-- The root `[]` is never initialized. -/
@[simp] theorem not_initialized_nil (s : ℕ) : ¬ initialized s [] := by
  rintro (hL | ⟨γ, i, w, -, hL⟩) <;> simp at hL

/-- If `γ` is an ineligible odd node at stage `s` whose column is excluded from `negSetCode`,
then either `acted = true` or `witness` is already `some _`. -/
theorem acted_or_witness_of_eligibleOdd_false {s : ℕ} {γ : List Bool}
    (helig : eligibleOdd (state s) s γ = false)
    (hbit : (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false) :
    ((state s).node γ).acted = true ∨ ∃ w₀, ((state s).node γ).witness = some w₀ := by
  dsimp only [eligibleOdd] at helig
  rw [hbit] at helig
  cases ha : ((state s).node γ).acted with
  | true => exact Or.inl rfl
  | false =>
    cases hw : ((state s).node γ).witness with
    | none => simp [ha, hw] at helig
    | some w₀ => exact Or.inr ⟨w₀, rfl⟩

/-- If an odd node `γ` has `acted = false` and `witness = none` and excluded `negSetCode` bit,
then `eligibleOdd (state s) s γ = true`. -/
theorem eligibleOdd_of_default {s : ℕ} {γ : List Bool}
    (hbit : (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false)
    (ha : ((state s).node γ).acted = false) (hw : ((state s).node γ).witness = none) :
    eligibleOdd (state s) s γ = true := by
  simp [eligibleOdd, hbit, ha, hw]

/-- If `γ` has excluded bit, `acted = false`, `witness = some w`, and `evaln` outputs `0`,
then `eligibleOdd (state s) s γ = true`. -/
theorem eligibleOdd_of_witness {s : ℕ} {γ : List Bool} {w : ℕ} {d : Code.Halt}
    (hbit : (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false)
    (ha : ((state s).node γ).acted = false) (hw : ((state s).node γ).witness = some w)
    (heval : Code.evaln (joinAnswers (state s).entries (negSetCode (γ.length / 2))) s
      (negCode (γ.length / 2)) w = some d) (hout : d.output = 0) :
    eligibleOdd (state s) s γ = true := by
  simp [eligibleOdd, hbit, ha, hw, heval, hout]

/-- `actIdx s = some j` with `witness = none` implies `appointAt s = some ((accPath s).take j)`.
-/
theorem appointAt_of_actIdx {s j : ℕ} (hidx : actIdx s = some j)
    (hw : ((state s).node ((accPath s).take j)).witness = none) :
    appointAt s = some ((accPath s).take j) := by
  simp [appointAt, hidx, hw]

/-- `actIdx s = some j` with `witness = some w` implies `actNodeAt s` enumerates `w`. -/
theorem actNodeAt_of_actIdx {s j w : ℕ} (hidx : actIdx s = some j)
    (hw : ((state s).node ((accPath s).take j)).witness = some w) :
    actNodeAt s = some ((accPath s).take j, negIdx (j / 2), w) := by
  simp [actNodeAt, hidx, hw]

end Invariants

end TuringDegree.ThomasonLattice
