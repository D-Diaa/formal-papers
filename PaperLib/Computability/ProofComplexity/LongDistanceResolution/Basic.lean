module

public import PaperLib.Computability.ProofComplexity.RefutationSystem
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Reduction-Based QBF Resolution Calculi (`Q-Res` through `LQU⁺-Res`)

This module formalizes the hierarchy of reduction-based QBF resolution proof systems:
`Q-Res` (Kleine Büning–Karpinski–Flögel 1995), `QU-Res` (Van Gelder 2012), `LD-Q-Res`
(Balabanov–Jiang 2012), and `LQU-Res` / `LQU⁺-Res` (Balabanov–Widmer–Jiang 2014). Every calculus
is packaged as a Cook–Reckhow `QBFProofSystem` under standard Lean axioms, together with rule-set
p-simulations, refutational soundness and completeness, and closure under existential restrictions
(Beame–Kautz–Sabharwal naturalness).

## Main definitions

* `PaperLib.PrenexQBF.UnivEntry`, `PaperLib.PrenexQBF.LDClause`,
  `PaperLib.PrenexQBF.LDStep`, `PaperLib.PrenexQBF.LDMode`: universal literal polarities
  (including merged literals `u*`), long-distance clauses, inference steps, and the five calculus
  modes.
* `PaperLib.PrenexQBF.checkLDStepB`, `PaperLib.PrenexQBF.checkLDDerivB`: polynomial-time
  Boolean verifiers for reduction-based QBF resolution refutations.
* `PaperLib.PrenexQBF.qRes`, `PaperLib.PrenexQBF.quRes`,
  `PaperLib.PrenexQBF.ldQRes`, `PaperLib.PrenexQBF.lquRes`,
  `PaperLib.PrenexQBF.lquPlusRes`: Cook–Reckhow QBF proof systems.

## Main results

* `PaperLib.PrenexQBF.sound_checkLDDerivB`: refutational soundness of all five calculi.
* `PaperLib.PrenexQBF.complete_checkLDDerivB`: refutational completeness (via `Q-Res`).
* `PaperLib.PrenexQBF.psimulates_quRes_qRes`,
  `PaperLib.PrenexQBF.psimulates_ldQRes_qRes`,
  `PaperLib.PrenexQBF.psimulates_lquRes_quRes`,
  `PaperLib.PrenexQBF.psimulates_lquRes_ldQRes`,
  `PaperLib.PrenexQBF.psimulates_lquPlusRes_lquRes`: canonical p-simulation hierarchy.
* `PaperLib.PrenexQBF.isNatural_qRes`, `PaperLib.PrenexQBF.isNatural_quRes`,
  `PaperLib.PrenexQBF.isNatural_ldQRes`, `PaperLib.PrenexQBF.isNatural_lquRes`,
  `PaperLib.PrenexQBF.isNatural_lquPlusRes`: all five calculi are closed under existential
  restrictions and hence natural.

## References

* H. Kleine Büning, M. Karpinski, and A. Flögel, "Resolution for quantified Boolean formulas",
  *Information and Computation* 117(1):12–18, 1995, doi:10.1006/inco.1995.1025.
* A. Van Gelder, "Contributions to the theory of practical quantified Boolean formula solving",
  *Principles and Practice of Constraint Programming (CP 2012)*, LNCS 7514, pp. 647–663, 2012,
  doi:10.1007/978-3-642-33558-7_47.
* V. Balabanov and J.-H. R. Jiang, "Unified QBF certification and its applications",
  *Formal Methods in System Design* 41(1):45–65, 2012, doi:10.1007/s10703-012-0152-6.
* V. Balabanov, M. Widmer, and J.-H. R. Jiang, "QBF resolution systems and their proof
  complexities", *Theory and Applications of Satisfiability Testing (SAT 2014)*, LNCS 8561,
  pp. 154–170, 2014, doi:10.1007/978-3-319-09284-3_12.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Universal literal entries, long-distance clauses, steps, and modes -/

/-- Universal literal polarity in a long-distance QBF resolution clause: positive (`u`), negative
(`¬u`), or merged (`u*`). -/
inductive UnivEntry : Type where
  /-- Positive universal literal `u`. -/
  | pos
  /-- Negative universal literal `¬u`. -/
  | neg
  /-- Merged universal literal `u*`. -/
  | merged
  deriving DecidableEq

namespace UnivEntry

/-- Convert `UnivEntry` to `Option Bool` (`pos ↦ some true`, `neg ↦ some false`,
`merged ↦ none`). -/
@[expose] def toOptionBool : UnivEntry → Option Bool
  | .pos => some true
  | .neg => some false
  | .merged => none

/-- `toOptionBool .pos = some true`. -/
@[simp] theorem toOptionBool_pos : toOptionBool .pos = some true := rfl
/-- `toOptionBool .neg = some false`. -/
@[simp] theorem toOptionBool_neg : toOptionBool .neg = some false := rfl
/-- `toOptionBool .merged = none`. -/
@[simp] theorem toOptionBool_merged : toOptionBool .merged = none := rfl

/-- Convert `Option Bool` back to `UnivEntry`. -/
@[expose] def ofOptionBool : Option Bool → UnivEntry
  | some true => .pos
  | some false => .neg
  | none => .merged

/-- Left-inverse property `ofOptionBool (toOptionBool e) = e`. -/
theorem ofOptionBool_toOptionBool (e : UnivEntry) : ofOptionBool (toOptionBool e) = e := by
  cases e <;> rfl

/-- Right-inverse property `toOptionBool (ofOptionBool o) = o`. -/
theorem toOptionBool_ofOptionBool (o : Option Bool) : toOptionBool (ofOptionBool o) = o := by
  rcases o with _ | _ | _ <;> rfl

/-- Information ordering on universal literal entries (`e₁` refines `e₂` if equal or
`e₂ = merged`). -/
@[expose] def Refines (e₁ e₂ : UnivEntry) : Prop :=
  e₁ = e₂ ∨ e₂ = .merged

/-- Every entry refines itself. -/
@[simp] theorem refines_refl (e : UnivEntry) : e.Refines e := Or.inl rfl
/-- Every entry refines `.merged`. -/
@[simp] theorem refines_merged (e : UnivEntry) : e.Refines .merged := Or.inr rfl
/-- Only `.pos` refines `.pos`. -/
@[simp] theorem refines_pos_iff (e : UnivEntry) : e.Refines .pos ↔ e = .pos := by simp [Refines]
/-- Only `.neg` refines `.neg`. -/
@[simp] theorem refines_neg_iff (e : UnivEntry) : e.Refines .neg ↔ e = .neg := by simp [Refines]

/-- Boolean merge of two entries for the same universal variable. -/
@[expose] def combine (e₁ e₂ : UnivEntry) : UnivEntry :=
  if e₁ == e₂ && e₁ != .merged then e₁ else .merged

/-- `combine .pos .pos = .pos`. -/
@[simp] theorem combine_pos_pos : combine .pos .pos = .pos := rfl
/-- `combine .neg .neg = .neg`. -/
@[simp] theorem combine_neg_neg : combine .neg .neg = .neg := rfl
/-- `combine .pos .neg = .merged`. -/
@[simp] theorem combine_pos_neg : combine .pos .neg = .merged := rfl
/-- `combine .neg .pos = .merged`. -/
@[simp] theorem combine_neg_pos : combine .neg .pos = .merged := rfl
/-- `combine .merged e = .merged`. -/
@[simp] theorem combine_merged_left (e : UnivEntry) : combine .merged e = .merged := by
  cases e <;> rfl
/-- `combine .pos .merged = .merged`. -/
@[simp] theorem combine_pos_merged : combine .pos .merged = .merged := rfl
/-- `combine .neg .merged = .merged`. -/
@[simp] theorem combine_neg_merged : combine .neg .merged = .merged := rfl

/-- Whether two entries of the same universal variable agree on a single non-merged polarity. -/
@[expose] def sameSingle (e₁ e₂ : UnivEntry) : Bool :=
  e₁ == e₂ && e₁ != .merged

/-- `sameSingle .pos .pos = true`. -/
@[simp] theorem sameSingle_pos_pos : sameSingle .pos .pos = true := rfl
/-- `sameSingle .neg .neg = true`. -/
@[simp] theorem sameSingle_neg_neg : sameSingle .neg .neg = true := rfl
/-- `sameSingle .pos .neg = false`. -/
@[simp] theorem sameSingle_pos_neg : sameSingle .pos .neg = false := rfl
/-- `sameSingle .neg .pos = false`. -/
@[simp] theorem sameSingle_neg_pos : sameSingle .neg .pos = false := rfl
/-- `sameSingle .merged e = false`. -/
@[simp] theorem sameSingle_merged_left (e : UnivEntry) : sameSingle .merged e = false := by
  cases e <;> rfl
/-- `sameSingle .pos .merged = false`. -/
@[simp] theorem sameSingle_pos_merged : sameSingle .pos .merged = false := rfl
/-- `sameSingle .neg .merged = false`. -/
@[simp] theorem sameSingle_neg_merged : sameSingle .neg .merged = false := rfl

end UnivEntry

instance : Finite UnivEntry :=
  Finite.of_surjective UnivEntry.ofOptionBool fun e ↦
    ⟨e.toOptionBool, UnivEntry.ofOptionBool_toOptionBool e⟩

/-- Injective bit-string encoding of `UnivEntry` via `encOption encBool`. -/
@[expose] def encUnivEntry : UnivEntry ↪ List Bool :=
  (⟨UnivEntry.toOptionBool, fun a b h ↦ by
    have := congrArg UnivEntry.ofOptionBool h
    simpa only [UnivEntry.ofOptionBool_toOptionBool] using this⟩ :
    UnivEntry ↪ Option Bool).trans (encOption encBool)

/-- Total polynomial-degree decoder for `encUnivEntry`. -/
def univEntryDecoder : Decoder encUnivEntry :=
  (Decoder.option Decoder.bool).map UnivEntry.ofOptionBool UnivEntry.toOptionBool
    UnivEntry.ofOptionBool_toOptionBool
    (fun a ↦ congrArg (encOption encBool) (UnivEntry.toOptionBool_ofOptionBool a))

/-- Bit-length bound for `encUnivEntry`. -/
theorem length_encUnivEntry_le (e : UnivEntry) : (encUnivEntry e).length ≤ 2 := by
  change (encOption encBool e.toOptionBool).length ≤ 2
  cases e <;> simp [encBool_apply]

/-- A long-distance QBF resolution clause pairing existential literals `eLits` with universal
literal entries `uLits` (supporting `u`, `¬u`, and merged `u*`). -/
@[ext]
structure LDClause where
  /-- Existential literals `(x, b)`. -/
  eLits : Clause ℕ
  /-- Universal literal entries `(u, e)`. -/
  uLits : List (ℕ × UnivEntry)
  deriving DecidableEq

namespace LDClause

/-- The empty long-distance clause `□`. -/
@[expose] def empty : LDClause :=
  ⟨[], []⟩

/-- Existential literals of `LDClause.empty`. -/
@[simp] theorem empty_eLits : empty.eLits = [] := rfl
/-- Universal literals of `LDClause.empty`. -/
@[simp] theorem empty_uLits : empty.uLits = [] := rfl

/-- Lookup the entry of universal variable `u` in `C.uLits`. -/
@[expose] def uLookup (C : LDClause) (u : ℕ) : Option UnivEntry :=
  (C.uLits.find? fun p ↦ p.1 == u).map Prod.snd

/-- `uLookup` depends only on `uLits`. -/
theorem uLookup_congr {C₁ C₂ : LDClause} {u : ℕ} (h : C₁.uLits = C₂.uLits) :
    C₁.uLookup u = C₂.uLookup u := by
  simp [uLookup, h]

/-- Recover the `List.find?` witness from `uLookup`. -/
theorem find?_eq_some_of_uLookup_eq_some {us : List (ℕ × UnivEntry)} {u : ℕ} {e : UnivEntry}
    (h : (LDClause.mk [] us).uLookup u = some e) :
    us.find? (fun q ↦ q.1 == u) = some (u, e) := by
  unfold uLookup at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨q1, q2⟩, hqf, hqe⟩ := h
  have hqu : q1 = u := beq_iff_eq.1 (by simpa using List.find?_some hqf)
  dsimp only at hqe; subst hqu hqe; exact hqf

/-- Subclause relation `D ⊆_LD C`: every existential literal of `D` appears in `C`, and every
universal literal `(u, e)` of `D` is refined by `C.uLookup u`. -/
@[expose] def Subclause (D C : LDClause) : Prop :=
  (∀ l ∈ D.eLits, l ∈ C.eLits) ∧
    ∀ p ∈ D.uLits, ∃ e', C.uLookup p.1 = some e' ∧ p.2.Refines e'

end LDClause

/-- Injective bit-string encoding of `LDClause`. -/
@[expose] def encLDClause : LDClause ↪ List Bool :=
  (⟨fun C ↦ (C.eLits, C.uLits), fun a b h ↦ by cases a; cases b; simp_all⟩ :
    LDClause ↪ Clause ℕ × List (ℕ × UnivEntry)).trans
    (encPair (encClause encNat) (encList (encPair encNat encUnivEntry)))

/-- Total polynomial-degree decoder for `encLDClause`. -/
def ldClauseDecoder : Decoder encLDClause :=
  ((Decoder.list (Decoder.nat.pair Decoder.bool)).pair
    (Decoder.list (Decoder.nat.pair univEntryDecoder))).map
    (fun p ↦ LDClause.mk p.1 p.2) (fun C ↦ (C.eLits, C.uLits))
    (fun C ↦ by cases C; rfl) (fun _ ↦ rfl)

/-- Reading `LDClause.eLits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ldClause_eLits {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LDClause} (hf : ComputableInPolyTime f encIn encLDClause) :
    ComputableInPolyTime (fun x ↦ (f x).eLits) encIn (encClause encNat) :=
  ((fst (encClause encNat) (encList (encPair encNat encUnivEntry))).comp
    (of_eq (f := fun C : LDClause ↦ (C.eLits, C.uLits)) (encIn := encLDClause)
      (encOut := encPair (encClause encNat) (encList (encPair encNat encUnivEntry)))
      fun _ ↦ rfl)).comp hf

/-- Reading `LDClause.uLits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ldClause_uLits {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → LDClause} (hf : ComputableInPolyTime f encIn encLDClause) :
    ComputableInPolyTime (fun x ↦ (f x).uLits) encIn (encList (encPair encNat encUnivEntry)) :=
  ((snd (encClause encNat) (encList (encPair encNat encUnivEntry))).comp
    (of_eq (f := fun C : LDClause ↦ (C.eLits, C.uLits)) (encIn := encLDClause)
      (encOut := encPair (encClause encNat) (encList (encPair encNat encUnivEntry)))
      fun _ ↦ rfl)).comp hf

/-- Constructing an `LDClause` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ldClause_mk {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → Clause ℕ} {u : γ → List (ℕ × UnivEntry)}
    (he : ComputableInPolyTime e encIn (encClause encNat))
    (hu : ComputableInPolyTime u encIn (encList (encPair encNat encUnivEntry))) :
    ComputableInPolyTime (fun x ↦ LDClause.mk (e x) (u x)) encIn encLDClause :=
  (he.prod hu).of_enc_eq fun _ ↦ rfl

/-- Justification step for a line in a reduction-based QBF resolution derivation. -/
inductive LDStep : Type where
  /-- Axiom clause `Φ.matrix[idx]`. -/
  | axiomIdx (idx : ℕ)
  /-- Universal reduction dropping variable `u` from earlier line `i`. -/
  | univRed (i u : ℕ)
  /-- Resolution of earlier lines `i₁` and `i₂` on pivot variable `pivot`. -/
  | res (i₁ i₂ pivot : ℕ)
  deriving DecidableEq

/-- Representation of `LDStep` as nested sums for bit-string encoding. -/
@[expose] def LDStep.toSum : LDStep → ℕ ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ))
  | .axiomIdx idx => .inl idx
  | .univRed i u => .inr (.inl (i, u))
  | .res i₁ i₂ pivot => .inr (.inr ((i₁, i₂), pivot))

/-- Inverse map reconstructing `LDStep` from its sum representation. -/
@[expose] def LDStep.ofSum : ℕ ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ)) → LDStep
  | .inl idx => .axiomIdx idx
  | .inr (.inl (i, u)) => .univRed i u
  | .inr (.inr ((i₁, i₂), pivot)) => .res i₁ i₂ pivot

private theorem LDStep.ofSum_toSum (s : LDStep) : LDStep.ofSum (LDStep.toSum s) = s := by
  cases s <;> rfl

private theorem LDStep.toSum_ofSum (s : ℕ ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ))) :
    LDStep.toSum (LDStep.ofSum s) = s := by
  rcases s with _ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Encoding for the sum representation of `LDStep`. -/
abbrev encLDStepSum : (ℕ ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ))) ↪ List Bool :=
  encSum encNat (encSum (encPair encNat encNat) (encPair (encPair encNat encNat) encNat))

/-- Injective bit-string encoding of `LDStep`. -/
@[expose] def encLDStep : LDStep ↪ List Bool :=
  (⟨LDStep.toSum, fun a b h ↦ by
    have := congrArg LDStep.ofSum h
    simpa only [LDStep.ofSum_toSum] using this⟩ :
    LDStep ↪ ℕ ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ))).trans encLDStepSum

/-- Total polynomial-degree decoder for `encLDStep`. -/
def ldStepDecoder : Decoder encLDStep :=
  (Decoder.nat.sum ((Decoder.nat.pair Decoder.nat).sum
    ((Decoder.nat.pair Decoder.nat).pair Decoder.nat))).map
    LDStep.ofSum LDStep.toSum LDStep.ofSum_toSum
    (fun a ↦ congrArg encLDStepSum (LDStep.toSum_ofSum a))

/-- Bit-length of `encLDStep (.axiomIdx a)`. -/
@[simp] theorem length_encLDStep_axiomIdx (a : ℕ) :
    (encLDStep (.axiomIdx a)).length = (encNat a).length + 1 := by
  change (encLDStepSum (.inl a)).length = _; simp only [encLDStepSum, length_encSum]; rfl

/-- Bit-length of `encLDStep (.univRed i u)`. -/
@[simp] theorem length_encLDStep_univRed (i u : ℕ) :
    (encLDStep (.univRed i u)).length = 2 * (encNat i).length + (encNat u).length + 3 := by
  change (encLDStepSum (.inr (.inl (i, u)))).length = _
  simp only [encLDStepSum, length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair]; omega

/-- Bit-length of `encLDStep (.res i₁ i₂ piv)`. -/
@[simp] theorem length_encLDStep_res (i₁ i₂ piv : ℕ) :
    (encLDStep (.res i₁ i₂ piv)).length =
      4 * (encNat i₁).length + 2 * (encNat i₂).length + (encNat piv).length + 5 := by
  change (encLDStepSum (.inr (.inr ((i₁, i₂), piv)))).length = _
  simp only [encLDStepSum, length_encSum, Sum.elim_inr, length_encPair]; omega

/-- Encoding of a derivation entry `LDClause × LDStep`. -/
abbrev encLDEntry : (LDClause × LDStep) ↪ List Bool :=
  encPair encLDClause encLDStep

/-- Total decoder for a derivation entry `LDClause × LDStep`. -/
def ldEntryDecoder : Decoder encLDEntry :=
  ldClauseDecoder.pair ldStepDecoder

/-- The five canonical reduction-based QBF resolution proof systems. -/
inductive LDMode : Type where
  /-- Kleine Büning–Karpinski–Flögel `Q-Res`: existential pivots only, no merging. -/
  | qRes
  /-- Van Gelder `QU-Res`: existential and universal pivots, no merging. -/
  | quRes
  /-- Balabanov–Jiang `LD-Q-Res`: existential pivots with long-distance merging. -/
  | ldQRes
  /-- Balabanov–Widmer–Jiang `LQU-Res`: `LD-Q-Res` plus non-merging universal pivots. -/
  | lquRes
  /-- Balabanov–Widmer–Jiang `LQU⁺-Res`: `LD-Q-Res` plus merging universal pivots. -/
  | lquPlusRes
  deriving DecidableEq

namespace LDMode

/-- Whether `mode` allows resolving on universal variables. -/
@[expose] def allowsUnivPivot : LDMode → Bool
  | .quRes | .lquRes | .lquPlusRes => true
  | .qRes | .ldQRes => false

/-- `allowsUnivPivot .qRes = false`. -/
@[simp] theorem allowsUnivPivot_qRes : allowsUnivPivot .qRes = false := rfl
/-- `allowsUnivPivot .quRes = true`. -/
@[simp] theorem allowsUnivPivot_quRes : allowsUnivPivot .quRes = true := rfl
/-- `allowsUnivPivot .ldQRes = false`. -/
@[simp] theorem allowsUnivPivot_ldQRes : allowsUnivPivot .ldQRes = false := rfl
/-- `allowsUnivPivot .lquRes = true`. -/
@[simp] theorem allowsUnivPivot_lquRes : allowsUnivPivot .lquRes = true := rfl
/-- `allowsUnivPivot .lquPlusRes = true`. -/
@[simp] theorem allowsUnivPivot_lquPlusRes : allowsUnivPivot .lquPlusRes = true := rfl

/-- Whether `mode` allows long-distance merging on existential pivots. -/
@[expose] def allowsExistMerge : LDMode → Bool
  | .ldQRes | .lquRes | .lquPlusRes => true
  | .qRes | .quRes => false

/-- `allowsExistMerge .qRes = false`. -/
@[simp] theorem allowsExistMerge_qRes : allowsExistMerge .qRes = false := rfl
/-- `allowsExistMerge .quRes = false`. -/
@[simp] theorem allowsExistMerge_quRes : allowsExistMerge .quRes = false := rfl
/-- `allowsExistMerge .ldQRes = true`. -/
@[simp] theorem allowsExistMerge_ldQRes : allowsExistMerge .ldQRes = true := rfl
/-- `allowsExistMerge .lquRes = true`. -/
@[simp] theorem allowsExistMerge_lquRes : allowsExistMerge .lquRes = true := rfl
/-- `allowsExistMerge .lquPlusRes = true`. -/
@[simp] theorem allowsExistMerge_lquPlusRes : allowsExistMerge .lquPlusRes = true := rfl

/-- Whether `mode` allows long-distance merging on universal pivots. -/
@[expose] def allowsUnivMerge : LDMode → Bool
  | .lquPlusRes => true
  | .qRes | .quRes | .ldQRes | .lquRes => false

/-- `allowsUnivMerge .qRes = false`. -/
@[simp] theorem allowsUnivMerge_qRes : allowsUnivMerge .qRes = false := rfl
/-- `allowsUnivMerge .quRes = false`. -/
@[simp] theorem allowsUnivMerge_quRes : allowsUnivMerge .quRes = false := rfl
/-- `allowsUnivMerge .ldQRes = false`. -/
@[simp] theorem allowsUnivMerge_ldQRes : allowsUnivMerge .ldQRes = false := rfl
/-- `allowsUnivMerge .lquRes = false`. -/
@[simp] theorem allowsUnivMerge_lquRes : allowsUnivMerge .lquRes = false := rfl
/-- `allowsUnivMerge .lquPlusRes = true`. -/
@[simp] theorem allowsUnivMerge_lquPlusRes : allowsUnivMerge .lquPlusRes = true := rfl

end LDMode

/-! ### Boolean verifiers and polynomial-time computability -/

/-- Boolean check that a propositional clause contains no complementary literal pair `(v, b)` and
`(v, !b)`. -/
@[expose] def clauseNonTautB (c : Clause ℕ) : Bool :=
  !(c.any fun l ↦ decide ((l.1, !l.2) ∈ c))

/-- `clauseNonTautB c = true` iff `c` contains no complementary pair of literals. -/
theorem clauseNonTautB_eq_true_iff (c : Clause ℕ) :
    clauseNonTautB c = true ↔ ∀ l ∈ c, (l.1, !l.2) ∉ c := by
  simp [clauseNonTautB]

/-- The empty clause is non-tautological. -/
@[simp] theorem clauseNonTautB_nil : clauseNonTautB [] = true := rfl

/-- Boolean check that `us` has all keys in `Φ.univVars` and no duplicate universal keys. -/
@[expose] def uLitsWfB (Φ : PCNF) (us : List (ℕ × UnivEntry)) : Bool :=
  us.all (fun p ↦ decide (p.1 ∈ Φ.univVars)) && PCNF.nodupNatB (us.map Prod.fst)

/-- The empty universal literal list is well-formed. -/
@[simp] theorem uLitsWfB_nil (Φ : PCNF) : uLitsWfB Φ [] = true := rfl

/-- `uLitsWfB` depends only on `Φ.univVars`. -/
theorem uLitsWfB_congr_univVars {Φ Ψ : PCNF} {us : List (ℕ × UnivEntry)}
    (h : Φ.univVars = Ψ.univVars) : uLitsWfB Φ us = uLitsWfB Ψ us := by
  simp [uLitsWfB, h]

/-- Boolean well-formedness check for an `LDClause` over `Φ`. -/
@[expose] def ldClauseWfB (Φ : PCNF) (C : LDClause) : Bool :=
  C.eLits.all (fun l ↦ decide (l.1 ∈ Φ.existVars)) &&
    clauseNonTautB C.eLits &&
    uLitsWfB Φ C.uLits

/-- Characterization of `ldClauseWfB Φ C = true`. -/
theorem ldClauseWfB_eq_true_iff {Φ : PCNF} {C : LDClause} :
    ldClauseWfB Φ C = true ↔
      (∀ l ∈ C.eLits, l.1 ∈ Φ.existVars) ∧ clauseNonTautB C.eLits = true ∧
        uLitsWfB Φ C.uLits = true := by
  simp [ldClauseWfB, and_assoc]

/-- The empty `LDClause` is well-formed. -/
@[simp] theorem ldClauseWfB_empty (Φ : PCNF) : ldClauseWfB Φ LDClause.empty = true := rfl

/-- Extract the canonical `LDClause` of a matrix clause `A` in `Φ`. -/
@[expose] def axiomLDClause (Φ : PCNF) (A : Clause ℕ) : LDClause where
  eLits := (A.filter fun l ↦ decide (l.1 ∈ Φ.existVars)).eraseDupsBy (· == ·)
  uLits := ((A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
    fun l ↦ (l.1, if l.2 then .pos else .neg)).eraseDupsBy (fun p q ↦ p.1 == q.1)

/-- Existential literals of `axiomLDClause Φ A`. -/
@[simp] theorem axiomLDClause_eLits (Φ : PCNF) (A : Clause ℕ) :
    (axiomLDClause Φ A).eLits =
      (A.filter fun l ↦ decide (l.1 ∈ Φ.existVars)).eraseDupsBy (· == ·) := rfl

/-- Universal literals of `axiomLDClause Φ A`. -/
@[simp] theorem axiomLDClause_uLits (Φ : PCNF) (A : Clause ℕ) :
    (axiomLDClause Φ A).uLits =
      ((A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
        fun l ↦ (l.1, if l.2 then .pos else .neg)).eraseDupsBy (fun p q ↦ p.1 == q.1) := rfl

/-- `axiomLDClause Φ [] = LDClause.empty`. -/
@[simp] theorem axiomLDClause_nil (Φ : PCNF) : axiomLDClause Φ [] = LDClause.empty := rfl

/-- Combine two universal literal lists, merging entries on shared keys via `UnivEntry.combine`. -/
@[expose] def mergeULitsResult (u₁ u₂ : List (ℕ × UnivEntry)) : List (ℕ × UnivEntry) :=
  (u₁.map fun p ↦
    match u₂.find? (fun q ↦ q.1 == p.1) with
    | none => p
    | some q => (p.1, p.2.combine q.2)) ++
  u₂.filter (fun q ↦ !(u₁.any fun p ↦ p.1 == q.1))

/-- Definitional formula for `mergeULitsResult`. -/
theorem mergeULitsResult_eq (u₁ u₂ : List (ℕ × UnivEntry)) :
    mergeULitsResult u₁ u₂ =
      (u₁.map fun p ↦
        match u₂.find? (fun q ↦ q.1 == p.1) with
        | none => p
        | some q => (p.1, p.2.combine q.2)) ++
      u₂.filter (fun q ↦ !(u₁.any fun p ↦ p.1 == q.1)) := rfl

/-- `mergeULitsResult [] u = u`. -/
@[simp] theorem mergeULitsResult_nil_left (u : List (ℕ × UnivEntry)) :
    mergeULitsResult [] u = u := by
  simp [mergeULitsResult]

/-- Check that every shared universal variable in `u₁, u₂` either keeps a single non-merged polarity
or is permitted to merge by `allowMerge` and `canMerge`. -/
@[expose] def mergeULitsOkB (allowMerge : Bool) (canMerge : ℕ → Bool)
    (u₁ u₂ : List (ℕ × UnivEntry)) : Bool :=
  u₁.all fun p ↦
    match u₂.find? (fun q ↦ q.1 == p.1) with
    | none => true
    | some q => p.2.sameSingle q.2 || (allowMerge && canMerge p.1)

/-- Characterization of `mergeULitsOkB allowMerge canMerge u₁ u₂ = true`. -/
theorem mergeULitsOkB_eq_true_iff {allowMerge : Bool} {canMerge : ℕ → Bool}
    {u₁ u₂ : List (ℕ × UnivEntry)} :
    mergeULitsOkB allowMerge canMerge u₁ u₂ = true ↔
      ∀ p ∈ u₁, ∀ q, u₂.find? (fun r ↦ r.1 == p.1) = some q →
        p.2.sameSingle q.2 = true ∨ (allowMerge = true ∧ canMerge p.1 = true) := by
  simp only [mergeULitsOkB, List.all_eq_true]
  constructor
  · intro h p hp q hq; simpa [hq] using h p hp
  · intro h p hp
    cases hf : u₂.find? (fun r ↦ r.1 == p.1) with
    | none => rfl
    | some q => simpa using h p hp q hf

/-- `mergeULitsOkB` holds trivially when `u₁ = []`. -/
@[simp] theorem mergeULitsOkB_nil_left (allowMerge : Bool) (canMerge : ℕ → Bool)
    (u : List (ℕ × UnivEntry)) : mergeULitsOkB allowMerge canMerge [] u = true := rfl

/-- Boolean verifier for a single line `entry = (C, step)` at position `idx` in `ls`. -/
@[expose] def checkLDStepB (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep)) (idx : ℕ)
    (entry : LDClause × LDStep) : Bool :=
  let C := entry.1
  ldClauseWfB Φ C &&
  match entry.2 with
  | .axiomIdx aIdx =>
    let A := Φ.matrix.getD aIdx []
    decide (aIdx < Φ.matrix.length) &&
      clauseNonTautB A &&
      decide (C = axiomLDClause Φ A)
  | .univRed i u =>
    let C₁ := (ls.getD i (LDClause.empty, .axiomIdx 0)).1
    decide (i < idx) &&
      decide (u ∈ Φ.univVars) &&
      C₁.uLits.any (fun p ↦ p.1 == u) &&
      C₁.eLits.all (fun l ↦ !Φ.precedesB u l.1) &&
      decide (C.eLits = C₁.eLits) &&
      decide (C.uLits = C₁.uLits.filter fun p ↦ p.1 != u)
  | .res i₁ i₂ pivot =>
    let C₁ := (ls.getD i₁ (LDClause.empty, .axiomIdx 0)).1
    let C₂ := (ls.getD i₂ (LDClause.empty, .axiomIdx 0)).1
    decide (i₁ < idx) && decide (i₂ < idx) &&
      if decide (pivot ∈ Φ.existVars) then
        decide ((pivot, true) ∈ C₁.eLits) &&
          decide ((pivot, false) ∈ C₂.eLits) &&
          decide (C.eLits =
            (C₁.eLits.filter (· != (pivot, true)) ++
              C₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)) &&
          mergeULitsOkB mode.allowsExistMerge (fun u ↦ Φ.precedesB pivot u) C₁.uLits C₂.uLits &&
          decide (C.uLits = mergeULitsResult C₁.uLits C₂.uLits)
      else if decide (pivot ∈ Φ.univVars) then
        let u₁ := C₁.uLits.filter fun p ↦ p.1 != pivot
        let u₂ := C₂.uLits.filter fun p ↦ p.1 != pivot
        mode.allowsUnivPivot &&
          decide (C₁.uLookup pivot = some .pos) &&
          decide (C₂.uLookup pivot = some .neg) &&
          decide (C.eLits = (C₁.eLits ++ C₂.eLits).eraseDupsBy (· == ·)) &&
          mergeULitsOkB mode.allowsUnivMerge
            (fun w ↦ decide (Φ.vars.idxOf pivot < Φ.vars.idxOf w)) u₁ u₂ &&
          decide (C.uLits = mergeULitsResult u₁ u₂)
      else false

/-- Step-check equation for `.axiomIdx`. -/
theorem checkLDStepB_axiomIdx (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep))
    (idx : ℕ) (C : LDClause) (aIdx : ℕ) :
    checkLDStepB mode Φ ls idx (C, .axiomIdx aIdx) =
      (ldClauseWfB Φ C && (decide (aIdx < Φ.matrix.length) &&
        clauseNonTautB (Φ.matrix.getD aIdx []) &&
        decide (C = axiomLDClause Φ (Φ.matrix.getD aIdx [])))) := rfl

/-- Step-check equation for `.univRed`. -/
theorem checkLDStepB_univRed (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep))
    (idx : ℕ) (C : LDClause) (i u : ℕ) :
    checkLDStepB mode Φ ls idx (C, .univRed i u) =
      (ldClauseWfB Φ C &&
        (let C₁ := (ls.getD i (LDClause.empty, .axiomIdx 0)).1
         decide (i < idx) && decide (u ∈ Φ.univVars) &&
           C₁.uLits.any (fun p ↦ p.1 == u) && C₁.eLits.all (fun l ↦ !Φ.precedesB u l.1) &&
           decide (C.eLits = C₁.eLits) &&
           decide (C.uLits = C₁.uLits.filter fun p ↦ p.1 != u))) := rfl

/-- Step-check equation for `.res`. -/
theorem checkLDStepB_res (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep))
    (idx : ℕ) (C : LDClause) (i₁ i₂ pivot : ℕ) :
    checkLDStepB mode Φ ls idx (C, .res i₁ i₂ pivot) =
      (ldClauseWfB Φ C &&
        (let C₁ := (ls.getD i₁ (LDClause.empty, .axiomIdx 0)).1
         let C₂ := (ls.getD i₂ (LDClause.empty, .axiomIdx 0)).1
         decide (i₁ < idx) && decide (i₂ < idx) &&
           if decide (pivot ∈ Φ.existVars) then
             decide ((pivot, true) ∈ C₁.eLits) && decide ((pivot, false) ∈ C₂.eLits) &&
               decide (C.eLits = (C₁.eLits.filter (· != (pivot, true)) ++
                 C₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)) &&
               mergeULitsOkB mode.allowsExistMerge (fun u ↦ Φ.precedesB pivot u)
                 C₁.uLits C₂.uLits &&
               decide (C.uLits = mergeULitsResult C₁.uLits C₂.uLits)
           else if decide (pivot ∈ Φ.univVars) then
             let u₁ := C₁.uLits.filter fun p ↦ p.1 != pivot
             let u₂ := C₂.uLits.filter fun p ↦ p.1 != pivot
             mode.allowsUnivPivot && decide (C₁.uLookup pivot = some .pos) &&
               decide (C₂.uLookup pivot = some .neg) &&
               decide (C.eLits = (C₁.eLits ++ C₂.eLits).eraseDupsBy (· == ·)) &&
               mergeULitsOkB mode.allowsUnivMerge
                 (fun w ↦ decide (Φ.vars.idxOf pivot < Φ.vars.idxOf w)) u₁ u₂ &&
               decide (C.uLits = mergeULitsResult u₁ u₂)
           else false)) := rfl

/-- Boolean verifier for an `LDMode` refutation of `Φ`: `Φ` is well-formed, `ls` is nonempty, every
line passes `checkLDStepB`, and the last line has clause `LDClause.empty`. -/
@[expose] def checkLDDerivB (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep)) : Bool :=
  Φ.wellFormedB &&
    !ls.isEmpty &&
    (ls.zipIdx.all fun p ↦ checkLDStepB mode Φ ls p.2 p.1) &&
    decide ((ls.getD (ls.length - 1) (LDClause.empty, .axiomIdx 0)).1 = LDClause.empty)

/-- `clauseNonTautB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_clauseNonTautB :
    ComputableInPolyTime clauseNonTautB (encClause encNat) encBool := by
  unfold clauseNonTautB
  have htest : ComputableInPolyTime
      (fun p : Clause ℕ × Literal ℕ ↦ decide ((p.2.1, !p.2.2) ∈ p.1))
      (encPair (encClause encNat) (encPair encNat encBool)) encBool := by
    have hl : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ ↦ (p.2.1, !p.2.2))
        (encPair (encClause encNat) (encPair encNat encBool)) (encPair encNat encBool) := by
      fun_prop
    exact (decide_mem (fst _ _) hl)
  exact bool_not.comp (anyWithInput id' htest)

/-- `uLitsWfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_uLitsWfB :
    ComputableInPolyTime (fun p : PCNF × List (ℕ × UnivEntry) ↦ uLitsWfB p.1 p.2)
      (encPair encPCNF (encList (encPair encNat encUnivEntry))) encBool := by
  unfold uLitsWfB
  have hall : ComputableInPolyTime
      (fun p : PCNF × List (ℕ × UnivEntry) ↦ p.2.all fun q ↦ decide (q.1 ∈ p.1.univVars))
      (encPair encPCNF (encList (encPair encNat encUnivEntry))) encBool :=
    allWithInput (snd _ _) (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst')
      (snd _ _).fst')
  have hnd : ComputableInPolyTime
      (fun p : PCNF × List (ℕ × UnivEntry) ↦ PCNF.nodupNatB (p.2.map Prod.fst))
      (encPair encPCNF (encList (encPair encNat encUnivEntry))) encBool := by
    have hmap : ComputableInPolyTime
        (fun p : PCNF × List (ℕ × UnivEntry) ↦ p.2.map Prod.fst)
        (encPair encPCNF (encList (encPair encNat encUnivEntry))) (encList encNat) :=
      mapWithInput (snd _ _) (snd _ _).fst'
    exact PCNF.computableInPolyTime_nodupNatB.comp hmap
  exact bool_and' hall hnd

/-- `ldClauseWfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ldClauseWfB :
    ComputableInPolyTime (fun p : PCNF × LDClause ↦ ldClauseWfB p.1 p.2)
      (encPair encPCNF encLDClause) encBool := by
  unfold ldClauseWfB
  have he : ComputableInPolyTime
      (fun p : PCNF × LDClause ↦ p.2.eLits.all fun l ↦ decide (l.1 ∈ p.1.existVars))
      (encPair encPCNF encLDClause) encBool :=
    allWithInput (computableInPolyTime_ldClause_eLits (snd _ _))
      (decide_mem (PCNF.computableInPolyTime_existVars.comp (fst _ _).fst') (snd _ _).fst')
  have hnt : ComputableInPolyTime (fun p : PCNF × LDClause ↦ clauseNonTautB p.2.eLits)
      (encPair encPCNF encLDClause) encBool := by fun_prop
  have hu : ComputableInPolyTime (fun p : PCNF × LDClause ↦ uLitsWfB p.1 p.2.uLits)
      (encPair encPCNF encLDClause) encBool := by fun_prop
  exact bool_and' (bool_and' he hnt) hu

/-- `axiomLDClause` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_axiomLDClause :
    ComputableInPolyTime (fun p : PCNF × Clause ℕ ↦ axiomLDClause p.1 p.2)
      (encPair encPCNF (encClause encNat)) encLDClause := by
  unfold axiomLDClause
  have hfe : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦ p.2.filter fun l ↦ decide (l.1 ∈ p.1.existVars))
      (encPair encPCNF (encClause encNat)) (encClause encNat) :=
    filterWithInput (snd _ _)
      (decide_mem (PCNF.computableInPolyTime_existVars.comp (fst _ _).fst') (snd _ _).fst')
  have he : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        (p.2.filter fun l ↦ decide (l.1 ∈ p.1.existVars)).eraseDupsBy (· == ·))
      (encPair encPCNF (encClause encNat)) (encClause encNat) :=
    eraseDupsByWithInput hfe (beq (fst _ _).snd' (snd _ _))
  have hfu : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦ p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars))
      (encPair encPCNF (encClause encNat)) (encClause encNat) :=
    filterWithInput (snd _ _)
      (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst') (snd _ _).fst')
  have hmu : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        (p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars)).map
          fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
      (encPair encPCNF (encClause encNat)) (encList (encPair encNat encUnivEntry)) := by
    have hpair : ComputableInPolyTime
        (fun q : (PCNF × Clause ℕ) × Literal ℕ ↦
          (q.2.1, if q.2.2 then UnivEntry.pos else UnivEntry.neg))
        (encPair (encPair encPCNF (encClause encNat)) (encPair encNat encBool))
        (encPair encNat encUnivEntry) :=
      (snd _ _).fst'.prod ((snd _ _).snd'.ite' (const UnivEntry.pos) (const UnivEntry.neg))
    exact mapWithInput hfu hpair
  have hu : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        ((p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars)).map
          fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg)).eraseDupsBy
          (fun a b ↦ a.1 == b.1))
      (encPair encPCNF (encClause encNat)) (encList (encPair encNat encUnivEntry)) :=
    eraseDupsByWithInput hmu (beq (fst _ _).snd'.fst' (snd _ _).fst')
  exact computableInPolyTime_ldClause_mk he hu

/-- `LDClause.uLookup` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_uLookup :
    ComputableInPolyTime (fun p : LDClause × ℕ ↦ p.1.uLookup p.2)
      (encPair encLDClause encNat) (encOption encUnivEntry) := by
  unfold LDClause.uLookup
  have hfind : ComputableInPolyTime
      (fun p : LDClause × ℕ ↦ p.1.uLits.find? fun q ↦ q.1 == p.2)
      (encPair encLDClause encNat) (encOption (encPair encNat encUnivEntry)) :=
    findWithInput (computableInPolyTime_ldClause_uLits (fst _ _))
      (beq (snd _ _).fst' (fst _ _).snd')
  exact optionMapWithInput hfind ((snd encNat encUnivEntry).comp (snd _ _))

private def mergeULitOne (p : List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) (r : ℕ × UnivEntry) :
    ℕ × UnivEntry :=
  match p.2.find? (fun q ↦ q.1 == r.1) with
  | none => r
  | some q => (r.1, r.2.combine q.2)

private theorem computableInPolyTime_mergeULitOne :
    ComputableInPolyTime
      (fun r : (List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) × (ℕ × UnivEntry) ↦
        mergeULitOne r.1 r.2)
      (encPair (encPair (encList (encPair encNat encUnivEntry))
          (encList (encPair encNat encUnivEntry))) (encPair encNat encUnivEntry))
      (encPair encNat encUnivEntry) := by
  let encU := encPair encNat encUnivEntry
  let encUL := encList encU
  let encR := encPair (encPair encUL encUL) encU
  have hcomb : ComputableInPolyTime (fun p : UnivEntry × UnivEntry ↦ p.1.combine p.2)
      (encPair encUnivEntry encUnivEntry) encUnivEntry := of_finite _
  have hfind : ComputableInPolyTime
      (fun r : (List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) × (ℕ × UnivEntry) ↦
        r.1.2.find? fun q ↦ q.1 == r.2.1)
      encR (encOption encU) :=
    findWithInput (fst (encPair encUL encUL) encU).snd'
      (beq (snd encR encU).fst' (fst encR encU).snd'.fst')
  have hnone : ComputableInPolyTime
      (fun r : (List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) × (ℕ × UnivEntry) ↦ r.2)
      encR encU := snd (encPair encUL encUL) encU
  have hbody : ComputableInPolyTime
      (fun s : ((List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) × (ℕ × UnivEntry)) ×
          (ℕ × UnivEntry) ↦
        (s.1.2.1, s.1.2.2.combine s.2.2))
      (encPair encR encU) encU :=
    (fst encR encU).snd'.fst'.prod
      (hcomb.comp ((fst encR encU).snd'.snd'.prod (snd encR encU).snd'))
  exact (optionElimWithInput (body := fun r q ↦ (r.2.1, r.2.2.combine q.2))
    hfind hnone hbody).of_enc_eq fun r ↦ by
    unfold mergeULitOne
    cases r.1.2.find? (fun q ↦ q.1 == r.2.1) <;> rfl

/-- `mergeULitsResult` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mergeULitsResult :
    ComputableInPolyTime (fun p : List (ℕ × UnivEntry) × List (ℕ × UnivEntry) ↦
        mergeULitsResult p.1 p.2)
      (encPair (encList (encPair encNat encUnivEntry)) (encList (encPair encNat encUnivEntry)))
      (encList (encPair encNat encUnivEntry)) := by
  let encU := encPair encNat encUnivEntry
  let encUL := encList encU
  have hleft : ComputableInPolyTime
      (fun p : List (ℕ × UnivEntry) × List (ℕ × UnivEntry) ↦
        p.1.map fun r ↦ mergeULitOne p r)
      (encPair encUL encUL) encUL :=
    mapWithInput (f := mergeULitOne) (fst encUL encUL) computableInPolyTime_mergeULitOne
  have hnotMem : ComputableInPolyTime
      (fun r : (List (ℕ × UnivEntry) × List (ℕ × UnivEntry)) × (ℕ × UnivEntry) ↦
        !(r.1.1.any fun s ↦ s.1 == r.2.1))
      (encPair (encPair encUL encUL) encU) encBool :=
    bool_not.comp (anyWithInput (fst (encPair encUL encUL) encU).fst'
      (beq (snd _ _).fst' (fst _ _).snd'.fst'))
  have hright : ComputableInPolyTime
      (fun p : List (ℕ × UnivEntry) × List (ℕ × UnivEntry) ↦
        p.2.filter fun q ↦ !(p.1.any fun r ↦ r.1 == q.1))
      (encPair encUL encUL) encUL :=
    filterWithInput (snd encUL encUL) hnotMem
  exact ((listAppend encU).comp (hleft.prod hright)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_mergeULitsOkB_gen {γ : Type} {encIn : γ ↪ List Bool}
    {allowMerge : Bool} {canMerge : γ → ℕ → Bool}
    {u₁ u₂ : γ → List (ℕ × UnivEntry)}
    (hu1 : ComputableInPolyTime u₁ encIn (encList (encPair encNat encUnivEntry)))
    (hu2 : ComputableInPolyTime u₂ encIn (encList (encPair encNat encUnivEntry)))
    (hcm : ComputableInPolyTime (fun r : γ × ℕ ↦ canMerge r.1 r.2) (encPair encIn encNat) encBool) :
    ComputableInPolyTime (fun p : γ ↦ mergeULitsOkB allowMerge (canMerge p) (u₁ p) (u₂ p))
      encIn encBool := by
  let encU := encPair encNat encUnivEntry
  unfold mergeULitsOkB
  have hfind : ComputableInPolyTime (fun r : γ × (ℕ × UnivEntry) ↦
      (u₂ r.1).find? fun q ↦ q.1 == r.2.1) (encPair encIn encU) (encOption encU) :=
    findWithInput (hu2.comp (fst _ _)) (beq (snd _ _).fst' (fst _ _).snd'.fst')
  have hss : ComputableInPolyTime (fun p : UnivEntry × UnivEntry ↦ p.1.sameSingle p.2)
      (encPair encUnivEntry encUnivEntry) encBool := of_finite _
  have hbody : ComputableInPolyTime
      (fun s : (γ × (ℕ × UnivEntry)) × (ℕ × UnivEntry) ↦
        s.1.2.2.sameSingle s.2.2 || (allowMerge && canMerge s.1.1 s.1.2.1))
      (encPair (encPair encIn encU) encU) encBool :=
    bool_or' (hss.comp ((fst _ _).snd'.snd'.prod (snd _ _).snd'))
      (bool_and' (const allowMerge) (hcm.comp ((fst _ _).fst'.prod (fst _ _).snd'.fst')))
  have htest : ComputableInPolyTime
      (fun r : γ × (ℕ × UnivEntry) ↦
        match (u₂ r.1).find? fun q ↦ q.1 == r.2.1 with
        | none => true
        | some q => r.2.2.sameSingle q.2 || (allowMerge && canMerge r.1 r.2.1))
      (encPair encIn encU) encBool :=
    (optionElimWithInput (body := fun r q ↦
        r.2.2.sameSingle q.2 || (allowMerge && canMerge r.1 r.2.1))
      hfind (const true) hbody).of_enc_eq fun r ↦ by
      cases (u₂ r.1).find? (fun q ↦ q.1 == r.2.1) <;> rfl
  exact allWithInput hu1 htest

private abbrev LDStepCtx : Type :=
  (PCNF × List (LDClause × LDStep)) × ((LDClause × LDStep) × ℕ)

private abbrev LDResCtx : Type := LDStepCtx × ((ℕ × ℕ) × ℕ)

private def ldResStepB (mode : LDMode) (p : LDResCtx) : Bool :=
  let C₁ := (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1
  let C₂ := (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1
  decide (p.2.1.1 < p.1.2.2) && decide (p.2.1.2 < p.1.2.2) &&
    if decide (p.2.2 ∈ p.1.1.1.existVars) then
      decide ((p.2.2, true) ∈ C₁.eLits) && decide ((p.2.2, false) ∈ C₂.eLits) &&
        decide (p.1.2.1.1.eLits =
          (C₁.eLits.filter (· != (p.2.2, true)) ++
            C₂.eLits.filter (· != (p.2.2, false))).eraseDupsBy (· == ·)) &&
        mergeULitsOkB mode.allowsExistMerge (fun u ↦ p.1.1.1.precedesB p.2.2 u)
          C₁.uLits C₂.uLits &&
        decide (p.1.2.1.1.uLits = mergeULitsResult C₁.uLits C₂.uLits)
    else if decide (p.2.2 ∈ p.1.1.1.univVars) then
      let u₁ := C₁.uLits.filter fun r ↦ r.1 != p.2.2
      let u₂ := C₂.uLits.filter fun r ↦ r.1 != p.2.2
      mode.allowsUnivPivot && decide (C₁.uLookup p.2.2 = some .pos) &&
        decide (C₂.uLookup p.2.2 = some .neg) &&
        decide (p.1.2.1.1.eLits = (C₁.eLits ++ C₂.eLits).eraseDupsBy (· == ·)) &&
        mergeULitsOkB mode.allowsUnivMerge
          (fun w ↦ decide (p.1.1.1.vars.idxOf p.2.2 < p.1.1.1.vars.idxOf w)) u₁ u₂ &&
        decide (p.1.2.1.1.uLits = mergeULitsResult u₁ u₂)
    else false

private theorem computableInPolyTime_checkLDRes (mode : LDMode) :
    ComputableInPolyTime (ldResStepB mode)
      (encPair (encPair (encPair encPCNF (encList encLDEntry)) (encPair encLDEntry encUnary))
        (encPair (encPair encNat encNat) encNat)) encBool := by
  unfold ldResStepB
  let encLS := encList encLDEntry
  let encIn := encPair encPCNF encLS
  let encStepCtx := encPair encIn (encPair encLDEntry encUnary)
  let encP := encPair encStepCtx (encPair (encPair encNat encNat) encNat)
  have hΦ : ComputableInPolyTime (fun q : LDStepCtx ↦ q.1.1) encStepCtx encPCNF :=
    (fst _ _).fst'
  have hls : ComputableInPolyTime (fun q : LDStepCtx ↦ q.1.2) encStepCtx encLS :=
    (fst _ _).snd'
  have hC : ComputableInPolyTime (fun q : LDStepCtx ↦ q.2.1.1) encStepCtx encLDClause :=
    (snd _ _).fst'.fst'
  have hidxBin : ComputableInPolyTime (fun q : LDStepCtx ↦ q.2.2) encStepCtx encNat :=
    unary_to_binary.comp (snd _ _).snd'
  have hC1 : ComputableInPolyTime
      (fun p : LDResCtx ↦ (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1)
      encP encLDClause :=
    (fst encLDClause encLDStep).comp
      (listGetD_binary (LDClause.empty, .axiomIdx 0) (hls.comp (fst _ _)) (snd _ _).fst'.fst')
  have hC2 : ComputableInPolyTime
      (fun p : LDResCtx ↦ (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1)
      encP encLDClause :=
    (fst encLDClause encLDStep).comp
      (listGetD_binary (LDClause.empty, .axiomIdx 0) (hls.comp (fst _ _)) (snd _ _).fst'.snd')
  have hlt1 : ComputableInPolyTime _ encP encBool :=
    binary_lt.comp ((snd _ _).fst'.fst'.prod (hidxBin.comp (fst _ _)))
  have hlt2 : ComputableInPolyTime _ encP encBool :=
    binary_lt.comp ((snd _ _).fst'.snd'.prod (hidxBin.comp (fst _ _)))
  have hexMem : ComputableInPolyTime _ encP encBool :=
    decide_mem (PCNF.computableInPolyTime_existVars.comp (hΦ.comp (fst _ _))) (snd _ _).snd'
  have hunMem : ComputableInPolyTime _ encP encBool :=
    decide_mem (PCNF.computableInPolyTime_univVars.comp (hΦ.comp (fst _ _))) (snd _ _).snd'
  have hExBranch : ComputableInPolyTime
      (fun p : LDResCtx ↦
        let C₁ := (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1
        let C₂ := (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1
        decide ((p.2.2, true) ∈ C₁.eLits) &&
          decide ((p.2.2, false) ∈ C₂.eLits) &&
          decide (p.1.2.1.1.eLits =
            (C₁.eLits.filter (· != (p.2.2, true)) ++
              C₂.eLits.filter (· != (p.2.2, false))).eraseDupsBy (· == ·)) &&
          mergeULitsOkB mode.allowsExistMerge (fun u ↦ p.1.1.1.precedesB p.2.2 u)
            C₁.uLits C₂.uLits &&
          decide (p.1.2.1.1.uLits = mergeULitsResult C₁.uLits C₂.uLits))
      encP encBool := by
    have hm1 : ComputableInPolyTime _ encP encBool :=
      decide_mem (computableInPolyTime_ldClause_eLits hC1) ((snd _ _).snd'.prod (const true))
    have hm2 : ComputableInPolyTime _ encP encBool :=
      decide_mem (computableInPolyTime_ldClause_eLits hC2) ((snd _ _).snd'.prod (const false))
    have hf1 : ComputableInPolyTime
        (fun p : LDResCtx ↦
          (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.eLits.filter (· != (p.2.2, true)))
        encP (encClause encNat) := by
      have hp1 : ComputableInPolyTime
          (fun r : LDResCtx × Literal ℕ ↦ !(r.2 == (r.1.2.2, true)))
          (encPair encP (encPair encNat encBool)) encBool :=
        bool_not.comp (beq (snd _ _) ((fst _ _).snd'.snd'.prod (const true)))
      exact filterWithInput (computableInPolyTime_ldClause_eLits hC1) hp1
    have hf2 : ComputableInPolyTime
        (fun p : LDResCtx ↦
          (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.eLits.filter (· != (p.2.2, false)))
        encP (encClause encNat) := by
      have hp2 : ComputableInPolyTime
          (fun r : LDResCtx × Literal ℕ ↦ !(r.2 == (r.1.2.2, false)))
          (encPair encP (encPair encNat encBool)) encBool :=
        bool_not.comp (beq (snd _ _) ((fst _ _).snd'.snd'.prod (const false)))
      exact filterWithInput (computableInPolyTime_ldClause_eLits hC2) hp2
    have hresE : ComputableInPolyTime
        (fun p : LDResCtx ↦
          decide (p.1.2.1.1.eLits =
            ((p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.eLits.filter
                (· != (p.2.2, true)) ++
              (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.eLits.filter
                (· != (p.2.2, false))).eraseDupsBy (· == ·)))
        encP encBool :=
      decide_eq' (computableInPolyTime_ldClause_eLits (hC.comp (fst _ _)))
        (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
          ((listAppend (encPair encNat encBool)).comp (hf1.prod hf2))
          (beq (fst _ _).snd' (snd _ _)))
    have hok : ComputableInPolyTime
        (fun p : LDResCtx ↦
          mergeULitsOkB mode.allowsExistMerge (fun u ↦ p.1.1.1.precedesB p.2.2 u)
            (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.uLits
            (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.uLits)
        encP encBool :=
      computableInPolyTime_mergeULitsOkB_gen (computableInPolyTime_ldClause_uLits hC1)
        (computableInPolyTime_ldClause_uLits hC2)
        (PCNF.computableInPolyTime_precedesB.comp
          (((hΦ.comp (fst _ _).fst').prod (fst _ _).snd'.snd').prod (snd _ _)))
    have hresU : ComputableInPolyTime _ encP encBool :=
      decide_eq' (computableInPolyTime_ldClause_uLits (hC.comp (fst _ _)))
        (computableInPolyTime_mergeULitsResult.comp
          ((computableInPolyTime_ldClause_uLits hC1).prod
            (computableInPolyTime_ldClause_uLits hC2)))
    exact bool_and' (bool_and' (bool_and' (bool_and' hm1 hm2) hresE) hok) hresU
  have hUnBranch : ComputableInPolyTime
      (fun p : LDResCtx ↦
        let C₁ := (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1
        let C₂ := (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1
        let u₁ := C₁.uLits.filter fun r ↦ r.1 != p.2.2
        let u₂ := C₂.uLits.filter fun r ↦ r.1 != p.2.2
        mode.allowsUnivPivot &&
          decide (C₁.uLookup p.2.2 = some .pos) &&
          decide (C₂.uLookup p.2.2 = some .neg) &&
          decide (p.1.2.1.1.eLits = (C₁.eLits ++ C₂.eLits).eraseDupsBy (· == ·)) &&
          mergeULitsOkB mode.allowsUnivMerge
            (fun w ↦ decide (p.1.1.1.vars.idxOf p.2.2 < p.1.1.1.vars.idxOf w)) u₁ u₂ &&
          decide (p.1.2.1.1.uLits = mergeULitsResult u₁ u₂))
      encP encBool := by
    have hu1 : ComputableInPolyTime
        (fun p : LDResCtx ↦
          (p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.uLits.filter fun r ↦
            r.1 != p.2.2) encP (encList (encPair encNat encUnivEntry)) :=
      filterWithInput (computableInPolyTime_ldClause_uLits hC1)
        (bool_not.comp (beq (snd _ _).fst' (fst _ _).snd'.snd'))
    have hu2 : ComputableInPolyTime
        (fun p : LDResCtx ↦
          (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.uLits.filter fun r ↦
            r.1 != p.2.2) encP (encList (encPair encNat encUnivEntry)) :=
      filterWithInput (computableInPolyTime_ldClause_uLits hC2)
        (bool_not.comp (beq (snd _ _).fst' (fst _ _).snd'.snd'))
    have hlu1 : ComputableInPolyTime _ encP encBool :=
      decide_eq' (computableInPolyTime_uLookup.comp (hC1.prod (snd _ _).snd'))
        (const (some UnivEntry.pos))
    have hlu2 : ComputableInPolyTime _ encP encBool :=
      decide_eq' (computableInPolyTime_uLookup.comp (hC2.prod (snd _ _).snd'))
        (const (some UnivEntry.neg))
    have hresE : ComputableInPolyTime
        (fun p : LDResCtx ↦
          decide (p.1.2.1.1.eLits =
            ((p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.eLits ++
              (p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.eLits).eraseDupsBy (· == ·)))
        encP encBool :=
      decide_eq' (computableInPolyTime_ldClause_eLits (hC.comp (fst _ _)))
        (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
          ((listAppend (encPair encNat encBool)).comp
            ((computableInPolyTime_ldClause_eLits hC1).prod
              (computableInPolyTime_ldClause_eLits hC2)))
          (beq (fst _ _).snd' (snd _ _)))
    have hok : ComputableInPolyTime
        (fun p : LDResCtx ↦
          mergeULitsOkB mode.allowsUnivMerge
            (fun w ↦ decide (p.1.1.1.vars.idxOf p.2.2 < p.1.1.1.vars.idxOf w))
            ((p.1.1.2.getD p.2.1.1 (LDClause.empty, .axiomIdx 0)).1.uLits.filter fun r ↦
              r.1 != p.2.2)
            ((p.1.1.2.getD p.2.1.2 (LDClause.empty, .axiomIdx 0)).1.uLits.filter fun r ↦
              r.1 != p.2.2))
        encP encBool := by
      have hvars : ComputableInPolyTime (fun r : LDResCtx × ℕ ↦ r.1.1.1.1.vars)
          (encPair encP encNat) (encList encNat) :=
        PCNF.computableInPolyTime_vars.comp (hΦ.comp (fst _ _).fst')
      exact computableInPolyTime_mergeULitsOkB_gen hu1 hu2
        (unary_lt.comp ((idxOfWithInput hvars (fst _ _).snd'.snd').prod
          (idxOfWithInput hvars (snd _ _))))
    have hresU : ComputableInPolyTime _ encP encBool :=
      decide_eq' (computableInPolyTime_ldClause_uLits (hC.comp (fst _ _)))
        (computableInPolyTime_mergeULitsResult.comp (hu1.prod hu2))
    exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (const mode.allowsUnivPivot)
      hlu1) hlu2) hresE) hok) hresU
  exact bool_and' (bool_and' hlt1 hlt2) (hexMem.ite' hExBranch (hunMem.ite' hUnBranch
    (const false)))

private def ldAxCoreB (p : (PCNF × LDClause) × ℕ) : Bool :=
  let A := p.1.1.matrix.getD p.2 []
  decide (p.2 < p.1.1.matrix.length) && clauseNonTautB A &&
    decide (p.1.2 = axiomLDClause p.1.1 A)

private theorem computableInPolyTime_ldAxCoreB :
    ComputableInPolyTime ldAxCoreB
      (encPair (encPair encPCNF encLDClause) encNat) encBool := by
  let encK := encPair (encPair encPCNF encLDClause) encNat
  have hΦ : ComputableInPolyTime (fun p : (PCNF × LDClause) × ℕ ↦ p.1.1) encK encPCNF :=
    (fst (encPair encPCNF encLDClause) encNat).fst'
  have hC : ComputableInPolyTime (fun p : (PCNF × LDClause) × ℕ ↦ p.1.2) encK encLDClause :=
    (fst (encPair encPCNF encLDClause) encNat).snd'
  have hmat : ComputableInPolyTime (fun p : (PCNF × LDClause) × ℕ ↦ p.1.1.matrix)
      encK (encList (encClause encNat)) :=
    (computableInPolyTime_pcnf_matrix hΦ).of_enc_eq (encD := encList (encClause encNat)) fun _ ↦ rfl
  have hA : ComputableInPolyTime (fun p : (PCNF × LDClause) × ℕ ↦ p.1.1.matrix.getD p.2 [])
      encK (encClause encNat) := listGetD_binary [] hmat (snd _ _)
  have hlen : ComputableInPolyTime (fun p : (PCNF × LDClause) × ℕ ↦ p.1.1.matrix.length)
      encK encNat := unary_to_binary.comp ((length_list (encClause encNat)).comp hmat)
  have hAxC := computableInPolyTime_axiomLDClause.comp (hΦ.prod hA)
  have heq := bool_and'
      (decide_eq' (computableInPolyTime_ldClause_eLits hC)
        (computableInPolyTime_ldClause_eLits hAxC))
      (decide_eq' (computableInPolyTime_ldClause_uLits hC)
        (computableInPolyTime_ldClause_uLits hAxC))
  have hcomb := bool_and' (bool_and' (binary_lt.comp ((snd _ _).prod hlen))
      (computableInPolyTime_clauseNonTautB.comp hA)) heq
  refine hcomb.of_enc_eq fun p ↦ ?_
  congr 1; unfold ldAxCoreB; dsimp only; congr 1
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ LDClause.ext h1 h2⟩

private def ldAxStepB (p : LDStepCtx × ℕ) : Bool :=
  ldAxCoreB ((p.1.1.1, p.1.2.1.1), p.2)

private theorem computableInPolyTime_checkLDAx :
    ComputableInPolyTime ldAxStepB
      (encPair (encPair (encPair encPCNF (encList encLDEntry)) (encPair encLDEntry encUnary))
        encNat) encBool :=
  computableInPolyTime_ldAxCoreB.comp
    ((((fst _ _).fst'.fst').prod (fst _ _).snd'.fst'.fst').prod (snd _ _))

private def ldURStepB (p : LDStepCtx × (ℕ × ℕ)) : Bool :=
  let C₁ := (p.1.1.2.getD p.2.1 (LDClause.empty, .axiomIdx 0)).1
  decide (p.2.1 < p.1.2.2) && decide (p.2.2 ∈ p.1.1.1.univVars) &&
    C₁.uLits.any (fun r ↦ r.1 == p.2.2) && C₁.eLits.all (fun l ↦ !p.1.1.1.precedesB p.2.2 l.1) &&
    decide (p.1.2.1.1.eLits = C₁.eLits) &&
    decide (p.1.2.1.1.uLits = C₁.uLits.filter fun r ↦ r.1 != p.2.2)

private theorem computableInPolyTime_checkLDUR :
    ComputableInPolyTime ldURStepB
      (encPair (encPair (encPair encPCNF (encList encLDEntry)) (encPair encLDEntry encUnary))
        (encPair encNat encNat)) encBool := by
  unfold ldURStepB
  let encU := encPair (encPair (encPair encPCNF (encList encLDEntry)) (encPair encLDEntry encUnary))
    (encPair encNat encNat)
  have hΦ : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦ p.1.1.1) encU encPCNF :=
    (fst _ _).fst'.fst'
  have hC : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦ p.1.2.1.1) encU encLDClause :=
    (fst _ _).snd'.fst'.fst'
  have hC1 : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦
      (p.1.1.2.getD p.2.1 (LDClause.empty, .axiomIdx 0)).1) encU encLDClause :=
    (fst encLDClause encLDStep).comp
      (listGetD_binary (LDClause.empty, LDStep.axiomIdx 0) (fst _ _).fst'.snd' (snd _ _).fst')
  have hany : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦
      (p.1.1.2.getD p.2.1 (LDClause.empty, .axiomIdx 0)).1.uLits.any fun r ↦ r.1 == p.2.2)
      encU encBool :=
    anyWithInput (computableInPolyTime_ldClause_uLits hC1) (beq (snd _ _).fst' (fst _ _).snd'.snd')
  have hall : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦
      (p.1.1.2.getD p.2.1 (LDClause.empty, .axiomIdx 0)).1.eLits.all
        fun l ↦ !p.1.1.1.precedesB p.2.2 l.1) encU encBool :=
    allWithInput (computableInPolyTime_ldClause_eLits hC1)
      (bool_not.comp (PCNF.computableInPolyTime_precedesB.comp
        (((hΦ.comp (fst _ _)).prod (fst _ _).snd'.snd').prod (snd _ _).fst')))
  have hfiltU : ComputableInPolyTime (fun p : LDStepCtx × (ℕ × ℕ) ↦
      (p.1.1.2.getD p.2.1 (LDClause.empty, .axiomIdx 0)).1.uLits.filter fun r ↦ r.1 != p.2.2)
      encU (encList (encPair encNat encUnivEntry)) :=
    filterWithInput (computableInPolyTime_ldClause_uLits hC1)
      (bool_not.comp (beq (snd _ _).fst' (fst _ _).snd'.snd'))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (binary_lt.comp ((snd _ _).fst'.prod (unary_to_binary.comp (fst _ _).snd'.snd')))
    (decide_mem (PCNF.computableInPolyTime_univVars.comp hΦ) (snd _ _).snd'))
    hany) hall)
    (decide_eq' (computableInPolyTime_ldClause_eLits hC) (computableInPolyTime_ldClause_eLits hC1)))
    (decide_eq' (computableInPolyTime_ldClause_uLits hC) hfiltU)

/-- `checkLDDerivB mode` is computable in polynomial time. -/
theorem computableInPolyTime_checkLDDerivB (mode : LDMode) :
    ComputableInPolyTime (fun p : PCNF × List (LDClause × LDStep) ↦ checkLDDerivB mode p.1 p.2)
      (encPair encPCNF (encList encLDEntry)) encBool := by
  let encLS := encList encLDEntry
  let encIn := encPair encPCNF encLS
  let encStepCtx := encPair encIn (encPair encLDEntry encUnary)
  have hstep : ComputableInPolyTime
      (fun q : LDStepCtx ↦ checkLDStepB mode q.1.1 q.1.2 q.2.2 q.2.1) encStepCtx encBool := by
    have hwfC : ComputableInPolyTime (fun q : LDStepCtx ↦ ldClauseWfB q.1.1 q.2.1.1)
        encStepCtx encBool :=
      computableInPolyTime_ldClauseWfB.comp ((fst _ _).fst'.prod (snd _ _).fst'.fst')
    have hsum : ComputableInPolyTime (fun q : LDStepCtx ↦ LDStep.toSum q.2.1.2)
        encStepCtx encLDStepSum :=
      (of_eq (f := LDStep.toSum) (encIn := encLDStep) (encOut := encLDStepSum)
        fun _ ↦ rfl).comp (snd _ _).fst'.snd'
    have hRest : ComputableInPolyTime
        (fun q : LDStepCtx × ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ)) ↦
          q.2.elim (fun r ↦ ldURStepB (q.1, r)) (fun r ↦ ldResStepB mode (q.1, r)))
        (encPair encStepCtx
          (encSum (encPair encNat encNat) (encPair (encPair encNat encNat) encNat))) encBool :=
      sumElimWithInput (snd _ _)
        (computableInPolyTime_checkLDUR.comp (((fst _ _).fst').prod (snd _ _)))
        ((computableInPolyTime_checkLDRes mode).comp (((fst _ _).fst').prod (snd _ _)))
    have hdisp := sumElimWithInput
      (left := fun q r ↦ ldAxStepB (q, r))
      (right := fun q s ↦ s.elim (fun r ↦ ldURStepB (q, r)) (fun r ↦ ldResStepB mode (q, r)))
      hsum computableInPolyTime_checkLDAx hRest
    refine (bool_and' hwfC hdisp).of_enc_eq fun q ↦ ?_
    unfold checkLDStepB ldAxStepB ldURStepB ldResStepB
    cases q.2.1.2 <;> rfl
  have hwf : ComputableInPolyTime (fun p : PCNF × List (LDClause × LDStep) ↦ p.1.wellFormedB)
      encIn encBool := PCNF.computableInPolyTime_wellFormedB.comp (fst _ _)
  have hne : ComputableInPolyTime (fun p : PCNF × List (LDClause × LDStep) ↦ !p.2.isEmpty)
      encIn encBool := bool_not.comp ((listIsEmpty' encLDEntry).comp (snd _ _))
  have hall : ComputableInPolyTime
      (fun p : PCNF × List (LDClause × LDStep) ↦
        p.2.zipIdx.all fun q ↦ checkLDStepB mode p.1 p.2 q.2 q.1) encIn encBool :=
    allWithInput ((zipIdx encLDEntry).comp (snd _ _)) hstep
  have hlast : ComputableInPolyTime
      (fun p : PCNF × List (LDClause × LDStep) ↦
        decide ((p.2.getD (p.2.length - 1) (LDClause.empty, .axiomIdx 0)).1 = LDClause.empty))
      encIn encBool := by
    have hidx : ComputableInPolyTime (fun p : PCNF × List (LDClause × LDStep) ↦ p.2.length - 1)
        encIn encUnary :=
      unary_sub.comp (((length_list encLDEntry).comp (snd _ _)).prod (const 1))
    have hget : ComputableInPolyTime
        (fun p : PCNF × List (LDClause × LDStep) ↦
          (p.2.getD (p.2.length - 1) (LDClause.empty, .axiomIdx 0)).1) encIn encLDClause :=
      (fst encLDClause encLDStep).comp (listGetDWithInput (snd _ _) hidx _)
    exact decide_eq' hget (const LDClause.empty)
  exact bool_and' (bool_and' (bool_and' hwf hne) hall) hlast

/-! ### Structural properties of `LDClause` and `checkLDDerivB` -/

/-- A valid step list of `Φ` (possibly without reaching `LDClause.empty` yet). -/
@[expose] def IsLDDeriv (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep)) : Prop :=
  ∀ p ∈ ls.zipIdx, checkLDStepB mode Φ ls p.2 p.1 = true

/-- Every clause in a valid `IsLDDeriv` satisfies `ldClauseWfB Φ C = true`. -/
theorem IsLDDeriv.clauseWfB {mode : LDMode} {Φ : PCNF} {ls : List (LDClause × LDStep)}
    (h : IsLDDeriv mode Φ ls) {i : ℕ} (hi : i < ls.length) :
    ldClauseWfB Φ (ls[i]).1 = true := by
  have hs := h (ls[i], i) (by rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi])
  unfold checkLDStepB at hs; exact (Eq.mp (Bool.and_eq_true _ _) hs).1

/-- `uLitsWfB Φ us = true` iff all keys lie in `Φ.univVars` and keys are `Nodup`. -/
theorem uLitsWfB_eq_true_iff {Φ : PCNF} {us : List (ℕ × UnivEntry)} :
    uLitsWfB Φ us = true ↔ (∀ p ∈ us, p.1 ∈ Φ.univVars) ∧ (us.map Prod.fst).Nodup := by
  simp only [uLitsWfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    PCNF.nodupNatB_eq_true_iff]

/-- Appending a valid step preserves `IsLDDeriv`. -/
theorem IsLDDeriv.append_step {mode : LDMode} {Φ : PCNF} {ls : List (LDClause × LDStep)}
    (h : IsLDDeriv mode Φ ls) {entry : LDClause × LDStep}
    (hstep : checkLDStepB mode Φ (ls ++ [entry]) ls.length entry = true) :
    IsLDDeriv mode Φ (ls ++ [entry]) := by
  have step_mono : ∀ (i : ℕ) (e : LDClause × LDStep), i < ls.length →
      checkLDStepB mode Φ ls i e = true → checkLDStepB mode Φ (ls ++ [entry]) i e = true := by
    intro i e hi hs
    unfold checkLDStepB at hs ⊢
    rcases e with ⟨C, s⟩
    cases s with
    | axiomIdx aIdx => exact hs
    | univRed j u =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have hj : j < ls.length := hs.2.1.1.1.1.1.trans hi
      rw [List.getD_eq_getElem _ _ hj] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]; exact hs
    | res i₁ i₂ pivot =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have h1 : i₁ < ls.length := hs.2.1.1.trans hi
      have h2 : i₂ < ls.length := hs.2.1.2.trans hi
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left h1, List.getElem_append_left h2]; exact hs
  intro p hp
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hi, hpi⟩ := hp
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hi)) with hlt | heq
  · have hmem : (ls[p.2], p.2) ∈ ls.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt]
    rw [show p.1 = ls[p.2] by rw [List.getElem_append_left hlt] at hpi; exact hpi.symm]
    exact step_mono p.2 ls[p.2] hlt (h _ hmem)
  · have hpe : p.1 = entry := by
      rcases p with ⟨e, k⟩; dsimp only at heq hpi ⊢; subst heq; simpa using hpi.symm
    rw [hpe, heq]; exact hstep

/-- Taking a prefix of a valid `IsLDDeriv` preserves `IsLDDeriv`. -/
theorem IsLDDeriv.take {mode : LDMode} {Φ : PCNF} {ls : List (LDClause × LDStep)}
    (h : IsLDDeriv mode Φ ls) (k : ℕ) : IsLDDeriv mode Φ (ls.take k) := by
  intro p hp
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hi, hpi⟩ := hp
  have hik : p.2 < k := by rw [List.length_take] at hi; omega
  have hils : p.2 < ls.length := by rw [List.length_take] at hi; omega
  have hs := h (ls[p.2], p.2) (by rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hils])
  rw [show p.1 = ls[p.2] by rw [List.getElem_take] at hpi; exact hpi.symm]
  unfold checkLDStepB at hs ⊢
  rcases hls : ls[p.2] with ⟨C, s⟩; rw [hls] at hs
  cases s with
  | axiomIdx _ => exact hs
  | univRed j u =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    have hjls : j < ls.length := hs.2.1.1.1.1.1.trans hils
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
      ← List.getD_eq_getElem _ _ hjls]; exact hs
  | res i₁ i₂ pivot =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    have h1ls : i₁ < ls.length := hs.2.1.1.trans hils
    have h2ls : i₂ < ls.length := hs.2.1.2.trans hils
    rw [List.getD_eq_getElem _ _ h1ls, List.getD_eq_getElem _ _ h2ls] at hs
    rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
      List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]; exact hs

/-- Key-based filtering commutes with `List.eraseDupsBy` on the same key function `f`. -/
theorem filter_eraseDupsBy_key {α β : Type*} [BEq β] [LawfulBEq β] (f : α → β)
    (q : β → Bool) (l : List α) :
    (l.eraseDupsBy (fun a b ↦ f a == f b)).filter (fun a ↦ q (f a)) =
      (l.filter (fun a ↦ q (f a))).eraseDupsBy (fun a b ↦ f a == f b) := by
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => rfl
    | cons a t =>
      simp only [List.length_cons] at hlen
      rw [List.eraseDupsBy_cons]
      cases hqa : q (f a)
      · simp only [List.filter_cons, hqa, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ ((List.length_filter_le _ t).trans_lt (by omega)) _ rfl]
        congr 1
        rw [List.filter_filter]
        refine List.filter_congr fun b _ ↦ ?_
        by_cases hq : q (f b) = true
        · have hne : f b ≠ f a := fun he ↦ by rw [he, hqa] at hq; cases hq
          simp [hq, hne]
        · simp [hq]
      · simp only [List.filter_cons, hqa, ↓reduceIte, List.eraseDupsBy_cons]
        congr 1
        rw [ih _ ((List.length_filter_le _ t).trans_lt (by omega)) _ rfl, List.filter_filter,
          List.filter_filter]
        congr 1
        refine List.filter_congr fun b _ ↦ Bool.and_comm _ _

/-- Membership of a key `b` in `(l.eraseDupsBy (f · == f ·)).map f` equals membership in
`l.map f`. -/
theorem mem_map_eraseDupsBy_key {α β : Type*} [BEq β] [LawfulBEq β] (f : α → β)
    (l : List α) (b : β) :
    b ∈ (l.eraseDupsBy fun a c ↦ f a == f c).map f ↔ b ∈ l.map f := by
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hlen
      rw [List.eraseDupsBy_cons, List.map_cons, List.map_cons, List.mem_cons, List.mem_cons]
      by_cases hba : b = f a
      · simp [hba]
      · simp only [hba, false_or, ih _ ((List.length_filter_le _ t).trans_lt (by omega)) _ rfl,
          List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [List.mem_filter] at hx
          exact ⟨x, hx.1, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, List.mem_filter.2 ⟨hx, by simp [hba]⟩, rfl⟩

/-- `List.eraseDupsBy` on a key function `f` yields a `Nodup` list of keys. -/
theorem nodup_map_eraseDupsBy_key {α β : Type*} [BEq β] [LawfulBEq β] (f : α → β)
    (l : List α) : ((l.eraseDupsBy fun a b ↦ f a == f b).map f).Nodup := by
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hlen
      rw [List.eraseDupsBy_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih _ ((List.length_filter_le _ t).trans_lt (by omega)) _ rfl⟩
      rw [mem_map_eraseDupsBy_key, List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      rw [List.mem_filter] at hb
      simp [hfb] at hb

/-- Membership in `l.eraseDupsBy (· == ·)` equals membership in `l`. -/
theorem mem_eraseDupsBy_beq {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    a ∈ l.eraseDupsBy (· == ·) ↔ a ∈ l := by
  have := mem_map_eraseDupsBy_key (id : α → α) l a
  simpa using this

/-- `l.eraseDupsBy (· == ·)` has no duplicate elements. -/
theorem nodup_eraseDupsBy_beq {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    (l.eraseDupsBy (· == ·)).Nodup := by
  have := nodup_map_eraseDupsBy_key (id : α → α) l
  simpa using this

/-- Adding a chain of `univRed` steps to a clause at `idx` with `eLits = []` yields a valid
refutation ending in `LDClause.empty` with at most `C.uLits.length` additional lines. -/
theorem IsLDDeriv.reduce_to_empty {mode : LDMode} {Φ : PCNF}
    {ls : List (LDClause × LDStep)} (h : IsLDDeriv mode Φ ls)
    {idx : ℕ} (hidx : idx < ls.length) (he : (ls[idx]).1.eLits = []) :
    ∃ ls' : List (LDClause × LDStep),
      IsLDDeriv mode Φ ls' ∧
      ls' ≠ [] ∧
      ls'.length ≤ idx + 1 + (ls[idx]).1.uLits.length ∧
      (∀ e ∈ ls', (e ∈ ls) ∨
        (e.1.eLits = [] ∧ (∀ p ∈ e.1.uLits, p ∈ (ls[idx]).1.uLits) ∧
          ∃ i u, e.2 = .univRed i u ∧ i < ls'.length ∧ ∃ f, (u, f) ∈ (ls[idx]).1.uLits)) ∧
      (ls'.getD (ls'.length - 1) (LDClause.empty, .axiomIdx 0)).1 = LDClause.empty := by
  have hrec : ∀ (k : ℕ) (cur : List (LDClause × LDStep)),
      IsLDDeriv mode Φ cur → (hne : cur ≠ []) →
      (cur[cur.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).1.eLits =
        [] →
      (cur[cur.length -
        1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).1.uLits.length
        ≤ k →
      ∃ ext : List (LDClause × LDStep),
        IsLDDeriv mode Φ (cur ++ ext) ∧
        ext.length ≤ k ∧
        (∀ e ∈ ext, e.1.eLits = [] ∧
          (∀ p ∈ e.1.uLits,
            p ∈ (cur[cur.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.zero_lt_one)).1.uLits) ∧
          ∃ i u, e.2 = .univRed i u ∧ i < (cur ++ ext).length ∧
            ∃ f, (u, f) ∈ (cur[cur.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.zero_lt_one)).1.uLits) ∧
        ((cur ++ ext).getD ((cur ++ ext).length - 1) (LDClause.empty, .axiomIdx 0)).1 =
          LDClause.empty := by
    intro k
    induction k with
    | zero =>
      intro cur hcur hne hce hlen
      have hnil : (cur[cur.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
          Nat.zero_lt_one)).1.uLits = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      refine ⟨[], by simpa using hcur, Nat.zero_le _, by simp, ?_⟩
      simp only [List.append_nil]
      rw [List.getD_eq_getElem _ _ (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)]
      exact LDClause.ext hce hnil
    | succ k ih =>
      intro cur hcur hne hce hlen
      set lastIdx := cur.length - 1
      have hlastLt : lastIdx < cur.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
      set C := (cur[lastIdx]).1
      rcases hu : C.uLits with _ | ⟨⟨u, eu⟩, rest⟩
      · refine ⟨[], by simpa using hcur, Nat.zero_le _, by simp, ?_⟩
        simp only [List.append_nil]
        rw [List.getD_eq_getElem _ _ hlastLt]
        exact LDClause.ext hce hu
      · have hwfC : ldClauseWfB Φ C = true := hcur.clauseWfB hlastLt
        have huWf := uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfC).2.2
        have huMem : u ∈ Φ.univVars := huWf.1 (u, eu) (by simp [hu])
        set C' : LDClause := ⟨[], C.uLits.filter fun p ↦ p.1 != u⟩
        have hstep : checkLDStepB mode Φ (cur ++ [(C', .univRed lastIdx u)]) cur.length
            (C', .univRed lastIdx u) = true := by
          rw [checkLDStepB_univRed]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨ldClauseWfB_eq_true_iff.2 ⟨by simp [C'], clauseNonTautB_nil,
            uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ huWf.1 p (List.mem_of_mem_filter hp),
              huWf.2.sublist (List.filter_sublist.map Prod.fst)⟩⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlastLt]
          refine ⟨⟨⟨⟨⟨hlastLt, huMem⟩, List.any_eq_true.2 ⟨(u, eu), by rw [hu]; simp, by simp⟩⟩,
            by simp [C, hce]⟩, hce.symm⟩, rfl⟩
        have hcur' := hcur.append_step hstep
        have hne' : cur ++ [(C', .univRed lastIdx u)] ≠ [] := by simp
        have hlastEq : (cur ++ [(C', LDStep.univRed lastIdx u)])[(cur ++ [(C',
          LDStep.univRed lastIdx u)]).length - 1]'(
            Nat.sub_lt (List.length_pos_of_ne_nil hne') Nat.zero_lt_one) =
            (C', .univRed lastIdx u) := by simp
        have hlen' : C'.uLits.length ≤ k := by
          have hlt : C'.uLits.length < C.uLits.length := by
            dsimp only [C']; rw [hu]
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            exact Nat.lt_succ_of_le (List.length_filter_le _ rest)
          omega
        obtain ⟨ext, hextD, hextLen, hextMem, hextLast⟩ :=
          ih (cur ++ [(C', .univRed lastIdx u)]) hcur' hne' (by simp [C']) (by simpa using hlen')
        refine ⟨(C', .univRed lastIdx u) :: ext, by simpa [List.append_assoc] using hextD,
          by simp; omega, ?_, by simpa [List.append_assoc] using hextLast⟩
        intro e he'
        rcases List.mem_cons.1 he' with rfl | he'
        · refine ⟨rfl, fun p hp ↦ by
              dsimp only [C'] at hp; rw [hu] at hp; exact List.mem_of_mem_filter hp,
            lastIdx, u, rfl, by simp only [List.length_append, List.length_cons]; omega,
            eu, by simp⟩
        · obtain ⟨he0, hp0, i, v, hstepE, hiLen, f, hf⟩ := hextMem e he'
          simp only [hlastEq] at hp0 hf; dsimp only [C'] at hp0 hf
          refine ⟨he0, fun p hp ↦ by
              have hp' := hp0 p hp; rw [hu] at hp'; exact List.mem_of_mem_filter hp',
            i, v, hstepE, by simpa [List.append_assoc] using hiLen, f,
            by rw [hu] at hf; exact List.mem_of_mem_filter hf⟩
  have htake : IsLDDeriv mode Φ (ls.take (idx + 1)) := h.take (idx + 1)
  have hneTake : ls.take (idx + 1) ≠ [] := fun hnil ↦ by
    have := congrArg List.length hnil; rw [List.length_take, List.length_nil] at this; omega
  have hlastTake : ((ls.take (idx + 1))[(ls.take (idx + 1)).length - 1]'(
      Nat.sub_lt (List.length_pos_of_ne_nil hneTake) Nat.zero_lt_one)) = ls[idx] := by
    have hlenT : (ls.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
    simp [hlenT]
  obtain ⟨ext, hextD, hextLen, hextMem, hextLast⟩ :=
    hrec (ls[idx]).1.uLits.length (ls.take (idx + 1)) htake hneTake
      (by rw [hlastTake]; exact he) (by rw [hlastTake])
  refine ⟨ls.take (idx + 1) ++ ext, hextD, by simp [hneTake], ?_, ?_, hextLast⟩
  · rw [List.length_append, List.length_take_of_le (by omega)]; omega
  · intro e he'
    rcases List.mem_append.1 he' with h1 | h2
    · exact Or.inl (List.mem_of_mem_take h1)
    · have hm := hextMem e h2; rw [hlastTake] at hm; exact Or.inr hm

/-- Characterization of `checkLDDerivB mode Φ ls = true`. -/
theorem checkLDDerivB_eq_true_iff {mode : LDMode} {Φ : PCNF} {ls : List (LDClause × LDStep)} :
    checkLDDerivB mode Φ ls = true ↔
      Φ.WellFormed ∧ ls ≠ [] ∧ IsLDDeriv mode Φ ls ∧
        (ls.getD (ls.length - 1) (LDClause.empty, .axiomIdx 0)).1 = LDClause.empty := by
  simp only [checkLDDerivB, Bool.and_eq_true, PCNF.wellFormedB_eq_true_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, IsLDDeriv, and_assoc]

/-- Monotonicity of `LDMode` inclusion: if `mode₁ ≤ mode₂` on the three feature flags, every valid
`mode₁` derivation is a valid `mode₂` derivation. -/
theorem checkLDDerivB_mono {m₁ m₂ : LDMode}
    (h1 : m₁.allowsUnivPivot = true → m₂.allowsUnivPivot = true)
    (h2 : m₁.allowsExistMerge = true → m₂.allowsExistMerge = true)
    (h3 : m₁.allowsUnivMerge = true → m₂.allowsUnivMerge = true)
    {Φ : PCNF} {ls : List (LDClause × LDStep)}
    (h : checkLDDerivB m₁ Φ ls = true) : checkLDDerivB m₂ Φ ls = true := by
  rw [checkLDDerivB_eq_true_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun p hp ↦ ?_, h.2.2.2⟩
  have hs := h.2.2.1 p hp
  unfold checkLDStepB at hs ⊢
  rcases p with ⟨⟨C, s⟩, idx⟩
  cases s with
  | axiomIdx _ | univRed _ _ => exact hs
  | res i₁ i₂ pivot =>
    simp only [Bool.and_eq_true] at hs ⊢
    refine ⟨hs.1, hs.2.1, ?_⟩
    have hrest := hs.2.2
    split_ifs at hrest ⊢ with hE hU
    · simp only [Bool.and_eq_true] at hrest ⊢
      refine ⟨⟨hrest.1.1, ?_⟩, hrest.2⟩
      rw [mergeULitsOkB_eq_true_iff] at hrest ⊢
      exact fun q hq r hr ↦ (hrest.1.2 q hq r hr).imp_right fun ⟨hm, hc⟩ ↦ ⟨h2 hm, hc⟩
    · simp only [Bool.and_eq_true] at hrest ⊢
      refine ⟨⟨⟨⟨⟨h1 hrest.1.1.1.1.1, hrest.1.1.1.1.2⟩, hrest.1.1.1.2⟩, hrest.1.1.2⟩, ?_⟩,
        hrest.2⟩
      rw [mergeULitsOkB_eq_true_iff] at hrest ⊢
      exact fun q hq r hr ↦ (hrest.1.2 q hq r hr).imp_right fun ⟨hm, hc⟩ ↦ ⟨h3 hm, hc⟩

end PrenexQBF
end PaperLib
