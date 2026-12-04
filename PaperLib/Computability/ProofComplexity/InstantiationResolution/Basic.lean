module

public import PaperLib.Computability.ProofComplexity.RefutationSystem
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic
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
# Instantiation Resolution with Merging (`IRM`): Syntax and Verifier

This module formalizes the syntax, bit-string encodings, decoders, polynomial-time Boolean
verifier, and basic structural lemmas of the `IRM` QBF proof calculus (Beyersdorff, Chew, and
Janota, *ACM TOCT* 2019, Definition 6), all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.AnnVal`, `PaperLib.PrenexQBF.Ann`,
  `PaperLib.PrenexQBF.IRMLit`, `PaperLib.PrenexQBF.IRMClause`,
  `PaperLib.PrenexQBF.IRMStep`: annotation values (`0`, `1`, `*`), annotated existential
  literals, `IRM` clauses, and the four inference rules (`axiomIdx`, `inst`, `merge`, `res`).
* `PaperLib.PrenexQBF.checkIRMStepB`, `PaperLib.PrenexQBF.checkIRMDerivB`:
  polynomial-time Boolean verifiers for `IRM` refutations.

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_checkIRMDerivB`: polynomial-time computability
  of the `IRM` refutation verifier.
* `PaperLib.PrenexQBF.checkIRMDerivB_eq_true_iff`: structural characterization of valid
  `IRM` refutations.

## References

* O. Beyersdorff, L. Chew, and M. Janota, "New resolution-based QBF calculi and their proof
  complexity", *ACM Transactions on Computation Theory* 11(4):26:1–26:42, 2019,
  doi:10.1145/3352155.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Annotation values, annotations, `IRM` clauses, and steps -/

/-- Value assigned to a universal variable in an `IRM` literal annotation: a Boolean constant
(`0` or `1`) or the merged wildcard (`*`). -/
inductive AnnVal : Type where
  /-- Constant Boolean assignment `0` or `1`. -/
  | const (b : Bool)
  /-- Merged wildcard annotation `*`. -/
  | star
  deriving DecidableEq

namespace AnnVal

/-- Convert `AnnVal` to `Option Bool` (`const b ↦ some b`, `star ↦ none`). -/
@[expose] def toOptionBool : AnnVal → Option Bool
  | .const b => some b
  | .star => none

/-- Convert `Option Bool` back to `AnnVal`. -/
@[expose] def ofOptionBool : Option Bool → AnnVal
  | some b => .const b
  | none => .star

/-- Left-inverse property `ofOptionBool (toOptionBool v) = v`. -/
theorem ofOptionBool_toOptionBool (v : AnnVal) : ofOptionBool (toOptionBool v) = v := by
  cases v <;> rfl

/-- Right-inverse property `toOptionBool (ofOptionBool o) = o`. -/
theorem toOptionBool_ofOptionBool (o : Option Bool) : toOptionBool (ofOptionBool o) = o := by
  cases o <;> rfl

/-- Merge two annotation values: keep `const b` iff both agree on `const b`, otherwise `star`. -/
@[expose] def merge (a b : AnnVal) : AnnVal :=
  if a == b && a != .star then a else .star

/-- Merging identical constants preserves the constant. -/
@[simp] theorem merge_const_eq (b : Bool) : merge (.const b) (.const b) = .const b := by
  cases b <;> rfl

/-- Merging distinct constants produces `star`. -/
@[simp] theorem merge_const_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    merge (.const b₁) (.const b₂) = .star := by
  cases b₁ <;> cases b₂ <;> simp_all [merge]

/-- Merging `star` on the left produces `star`. -/
@[simp] theorem merge_star_left (v : AnnVal) : merge .star v = .star := by
  cases v <;> rfl

/-- Merging `star` on the right produces `star`. -/
@[simp] theorem merge_star_right (v : AnnVal) : merge v .star = .star := by
  cases v <;> rfl

/-- Conditional formula for merging two constant annotation values. -/
theorem merge_const_const (b₁ b₂ : Bool) :
    merge (.const b₁) (.const b₂) = if b₁ = b₂ then .const b₁ else .star := by
  cases b₁ <;> cases b₂ <;> rfl

/-- Information ordering: `a` refines `b` if `a = b` or `b = star`. -/
@[expose] def Refines (a b : AnnVal) : Prop :=
  a = b ∨ b = .star

end AnnVal

instance : Finite AnnVal :=
  Finite.of_surjective AnnVal.ofOptionBool fun v ↦
    ⟨v.toOptionBool, AnnVal.ofOptionBool_toOptionBool v⟩

/-- Injective bit-string encoding of `AnnVal` via `encOption encBool`. -/
@[expose] def encAnnVal : AnnVal ↪ List Bool :=
  (⟨AnnVal.toOptionBool, fun a b h ↦ by
    have := congrArg AnnVal.ofOptionBool h
    simpa only [AnnVal.ofOptionBool_toOptionBool] using this⟩ :
    AnnVal ↪ Option Bool).trans (encOption encBool)

/-- Total polynomial-degree decoder for `encAnnVal`. -/
def annValDecoder : Decoder encAnnVal :=
  (Decoder.option Decoder.bool).map AnnVal.ofOptionBool AnnVal.toOptionBool
    AnnVal.ofOptionBool_toOptionBool
    (fun a ↦ congrArg (encOption encBool) (AnnVal.toOptionBool_ofOptionBool a))

/-- An annotation on an existential literal: a partial map from universal variables to `AnnVal`. -/
abbrev Ann : Type := List (ℕ × AnnVal)

/-- An annotated existential literal `(l, ξ)` in `IRM`. -/
abbrev IRMLit : Type := Literal ℕ × Ann

/-- An `IRM` clause: a list of annotated existential literals. -/
abbrev IRMClause : Type := List IRMLit

/-- Encoding of `Ann`. -/
abbrev encAnn : Ann ↪ List Bool :=
  encList (encPair encNat encAnnVal)

/-- Decoder for `Ann`. -/
def annDecoder : Decoder encAnn :=
  Decoder.list (Decoder.nat.pair annValDecoder)

/-- Encoding of `IRMLit`. -/
abbrev encIRMLit : IRMLit ↪ List Bool :=
  encPair (encPair encNat encBool) encAnn

/-- Decoder for `IRMLit`. -/
def irmLitDecoder : Decoder encIRMLit :=
  (Decoder.nat.pair Decoder.bool).pair annDecoder

/-- Encoding of `IRMClause`. -/
abbrev encIRMClause : IRMClause ↪ List Bool :=
  encList encIRMLit

/-- Decoder for `IRMClause`. -/
def irmClauseDecoder : Decoder encIRMClause :=
  Decoder.list irmLitDecoder

/-- Justification step for a line in an `IRM` derivation (BCJ19 Definition 6). -/
inductive IRMStep : Type where
  /-- Axiom clause `Φ.matrix[idx]`. -/
  | axiomIdx (idx : ℕ)
  /-- Instantiation of earlier line `i` by a `*`-free universal partial assignment `τ`. -/
  | inst (i : ℕ) (τ : List (ℕ × Bool))
  /-- Merging of literals at positions `j₁` and `j₂` of earlier line `i`. -/
  | merge (i j₁ j₂ : ℕ)
  /-- Resolution of literal `j₁` in line `i₁` against literal `j₂` in line `i₂`. -/
  | res (i₁ i₂ j₁ j₂ : ℕ)
  deriving DecidableEq

/-- Sum encoding target type for `IRMStep`. -/
private abbrev IRMStepSum : Type :=
  ℕ ⊕ ((ℕ × List (ℕ × Bool)) ⊕ (((ℕ × ℕ) × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))))

private def IRMStep.toSum : IRMStep → IRMStepSum
  | .axiomIdx idx => .inl idx
  | .inst i τ => .inr (.inl (i, τ))
  | .merge i j₁ j₂ => .inr (.inr (.inl ((i, j₁), j₂)))
  | .res i₁ i₂ j₁ j₂ => .inr (.inr (.inr ((i₁, i₂), (j₁, j₂))))

private def IRMStep.ofSum : IRMStepSum → IRMStep
  | .inl idx => .axiomIdx idx
  | .inr (.inl (i, τ)) => .inst i τ
  | .inr (.inr (.inl ((i, j₁), j₂))) => .merge i j₁ j₂
  | .inr (.inr (.inr ((i₁, i₂), (j₁, j₂)))) => .res i₁ i₂ j₁ j₂

private theorem IRMStep.ofSum_toSum (s : IRMStep) : IRMStep.ofSum (IRMStep.toSum s) = s := by
  cases s <;> rfl

private theorem IRMStep.toSum_ofSum (s : IRMStepSum) : IRMStep.toSum (IRMStep.ofSum s) = s := by
  rcases s with _ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> rfl

private abbrev encIRMStepSum : IRMStepSum ↪ List Bool :=
  encSum encNat
    (encSum (encPair encNat (encList (encPair encNat encBool)))
      (encSum (encPair (encPair encNat encNat) encNat)
        (encPair (encPair encNat encNat) (encPair encNat encNat))))

/-- Injective bit-string encoding of `IRMStep`. -/
def encIRMStep : IRMStep ↪ List Bool :=
  (⟨IRMStep.toSum, fun a b h ↦ by
    have := congrArg IRMStep.ofSum h
    simpa only [IRMStep.ofSum_toSum] using this⟩ : IRMStep ↪ IRMStepSum).trans encIRMStepSum

/-- Total polynomial-degree decoder for `encIRMStep`. -/
def irmStepDecoder : Decoder encIRMStep :=
  (Decoder.nat.sum
    ((Decoder.nat.pair (Decoder.list (Decoder.nat.pair Decoder.bool))).sum
      (((Decoder.nat.pair Decoder.nat).pair Decoder.nat).sum
        ((Decoder.nat.pair Decoder.nat).pair (Decoder.nat.pair Decoder.nat))))).map
    IRMStep.ofSum IRMStep.toSum IRMStep.ofSum_toSum
    (fun a ↦ congrArg encIRMStepSum (IRMStep.toSum_ofSum a))

/-- Encoding of an `IRM` derivation line `IRMClause × IRMStep`. -/
abbrev encIRMEntry : (IRMClause × IRMStep) ↪ List Bool :=
  encPair encIRMClause encIRMStep

/-- Decoder for an `IRM` derivation line `IRMClause × IRMStep`. -/
def irmEntryDecoder : Decoder encIRMEntry :=
  irmClauseDecoder.pair irmStepDecoder

/-- Length of the decoded clause of an `IRM` entry is bounded by the bit-length of the input. -/
theorem length_irmEntryDecoder_fst_le (v : List Bool) :
    (irmEntryDecoder.decode v).1.length ≤ v.length := by
  have hunf : ∀ w : List Bool, (Turing.MultiTapeTM.unframe w).length ≤ w.length := by
    intro w
    induction hw : w.length using Nat.strongRecOn generalizing w with | ind k ih =>
      match w with
      | [] | [true] | false :: _ => simp [Turing.MultiTapeTM.unframe]
      | true :: _ :: t =>
        simp only [List.length_cons] at hw
        have := ih t.length (by omega) t rfl
        simp only [Turing.MultiTapeTM.unframe, List.length_cons]; omega
  change ((Decoder.list irmLitDecoder).decode (Turing.MultiTapeTM.unframe v)).length ≤ v.length
  exact (length_decoder_list_le irmLitDecoder (Turing.MultiTapeTM.unframe v)).trans (hunf v)

/-- Bit-length of the empty annotation encoding. -/
@[simp] theorem length_encAnn_nil : (encAnn []).length = 0 := rfl

/-- Bit-length of the empty `IRM` clause encoding. -/
@[simp] theorem length_encIRMClause_nil : (encIRMClause []).length = 0 := rfl

/-- Bit-length of an `IRMLit` encoding. -/
theorem length_encIRMLit (p : IRMLit) :
    (encIRMLit p).length = 2 * (encPair encNat encBool p.1).length + 1 + (encAnn p.2).length :=
  length_encPair p

/-- Bit-length of an `IRM` entry encoding. -/
theorem length_encIRMEntry (e : IRMClause × IRMStep) :
    (encIRMEntry e).length = 2 * (encIRMClause e.1).length + 1 + (encIRMStep e.2).length :=
  length_encPair e

/-- Length of an `IRM` clause is bounded by its bit-encoding length. -/
theorem length_le_encIRMClause (C : IRMClause) : C.length ≤ (encIRMClause C).length := by
  induction C with
  | nil => simp
  | cons a t ih =>
    simp only [encIRMClause, List.length_cons, encList_cons, List.length_append,
      length_frame] at ih ⊢
    omega

/-- Encoding length of an element is bounded by the `IRM` clause encoding length. -/
theorem length_mem_le_encIRMClause {C : IRMClause} {p : IRMLit} (hp : p ∈ C) :
    (encIRMLit p).length ≤ (encIRMClause C).length := by
  induction C with
  | nil => simp at hp
  | cons a t ih =>
    simp only [encIRMClause, encList_cons, List.length_append, length_frame] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | ht
    · omega
    · have := ih ht; omega

/-- Length of an annotation is bounded by its bit-encoding length. -/
theorem length_le_encAnn (ξ : Ann) : ξ.length ≤ (encAnn ξ).length := by
  induction ξ with
  | nil => simp
  | cons a t ih =>
    simp only [encAnn, List.length_cons, encList_cons, List.length_append, length_frame] at ih ⊢
    omega

/-- Encoding length of an annotation pair is bounded by the annotation encoding length. -/
theorem length_mem_le_encAnn {ξ : Ann} {q : ℕ × AnnVal} (hq : q ∈ ξ) :
    (encPair encNat encAnnVal q).length ≤ (encAnn ξ).length := by
  induction ξ with
  | nil => simp at hq
  | cons a t ih =>
    simp only [encAnn, encList_cons, List.length_append, length_frame] at ih ⊢
    rcases List.mem_cons.1 hq with rfl | ht
    · omega
    · have := ih ht; omega

/-- Upper bound on the bit-encoding length of an `IRM` clause. -/
theorem length_encIRMClause_le (C : IRMClause) {b : ℕ} (h : ∀ p ∈ C, (encIRMLit p).length ≤ b) :
    (encIRMClause C).length ≤ C.length * (2 * b + 1) :=
  length_encList_le encIRMLit C h

/-- Upper bound on the bit-encoding length of an annotation. -/
theorem length_encAnn_le (ξ : Ann) {b : ℕ}
    (h : ∀ q ∈ ξ, (encPair encNat encAnnVal q).length ≤ b) :
    (encAnn ξ).length ≤ ξ.length * (2 * b + 1) :=
  length_encList_le (encPair encNat encAnnVal) ξ h

/-- Bit-length bound for `encAnnVal`. -/
theorem length_encAnnVal_le (v : AnnVal) : (encAnnVal v).length ≤ 2 := by
  change (encOption encBool (AnnVal.toOptionBool v)).length ≤ 2
  cases v with
  | star => simp [AnnVal.toOptionBool, encOption]
  | const b => cases b <;> decide

/-- Bit-length of `encIRMStep (.axiomIdx a)`. -/
theorem length_encIRMStep_axiomIdx (a : ℕ) :
    (encIRMStep (.axiomIdx a)).length = (encNat a).length + 1 := by
  change (encIRMStepSum (IRMStep.toSum (.axiomIdx a))).length = _
  dsimp only [IRMStep.toSum]
  simp

/-- Bit-length of `encIRMStep (.inst i τ)`. -/
theorem length_encIRMStep_inst (i : ℕ) (τ : List (ℕ × Bool)) :
    (encIRMStep (.inst i τ)).length =
      2 * (encNat i).length + (encList (encPair encNat encBool) τ).length + 3 := by
  change (encIRMStepSum (IRMStep.toSum (.inst i τ))).length = _
  dsimp only [IRMStep.toSum]
  simp; omega

/-- Bit-length of `encIRMStep (.merge i j₁ j₂)`. -/
theorem length_encIRMStep_merge (i j₁ j₂ : ℕ) :
    (encIRMStep (.merge i j₁ j₂)).length =
      4 * (encNat i).length + 2 * (encNat j₁).length + (encNat j₂).length + 6 := by
  change (encIRMStepSum (IRMStep.toSum (.merge i j₁ j₂))).length = _
  dsimp only [IRMStep.toSum]
  simp; omega

/-- Bit-length of `encIRMStep (.res i₁ i₂ j₁ j₂)`. -/
theorem length_encIRMStep_res (i₁ i₂ j₁ j₂ : ℕ) :
    (encIRMStep (.res i₁ i₂ j₁ j₂)).length =
      4 * (encNat i₁).length + 2 * (encNat i₂).length +
        2 * (encNat j₁).length + (encNat j₂).length + 7 := by
  change (encIRMStepSum (IRMStep.toSum (.res i₁ i₂ j₁ j₂))).length = _
  dsimp only [IRMStep.toSum]
  simp; omega

/-! ### Annotation operations and Boolean verifiers -/

/-- Lookup universal variable `u` in annotation `ξ`. -/
@[expose] def annLookup (ξ : Ann) (u : ℕ) : Option AnnVal :=
  (ξ.find? fun p ↦ p.1 == u).map Prod.snd

/-- Boolean check that `ξ` is a well-formed annotation for existential variable `x` in `Φ`:
every key lies in `Φ.univVars` and strictly precedes `x`, and keys are duplicate-free. -/
@[expose] def annWfB (Φ : PCNF) (x : ℕ) (ξ : Ann) : Bool :=
  (ξ.all fun p ↦ decide (p.1 ∈ Φ.univVars) && Φ.precedesB p.1 x) &&
    PCNF.nodupNatB (ξ.map Prod.fst)

/-- Boolean check that `ξ` contains no `*` wildcard entries. -/
@[expose] def annStarFreeB (ξ : Ann) : Bool :=
  ξ.all fun p ↦ p.2 != .star

/-- Boolean check that every entry `(u, v) ∈ σ` appears with the same value in `ξ`. -/
@[expose] def annSubB (σ ξ : Ann) : Bool :=
  σ.all fun p ↦ annLookup ξ p.1 == some p.2

/-- Instantiate annotation `ξ` on existential variable `x` by `τ`, keeping existing keys of `ξ`
unchanged and adding entries `(u, v) ∈ τ` with `u ∈ Φ.univVars`, `u ≺_Φ x`, and `u ∉ dom(ξ)`. -/
@[expose] def annInstAux (Φ : PCNF) (x : ℕ) (ξ τ : Ann) : Ann :=
  ξ ++ τ.filter fun q ↦
    decide (q.1 ∈ Φ.univVars) && Φ.precedesB q.1 x && !(ξ.any fun p ↦ p.1 == q.1)

/-- Merge two annotations `ξ₁` and `ξ₂`: shared keys receive `v₁.merge v₂`; keys present in only
one annotation receive `star`. -/
@[expose] def annMergeAux (ξ₁ ξ₂ : Ann) : Ann :=
  (ξ₁.map fun p ↦
      match ξ₂.find? fun q ↦ q.1 == p.1 with
      | none => (p.1, AnnVal.star)
      | some q => (p.1, p.2.merge q.2)) ++
    (ξ₂.filter fun q ↦ !(ξ₁.any fun p ↦ p.1 == q.1)).map fun q ↦ (q.1, AnnVal.star)

/-- Boolean check that `C` is a well-formed `IRM` clause in `Φ`. -/
@[expose] def irmClauseWfB (Φ : PCNF) (C : IRMClause) : Bool :=
  C.all fun p ↦ decide (p.1.1 ∈ Φ.existVars) && annWfB Φ p.1.1 p.2

/-- Boolean check that `τ` is a well-formed `*`-free universal assignment for `Φ`. -/
@[expose] def irmTauWfB (Φ : PCNF) (τ : List (ℕ × Bool)) : Bool :=
  (τ.all fun p ↦ decide (p.1 ∈ Φ.univVars)) && PCNF.nodupNatB (τ.map Prod.fst)

/-- Boolean check that propositional clause `c` has no complementary literal pair. -/
@[expose] def irmClauseNonTautB (c : Clause ℕ) : Bool :=
  !(c.any fun l ↦ decide ((l.1, !l.2) ∈ c))

/-- Convert a non-tautological matrix clause `A` of `Φ` into its `IRM` axiom clause. -/
@[expose] def axiomIRMClause (Φ : PCNF) (A : Clause ℕ) : IRMClause :=
  let uMap : Ann :=
    ((A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map fun l ↦
      (l.1, AnnVal.const (!l.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)
  ((A.filter fun l ↦ decide (l.1 ∈ Φ.existVars)).map fun l ↦
    (l, uMap.filter fun q ↦ Φ.precedesB q.1 l.1)).eraseDupsBy (· == ·)

/-- Remove the element at position `j` from a list using `zipIdx`. -/
@[expose] def removeAtIdx {α : Type*} (l : List α) (j : ℕ) : List α :=
  (l.zipIdx.filter fun p ↦ p.2 != j).map Prod.fst

/-- Remove the elements at positions `j₁` and `j₂` from a list using `zipIdx`. -/
@[expose] def removeAtTwoIdx {α : Type*} (l : List α) (j₁ j₂ : ℕ) : List α :=
  (l.zipIdx.filter fun p ↦ p.2 != j₁ && p.2 != j₂).map Prod.fst

/-- Default dummy `IRM` literal for total `List.getD` indexing. -/
@[expose] def dummyIRMLit : IRMLit := ((0, false), [])

/-- Boolean check that entry `entry` at index `idx` of `ls` is a valid `IRM` step in `Φ`. -/
@[expose] def checkIRMStepB (Φ : PCNF) (ls : List (IRMClause × IRMStep)) (idx : ℕ)
    (entry : IRMClause × IRMStep) : Bool :=
  let C := entry.1
  irmClauseWfB Φ C &&
  match entry.2 with
  | .axiomIdx aIdx =>
    let A := Φ.matrix.getD aIdx []
    decide (aIdx < Φ.matrix.length) && irmClauseNonTautB A && decide (C = axiomIRMClause Φ A)
  | .inst i τ =>
    let C₁ := (ls.getD i ([], .axiomIdx 0)).1
    let τAnn : Ann := τ.map fun q ↦ (q.1, AnnVal.const q.2)
    decide (i < idx) && irmTauWfB Φ τ &&
      decide (C = (C₁.map fun p ↦ (p.1, annInstAux Φ p.1.1 p.2 τAnn)).eraseDupsBy (· == ·))
  | .merge i j₁ j₂ =>
    let C₁ := (ls.getD i ([], .axiomIdx 0)).1
    let p₁ := C₁.getD j₁ dummyIRMLit
    let p₂ := C₁.getD j₂ dummyIRMLit
    decide (i < idx) && decide (j₁ < C₁.length) && decide (j₂ < C₁.length) &&
      decide (j₁ ≠ j₂) && decide (p₁.1 = p₂.1) &&
      decide (C = (removeAtTwoIdx C₁ j₁ j₂ ++ [(p₁.1, annMergeAux p₁.2 p₂.2)]).eraseDupsBy
        (· == ·))
  | .res i₁ i₂ j₁ j₂ =>
    let C₁ := (ls.getD i₁ ([], .axiomIdx 0)).1
    let C₂ := (ls.getD i₂ ([], .axiomIdx 0)).1
    let p₁ := C₁.getD j₁ dummyIRMLit
    let p₂ := C₂.getD j₂ dummyIRMLit
    decide (i₁ < idx) && decide (i₂ < idx) &&
      decide (j₁ < C₁.length) && decide (j₂ < C₂.length) &&
      decide (p₁.1.1 = p₂.1.1) && decide (p₁.1.2 = true) && decide (p₂.1.2 = false) &&
      ((annStarFreeB p₂.2 && annSubB p₂.2 p₁.2 &&
        decide (C = (removeAtIdx C₁ j₁ ++
          (removeAtIdx C₂ j₂).map fun q ↦ (q.1, annInstAux Φ q.1.1 q.2 p₁.2)).eraseDupsBy
          (· == ·))) ||
      (annStarFreeB p₁.2 && annSubB p₁.2 p₂.2 &&
        decide (C = ((removeAtIdx C₁ j₁).map (fun q ↦ (q.1, annInstAux Φ q.1.1 q.2 p₂.2)) ++
          removeAtIdx C₂ j₂).eraseDupsBy (· == ·))))

/-- Boolean verifier for an `IRM` refutation of `Φ`: `Φ` is well-formed, `ls` is nonempty, every
line passes `checkIRMStepB`, and the final line derives the empty clause `[]`. -/
@[expose] def checkIRMDerivB (Φ : PCNF) (ls : List (IRMClause × IRMStep)) : Bool :=
  Φ.wellFormedB && !ls.isEmpty &&
    (ls.zipIdx.all fun p ↦ checkIRMStepB Φ ls p.2 p.1) &&
    decide ((ls.getD (ls.length - 1) ([], .axiomIdx 0)).1 = [])

/-- Predicate expressing that every line of `ls` passes `checkIRMStepB`. -/
@[expose] def IsIRMDeriv (Φ : PCNF) (ls : List (IRMClause × IRMStep)) : Prop :=
  ∀ p ∈ ls.zipIdx, checkIRMStepB Φ ls p.2 p.1 = true

/-! ### Polynomial-time computability of `checkIRMDerivB` -/

/-- `annLookup` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annLookup :
    ComputableInPolyTime (fun p : Ann × ℕ ↦ annLookup p.1 p.2)
      (encPair encAnn encNat) (encOption encAnnVal) := by
  unfold annLookup
  have hfind : ComputableInPolyTime (fun p : Ann × ℕ ↦ p.1.find? fun q ↦ q.1 == p.2)
      (encPair encAnn encNat) (encOption (encPair encNat encAnnVal)) :=
    findWithInput (fst _ _) (beq (snd _ _).fst' (fst _ _).snd')
  exact optionMapWithInput hfind ((snd encNat encAnnVal).comp (snd _ _))

/-- `annWfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annWfB :
    ComputableInPolyTime (fun p : (PCNF × ℕ) × Ann ↦ annWfB p.1.1 p.1.2 p.2)
      (encPair (encPair encPCNF encNat) encAnn) encBool := by
  unfold annWfB
  have hall : ComputableInPolyTime
      (fun p : (PCNF × ℕ) × Ann ↦
        p.2.all fun q ↦ decide (q.1 ∈ p.1.1.univVars) && p.1.1.precedesB q.1 p.1.2)
      (encPair (encPair encPCNF encNat) encAnn) encBool := by
    have hmem : ComputableInPolyTime
        (fun r : ((PCNF × ℕ) × Ann) × (ℕ × AnnVal) ↦ decide (r.2.1 ∈ r.1.1.1.univVars))
        (encPair (encPair (encPair encPCNF encNat) encAnn) (encPair encNat encAnnVal)) encBool :=
      decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst'.fst') (snd _ _).fst'
    have hpr : ComputableInPolyTime
        (fun r : ((PCNF × ℕ) × Ann) × (ℕ × AnnVal) ↦ r.1.1.1.precedesB r.2.1 r.1.1.2)
        (encPair (encPair (encPair encPCNF encNat) encAnn) (encPair encNat encAnnVal)) encBool :=
      PCNF.computableInPolyTime_precedesB.comp
        (((fst _ _).fst'.fst'.prod (snd _ _).fst').prod (fst _ _).fst'.snd')
    exact allWithInput (snd _ _) (bool_and' hmem hpr)
  have hnd : ComputableInPolyTime
      (fun p : (PCNF × ℕ) × Ann ↦ PCNF.nodupNatB (p.2.map Prod.fst))
      (encPair (encPair encPCNF encNat) encAnn) encBool :=
    PCNF.computableInPolyTime_nodupNatB.comp (mapWithInput (snd _ _) (snd _ _).fst')
  exact bool_and' hall hnd

/-- `annStarFreeB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annStarFreeB :
    ComputableInPolyTime annStarFreeB encAnn encBool := by
  unfold annStarFreeB
  have hne : ComputableInPolyTime (fun p : AnnVal ↦ p != .star) encAnnVal encBool := of_finite _
  exact allWithInput id' (hne.comp (snd _ _).snd')

/-- `annSubB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annSubB :
    ComputableInPolyTime (fun p : Ann × Ann ↦ annSubB p.1 p.2)
      (encPair encAnn encAnn) encBool := by
  unfold annSubB
  have hbody : ComputableInPolyTime
      (fun r : (Ann × Ann) × (ℕ × AnnVal) ↦ annLookup r.1.2 r.2.1 == some r.2.2)
      (encPair (encPair encAnn encAnn) (encPair encNat encAnnVal)) encBool :=
    beq (computableInPolyTime_annLookup.comp ((fst _ _).snd'.prod (snd _ _).fst'))
      ((optionSome encAnnVal).comp (snd _ _).snd')
  exact allWithInput (fst _ _) hbody

/-- `annInstAux` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annInstAux :
    ComputableInPolyTime (fun p : (PCNF × ℕ) × (Ann × Ann) ↦ annInstAux p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encPCNF encNat) (encPair encAnn encAnn)) encAnn := by
  unfold annInstAux
  let encA := encPair (encPair encPCNF encNat) (encPair encAnn encAnn)
  have hfilt : ComputableInPolyTime
      (fun p : (PCNF × ℕ) × (Ann × Ann) ↦
        p.2.2.filter fun q ↦
          decide (q.1 ∈ p.1.1.univVars) && p.1.1.precedesB q.1 p.1.2 &&
            !(p.2.1.any fun r ↦ r.1 == q.1))
      encA encAnn := by
    have hmem : ComputableInPolyTime
        (fun r : ((PCNF × ℕ) × (Ann × Ann)) × (ℕ × AnnVal) ↦ decide (r.2.1 ∈ r.1.1.1.univVars))
        (encPair encA (encPair encNat encAnnVal)) encBool :=
      decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst'.fst') (snd _ _).fst'
    have hpr : ComputableInPolyTime
        (fun r : ((PCNF × ℕ) × (Ann × Ann)) × (ℕ × AnnVal) ↦ r.1.1.1.precedesB r.2.1 r.1.1.2)
        (encPair encA (encPair encNat encAnnVal)) encBool :=
      PCNF.computableInPolyTime_precedesB.comp
        (((fst _ _).fst'.fst'.prod (snd _ _).fst').prod (fst _ _).fst'.snd')
    have hany : ComputableInPolyTime
        (fun r : ((PCNF × ℕ) × (Ann × Ann)) × (ℕ × AnnVal) ↦ !(r.1.2.1.any fun p ↦ p.1 == r.2.1))
        (encPair encA (encPair encNat encAnnVal)) encBool :=
      bool_not.comp (anyWithInput (fst _ _).snd'.fst' (beq (snd _ _).fst' (fst _ _).snd'.fst'))
    exact filterWithInput (snd _ _).snd' (bool_and' (bool_and' hmem hpr) hany)
  exact (listAppend (encPair encNat encAnnVal)).comp ((snd _ _).fst'.prod hfilt)

/-- `annMergeAux` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_annMergeAux :
    ComputableInPolyTime (fun p : Ann × Ann ↦ annMergeAux p.1 p.2)
      (encPair encAnn encAnn) encAnn := by
  unfold annMergeAux
  let encU := encPair encNat encAnnVal
  have hm : ComputableInPolyTime (fun p : AnnVal × AnnVal ↦ p.1.merge p.2)
      (encPair encAnnVal encAnnVal) encAnnVal := of_finite _
  have hmapBody : ComputableInPolyTime
      (fun r : (Ann × Ann) × (ℕ × AnnVal) ↦
        match r.1.2.find? fun q ↦ q.1 == r.2.1 with
        | none => (r.2.1, AnnVal.star)
        | some q => (r.2.1, r.2.2.merge q.2))
      (encPair (encPair encAnn encAnn) encU) encU := by
    have hfind : ComputableInPolyTime
        (fun r : (Ann × Ann) × (ℕ × AnnVal) ↦ r.1.2.find? fun q ↦ q.1 == r.2.1)
        (encPair (encPair encAnn encAnn) encU) (encOption encU) :=
      findWithInput (fst _ _).snd' (beq (snd _ _).fst' (fst _ _).snd'.fst')
    have hnone : ComputableInPolyTime
        (fun r : (Ann × Ann) × (ℕ × AnnVal) ↦ (r.2.1, AnnVal.star))
        (encPair (encPair encAnn encAnn) encU) encU :=
      (snd _ _).fst'.prod (const AnnVal.star)
    have hsome : ComputableInPolyTime
        (fun s : ((Ann × Ann) × (ℕ × AnnVal)) × (ℕ × AnnVal) ↦ (s.1.2.1, s.1.2.2.merge s.2.2))
        (encPair (encPair (encPair encAnn encAnn) encU) encU) encU :=
      (fst _ _).snd'.fst'.prod (hm.comp ((fst _ _).snd'.snd'.prod (snd _ _).snd'))
    exact (optionElimWithInput (body := fun r q ↦ (r.2.1, r.2.2.merge q.2))
      hfind hnone hsome).of_enc_eq fun r ↦ by
      cases r.1.2.find? (fun q ↦ q.1 == r.2.1) <;> rfl
  have hleft := mapWithInput
    (f := fun (p : Ann × Ann) (q : ℕ × AnnVal) ↦
      match p.2.find? (fun s ↦ s.1 == q.1) with
      | none => (q.1, AnnVal.star)
      | some s => (q.1, q.2.merge s.2))
    (fst encAnn encAnn) hmapBody
  have hrightFilt : ComputableInPolyTime
      (fun p : Ann × Ann ↦ p.2.filter fun q ↦ !(p.1.any fun r ↦ r.1 == q.1))
      (encPair encAnn encAnn) encAnn :=
    filterWithInput (snd _ _)
      (bool_not.comp (anyWithInput (fst _ _).fst' (beq (snd _ _).fst' (fst _ _).snd'.fst')))
  have hright : ComputableInPolyTime
      (fun p : Ann × Ann ↦
        (p.2.filter fun q ↦ !(p.1.any fun r ↦ r.1 == q.1)).map fun q ↦ (q.1, AnnVal.star))
      (encPair encAnn encAnn) encAnn :=
    mapWithInput hrightFilt ((snd _ _).fst'.prod (const AnnVal.star))
  exact (listAppend encU).comp (hleft.prod hright)

/-- `irmClauseWfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_irmClauseWfB :
    ComputableInPolyTime (fun p : PCNF × IRMClause ↦ irmClauseWfB p.1 p.2)
      (encPair encPCNF encIRMClause) encBool := by
  unfold irmClauseWfB
  have hmem : ComputableInPolyTime
      (fun r : (PCNF × IRMClause) × IRMLit ↦ decide (r.2.1.1 ∈ r.1.1.existVars))
      (encPair (encPair encPCNF encIRMClause) encIRMLit) encBool :=
    decide_mem (PCNF.computableInPolyTime_existVars.comp (fst _ _).fst') (snd _ _).fst'.fst'
  have hawf : ComputableInPolyTime
      (fun r : (PCNF × IRMClause) × IRMLit ↦ annWfB r.1.1 r.2.1.1 r.2.2)
      (encPair (encPair encPCNF encIRMClause) encIRMLit) encBool :=
    computableInPolyTime_annWfB.comp (((fst _ _).fst'.prod (snd _ _).fst'.fst').prod (snd _ _).snd')
  exact allWithInput (snd _ _) (bool_and' hmem hawf)

/-- `irmTauWfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_irmTauWfB :
    ComputableInPolyTime (fun p : PCNF × List (ℕ × Bool) ↦ irmTauWfB p.1 p.2)
      (encPair encPCNF (encList (encPair encNat encBool))) encBool := by
  unfold irmTauWfB
  have hall : ComputableInPolyTime
      (fun p : PCNF × List (ℕ × Bool) ↦ p.2.all fun q ↦ decide (q.1 ∈ p.1.univVars))
      (encPair encPCNF (encList (encPair encNat encBool))) encBool :=
    allWithInput (snd _ _) (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst')
      (snd _ _).fst')
  have hnd : ComputableInPolyTime
      (fun p : PCNF × List (ℕ × Bool) ↦ PCNF.nodupNatB (p.2.map Prod.fst))
      (encPair encPCNF (encList (encPair encNat encBool))) encBool :=
    PCNF.computableInPolyTime_nodupNatB.comp (mapWithInput (snd _ _) (snd _ _).fst')
  exact bool_and' hall hnd

/-- `irmClauseNonTautB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_irmClauseNonTautB :
    ComputableInPolyTime irmClauseNonTautB (encClause encNat) encBool := by
  unfold irmClauseNonTautB
  have hl : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ ↦ (p.2.1, !p.2.2))
      (encPair (encClause encNat) (encPair encNat encBool)) (encPair encNat encBool) := by fun_prop
  exact bool_not.comp (anyWithInput id' (decide_mem (fst _ _) hl))

/-- `axiomIRMClause` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_axiomIRMClause :
    ComputableInPolyTime (fun p : PCNF × Clause ℕ ↦ axiomIRMClause p.1 p.2)
      (encPair encPCNF (encClause encNat)) encIRMClause := by
  unfold axiomIRMClause
  have hfu : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦ p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars))
      (encPair encPCNF (encClause encNat)) (encClause encNat) :=
    filterWithInput (snd _ _)
      (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst') (snd _ _).fst')
  have hmu : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        (p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars)).map fun l ↦ (l.1, AnnVal.const (!l.2)))
      (encPair encPCNF (encClause encNat)) encAnn := by
    have hc : ComputableInPolyTime (fun b : Bool ↦ AnnVal.const (!b)) encBool encAnnVal :=
      of_finite _
    exact mapWithInput hfu ((snd _ _).fst'.prod (hc.comp (snd _ _).snd'))
  have huMap : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        ((p.2.filter fun l ↦ decide (l.1 ∈ p.1.univVars)).map fun l ↦
          (l.1, AnnVal.const (!l.2))).eraseDupsBy (fun a b ↦ a.1 == b.1))
      (encPair encPCNF (encClause encNat)) encAnn :=
    eraseDupsByWithInput hmu (beq (fst _ _).snd'.fst' (snd _ _).fst')
  have hfe : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦ p.2.filter fun l ↦ decide (l.1 ∈ p.1.existVars))
      (encPair encPCNF (encClause encNat)) (encClause encNat) :=
    filterWithInput (snd _ _)
      (decide_mem (PCNF.computableInPolyTime_existVars.comp (fst _ _).fst') (snd _ _).fst')
  have hme : ComputableInPolyTime
      (fun p : PCNF × Clause ℕ ↦
        (p.2.filter fun l ↦ decide (l.1 ∈ p.1.existVars)).map fun l ↦
          (l, (((p.2.filter fun l' ↦ decide (l'.1 ∈ p.1.univVars)).map fun l' ↦
            (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).filter
            fun q ↦ p.1.precedesB q.1 l.1))
      (encPair encPCNF (encClause encNat)) encIRMClause := by
    have hsub : ComputableInPolyTime
        (fun r : (PCNF × Clause ℕ) × Literal ℕ ↦
          (((r.1.2.filter fun l' ↦ decide (l'.1 ∈ r.1.1.univVars)).map fun l' ↦
            (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).filter
            fun q ↦ r.1.1.precedesB q.1 r.2.1)
        (encPair (encPair encPCNF (encClause encNat)) (encPair encNat encBool)) encAnn :=
      filterWithInput (huMap.comp (fst _ _))
        (PCNF.computableInPolyTime_precedesB.comp
          (((fst _ _).fst'.fst'.prod (snd _ _).fst').prod (fst _ _).snd'.fst'))
    exact mapWithInput hfe ((snd _ _).prod hsub)
  exact eraseDupsByWithInput hme (beq (fst _ _).snd' (snd _ _))

/-- `removeAtIdx` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_removeAtIdx {α : Type} {encA : α ↪ List Bool} :
    ComputableInPolyTime (fun p : List α × ℕ ↦ removeAtIdx p.1 p.2)
      (encPair (encList encA) encNat) (encList encA) := by
  unfold removeAtIdx
  have hzip : ComputableInPolyTime (fun p : List α × ℕ ↦ p.1.zipIdx)
      (encPair (encList encA) encNat) (encList (encPair encA encUnary)) :=
    (zipIdx encA).comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : List α × ℕ ↦ p.1.zipIdx.filter fun q ↦ q.2 != p.2)
      (encPair (encList encA) encNat) (encList (encPair encA encUnary)) :=
    filterWithInput hzip
      (bool_not.comp (decide_eq' (unary_to_binary.comp (snd _ _).snd') (fst _ _).snd'))
  exact mapWithInput hfilt (snd _ _).fst'

/-- `removeAtTwoIdx` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_removeAtTwoIdx {α : Type} {encA : α ↪ List Bool} :
    ComputableInPolyTime (fun p : List α × (ℕ × ℕ) ↦ removeAtTwoIdx p.1 p.2.1 p.2.2)
      (encPair (encList encA) (encPair encNat encNat)) (encList encA) := by
  unfold removeAtTwoIdx
  have hzip : ComputableInPolyTime (fun p : List α × (ℕ × ℕ) ↦ p.1.zipIdx)
      (encPair (encList encA) (encPair encNat encNat)) (encList (encPair encA encUnary)) :=
    (zipIdx encA).comp (fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : List α × (ℕ × ℕ) ↦ p.1.zipIdx.filter fun q ↦ q.2 != p.2.1 && q.2 != p.2.2)
      (encPair (encList encA) (encPair encNat encNat)) (encList (encPair encA encUnary)) :=
    filterWithInput hzip
      (bool_and'
        (bool_not.comp (decide_eq' (unary_to_binary.comp (snd _ _).snd') (fst _ _).snd'.fst'))
        (bool_not.comp (decide_eq' (unary_to_binary.comp (snd _ _).snd') (fst _ _).snd'.snd')))
  exact mapWithInput hfilt (snd _ _).fst'

private def irmAxStepB
    (p : ((PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)) × ℕ) : Bool :=
  let A := p.1.1.1.matrix.getD p.2 []
  decide (p.2 < p.1.1.1.matrix.length) && irmClauseNonTautB A &&
    decide (p.1.2.1.1 = axiomIRMClause p.1.1.1 A)

private theorem computableInPolyTime_irmAxStepB :
    ComputableInPolyTime irmAxStepB
      (encPair (encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary))
        encNat) encBool := by
  unfold irmAxStepB
  let encCtx := encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary)
  let encA := encPair encCtx encNat
  have hΦ : ComputableInPolyTime
      (fun p : ((PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)) × ℕ ↦ p.1.1.1)
      encA encPCNF := (fst encCtx encNat).fst'.fst'
  have hmat : ComputableInPolyTime
      (fun p : ((PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)) × ℕ ↦
        p.1.1.1.matrix)
      encA (encList (encClause encNat)) :=
    (computableInPolyTime_pcnf_matrix hΦ).of_enc_eq (encD := encList (encClause encNat))
      fun _ ↦ rfl
  have hA : ComputableInPolyTime
      (fun p : ((PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)) × ℕ ↦
        p.1.1.1.matrix.getD p.2 [])
      encA (encClause encNat) := listGetD_binary [] hmat (snd encCtx encNat)
  have hlen : ComputableInPolyTime
      (fun p : ((PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)) × ℕ ↦
        p.1.1.1.matrix.length)
      encA encNat := unary_to_binary.comp ((length_list (encClause encNat)).comp hmat)
  exact bool_and' (bool_and' (binary_lt.comp ((snd encCtx encNat).prod hlen))
      (computableInPolyTime_irmClauseNonTautB.comp hA))
    (decide_eq' (fst encCtx encNat).snd'.fst'.fst'
      (computableInPolyTime_axiomIRMClause.comp (hΦ.prod hA)))

private abbrev IRMStepCtx : Type :=
  (PCNF × List (IRMClause × IRMStep)) × ((IRMClause × IRMStep) × ℕ)

private abbrev IRMInstCtx : Type := IRMStepCtx × (ℕ × List (ℕ × Bool))

private abbrev IRMMergeCtx : Type := IRMStepCtx × ((ℕ × ℕ) × ℕ)

private abbrev IRMResCtx : Type := IRMStepCtx × ((ℕ × ℕ) × (ℕ × ℕ))

private def irmInstStepB (p : IRMInstCtx) : Bool :=
  let C₁ := (p.1.1.2.getD p.2.1 ([], .axiomIdx 0)).1
  let τAnn : Ann := p.2.2.map fun q ↦ (q.1, AnnVal.const q.2)
  decide (p.2.1 < p.1.2.2) && irmTauWfB p.1.1.1 p.2.2 &&
    decide (p.1.2.1.1 =
      (C₁.map fun r ↦ (r.1, annInstAux p.1.1.1 r.1.1 r.2 τAnn)).eraseDupsBy (· == ·))

private theorem computableInPolyTime_irmInstStepB :
    ComputableInPolyTime irmInstStepB
      (encPair (encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary))
        (encPair encNat (encList (encPair encNat encBool)))) encBool := by
  unfold irmInstStepB
  let encCtx := encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary)
  let encI := encPair encCtx (encPair encNat (encList (encPair encNat encBool)))
  have hΦ : ComputableInPolyTime (fun p : IRMInstCtx ↦ p.1.1.1) encI encPCNF :=
    (fst _ _).fst'.fst'
  have hC1 : ComputableInPolyTime (fun p : IRMInstCtx ↦
      (p.1.1.2.getD p.2.1 ([], .axiomIdx 0)).1) encI encIRMClause :=
    (fst encIRMClause encIRMStep).comp
      (listGetD_binary ([], IRMStep.axiomIdx 0) (fst _ _).fst'.snd' (snd _ _).fst')
  have hτAnn : ComputableInPolyTime (fun p : IRMInstCtx ↦
      p.2.2.map fun q ↦ (q.1, AnnVal.const q.2)) encI encAnn := by
    have hc : ComputableInPolyTime (fun b : Bool ↦ AnnVal.const b) encBool encAnnVal :=
      of_finite _
    exact mapWithInput (snd _ _).snd' ((snd _ _).fst'.prod (hc.comp (snd _ _).snd'))
  have hlt : ComputableInPolyTime _ encI encBool :=
    binary_lt.comp ((snd _ _).fst'.prod (unary_to_binary.comp (fst _ _).snd'.snd'))
  have htwf : ComputableInPolyTime _ encI encBool :=
    computableInPolyTime_irmTauWfB.comp (hΦ.prod (snd _ _).snd')
  have hmap : ComputableInPolyTime (fun p : IRMInstCtx ↦
      (p.1.1.2.getD p.2.1 ([], .axiomIdx 0)).1.map fun r ↦
        (r.1, annInstAux p.1.1.1 r.1.1 r.2 (p.2.2.map fun q ↦ (q.1, AnnVal.const q.2))))
      encI encIRMClause :=
    mapWithInput hC1 ((snd _ _).fst'.prod
      (computableInPolyTime_annInstAux.comp
        (((hΦ.comp (fst _ _)).prod (snd _ _).fst'.fst').prod
          ((snd _ _).snd'.prod (hτAnn.comp (fst _ _))))))
  have hdedup := eraseDupsByWithInput (r := fun _ a b ↦ a == b) hmap
    (beq (fst _ _).snd' (snd _ _))
  exact bool_and' (bool_and' hlt htwf) (decide_eq' (fst _ _).snd'.fst'.fst' hdedup)

private def irmMergeStepB (p : IRMMergeCtx) : Bool :=
  let C₁ := (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1
  let p₁ := C₁.getD p.2.1.2 dummyIRMLit
  let p₂ := C₁.getD p.2.2 dummyIRMLit
  decide (p.2.1.1 < p.1.2.2) && decide (p.2.1.2 < C₁.length) &&
    decide (p.2.2 < C₁.length) && decide (p.2.1.2 ≠ p.2.2) &&
    decide (p₁.1 = p₂.1) &&
    decide (p.1.2.1.1 =
      (removeAtTwoIdx C₁ p.2.1.2 p.2.2 ++ [(p₁.1, annMergeAux p₁.2 p₂.2)]).eraseDupsBy (· == ·))

private theorem computableInPolyTime_irmMergeStepB :
    ComputableInPolyTime irmMergeStepB
      (encPair (encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary))
        (encPair (encPair encNat encNat) encNat)) encBool := by
  unfold irmMergeStepB
  let encCtx := encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary)
  let encM := encPair encCtx (encPair (encPair encNat encNat) encNat)
  have hC1 : ComputableInPolyTime (fun p : IRMMergeCtx ↦
      (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1) encM encIRMClause :=
    (fst encIRMClause encIRMStep).comp
      (listGetD_binary ([], IRMStep.axiomIdx 0) (fst _ _).fst'.snd' (snd _ _).fst'.fst')
  have hC1Len : ComputableInPolyTime _ encM encNat :=
    unary_to_binary.comp ((length_list encIRMLit).comp hC1)
  have hp1 : ComputableInPolyTime (fun p : IRMMergeCtx ↦
      (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.1.2 dummyIRMLit) encM encIRMLit :=
    listGetD_binary dummyIRMLit hC1 (snd _ _).fst'.snd'
  have hp2 : ComputableInPolyTime (fun p : IRMMergeCtx ↦
      (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.2 dummyIRMLit) encM encIRMLit :=
    listGetD_binary dummyIRMLit hC1 (snd _ _).snd'
  have hrem := computableInPolyTime_removeAtTwoIdx.comp
    (hC1.prod ((snd _ _).fst'.snd'.prod (snd _ _).snd'))
  have hsing : ComputableInPolyTime (fun p : IRMMergeCtx ↦
      [(((p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.1.2 dummyIRMLit).1,
        annMergeAux ((p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.1.2 dummyIRMLit).2
          ((p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.2 dummyIRMLit).2)])
      encM encIRMClause :=
    ((cons encIRMLit).comp
      ((hp1.fst'.prod (computableInPolyTime_annMergeAux.comp (hp1.snd'.prod hp2.snd'))).prod
        (const []))).of_enc_eq fun _ ↦ rfl
  have hresC := eraseDupsByWithInput (r := fun _ a b ↦ a == b)
    ((listAppend encIRMLit).comp (hrem.prod hsing)) (beq (fst _ _).snd' (snd _ _))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (binary_lt.comp ((snd _ _).fst'.fst'.prod (unary_to_binary.comp (fst _ _).snd'.snd')))
    (binary_lt.comp ((snd _ _).fst'.snd'.prod hC1Len)))
    (binary_lt.comp ((snd _ _).snd'.prod hC1Len)))
    (bool_not.comp (decide_eq' (snd _ _).fst'.snd' (snd _ _).snd')))
    (decide_eq' hp1.fst' hp2.fst'))
    (decide_eq' (fst _ _).snd'.fst'.fst' hresC)

private def irmResStepB (p : IRMResCtx) : Bool :=
  let C₁ := (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1
  let C₂ := (p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1
  let p₁ := C₁.getD p.2.2.1 dummyIRMLit
  let p₂ := C₂.getD p.2.2.2 dummyIRMLit
  decide (p.2.1.1 < p.1.2.2) && decide (p.2.1.2 < p.1.2.2) &&
    decide (p.2.2.1 < C₁.length) && decide (p.2.2.2 < C₂.length) &&
    decide (p₁.1.1 = p₂.1.1) && decide (p₁.1.2 = true) && decide (p₂.1.2 = false) &&
    ((annStarFreeB p₂.2 && annSubB p₂.2 p₁.2 &&
      decide (p.1.2.1.1 = (removeAtIdx C₁ p.2.2.1 ++
        (removeAtIdx C₂ p.2.2.2).map fun q ↦
          (q.1, annInstAux p.1.1.1 q.1.1 q.2 p₁.2)).eraseDupsBy (· == ·))) ||
    (annStarFreeB p₁.2 && annSubB p₁.2 p₂.2 &&
      decide (p.1.2.1.1 = ((removeAtIdx C₁ p.2.2.1).map (fun q ↦
        (q.1, annInstAux p.1.1.1 q.1.1 q.2 p₂.2)) ++
        removeAtIdx C₂ p.2.2.2).eraseDupsBy (· == ·))))

private theorem computableInPolyTime_irmResStepB :
    ComputableInPolyTime irmResStepB
      (encPair (encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary))
        (encPair (encPair encNat encNat) (encPair encNat encNat))) encBool := by
  unfold irmResStepB
  let encCtx := encPair (encPair encPCNF (encList encIRMEntry)) (encPair encIRMEntry encUnary)
  let encR := encPair encCtx (encPair (encPair encNat encNat) (encPair encNat encNat))
  have hΦ : ComputableInPolyTime (fun p : IRMResCtx ↦ p.1.1.1) encR encPCNF :=
    (fst _ _).fst'.fst'
  have hC1 : ComputableInPolyTime (fun p : IRMResCtx ↦
      (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1) encR encIRMClause :=
    (fst encIRMClause encIRMStep).comp
      (listGetD_binary ([], IRMStep.axiomIdx 0) (fst _ _).fst'.snd' (snd _ _).fst'.fst')
  have hC2 : ComputableInPolyTime (fun p : IRMResCtx ↦
      (p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1) encR encIRMClause :=
    (fst encIRMClause encIRMStep).comp
      (listGetD_binary ([], IRMStep.axiomIdx 0) (fst _ _).fst'.snd' (snd _ _).fst'.snd')
  have hC1Len : ComputableInPolyTime _ encR encNat :=
    unary_to_binary.comp ((length_list encIRMLit).comp hC1)
  have hC2Len : ComputableInPolyTime _ encR encNat :=
    unary_to_binary.comp ((length_list encIRMLit).comp hC2)
  have hp1 : ComputableInPolyTime (fun p : IRMResCtx ↦
      (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.2.1 dummyIRMLit) encR encIRMLit :=
    listGetD_binary dummyIRMLit hC1 (snd _ _).snd'.fst'
  have hp2 : ComputableInPolyTime (fun p : IRMResCtx ↦
      (p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1.getD p.2.2.2 dummyIRMLit) encR encIRMLit :=
    listGetD_binary dummyIRMLit hC2 (snd _ _).snd'.snd'
  have hD1 := computableInPolyTime_removeAtIdx.comp (hC1.prod (snd _ _).snd'.fst')
  have hD2 := computableInPolyTime_removeAtIdx.comp (hC2.prod (snd _ _).snd'.snd')
  have hB1 : ComputableInPolyTime (fun p : IRMResCtx ↦
      decide (p.1.2.1.1 = (removeAtIdx (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1 p.2.2.1 ++
        (removeAtIdx (p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1 p.2.2.2).map fun q ↦
          (q.1, annInstAux p.1.1.1 q.1.1 q.2
            ((p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.2.1
              dummyIRMLit).2)).eraseDupsBy (· == ·))) encR encBool := by
    have hm2 := mapWithInput
      (f := fun p q ↦ (q.1, annInstAux p.1.1.1 q.1.1 q.2
        ((p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1.getD p.2.2.1 dummyIRMLit).2))
      hD2 ((snd encR encIRMLit).fst'.prod
        (computableInPolyTime_annInstAux.comp
          (((hΦ.comp (fst encR encIRMLit)).prod (snd encR encIRMLit).fst'.fst').prod
            ((snd encR encIRMLit).snd'.prod (hp1.snd'.comp (fst encR encIRMLit))))))
    exact decide_eq' (fst _ _).snd'.fst'.fst'
      (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
        ((listAppend encIRMLit).comp (hD1.prod hm2)) (beq (fst _ _).snd' (snd _ _)))
  have hB2 : ComputableInPolyTime (fun p : IRMResCtx ↦
      decide (p.1.2.1.1 = ((removeAtIdx (p.1.1.2.getD p.2.1.1 ([], .axiomIdx 0)).1 p.2.2.1).map
        (fun q ↦ (q.1, annInstAux p.1.1.1 q.1.1 q.2
          ((p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1.getD p.2.2.2 dummyIRMLit).2)) ++
        removeAtIdx (p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1 p.2.2.2).eraseDupsBy (· == ·)))
      encR encBool := by
    have hm1 := mapWithInput
      (f := fun p q ↦ (q.1, annInstAux p.1.1.1 q.1.1 q.2
        ((p.1.1.2.getD p.2.1.2 ([], .axiomIdx 0)).1.getD p.2.2.2 dummyIRMLit).2))
      hD1 ((snd encR encIRMLit).fst'.prod
        (computableInPolyTime_annInstAux.comp
          (((hΦ.comp (fst encR encIRMLit)).prod (snd encR encIRMLit).fst'.fst').prod
            ((snd encR encIRMLit).snd'.prod (hp2.snd'.comp (fst encR encIRMLit))))))
    exact decide_eq' (fst _ _).snd'.fst'.fst'
      (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
        ((listAppend encIRMLit).comp (hm1.prod hD2)) (beq (fst _ _).snd' (snd _ _)))
  have hcond1 := bool_and' (computableInPolyTime_annStarFreeB.comp hp2.snd')
    (computableInPolyTime_annSubB.comp (hp2.snd'.prod hp1.snd'))
  have hcond2 := bool_and' (computableInPolyTime_annStarFreeB.comp hp1.snd')
    (computableInPolyTime_annSubB.comp (hp1.snd'.prod hp2.snd'))
  have hite := bool_or' (bool_and' hcond1 hB1) (bool_and' hcond2 hB2)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (binary_lt.comp ((snd _ _).fst'.fst'.prod (unary_to_binary.comp (fst _ _).snd'.snd')))
    (binary_lt.comp ((snd _ _).fst'.snd'.prod (unary_to_binary.comp (fst _ _).snd'.snd'))))
    (binary_lt.comp ((snd _ _).snd'.fst'.prod hC1Len)))
    (binary_lt.comp ((snd _ _).snd'.snd'.prod hC2Len)))
    (decide_eq' hp1.fst'.fst' hp2.fst'.fst'))
    (decide_eq' hp1.fst'.snd' (const true)))
    (decide_eq' hp2.fst'.snd' (const false))) hite

/-- `checkIRMDerivB` is computable in polynomial time. -/
theorem computableInPolyTime_checkIRMDerivB :
    ComputableInPolyTime (fun p : PCNF × List (IRMClause × IRMStep) ↦ checkIRMDerivB p.1 p.2)
      (encPair encPCNF (encList encIRMEntry)) encBool := by
  let encLS := encList encIRMEntry
  let encIn := encPair encPCNF encLS
  let encCtx := encPair encIn (encPair encIRMEntry encUnary)
  have hstep : ComputableInPolyTime
      (fun q : IRMStepCtx ↦ checkIRMStepB q.1.1 q.1.2 q.2.2 q.2.1) encCtx encBool := by
    have hwfC : ComputableInPolyTime (fun q : IRMStepCtx ↦ irmClauseWfB q.1.1 q.2.1.1)
        encCtx encBool :=
      computableInPolyTime_irmClauseWfB.comp ((fst _ _).fst'.prod (snd _ _).fst'.fst')
    have hsum : ComputableInPolyTime (fun q : IRMStepCtx ↦ IRMStep.toSum q.2.1.2)
        encCtx encIRMStepSum :=
      (of_eq (f := IRMStep.toSum) (encIn := encIRMStep) (encOut := encIRMStepSum)
        fun _ ↦ rfl).comp (snd _ _).fst'.snd'
    have hS2 : ComputableInPolyTime
        (fun q : (IRMStepCtx × ((ℕ × List (ℕ × Bool)) ⊕ (((ℕ × ℕ) × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))))) ×
            (((ℕ × ℕ) × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ))) ↦
          q.2.elim (fun r ↦ irmMergeStepB (q.1.1, r)) (fun r ↦ irmResStepB (q.1.1, r)))
        (encPair (encPair encCtx (encSum (encPair encNat (encList (encPair encNat encBool)))
            (encSum (encPair (encPair encNat encNat) encNat)
              (encPair (encPair encNat encNat) (encPair encNat encNat)))))
          (encSum (encPair (encPair encNat encNat) encNat)
            (encPair (encPair encNat encNat) (encPair encNat encNat)))) encBool :=
      sumElimWithInput (snd _ _)
        (computableInPolyTime_irmMergeStepB.comp ((fst _ _).fst'.fst'.prod (snd _ _)))
        (computableInPolyTime_irmResStepB.comp ((fst _ _).fst'.fst'.prod (snd _ _)))
    have hS1 : ComputableInPolyTime
        (fun q : IRMStepCtx × ((ℕ × List (ℕ × Bool)) ⊕ (((ℕ × ℕ) × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ)))) ↦
          q.2.elim (fun r ↦ irmInstStepB (q.1, r))
            (fun s ↦ s.elim (fun r ↦ irmMergeStepB (q.1, r)) (fun r ↦ irmResStepB (q.1, r))))
        (encPair encCtx (encSum (encPair encNat (encList (encPair encNat encBool)))
          (encSum (encPair (encPair encNat encNat) encNat)
            (encPair (encPair encNat encNat) (encPair encNat encNat))))) encBool :=
      sumElimWithInput (snd _ _)
        (computableInPolyTime_irmInstStepB.comp ((fst _ _).fst'.prod (snd _ _))) hS2
    have hbody := sumElimWithInput
      (left := fun q r ↦ irmAxStepB (q, r))
      (right := fun q s ↦ s.elim (fun r ↦ irmInstStepB (q, r))
        (fun t ↦ t.elim (fun r ↦ irmMergeStepB (q, r)) (fun r ↦ irmResStepB (q, r))))
      hsum computableInPolyTime_irmAxStepB hS1
    exact (bool_and' hwfC hbody).of_enc_eq fun q ↦ by
      unfold checkIRMStepB irmAxStepB irmInstStepB irmMergeStepB irmResStepB
      rcases q with ⟨⟨Φ, ls⟩, ⟨⟨C, s⟩, idx⟩⟩
      cases s <;> rfl
  unfold checkIRMDerivB
  have hwf : ComputableInPolyTime (fun p : PCNF × List (IRMClause × IRMStep) ↦ p.1.wellFormedB)
      encIn encBool := PCNF.computableInPolyTime_wellFormedB.comp (fst _ _)
  have hne : ComputableInPolyTime (fun p : PCNF × List (IRMClause × IRMStep) ↦ !p.2.isEmpty)
      encIn encBool := bool_not.comp ((listIsEmpty' encIRMEntry).comp (snd _ _))
  have hall : ComputableInPolyTime
      (fun p : PCNF × List (IRMClause × IRMStep) ↦
        p.2.zipIdx.all fun q ↦ checkIRMStepB p.1 p.2 q.2 q.1)
      encIn encBool := allWithInput ((zipIdx encIRMEntry).comp (snd _ _)) hstep
  have hlast : ComputableInPolyTime
      (fun p : PCNF × List (IRMClause × IRMStep) ↦
        decide ((p.2.getD (p.2.length - 1) ([], .axiomIdx 0)).1 = []))
      encIn encBool := by
    have hlen : ComputableInPolyTime (fun p : PCNF × List (IRMClause × IRMStep) ↦ p.2.length - 1)
        encIn encNat :=
      unary_to_binary.comp (unary_sub.comp (((length_list encIRMEntry).comp (snd _ _)).prod
        (const 1)))
    have hget : ComputableInPolyTime
        (fun p : PCNF × List (IRMClause × IRMStep) ↦
          (p.2.getD (p.2.length - 1) ([], .axiomIdx 0)).1)
        encIn encIRMClause :=
      (fst encIRMClause encIRMStep).comp (listGetD_binary ([], .axiomIdx 0) (snd _ _) hlen)
    exact decide_eq' hget (const [])
  exact bool_and' (bool_and' (bool_and' hwf hne) hall) hlast

/-! ### Basic structural lemmas for `IRM` -/

/-- Characterization of `annWfB Φ x ξ = true`. -/
theorem annWfB_eq_true_iff {Φ : PCNF} {x : ℕ} {ξ : Ann} :
    annWfB Φ x ξ = true ↔
      (∀ p ∈ ξ, p.1 ∈ Φ.univVars ∧ Φ.Precedes p.1 x) ∧ (ξ.map Prod.fst).Nodup := by
  simp only [annWfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    PCNF.precedesB_eq_true_iff, PCNF.nodupNatB_eq_true_iff]

/-- In a key-`Nodup` annotation `ξ`, `annLookup ξ u = some v` iff `(u, v) ∈ ξ`. -/
theorem annLookup_eq_some_iff_of_nodup {ξ : Ann} (hnd : (ξ.map Prod.fst).Nodup)
    {u : ℕ} {v : AnnVal} :
    annLookup ξ u = some v ↔ (u, v) ∈ ξ := by
  unfold annLookup
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u', v'⟩, hfind, rfl⟩
    have hu : u' = u := beq_iff_eq.1 (by simpa using List.find?_some hfind)
    subst hu
    exact List.mem_of_find?_eq_some hfind
  · intro hmem
    obtain ⟨p, hp⟩ : ∃ p, ξ.find? (fun q ↦ q.1 == u) = some p := by
      cases hf : ξ.find? (fun q ↦ q.1 == u) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have := (List.find?_eq_none.1 hf) (u, v) hmem
        simp at this
    refine ⟨p, hp, ?_⟩
    have hpMem := List.mem_of_find?_eq_some hp
    have hpEq : p.1 = u := beq_iff_eq.1 (by simpa using List.find?_some hp)
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hpMem
    have hij : i = j := by
      have hinj := List.nodup_iff_injective_getElem.1 hnd
      have heq : (ξ.map Prod.fst)[i]'(by simpa using hi) =
          (ξ.map Prod.fst)[j]'(by simpa using hj) := by simp [hei, hej, hpEq]
      exact congrArg Fin.val
        (hinj (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) heq)
    subst hij
    rw [hei] at hej
    exact (congrArg Prod.snd hej).symm

/-- `annLookup ξ u = none` iff no entry with key `u` occurs in `ξ`. -/
theorem annLookup_eq_none_iff {ξ : Ann} {u : ℕ} :
    annLookup ξ u = none ↔ ∀ v : AnnVal, (u, v) ∉ ξ := by
  unfold annLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h v hv
    have := h (u, v) hv
    simp at this
  · intro h p hp
    rcases p with ⟨u', v⟩
    intro heq
    exact h v (beq_iff_eq.1 heq ▸ hp)

/-- Characterization of `annStarFreeB ξ = true`. -/
theorem annStarFreeB_eq_true_iff {ξ : Ann} :
    annStarFreeB ξ = true ↔ ∀ p ∈ ξ, p.2 ≠ .star := by
  simp [annStarFreeB]

/-- Characterization of `annSubB σ ξ = true`. -/
theorem annSubB_eq_true_iff {σ ξ : Ann} :
    annSubB σ ξ = true ↔ ∀ p ∈ σ, annLookup ξ p.1 = some p.2 := by
  simp [annSubB]

/-- Instantiating by the empty annotation leaves `ξ` unchanged. -/
@[simp] theorem annInstAux_nil_right (Φ : PCNF) (x : ℕ) (ξ : Ann) :
    annInstAux Φ x ξ [] = ξ := by
  simp [annInstAux]

/-- Key list of `annInstAux Φ x ξ τ`. -/
theorem map_fst_annInstAux (Φ : PCNF) (x : ℕ) (ξ τ : Ann) :
    (annInstAux Φ x ξ τ).map Prod.fst =
      ξ.map Prod.fst ++
        (τ.filter fun q ↦
          decide (q.1 ∈ Φ.univVars) && Φ.precedesB q.1 x &&
            !(ξ.any fun p ↦ p.1 == q.1)).map Prod.fst :=
  List.map_append

/-- Key list of `annMergeAux ξ₁ ξ₂`. -/
theorem map_fst_annMergeAux (ξ₁ ξ₂ : Ann) :
    (annMergeAux ξ₁ ξ₂).map Prod.fst =
      ξ₁.map Prod.fst ++ (ξ₂.filter fun q ↦ !(ξ₁.any fun p ↦ p.1 == q.1)).map Prod.fst := by
  unfold annMergeAux
  rw [List.map_append, List.map_map, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ rfl
  congr 1; funext p; dsimp only [Function.comp_apply]
  cases ξ₂.find? (fun q ↦ q.1 == p.1) <;> rfl

/-- Characterization of `irmClauseWfB Φ C = true`. -/
theorem irmClauseWfB_eq_true_iff {Φ : PCNF} {C : IRMClause} :
    irmClauseWfB Φ C = true ↔ ∀ p ∈ C, p.1.1 ∈ Φ.existVars ∧ annWfB Φ p.1.1 p.2 = true := by
  simp [irmClauseWfB]

/-- The empty `IRM` clause is well-formed. -/
@[simp] theorem irmClauseWfB_nil (Φ : PCNF) : irmClauseWfB Φ [] = true := rfl

/-- Characterization of `irmTauWfB Φ τ = true`. -/
theorem irmTauWfB_eq_true_iff {Φ : PCNF} {τ : List (ℕ × Bool)} :
    irmTauWfB Φ τ = true ↔ (∀ p ∈ τ, p.1 ∈ Φ.univVars) ∧ (τ.map Prod.fst).Nodup := by
  simp [irmTauWfB, PCNF.nodupNatB_eq_true_iff]

/-- The empty universal assignment is well-formed. -/
@[simp] theorem irmTauWfB_nil (Φ : PCNF) : irmTauWfB Φ [] = true := rfl

/-- Characterization of `irmClauseNonTautB c = true`. -/
theorem irmClauseNonTautB_eq_true_iff {c : Clause ℕ} :
    irmClauseNonTautB c = true ↔ ∀ l ∈ c, (l.1, !l.2) ∉ c := by
  simp [irmClauseNonTautB]

/-- The empty propositional clause is non-tautological. -/
@[simp] theorem irmClauseNonTautB_nil : irmClauseNonTautB [] = true := rfl

/-- Membership characterization of `axiomIRMClause Φ A`. -/
theorem mem_axiomIRMClause_iff {Φ : PCNF} {A : Clause ℕ} {p : IRMLit} :
    p ∈ axiomIRMClause Φ A ↔
      p.1 ∈ A ∧ p.1.1 ∈ Φ.existVars ∧
        p.2 = (((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
          (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).filter
            fun q ↦ Φ.precedesB q.1 p.1.1 := by
  unfold axiomIRMClause
  rw [mem_eraseDupsBy_beq, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at hl
    exact ⟨hl.1, hl.2, rfl⟩
  · rintro ⟨hlA, hlE, hp2⟩
    refine ⟨p.1, List.mem_filter.2 ⟨hlA, decide_eq_true hlE⟩, ?_⟩
    exact Prod.ext rfl hp2.symm

/-- `axiomIRMClause Φ A` has no duplicate annotated literals. -/
theorem nodup_axiomIRMClause (Φ : PCNF) (A : Clause ℕ) : (axiomIRMClause Φ A).Nodup :=
  nodup_eraseDupsBy_beq _

/-- `axiomIRMClause Φ A` is always well-formed over `Φ`. -/
theorem irmClauseWfB_axiomIRMClause (Φ : PCNF) (A : Clause ℕ) :
    irmClauseWfB Φ (axiomIRMClause Φ A) = true := by
  rw [irmClauseWfB_eq_true_iff]
  intro p hp
  obtain ⟨_, hpE, hp2⟩ := mem_axiomIRMClause_iff.1 hp
  refine ⟨hpE, annWfB_eq_true_iff.2 ⟨fun r hr ↦ ?_, ?_⟩⟩
  · rw [hp2, List.mem_filter, PCNF.precedesB_eq_true_iff] at hr
    have hsub : (((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
        (l'.1, AnnVal.const (!l'.2))).eraseDupsBy (fun a b ↦ a.1 == b.1)).Sublist
        ((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
          (l'.1, AnnVal.const (!l'.2))) := by
      clear hr hp2 hpE hp
      generalize ((A.filter fun l' ↦ decide (l'.1 ∈ Φ.univVars)).map fun l' ↦
        (l'.1, AnnVal.const (!l'.2))) = l
      induction hn : l.length using Nat.strongRecOn generalizing l with
      | ind n ih =>
        cases l with
        | nil => simp
        | cons a t =>
          simp only [List.length_cons] at hn
          rw [List.eraseDupsBy_cons]
          exact ((ih _ ((List.length_filter_le _ _).trans_lt (by omega)) _ rfl).trans
            List.filter_sublist).cons_cons a
    obtain ⟨l', hl', hle⟩ := List.mem_map.1 (hsub.subset hr.1)
    exact ⟨by rw [← hle]; exact of_decide_eq_true (List.mem_filter.1 hl').2, hr.2⟩
  · rw [hp2]
    exact (nodup_map_eraseDupsBy_key Prod.fst _).sublist (List.filter_sublist.map Prod.fst)

/-- Length of `removeAtIdx l j` is at most `l.length`. -/
theorem length_removeAtIdx_le {α : Type*} (l : List α) (j : ℕ) :
    (removeAtIdx l j).length ≤ l.length := by
  unfold removeAtIdx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Length of `removeAtTwoIdx l j₁ j₂` is at most `l.length`. -/
theorem length_removeAtTwoIdx_le {α : Type*} (l : List α) (j₁ j₂ : ℕ) :
    (removeAtTwoIdx l j₁ j₂).length ≤ l.length := by
  unfold removeAtTwoIdx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Removing two distinct valid indices drops the length by at least 2. -/
theorem length_removeAtTwoIdx_add_two_le {α : Type*} {l : List α} {j₁ j₂ : ℕ}
    (h₁ : j₁ < l.length) (h₂ : j₂ < l.length) (hne : j₁ ≠ j₂) :
    (removeAtTwoIdx l j₁ j₂).length + 2 ≤ l.length := by
  classical
  have hmem1 : (l[j₁], j₁) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem h₁]
  have hmem2 : (l[j₂], j₂) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem h₂]
  have hndZ : l.zipIdx.Nodup := List.nodup_iff_injective_getElem.2 fun i j h ↦
    Fin.ext (by simpa [List.getElem_zipIdx] using congrArg Prod.snd h)
  have hcard := Finset.card_le_card (s := (l.zipIdx.filter fun r ↦
      r.2 != j₁ && r.2 != j₂).toFinset ∪ {(l[j₁], j₁), (l[j₂], j₂)})
    (t := l.zipIdx.toFinset) (by
      intro x hx
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with hx | rfl | rfl
      · exact List.mem_of_mem_filter hx
      · exact hmem1
      · exact hmem2)
  rw [Finset.card_union_of_disjoint, Finset.card_pair, List.toFinset_card_of_nodup hndZ,
    List.toFinset_card_of_nodup (hndZ.sublist List.filter_sublist)] at hcard
  · simpa [removeAtTwoIdx] using hcard
  · intro heq; exact hne (congrArg Prod.snd heq)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hx1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact hx1.2.1 rfl
    · exact hx1.2.2 rfl

/-- Step-check equation for `.axiomIdx`. -/
theorem checkIRMStepB_axiomIdx (Φ : PCNF) (ls : List (IRMClause × IRMStep)) (idx : ℕ)
    (C : IRMClause) (aIdx : ℕ) :
    checkIRMStepB Φ ls idx (C, .axiomIdx aIdx) =
      (irmClauseWfB Φ C &&
        (decide (aIdx < Φ.matrix.length) && irmClauseNonTautB (Φ.matrix.getD aIdx []) &&
          decide (C = axiomIRMClause Φ (Φ.matrix.getD aIdx [])))) := rfl

/-- Step-check equation for `.inst`. -/
theorem checkIRMStepB_inst (Φ : PCNF) (ls : List (IRMClause × IRMStep)) (idx : ℕ)
    (C : IRMClause) (i : ℕ) (τ : List (ℕ × Bool)) :
    checkIRMStepB Φ ls idx (C, .inst i τ) =
      (irmClauseWfB Φ C &&
        (decide (i < idx) && irmTauWfB Φ τ &&
          decide (C = ((ls.getD i ([], .axiomIdx 0)).1.map fun p ↦
            (p.1, annInstAux Φ p.1.1 p.2 (τ.map fun q ↦ (q.1, AnnVal.const q.2)))).eraseDupsBy
              (· == ·)))) := rfl

/-- Step-check equation for `.merge`. -/
theorem checkIRMStepB_merge (Φ : PCNF) (ls : List (IRMClause × IRMStep)) (idx : ℕ)
    (C : IRMClause) (i j₁ j₂ : ℕ) :
    checkIRMStepB Φ ls idx (C, .merge i j₁ j₂) =
      (irmClauseWfB Φ C &&
        (let C₁ := (ls.getD i ([], .axiomIdx 0)).1
         let p₁ := C₁.getD j₁ dummyIRMLit
         let p₂ := C₁.getD j₂ dummyIRMLit
         decide (i < idx) && decide (j₁ < C₁.length) && decide (j₂ < C₁.length) &&
           decide (j₁ ≠ j₂) && decide (p₁.1 = p₂.1) &&
           decide (C = (removeAtTwoIdx C₁ j₁ j₂ ++ [(p₁.1, annMergeAux p₁.2 p₂.2)]).eraseDupsBy
             (· == ·)))) := rfl

/-- Step-check equation for `.res`. -/
theorem checkIRMStepB_res (Φ : PCNF) (ls : List (IRMClause × IRMStep)) (idx : ℕ)
    (C : IRMClause) (i₁ i₂ j₁ j₂ : ℕ) :
    checkIRMStepB Φ ls idx (C, .res i₁ i₂ j₁ j₂) =
      (irmClauseWfB Φ C &&
        (let C₁ := (ls.getD i₁ ([], .axiomIdx 0)).1
         let C₂ := (ls.getD i₂ ([], .axiomIdx 0)).1
         let p₁ := C₁.getD j₁ dummyIRMLit
         let p₂ := C₂.getD j₂ dummyIRMLit
         decide (i₁ < idx) && decide (i₂ < idx) &&
           decide (j₁ < C₁.length) && decide (j₂ < C₂.length) &&
           decide (p₁.1.1 = p₂.1.1) && decide (p₁.1.2 = true) && decide (p₂.1.2 = false) &&
           ((annStarFreeB p₂.2 && annSubB p₂.2 p₁.2 &&
             decide (C = (removeAtIdx C₁ j₁ ++
               (removeAtIdx C₂ j₂).map fun q ↦ (q.1, annInstAux Φ q.1.1 q.2 p₁.2)).eraseDupsBy
               (· == ·))) ||
           (annStarFreeB p₁.2 && annSubB p₁.2 p₂.2 &&
             decide (C = ((removeAtIdx C₁ j₁).map (fun q ↦ (q.1, annInstAux Φ q.1.1 q.2 p₂.2)) ++
               removeAtIdx C₂ j₂).eraseDupsBy (· == ·)))))) := rfl

/-- Membership characterization of `annInstAux`. -/
theorem mem_annInstAux_iff {Φ : PCNF} {x : ℕ} {ξ τ : Ann} {u : ℕ} {v : AnnVal} :
    (u, v) ∈ annInstAux Φ x ξ τ ↔
      (u, v) ∈ ξ ∨
        ((u, v) ∈ τ ∧ u ∈ Φ.univVars ∧ Φ.Precedes u x ∧ ∀ v', (u, v') ∉ ξ) := by
  unfold annInstAux
  rw [List.mem_append, List.mem_filter]
  simp only [Bool.and_eq_true, decide_eq_true_eq, PCNF.precedesB_eq_true_iff, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq]
  constructor
  · rintro (h | ⟨h1, ⟨h2, h3⟩, h4⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, fun v' hv' ↦ h4 (u, v') hv' rfl⟩
  · rintro (h | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h1, ⟨h2, h3⟩, fun p hp heq ↦ ?_⟩
      rcases p with ⟨pu, pv⟩
      dsimp only at heq; subst heq
      exact h4 pv hp

/-- `annInstAux` preserves `annWfB` when `τ` has duplicate-free keys. -/
theorem annWfB_annInstAux {Φ : PCNF} {x : ℕ} {ξ τ : Ann}
    (hξ : annWfB Φ x ξ = true) (hndτ : (τ.map Prod.fst).Nodup) :
    annWfB Φ x (annInstAux Φ x ξ τ) = true := by
  rw [annWfB_eq_true_iff] at hξ ⊢
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases mem_annInstAux_iff.1 hp with h1 | ⟨_, h2, h3, _⟩
    · exact hξ.1 p h1
    · exact ⟨h2, h3⟩
  · unfold annInstAux
    rw [List.map_append, List.nodup_append]
    refine ⟨hξ.2, hndτ.sublist (List.filter_sublist.map Prod.fst), fun a ha b hb heq ↦ ?_⟩
    subst heq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_filter] at hq
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
    have := hq.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this.2 p hp hpe

/-- Membership characterization of `annMergeAux`. -/
theorem mem_annMergeAux_iff {ξ₁ ξ₂ : Ann}
    (_hnd₁ : (ξ₁.map Prod.fst).Nodup) (hnd₂ : (ξ₂.map Prod.fst).Nodup) {u : ℕ} {v : AnnVal} :
    (u, v) ∈ annMergeAux ξ₁ ξ₂ ↔
      (∃ v₁, (u, v₁) ∈ ξ₁ ∧
        ((∃ v₂, (u, v₂) ∈ ξ₂ ∧ v = v₁.merge v₂) ∨ ((∀ v₂, (u, v₂) ∉ ξ₂) ∧ v = .star))) ∨
      ((∀ v₁, (u, v₁) ∉ ξ₁) ∧ (∃ v₂, (u, v₂) ∈ ξ₂) ∧ v = .star) := by
  unfold annMergeAux
  rw [List.mem_append, List.mem_map, List.mem_map]
  have hnot1 : (∀ v₁, (u, v₁) ∉ ξ₁) ↔ (!(ξ₁.any fun p ↦ p.1 == u)) = true := by
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq, Prod.forall]
    exact ⟨fun h a b hab ha ↦ by subst ha; exact h b hab, fun h b hb ↦ h u b hb rfl⟩
  constructor
  · rintro (⟨p, hp, hpe⟩ | ⟨q, hq, hqe⟩)
    · cases hf : ξ₂.find? (fun q ↦ q.1 == p.1) with
      | none =>
        simp only [hf] at hpe
        have hpu : p.1 = u := congrArg Prod.fst hpe
        have hv : v = .star := (congrArg Prod.snd hpe).symm
        subst hpu hv
        refine Or.inl ⟨p.2, hp, Or.inr ⟨fun v₂ hv₂ ↦ ?_, rfl⟩⟩
        have := (List.find?_eq_none.1 hf) (p.1, v₂) hv₂
        simp at this
      | some q =>
        simp only [hf] at hpe
        have hpu : p.1 = u := congrArg Prod.fst hpe
        have hqu : q.1 = u := (beq_iff_eq.1 (by simpa using List.find?_some hf)).trans hpu
        refine Or.inl ⟨p.2, hpu ▸ hp, Or.inl ⟨q.2, hqu ▸ List.mem_of_find?_eq_some hf,
          (congrArg Prod.snd hpe).symm⟩⟩
    · rw [List.mem_filter] at hq
      have hqu : q.1 = u := congrArg Prod.fst hqe
      have hv : v = .star := (congrArg Prod.snd hqe).symm
      subst hqu hv
      exact Or.inr ⟨hnot1.2 hq.2, ⟨q.2, hq.1⟩, rfl⟩
  · rintro (⟨v₁, h1, ⟨v₂, h2, rfl⟩ | ⟨hnot2, rfl⟩⟩ | ⟨hnot1', ⟨v₂, h2⟩, rfl⟩)
    · refine Or.inl ⟨(u, v₁), h1, ?_⟩
      have hf : ξ₂.find? (fun q ↦ q.1 == u) = some (u, v₂) := by
        have := (annLookup_eq_some_iff_of_nodup hnd₂).2 h2
        unfold annLookup at this
        rw [Option.map_eq_some_iff] at this
        obtain ⟨⟨q1, q2⟩, hqf, hqe⟩ := this
        have hqu : q1 = u := beq_iff_eq.1 (by simpa using List.find?_some hqf)
        dsimp only at hqe; subst hqu hqe; exact hqf
      simp [hf]
    · refine Or.inl ⟨(u, v₁), h1, ?_⟩
      have hf : ξ₂.find? (fun q ↦ q.1 == u) = none :=
        List.find?_eq_none.2 fun q hq ↦ by
          simp only [beq_iff_eq]
          rintro rfl; exact hnot2 q.2 hq
      simp [hf]
    · exact Or.inr ⟨(u, v₂), List.mem_filter.2 ⟨h2, hnot1.1 hnot1'⟩, rfl⟩

/-- `annMergeAux` preserves `annWfB`. -/
theorem annWfB_annMergeAux {Φ : PCNF} {x : ℕ} {ξ₁ ξ₂ : Ann}
    (h₁ : annWfB Φ x ξ₁ = true) (h₂ : annWfB Φ x ξ₂ = true) :
    annWfB Φ x (annMergeAux ξ₁ ξ₂) = true := by
  rw [annWfB_eq_true_iff] at h₁ h₂ ⊢
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases (mem_annMergeAux_iff h₁.2 h₂.2).1 hp with ⟨v₁, hv₁, _⟩ | ⟨-, ⟨v₂, hv₂⟩, _⟩
    · exact h₁.1 (p.1, v₁) hv₁
    · exact h₂.1 (p.1, v₂) hv₂
  · rw [map_fst_annMergeAux, List.nodup_append]
    refine ⟨h₁.2, h₂.2.sublist (List.filter_sublist.map Prod.fst), fun a ha b hb heq ↦ ?_⟩
    subst heq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_filter] at hq
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
    have := hq.2
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
    exact this p hp hpe

/-- Membership in `removeAtIdx l j` with `j < l.length`. -/
theorem mem_removeAtIdx_iff {α : Type*} {l : List α} {j : ℕ} {a : α} :
    a ∈ removeAtIdx l j ↔ ∃ (i : ℕ) (hi : i < l.length), i ≠ j ∧ l[i] = a := by
  unfold removeAtIdx
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, i⟩, hmem, rfl⟩
    rw [List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    obtain ⟨⟨hi, hli⟩, hne⟩ := hmem
    exact ⟨i, hi, bne_iff_ne.1 hne, hli⟩
  · rintro ⟨i, hi, hne, rfl⟩
    refine ⟨(l[i], i), List.mem_filter.2 ⟨?_, bne_iff_ne.2 hne⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]

/-- Membership in `removeAtTwoIdx l j₁ j₂`. -/
theorem mem_removeAtTwoIdx_iff {α : Type*} {l : List α} {j₁ j₂ : ℕ} {a : α} :
    a ∈ removeAtTwoIdx l j₁ j₂ ↔
      ∃ (i : ℕ) (hi : i < l.length), i ≠ j₁ ∧ i ≠ j₂ ∧ l[i] = a := by
  unfold removeAtTwoIdx
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, i⟩, hmem, rfl⟩
    rw [List.mem_filter, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hmem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hmem
    exact ⟨i, hmem.1.1, hmem.2.1, hmem.2.2, hmem.1.2⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩
    refine ⟨(l[i], i), List.mem_filter.2 ⟨?_, by simp [h1, h2]⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]

/-- Characterization of `checkIRMDerivB Φ ls = true`. -/
theorem checkIRMDerivB_eq_true_iff {Φ : PCNF} {ls : List (IRMClause × IRMStep)} :
    checkIRMDerivB Φ ls = true ↔
      Φ.WellFormed ∧ ls ≠ [] ∧ IsIRMDeriv Φ ls ∧
        (ls.getD (ls.length - 1) ([], .axiomIdx 0)).1 = [] := by
  simp only [checkIRMDerivB, Bool.and_eq_true, PCNF.wellFormedB_eq_true_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, IsIRMDeriv, and_assoc]

/-- Every line of a valid `IsIRMDeriv` is well-formed (`irmClauseWfB Φ C = true`). -/
theorem IsIRMDeriv.clauseWfB {Φ : PCNF} {ls : List (IRMClause × IRMStep)}
    (h : IsIRMDeriv Φ ls) {k : ℕ} (hk : k < ls.length) :
    irmClauseWfB Φ (ls[k]).1 = true := by
  have hmem : (ls[k], k) ∈ ls.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
  have hs := h _ hmem
  unfold checkIRMStepB at hs
  simp only [Bool.and_eq_true] at hs
  exact hs.1

/-- Appending a valid step preserves `IsIRMDeriv`. -/
theorem IsIRMDeriv.append_step {Φ : PCNF} {ls : List (IRMClause × IRMStep)}
    (h : IsIRMDeriv Φ ls) {entry : IRMClause × IRMStep}
    (hstep : checkIRMStepB Φ (ls ++ [entry]) ls.length entry = true) :
    IsIRMDeriv Φ (ls ++ [entry]) := by
  have step_mono : ∀ (i : ℕ) (e : IRMClause × IRMStep), i < ls.length →
      checkIRMStepB Φ ls i e = true → checkIRMStepB Φ (ls ++ [entry]) i e = true := by
    intro i e hi hs
    unfold checkIRMStepB at hs ⊢
    rcases e with ⟨C, s⟩
    cases s with
    | axiomIdx _ => exact hs
    | inst j τ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have hj : j < ls.length := hs.2.1.1.trans hi
      rw [List.getD_eq_getElem _ _ hj] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
      exact hs
    | merge j k₁ k₂ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have hj : j < ls.length := hs.2.1.1.1.1.1.trans hi
      rw [List.getD_eq_getElem _ _ hj] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
      exact hs
    | res i₁ i₂ j₁ j₂ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
      have h1 : i₁ < ls.length := hs.2.1.1.1.1.1.1.1.trans hi
      have h2 : i₂ < ls.length := hs.2.1.1.1.1.1.1.2.trans hi
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left h1, List.getElem_append_left h2]
      exact hs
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
    rw [hpe, heq]
    exact hstep

end PrenexQBF
end PaperLib
