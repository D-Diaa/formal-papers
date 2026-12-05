module

public import PaperLib.Computability.ProofComplexity.MergeResolution.Basic
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Polynomial-Time Computability of Merge Resolution Verifiers

This module proves polynomial-time computability of the Merge Resolution merge-map isomorphism
checker (`MergeMap.isIsoB`), merge-map combination (`MergeMap.mergeStepB`), and both the general
(`checkMResDerivB`) and regular (`checkMResRegularB`) Merge Resolution refutation verifiers, all
under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_isIsoB`: polynomial-time computability of
  `MergeMap.isIsoB`.
* `PaperLib.PrenexQBF.computableInPolyTime_checkMResDerivB`: polynomial-time computability
  of `checkMResDerivB mode`.
* `PaperLib.PrenexQBF.computableInPolyTime_checkMResRegularB`: polynomial-time computability
  of `checkMResRegularB mode`.

## References

* O. Beyersdorff, J. Blinkhorn, and M. Mahajan, "Building strategies into QBF proofs",
  *Journal of Automated Reasoning* 64(1):125–145, 2020, doi:10.1007/s10817-019-09513-3.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a single `(id, MergeNode)` table entry. -/
abbrev encNodeEntry : (ℕ × MergeNode) ↪ List Bool := encPair encNat encMergeNode

/-- Encoding of a `MergeMap` node table. -/
abbrev encNodeTable : List (ℕ × MergeNode) ↪ List Bool := encList encNodeEntry

/-- Encoding of a node-ID pair `(u₁, u₂)`. -/
abbrev encIdPair : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat

/-- Encoding of a node-pair relation list. -/
abbrev encRel : List (ℕ × ℕ) ↪ List Bool := encList encIdPair

private theorem length_le_encList_pt {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | _ :: t => by
    have := length_le_encList_pt enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

private theorem length_mem_le_encList_pt {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | _ :: _, _, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have := length_mem_le_encList_pt enc ht; omega

private theorem length_encList_le_pt {α : Type*} (enc : α ↪ List Bool) :
    ∀ (l : List α) {B : ℕ}, (∀ a ∈ l, (enc a).length ≤ B) →
      (encList enc l).length ≤ l.length * (2 * B + 1)
  | [], _, _ => by simp
  | a :: t, B, h => by
    have ha := h a (by simp)
    have ht := length_encList_le_pt enc t fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]; omega

private theorem length_flatMap_le_pt {α β : Type*} (f : α → List β) :
    ∀ (l : List α) (k : ℕ), (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ k * l.length
  | [], _, _ => by simp
  | a :: t, k, h => by
    have ha := h a (by simp)
    have ht := length_flatMap_le_pt f t k fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem length_eraseDupsBy_le_pt {α : Type*} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).length ≤ l.length := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn; rw [List.eraseDupsBy_cons, List.length_cons, ← hn]
      have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
        (List.length_filter_le _ _).trans_lt (by omega)
      exact Nat.succ_le_succ ((ih _ hlt _ rfl).trans (List.length_filter_le _ _))

private theorem mem_eraseDupsBy_subset_pt {α : Type*} (r : α → α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.eraseDupsBy r → x ∈ l := fun l ↦ by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro x hx
    cases l with
    | nil => simp at hx
    | cons a t =>
      simp only [List.length_cons] at hn; rw [List.eraseDupsBy_cons, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact List.mem_cons_self
      · have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
          (List.length_filter_le _ _).trans_lt (by omega)
        exact List.mem_cons_of_mem _ (List.mem_of_mem_filter (ih _ hlt _ rfl ht))

/-- `MergeMap.nodeLookup` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nodeLookup :
    ComputableInPolyTime (fun p : List (ℕ × MergeNode) × ℕ ↦ MergeMap.nodeLookup p.1 p.2)
      (encPair encNodeTable encNat) (encOption encMergeNode) := by
  have hfind := findWithInput (test := fun (p : List (ℕ × MergeNode) × ℕ) (q : ℕ × MergeNode) ↦
      q.1 == p.2) (fst encNodeTable encNat)
    (beq (snd (encPair encNodeTable encNat) encNodeEntry).fst'
      (fst (encPair encNodeTable encNat) encNodeEntry).snd')
  exact (optionMapWithInput (f := fun _ q ↦ q.2) hfind
    ((snd encNat encMergeNode).comp (snd _ _))).of_enc_eq fun _ ↦ rfl

/-- `MergeMap.idsSortedB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_idsSortedB :
    ComputableInPolyTime MergeMap.idsSortedB encNodeTable encBool := by
  have hzip : ComputableInPolyTime (fun ns : List (ℕ × MergeNode) ↦ ns.zip ns.tail)
      encNodeTable (encList (encPair encNodeEntry encNodeEntry)) :=
    (zip encNodeEntry encNodeEntry).comp (id'.prod (listTail encNodeEntry))
  exact (allWithInput hzip
    (binary_lt.comp ((snd _ _).fst'.fst'.prod (snd _ _).snd'.fst'))).of_enc_eq fun _ ↦ rfl

/-- `MergeMap.wfB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_wfB :
    ComputableInPolyTime (fun p : ((PCNF × ℕ) × ℕ) × MergeMap ↦ p.2.wfB p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encPCNF encNat) encNat) encMergeMap) encBool := by
  let encCtx := encPair (encPair encPCNF encNat) encNat
  have hopt : ComputableInPolyTime (fun p : ((PCNF × ℕ) × ℕ) × MergeMap ↦ p.2.toOpt)
      (encPair encCtx encMergeMap) encMergeMapOpt :=
    (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
      fun _ ↦ rfl).comp (snd _ _)
  have hdag : ComputableInPolyTime
      (fun q : (((PCNF × ℕ) × ℕ) × MergeMap) × (ℕ × List (ℕ × MergeNode)) ↦
        MergeMap.idsSortedB q.2.2 &&
        (q.2.2.any fun p ↦ p.1 == q.2.1) &&
        (q.2.2.all fun p ↦
          decide (p.1 < q.1.1.2) &&
          match p.2 with
          | .const _ => true
          | .branch x a b =>
            decide (x ∈ q.1.1.1.1.existVars) && q.1.1.1.1.precedesB x q.1.1.1.2 &&
            decide (a < p.1) && decide (b < p.1) &&
            (q.2.2.any fun r ↦ r.1 == a) && (q.2.2.any fun r ↦ r.1 == b)))
      (encPair (encPair encCtx encMergeMap) (encPair encNat encNodeTable)) encBool := by
    let encD := encPair (encPair encCtx encMergeMap) (encPair encNat encNodeTable)
    have hs := computableInPolyTime_idsSortedB.comp
      (snd (encPair encCtx encMergeMap) (encPair encNat encNodeTable)).snd'
    have hroot := anyWithInput (test := fun q p ↦ p.1 == q.2.1)
      (snd (encPair encCtx encMergeMap) (encPair encNat encNodeTable)).snd'
      (beq (snd encD encNodeEntry).fst' (fst encD encNodeEntry).snd'.fst')
    have hnode : ComputableInPolyTime
        (fun r : ((((PCNF × ℕ) × ℕ) × MergeMap) × (ℕ × List (ℕ × MergeNode))) ×
            (ℕ × MergeNode) ↦
          decide (r.2.1 < r.1.1.1.2) &&
          match r.2.2 with
          | .const _ => true
          | .branch x a b =>
            decide (x ∈ r.1.1.1.1.1.existVars) && r.1.1.1.1.1.precedesB x r.1.1.1.1.2 &&
            decide (a < r.2.1) && decide (b < r.2.1) &&
            (r.1.2.2.any fun q ↦ q.1 == a) && (r.1.2.2.any fun q ↦ q.1 == b))
        (encPair encD encNodeEntry) encBool := by
      let encN := encPair encD encNodeEntry
      have hsum : ComputableInPolyTime (fun r : (_ × (ℕ × MergeNode)) ↦ r.2.2.toSum)
          encN encMergeNodeSum :=
        (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
          fun _ ↦ rfl).comp (snd _ _).snd'
      have hbr : ComputableInPolyTime
          (fun s : ((((((PCNF × ℕ) × ℕ) × MergeMap) × (ℕ × List (ℕ × MergeNode))) ×
              (ℕ × MergeNode)) × ((ℕ × ℕ) × ℕ)) ↦
            decide (s.2.1.1 ∈ s.1.1.1.1.1.1.existVars) &&
            s.1.1.1.1.1.1.precedesB s.2.1.1 s.1.1.1.1.1.2 &&
            decide (s.2.1.2 < s.1.2.1) && decide (s.2.2 < s.1.2.1) &&
            (s.1.1.2.2.any fun q ↦ q.1 == s.2.1.2) &&
            (s.1.1.2.2.any fun q ↦ q.1 == s.2.2))
          (encPair encN (encPair (encPair encNat encNat) encNat)) encBool := by
        let encBr := encPair (encPair encNat encNat) encNat
        have h1 := decide_mem (PCNF.computableInPolyTime_existVars.comp
          (fst encN encBr).fst'.fst'.fst'.fst'.fst') (snd encN encBr).fst'.fst'
        have h2 := PCNF.computableInPolyTime_precedesB.comp
          (((fst encN encBr).fst'.fst'.fst'.fst'.fst'.prod
            (snd encN encBr).fst'.fst').prod (fst encN encBr).fst'.fst'.fst'.fst'.snd')
        have h3 := binary_lt.comp ((snd encN encBr).fst'.snd'.prod (fst encN encBr).snd'.fst')
        have h4 := binary_lt.comp ((snd encN encBr).snd'.prod (fst encN encBr).snd'.fst')
        have h5 := anyWithInput (test := fun s q ↦ q.1 == s.2.1.2)
          (fst encN encBr).fst'.snd'.snd'
          (beq (snd (encPair encN encBr) encNodeEntry).fst'
            (fst (encPair encN encBr) encNodeEntry).snd'.fst'.snd')
        have h6 := anyWithInput (test := fun s q ↦ q.1 == s.2.2)
          (fst encN encBr).fst'.snd'.snd'
          (beq (snd (encPair encN encBr) encNodeEntry).fst'
            (fst (encPair encN encBr) encNodeEntry).snd'.snd')
        exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6
      have hm := sumElimWithInput (left := fun _ _ ↦ true)
        (right := fun (r : ((((PCNF × ℕ) × ℕ) × MergeMap) × (ℕ × List (ℕ × MergeNode))) ×
            (ℕ × MergeNode)) (s : (ℕ × ℕ) × ℕ) ↦
          decide (s.1.1 ∈ r.1.1.1.1.1.existVars) &&
          r.1.1.1.1.1.precedesB s.1.1 r.1.1.1.1.2 &&
          decide (s.1.2 < r.2.1) && decide (s.2 < r.2.1) &&
          (r.1.2.2.any fun q ↦ q.1 == s.1.2) && (r.1.2.2.any fun q ↦ q.1 == s.2))
        hsum (const true) hbr
      have hlt := binary_lt.comp
        ((snd encD encNodeEntry).fst'.prod (fst encD encNodeEntry).fst'.fst'.snd')
      exact (bool_and' hlt hm).of_enc_eq fun r ↦ by cases r.2.2 <;> rfl
    exact bool_and' (bool_and' hs hroot) (allWithInput (snd _ _).snd' hnode)
  exact (optionElimWithInput
    (body := fun (p : ((PCNF × ℕ) × ℕ) × MergeMap) (d : ℕ × List (ℕ × MergeNode)) ↦
      MergeMap.idsSortedB d.2 && (d.2.any fun q ↦ q.1 == d.1) &&
      (d.2.all fun q ↦ decide (q.1 < p.1.2) && match q.2 with
        | .const _ => true
        | .branch x a b =>
          decide (x ∈ p.1.1.1.existVars) && p.1.1.1.precedesB x p.1.1.2 &&
          decide (a < q.1) && decide (b < q.1) &&
          (d.2.any fun r ↦ r.1 == a) && (d.2.any fun r ↦ r.1 == b)))
    hopt (const true) hdag).of_enc_eq fun p ↦ by
    rcases p with ⟨⟨⟨Φ, u⟩, idB⟩, M⟩; cases M <;> rfl

/-- `MergeMap.isoExpandStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isoExpandStep :
    ComputableInPolyTime
      (fun p : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ) ↦
        MergeMap.isoExpandStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNodeTable encNodeTable) encRel) encRel := by
  let encP := encPair (encPair encNodeTable encNodeTable) encRel
  have hgt : ComputableInPolyTime
      (fun p : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ) ↦
        decide (p.1.1.length < p.2.length)) encP encBool :=
    binary_lt.comp
      ((unary_to_binary.comp ((length_list encNodeEntry).comp (fst _ _).fst')).prod
        (unary_to_binary.comp ((length_list encIdPair).comp (snd _ _))))
  have hflat : ComputableInPolyTime
      (fun p : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ) ↦
        p.2.flatMap fun q ↦
          match MergeMap.nodeLookup p.1.1 q.1, MergeMap.nodeLookup p.1.2 q.2 with
          | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
          | _, _ => []) encP encRel := by
    have hbody : ComputableInPolyTime
        (fun r : ((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          match MergeMap.nodeLookup r.1.1.1 r.2.1, MergeMap.nodeLookup r.1.1.2 r.2.2 with
          | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
          | _, _ => []) (encPair encP encIdPair) encRel := by
      let encB := encPair encP encIdPair
      have hlu1 : ComputableInPolyTime
          (fun r : ((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            MergeMap.nodeLookup r.1.1.1 r.2.1) encB (encOption encMergeNode) :=
        computableInPolyTime_nodeLookup.comp
          ((fst encP encIdPair).fst'.fst'.prod (snd encP encIdPair).fst')
      have hlu2 : ComputableInPolyTime
          (fun r : ((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            MergeMap.nodeLookup r.1.1.2 r.2.2) encB (encOption encMergeNode) :=
        computableInPolyTime_nodeLookup.comp
          ((fst encP encIdPair).fst'.snd'.prod (snd encP encIdPair).snd')
      have hnd1 : ComputableInPolyTime
          (fun s : (((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ)) ×
              MergeNode ↦ s.2.toSum)
          (encPair encB encMergeNode) encMergeNodeSum :=
        (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
          fun _ ↦ rfl).comp (snd _ _)
      have hbranch1 : ComputableInPolyTime
          (fun t : ((((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ)) ×
              MergeNode) × ((ℕ × ℕ) × ℕ) ↦
            match MergeMap.nodeLookup t.1.1.1.1.2 t.1.1.2.2 with
            | some (.branch _ a₂ b₂) => [(t.2.1.2, a₂), (t.2.2, b₂)]
            | _ => [])
          (encPair (encPair encB encMergeNode)
            (encPair (encPair encNat encNat) encNat)) encRel := by
        let encBr := encPair (encPair encNat encNat) encNat
        let encT := encPair (encPair encB encMergeNode) encBr
        have hlu2' := hlu2.comp (fst (encPair encB encMergeNode) encBr).fst'
        have hsum2 : ComputableInPolyTime
            (fun u : (_ × MergeNode) ↦ u.2.toSum)
            (encPair encT encMergeNode) encMergeNodeSum :=
          (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
            fun _ ↦ rfl).comp (snd encT encMergeNode)
        have hpairList : ComputableInPolyTime
            (fun v : ((((((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ))
                × MergeNode) × ((ℕ × ℕ) × ℕ)) × MergeNode) × ((ℕ × ℕ) × ℕ) ↦
              [(v.1.1.2.1.2, v.2.1.2), (v.1.1.2.2, v.2.2)])
            (encPair (encPair encT encMergeNode) encBr) encRel := by
          have hp1 := (fst (encPair encT encMergeNode) encBr).fst'.snd'.fst'.snd'.prod
            (snd (encPair encT encMergeNode) encBr).fst'.snd'
          have hp2 := (fst (encPair encT encMergeNode) encBr).fst'.snd'.snd'.prod
            (snd (encPair encT encMergeNode) encBr).snd'
          exact ((cons encIdPair).comp
            (hp1.prod ((cons encIdPair).comp (hp2.prod (const []))))).of_enc_eq
            fun _ ↦ rfl
        have hm2 : ComputableInPolyTime
            (fun u : (((((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) ×
                (ℕ × ℕ)) × MergeNode) × ((ℕ × ℕ) × ℕ)) × MergeNode ↦
              match u.2 with
              | .branch _ a₂ b₂ => [(u.1.2.1.2, a₂), (u.1.2.2, b₂)]
              | .const _ => []) (encPair encT encMergeNode) encRel :=
          (sumElimWithInput (left := fun _ _ ↦ [])
            (right := fun u r ↦ [(u.1.2.1.2, r.1.2), (u.1.2.2, r.2)]) hsum2 (const [])
            hpairList).of_enc_eq fun u ↦ by cases u.2 <;> rfl
        exact (optionElimWithInput (body := fun t nd₂ ↦ match nd₂ with
            | .branch _ a₂ b₂ => [(t.2.1.2, a₂), (t.2.2, b₂)] | .const _ => [])
          hlu2' (const []) hm2).of_enc_eq fun t ↦ by
          dsimp only [Function.comp_apply]
          cases MergeMap.nodeLookup t.1.1.1.1.2 t.1.1.2.2 with
          | none => rfl
          | some nd₂ => cases nd₂ <;> rfl
      have hm1 : ComputableInPolyTime
          (fun s : (((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ)) × (ℕ × ℕ)) ×
              MergeNode ↦
            match s.2, MergeMap.nodeLookup s.1.1.1.2 s.1.2.2 with
            | .branch _ a₁ b₁, some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
            | _, _ => []) (encPair encB encMergeNode) encRel :=
        (sumElimWithInput (left := fun _ _ ↦ [])
          (right := fun s r ↦ match MergeMap.nodeLookup s.1.1.1.2 s.1.2.2 with
            | some (.branch _ a₂ b₂) => [(r.1.2, a₂), (r.2, b₂)] | _ => []) hnd1 (const [])
          hbranch1).of_enc_eq fun s ↦ by
          cases s.2 <;> cases MergeMap.nodeLookup s.1.1.1.2 s.1.2.2 with
          | none => rfl
          | some nd₂ => cases nd₂ <;> rfl
      exact (optionElimWithInput (body := fun r nd₁ ↦ match nd₁,
          MergeMap.nodeLookup r.1.1.2 r.2.2 with
          | .branch _ a₁ b₁, some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)] | _, _ => [])
        hlu1 (const []) hm1).of_enc_eq fun r ↦ by
        cases MergeMap.nodeLookup r.1.1.1 r.2.1 with
        | none => rfl
        | some nd₁ =>
          cases nd₁ <;> cases MergeMap.nodeLookup r.1.1.2 r.2.2 with
          | none => rfl
          | some nd₂ => cases nd₂ <;> rfl
    exact flatMapWithInput (snd _ _) hbody
  have hdedup : ComputableInPolyTime
      (fun p : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × List (ℕ × ℕ) ↦
        (p.2 ++ p.2.flatMap fun q ↦
          match MergeMap.nodeLookup p.1.1 q.1, MergeMap.nodeLookup p.1.2 q.2 with
          | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
          | _, _ => []).eraseDupsBy (· == ·)) encP encRel :=
    eraseDupsByWithInput (r := fun _ a b ↦ a == b)
      ((listAppend encIdPair).comp ((snd (encPair encNodeTable encNodeTable) encRel).prod hflat))
      (beq (fst (encPair encP encIdPair) encIdPair).snd' (snd (encPair encP encIdPair) encIdPair))
  exact (hgt.ite' (snd _ _) hdedup).of_enc_eq fun p ↦ congrArg encRel (by
    by_cases h : p.1.1.length < p.2.length
    · rw [MergeMap.isoExpandStep_of_lt h]; simp [h]
    · rw [MergeMap.isoExpandStep_of_le (not_lt.1 h)]
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      congr 2)

/-- `MergeMap.isoRel` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isoRel :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦
        MergeMap.isoRel q.1.1 q.2.1 q.1.2 q.2.2)
      (encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)) encRel := by
  let encQ := encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)
  -- Bound every reachable iterate `R` of `isoExpandStep`: `R.length ≤ 3 * ns₁.length + 1`, and
  -- every `(u₁, u₂) ∈ R` has `(encNat u₁).length, (encNat u₂).length ≤ |q|`.
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦ (q.1.2, q.2.2))
      encQ (encPair encNodeTable encNodeTable) := (fst _ _).snd'.prod (snd _ _).snd'
  have hcnt : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦ q.1.2.length + 1)
      encQ encUnary :=
    unary_add.comp (((length_list encNodeEntry).comp (fst _ _).snd').prod (const 1))
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦ [(q.1.1, q.2.1)])
      encQ encRel :=
    ((cons encIdPair).comp (((fst _ _).fst'.prod (snd _ _).fst').prod (const []))).of_enc_eq
      fun _ ↦ rfl
  let inv (q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode))) (_ : ℕ)
      (R : List (ℕ × ℕ)) : Prop :=
    R.length ≤ 3 * q.1.2.length + 1 ∧
    ∀ p ∈ R, (encNat p.1).length ≤ (encQ q).length ∧ (encNat p.2).length ≤ (encQ q).length
  have hnat1 : ∀ (q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode))),
      (encNat q.1.1).length ≤ (encQ q).length := fun q ↦ by
    simp only [encQ, length_encPair]; omega
  have hnat2 : ∀ (q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode))),
      (encNat q.2.1).length ≤ (encQ q).length := fun q ↦ by
    simp only [encQ, length_encPair]; omega
  have hnatChild : ∀ (q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)))
      (ns : List (ℕ × MergeNode)),
      (encNodeTable ns).length ≤ (encQ q).length →
      ∀ p ∈ ns, ∀ x a b, p.2 = .branch x a b →
        (encNat a).length ≤ (encQ q).length ∧ (encNat b).length ≤ (encQ q).length := by
    intro q ns hns p hp x a b hbr
    have h1 := length_mem_le_encList_pt encNodeEntry hp
    have h2 : (encNodeEntry p).length = 2 * (encNat p.1).length + 1 + (encMergeNode p.2).length
      := length_encPair p
    have h3 : (encMergeNode p.2).length =
        4 * (encNat x).length + 2 * (encNat a).length + (encNat b).length + 4 := by
      rw [hbr, length_encMergeNode_branch]; omega
    dsimp only [encNodeTable] at hns
    exact ⟨by omega, by omega⟩
  have hpoly : PolyBounded (fun q ↦ (encQ q).length)
      (fun q ↦ (3 * (encQ q).length + 1) * (6 * (encQ q).length + 3)) :=
    ((PolyBounded.const 3).mul PolyBounded.self |>.add (.const 1)).mul
      (((PolyBounded.const 6).mul PolyBounded.self).add (.const 3))
  refine (iterateWith_spec
    (step := fun (par : List (ℕ × MergeNode) × List (ℕ × MergeNode)) (R : List (ℕ × ℕ)) ↦
      MergeMap.isoExpandStep par.1 par.2 R)
    hpar hcnt hinit computableInPolyTime_isoExpandStep inv
    (fun q ↦ ⟨by simp, fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnat1 q, hnat2 q⟩⟩)
    (fun q _ R _ ⟨hRlen, hRnat⟩ ↦ ?_) hpoly (fun q _ R _ ⟨hRlen, hRnat⟩ ↦ ?_)).1
  · by_cases hgt : q.1.2.length < R.length
    · rw [MergeMap.isoExpandStep_of_lt hgt]; exact ⟨hRlen, hRnat⟩
    · have hle : R.length ≤ q.1.2.length := Nat.le_of_not_lt hgt
      rw [MergeMap.isoExpandStep_of_le hle]
      have hflLen : (R.flatMap fun p ↦
          match MergeMap.nodeLookup q.1.2 p.1, MergeMap.nodeLookup q.2.2 p.2 with
          | some (.branch _ a₁ b₁), some (.branch _ a₂ b₂) => [(a₁, a₂), (b₁, b₂)]
          | _, _ => []).length ≤ 2 * R.length :=
        length_flatMap_le_pt _ R 2 fun p _ ↦ by
          cases MergeMap.nodeLookup q.1.2 p.1 with
          | none => simp
          | some nd₁ => cases nd₁ <;> cases MergeMap.nodeLookup q.2.2 p.2 with
            | none => simp
            | some nd₂ => cases nd₂ <;> simp
      refine ⟨(length_eraseDupsBy_le_pt _ _).trans (by
          rw [List.length_append]
          exact (Nat.add_le_add_left hflLen R.length).trans (by omega)),
        fun p hp ↦ ?_⟩
      have hp' := mem_eraseDupsBy_subset_pt _ _ hp
      rcases List.mem_append.1 hp' with hA | hB
      · exact hRnat p hA
      · obtain ⟨r, _, hrf⟩ := List.mem_flatMap.1 hB
        cases hl1 : MergeMap.nodeLookup q.1.2 r.1 with
        | none => simp [hl1] at hrf
        | some nd₁ =>
          cases hl2 : MergeMap.nodeLookup q.2.2 r.2 with
          | none => simp [hl1, hl2] at hrf
          | some nd₂ =>
            rw [hl1, hl2] at hrf
            cases nd₁ with
            | const _ => simp at hrf
            | branch x₁ a₁ b₁ =>
              cases nd₂ with
              | const _ => simp at hrf
              | branch x₂ a₂ b₂ =>
                have hc1 := hnatChild q q.1.2 (by simp only [encQ, length_encPair]; omega)
                  (r.1, .branch x₁ a₁ b₁) (MergeMap.mem_of_nodeLookup_eq_some hl1) x₁ a₁ b₁ rfl
                have hc2 := hnatChild q q.2.2 (by simp only [encQ, length_encPair]; omega)
                  (r.2, .branch x₂ a₂ b₂) (MergeMap.mem_of_nodeLookup_eq_some hl2) x₂ a₂ b₂ rfl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrf
                rcases hrf with rfl | rfl
                · exact ⟨hc1.1, hc2.1⟩
                · exact ⟨hc1.2, hc2.2⟩
  · have hlenQ : q.1.2.length ≤ (encQ q).length := by
      have := length_le_encList_pt encNodeEntry q.1.2
      have hq0 := length_encPair (enc₁ := encPair encNat encNodeTable)
        (enc₂ := encPair encNat encNodeTable) q
      have hq1 := length_encPair (enc₁ := encNat) (enc₂ := encNodeTable) q.1
      dsimp only [encQ, encNodeTable] at hq0 hq1 ⊢
      omega
    refine (length_encList_le_pt encIdPair R (B := 3 * (encQ q).length + 1) fun p hp ↦ ?_).trans
      (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨h1, h2⟩ := hRnat p hp
    have := length_encPair (enc₁ := encNat) (enc₂ := encNat) p
    dsimp only [encIdPair]; omega

private theorem computableInPolyTime_nodeMatchB :
    ComputableInPolyTime
      (fun r : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ) ↦
        MergeMap.nodeMatchB r.1.1 r.1.2 r.2.1 r.2.2)
      (encPair (encPair encNodeTable encNodeTable) encIdPair) encBool := by
  let encM := encPair (encPair encNodeTable encNodeTable) encIdPair
  have hlu1 := computableInPolyTime_nodeLookup.comp
    ((fst (encPair encNodeTable encNodeTable) encIdPair).fst'.prod
      (snd (encPair encNodeTable encNodeTable) encIdPair).fst')
  have hlu2 := computableInPolyTime_nodeLookup.comp
    ((fst (encPair encNodeTable encNodeTable) encIdPair).snd'.prod
      (snd (encPair encNodeTable encNodeTable) encIdPair).snd')
  have hnd1 : ComputableInPolyTime (fun s : (_ × MergeNode) ↦ s.2.toSum)
      (encPair encM encMergeNode) encMergeNodeSum :=
    (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
      fun _ ↦ rfl).comp (snd _ _)
  have hconst : ComputableInPolyTime
      (fun t : (((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) × MergeNode) × Bool ↦
        match MergeMap.nodeLookup t.1.1.1.2 t.1.1.2.2 with
        | some (.const b₂) => t.2 == b₂
        | _ => false)
      (encPair (encPair encM encMergeNode) encBool) encBool := by
    let encT := encPair (encPair encM encMergeNode) encBool
    let encTM := encPair encT encMergeNode
    have hsum2 : ComputableInPolyTime (fun u : (_ × MergeNode) ↦ u.2.toSum)
        encTM encMergeNodeSum :=
      (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
        fun _ ↦ rfl).comp (snd _ _)
    have hm2 := sumElimWithInput
      (left := fun (u : ((((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) ×
          MergeNode) × Bool) × MergeNode) (b₂ : Bool) ↦ u.1.2 == b₂)
      (right := fun _ _ ↦ false)
      hsum2 (beq (fst encTM encBool).fst'.snd' (snd encTM encBool)) (const false)
    exact (optionElimWithInput (body := fun t nd₂ ↦ match nd₂ with
        | .const b₂ => t.2 == b₂ | .branch _ _ _ => false)
      (hlu2.comp (fst (encPair encM encMergeNode) encBool).fst')
        (const false) (hm2.of_enc_eq fun s ↦ by cases s.2 <;> rfl)).of_enc_eq fun t ↦ by
      cases h : MergeMap.nodeLookup t.1.1.1.2 t.1.1.2.2 with
      | none => simp [h]
      | some nd₂ => cases nd₂ <;> simp [h]
  have hbr : ComputableInPolyTime
      (fun t : (((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) × MergeNode) ×
          ((ℕ × ℕ) × ℕ) ↦
        match MergeMap.nodeLookup t.1.1.1.2 t.1.1.2.2 with
        | some (.branch x₂ _ _) => t.2.1.1 == x₂
        | _ => false)
      (encPair (encPair encM encMergeNode) (encPair (encPair encNat encNat) encNat)) encBool := by
    let encBr := encPair (encPair encNat encNat) encNat
    let encT := encPair (encPair encM encMergeNode) encBr
    let encTM := encPair encT encMergeNode
    have hsum2 : ComputableInPolyTime (fun u : (_ × MergeNode) ↦ u.2.toSum)
        encTM encMergeNodeSum :=
      (of_eq (f := MergeNode.toSum) (encIn := encMergeNode) (encOut := encMergeNodeSum)
        fun _ ↦ rfl).comp (snd encT encMergeNode)
    have hm2 := sumElimWithInput (left := fun _ _ ↦ false)
      (right := fun (u : ((((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) ×
          MergeNode) × ((ℕ × ℕ) × ℕ)) × MergeNode) (r : (ℕ × ℕ) × ℕ) ↦ u.1.2.1.1 == r.1.1)
      hsum2 (const false)
      (beq (fst encTM encBr).fst'.snd'.fst'.fst' (snd encTM encBr).fst'.fst')
    exact (optionElimWithInput (body := fun t nd₂ ↦ match nd₂ with
        | .const _ => false | .branch x₂ _ _ => t.2.1.1 == x₂)
      (hlu2.comp (fst (encPair encM encMergeNode) encBr).fst')
        (const false) (hm2.of_enc_eq fun s ↦ by cases s.2 <;> rfl)).of_enc_eq fun t ↦ by
      cases h : MergeMap.nodeLookup t.1.1.1.2 t.1.1.2.2 with
      | none => simp [h]
      | some nd₂ => cases nd₂ <;> simp [h]
  have hm1 := sumElimWithInput
    (left := fun (s : ((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) × MergeNode)
        (b₁ : Bool) ↦
      match MergeMap.nodeLookup s.1.1.2 s.1.2.2 with | some (.const b₂) => b₁ == b₂ | _ => false)
    (right := fun (s : ((List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × ℕ)) × MergeNode)
        (r : (ℕ × ℕ) × ℕ) ↦
      match MergeMap.nodeLookup s.1.1.2 s.1.2.2 with
      | some (.branch x₂ _ _) => r.1.1 == x₂ | _ => false)
    hnd1 hconst hbr
  exact (optionElimWithInput (body := fun r nd₁ ↦ match nd₁, MergeMap.nodeLookup r.1.2 r.2.2 with
      | .const b₁, some (.const b₂) => b₁ == b₂
      | .branch x₁ _ _, some (.branch x₂ _ _) => x₁ == x₂
      | _, _ => false)
    hlu1 (const false)
    (hm1.of_enc_eq fun s ↦ by
      cases s.2 <;> cases MergeMap.nodeLookup s.1.1.2 s.1.2.2 with
      | none => rfl
      | some nd₂ => cases nd₂ <;> rfl)).of_enc_eq fun r ↦ by
    rw [MergeMap.nodeMatchB_eq]
    cases h1 : MergeMap.nodeLookup r.1.1 r.2.1 with
    | none => simp [h1]
    | some nd₁ =>
      cases nd₁ <;> cases h2 : MergeMap.nodeLookup r.1.2 r.2.2 with
      | none => simp [h1]
      | some nd₂ => cases nd₂ <;> simp [h1]

/-- `MergeMap.isIsoB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isIsoB :
    ComputableInPolyTime (fun p : MergeMap × MergeMap ↦ p.1.isIsoB p.2)
      (encPair encMergeMap encMergeMap) encBool := by
  have hrel := computableInPolyTime_isoRel
  have hmatch := computableInPolyTime_nodeMatchB
  have hdagIso : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦
        let R := MergeMap.isoRel q.1.1 q.2.1 q.1.2 q.2.2
        decide (R.length ≤ q.1.2.length) &&
          (R.all fun p ↦ MergeMap.nodeMatchB q.1.2 q.2.2 p.1 p.2) &&
          PCNF.nodupNatB (R.map Prod.fst) &&
          PCNF.nodupNatB (R.map Prod.snd))
      (encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)) encBool := by
    let encQ := encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)
    have hle := binary_le.comp
      ((unary_to_binary.comp ((length_list encIdPair).comp hrel)).prod
        (unary_to_binary.comp ((length_list encNodeEntry).comp
          (fst (encPair encNat encNodeTable) (encPair encNat encNodeTable)).snd')))
    have hall := allWithInput (test := fun q p ↦ MergeMap.nodeMatchB q.1.2 q.2.2 p.1 p.2) hrel
      ((hmatch.comp (((fst encQ encIdPair).fst'.snd'.prod
        (fst encQ encIdPair).snd'.snd').prod (snd encQ encIdPair))).of_enc_eq fun _ ↦ rfl)
    have hnd1 := PCNF.computableInPolyTime_nodupNatB.comp
      (mapWithInput (f := fun _ p ↦ p.1) hrel (snd encQ encIdPair).fst')
    have hnd2 := PCNF.computableInPolyTime_nodupNatB.comp
      (mapWithInput (f := fun _ p ↦ p.2) hrel (snd encQ encIdPair).snd')
    exact bool_and' (bool_and' (bool_and' hle hall) hnd1) hnd2
  have ho1 : ComputableInPolyTime (fun p : MergeMap × MergeMap ↦ p.1.toOpt)
      (encPair encMergeMap encMergeMap) encMergeMapOpt :=
    (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
      fun _ ↦ rfl).comp (fst _ _)
  have ho2 : ComputableInPolyTime (fun p : MergeMap × MergeMap ↦ p.2.toOpt)
      (encPair encMergeMap encMergeMap) encMergeMapOpt :=
    (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
      fun _ ↦ rfl).comp (snd _ _)
  have hnone1 := optionElimWithInput (body := fun _ _ ↦ false) ho2
    (const (encOut := encBool) true) (const (encOut := encBool) false)
  have hsome1 : ComputableInPolyTime
      (fun q : (MergeMap × MergeMap) × (ℕ × List (ℕ × MergeNode)) ↦
        match q.1.2.toOpt with
        | none => false
        | some d₂ =>
          let R := MergeMap.isoRel q.2.1 d₂.1 q.2.2 d₂.2
          decide (R.length ≤ q.2.2.length) &&
            (R.all fun p ↦ MergeMap.nodeMatchB q.2.2 d₂.2 p.1 p.2) &&
            PCNF.nodupNatB (R.map Prod.fst) &&
            PCNF.nodupNatB (R.map Prod.snd))
      (encPair (encPair encMergeMap encMergeMap) (encPair encNat encNodeTable)) encBool :=
    (optionElimWithInput (body := fun q d₂ ↦
        let R := MergeMap.isoRel q.2.1 d₂.1 q.2.2 d₂.2
        decide (R.length ≤ q.2.2.length) &&
          (R.all fun p ↦ MergeMap.nodeMatchB q.2.2 d₂.2 p.1 p.2) &&
          PCNF.nodupNatB (R.map Prod.fst) && PCNF.nodupNatB (R.map Prod.snd))
      (ho2.comp (fst (encPair encMergeMap encMergeMap) (encPair encNat encNodeTable)))
      (const false)
      ((hdagIso.comp
        ((fst (encPair (encPair encMergeMap encMergeMap) (encPair encNat encNodeTable))
          (encPair encNat encNodeTable)).snd'.prod
        (snd (encPair (encPair encMergeMap encMergeMap) (encPair encNat encNodeTable))
          (encPair encNat encNodeTable)))).of_enc_eq fun _ ↦ rfl)).of_enc_eq fun q ↦ by
      dsimp only [Function.comp_apply]; cases q.1.2.toOpt <;> rfl
  exact (optionElimWithInput (body := fun p d₁ ↦ match p.2.toOpt with
      | none => false
      | some d₂ =>
        let R := MergeMap.isoRel d₁.1 d₂.1 d₁.2 d₂.2
        decide (R.length ≤ d₁.2.length) &&
          (R.all fun q ↦ MergeMap.nodeMatchB d₁.2 d₂.2 q.1 q.2) &&
          PCNF.nodupNatB (R.map Prod.fst) && PCNF.nodupNatB (R.map Prod.snd))
    ho1 hnone1 hsome1).of_enc_eq fun p ↦ by
    rcases p with ⟨M₁, M₂⟩; cases M₁ <;> cases M₂ <;> rfl

/-- `MergeMap.compatNodesB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_compatNodesB :
    ComputableInPolyTime (fun p : List (ℕ × MergeNode) × List (ℕ × MergeNode) ↦
        MergeMap.compatNodesB p.1 p.2)
      (encPair encNodeTable encNodeTable) encBool := by
  have hbody : ComputableInPolyTime
      (fun r : (List (ℕ × MergeNode) × List (ℕ × MergeNode)) × (ℕ × MergeNode) ↦
        match MergeMap.nodeLookup r.1.2 r.2.1 with
        | none => true
        | some nd => nd == r.2.2)
      (encPair (encPair encNodeTable encNodeTable) encNodeEntry) encBool := by
    have hlu := computableInPolyTime_nodeLookup.comp
      ((fst (encPair encNodeTable encNodeTable) encNodeEntry).snd'.prod
        (snd (encPair encNodeTable encNodeTable) encNodeEntry).fst')
    exact (optionElimWithInput (body := fun r nd ↦ nd == r.2.2) hlu (const true)
      (beq (snd (encPair (encPair encNodeTable encNodeTable) encNodeEntry) encMergeNode)
        (fst (encPair (encPair encNodeTable encNodeTable) encNodeEntry)
          encMergeNode).snd'.snd')).of_enc_eq fun r ↦ by
      cases h : MergeMap.nodeLookup r.1.2 r.2.1 <;> simp [h]
  exact (allWithInput (test := fun (p : List (ℕ × MergeNode) × List (ℕ × MergeNode))
      (q : ℕ × MergeNode) ↦ match MergeMap.nodeLookup p.2 q.1 with
      | none => true | some nd => nd == q.2) (fst encNodeTable encNodeTable) hbody).of_enc_eq
    fun _ ↦ rfl

/-- `MergeMap.mergeSortedNodes` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mergeSortedNodes :
    ComputableInPolyTime (fun p : List (ℕ × MergeNode) × List (ℕ × MergeNode) ↦
        MergeMap.mergeSortedNodes p.1 p.2)
      (encPair encNodeTable encNodeTable) encNodeTable := by
  let encSt := encPair encNodeTable (encPair encNodeTable encNodeTable)
  have hstep : ComputableInPolyTime MergeMap.mergeSortedStep encSt encSt := by
    let enc2 := encPair encNodeTable encNodeTable; let dummyN : ℕ × MergeNode := (0, .const false)
    have he1 := (listIsEmpty' encNodeEntry).comp (fst encNodeTable enc2)
    have he2 := (listIsEmpty' encNodeEntry).comp (snd encNodeTable enc2).fst'
    have hh1 := (headD (encA := encNodeEntry) dummyN).comp (fst encNodeTable enc2)
    have hh2 := (headD (encA := encNodeEntry) dummyN).comp (snd encNodeTable enc2).fst'
    have ht1 := (listTail encNodeEntry).comp (fst encNodeTable enc2)
    have ht2 := (listTail encNodeEntry).comp (snd encNodeTable enc2).fst'
    have hacc := (snd encNodeTable enc2).snd'
    have happ1 := (listAppend encNodeEntry).comp
      (hacc.prod ((cons encNodeEntry).comp (hh1.prod (const []))))
    have happ2 := (listAppend encNodeEntry).comp
      (hacc.prod ((cons encNodeEntry).comp (hh2.prod (const []))))
    have hlt1 := binary_lt.comp (hh1.fst'.prod hh2.fst')
    have hlt2 := binary_lt.comp (hh2.fst'.prod hh1.fst')
    have hboth := hlt1.ite' (ht1.prod ((snd encNodeTable enc2).fst'.prod happ1))
      (hlt2.ite' ((fst encNodeTable enc2).prod (ht2.prod happ2)) (ht1.prod (ht2.prod happ1)))
    have h1nil := he2.ite' id' ((fst encNodeTable enc2).prod (ht2.prod happ2))
    have h1ne := he2.ite' (ht1.prod ((snd encNodeTable enc2).fst'.prod happ1)) hboth
    exact (he1.ite' h1nil h1ne).of_enc_eq fun st ↦ congrArg encSt (by
      rcases st with ⟨l₁, l₂, acc⟩
      cases l₁ with | nil => cases l₂ <;> rfl | cons a₁ t₁ =>
        cases l₂ with | nil => rfl | cons a₂ t₂ =>
          rw [MergeMap.mergeSortedStep_cons_cons]
          dsimp only [Function.comp_apply, List.isEmpty_cons,
            List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : a₁.1 < a₂.1
          · simp [h1]
          · by_cases h2 : a₂.1 < a₁.1 <;> simp [h1, h2])
  let inv (p : List (ℕ × MergeNode) × List (ℕ × MergeNode)) (_ : ℕ)
      (st : List (ℕ × MergeNode) × List (ℕ × MergeNode) × List (ℕ × MergeNode)) : Prop :=
    (encNodeTable st.1).length + (encNodeTable st.2.1).length + (encNodeTable st.2.2).length ≤
      (encNodeTable p.1).length + (encNodeTable p.2).length
  have hconsLen : ∀ (a : ℕ × MergeNode) (t : List (ℕ × MergeNode)),
      (encNodeTable (a :: t)).length =
        2 * (encNodeEntry a).length + (encNodeTable t).length + 1 := fun a t ↦ by
    simp [encNodeTable, encList_cons, length_frame]; omega
  have happLen : ∀ (acc : List (ℕ × MergeNode)) (a : ℕ × MergeNode),
      (encNodeTable (acc ++ [a])).length =
        (encNodeTable acc).length + 2 * (encNodeEntry a).length + 1 := fun acc a ↦ by
    simp [encNodeTable, encList_append, encList_cons, length_frame]; omega
  have hpoly : PolyBounded (fun p : List (ℕ × MergeNode) × List (ℕ × MergeNode) ↦
      (encPair encNodeTable encNodeTable p).length)
      (fun p ↦ 4 * (encPair encNodeTable encNodeTable p).length + 4) :=
    ((PolyBounded.const 4).mul PolyBounded.self).add (.const 4)
  have hcnt : ComputableInPolyTime
      (fun p : List (ℕ × MergeNode) × List (ℕ × MergeNode) ↦ p.1.length + p.2.length)
      (encPair encNodeTable encNodeTable) encUnary :=
    unary_add.comp (((length_list encNodeEntry).comp (fst _ _)).prod
      ((length_list encNodeEntry).comp (snd _ _)))
  have hinit : ComputableInPolyTime
      (fun p : List (ℕ × MergeNode) × List (ℕ × MergeNode) ↦ (p.1, p.2,
        ([] : List (ℕ × MergeNode))))
      (encPair encNodeTable encNodeTable) encSt :=
    (fst _ _).prod ((snd _ _).prod (const []))
  have hit := (iterate_spec hcnt hinit hstep inv
    (fun p ↦ by simp [inv, encNodeTable])
    (fun p _ st _ hsum ↦ by
      rcases st with ⟨l₁, l₂, acc⟩
      dsimp only [inv] at hsum ⊢
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => exact hsum
        | cons b t₂ =>
          rw [MergeMap.mergeSortedStep_nil_cons]; dsimp only
          rw [hconsLen] at hsum; rw [happLen]; omega
      | cons a t₁ =>
        cases l₂ with
        | nil =>
          rw [MergeMap.mergeSortedStep_cons_nil]; dsimp only
          rw [hconsLen] at hsum; rw [happLen]; omega
        | cons b t₂ =>
          rw [MergeMap.mergeSortedStep_cons_cons]
          split_ifs <;> dsimp only
          · rw [hconsLen a t₁] at hsum; rw [happLen]; omega
          · rw [hconsLen b t₂] at hsum; rw [happLen]; omega
          · rw [hconsLen a t₁, hconsLen b t₂] at hsum; rw [happLen]; omega)
    hpoly (fun p _ st _ hsum ↦ by
      dsimp only [inv] at hsum
      simp only [encSt, length_encPair]
      omega)).1
  exact (((snd encNodeTable encNodeTable).comp
    (snd encNodeTable (encPair encNodeTable encNodeTable))).comp hit).of_enc_eq fun _ ↦ rfl

private abbrev MergeStepIn : Type := (((PCNF × ℕ) × ℕ) × ℕ) × (MergeMap × MergeMap)

private abbrev encMergeStepIn : MergeStepIn ↪ List Bool :=
  encPair (encPair (encPair (encPair encPCNF encNat) encNat) encNat)
    (encPair encMergeMap encMergeMap)

private abbrev encDagData : (ℕ × List (ℕ × MergeNode)) ↪ List Bool := encPair encNat encNodeTable

private def mergeStepSome2B
    (t : (MergeStepIn × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode))) :
    Option MergeMap :=
  if MergeMap.isIsoB (.dag t.1.2.1 t.1.2.2) (.dag t.2.1 t.2.2) then
    some (if t.1.2.1 ≤ t.2.1 then .dag t.1.2.1 t.1.2.2 else .dag t.2.1 t.2.2)
  else if t.1.1.1.1.1.1.precedesB t.1.1.1.1.2 t.1.1.1.1.1.2 &&
      MergeMap.compatNodesB t.1.2.2 t.2.2 then
    some (.dag t.1.1.1.2 (MergeMap.mergeSortedNodes t.1.2.2 t.2.2 ++
      [(t.1.1.1.2, .branch t.1.1.1.1.2 t.1.2.1 t.2.1)]))
  else none

private def mergeStepSome1B
    (q : MergeStepIn × (ℕ × List (ℕ × MergeNode))) : Option MergeMap :=
  match q.1.2.2.toOpt with
  | none => some q.1.2.1
  | some d₂ => mergeStepSome2B (q, d₂)

private theorem computableInPolyTime_mergeStepSome2B :
    ComputableInPolyTime mergeStepSome2B
      (encPair (encPair encMergeStepIn encDagData) encDagData) (encOption encMergeMap) := by
  let encQ := encPair encMergeStepIn encDagData; let encN := encDagData
  have hd1 : ComputableInPolyTime
      (fun t : (MergeStepIn × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode)) ↦
        MergeMap.dag t.1.2.1 t.1.2.2) (encPair encQ encN) encMergeMap :=
    (of_eq (f := MergeMap.ofOpt) (encIn := encMergeMapOpt) (encOut := encMergeMap)
      fun o ↦ by cases o <;> rfl).comp ((optionSome encN).comp (fst encQ encN).snd')
  have hd2 : ComputableInPolyTime
      (fun t : (MergeStepIn × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode)) ↦
        MergeMap.dag t.2.1 t.2.2) (encPair encQ encN) encMergeMap :=
    (of_eq (f := MergeMap.ofOpt) (encIn := encMergeMapOpt) (encOut := encMergeMap)
      fun o ↦ by cases o <;> rfl).comp ((optionSome encN).comp (snd encQ encN))
  have hiso := computableInPolyTime_isIsoB.comp (hd1.prod hd2)
  have hpr := PCNF.computableInPolyTime_precedesB.comp
    (((fst encQ encN).fst'.fst'.fst'.fst'.fst'.prod
      (fst encQ encN).fst'.fst'.fst'.snd').prod (fst encQ encN).fst'.fst'.fst'.fst'.snd')
  have hcomp := computableInPolyTime_compatNodesB.comp
    ((fst encQ encN).snd'.snd'.prod (snd encQ encN).snd')
  have hbrNode : ComputableInPolyTime
      (fun t : (MergeStepIn × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode)) ↦
        MergeNode.branch t.1.1.1.1.2 t.1.2.1 t.2.1) (encPair encQ encN) encMergeNode :=
    ((of_eq (f := MergeNode.ofSum) (encIn := encMergeNodeSum) (encOut := encMergeNode)
      fun s ↦ by rcases s with _ | ⟨⟨_, _⟩, _⟩ <;> rfl).comp ((sumInr encBool _).comp
        (((fst encQ encN).fst'.fst'.fst'.snd'.prod (fst encQ encN).snd'.fst').prod
          (snd encQ encN).fst'))).of_enc_eq fun _ ↦ rfl
  have hmerged := (listAppend encNodeEntry).comp
    ((computableInPolyTime_mergeSortedNodes.comp
        ((fst encQ encN).snd'.snd'.prod (snd encQ encN).snd')).prod
      ((cons encNodeEntry).comp
        (((fst encQ encN).fst'.fst'.snd'.prod hbrNode).prod (const []))))
  have hnewDag : ComputableInPolyTime
      (fun t : (MergeStepIn × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode)) ↦
        some (MergeMap.dag t.1.1.1.2 (MergeMap.mergeSortedNodes t.1.2.2 t.2.2 ++
          [(t.1.1.1.2, .branch t.1.1.1.1.2 t.1.2.1 t.2.1)])))
      (encPair encQ encN) (encOption encMergeMap) :=
    (optionSome encMergeMap).comp ((of_eq (f := MergeMap.ofOpt) (encIn := encMergeMapOpt)
      (encOut := encMergeMap) fun o ↦ by cases o <;> rfl).comp
        ((optionSome encN).comp ((fst encQ encN).fst'.fst'.snd'.prod hmerged)))
  have hle := binary_le.comp ((fst encQ encN).snd'.fst'.prod (snd encQ encN).fst')
  exact (hiso.ite' ((optionSome encMergeMap).comp (hle.ite' hd1 hd2))
    ((bool_and' hpr hcomp).ite' hnewDag (const none))).of_enc_eq fun t ↦ by
    simp only [mergeStepSome2B, Function.comp_apply, decide_eq_true_eq]

private theorem computableInPolyTime_mergeStepSome1B :
    ComputableInPolyTime mergeStepSome1B
      (encPair encMergeStepIn encDagData) (encOption encMergeMap) := by
  have ho2 : ComputableInPolyTime (fun q : MergeStepIn × (ℕ × List (ℕ × MergeNode)) ↦
      q.1.2.2.toOpt) (encPair encMergeStepIn encDagData) encMergeMapOpt :=
    (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
      fun _ ↦ rfl).comp (fst encMergeStepIn encDagData).snd'.snd'
  exact (optionElimWithInput (body := fun q d₂ ↦ mergeStepSome2B (q, d₂))
    ho2 ((optionSome encMergeMap).comp (fst encMergeStepIn encDagData).snd'.fst')
    computableInPolyTime_mergeStepSome2B).of_enc_eq fun q ↦ by
    dsimp only [mergeStepSome1B, Function.comp_apply]; cases q.1.2.2.toOpt <;> rfl

/-- `MergeMap.mergeStepB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mergeStepB :
    ComputableInPolyTime
      (fun p : (((PCNF × ℕ) × ℕ) × ℕ) × (MergeMap × MergeMap) ↦
        MergeMap.mergeStepB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair encPCNF encNat) encNat) encNat)
        (encPair encMergeMap encMergeMap)) (encOption encMergeMap) := by
  have ho1 : ComputableInPolyTime (fun p : MergeStepIn ↦ p.2.1.toOpt)
      encMergeStepIn encMergeMapOpt :=
    (of_eq (f := MergeMap.toOpt) (encIn := encMergeMap) (encOut := encMergeMapOpt)
      fun _ ↦ rfl).comp (snd _ _).fst'
  have hnone1 := (optionSome encMergeMap).comp
    (snd (encPair (encPair (encPair encPCNF encNat) encNat) encNat)
      (encPair encMergeMap encMergeMap)).snd'
  exact (optionElimWithInput (body := fun p d₁ ↦ mergeStepSome1B (p, d₁))
    ho1 hnone1 computableInPolyTime_mergeStepSome1B).of_enc_eq fun p ↦ by
    rcases p with ⟨⟨⟨⟨Φ, u⟩, piv⟩, newId⟩, ⟨M₁, M₂⟩⟩
    dsimp only [mergeStepSome1B, mergeStepSome2B, Function.comp_apply]
    cases M₁ <;> cases M₂ <;> rfl

private abbrev MergeMapsIn : Type :=
  ((PCNF × ℕ) × ℕ) × (List (ℕ × MergeMap) × List (ℕ × MergeMap))

private abbrev encMergeMapsIn : MergeMapsIn ↪ List Bool :=
  encPair (encPair (encPair encPCNF encNat) encNat)
    (encPair (encList (encPair encNat encMergeMap)) (encList (encPair encNat encMergeMap)))

private def mergeMapsPairB (r : MergeMapsIn × ((ℕ × MergeMap) × (ℕ × MergeMap))) :
    Option (ℕ × MergeMap) :=
  if r.2.1.1 == r.2.2.1 then
    (MergeMap.mergeStepB r.1.1.1.1 r.2.1.1 r.1.1.1.2 (r.1.1.2 + 2) r.2.1.2 r.2.2.2).map
      fun M₃ ↦ (r.2.1.1, M₃)
  else none

private theorem computableInPolyTime_mergeMapsPairB :
    ComputableInPolyTime mergeMapsPairB
      (encPair encMergeMapsIn (encPair (encPair encNat encMergeMap) (encPair encNat encMergeMap)))
      (encOption (encPair encNat encMergeMap)) := by
  let encME := encPair encNat encMergeMap; let encR := encPair encMergeMapsIn (encPair encME encME)
  have hnewId := binary_add.comp ((fst encMergeMapsIn (encPair encME encME)).fst'.snd'.prod
    (const 2))
  have hstep := computableInPolyTime_mergeStepB.comp
    (((((fst encMergeMapsIn (encPair encME encME)).fst'.fst'.fst'.prod
        (snd encMergeMapsIn (encPair encME encME)).fst'.fst').prod
        (fst encMergeMapsIn (encPair encME encME)).fst'.fst'.snd').prod hnewId).prod
      ((snd encMergeMapsIn (encPair encME encME)).fst'.snd'.prod
        (snd encMergeMapsIn (encPair encME encME)).snd'.snd'))
  have hmap := optionMapWithInput (f := fun r M₃ ↦ (r.2.1.1, M₃)) hstep
    ((fst encR encMergeMap).snd'.fst'.fst'.prod (snd encR encMergeMap))
  exact ((beq (snd encMergeMapsIn (encPair encME encME)).fst'.fst'
    (snd encMergeMapsIn (encPair encME encME)).snd'.fst').ite' hmap (const none)).of_enc_eq
    fun r ↦ by simp only [mergeMapsPairB, Function.comp_apply]

private def mergeMapsPairsB (p : MergeMapsIn) : List (Option (ℕ × MergeMap)) :=
  (p.2.1.zip p.2.2).map fun q ↦ mergeMapsPairB (p, q)

private theorem computableInPolyTime_mergeMapsPairsB :
    ComputableInPolyTime mergeMapsPairsB encMergeMapsIn
      (encList (encOption (encPair encNat encMergeMap))) :=
  let encME := encPair encNat encMergeMap; let encML := encList encME
  (mapWithInput (f := fun p q ↦ mergeMapsPairB (p, q))
    ((zip encME encME).comp (snd (encPair (encPair encPCNF encNat) encNat) (encPair encML encML)))
    computableInPolyTime_mergeMapsPairB).of_enc_eq fun _ ↦ rfl

/-- `mergeMapsListsB` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mergeMapsListsB :
    ComputableInPolyTime
      (fun p : ((PCNF × ℕ) × ℕ) × (List (ℕ × MergeMap) × List (ℕ × MergeMap)) ↦
        mergeMapsListsB p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encPCNF encNat) encNat)
        (encPair (encList (encPair encNat encMergeMap)) (encList (encPair encNat encMergeMap))))
      (encOption (encList (encPair encNat encMergeMap))) := by
  let encME := encPair encNat encMergeMap; let encML := encList encME; let encIn := encMergeMapsIn
  have hne : ComputableInPolyTime (fun p : MergeMapsIn ↦ p.2.1.length != p.2.2.length)
      encIn encBool :=
    bool_not.comp (decide_eq'
      (unary_to_binary.comp ((length_list encME).comp (snd _ _).fst'))
      (unary_to_binary.comp ((length_list encME).comp (snd _ _).snd')))
  have hall : ComputableInPolyTime
      (fun p : MergeMapsIn ↦ (mergeMapsPairsB p).all Option.isSome) encIn encBool :=
    allWithInput (test := fun _ (o : Option (ℕ × MergeMap)) ↦ o.isSome)
      computableInPolyTime_mergeMapsPairsB (optionIsSome (snd encIn (encOption encME)))
  have hres : ComputableInPolyTime
      (fun p : MergeMapsIn ↦ some ((mergeMapsPairsB p).map fun o ↦ o.getD (0, MergeMap.trivial)))
      encIn (encOption encML) :=
    (optionSome encML).comp (mapWithInput (f := fun _ o ↦ o.getD (0, MergeMap.trivial))
      computableInPolyTime_mergeMapsPairsB ((optionGetD encME).comp
        ((snd encIn (encOption encME)).prod (const (0, MergeMap.trivial)))))
  exact (hne.ite' (const none) (hall.ite' hres (const none))).of_enc_eq fun p ↦
    congrArg (encOption encML) (by
      simp only [mergeMapsPairsB, mergeMapsPairB]; rfl)

private theorem computableInPolyTime_mresClauseNonTautB :
    ComputableInPolyTime mresClauseNonTautB (encClause encNat) encBool := by
  have hl : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ ↦ (p.2.1, !p.2.2))
      (encPair (encClause encNat) (encPair encNat encBool)) (encPair encNat encBool) := by
    fun_prop
  exact (bool_not.comp (anyWithInput id' (decide_mem (fst _ _) hl))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_axiomMResLine :
    ComputableInPolyTime (fun p : PCNF × Clause ℕ ↦ axiomMResLine p.1 p.2)
      (encPair encPCNF (encClause encNat)) encMResLine := by
  have hC := eraseDupsByWithInput (r := fun _ a b ↦ a == b)
    (filterWithInput (test := fun (p : PCNF × Clause ℕ) (l : Literal ℕ) ↦
        decide (l.1 ∈ p.1.existVars)) (snd encPCNF (encClause encNat))
      (decide_mem (PCNF.computableInPolyTime_existVars.comp
          (fst (encPair encPCNF (encClause encNat)) (encPair encNat encBool)).fst')
        (snd (encPair encPCNF (encClause encNat)) (encPair encNat encBool)).fst'))
    (beq (fst _ _).snd' (snd _ _))
  let encPC := encPair encPCNF (encClause encNat)
  have hmaps := mapWithInput
    (f := fun (p : PCNF × Clause ℕ) (u : ℕ) ↦
      if decide ((u, true) ∈ p.2) then (u, MergeMap.mkConst false)
      else if decide ((u, false) ∈ p.2) then (u, MergeMap.mkConst true)
      else (u, MergeMap.trivial))
    (PCNF.computableInPolyTime_univVars.comp (fst encPCNF (encClause encNat)))
    ((decide_mem (fst encPC encNat).snd'
        ((snd encPC encNat).prod (const true))).ite'
      ((snd encPC encNat).prod (const (encOut := encMergeMap) (MergeMap.mkConst false)))
      ((decide_mem (fst encPC encNat).snd'
          ((snd encPC encNat).prod (const false))).ite'
        ((snd encPC encNat).prod (const (encOut := encMergeMap) (MergeMap.mkConst true)))
        ((snd encPC encNat).prod (const (encOut := encMergeMap) MergeMap.trivial))))
  exact (hC.prod hmaps).of_enc_eq fun _ ↦ rfl

private abbrev MResStepCtx : Type :=
  (PCNF × List (MResLine × MResStep)) × ((MResLine × MResStep) × ℕ)

private abbrev encMResStepCtx : MResStepCtx ↪ List Bool :=
  encPair (encPair encPCNF (encList encMResEntry)) (encPair encMResEntry encUnary)

private abbrev encMResWP : ((ℕ × ℕ) × Bool) ↪ List Bool := encPair (encPair encNat encNat) encBool

private abbrev encMResRP : ((ℕ × ℕ) × ℕ) ↪ List Bool := encPair (encPair encNat encNat) encNat

private abbrev encMResS2 : (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool)) ↪ List Bool :=
  encSum encMResWP encMResWP

private abbrev encMResS1 :
    (((ℕ × ℕ) × ℕ) ⊕ (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool))) ↪ List Bool :=
  encSum encMResRP encMResS2

private def mresStepAxB (p : MResStepCtx × ℕ) : Bool :=
  let A := p.1.1.1.matrix.getD p.2 []
  decide (p.2 < p.1.1.1.matrix.length) && mresClauseNonTautB A &&
    decide (p.1.2.1.1 = axiomMResLine p.1.1.1 A)

private def mresStepResB (p : MResStepCtx × ((ℕ × ℕ) × ℕ)) : Bool :=
  let L₁ := (p.1.1.2.getD p.2.1.1 dummyMResEntry).1
  let L₂ := (p.1.1.2.getD p.2.1.2 dummyMResEntry).1
  decide (p.2.1.1 < p.1.2.2) && decide (p.2.1.2 < p.1.2.2) &&
    decide (p.2.2 ∈ p.1.1.1.existVars) &&
    decide ((p.2.2, true) ∈ L₁.1) && decide ((p.2.2, false) ∈ L₂.1) &&
    decide (p.1.2.1.1.1 = (L₁.1.filter (· != (p.2.2, true)) ++
      L₂.1.filter (· != (p.2.2, false))).eraseDupsBy (· == ·)) &&
    (mergeMapsListsB p.1.1.1 p.2.2 p.1.2.2 L₁.2 L₂.2 == some p.1.2.1.1.2)

private def mresStepEWB (mode : MResMode) (p : MResStepCtx × ((ℕ × ℕ) × Bool)) : Bool :=
  let L₁ := (p.1.1.2.getD p.2.1.1 dummyMResEntry).1
  mode.allowsExistWeak && decide (p.2.1.1 < p.1.2.2) &&
    decide (p.2.1.2 ∈ p.1.1.1.existVars) &&
    decide ((p.2.1.2, !p.2.2) ∉ L₁.1) &&
    decide (p.1.2.1.1.1 = (L₁.1 ++ [(p.2.1.2, p.2.2)]).eraseDupsBy (· == ·)) &&
    decide (p.1.2.1.1.2 = L₁.2)

private def mresStepUWB (mode : MResMode) (p : MResStepCtx × ((ℕ × ℕ) × Bool)) : Bool :=
  let L₁ := (p.1.1.2.getD p.2.1.1 dummyMResEntry).1
  mode.allowsUnivWeak && decide (p.2.1.1 < p.1.2.2) &&
    decide (p.2.1.2 ∈ p.1.1.1.univVars) &&
    decide (p.1.2.1.1.1 = L₁.1) &&
    (L₁.2.any fun r ↦ r.1 == p.2.1.2 && (r.2 == .trivial)) &&
    decide (p.1.2.1.1.2 = L₁.2.map fun r ↦
      if r.1 == p.2.1.2 then (r.1, MergeMap.mkConst p.2.2) else r)

private def mresStepS2B (mode : MResMode)
    (p : MResStepCtx × (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool))) : Bool :=
  p.2.elim (fun r ↦ mresStepEWB mode (p.1, r)) (fun r ↦ mresStepUWB mode (p.1, r))

private def mresStepS1B (mode : MResMode)
    (p : MResStepCtx × (((ℕ × ℕ) × ℕ) ⊕ (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool)))) : Bool :=
  p.2.elim (fun r ↦ mresStepResB (p.1, r)) (fun s ↦ mresStepS2B mode (p.1, s))

private theorem computableInPolyTime_mresStepAxB :
    ComputableInPolyTime mresStepAxB (encPair encMResStepCtx encNat) encBool := by
  have hΦ := (fst encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encNat).fst'
  have hL := (fst encMResLine encMResStep).comp (fst encMResStepCtx encNat).snd'.fst'
  have hmat := (computableInPolyTime_pcnf_matrix hΦ).of_enc_eq
    (encD := encList (encClause encNat)) fun _ ↦ rfl
  have hA := listGetD_binary (encA := encClause encNat) ([] : Clause ℕ) hmat
    (snd encMResStepCtx encNat)
  have hlen := unary_to_binary.comp ((length_list (encClause encNat)).comp hmat)
  exact (bool_and'
    (bool_and' (binary_lt.comp ((snd encMResStepCtx encNat).prod hlen))
      (computableInPolyTime_mresClauseNonTautB.comp hA))
    (decide_eq' hL (computableInPolyTime_axiomMResLine.comp (hΦ.prod hA)))).of_enc_eq fun p ↦ by
    dsimp only [mresStepAxB, Function.comp_apply]

private theorem computableInPolyTime_mresStepResB :
    ComputableInPolyTime mresStepResB
      (encPair encMResStepCtx (encPair (encPair encNat encNat) encNat)) encBool := by
  let encRP := encPair (encPair encNat encNat) encNat
  let encResIn := encPair encMResStepCtx encRP
  have hΦ := (fst encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encRP).fst'
  have hls := (snd encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encRP).fst'
  have hL := (fst encMResLine encMResStep).comp (fst encMResStepCtx encRP).snd'.fst'
  have hidx := unary_to_binary.comp (fst encMResStepCtx encRP).snd'.snd'
  have hL1 := (fst encMResLine encMResStep).comp
    (listGetD_binary dummyMResEntry hls (snd encMResStepCtx encRP).fst'.fst')
  have hL2 := (fst encMResLine encMResStep).comp
    (listGetD_binary dummyMResEntry hls (snd encMResStepCtx encRP).fst'.snd')
  have h12345 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × ℕ) ↦
        decide (p.2.1.1 < p.1.2.2) && decide (p.2.1.2 < p.1.2.2) &&
          decide (p.2.2 ∈ p.1.1.1.existVars) &&
          decide ((p.2.2, true) ∈ (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1) &&
          decide ((p.2.2, false) ∈ (p.1.1.2.getD p.2.1.2 dummyMResEntry).1.1))
      encResIn encBool :=
    (bool_and' (bool_and' (bool_and' (bool_and'
      (binary_lt.comp ((snd encMResStepCtx encRP).fst'.fst'.prod hidx))
      (binary_lt.comp ((snd encMResStepCtx encRP).fst'.snd'.prod hidx)))
      (decide_mem (PCNF.computableInPolyTime_existVars.comp hΦ)
        (snd encMResStepCtx encRP).snd'))
      (decide_mem hL1.fst' ((snd encMResStepCtx encRP).snd'.prod (const true))))
      (decide_mem hL2.fst' ((snd encMResStepCtx encRP).snd'.prod (const false)))).of_enc_eq
      fun _ ↦ rfl
  have hf1 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × ℕ) ↦
        (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1.filter (· != (p.2.2, true)))
      encResIn (encClause encNat) :=
    filterWithInput (test := fun p l ↦ l != (p.2.2, true)) hL1.fst'
      ((bool_not.comp (beq (snd encResIn (encPair encNat encBool))
        ((fst encResIn (encPair encNat encBool)).snd'.snd'.prod (const true)))).of_enc_eq
        fun _ ↦ congrArg encBool (by simp [_root_.bne]))
  have hf2 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × ℕ) ↦
        (p.1.1.2.getD p.2.1.2 dummyMResEntry).1.1.filter (· != (p.2.2, false)))
      encResIn (encClause encNat) :=
    filterWithInput (test := fun p l ↦ l != (p.2.2, false)) hL2.fst'
      ((bool_not.comp (beq (snd encResIn (encPair encNat encBool))
        ((fst encResIn (encPair encNat encBool)).snd'.snd'.prod (const false)))).of_enc_eq
        fun _ ↦ congrArg encBool (by simp [_root_.bne]))
  have h6 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × ℕ) ↦
        decide (p.1.2.1.1.1 = ((p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1.filter (· != (p.2.2, true))
          ++ (p.1.1.2.getD p.2.1.2 dummyMResEntry).1.1.filter
            (· != (p.2.2, false))).eraseDupsBy (· == ·))) encResIn encBool :=
    (decide_eq' hL.fst'
      (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
        ((listAppend (encPair encNat encBool)).comp (hf1.prod hf2))
        (beq (fst (encPair encResIn (encPair encNat encBool)) (encPair encNat encBool)).snd'
          (snd (encPair encResIn (encPair encNat encBool)) (encPair encNat encBool))))).of_enc_eq
      fun _ ↦ rfl
  have h7 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × ℕ) ↦
        mergeMapsListsB p.1.1.1 p.2.2 p.1.2.2 (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.2
          (p.1.1.2.getD p.2.1.2 dummyMResEntry).1.2 == some p.1.2.1.1.2) encResIn encBool :=
    (beq (computableInPolyTime_mergeMapsListsB.comp
      (((hΦ.prod (snd encMResStepCtx encRP).snd').prod hidx).prod (hL1.snd'.prod hL2.snd')))
      ((optionSome (encList (encPair encNat encMergeMap))).comp hL.snd')).of_enc_eq fun _ ↦ rfl
  exact (bool_and' (bool_and' h12345 h6) h7).of_enc_eq fun p ↦ congrArg encBool (by
    dsimp only [mresStepResB])

private theorem computableInPolyTime_mresStepEWB (mode : MResMode) :
    ComputableInPolyTime (mresStepEWB mode)
      (encPair encMResStepCtx (encPair (encPair encNat encNat) encBool)) encBool := by
  let encWP := encPair (encPair encNat encNat) encBool
  let encEWIn := encPair encMResStepCtx encWP
  have hΦ := (fst encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encWP).fst'
  have hls := (snd encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encWP).fst'
  have hL := (fst encMResLine encMResStep).comp (fst encMResStepCtx encWP).snd'.fst'
  have hidx := unary_to_binary.comp (fst encMResStepCtx encWP).snd'.snd'
  have hL1 := (fst encMResLine encMResStep).comp
    (listGetD_binary dummyMResEntry hls (snd encMResStepCtx encWP).fst'.fst')
  have h1234 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        mode.allowsExistWeak && decide (p.2.1.1 < p.1.2.2) &&
          decide (p.2.1.2 ∈ p.1.1.1.existVars) &&
          decide ((p.2.1.2, !p.2.2) ∉ (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1))
      encEWIn encBool :=
    (bool_and' (bool_and' (bool_and'
      (const (encIn := encEWIn) (encOut := encBool) mode.allowsExistWeak)
      (binary_lt.comp ((snd encMResStepCtx encWP).fst'.fst'.prod hidx)))
      (decide_mem (PCNF.computableInPolyTime_existVars.comp hΦ)
        (snd encMResStepCtx encWP).fst'.snd'))
      (bool_not.comp (decide_mem hL1.fst'
        ((snd encMResStepCtx encWP).fst'.snd'.prod
          (bool_not.comp (snd encMResStepCtx encWP).snd'))))).of_enc_eq
      fun p ↦ congrArg encBool (by simp only [Function.comp_apply, _root_.decide_not])
  have h5 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        decide (p.1.2.1.1.1 =
          ((p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1 ++ [(p.2.1.2, p.2.2)]).eraseDupsBy (· == ·)))
      encEWIn encBool :=
    (decide_eq' hL.fst'
      (eraseDupsByWithInput (r := fun _ a b ↦ a == b)
        ((listAppend (encPair encNat encBool)).comp (hL1.fst'.prod
          ((cons (encPair encNat encBool)).comp
            (((snd encMResStepCtx encWP).fst'.snd'.prod (snd encMResStepCtx encWP).snd').prod
              (const [])))))
        (beq (fst (encPair encEWIn (encPair encNat encBool)) (encPair encNat encBool)).snd'
          (snd (encPair encEWIn (encPair encNat encBool)) (encPair encNat encBool))))).of_enc_eq
      fun _ ↦ rfl
  have h6 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        decide (p.1.2.1.1.2 = (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.2)) encEWIn encBool :=
    (decide_eq' hL.snd' hL1.snd').of_enc_eq fun _ ↦ rfl
  exact (bool_and' (bool_and' h1234 h5) h6).of_enc_eq fun p ↦ congrArg encBool (by
    dsimp only [mresStepEWB])

private theorem computableInPolyTime_mkConst :
    ComputableInPolyTime MergeMap.mkConst encBool encMergeMap :=
  (id'.ite' (const (encOut := encMergeMap) (MergeMap.mkConst true))
    (const (encOut := encMergeMap) (MergeMap.mkConst false))).of_enc_eq fun b ↦
    congrArg encMergeMap (by cases b <;> rfl)

private theorem computableInPolyTime_mresStepUWB (mode : MResMode) :
    ComputableInPolyTime (mresStepUWB mode)
      (encPair encMResStepCtx (encPair (encPair encNat encNat) encBool)) encBool := by
  let encWP := encPair (encPair encNat encNat) encBool
  let encUWIn := encPair encMResStepCtx encWP
  have hΦ := (fst encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encWP).fst'
  have hls := (snd encPCNF (encList encMResEntry)).comp (fst encMResStepCtx encWP).fst'
  have hL := (fst encMResLine encMResStep).comp (fst encMResStepCtx encWP).snd'.fst'
  have hidx := unary_to_binary.comp (fst encMResStepCtx encWP).snd'.snd'
  have hL1 := (fst encMResLine encMResStep).comp
    (listGetD_binary dummyMResEntry hls (snd encMResStepCtx encWP).fst'.fst')
  have h1234 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        mode.allowsUnivWeak && decide (p.2.1.1 < p.1.2.2) &&
          decide (p.2.1.2 ∈ p.1.1.1.univVars) &&
          decide (p.1.2.1.1.1 = (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.1))
      encUWIn encBool :=
    (bool_and' (bool_and' (bool_and'
      (const (encIn := encUWIn) (encOut := encBool) mode.allowsUnivWeak)
      (binary_lt.comp ((snd encMResStepCtx encWP).fst'.fst'.prod hidx)))
      (decide_mem (PCNF.computableInPolyTime_univVars.comp hΦ)
        (snd encMResStepCtx encWP).fst'.snd'))
      (decide_eq' hL.fst' hL1.fst')).of_enc_eq fun _ ↦ rfl
  have h5 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.2.any fun r ↦
          r.1 == p.2.1.2 && (r.2 == .trivial)) encUWIn encBool :=
    (anyWithInput (test := fun p r ↦ r.1 == p.2.1.2 && (r.2 == .trivial)) hL1.snd'
      (bool_and'
        (beq (snd encUWIn (encPair encNat encMergeMap)).fst'
          (fst encUWIn (encPair encNat encMergeMap)).snd'.fst'.snd')
        (beq (snd encUWIn (encPair encNat encMergeMap)).snd'
          (const MergeMap.trivial)))).of_enc_eq fun _ ↦ rfl
  have hmap : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.2.map fun r ↦
          if r.1 == p.2.1.2 then (r.1, MergeMap.mkConst p.2.2) else r)
      encUWIn (encList (encPair encNat encMergeMap)) :=
    (mapWithInput (f := fun p r ↦ if r.1 == p.2.1.2 then (r.1, MergeMap.mkConst p.2.2) else r)
      hL1.snd' ((beq (snd encUWIn (encPair encNat encMergeMap)).fst'
        (fst encUWIn (encPair encNat encMergeMap)).snd'.fst'.snd').ite'
        ((snd encUWIn (encPair encNat encMergeMap)).fst'.prod
          (computableInPolyTime_mkConst.comp
            (fst encUWIn (encPair encNat encMergeMap)).snd'.snd'))
        (snd encUWIn (encPair encNat encMergeMap)))).of_enc_eq fun _ ↦ rfl
  have h6 : ComputableInPolyTime
      (fun p : MResStepCtx × ((ℕ × ℕ) × Bool) ↦
        decide (p.1.2.1.1.2 = (p.1.1.2.getD p.2.1.1 dummyMResEntry).1.2.map fun r ↦
          if r.1 == p.2.1.2 then (r.1, MergeMap.mkConst p.2.2) else r)) encUWIn encBool :=
    (decide_eq' hL.snd' hmap).of_enc_eq fun _ ↦ rfl
  exact (bool_and' (bool_and' h1234 h5) h6).of_enc_eq fun p ↦ congrArg encBool (by
    dsimp only [mresStepUWB])

private theorem computableInPolyTime_mresStepS2B (mode : MResMode) :
    ComputableInPolyTime (mresStepS2B mode) (encPair encMResStepCtx encMResS2) encBool :=
  sumElimWithInput (snd encMResStepCtx encMResS2)
    ((computableInPolyTime_mresStepEWB mode).comp
      ((fst (encPair encMResStepCtx encMResS2) encMResWP).fst'.prod
        (snd (encPair encMResStepCtx encMResS2) encMResWP)))
    ((computableInPolyTime_mresStepUWB mode).comp
      ((fst (encPair encMResStepCtx encMResS2) encMResWP).fst'.prod
        (snd (encPair encMResStepCtx encMResS2) encMResWP)))

private theorem computableInPolyTime_mresStepS1B (mode : MResMode) :
    ComputableInPolyTime (mresStepS1B mode) (encPair encMResStepCtx encMResS1) encBool :=
  sumElimWithInput (snd encMResStepCtx encMResS1)
    (computableInPolyTime_mresStepResB.comp
      ((fst (encPair encMResStepCtx encMResS1) encMResRP).fst'.prod
        (snd (encPair encMResStepCtx encMResS1) encMResRP)))
    ((computableInPolyTime_mresStepS2B mode).comp
      ((fst (encPair encMResStepCtx encMResS1) encMResS2).fst'.prod
        (snd (encPair encMResStepCtx encMResS1) encMResS2)))

/-- `checkMResDerivB mode` is computable in polynomial time. -/
theorem computableInPolyTime_checkMResDerivB (mode : MResMode) :
    ComputableInPolyTime
      (fun p : PCNF × List (MResLine × MResStep) ↦ checkMResDerivB mode p.1 p.2)
      (encPair encPCNF (encList encMResEntry)) encBool := by
  let encLS := encList encMResEntry
  let encIn := encPair encPCNF encLS
  have hstep : ComputableInPolyTime
      (fun q : MResStepCtx ↦ checkMResStepB mode q.1.1 q.1.2 q.2.2 q.2.1)
      encMResStepCtx encBool := by
    have hΦ := (fst encPCNF encLS).comp (fst encIn (encPair encMResEntry encUnary))
    have hL := (fst encMResLine encMResStep).comp
      (snd encIn (encPair encMResEntry encUnary)).fst'
    have hidx := unary_to_binary.comp (snd encIn (encPair encMResEntry encUnary)).snd'
    have hwfL : ComputableInPolyTime
        (fun q : MResStepCtx ↦ mresLineWfB q.1.1 q.2.2 q.2.1.1) encMResStepCtx encBool := by
      have h1 := allWithInput (test := fun (q : MResStepCtx) (l : Literal ℕ) ↦
            decide (l.1 ∈ q.1.1.existVars))
        hL.fst'
        (decide_mem (PCNF.computableInPolyTime_existVars.comp
            (hΦ.comp (fst encMResStepCtx (encPair encNat encBool))))
          (snd encMResStepCtx (encPair encNat encBool)).fst')
      have h2 := computableInPolyTime_mresClauseNonTautB.comp hL.fst'
      have h3 := decide_eq' (mapWithInput (f := fun _ p ↦ p.1) hL.snd'
          (snd encMResStepCtx (encPair encNat encMergeMap)).fst')
        (PCNF.computableInPolyTime_univVars.comp hΦ)
      have h4 := allWithInput (test := fun q p ↦ p.2.wfB q.1.1 p.1 (q.2.2 + 3)) hL.snd'
        (computableInPolyTime_wfB.comp
          ((((hΦ.comp (fst encMResStepCtx (encPair encNat encMergeMap))).prod
            (snd encMResStepCtx (encPair encNat encMergeMap)).fst').prod
            (binary_add.comp ((hidx.comp (fst encMResStepCtx (encPair encNat encMergeMap))).prod
              (const 3)))).prod (snd encMResStepCtx (encPair encNat encMergeMap)).snd'))
      exact (bool_and' (bool_and' (bool_and' h1 h2) h3) h4).of_enc_eq fun _ ↦ rfl
    have hsum : ComputableInPolyTime (fun q : MResStepCtx ↦ q.2.1.2.toSum)
        encMResStepCtx encMResStepSum :=
      (of_eq (f := MResStep.toSum) (encIn := encMResStep) (encOut := encMResStepSum)
        fun _ ↦ rfl).comp (snd encIn (encPair encMResEntry encUnary)).fst'.snd'
    have hbody := sumElimWithInput
      (left := fun q a ↦ mresStepAxB (q, a))
      (right := fun q s ↦ mresStepS1B mode (q, s))
      hsum computableInPolyTime_mresStepAxB (computableInPolyTime_mresStepS1B mode)
    exact (bool_and' hwfL hbody).of_enc_eq fun q ↦ by
      dsimp only [mresStepS1B, mresStepS2B, mresStepAxB, mresStepResB, mresStepEWB, mresStepUWB]
      rcases q with ⟨⟨Φ, ls⟩, ⟨⟨L, s⟩, idx⟩⟩
      cases s <;> rfl
  have hwf := PCNF.computableInPolyTime_wellFormedB.comp (fst encPCNF encLS)
  have hne := bool_not.comp ((listIsEmpty' encMResEntry).comp (snd encPCNF encLS))
  have hall := allWithInput (test := fun (p : PCNF × List (MResLine × MResStep))
      (q : (MResLine × MResStep) × ℕ) ↦ checkMResStepB mode p.1 p.2 q.2 q.1)
    ((zipIdx encMResEntry).comp (snd encPCNF encLS)) hstep
  have hlast : ComputableInPolyTime
      (fun p : PCNF × List (MResLine × MResStep) ↦
        decide ((p.2.getD (p.2.length - 1) dummyMResEntry).1.1 = [])) encIn encBool := by
    have hlen := unary_to_binary.comp (unary_sub.comp
      (((length_list encMResEntry).comp (snd encPCNF encLS)).prod (const 1)))
    have hget := (fst (encClause encNat) _).comp ((fst encMResLine encMResStep).comp
      (listGetD_binary dummyMResEntry (snd encPCNF encLS) hlen))
    exact decide_eq' hget (const [])
  exact (bool_and' (bool_and' (bool_and' hwf hne) hall) hlast).of_enc_eq fun _ ↦ rfl

private abbrev RegSt : Type := List (List ℕ) × Bool

private abbrev encRegSt : RegSt ↪ List Bool := encPair (encList (encList encNat)) encBool

private abbrev encRegIn : (RegSt × (MResLine × MResStep)) ↪ List Bool :=
  encPair encRegSt encMResEntry

private def regStepAxB (q : (RegSt × (MResLine × MResStep)) × ℕ) : RegSt :=
  (q.1.1.1 ++ [[]], q.1.1.2)

private def regStepResB (q : (RegSt × (MResLine × MResStep)) × ((ℕ × ℕ) × ℕ)) : RegSt :=
  let r₁ := q.1.1.1.getD q.2.1.1 []; let r₂ := q.1.1.1.getD q.2.1.2 []
  (q.1.1.1 ++ [(q.2.2 :: (r₁ ++ r₂)).eraseDupsBy (· == ·)],
    q.1.1.2 && (!(decide (q.2.2 ∈ r₁)) && !(decide (q.2.2 ∈ r₂))))

private def regStepWB (q : (RegSt × (MResLine × MResStep)) × ((ℕ × ℕ) × Bool)) : RegSt :=
  (q.1.1.1 ++ [q.1.1.1.getD q.2.1.1 []], q.1.1.2)

private def regStepS2B
    (q : (RegSt × (MResLine × MResStep)) × (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool))) : RegSt :=
  q.2.elim (fun r ↦ regStepWB (q.1, r)) (fun r ↦ regStepWB (q.1, r))

private def regStepS1B (q : (RegSt × (MResLine × MResStep)) ×
    (((ℕ × ℕ) × ℕ) ⊕ (((ℕ × ℕ) × Bool) ⊕ ((ℕ × ℕ) × Bool)))) : RegSt :=
  q.2.elim (fun r ↦ regStepResB (q.1, r)) (fun s ↦ regStepS2B (q.1, s))

private theorem computableInPolyTime_regStepAxB :
    ComputableInPolyTime regStepAxB (encPair encRegIn encNat) encRegSt :=
  (((listAppend (encList encNat)).comp
    ((fst encRegIn encNat).fst'.fst'.prod (const [[]]))).prod
    (fst encRegIn encNat).fst'.snd').of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_regStepResB :
    ComputableInPolyTime regStepResB (encPair encRegIn encMResRP) encRegSt := by
  have hr1 := listGetD_binary (encA := encList encNat) ([] : List ℕ)
    (fst encRegIn encMResRP).fst'.fst' (snd encRegIn encMResRP).fst'.fst'
  have hr2 := listGetD_binary (encA := encList encNat) ([] : List ℕ)
    (fst encRegIn encMResRP).fst'.fst' (snd encRegIn encMResRP).fst'.snd'
  have hok := bool_and' (bool_not.comp (decide_mem hr1 (snd encRegIn encMResRP).snd'))
    (bool_not.comp (decide_mem hr2 (snd encRegIn encMResRP).snd'))
  have hdedup := eraseDupsByWithInput (r := fun _ a b ↦ a == b)
    ((cons encNat).comp
      ((snd encRegIn encMResRP).snd'.prod ((listAppend encNat).comp (hr1.prod hr2))))
    (beq (fst _ _).snd' (snd _ _))
  have hlist := (listAppend (encList encNat)).comp
    ((fst encRegIn encMResRP).fst'.fst'.prod
      ((cons (encList encNat)).comp (hdedup.prod (const []))))
  exact (hlist.prod (bool_and' (fst encRegIn encMResRP).fst'.snd' hok)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_regStepWB :
    ComputableInPolyTime regStepWB (encPair encRegIn encMResWP) encRegSt := by
  have hr := listGetD_binary (encA := encList encNat) ([] : List ℕ)
    (fst encRegIn encMResWP).fst'.fst' (snd encRegIn encMResWP).fst'.fst'
  exact (((listAppend (encList encNat)).comp
    ((fst encRegIn encMResWP).fst'.fst'.prod
      ((cons (encList encNat)).comp (hr.prod (const []))))).prod
    (fst encRegIn encMResWP).fst'.snd').of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_regStepS2B :
    ComputableInPolyTime regStepS2B (encPair encRegIn encMResS2) encRegSt :=
  sumElimWithInput (snd encRegIn encMResS2)
    (computableInPolyTime_regStepWB.comp ((fst (encPair encRegIn encMResS2) encMResWP).fst'.prod
      (snd (encPair encRegIn encMResS2) encMResWP)))
    (computableInPolyTime_regStepWB.comp ((fst (encPair encRegIn encMResS2) encMResWP).fst'.prod
      (snd (encPair encRegIn encMResS2) encMResWP)))

private theorem computableInPolyTime_regStepS1B :
    ComputableInPolyTime regStepS1B (encPair encRegIn encMResS1) encRegSt :=
  sumElimWithInput (snd encRegIn encMResS1)
    (computableInPolyTime_regStepResB.comp ((fst (encPair encRegIn encMResS1) encMResRP).fst'.prod
      (snd (encPair encRegIn encMResS1) encMResRP)))
    (computableInPolyTime_regStepS2B.comp ((fst (encPair encRegIn encMResS1) encMResS2).fst'.prod
      (snd (encPair encRegIn encMResS1) encMResS2)))

/-- `regularTraceB` is computable in polynomial time. -/
theorem computableInPolyTime_regularTraceB :
    ComputableInPolyTime regularTraceB (encList encMResEntry)
      (encPair (encList (encList encNat)) encBool) := by
  let encRes := encList encNat
  have hstep : ComputableInPolyTime
      (fun p : RegSt × (MResLine × MResStep) ↦
        match p.2.2 with
        | .axiomIdx _ => (p.1.1 ++ [[]], p.1.2)
        | .existWeak i _ _ | .univWeak i _ _ => (p.1.1 ++ [p.1.1.getD i []], p.1.2)
        | .res i₁ i₂ piv =>
          let r₁ := p.1.1.getD i₁ []
          let r₂ := p.1.1.getD i₂ []
          let ok := !(decide (piv ∈ r₁)) && !(decide (piv ∈ r₂))
          (p.1.1 ++ [(piv :: (r₁ ++ r₂)).eraseDupsBy (· == ·)], p.1.2 && ok))
      encRegIn encRegSt := by
    have hsum : ComputableInPolyTime (fun p : RegSt × (MResLine × MResStep) ↦ p.2.2.toSum)
        encRegIn encMResStepSum :=
      (of_eq (f := MResStep.toSum) (encIn := encMResStep) (encOut := encMResStepSum)
        fun _ ↦ rfl).comp (snd encRegSt encMResEntry).snd'
    exact (sumElimWithInput
      (left := fun p a ↦ regStepAxB (p, a))
      (right := fun p s ↦ regStepS1B (p, s))
      hsum computableInPolyTime_regStepAxB computableInPolyTime_regStepS1B).of_enc_eq fun p ↦ by
      dsimp only [regStepS1B, regStepS2B, regStepAxB, regStepResB, regStepWB]
      rcases p with ⟨⟨st, ok⟩, ⟨L, s⟩⟩; cases s <;> rfl
  -- Bound every reachable prefix accumulator of `regularTraceB`!
  let inv (ls : List (MResLine × MResStep)) (pref : List (MResLine × MResStep))
      (st : List (List ℕ) × Bool) : Prop :=
    st.1.length = pref.length ∧
    ∀ r ∈ st.1, r.Nodup ∧ ∀ v ∈ r, ∃ e ∈ ls, ∃ i₁ i₂, e.2 = .res i₁ i₂ v
  have hpoly : PolyBounded (fun ls : List (MResLine × MResStep) ↦ (encList encMResEntry ls).length)
      (fun ls ↦ 2 * ((encList encMResEntry ls).length *
        (2 * ((encList encMResEntry ls).length * (2 * (encList encMResEntry ls).length + 1)) + 1))
        + 4) := by
    let P := PolyBounded.self (size := fun ls : List (MResLine × MResStep) ↦
      (encList encMResEntry ls).length)
    have h1 := ((PolyBounded.const 2).mul P).add (.const 1)
    have h2 := ((PolyBounded.const 2).mul (P.mul h1)).add (.const 1)
    exact ((PolyBounded.const 2).mul (P.mul h2)).add (.const 4)
  refine ((foldl_spec id' (const ([], true)) hstep inv
    (fun _ ↦ ⟨rfl, fun _ h ↦ by simp at h⟩)
    (fun ls pref st e hpre ⟨hlen, hmem⟩ ↦ ?_) hpoly
    (fun ls pref st hpre ⟨hlen, hmem⟩ ↦ ?_)).1).of_enc_eq fun _ ↦ rfl
  · have heMem : e ∈ ls := hpre.subset (by simp)
    rcases e with ⟨L, s⟩
    cases s with
    | axiomIdx _ =>
      refine ⟨by simp [hlen], fun r hr ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · exact hmem r h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨List.nodup_nil,
        fun _ h ↦ by simp at h⟩
    | existWeak i _ _ | univWeak i _ _ =>
      refine ⟨by simp [hlen], fun r hr ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · exact hmem r h1
      · simp only [List.mem_singleton] at h2; subst h2
        by_cases hi : i < st.1.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hmem _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨List.nodup_nil, fun _ h ↦ by simp at h⟩
    | res i₁ i₂ piv =>
      refine ⟨by simp [hlen], fun r hr ↦ ?_⟩
      rcases List.mem_append.1 hr with h1 | h2
      · exact hmem r h1
      · simp only [List.mem_singleton] at h2; subst h2
        refine ⟨?_, fun v hv ↦ ?_⟩
        · -- `eraseDupsBy (· == ·)` is `Nodup`
          have hnd : ∀ (l : List ℕ), (l.eraseDupsBy (· == ·)).Nodup := fun l ↦ by
            induction hl : l.length using Nat.strongRecOn generalizing l with
            | ind n ih =>
              cases l with
              | nil => simp
              | cons a t =>
                simp only [List.length_cons] at hl
                rw [List.eraseDupsBy_cons, List.nodup_cons]
                have hsub : (t.filter fun b ↦ decide ((b == a) = false)).length < n :=
                  (List.length_filter_le _ _).trans_lt (by omega)
                refine ⟨fun hm ↦ ?_, ih _ hsub _ rfl⟩
                have := mem_eraseDupsBy_subset_pt _ _ hm
                rw [List.mem_filter] at this; simp at this
          exact hnd _
        · have hv' := mem_eraseDupsBy_subset_pt _ _ hv
          rcases List.mem_cons.1 hv' with rfl | hrest
          · exact ⟨(L, .res i₁ i₂ v), heMem, i₁, i₂, rfl⟩
          · rcases List.mem_append.1 hrest with hA | hB
            · by_cases hi : i₁ < st.1.length
              · rw [List.getD_eq_getElem _ _ hi] at hA; exact (hmem _ (List.getElem_mem hi)).2 v hA
              · rw [List.getD_eq_default _ _ (by omega)] at hA; simp at hA
            · by_cases hi : i₂ < st.1.length
              · rw [List.getD_eq_getElem _ _ hi] at hB; exact (hmem _ (List.getElem_mem hi)).2 v hB
              · rw [List.getD_eq_default _ _ (by omega)] at hB; simp at hB
  · set N := (encList encMResEntry ls).length
    have hpreLen : st.1.length ≤ N :=
      hlen ▸ hpre.length_le.trans (length_le_encList_pt encMResEntry ls)
    have hnatR : ∀ r ∈ st.1, ∀ v ∈ r, (encNat v).length ≤ N := fun r hr v hv ↦ by
      obtain ⟨e, he, i₁, i₂, hes⟩ := (hmem r hr).2 v hv
      have h1 := length_mem_le_encList_pt encMResEntry he
      have h2 : (encMResEntry e).length =
          2 * (encMResLine e.1).length + 1 + (encMResStep e.2).length := length_encPair e
      have h3 : (encMResStep e.2).length =
          4 * (encNat i₁).length + 2 * (encNat i₂).length + (encNat v).length + 5 := by
        rw [hes, length_encMResStep_res]; omega
      omega
    have hlenR : ∀ r ∈ st.1, r.length ≤ N := fun r hr ↦ by
      have hsub : r.toFinset ⊆ (ls.filterMap fun e ↦ match e.2 with
          | .res _ _ v => some v | _ => none).toFinset := fun v hv ↦ by
        obtain ⟨e, he, i₁, i₂, hes⟩ := (hmem r hr).2 v (List.mem_toFinset.1 hv)
        exact List.mem_toFinset.2 (List.mem_filterMap.2 ⟨e, he, by simp [hes]⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hmem r hr).1] at hcard
      exact (hcard.trans (List.toFinset_card_le _)).trans
        ((List.length_filterMap_le _ _).trans (length_le_encList_pt encMResEntry ls))
    have hlistEnc : (encList encRes st.1).length ≤ N * (2 * (N * (2 * N + 1)) + 1) :=
      (length_encList_le_pt encRes st.1 (B := N * (2 * N + 1)) fun r hr ↦
        (length_encList_le_pt encNat r (hnatR r hr)).trans
          (Nat.mul_le_mul_right _ (hlenR r hr))).trans (Nat.mul_le_mul_right _ hpreLen)
    have hbool : (encBool st.2).length = 1 := by cases st.2 <;> rfl
    have hmul := Nat.mul_le_mul_left 2 hlistEnc
    dsimp only [encRes] at hmul; simp only [length_encPair, hbool]; omega

/-- `checkMResRegularB mode` is computable in polynomial time. -/
theorem computableInPolyTime_checkMResRegularB (mode : MResMode) :
    ComputableInPolyTime
      (fun p : PCNF × List (MResLine × MResStep) ↦ checkMResRegularB mode p.1 p.2)
      (encPair encPCNF (encList encMResEntry)) encBool :=
  bool_and' (computableInPolyTime_checkMResDerivB mode)
    (((snd (encList (encList encNat)) encBool).comp computableInPolyTime_regularTraceB).comp
      (snd _ _))

end PrenexQBF
end PaperLib
