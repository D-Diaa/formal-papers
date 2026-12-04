module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationPolyTime
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.ExtendedFrege.ImpsPolyTime
import PaperLib.Computability.ProofComplexity.MergeResolution.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Sub-Chunks for Chew–Slivovsky Phase 1 Translation

This module proves polynomial-time computability of the Phase 1 sub-chunk generators
(`chunkAllStratCopy`, `chunkAllClauseAnts`, `chunkResStrat1`, `chunkResStrat2`) together with
encoding-length and list-length helper bounds used to assemble `QBF-eFrege` p-simulations of Merge
Resolution, all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.polyTime_chunkAllStratCopy`: polynomial-time computability of
  `chunkAllStratCopy`.
* `PaperLib.PrenexQBF.polyTime_chunkAllClauseAnts`: polynomial-time computability of
  `chunkAllClauseAnts`.
* `PaperLib.PrenexQBF.polyTime_chunkResStrat1`: polynomial-time computability of
  `chunkResStrat1`.
* `PaperLib.PrenexQBF.polyTime_chunkResStrat2`: polynomial-time computability of
  `chunkResStrat2`.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
-/

public section

namespace PaperLib
namespace PrenexQBF

private theorem eraseDupsBy_sublist_aux {α : Type*} {r : α → α → Bool} {l : List α} :
    (l.eraseDupsBy r).Sublist l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn
      rw [List.eraseDupsBy_cons]
      have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
        (List.length_filter_le _ _).trans_lt (by omega)
      exact ((ih _ hlt rfl).trans List.filter_sublist).cons_cons a

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Computability.ProofComplexity.ExtendedFrege

/-! ### Elementary `.length` bounds for Phase 1 & Phase 2 chunks -/

/-- Upper bound on the line count of `chunkIffTransImps`. -/
theorem length_chunkIffTransImps_le (Γ : List (Formula ℕ)) (a b c : Formula ℕ)
    (iAB iBC off : ℕ) :
    (chunkIffTransImps Γ a b c iAB iBC off).length ≤ 22 * Γ.length + iffTransImpsConst := by
  rw [length_chunkIffTransImps]
  change schemaIffTrans.length + 22 * Γ.length + 14 ≤ 22 * Γ.length + (schemaIffTrans.length + 14)
  omega

/-- Upper bound on the line count of `chunkApplySchema2`. -/
theorem length_chunkApplySchema2_le {k : ℕ} (Γ : List (Formula ℕ))
    (sc : List (SchemaFormula k × SchemaStep k)) (env : Fin k → Formula ℕ)
    (a b c : Formula ℕ) (iA iB off : ℕ) :
    (chunkApplySchema2 Γ sc env a b c iA iB off).length ≤ sc.length + 22 * Γ.length + 14 := by
  rw [length_chunkApplySchema2]

/-! ### Encoding and list length helpers -/

/-- Length of a list is bounded by its bit-encoding length. -/
theorem length_le_encList_sys {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | _ :: t => by
    have ih := length_le_encList_sys enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

/-- Encoding length of a list element is bounded by the list encoding length. -/
theorem length_mem_le_encList_sys {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | x :: t, a, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have ih := length_mem_le_encList_sys enc ht; omega

/-- Encoding length of `l.getD i d` is bounded by list plus default encoding lengths. -/
theorem length_enc_getD_le_sys {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (i : ℕ) (d : α) : (enc (l.getD i d)).length ≤ (encList enc l).length + (enc d).length := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact (length_mem_le_encList_sys enc (List.getElem_mem hi)).trans (Nat.le_add_right _ _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.le_add_left _ _

/-- `List.eraseDupsBy` does not increase list length. -/
theorem length_eraseDupsBy_le {α : Type*} (p : α → α → Bool) :
    ∀ l : List α, (l.eraseDupsBy p).length ≤ l.length
  | [] => by simp
  | a :: t => List.Sublist.length_le (eraseDupsBy_sublist_aux (r := p) (l := a :: t))

/-- Encoding length of a DAG merge-map bounds the encoding length of its node list. -/
theorem length_encMergeMap_dag_ns (r : ℕ) (ns : List (ℕ × MergeNode)) :
    ns.length ≤ (encMergeMap (.dag r ns)).length := by
  have h1 : ns.length ≤ (encList (encPair encNat encMergeNode) ns).length :=
    length_le_encList_sys _ ns
  have h2 : (encMergeMap (.dag r ns)).length =
      (true :: encPair encNat (encList (encPair encNat encMergeNode)) (r, ns)).length := rfl
  rw [h2, List.length_cons, length_encPair]; dsimp only; omega

/-- `lineAnts` has length at most `L.1.length + L.2.length`. -/
theorem length_lineAnts_le (base uLen idStride i : ℕ) (L : MResLine) :
    (lineAnts base uLen idStride i L).length ≤ L.2.length + L.1.length := by
  rw [length_lineAnts, length_stratAnts]
  have h1 := length_stratAntPairs_le base uLen idStride i L.2
  have h2 := length_clauseAnts_le L.1
  omega

/-- Uniform length bound for `List.foldl` accumulating chunks and optional indices. -/
theorem length_foldl_chunkOpt_le {Item : Type} (l : List Item)
    (init : List (Formula ℕ × QBFeFregeStep)) (off B : ℕ)
    (f : ℕ → List ℕ → Item → List (Formula ℕ × QBFeFregeStep) × Option ℕ)
    (hB : ∀ o idxs item, item ∈ l → (f o idxs item).1.length ≤ B) :
    (l.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) item ↦
      let r := f (off + st.1.length) st.2 item
      (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx]))
      (init, [])).1.length ≤ init.length + l.length * B := by
  have hgen : ∀ (m : List Item) (st : List (Formula ℕ × QBFeFregeStep) × List ℕ),
      (∀ o idxs item, item ∈ m → (f o idxs item).1.length ≤ B) →
      (m.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) item ↦
        let r := f (off + st.1.length) st.2 item
        (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx]))
        st).1.length ≤ st.1.length + m.length * B := by
    intro m; induction m with
    | nil => intro st _; simp
    | cons item t ih =>
      intro st hm
      simp only [List.foldl_cons]
      let r := f (off + st.1.length) st.2 item
      have h1 := ih (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])
        fun o idxs it hit ↦ hm o idxs it (List.mem_cons_of_mem _ hit)
      have h2 := hm (off + st.1.length) st.2 item (by simp)
      dsimp only [r] at h1
      simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 ⊢
      omega
  exact hgen l (init, []) hB

private theorem foldl_congr_step {α β : Type*} {f g : β → α → β} (l : List α) (b : β)
    (h : ∀ st x, f st x = g st x) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, h]; exact ih _

/-! ### Polynomial-time computability of Phase 1 sub-chunks -/

/-- Polynomial-time computability of `isoPairsSorted`. -/
theorem polyTime_isoPairsSorted :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦
        isoPairsSorted p.1.1 p.2.1 p.1.2 p.2.2)
      (encPair (encPair encNat (encList (encPair encNat encMergeNode)))
        (encPair encNat (encList (encPair encNat encMergeNode))))
      (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)
  let encQ := encPair encP encNodeEntry
  have hR := computableInPolyTime_isoRel
  have hFind := polyTime_find (hR.comp (fst encP encNodeEntry))
    (beq (snd encQ encIdPair).fst' (fst encQ encIdPair).snd'.fst')
  have hItem : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode))) × (ℕ × MergeNode) ↦
        ((MergeMap.isoRel q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2).find? fun r ↦ r.1 == q.2.1).elim
          [] fun r ↦ [r])
      encQ (encList encIdPair) :=
    polyTime_optionElim hFind (const [])
      ((cons encIdPair).comp ((snd encQ encIdPair).prod (const [])))
  have hres := polyTime_flatMap
    (fst (encPair encNat encNodeTable) (encPair encNat encNodeTable)).snd' hItem
  exact hres.of_enc_eq fun p ↦ by
    congr 1; dsimp only [Function.comp_apply]
    have haux : ∀ l : List (ℕ × MergeNode),
        l.flatMap (fun a ↦ ((MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun r ↦
          r.1 == a.1).elim [] fun r ↦ [r]) =
        l.filterMap fun x ↦ (MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun q ↦
          q.1 == x.1 := fun l ↦ by
      induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        cases (MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun q ↦ q.1 == x.1 <;> simp [ih]
    exact (haux p.1.2).symm

/-- Polynomial-time computability of `isoPairsSortedSwap`. -/
theorem polyTime_isoPairsSortedSwap :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode)) ↦
        isoPairsSortedSwap p.1.1 p.2.1 p.1.2 p.2.2)
      (encPair (encPair encNat (encList (encPair encNat encMergeNode)))
        (encPair encNat (encList (encPair encNat encMergeNode))))
      (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair encNat encNodeTable) (encPair encNat encNodeTable)
  let encQ := encPair encP encNodeEntry
  have hR := computableInPolyTime_isoRel
  have hFind := polyTime_find (hR.comp (fst encP encNodeEntry))
    (beq (snd encQ encIdPair).snd' (fst encQ encIdPair).snd'.fst')
  have hItem : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × MergeNode)) × (ℕ × List (ℕ × MergeNode))) × (ℕ × MergeNode) ↦
        ((MergeMap.isoRel q.1.1.1 q.1.2.1 q.1.1.2 q.1.2.2).find? fun r ↦ r.2 == q.2.1).elim
          [] fun r ↦ [(r.2, r.1)])
      encQ (encList encIdPair) :=
    polyTime_optionElim hFind (const [])
      ((cons encIdPair).comp (((snd encQ encIdPair).snd'.prod
        (snd encQ encIdPair).fst').prod (const [])))
  have hres := polyTime_flatMap
    (snd (encPair encNat encNodeTable) (encPair encNat encNodeTable)).snd' hItem
  exact hres.of_enc_eq fun p ↦ by
    congr 1; dsimp only [Function.comp_apply]
    have haux : ∀ l : List (ℕ × MergeNode),
        l.flatMap (fun a ↦ ((MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun r ↦
          r.2 == a.1).elim [] fun r ↦ [(r.2, r.1)]) =
        l.filterMap fun x ↦ ((MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun q ↦
          q.2 == x.1).map fun q ↦ (q.2, q.1) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.filterMap_cons, List.flatMap_cons]
        cases (MergeMap.isoRel p.1.1 p.2.1 p.1.2 p.2.2).find? fun q ↦ q.2 == x.1 <;> simp [ih]
    exact (haux p.2.2).symm

private theorem polyTime_chunkWithEndIdx {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List (Formula ℕ × QBFeFregeStep)} {o : γ → ℕ}
    (hf : ComputableInPolyTime f enc (encList encQBFeFregeEntry))
    (ho : ComputableInPolyTime o enc encNat) :
    ComputableInPolyTime (fun x ↦ (f x, some (o x + (f x).length - 1))) enc
      (encPair (encList encQBFeFregeEntry) (encOption encNat)) :=
  hf.prod ((optionSome encNat).comp (binary_sub.comp ((binary_add.comp (ho.prod
    (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)))).prod (const 1))))

private def chunkOptSome (o : ℕ) (c : List (Formula ℕ × QBFeFregeStep)) :
    List (Formula ℕ × QBFeFregeStep) × Option ℕ :=
  (c, some (o + c.length - 1))

private abbrev encStratQ1 {γ : Type} (encIn : γ ↪ List Bool) :
    ((γ × ℕ) × List ℕ) ↪ List Bool :=
  encPair (encPair encIn encNat) (encList encNat)

private abbrev encStratQ2 : ((ℕ × MergeMap) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encMergeMap) encUnary

private abbrev encDag : (ℕ × List (ℕ × MergeNode)) ↪ List Bool :=
  encPair encNat encNodeTable

private abbrev encStratFoldQ {γ : Type} (encIn : γ ↪ List Bool) :
    (((γ × ℕ) × List ℕ) × ((ℕ × MergeMap) × ℕ)) ↪ List Bool :=
  encPair (encStratQ1 encIn) encStratQ2

/-- Polynomial-time computability of `chunkAllStratCopy`. -/
theorem polyTime_chunkAllStratCopy :
    ComputableInPolyTime
      (fun p : (((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) × ℕ) ×
          ℕ) × ℕ) × List (ℕ × MergeMap)) × List (ℕ × MergeMap) × ℕ ↦
        chunkAllStratCopy p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2
          p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
        (encList (encPair encNat encMergeMap)))
        (encPair (encList (encPair encNat encMergeMap)) encNat))
      (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
    (encList (encPair encNat encMergeMap))) (encPair (encList (encPair encNat encMergeMap)) encNat)
  let stepFn := fun (p : (((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) ×
      ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) × List (ℕ × MergeMap) × ℕ) (o : ℕ) (_ : List ℕ)
      (item : (ℕ × MergeMap) × ℕ) ↦
    match item.1.2 with
    | .trivial => ([], none)
    | .dag rSrc nsSrc =>
      match (p.1.2.getD item.2 (0, .trivial)).2 with
      | .trivial => ([], none)
      | .dag rCur nsCur =>
        let c := chunkStratCopy p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2
          p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 item.2 item.1.1 rCur rSrc nsCur nsSrc
          (nsSrc.map fun (r : ℕ × MergeNode) ↦ (r.1, r.1)) o
        chunkOptSome o c
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × ((ℕ × MergeMap) × ℕ) ↦ stepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encStratFoldQ encIn) (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    let encQ := encStratFoldQ encIn
    let encR := encPair encQ encDag; let encS := encPair encR encDag
    have hP := (fst (encStratQ1 encIn) encStratQ2).fst'.fst'
    have hO := (fst (encStratQ1 encIn) encStratQ2).fst'.snd'
    have hItem := snd (encStratQ1 encIn) encStratQ2
    have hOptSrc : ComputableInPolyTime (fun q : (_ × ((ℕ × MergeMap) × ℕ)) ↦
        q.2.1.2.toOpt) encQ encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hItem.fst'.snd'
    have hCurM := (listGetDWithInput (hP.fst'.snd'.comp (fst encQ encDag))
      ((hItem.snd').comp (fst encQ encDag)) (0, .trivial)).snd'
    have hOptCur : ComputableInPolyTime (fun r : (_ × (ℕ × List (ℕ × MergeNode))) ↦
        ((r.1.1.1.1.1.2.getD r.1.2.2 (0, .trivial)).2).toOpt) encR encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hCurM
    have hInner : ComputableInPolyTime
        (fun s : ((_ × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode))) ↦
          let q := s.1.1; let p := q.1.1.1; let o := q.1.1.2; let item := q.2
          let c := chunkStratCopy p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2
            p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 item.2 item.1.1 s.2.1 s.1.2.1 s.2.2
            s.1.2.2 (s.1.2.2.map fun r ↦ (r.1, r.1)) o
          (c, some (o + c.length - 1)))
        encS (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
      have hQ := (fst encR encDag).fst'
      have hP' := hP.comp hQ; have hO' := hO.comp hQ; have hIt' := hItem.comp hQ
      have hSrc := (fst encR encDag).snd'; have hCur := snd encR encDag
      have hPairs := polyTime_map hSrc.snd'
        ((snd encS encNodeEntry).fst'.prod (snd encS encNodeEntry).fst')
      have hC := (polyTime_chunkStratCopy.comp
        ((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod hCur.fst').prod hSrc.fst').prod hCur.snd').prod hSrc.snd').prod
          hPairs).prod hO')).of_enc_eq fun _ ↦ by dsimp only [Function.comp_apply]
      exact polyTime_chunkWithEndIdx hC hO'
    have hBranch1 := polyTime_optionElim hOptCur (const ([], none)) hInner
    exact (polyTime_optionElim hOptSrc (const ([], none)) hBranch1).of_enc_eq fun q ↦ by
      dsimp only [stepFn, Function.comp_apply]
      cases q.2.1.2 with
      | trivial => rfl
      | dag rSrc nsSrc =>
        cases (q.1.1.1.1.2.getD q.2.2 (0, .trivial)).2 <;> rfl
  refine (computableInPolyTime_foldl_chunkOpt (f := stepFn)
    ((zipIdx (encPair encNat encMergeMap)).comp (snd _ _).fst')
    (const []) (snd _ _).snd' hstep ?_).of_enc_eq fun p ↦ by
      congr 1
      refine foldl_congr_step _ _ fun st item ↦ ?_
      dsimp only [stepFn]
      cases item.1.2 with
      | trivial => simp only [List.append_nil]
      | dag rSrc nsSrc =>
        cases (p.1.2.getD item.2 (0, .trivial)).2 with
        | trivial => simp only [List.append_nil]
        | dag _ _ => rfl
  refine ⟨fun p ↦ dagEquivStepLenBound * (encIn p).length + 32 * (encIn p).length + stratCopyConst,
    (((PolyBounded.const dagEquivStepLenBound).mul PolyBounded.self).add
      ((PolyBounded.const 32).mul PolyBounded.self)).add (.const stratCopyConst),
    fun p o idxs item hmem ↦ ?_⟩
  dsimp only [stepFn, chunkOptSome]
  have hΓ : p.1.1.1.1.1.1.1.2.length ≤ (encIn p).length := by
    have h1 := length_le_encList_sys encFormula p.1.1.1.1.1.1.1.2
    have h2 : (encList encFormula p.1.1.1.1.1.1.1.2).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  have hSrcM : item.1 ∈ p.2.1 := by
    dsimp only [Function.comp_apply] at hmem
    rcases item with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hmem
    rw [hx]; exact List.getElem_mem (by omega)
  cases hM : item.1.2 with
  | trivial => simp
  | dag rSrc nsSrc =>
    cases hC : (p.1.2.getD item.2 (0, .trivial)).2 with
    | trivial => simp
    | dag rCur nsCur =>
      have hns : nsSrc.length ≤ (encIn p).length := by
        have h1 := length_encMergeMap_dag_ns rSrc nsSrc
        have h2 : (encMergeMap (.dag rSrc nsSrc)).length ≤
          (encPair encNat encMergeMap item.1).length := by
          rw [← hM]; simp only [length_encPair]; omega
        have h3 := length_mem_le_encList_sys (encPair encNat encMergeMap) hSrcM
        have h4 : (encList (encPair encNat encMergeMap) p.2.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have hlen := length_chunkStratCopy_le p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2
        p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 item.2 item.1.1 rCur rSrc nsCur nsSrc
        (nsSrc.map fun r ↦ (r.1, r.1)) o
      simp only [List.length_map] at hlen
      exact ⟨by dsimp only; nlinarith, fun idx hidx ↦ Or.inl (by
        dsimp only at hidx ⊢; simp only [Option.some.injEq] at hidx; omega)⟩

/-- Polynomial-time computability of `chunkAllClauseAnts`. -/
theorem polyTime_chunkAllClauseAnts :
    ComputableInPolyTime
      (fun p : ((List (Formula ℕ) × Clause ℕ) × Option (ℕ × ℕ)) × ℕ ↦
        chunkAllClauseAnts p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encFormula) (encClause encNat))
        (encOption (encPair encNat encNat))) encNat)
      (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encList encFormula) (encClause encNat))
    (encOption (encPair encNat encNat))) encNat
  have hneg : ComputableInPolyTime Literal.negFormula (encPair encNat encBool) encFormula :=
    ((snd encNat encBool).ite' (polyTime_neg.comp (polyTime_atom.comp (fst encNat encBool)))
      (polyTime_atom.comp (fst encNat encBool))).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  let stepFn := fun (p : ((List (Formula ℕ) × Clause ℕ) × Option (ℕ × ℕ)) × ℕ) (o : ℕ) (_ : List ℕ)
      (l : Literal ℕ) ↦
    match p.1.2 with
    | some (piv, iPiv) =>
      if l == (piv, false) then ([], some iPiv)
      else
        let c := chunkImpsMem p.1.1.1 (p.1.1.1.idxOf l.negFormula) o
        (c, some (o + c.length - 1))
    | none =>
      let c := chunkImpsMem p.1.1.1 (p.1.1.1.idxOf l.negFormula) o
      (c, some (o + c.length - 1))
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × Literal ℕ ↦ stepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encIn encNat) (encList encNat)) (encPair encNat encBool))
      (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    let encQ1 := encPair (encPair encIn encNat) (encList encNat)
    let encQ2 := encPair encNat encBool
    let encQ := encPair encQ1 encQ2
    have hΓ := (fst encQ1 encQ2).fst'.fst'.fst'.fst'.fst'
    have hPivOpt := (fst encQ1 encQ2).fst'.fst'.fst'.snd'
    have hO := (fst encQ1 encQ2).fst'.snd'
    have hL := snd encQ1 encQ2
    have hcMem := computableInPolyTime_chunkImpsMem.comp
      ((hΓ.prod (idxOfWithInput hΓ (hneg.comp hL))).prod hO)
    have hDef := hcMem.prod ((optionSome encNat).comp (binary_sub.comp ((binary_add.comp (hO.prod
      (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hcMem)))).prod (const 1))))
    have hSome := (beq (hL.comp (fst encQ encIdPair))
      ((snd encQ encIdPair).fst'.prod (const false))).ite'
      ((const []).prod ((optionSome encNat).comp (snd encQ encIdPair).snd'))
      (hDef.comp (fst encQ encIdPair))
    exact (polyTime_optionElim hPivOpt hDef hSome).of_enc_eq fun q ↦ by
      dsimp only [stepFn, Function.comp_apply]
      cases q.1.1.1.1.2 with
      | none => rfl
      | some pp => cases (q.2 == (pp.1, false)) <;> rfl
  refine (computableInPolyTime_foldl_chunkOpt (f := stepFn)
    (eraseDupsByWithInput (fst _ _).fst'.snd' (beq (fst _ _).snd' (snd _ _)))
    (const []) (snd _ _) hstep ?_).of_enc_eq fun p ↦ by
      congr 1
      refine foldl_congr_step _ _ fun st l ↦ ?_
      dsimp only [stepFn]
      cases p.1.2 with
      | none => rfl
      | some pp =>
        rcases pp with ⟨piv, iPiv⟩
        by_cases h : (l == (piv, false)) = true <;> simp [h]
  refine ⟨fun p ↦ 5 + 8 * (encIn p).length,
    (PolyBounded.const 5).add ((PolyBounded.const 8).mul PolyBounded.self),
    fun p o idxs l _ ↦ ?_⟩
  dsimp only [stepFn]
  have hΓ : p.1.1.1.length ≤ (encIn p).length := by
    have h1 := length_le_encList_sys encFormula p.1.1.1
    have h2 : (encList encFormula p.1.1.1).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  have hMem := length_chunkImpsMem_le p.1.1.1 (p.1.1.1.idxOf l.negFormula) o
  cases hopt : p.1.2 with
  | none =>
    dsimp only
    exact ⟨by omega, fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
  | some pp =>
    dsimp only
    by_cases heq : (l == (pp.1, false)) = true
    · simp only [heq, ↓reduceIte, List.length_nil, Nat.zero_le, true_and]
      intro idx hidx; right
      simp only [Option.some.injEq] at hidx; subst hidx
      have h1 : (encOption (encPair encNat encNat) (some pp)).length ≤ (encIn p).length := by
        rw [← hopt]; simp only [encIn, length_encPair]; omega
      change (true :: encPair encNat encNat pp).length ≤ _ at h1
      simp only [List.length_cons, length_encPair, encIn, encClause] at h1 ⊢; omega
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩

/-- Polynomial-time computability of `chunkResStrat1`. -/
theorem polyTime_chunkResStrat1 :
    ComputableInPolyTime
      (fun p : (((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) × ℕ) ×
          ℕ) × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ×
          (List (ℕ × MergeMap) × List (ℕ × MergeMap)) × ℕ ↦
        chunkResStrat1 p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
        encNat) encNat) (encList (encPair encNat encMergeMap)))
        (encPair (encPair (encList (encPair encNat encMergeMap))
          (encList (encPair encNat encMergeMap))) encNat))
      (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encPair (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat)
    encNat) encNat) encNat) (encList (encPair encNat encMergeMap)))
    (encPair (encPair (encList (encPair encNat encMergeMap))
      (encList (encPair encNat encMergeMap))) encNat)
  let stepFn := fun (p : (((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) ×
      ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ×
      (List (ℕ × MergeMap) × List (ℕ × MergeMap)) × ℕ) (o : ℕ) (_ : List ℕ)
      (item : (ℕ × MergeMap) × ℕ) ↦
    match item.1.2 with
    | .trivial => ([], none)
    | .dag r₁ ns₁ =>
      let M₂ := (p.2.1.1.getD item.2 (0, .trivial)).2
      let M₃ := (p.2.1.2.getD item.2 (0, .trivial)).2
      match M₃ with
      | .trivial => ([], none)
      | .dag r₃ ns₃ =>
        let c := match M₂ with
          | .trivial =>
            chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              r₃ r₁ ns₃ ns₁ (ns₁.map fun (r : ℕ × MergeNode) ↦ (r.1, r.1)) o
          | .dag r₂ ns₂ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
                p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
                r₃ r₁ ns₃ ns₁
                (if r₁ ≤ r₂ then ns₁.map fun (r : ℕ × MergeNode) ↦ (r.1, r.1)
                  else isoPairsSortedSwap r₁ r₂ ns₁ ns₂) o
            else
              chunkStratBranch p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
                p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
                p.1.1.1.2 r₁ r₂ r₁ false p.1.1.2 ns₃ ns₁ o
        (c, some (o + c.length - 1))
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × ((ℕ × MergeMap) × ℕ) ↦ stepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encStratFoldQ encIn) (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    let encQ1 := encPair (encPair encIn encNat) (encList encNat)
    let encQ2 := encPair (encPair encNat encMergeMap) encUnary
    let encQ := encPair encQ1 encQ2
    let encDag := encPair encNat encNodeTable
    let encR := encPair encQ encDag
    let encS := encPair encR encDag
    let encT := encPair encS encDag
    have hP := (fst encQ1 encQ2).fst'.fst'
    have hO := (fst encQ1 encQ2).fst'.snd'
    have hItem := snd encQ1 encQ2
    have hOpt1 : ComputableInPolyTime (fun q : (_ × ((ℕ × MergeMap) × ℕ)) ↦ q.2.1.2.toOpt)
        encQ encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hItem.fst'.snd'
    have hM3 := (listGetDWithInput (hP.snd'.fst'.snd'.comp (fst encQ encDag))
      (hItem.snd'.comp (fst encQ encDag)) (0, .trivial)).snd'
    have hOpt3 : ComputableInPolyTime (fun r : (_ × (ℕ × List (ℕ × MergeNode))) ↦
        ((r.1.1.1.1.2.1.2.getD r.1.2.2 (0, .trivial)).2).toOpt) encR encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hM3
    have hM2 := (listGetDWithInput
      (hP.snd'.fst'.fst'.comp ((fst encQ encDag).comp (fst encR encDag)))
      (hItem.snd'.comp ((fst encQ encDag).comp (fst encR encDag))) (0, .trivial)).snd'
    have hOpt2 : ComputableInPolyTime (fun s : ((_ × _) × _) ↦
        ((s.1.1.1.1.1.2.1.1.getD s.1.1.2.2 (0, .trivial)).2).toOpt) encS encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hM2
    have hCopy : ComputableInPolyTime
        (fun s : ((_ × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode))) ↦
          let q := s.1.1; let p := q.1.1.1; let o := q.1.1.2; let item := q.2
          chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
            s.2.1 s.1.2.1 s.2.2 s.1.2.2 (s.1.2.2.map fun r ↦ (r.1, r.1)) o)
        encS (encList encQBFeFregeEntry) := by
      have hQ := (fst encR encDag).fst'; have hP' := hP.comp hQ; have hO' := hO.comp hQ
      have hIt' := hItem.comp hQ; have hD1 := (fst encR encDag).snd'; have hD3 := snd encR encDag
      have hPairs := polyTime_map hD1.snd'
        ((snd encS encNodeEntry).fst'.prod (snd encS encNodeEntry).fst')
      exact (polyTime_chunkStratCopy.comp
        ((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod hD3.fst').prod hD1.fst').prod hD3.snd').prod hD1.snd').prod
          hPairs).prod hO')).of_enc_eq fun _ ↦ by dsimp only [Function.comp_apply]
    have hDag2 : ComputableInPolyTime
        (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          let s := t.1; let q := s.1.1; let p := q.1.1.1; let o := q.1.1.2; let item := q.2
          if MergeMap.isIsoB (.dag s.1.2.1 s.1.2.2) (.dag t.2.1 t.2.2) then
            chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              s.2.1 s.1.2.1 s.2.2 s.1.2.2
              (if s.1.2.1 ≤ t.2.1 then s.1.2.2.map fun r ↦ (r.1, r.1)
                else isoPairsSortedSwap s.1.2.1 t.2.1 s.1.2.2 t.2.2) o
          else
            chunkStratBranch p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              p.1.1.1.2 s.1.2.1 t.2.1 s.1.2.1 false p.1.1.2 s.2.2 s.1.2.2 o)
        encT (encList encQBFeFregeEntry) := by
      have hS := fst encS encDag; have hQ := hS.fst'.fst'; have hP' := hP.comp hQ
      have hO' := hO.comp hQ; have hIt' := hItem.comp hQ; have hD1 := hS.fst'.snd'
      have hD3 := hS.snd'; have hD2 := snd encS encDag
      have hM1enc : ComputableInPolyTime (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          MergeMap.dag t.1.1.2.1 t.1.1.2.2) encT encMergeMap :=
        ((optionSome encDag).comp hD1).of_enc_eq fun _ ↦ rfl
      have hM2enc : ComputableInPolyTime (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          MergeMap.dag t.2.1 t.2.2) encT encMergeMap :=
        ((optionSome encDag).comp hD2).of_enc_eq fun _ ↦ rfl
      have hIso := computableInPolyTime_isIsoB.comp (hM1enc.prod hM2enc)
      have hPairsSw := polyTime_isoPairsSortedSwap.comp (hD1.prod hD2)
      have hCopySw := polyTime_chunkStratCopy.comp
        ((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod hD3.fst').prod hD1.fst').prod hD3.snd').prod hD1.snd').prod
          hPairsSw).prod hO')
      have hBr := polyTime_chunkStratBranch.comp
        (((((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod
          hP'.fst'.fst'.fst'.snd').prod hD1.fst').prod hD2.fst').prod hD1.fst').prod
          (const false)).prod hP'.fst'.fst'.snd').prod hD3.snd').prod hD1.snd').prod hO')
      exact (hIso.ite' ((binary_le.comp (hD1.fst'.prod hD2.fst')).ite' (hCopy.comp hS) hCopySw)
        hBr).of_enc_eq fun t ↦ by
          dsimp only [Function.comp_apply]
          by_cases h1 : MergeMap.isIsoB (.dag t.1.1.2.1 t.1.1.2.2) (.dag t.2.1 t.2.2) = true <;>
            by_cases h2 : t.1.1.2.1 ≤ t.2.1 <;> simp [h1, h2]
    have hChunk := polyTime_optionElim hOpt2 hCopy hDag2
    have hPairOut := polyTime_chunkWithEndIdx hChunk (hO.comp (fst encR encDag).fst')
    exact (polyTime_optionElim hOpt1 (const ([], none))
      (polyTime_optionElim hOpt3 (const ([], none)) hPairOut)).of_enc_eq fun q ↦ by
        dsimp only [stepFn, Function.comp_apply]
        cases q.2.1.2 with
        | trivial => rfl
        | dag r₁ ns₁ =>
          cases (q.1.1.1.2.1.2.getD q.2.2 (0, .trivial)).2 with
          | trivial => rfl
          | dag r₃ ns₃ =>
            cases (q.1.1.1.2.1.1.getD q.2.2 (0, .trivial)).2 <;> rfl
  refine (computableInPolyTime_foldl_chunkOpt (f := stepFn)
    ((zipIdx (encPair encNat encMergeMap)).comp (fst _ _).snd')
    (const []) (snd _ _).snd' hstep ?_).of_enc_eq fun p ↦ by
      congr 1
      refine foldl_congr_step _ _ fun st item ↦ ?_
      dsimp only [stepFn]
      cases item.1.2 with
      | trivial => simp only [List.append_nil]
      | dag r₁ ns₁ =>
        cases (p.2.1.2.getD item.2 (0, .trivial)).2 with
        | trivial => simp only [List.append_nil]
        | dag r₃ ns₃ =>
          cases (p.2.1.1.getD item.2 (0, .trivial)).2 <;> rfl
  refine ⟨fun p ↦ dagEquivStepLenBound * (encIn p).length + 90 * (encIn p).length +
      (stratCopyConst + stratBranchConst),
    (((PolyBounded.const dagEquivStepLenBound).mul PolyBounded.self).add
      ((PolyBounded.const 90).mul PolyBounded.self)).add
      (.const (stratCopyConst + stratBranchConst)),
    fun p o idxs item hmem ↦ ?_⟩
  dsimp only [stepFn]
  have hΓ : p.1.1.1.1.1.1.1.1.1.2.length ≤ (encIn p).length := by
    have h1 := length_le_encList_sys encFormula p.1.1.1.1.1.1.1.1.1.2
    have h2 : (encList encFormula p.1.1.1.1.1.1.1.1.1.2).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  have hSrcM : item.1 ∈ p.1.2 := by
    dsimp only [Function.comp_apply] at hmem
    rcases item with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hmem
    rw [hx]; exact List.getElem_mem (by omega)
  cases hM1 : item.1.2 with
  | trivial => simp
  | dag r₁ ns₁ =>
    have hns1 : ns₁.length ≤ (encIn p).length := by
      have h1 := length_encMergeMap_dag_ns r₁ ns₁
      have h2 : (encMergeMap (.dag r₁ ns₁)).length ≤
        (encPair encNat encMergeMap item.1).length := by
        rw [← hM1]; simp only [length_encPair]; omega
      have h3 := length_mem_le_encList_sys (encPair encNat encMergeMap) hSrcM
      have h4 : (encList (encPair encNat encMergeMap) p.1.2).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      omega
    cases hM3 : (p.2.1.2.getD item.2 (0, .trivial)).2 with
    | trivial => simp
    | dag r₃ ns₃ =>
      cases hM2 : (p.2.1.1.getD item.2 (0, .trivial)).2 with
      | trivial =>
        have hlen := length_chunkStratCopy_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
          item.2 item.1.1 r₃ r₁ ns₃ ns₁ (ns₁.map fun r ↦ (r.1, r.1)) o
        simp only [List.length_map] at hlen
        exact ⟨by dsimp only; nlinarith, fun idx hidx ↦ Or.inl (by
          dsimp only at hidx ⊢; simp only [Option.some.injEq] at hidx; omega)⟩
      | dag r₂ ns₂ =>
        by_cases hiso : MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true
        · simp only [hiso, ↓reduceIte]
          have hns2 : ns₂.length ≤ (encIn p).length := by
            by_cases hlt : item.2 < p.2.1.1.length
            · rw [List.getD_eq_getElem _ _ hlt] at hM2
              have h1 := length_encMergeMap_dag_ns r₂ ns₂
              have h2 : (encMergeMap (.dag r₂ ns₂)).length ≤
                  (encPair encNat encMergeMap p.2.1.1[item.2]).length := by
                rw [← hM2]; simp only [length_encPair]; omega
              have h3 := length_mem_le_encList_sys (encPair encNat encMergeMap)
                (List.getElem_mem hlt)
              have h4 : (encList (encPair encNat encMergeMap) p.2.1.1).length ≤
                  (encIn p).length := by simp only [encIn, length_encPair]; omega
              omega
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hM2; cases hM2
          have hlen := length_chunkStratCopy_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            item.2 item.1.1 r₃ r₁ ns₃ ns₁
            (if r₁ ≤ r₂ then ns₁.map fun r ↦ (r.1, r.1) else isoPairsSortedSwap r₁ r₂ ns₁ ns₂) o
          split_ifs at hlen ⊢ with hle
          · simp only [List.length_map] at hlen
            exact ⟨by nlinarith, fun idx hidx ↦
              Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
          · have hpLen := length_isoPairsSortedSwap_le r₁ r₂ ns₁ ns₂
            exact ⟨by nlinarith, fun idx hidx ↦
              Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
        · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
          have hlen := length_chunkStratBranch_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            item.2 item.1.1 p.1.1.1.2 r₁ r₂ r₁ false p.1.1.2 ns₃ ns₁ o
          exact ⟨by nlinarith,
            fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩

/-- Polynomial-time computability of `chunkResStrat2`. -/
theorem polyTime_chunkResStrat2 :
    ComputableInPolyTime
      (fun p : (((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) × ℕ) ×
          ℕ) × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ×
          (List (ℕ × MergeMap) × List (ℕ × MergeMap)) × ℕ ↦
        chunkResStrat2 p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
        (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat) encNat)
        encNat) encNat) (encList (encPair encNat encMergeMap)))
        (encPair (encPair (encList (encPair encNat encMergeMap))
          (encList (encPair encNat encMergeMap))) encNat))
      (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encIn := encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair
    (encPair (encList encQBFeFregeEntry) (encList encFormula)) encNat) encNat) encNat) encNat)
    encNat) encNat) encNat) (encList (encPair encNat encMergeMap)))
    (encPair (encPair (encList (encPair encNat encMergeMap))
      (encList (encPair encNat encMergeMap))) encNat)
  let stepFn := fun (p : (((((((((List (Formula ℕ × QBFeFregeStep) × List (Formula ℕ)) × ℕ) × ℕ) ×
      ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × List (ℕ × MergeMap)) ×
      (List (ℕ × MergeMap) × List (ℕ × MergeMap)) × ℕ) (o : ℕ) (_ : List ℕ)
      (item : (ℕ × MergeMap) × ℕ) ↦
    match item.1.2 with
    | .trivial => ([], none)
    | .dag r₂ ns₂ =>
      let M₁ := (p.1.2.getD item.2 (0, .trivial)).2
      let M₃ := (p.2.1.2.getD item.2 (0, .trivial)).2
      match M₃ with
      | .trivial => ([], none)
      | .dag r₃ ns₃ =>
        let c := match M₁ with
          | .trivial =>
            chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              r₃ r₂ ns₃ ns₂ (ns₂.map fun (r : ℕ × MergeNode) ↦ (r.1, r.1)) o
          | .dag r₁ ns₁ =>
            if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
                p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
                r₃ r₂ ns₃ ns₂
                (if r₁ ≤ r₂ then isoPairsSorted r₁ r₂ ns₁ ns₂
                  else ns₂.map fun (r : ℕ × MergeNode) ↦ (r.1, r.1)) o
            else
              chunkStratBranch p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
                p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
                p.1.1.1.2 r₁ r₂ r₂ true p.1.1.2 ns₃ ns₂ o
        (c, some (o + c.length - 1))
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × ((ℕ × MergeMap) × ℕ) ↦ stepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encStratFoldQ encIn) (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    let encQ1 := encPair (encPair encIn encNat) (encList encNat)
    let encQ2 := encPair (encPair encNat encMergeMap) encUnary
    let encQ := encPair encQ1 encQ2; let encDag := encPair encNat encNodeTable
    let encR := encPair encQ encDag; let encS := encPair encR encDag
    let encT := encPair encS encDag
    have hP := (fst encQ1 encQ2).fst'.fst'
    have hO := (fst encQ1 encQ2).fst'.snd'
    have hItem := snd encQ1 encQ2
    have hOpt2 : ComputableInPolyTime (fun q : (_ × ((ℕ × MergeMap) × ℕ)) ↦ q.2.1.2.toOpt)
        encQ encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hItem.fst'.snd'
    have hM3 := (listGetDWithInput (hP.snd'.fst'.snd'.comp (fst encQ encDag))
      (hItem.snd'.comp (fst encQ encDag)) (0, .trivial)).snd'
    have hOpt3 : ComputableInPolyTime (fun r : (_ × (ℕ × List (ℕ × MergeNode))) ↦
        ((r.1.1.1.1.2.1.2.getD r.1.2.2 (0, .trivial)).2).toOpt) encR encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hM3
    have hM1 := (listGetDWithInput (hP.fst'.snd'.comp ((fst encQ encDag).comp (fst encR encDag)))
      (hItem.snd'.comp ((fst encQ encDag).comp (fst encR encDag))) (0, .trivial)).snd'
    have hOpt1 : ComputableInPolyTime (fun s : ((_ × _) × _) ↦
        ((s.1.1.1.1.1.1.2.getD s.1.1.2.2 (0, .trivial)).2).toOpt) encS encMergeMapOpt :=
      ((id' (encIn := encMergeMap)).of_enc_eq (encD := encMergeMapOpt)
        fun _ ↦ rfl).comp hM1
    have hCopyTriv : ComputableInPolyTime
        (fun s : ((_ × (ℕ × List (ℕ × MergeNode))) × (ℕ × List (ℕ × MergeNode))) ↦
          let q := s.1.1; let p := q.1.1.1; let o := q.1.1.2; let item := q.2
          chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
            s.2.1 s.1.2.1 s.2.2 s.1.2.2 (s.1.2.2.map fun r ↦ (r.1, r.1)) o)
        encS (encList encQBFeFregeEntry) := by
      have hQ := (fst encR encDag).fst'; have hP' := hP.comp hQ; have hO' := hO.comp hQ
      have hIt' := hItem.comp hQ; have hD2 := (fst encR encDag).snd'; have hD3 := snd encR encDag
      have hPairs := polyTime_map hD2.snd'
        ((snd encS encNodeEntry).fst'.prod (snd encS encNodeEntry).fst')
      exact (polyTime_chunkStratCopy.comp
        ((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod hD3.fst').prod hD2.fst').prod hD3.snd').prod hD2.snd').prod
          hPairs).prod hO')).of_enc_eq fun _ ↦ by dsimp only [Function.comp_apply]
    have hDag1 : ComputableInPolyTime
        (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          let s := t.1; let q := s.1.1; let p := q.1.1.1; let o := q.1.1.2; let item := q.2
          if MergeMap.isIsoB (.dag t.2.1 t.2.2) (.dag s.1.2.1 s.1.2.2) then
            chunkStratCopy p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              s.2.1 s.1.2.1 s.2.2 s.1.2.2
              (if t.2.1 ≤ s.1.2.1 then isoPairsSorted t.2.1 s.1.2.1 t.2.2 s.1.2.2
                else s.1.2.2.map fun r ↦ (r.1, r.1)) o
          else
            chunkStratBranch p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.1.2
              p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2 item.2 item.1.1
              p.1.1.1.2 t.2.1 s.1.2.1 s.1.2.1 true p.1.1.2 s.2.2 s.1.2.2 o)
        encT (encList encQBFeFregeEntry) := by
      have hS := fst encS encDag; have hQ := hS.fst'.fst'; have hP' := hP.comp hQ
      have hO' := hO.comp hQ; have hIt' := hItem.comp hQ; have hD2 := hS.fst'.snd'
      have hD3 := hS.snd'; have hD1 := snd encS encDag
      have hM1enc : ComputableInPolyTime (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          MergeMap.dag t.2.1 t.2.2) encT encMergeMap :=
        ((optionSome encDag).comp hD1).of_enc_eq fun _ ↦ rfl
      have hM2enc : ComputableInPolyTime (fun t : (((_ × _) × _) × (ℕ × List (ℕ × MergeNode))) ↦
          MergeMap.dag t.1.1.2.1 t.1.1.2.2) encT encMergeMap :=
        ((optionSome encDag).comp hD2).of_enc_eq fun _ ↦ rfl
      have hIso := computableInPolyTime_isIsoB.comp (hM1enc.prod hM2enc)
      have hPairs := polyTime_isoPairsSorted.comp (hD1.prod hD2)
      have hCopyIso := polyTime_chunkStratCopy.comp
        ((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod hD3.fst').prod hD2.fst').prod hD3.snd').prod hD2.snd').prod
          hPairs).prod hO')
      have hBr := polyTime_chunkStratBranch.comp
        (((((((((((((((((hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.fst'.snd').prod
          hP'.fst'.fst'.fst'.fst'.snd').prod
          (unary_to_binary.comp hIt'.snd')).prod
          hIt'.fst'.fst').prod
          hP'.fst'.fst'.fst'.snd').prod hD1.fst').prod hD2.fst').prod hD2.fst').prod
          (const true)).prod hP'.fst'.fst'.snd').prod hD3.snd').prod hD2.snd').prod hO')
      exact (hIso.ite' ((binary_le.comp (hD1.fst'.prod hD2.fst')).ite' hCopyIso
        (hCopyTriv.comp hS)) hBr).of_enc_eq fun t ↦ by
          dsimp only [Function.comp_apply]
          by_cases h1 : MergeMap.isIsoB (.dag t.2.1 t.2.2) (.dag t.1.1.2.1 t.1.1.2.2) = true <;>
            by_cases h2 : t.2.1 ≤ t.1.1.2.1 <;> simp [h1, h2]
    have hChunk := polyTime_optionElim hOpt1 hCopyTriv hDag1
    have hPairOut := polyTime_chunkWithEndIdx hChunk (hO.comp (fst encR encDag).fst')
    exact (polyTime_optionElim hOpt2 (const ([], none))
      (polyTime_optionElim hOpt3 (const ([], none)) hPairOut)).of_enc_eq fun q ↦ by
        dsimp only [stepFn, Function.comp_apply]
        cases q.2.1.2 with
        | trivial => rfl
        | dag r₂ ns₂ =>
          cases (q.1.1.1.2.1.2.getD q.2.2 (0, .trivial)).2 with
          | trivial => rfl
          | dag r₃ ns₃ =>
            cases (q.1.1.1.1.2.getD q.2.2 (0, .trivial)).2 <;> rfl
  refine (computableInPolyTime_foldl_chunkOpt (f := stepFn)
    ((zipIdx (encPair encNat encMergeMap)).comp (snd _ _).fst'.fst')
    (const []) (snd _ _).snd' hstep ?_).of_enc_eq fun p ↦ by
      congr 1
      refine foldl_congr_step _ _ fun st item ↦ ?_
      dsimp only [stepFn]
      cases item.1.2 with
      | trivial => simp only [List.append_nil]
      | dag r₂ ns₂ =>
        cases (p.2.1.2.getD item.2 (0, .trivial)).2 with
        | trivial => simp only [List.append_nil]
        | dag r₃ ns₃ =>
          cases (p.1.2.getD item.2 (0, .trivial)).2 <;> rfl
  refine ⟨fun p ↦ dagEquivStepLenBound * (encIn p).length + 90 * (encIn p).length +
      (stratCopyConst + stratBranchConst),
    (((PolyBounded.const dagEquivStepLenBound).mul PolyBounded.self).add
      ((PolyBounded.const 90).mul PolyBounded.self)).add
      (.const (stratCopyConst + stratBranchConst)),
    fun p o idxs item hmem ↦ ?_⟩
  dsimp only [stepFn]
  have hΓ : p.1.1.1.1.1.1.1.1.1.2.length ≤ (encIn p).length := by
    have h1 := length_le_encList_sys encFormula p.1.1.1.1.1.1.1.1.1.2
    have h2 : (encList encFormula p.1.1.1.1.1.1.1.1.1.2).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  have hSrcM : item.1 ∈ p.2.1.1 := by
    dsimp only [Function.comp_apply] at hmem
    rcases item with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hmem
    rw [hx]; exact List.getElem_mem (by omega)
  cases hM2 : item.1.2 with
  | trivial => simp
  | dag r₂ ns₂ =>
    have hns2 : ns₂.length ≤ (encIn p).length := by
      have h1 := length_encMergeMap_dag_ns r₂ ns₂
      have h2 : (encMergeMap (.dag r₂ ns₂)).length ≤
        (encPair encNat encMergeMap item.1).length := by
        rw [← hM2]; simp only [length_encPair]; omega
      have h3 := length_mem_le_encList_sys (encPair encNat encMergeMap) hSrcM
      have h4 : (encList (encPair encNat encMergeMap) p.2.1.1).length ≤ (encIn p).length := by
        simp only [encIn, length_encPair]; omega
      omega
    cases hM3 : (p.2.1.2.getD item.2 (0, .trivial)).2 with
    | trivial => simp
    | dag r₃ ns₃ =>
      cases hM1 : (p.1.2.getD item.2 (0, .trivial)).2 with
      | trivial =>
        have hlen := length_chunkStratCopy_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
          p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
          item.2 item.1.1 r₃ r₂ ns₃ ns₂ (ns₂.map fun r ↦ (r.1, r.1)) o
        simp only [List.length_map] at hlen
        exact ⟨by dsimp only; nlinarith, fun idx hidx ↦ Or.inl (by
          dsimp only at hidx ⊢; simp only [Option.some.injEq] at hidx; omega)⟩
      | dag r₁ ns₁ =>
        have hns1 : ns₁.length ≤ (encIn p).length := by
          by_cases hlt : item.2 < p.1.2.length
          · rw [List.getD_eq_getElem _ _ hlt] at hM1
            have h1 := length_encMergeMap_dag_ns r₁ ns₁
            have h2 : (encMergeMap (.dag r₁ ns₁)).length ≤
                (encPair encNat encMergeMap p.1.2[item.2]).length := by
              rw [← hM1]; simp only [length_encPair]; omega
            have h3 := length_mem_le_encList_sys (encPair encNat encMergeMap)
              (List.getElem_mem hlt)
            have h4 : (encList (encPair encNat encMergeMap) p.1.2).length ≤ (encIn p).length := by
              simp only [encIn, length_encPair]; omega
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hM1; cases hM1
        by_cases hiso : MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true
        · simp only [hiso, ↓reduceIte]
          have hlen := length_chunkStratCopy_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            item.2 item.1.1 r₃ r₂ ns₃ ns₂
            (if r₁ ≤ r₂ then isoPairsSorted r₁ r₂ ns₁ ns₂ else ns₂.map fun r ↦ (r.1, r.1)) o
          split_ifs at hlen ⊢ with hle
          · have hpLen := length_isoPairsSorted_le r₁ r₂ ns₁ ns₂
            exact ⟨by nlinarith, fun idx hidx ↦
              Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
          · simp only [List.length_map] at hlen
            exact ⟨by nlinarith, fun idx hidx ↦
              Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
        · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
          have hlen := length_chunkStratBranch_le p.1.1.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.1.1.1.2
            p.1.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.1.2 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2
            item.2 item.1.1 p.1.1.1.2 r₁ r₂ r₂ true p.1.1.2 ns₃ ns₂ o
          exact ⟨by nlinarith,
            fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩

private theorem length_foldl_zipIdx_chunkOpt_le {α : Type} (l : List α) (off B : ℕ)
    (stepF : ℕ → List ℕ → α × ℕ → List (Formula ℕ × QBFeFregeStep) × Option ℕ)
    (hB : ∀ o idxs p, p ∈ l.zipIdx → (stepF o idxs p).1.length ≤ B) :
    (l.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
      let r := stepF (off + st.1.length) st.2 p
      (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx]))
      ([], [])).1.length ≤ l.length * B :=
  (length_foldl_chunkOpt_le l.zipIdx [] off B stepF hB).trans
    (by simp only [List.length_nil, Nat.zero_add, List.length_zipIdx]; exact le_rfl)

/-- Line-count upper bound for `chunkAllClauseAnts`. -/
theorem length_chunkAllClauseAnts_le (Γ : List (Formula ℕ)) (Csrc : Clause ℕ)
    (pivOpt : Option (ℕ × ℕ)) (off : ℕ) :
    (chunkAllClauseAnts Γ Csrc pivOpt off).1.length ≤ Csrc.length * (5 + 8 * Γ.length) := by
  cases pivOpt with
  | none =>
    exact (length_foldl_chunkOpt_le (Csrc.eraseDupsBy (· == ·)) [] off
      (5 + 8 * Γ.length) (fun o _ l ↦
        let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o; (c, some (o + c.length - 1)))
      (fun o _ l _ ↦ length_chunkImpsMem_le Γ _ o)).trans
      (by simp only [List.length_nil, Nat.zero_add]
          exact Nat.mul_le_mul_right _ (length_eraseDupsBy_le _ Csrc))
  | some p =>
    rcases p with ⟨piv, iPiv⟩
    have hEq : chunkAllClauseAnts Γ Csrc (some (piv, iPiv)) off =
        (Csrc.eraseDupsBy (· == ·)).foldl
          (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) (l : Literal ℕ) ↦
            let r := (if l == (piv, false) then ([], some iPiv)
              else let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) (off + st.1.length)
                   (c, some (off + st.1.length + c.length - 1)))
            (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])) ([], []) := by
      refine foldl_congr_step _ _ fun st (l : Literal ℕ) ↦ ?_
      by_cases h : (l == (piv, false)) = true <;> simp [h]
    rw [hEq]
    exact (length_foldl_chunkOpt_le (Csrc.eraseDupsBy (· == ·)) [] off (5 + 8 * Γ.length)
      (fun o _ (l : Literal ℕ) ↦ if l == (piv, false) then ([], some iPiv)
        else let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o; (c, some (o + c.length - 1)))
      (fun o _ (l : Literal ℕ) _ ↦ by
        by_cases h : (l == (piv, false)) = true
        · simp [h]
        · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact length_chunkImpsMem_le Γ _ o)).trans
      (by simp only [List.length_nil, Nat.zero_add]
          exact Nat.mul_le_mul_right _ (length_eraseDupsBy_le _ Csrc))

private theorem length_foldl_zipIdx_chunkOpt_congr_le {α : Type} (xs : List α) (off B : ℕ)
    (g : List (Formula ℕ × QBFeFregeStep) × List ℕ → α × ℕ →
      List (Formula ℕ × QBFeFregeStep) × List ℕ)
    (stepF : ℕ → List ℕ → α × ℕ → List (Formula ℕ × QBFeFregeStep) × Option ℕ)
    (hcongr : ∀ st p, g st p =
      let r := stepF (off + st.1.length) st.2 p
      (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx]))
    (hstep : ∀ o idxs p, p ∈ xs.zipIdx → (stepF o idxs p).1.length ≤ B) :
    (xs.zipIdx.foldl g ([], [])).1.length ≤ xs.length * B := by
  rw [foldl_congr_step xs.zipIdx ([], []) hcongr]
  exact length_foldl_zipIdx_chunkOpt_le xs off B stepF hstep

/-- Line-count upper bound for `chunkAllStratCopy`. -/
theorem length_chunkAllStratCopy_le (ls0 : List (Formula ℕ × QBFeFregeStep))
    (Γ : List (Formula ℕ)) (base uLen idStride i i₁ : ℕ)
    (mapsCur mapsSrc : List (ℕ × MergeMap)) (off N : ℕ)
    (hNs : ∀ p ∈ mapsSrc, ∀ r ns, p.2 = .dag r ns → ns.length ≤ N) :
    (chunkAllStratCopy ls0 Γ base uLen idStride i i₁ mapsCur mapsSrc off).1.length ≤
      mapsSrc.length * (dagEquivStepLenBound * N + 32 * Γ.length + stratCopyConst) := by
  let stepF : ℕ → List ℕ → (ℕ × MergeMap) × ℕ →
      List (Formula ℕ × QBFeFregeStep) × Option ℕ := fun o _ p ↦
    match p.1.2 with
    | .trivial => ([], none)
    | .dag rSrc nsSrc =>
      match (mapsCur.getD p.2 (0, .trivial)).2 with
      | .trivial => ([], none)
      | .dag rCur nsCur =>
        let c := chunkStratCopy ls0 Γ base uLen idStride i i₁ p.2 p.1.1 rCur rSrc nsCur nsSrc
          (nsSrc.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
        (c, some (o + c.length - 1))
  refine length_foldl_zipIdx_chunkOpt_congr_le mapsSrc off
    (dagEquivStepLenBound * N + 32 * Γ.length + stratCopyConst) _ stepF (fun st p ↦ ?_)
    (fun o _ p hp ↦ ?_)
  · dsimp only [stepF]
    cases p.1.2 with
    | trivial => simp
    | dag _ _ =>
      cases (mapsCur.getD p.2 (0, .trivial)).2 with
      | trivial => simp
      | dag _ _ => rfl
  · dsimp only [stepF]
    cases hM : p.1.2 with
    | trivial => simp
    | dag rSrc nsSrc =>
      cases (mapsCur.getD p.2 (0, .trivial)).2 with
      | trivial => simp
      | dag rCur nsCur =>
        dsimp only
        have hns := hNs p.1
          (by rcases p with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hp
              rw [hx]; exact List.getElem_mem (by omega))
          rSrc nsSrc hM
        have hlen := length_chunkStratCopy_le ls0 Γ base uLen idStride i i₁ p.2 p.1.1 rCur rSrc
          nsCur nsSrc (nsSrc.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
        simp only [List.length_map] at hlen
        have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns
        rw [Nat.mul_comm dagEquivStepLenBound N]; omega

/-- Line-count upper bound for `chunkResStrat1`. -/
theorem length_chunkResStrat1_le (ls0 : List (Formula ℕ × QBFeFregeStep))
    (Γ₁ : List (Formula ℕ)) (base uLen idStride i i₁ piv iCond : ℕ)
    (maps₁ maps₂ maps₃ : List (ℕ × MergeMap)) (off N : ℕ)
    (hNs1 : ∀ p ∈ maps₁, ∀ r ns, p.2 = .dag r ns → ns.length ≤ N)
    (hNs2 : ∀ p ∈ maps₂, ∀ r ns, p.2 = .dag r ns → ns.length ≤ N) :
    (chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iCond maps₁ maps₂ maps₃ off).1.length ≤
      maps₁.length *
        (dagEquivStepLenBound * N + 90 * Γ₁.length + (stratCopyConst + stratBranchConst)) := by
  let stepF : ℕ → List ℕ → (ℕ × MergeMap) × ℕ →
      List (Formula ℕ × QBFeFregeStep) × Option ℕ := fun o _ p ↦
    match p.1.2 with
    | .trivial => ([], none)
    | .dag r₁ ns₁ =>
      match (maps₃.getD p.2 (0, .trivial)).2 with
      | .trivial => ([], none)
      | .dag r₃ ns₃ =>
        let c := match (maps₂.getD p.2 (0, .trivial)).2 with
          | .trivial => chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
              (ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
          | .dag r₂ ns₂ => if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁ ns₃ ns₁
                (if r₁ ≤ r₂ then ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)
                  else isoPairsSortedSwap r₁ r₂ ns₁ ns₂) o
            else chunkStratBranch ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 piv r₁ r₂ r₁ false
              iCond ns₃ ns₁ o
        (c, some (o + c.length - 1))
  have hEq : chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv iCond maps₁ maps₂ maps₃ off =
      maps₁.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
        let r := stepF (off + st.1.length) st.2 p
        (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])) ([], []) := by
    refine foldl_congr_step _ _ fun st p ↦ ?_
    dsimp only [stepF]
    cases p.1.2 with
    | trivial => simp
    | dag _ _ =>
      cases (maps₃.getD p.2 (0, .trivial)).2 with
      | trivial => simp
      | dag _ _ => rfl
  rw [hEq]
  refine length_foldl_zipIdx_chunkOpt_le maps₁ off
    (dagEquivStepLenBound * N + 90 * Γ₁.length + (stratCopyConst + stratBranchConst))
    stepF fun o _ p hp ↦ ?_
  dsimp only [stepF]
  cases hM1 : p.1.2 with
  | trivial => simp
  | dag r₁ ns₁ =>
    have hns1 := hNs1 p.1
      (by rcases p with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hp
          rw [hx]; exact List.getElem_mem (by omega)) r₁ ns₁ hM1
    cases (maps₃.getD p.2 (0, .trivial)).2 with
    | trivial => simp
    | dag r₃ ns₃ =>
      cases hM2 : (maps₂.getD p.2 (0, .trivial)).2 with
      | trivial =>
        dsimp only
        have hlen := length_chunkStratCopy_le ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁
          ns₃ ns₁ (ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
        simp only [List.length_map] at hlen
        have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns1
        rw [Nat.mul_comm dagEquivStepLenBound N]; omega
      | dag r₂ ns₂ =>
        dsimp only
        by_cases hiso : MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true
        · simp only [hiso, ↓reduceIte]
          have hns2 : ns₂.length ≤ N := by
            by_cases hp2 : p.2 < maps₂.length
            · exact hNs2 _ (by rw [List.getD_eq_getElem _ _ hp2]; exact List.getElem_mem hp2)
                r₂ ns₂ hM2
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hp2)] at hM2; cases hM2
          by_cases hle : r₁ ≤ r₂
          · simp only [hle, ↓reduceIte]
            have hlen := length_chunkStratCopy_le ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁
              ns₃ ns₁ (ns₁.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
            simp only [List.length_map] at hlen
            have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns1
            rw [Nat.mul_comm dagEquivStepLenBound N]; omega
          · simp only [hle, ↓reduceIte]
            have hlen := length_chunkStratCopy_le ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 r₃ r₁
              ns₃ ns₁ (isoPairsSortedSwap r₁ r₂ ns₁ ns₂) o
            have hpLen := length_isoPairsSortedSwap_le r₁ r₂ ns₁ ns₂
            have hm := Nat.mul_le_mul_right dagEquivStepLenBound (hpLen.trans hns2)
            rw [Nat.mul_comm dagEquivStepLenBound N]; omega
        · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
          have hlen := length_chunkStratBranch_le ls0 Γ₁ base uLen idStride i i₁ p.2 p.1.1 piv
            r₁ r₂ r₁ false iCond ns₃ ns₁ o
          have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns1
          rw [Nat.mul_comm dagEquivStepLenBound N]; omega

/-- Line-count upper bound for `chunkResStrat2`. -/
theorem length_chunkResStrat2_le (ls0 : List (Formula ℕ × QBFeFregeStep))
    (Γ : List (Formula ℕ)) (base uLen idStride i i₂ piv iCond : ℕ)
    (maps₁ maps₂ maps₃ : List (ℕ × MergeMap)) (off N : ℕ)
    (hNs1 : ∀ p ∈ maps₁, ∀ r ns, p.2 = .dag r ns → ns.length ≤ N)
    (hNs2 : ∀ p ∈ maps₂, ∀ r ns, p.2 = .dag r ns → ns.length ≤ N) :
    (chunkResStrat2 ls0 Γ base uLen idStride i i₂ piv iCond maps₁ maps₂ maps₃ off).1.length ≤
      maps₂.length *
        (dagEquivStepLenBound * N + 90 * Γ.length + (stratCopyConst + stratBranchConst)) := by
  let stepF : ℕ → List ℕ → (ℕ × MergeMap) × ℕ →
      List (Formula ℕ × QBFeFregeStep) × Option ℕ := fun o _ p ↦
    match p.1.2 with
    | .trivial => ([], none)
    | .dag r₂ ns₂ =>
      match (maps₃.getD p.2 (0, .trivial)).2 with
      | .trivial => ([], none)
      | .dag r₃ ns₃ =>
        let c := match (maps₁.getD p.2 (0, .trivial)).2 with
          | .trivial => chunkStratCopy ls0 Γ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
              (ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
          | .dag r₁ ns₁ => if MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) then
              chunkStratCopy ls0 Γ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂ ns₃ ns₂
                (if r₁ ≤ r₂ then isoPairsSorted r₁ r₂ ns₁ ns₂
                  else ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
            else chunkStratBranch ls0 Γ base uLen idStride i i₂ p.2 p.1.1 piv r₁ r₂ r₂ true
              iCond ns₃ ns₂ o
        (c, some (o + c.length - 1))
  have hEq : chunkResStrat2 ls0 Γ base uLen idStride i i₂ piv iCond maps₁ maps₂ maps₃ off =
      maps₂.zipIdx.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) p ↦
        let r := stepF (off + st.1.length) st.2 p
        (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])) ([], []) := by
    refine foldl_congr_step _ _ fun st p ↦ ?_
    dsimp only [stepF]
    cases p.1.2 with
    | trivial => simp
    | dag _ _ =>
      cases (maps₃.getD p.2 (0, .trivial)).2 with
      | trivial => simp
      | dag _ _ => rfl
  rw [hEq]
  refine length_foldl_zipIdx_chunkOpt_le maps₂ off
    (dagEquivStepLenBound * N + 90 * Γ.length + (stratCopyConst + stratBranchConst))
    stepF fun o _ p hp ↦ ?_
  dsimp only [stepF]
  cases hM2 : p.1.2 with
  | trivial => simp
  | dag r₂ ns₂ =>
    have hns2 := hNs2 p.1
      (by rcases p with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hp
          rw [hx]; exact List.getElem_mem (by omega)) r₂ ns₂ hM2
    cases (maps₃.getD p.2 (0, .trivial)).2 with
    | trivial => simp
    | dag r₃ ns₃ =>
      cases hM1 : (maps₁.getD p.2 (0, .trivial)).2 with
      | trivial =>
        dsimp only
        have hlen := length_chunkStratCopy_le ls0 Γ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂
          ns₃ ns₂ (ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
        simp only [List.length_map] at hlen
        have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns2
        rw [Nat.mul_comm dagEquivStepLenBound N]; omega
      | dag r₁ ns₁ =>
        dsimp only
        by_cases hiso : MergeMap.isIsoB (.dag r₁ ns₁) (.dag r₂ ns₂) = true
        · simp only [hiso, ↓reduceIte]
          have hns1 : ns₁.length ≤ N := by
            by_cases hp2 : p.2 < maps₁.length
            · exact hNs1 _ (by rw [List.getD_eq_getElem _ _ hp2]; exact List.getElem_mem hp2)
                r₁ ns₁ hM1
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hp2)] at hM1; cases hM1
          by_cases hle : r₁ ≤ r₂
          · simp only [hle, ↓reduceIte]
            have hlen := length_chunkStratCopy_le ls0 Γ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂
              ns₃ ns₂ (isoPairsSorted r₁ r₂ ns₁ ns₂) o
            have hpLen := length_isoPairsSorted_le r₁ r₂ ns₁ ns₂
            have hm := Nat.mul_le_mul_right dagEquivStepLenBound (hpLen.trans hns1)
            rw [Nat.mul_comm dagEquivStepLenBound N]; omega
          · simp only [hle, ↓reduceIte]
            have hlen := length_chunkStratCopy_le ls0 Γ base uLen idStride i i₂ p.2 p.1.1 r₃ r₂
              ns₃ ns₂ (ns₂.map fun (q : ℕ × MergeNode) ↦ (q.1, q.1)) o
            simp only [List.length_map] at hlen
            have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns2
            rw [Nat.mul_comm dagEquivStepLenBound N]; omega
        · simp only [hiso, Bool.false_eq_true, ↓reduceIte]
          have hlen := length_chunkStratBranch_le ls0 Γ base uLen idStride i i₂ p.2 p.1.1 piv
            r₁ r₂ r₂ true iCond ns₃ ns₂ o
          have hm := Nat.mul_le_mul_right dagEquivStepLenBound hns2
          rw [Nat.mul_comm dagEquivStepLenBound N]; omega

end PrenexQBF
end PaperLib
