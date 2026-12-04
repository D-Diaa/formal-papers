module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationPolyTime
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.ExtendedFrege.PhasePolyTime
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
import Mathlib.Tactic.Ring

/-!
# Cook–Reckhow `QBF-eFrege` Proof System and Merge Resolution P-Simulations

This module completes the polynomial-time proof of the Chew–Slivovsky translator
`mResToQBFeFrege` (`computableInPolyTime_mResToQBFeFrege`), establishes refutational completeness
of `QBF-eFrege` (`complete_checkQBFeFregeDerivB`), packages `QBF-eFrege` as a Cook–Reckhow QBF
refutation system (`qbfEFrege`), and proves that `QBF-eFrege` p-simulates `M-ResW_{∃∀}`,
`M-ResW_∃`, `M-ResW_∀`, `M-Res`, `Reg-M-Res`, and `Reg-M-ResW_∀`, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.qbfEFrege`: Cook–Reckhow QBF refutation system for Extended Frege with
  Universal Reduction (`QBF-eFrege`).

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_mResToQBFeFrege`: polynomial-time computability
  of the Chew–Slivovsky translator.
* `PaperLib.PrenexQBF.complete_checkQBFeFregeDerivB`: refutational completeness of
  `QBF-eFrege`.
* `PaperLib.PrenexQBF.psimulates_qbfEFrege_mResWEU`,
  `PaperLib.PrenexQBF.psimulates_qbfEFrege_mResWE`,
  `PaperLib.PrenexQBF.psimulates_qbfEFrege_mResWU`,
  `PaperLib.PrenexQBF.psimulates_qbfEFrege_mRes`,
  `PaperLib.PrenexQBF.psimulates_qbfEFrege_regMRes`,
  `PaperLib.PrenexQBF.psimulates_qbfEFrege_regMResWU`: Cook–Reckhow p-simulations of all
  Merge Resolution systems by `QBF-eFrege`.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Computability.ProofComplexity.ExtendedFrege

/-! ### Polynomial-time computability of `chunkPhase1Step`, `phase1Run`, `phase2Run` -/

private abbrev axConstBound : ℕ :=
  schemaConstFalse.length + schemaConstTrue.length + 120

private abbrev phase1StepConst : ℕ :=
  stratCopyConst + stratBranchConst + axConstBound + 2000

private theorem foldl_congr_step_sys {α β : Type*} (f g : β → α → β)
    (h : ∀ b a, f b a = g b a) (l : List α) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x t ih => rw [List.foldl_cons, List.foldl_cons, h, ih]

private theorem chunkImpsLiftIdx_eq_ite (Δ : List (Formula ℕ)) (i off : ℕ) :
    chunkImpsLiftIdx Δ i off = if Δ.isEmpty then i else off + 2 * Δ.length - 1 := by
  cases Δ <;> rfl

private theorem length_chunkPhase1Step_le (Φ : PCNF) (ls : List (MResLine × MResStep))
    (ls0 : List (Formula ℕ × QBFeFregeStep)) (lineIdxs : List ℕ)
    (i : ℕ) (entry : MResLine × MResStep) (off : ℕ)
    (hmem : entry ∈ ls) :
    let N := (encPair encPCNF (encList encMResEntry) (Φ, ls)).length
    (chunkPhase1Step Φ ls ls0 lineIdxs i entry off).length ≤
      (N + 1) * (dagEquivStepLenBound * (N + 1) + 90 * (N + 1) + phase1StepConst) * 4 +
        2000 * (N + 1) ^ 2 + phase1StepConst := by
  intro N
  have hΦN : (encPCNF Φ).length ≤ N := by simp only [N, length_encPair]; omega
  have hlsN : (encList encMResEntry ls).length ≤ N := by simp only [N, length_encPair]; omega
  have hEntryN : (encMResEntry entry).length ≤ N :=
    (length_mem_le_encList_sys encMResEntry hmem).trans hlsN
  have hLlen : entry.1.1.length + entry.1.2.length ≤ N := by
    have h1 := length_le_encList_sys (encPair encNat encBool) entry.1.1
    have h2 := length_le_encList_sys (encPair encNat encMergeMap) entry.1.2
    have h3 : (encMResLine entry.1).length ≤ N := by
      have : (encMResEntry entry).length =
          2 * (encMResLine entry.1).length + 1 + (encMResStep entry.2).length :=
        length_encPair entry
      omega
    have h4 : (encMResLine entry.1).length =
        2 * (encClause encNat entry.1.1).length + 1 +
          (encList (encPair encNat encMergeMap) entry.1.2).length :=
      length_encPair entry.1
    dsimp only [encClause] at h4; omega
  set Γ := lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i entry.1
  have hΓ : Γ.length ≤ N := (length_lineAnts_le _ _ _ _ _).trans (by omega)
  have hGetL : ∀ k, (ls.getD k dummyMResEntry).1.1.length +
      (ls.getD k dummyMResEntry).1.2.length ≤ N := fun k ↦ by
    by_cases hk : k < ls.length
    · rw [List.getD_eq_getElem _ _ hk]
      have hE := (length_mem_le_encList_sys encMResEntry (List.getElem_mem hk)).trans hlsN
      have h1 := length_le_encList_sys (encPair encNat encBool) (ls[k]).1.1
      have h2 := length_le_encList_sys (encPair encNat encMergeMap) (ls[k]).1.2
      simp only [length_encMResEntry, length_encMResLine, encClause] at hE; omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp
  have hGetNs : ∀ k p, p ∈ (ls.getD k dummyMResEntry).1.2 →
      ∀ r ns, p.2 = .dag r ns → ns.length ≤ N := fun k p hp r ns hdag ↦ by
    by_cases hk : k < ls.length
    · rw [List.getD_eq_getElem _ _ hk] at hp
      have hE := (length_mem_le_encList_sys encMResEntry (List.getElem_mem hk)).trans hlsN
      have hM := length_mem_le_encList_sys (encPair encNat encMergeMap) hp
      have hN := length_encMergeMap_dag_ns r ns
      rw [← hdag] at hN
      simp only [length_encPair] at hE hM; omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at hp
      simp at hp
  rcases entry with ⟨L, st⟩
  dsimp only at hEntryN hLlen Γ hΓ ⊢
  cases st with
  | axiomIdx aIdx =>
    set A := Φ.matrix.getD aIdx []
    have hA : A.length ≤ N := by
      by_cases ha : aIdx < Φ.matrix.length
      · rw [show A = Φ.matrix[aIdx] from List.getD_eq_getElem _ _ ha]
        have h1 := length_le_encList_sys (encPair encNat encBool) Φ.matrix[aIdx]
        have h2 := length_mem_le_encList_sys (encClause encNat) (List.getElem_mem ha)
        have h3 : (encList (encClause encNat) Φ.matrix).length ≤ (encPCNF Φ).length := by
          rw [length_encPCNF]
          change _ ≤ _ + (encList (encClause encNat) Φ.matrix).length; omega
        dsimp only [encClause] at h2 h3; omega
      · simp only [A, List.getD_eq_default _ _ (Nat.le_of_not_lt ha), List.length_nil, Nat.zero_le]
    let stepAx : (List (Formula ℕ × QBFeFregeStep) × List ℕ) → Literal ℕ →
        List (Formula ℕ × QBFeFregeStep) × List ℕ := fun st l ↦
      let o := off + 1 + st.1.length
      if decide (l.1 ∈ Φ.existVars) then
        let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o
        (st.1 ++ c, st.2 ++ [o + c.length - 1])
      else
        let j := Φ.univVars.idxOf l.1
        let e := mresExtId (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i j
          (if l.2 then 0 else 1)
        let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
        let iMem := o + cMem.length - 1
        let iExt := findExtLineIdx ls0 e
        let o2 := o + cMem.length
        let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
        let iLExt := chunkImpsLiftIdx Γ iExt o2
        let o3 := o2 + cExt.length
        let cApp := if l.2 then
          chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
            (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
            (Proposition.neg (.atom l.1)) iMem iLExt o3
          else chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
            (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
            (.atom l.1) iMem iLExt o3
        let c := cMem ++ cExt ++ cApp
        (st.1 ++ c, st.2 ++ [o + c.length - 1])
    have hFold : ∀ (l : List (Literal ℕ)) (st : List (Formula ℕ × QBFeFregeStep) × List ℕ),
        (l.foldl stepAx st).1.length ≤ st.1.length + l.length * (35 * Γ.length + axConstBound) := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons l t ih =>
        intro st
        rw [List.foldl_cons]
        have hStep : (stepAx st l).1.length ≤ st.1.length + (35 * Γ.length + axConstBound) := by
          dsimp only [stepAx]
          by_cases hE : decide (l.1 ∈ Φ.existVars) = true
          · simp only [hE, ↓reduceIte, List.length_append, axConstBound]
            have := length_chunkImpsMem_le Γ (Γ.idxOf l.negFormula) (off + 1 + st.1.length)
            omega
          · simp only [hE, Bool.false_eq_true, ↓reduceIte, List.length_append,
              length_chunkImpsLift, axConstBound]
            have h1 := length_chunkImpsMem_le Γ
              (Γ.idxOf (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase Φ)
                (Φ.univVars.length + 1) (ls.length + 2) i (Φ.univVars.idxOf l.1)
                (if l.2 then 0 else 1))))) (off + 1 + st.1.length)
            cases hl2 : l.2 <;> simp only [hl2, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
            · have h2 := length_chunkApplySchema2_le Γ schemaConstTrue
                ![.atom l.1, .atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 1)]
                (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 1)))
                (formulaIff (.atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 1)) Proposition.verum) (.atom l.1)
              refine (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add h1 le_rfl)
                (h2 _ _ _))).trans ?_; omega
            · have h2 := length_chunkApplySchema2_le Γ schemaConstFalse
                ![.atom l.1, .atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 0)]
                (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 0)))
                (formulaIff (.atom (mresExtId (mresExtBase Φ) (Φ.univVars.length + 1)
                  (ls.length + 2) i (Φ.univVars.idxOf l.1) 0)) ⊥) (Proposition.neg (.atom l.1))
              refine (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add h1 le_rfl)
                (h2 _ _ _))).trans ?_; omega
        have hih := ih (stepAx st l)
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    have hFold' : ((A.eraseDupsBy (· == ·)).foldl stepAx ([], [])).1.length ≤
        (A.eraseDupsBy (· == ·)).length * (35 * Γ.length + axConstBound) := by
      simpa using hFold (A.eraseDupsBy (· == ·)) ([], [])
    change (match (A.eraseDupsBy (· == ·)).foldl stepAx ([], []) with
      | (cArgs, args) =>
        ([(clauseToFormula A, QBFeFregeStep.hyp aIdx)] ++ cArgs ++
          chunkImpsLift Γ (clauseToFormula A) off (off + 1 + cArgs.length) ++
          chunkImpsElim Γ (clauseAnts A) ⊥
            (chunkImpsLiftIdx Γ off (off + 1 + cArgs.length)) args
            (off + 1 + cArgs.length +
              (chunkImpsLift Γ (clauseToFormula A) off (off + 1 + cArgs.length)).length))).length
      ≤ _
    generalize hFg : (A.eraseDupsBy (· == ·)).foldl stepAx ([], []) = fg
    rw [hFg] at hFold'; rcases fg with ⟨cArgs, args⟩; dsimp only at hFold' ⊢
    simp only [List.length_append, List.length_singleton, length_chunkImpsLift]
    have hElim := length_chunkImpsElim_le Γ (clauseAnts A) ⊥
      (chunkImpsLiftIdx Γ off (off + 1 + cArgs.length)) args
      (off + 1 + cArgs.length + 2 * Γ.length)
    have hCA := length_clauseAnts_le A
    have hED := length_eraseDupsBy_le (fun a b : Literal ℕ ↦ a == b) A
    dsimp only [phase1StepConst, axConstBound] at *
    nlinarith
  | existWeak i₁ x b | univWeak i₁ x b =>
    set L₁ := (ls.getD i₁ dummyMResEntry).1
    have hDefW : chunkPhase1Step Φ ls ls0 lineIdxs i (L, .existWeak i₁ x b) off =
        let (cS, argsS) := chunkAllStratCopy ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i i₁ L.2 L₁.2 off
        let (cC, argsC) := chunkAllClauseAnts Γ L₁.1 none (off + cS.length)
        let oL := off + cS.length + cC.length
        let cLift := chunkImpsLift Γ (lineFormula (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₁ L₁) (lineIdxs.getD i₁ 0) oL
        let iLift := chunkImpsLiftIdx Γ (lineIdxs.getD i₁ 0) oL
        let cElim := chunkImpsElim Γ (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₁ L₁) ⊥ iLift (argsS ++ argsC) (oL + cLift.length)
        cS ++ cC ++ cLift ++ cElim := rfl
    have hDefU : chunkPhase1Step Φ ls ls0 lineIdxs i (L, .univWeak i₁ x b) off =
        chunkPhase1Step Φ ls ls0 lineIdxs i (L, .existWeak i₁ x b) off := rfl
    try rw [hDefU]
    rw [hDefW]
    simp only [List.length_append, length_chunkImpsLift]
    have hS := length_chunkAllStratCopy_le ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1)
      (ls.length + 2) i i₁ L.2 L₁.2 off N (hGetNs i₁)
    generalize hSg : chunkAllStratCopy ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1)
      (ls.length + 2) i i₁ L.2 L₁.2 off = sg
    rw [hSg] at hS; rcases sg with ⟨cS, argsS⟩; dsimp only at hS ⊢
    have hC := length_chunkAllClauseAnts_le Γ L₁.1 none (off + cS.length)
    generalize hCg : chunkAllClauseAnts Γ L₁.1 none (off + cS.length) = cg
    rw [hCg] at hC; rcases cg with ⟨cC, argsC⟩; dsimp only at hC ⊢
    have hE := length_chunkImpsElim_le Γ (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1)
      (ls.length + 2) i₁ L₁) ⊥
      (chunkImpsLiftIdx Γ (lineIdxs.getD i₁ 0) (off + cS.length + cC.length))
      (argsS ++ argsC) (off + cS.length + cC.length + 2 * Γ.length)
    have hLA := length_lineAnts_le (mresExtBase Φ) (Φ.univVars.length + 1)
      (ls.length + 2) i₁ L₁
    have hL1 := hGetL i₁
    dsimp only [phase1StepConst, Γ, L₁] at *
    have hS' : cS.length ≤
        (N + 1) * (dagEquivStepLenBound * (N + 1) + 32 * (N + 1) + stratCopyConst) :=
      hS.trans (Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_succ N)) (Nat.mul_le_mul_left 32 (by omega))) le_rfl))
    have hC' : cC.length ≤ (N + 1) * (5 + 8 * (N + 1)) :=
      hC.trans (Nat.mul_le_mul (by omega)
        (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 8 (by omega))))
    have hE' : (chunkImpsElim (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
          L) (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i₁
          (ls.getD i₁ dummyMResEntry).1) ⊥
          (chunkImpsLiftIdx (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
            L) (lineIdxs.getD i₁ 0) (off + cS.length + cC.length)) (argsS ++ argsC)
          (off + cS.length + cC.length + 2 * (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1)
            (ls.length + 2) i L).length)).length ≤ (N + 1) * (7 + 10 * (N + 1)) :=
      hE.trans (Nat.mul_le_mul (by omega)
        (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 10 (by omega))))
    set M := N + 1
    set D := dagEquivStepLenBound * M
    have hΓM : (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
        L).length ≤ M := by omega
    have hR : M * (D + 90 * M + (stratCopyConst + stratBranchConst + axConstBound + 2000)) * 4 +
        2000 * M ^ 2 + (stratCopyConst + stratBranchConst + axConstBound + 2000) =
        4 * (M * D) + 2360 * M ^ 2 + 4 * (M * stratCopyConst) + 4 * (M * stratBranchConst) +
          4 * (M * axConstBound) + 8000 * M + stratCopyConst + stratBranchConst +
          axConstBound + 2000 := by ring
    have hL : M * (D + 32 * M + stratCopyConst) + M * (5 + 8 * M) + 2 * M + M * (7 + 10 * M) =
        M * D + 50 * M ^ 2 + M * stratCopyConst + 14 * M := by ring
    have h0 : 0 ≤ M * D ∧ 0 ≤ M ^ 2 ∧ 0 ≤ M * stratCopyConst ∧
        0 ≤ M * stratBranchConst ∧ 0 ≤ M * axConstBound :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    linarith
  | res i₁ i₂ piv =>
    set L₁ := (ls.getD i₁ dummyMResEntry).1
    set L₂ := (ls.getD i₂ dummyMResEntry).1
    set Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
    have hDefR : chunkPhase1Step Φ ls ls0 lineIdxs i (L, .res i₁ i₂ piv) off =
        let cNegPiv := chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) off
        let iNegPiv := off + cNegPiv.length - 1
        let o1 := off + cNegPiv.length
        let (cS1, argsS1) := chunkResStrat1 ls0 Γ₁ (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i i₁ piv iNegPiv L₁.2 L₂.2 L.2 o1
        let (cC1, argsC1) := chunkAllClauseAnts Γ₁ L₁.1 none (o1 + cS1.length)
        let oL1 := o1 + cS1.length + cC1.length
        let cLift1 := chunkImpsLift Γ₁ (lineFormula (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₁ L₁) (lineIdxs.getD i₁ 0) oL1
        let iLift1 := chunkImpsLiftIdx Γ₁ (lineIdxs.getD i₁ 0) oL1
        let oE1 := oL1 + cLift1.length
        let cElim1 := chunkImpsElim Γ₁ (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₁ L₁) ⊥ iLift1 (argsS1 ++ argsC1) oE1
        let iNNPiv := oE1 + cElim1.length - 1
        let oDne := oE1 + cElim1.length
        let cDne : List (Formula ℕ × QBFeFregeStep) :=
          [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
        let oLDne := oDne + 1
        let cLDne := chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula oDne oLDne
        let iLDne := chunkImpsLiftIdx Γ oDne oLDne
        let oMpPiv := oLDne + cLDne.length
        let cMpPiv := chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
          iLDne iNNPiv oMpPiv
        let iPiv := oMpPiv + cMpPiv.length - 1
        let o2 := oMpPiv + cMpPiv.length
        let (cS2, argsS2) := chunkResStrat2 ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i i₂ piv iPiv L₁.2 L₂.2 L.2 o2
        let (cC2, argsC2) := chunkAllClauseAnts Γ L₂.1 (some (piv, iPiv)) (o2 + cS2.length)
        let oL2 := o2 + cS2.length + cC2.length
        let cLift2 := chunkImpsLift Γ (lineFormula (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₂ L₂) (lineIdxs.getD i₂ 0) oL2
        let iLift2 := chunkImpsLiftIdx Γ (lineIdxs.getD i₂ 0) oL2
        let cElim2 := chunkImpsElim Γ (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1)
          (ls.length + 2) i₂ L₂) ⊥ iLift2 (argsS2 ++ argsC2) (oL2 + cLift2.length)
        cNegPiv ++ cS1 ++ cC1 ++ cLift1 ++ cElim1 ++ cDne ++ cLDne ++ cMpPiv ++
          cS2 ++ cC2 ++ cLift2 ++ cElim2 := rfl
    rw [hDefR]
    simp only [List.length_append, List.length_singleton, length_chunkImpsLift,
      length_chunkImpsMp]
    have hΓ1 : Γ₁.length = Γ.length + 1 := by simp [Γ₁]
    have hNeg := length_chunkImpsMem_le Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) off
    have hS1 : ∀ iCond o0, (chunkResStrat1 ls0 Γ₁ (mresExtBase Φ) (Φ.univVars.length + 1)
        (ls.length + 2) i i₁ piv iCond L₁.2 L₂.2 L.2 o0).1.length ≤
        L₁.2.length * (dagEquivStepLenBound * N + 90 * Γ₁.length +
          (stratCopyConst + stratBranchConst)) := fun iCond o0 ↦
      length_chunkResStrat1_le ls0 Γ₁ (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2)
        i i₁ piv iCond L₁.2 L₂.2 L.2 o0 N (hGetNs i₁) (hGetNs i₂)
    have hC1 : ∀ o0, (chunkAllClauseAnts Γ₁ L₁.1 none o0).1.length ≤
        L₁.1.length * (5 + 8 * Γ₁.length) := fun o0 ↦
      length_chunkAllClauseAnts_le Γ₁ L₁.1 none o0
    have hS2 : ∀ iCond o0, (chunkResStrat2 ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1)
        (ls.length + 2) i i₂ piv iCond L₁.2 L₂.2 L.2 o0).1.length ≤
        L₂.2.length * (dagEquivStepLenBound * N + 90 * Γ.length +
          (stratCopyConst + stratBranchConst)) := fun iCond o0 ↦
      length_chunkResStrat2_le ls0 Γ (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2)
        i i₂ piv iCond L₁.2 L₂.2 L.2 o0 N (hGetNs i₁) (hGetNs i₂)
    have hC2 : ∀ iPiv o0, (chunkAllClauseAnts Γ L₂.1 (some (piv, iPiv)) o0).1.length ≤
        L₂.1.length * (5 + 8 * Γ.length) := fun iPiv o0 ↦
      length_chunkAllClauseAnts_le Γ L₂.1 (some (piv, iPiv)) o0
    have hLA1 := length_lineAnts_le (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i₁ L₁
    have hLA2 := length_lineAnts_le (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i₂ L₂
    have hL1 := hGetL i₁; have hL2 := hGetL i₂
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hNeg (hS1 _ _)) (hC1 _)) le_rfl)
        (length_chunkImpsElim_le Γ₁ _ ⊥ _ _ _)) le_rfl) le_rfl) le_rfl)
      (hS2 _ _)) (hC2 _ _)) le_rfl) (length_chunkImpsElim_le Γ _ ⊥ _ _ _)).trans ?_
    rw [hΓ1]
    set M := N + 1
    set D := dagEquivStepLenBound * M
    dsimp only [phase1StepConst, Γ₁, Γ, L₁, L₂] at *
    have hΓM : (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
        L).length ≤ M := by omega
    have hΓ1M : (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
        L).length + 1 ≤ M := by omega
    have hB1 : (ls.getD i₁ dummyMResEntry).1.2.length * (dagEquivStepLenBound * N +
          90 * ((lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
            L).length + 1) + (stratCopyConst + stratBranchConst)) ≤
        M * (D + 90 * M + (stratCopyConst + stratBranchConst)) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_succ N)) (Nat.mul_le_mul_left 90 hΓ1M)) le_rfl)
    have hB2 : (ls.getD i₂ dummyMResEntry).1.2.length * (dagEquivStepLenBound * N +
          90 * (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i
            L).length + (stratCopyConst + stratBranchConst)) ≤
        M * (D + 90 * M + (stratCopyConst + stratBranchConst)) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_succ N)) (Nat.mul_le_mul_left 90 hΓM)) le_rfl)
    have hB3 : (ls.getD i₁ dummyMResEntry).1.1.length * (5 + 8 * ((lineAnts (mresExtBase Φ)
          (Φ.univVars.length + 1) (ls.length + 2) i L).length + 1)) ≤ M * (5 + 8 * M) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 8 hΓ1M))
    have hB4 : (ls.getD i₂ dummyMResEntry).1.1.length * (5 + 8 * (lineAnts (mresExtBase Φ)
          (Φ.univVars.length + 1) (ls.length + 2) i L).length) ≤ M * (5 + 8 * M) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 8 hΓM))
    have hB5 : (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i₁
          (ls.getD i₁ dummyMResEntry).1).length * (7 + 10 * ((lineAnts (mresExtBase Φ)
          (Φ.univVars.length + 1) (ls.length + 2) i L).length + 1)) ≤ M * (7 + 10 * M) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 10 hΓ1M))
    have hB6 : (lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i₂
          (ls.getD i₂ dummyMResEntry).1).length * (7 + 10 * (lineAnts (mresExtBase Φ)
          (Φ.univVars.length + 1) (ls.length + 2) i L).length) ≤ M * (7 + 10 * M) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 10 hΓM))
    have hR : M * (D + 90 * M + (stratCopyConst + stratBranchConst + axConstBound + 2000)) * 4 +
        2000 * M ^ 2 + (stratCopyConst + stratBranchConst + axConstBound + 2000) =
        4 * (M * D) + 2360 * M ^ 2 + 4 * (M * stratCopyConst) + 4 * (M * stratBranchConst) +
          4 * (M * axConstBound) + 8000 * M + stratCopyConst + stratBranchConst +
          axConstBound + 2000 := by ring
    have hL : (5 + 8 * M) + M * (D + 90 * M + (stratCopyConst + stratBranchConst)) +
        M * (5 + 8 * M) + 2 * M + M * (7 + 10 * M) + 1 + 2 * M + (7 + 10 * M) +
        M * (D + 90 * M + (stratCopyConst + stratBranchConst)) + M * (5 + 8 * M) + 2 * M +
        M * (7 + 10 * M) =
        2 * (M * D) + 216 * M ^ 2 + 2 * (M * stratCopyConst) + 2 * (M * stratBranchConst) +
          48 * M + 13 := by ring
    have h0 : 0 ≤ M * D ∧ 0 ≤ M ^ 2 ∧ 0 ≤ M * stratCopyConst ∧
        0 ≤ M * stratBranchConst ∧ 0 ≤ M * axConstBound :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    linarith

private theorem polyTime_hypStep :
    ComputableInPolyTime QBFeFregeStep.hyp encNat encQBFeFregeStep :=
  ((sumInl _ _ : ComputableInPolyTime (fun n : ℕ ↦ (QBFeFregeStep.hyp n).toSum)
    encNat encQBFeFregeStepSum)).of_enc_eq fun _ ↦ rfl

private theorem polyTime_dneStep :
    ComputableInPolyTime (fun f : Formula ℕ ↦ QBFeFregeStep.ax (.dne f))
      encFormula encQBFeFregeStep := by
  have hTag : ComputableInPolyTime (fun f : Formula ℕ ↦ (FregeAxiomTag.dne f).toSum)
      encFormula encFregeAxiomTagSum :=
    (sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))
  have hAx : ComputableInPolyTime (fun t : FregeAxiomTag ↦ (QBFeFregeStep.ax t).toSum)
      encFregeAxiomTag encQBFeFregeStepSum :=
    (sumInr _ _).comp (sumInl _ _)
  exact (hAx.comp (hTag.of_enc_eq fun _ ↦ rfl)).of_enc_eq fun _ ↦ rfl

private theorem polyTime_univRedStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool ↦ QBFeFregeStep.univRed p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encBool) encQBFeFregeStep :=
  (((sumInr _ _).comp ((sumInr _ _).comp ((sumInr _ _).comp (sumInr _ _))) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Bool ↦ (QBFeFregeStep.univRed p.1.1 p.1.2 p.2).toSum)
      (encPair (encPair encNat encNat) encBool) encQBFeFregeStepSum)).of_enc_eq fun _ ↦ rfl

private abbrev ApplyConstArgs5 : Type :=
  (((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ) × ℕ

private abbrev encApplyConstArgs5 : ApplyConstArgs5 ↪ List Bool :=
  encPair (encPair (encPair (encPair (encList encFormula) encFormula) encFormula) encNat) encNat

private abbrev ApplyConstArgs : Type := ApplyConstArgs5 × ℕ

private abbrev encApplyConstArgs : ApplyConstArgs ↪ List Bool :=
  encPair encApplyConstArgs5 encNat

private theorem polyTime_applyConstFalse :
    ComputableInPolyTime
      (fun p : ApplyConstArgs ↦
        chunkApplySchema2 p.1.1.1.1.1 schemaConstFalse ![p.1.1.1.1.2, p.1.1.1.2]
          (formulaIff p.1.1.1.1.2 p.1.1.1.2) (formulaIff p.1.1.1.2 ⊥)
          (Proposition.neg p.1.1.1.1.2) p.1.1.2 p.1.2 p.2)
      encApplyConstArgs (encList encQBFeFregeEntry) := by
  have hΓ := (fst encApplyConstArgs5 encNat).fst'.fst'.fst'.fst'
  have hL := (fst encApplyConstArgs5 encNat).fst'.fst'.fst'.snd'
  have hE := (fst encApplyConstArgs5 encNat).fst'.fst'.snd'
  exact (polyTime_chunkApplySchema2 schemaConstFalse
    (fun p : ApplyConstArgs ↦ ![p.1.1.1.1.2, p.1.1.1.2]) (fun | 0 => hL | 1 => hE)
    hΓ (polyTime_iff.comp (hL.prod hE)) (polyTime_iff.comp (hE.prod (const .falsum)))
    (polyTime_neg.comp hL) (fst encApplyConstArgs5 encNat).fst'.snd'
    (fst encApplyConstArgs5 encNat).snd' (snd encApplyConstArgs5 encNat)).of_enc_eq fun _ ↦ by
      apply congrArg (encList encQBFeFregeEntry)
      dsimp only [Function.comp_apply]
      rfl

private theorem polyTime_applyConstTrue :
    ComputableInPolyTime
      (fun p : ApplyConstArgs ↦
        chunkApplySchema2 p.1.1.1.1.1 schemaConstTrue ![p.1.1.1.1.2, p.1.1.1.2]
          (formulaIff p.1.1.1.1.2 p.1.1.1.2) (formulaIff p.1.1.1.2 Proposition.verum)
          p.1.1.1.1.2 p.1.1.2 p.1.2 p.2)
      encApplyConstArgs (encList encQBFeFregeEntry) := by
  have hΓ := (fst encApplyConstArgs5 encNat).fst'.fst'.fst'.fst'
  have hL := (fst encApplyConstArgs5 encNat).fst'.fst'.fst'.snd'
  have hE := (fst encApplyConstArgs5 encNat).fst'.fst'.snd'
  exact (polyTime_chunkApplySchema2 schemaConstTrue
    (fun p : ApplyConstArgs ↦ ![p.1.1.1.1.2, p.1.1.1.2]) (fun | 0 => hL | 1 => hE)
    hΓ (polyTime_iff.comp (hL.prod hE)) (polyTime_iff.comp (hE.prod (const Proposition.verum)))
    hL (fst encApplyConstArgs5 encNat).fst'.snd'
    (fst encApplyConstArgs5 encNat).snd' (snd encApplyConstArgs5 encNat)).of_enc_eq fun _ ↦ by
      apply congrArg (encList encQBFeFregeEntry)
      dsimp only [Function.comp_apply]

private theorem polyTime_instSchemaUnivElim :
    ComputableInPolyTime (fun p : Formula ℕ × ℕ ↦ instSchema schemaUnivElim ![p.1] p.2)
      (encPair encFormula encNat) (encList encQBFeFregeEntry) :=
  computableInPolyTime_instSchema schemaUnivElim (fun p : Formula ℕ × ℕ ↦ ![p.1])
    (fun | 0 => fst encFormula encNat) (fun p ↦ p.2) (snd encFormula encNat)

private abbrev Phase1Q1 : Type :=
  ((((PCNF × List (MResLine × MResStep)) × List (Formula ℕ × QBFeFregeStep)) ×
    List ℕ) × ℕ) × (MResLine × MResStep)

private abbrev Phase1Q : Type := Phase1Q1 × ℕ

private abbrev encPhase1Q1 : Phase1Q1 ↪ List Bool :=
  encPair (encPair (encPair (encPair (encPair encPCNF (encList encMResEntry))
    (encList encQBFeFregeEntry)) (encList encNat)) encNat) encMResEntry

private abbrev encPhase1Q : Phase1Q ↪ List Bool := encPair encPhase1Q1 encNat

private def axStepFn (r : Phase1Q × ℕ) (o : ℕ) (_ : List ℕ) (l : Literal ℕ) :
    List (Formula ℕ × QBFeFregeStep) × Option ℕ :=
  let q := r.1
  let Φ := q.1.1.1.1.1.1; let ls := q.1.1.1.1.1.2; let ls0 := q.1.1.1.1.2
  let i := q.1.1.2; let entry := q.1.2
  let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1
  let idStride := ls.length + 2; let Γ := lineAnts base uLen idStride i entry.1
  if decide (l.1 ∈ Φ.existVars) then
    let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o
    (c, some (o + c.length - 1))
  else
    let j := Φ.univVars.idxOf l.1
    let e := mresExtId base uLen idStride i j (if l.2 then 0 else 1)
    let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
    let iMem := o + cMem.length - 1
    let iExt := findExtLineIdx ls0 e
    let o2 := o + cMem.length
    let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
    let iLExt := chunkImpsLiftIdx Γ iExt o2
    let o3 := o2 + cExt.length
    let cApp := if l.2 then
      chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
        (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
        (Proposition.neg (.atom l.1)) iMem iLExt o3
      else chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
        (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
        (.atom l.1) iMem iLExt o3
    let c := cMem ++ cExt ++ cApp
    (c, some (o + c.length - 1))

private theorem polyTime_phase1ULen :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.1.1.1.1.univVars.length + 1) encPhase1Q encNat :=
  binary_add.comp ((unary_to_binary.comp ((length_list encNat).comp
    (PCNF.computableInPolyTime_univVars.comp
      (fst encPhase1Q1 encNat).fst'.fst'.fst'.fst'.fst'))).prod (const 1))

private theorem polyTime_phase1Stride :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.1.1.1.2.length + 2) encPhase1Q encNat :=
  binary_add.comp ((unary_to_binary.comp ((length_list encMResEntry).comp
    (fst encPhase1Q1 encNat).fst'.fst'.fst'.fst'.snd')).prod (const 2))

private theorem polyTime_phase1LineAnts :
    ComputableInPolyTime (fun q : Phase1Q ↦
      lineAnts (mresExtBase q.1.1.1.1.1.1) (q.1.1.1.1.1.1.univVars.length + 1)
        (q.1.1.1.1.1.2.length + 2) q.1.1.2 q.1.2.1)
      encPhase1Q (encList encFormula) :=
  polyTime_lineAnts.comp (((((polyTime_mresExtBase.comp
    (fst encPhase1Q1 encNat).fst'.fst'.fst'.fst'.fst').prod polyTime_phase1ULen).prod
    polyTime_phase1Stride).prod (fst encPhase1Q1 encNat).fst'.snd').prod
    (fst encPhase1Q1 encNat).snd'.fst')

private theorem polyTime_efLen {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List (Formula ℕ × QBFeFregeStep)}
    (hf : ComputableInPolyTime f enc (encList encQBFeFregeEntry)) :
    ComputableInPolyTime (fun x ↦ (f x).length) enc encNat :=
  unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hf)

private theorem polyTime_chunkPhase1Step_ax :
    ComputableInPolyTime
      (fun r : Phase1Q × ℕ ↦
        chunkPhase1Step r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2
          (r.1.1.2.1, .axiomIdx r.2) r.1.2)
      (encPair encPhase1Q encNat) (encList encQBFeFregeEntry) := by
  let encQ1 := encPhase1Q1; let encQ := encPhase1Q; let QTy := Phase1Q
  have hΦ := (fst encQ1 encNat).fst'.fst'.fst'.fst'.fst'
  have hls0 := (fst encQ1 encNat).fst'.fst'.fst'.snd'
  have hI := (fst encQ1 encNat).fst'.snd'
  have hOff := snd encQ1 encNat
  have hBase := polyTime_mresExtBase.comp hΦ
  have hULen := polyTime_phase1ULen
  have hStride := polyTime_phase1Stride
  have hΓ := polyTime_phase1LineAnts
  let encAx := encPair encQ encNat
  have hmat := (computableInPolyTime_pcnf_matrix (hΦ.comp (fst encQ encNat))).of_enc_eq
    (encD := encList (encClause encNat)) fun _ ↦ rfl
  have hA := listGetD_binary (encA := encClause encNat) ([] : Clause ℕ) hmat (snd encQ encNat)
  have hClForm : ComputableInPolyTime (fun r : QTy × ℕ ↦
      clauseToFormula (r.1.1.1.1.1.1.1.matrix.getD r.2 [])) encAx encFormula :=
    (computableInPolyTime_imps.comp ((polyTime_clauseAnts.comp hA).prod
      (const .falsum))).of_enc_eq fun r ↦ by
      rw [clauseToFormula_eq_imps_clauseAnts]; rfl
  have hcHyp := (cons encQBFeFregeEntry).comp
    ((hClForm.prod (polyTime_hypStep.comp (snd encQ encNat))).prod (const []))
  have hneg : ComputableInPolyTime Literal.negFormula (encPair encNat encBool) encFormula :=
    ((snd encNat encBool).ite' (polyTime_neg.comp (polyTime_atom.comp (fst encNat encBool)))
      (polyTime_atom.comp (fst encNat encBool))).of_enc_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl
  let encAxS1 := encPair (encPair encAx encNat) (encList encNat)
  let encAxS := encPair encAxS1 (encPair encNat encBool)
  have hFoldStep : ComputableInPolyTime
      (fun s : (((QTy × ℕ) × ℕ) × List ℕ) × Literal ℕ ↦ axStepFn s.1.1.1 s.1.1.2 s.1.2 s.2)
      encAxS (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    have hR := (fst encAxS1 (encPair encNat encBool)).fst'.fst'
    have hQ := (fst encQ encNat).comp hR
    have hO := (fst encAxS1 (encPair encNat encBool)).fst'.snd'
    have hL := snd encAxS1 (encPair encNat encBool)
    have hΓ' := hΓ.comp hQ
    have hIsE := decide_mem (PCNF.computableInPolyTime_existVars.comp (hΦ.comp hQ)) hL.fst'
    have hBranchE := computableInPolyTime_chunkImpsMem.comp
      ((hΓ'.prod (idxOfWithInput hΓ' (hneg.comp hL))).prod hO)
    have hJ := unary_to_binary.comp (idxOfWithInput
      (PCNF.computableInPolyTime_univVars.comp (hΦ.comp hQ)) hL.fst')
    have hE := polyTime_mresExtId.comp
      ((((((hBase.comp hQ).prod (hULen.comp hQ)).prod (hStride.comp hQ)).prod (hI.comp hQ)).prod
        hJ).prod (hL.snd'.ite' (const 0) (const 1)))
    have haL := polyTime_atom.comp hL.fst'; have haE := polyTime_atom.comp hE
    have hIffLE := polyTime_iff.comp (haL.prod haE)
    have hcMem := computableInPolyTime_chunkImpsMem.comp
      ((hΓ'.prod (idxOfWithInput hΓ' hIffLE)).prod hO)
    have ho2 := binary_add.comp (hO.prod (polyTime_efLen hcMem))
    have hiMem := binary_sub.comp (ho2.prod (const 1))
    have hiExt := polyTime_findExtLineIdx.comp ((hls0.comp hQ).prod hE)
    have hFB := polyTime_formulaBool.comp (bool_not.comp hL.snd')
    have hcExt := computableInPolyTime_chunkImpsLift.comp
      (((hΓ'.prod (polyTime_iff.comp (haE.prod hFB))).prod hiExt).prod ho2)
    have hiLExt := ((listIsEmpty' encFormula).comp hΓ').ite' hiExt
      (binary_sub.comp ((binary_add.comp (ho2.prod (binary_mul.comp ((const 2).prod
        (unary_to_binary.comp ((length_list encFormula).comp hΓ')))))).prod (const 1)))
    have ho3 := binary_add.comp (ho2.prod (binary_mul.comp ((const 2).prod
      (unary_to_binary.comp ((length_list encFormula).comp hΓ')))))
    have hArgs := ((((hΓ'.prod haL).prod haE).prod hiMem).prod hiLExt).prod ho3
    have hcApp := hL.snd'.ite'
      (polyTime_applyConstFalse.comp hArgs)
      (polyTime_applyConstTrue.comp hArgs)
    have hBranchU := (listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp (hcMem.prod hcExt)).prod hcApp)
    have hC := hIsE.ite' hBranchE hBranchU
    exact (hC.prod ((optionSome encNat).comp (binary_sub.comp ((binary_add.comp (hO.prod
      (polyTime_efLen hC))).prod (const 1))))).of_enc_eq fun s ↦ by
        apply congrArg (encPair (encList encQBFeFregeEntry) (encOption encNat))
        dsimp only [axStepFn, Function.comp_apply]
        by_cases hE : decide (s.2.1 ∈ s.1.1.1.1.1.1.1.1.1.1.existVars) = true
        · simp only [hE, ↓reduceIte]
        · simp only [hE, Bool.false_eq_true, ↓reduceIte, length_chunkImpsLift,
            chunkImpsLiftIdx_eq_ite]
  have hFold : ComputableInPolyTime
      (fun r : QTy × ℕ ↦
        ((r.1.1.1.1.1.1.1.matrix.getD r.2 []).eraseDupsBy (· == ·)).foldl
          (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) l ↦
            let o := r.1.2 + 1 + st.1.length
            if decide (l.1 ∈ r.1.1.1.1.1.1.1.existVars) then
              let c := chunkImpsMem (lineAnts (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 r.1.1.2.1) (List.idxOf l.negFormula (lineAnts
                  (mresExtBase r.1.1.1.1.1.1.1) (r.1.1.1.1.1.1.1.univVars.length + 1)
                  (r.1.1.1.1.1.1.2.length + 2) r.1.1.1.2 r.1.1.2.1)) o
              (st.1 ++ c, st.2 ++ [o + c.length - 1])
            else
              let j := r.1.1.1.1.1.1.1.univVars.idxOf l.1
              let e := mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 j (if l.2 then 0 else 1)
              let Γ := lineAnts (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 r.1.1.2.1
              let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
              let iMem := o + cMem.length - 1
              let iExt := findExtLineIdx r.1.1.1.1.1.2 e
              let o2 := o + cMem.length
              let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
              let iLExt := chunkImpsLiftIdx Γ iExt o2
              let o3 := o2 + cExt.length
              let cApp := if l.2 then
                chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                  (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                  (Proposition.neg (.atom l.1)) iMem iLExt o3
                else chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                  (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                  (.atom l.1) iMem iLExt o3
              let c := cMem ++ cExt ++ cApp
              (st.1 ++ c, st.2 ++ [o + c.length - 1])) ([], []))
      encAx (encPair (encList encQBFeFregeEntry) (encList encNat)) :=
    (computableInPolyTime_foldl_chunkOpt (f := axStepFn)
      (eraseDupsByWithInput (r := fun _ a b ↦ a == b) hA
        (beq (fst (encPair encAx (encPair encNat encBool)) (encPair encNat encBool)).snd'
          (snd (encPair encAx (encPair encNat encBool)) (encPair encNat encBool))))
      (const [])
      (binary_add.comp ((hOff.comp (fst encQ encNat)).prod (const 1))) hFoldStep
      ⟨fun r ↦ 35 * (encList encFormula (lineAnts (mresExtBase r.1.1.1.1.1.1.1)
        (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
        r.1.1.1.2 r.1.1.2.1)).length + axConstBound,
      (((PolyBounded.const 35).mul
        ((hΓ.comp (fst encQ encNat)).polyBounded_length)).add (.const axConstBound)),
      fun r o idxs l _ ↦ by
        dsimp only [axStepFn]
        set Γr := lineAnts (mresExtBase r.1.1.1.1.1.1.1)
          (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
          r.1.1.1.2 r.1.1.2.1
        have hΓle : Γr.length ≤ (encList encFormula Γr).length := length_le_encList_sys _ _
        by_cases hE : decide (l.1 ∈ r.1.1.1.1.1.1.1.existVars) = true
        · simp only [hE, ↓reduceIte, axConstBound]
          have := length_chunkImpsMem_le Γr (Γr.idxOf l.negFormula) o
          exact ⟨by omega,
            fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩
          simp only [List.length_append, length_chunkImpsLift, axConstBound]
          have h1 := length_chunkImpsMem_le Γr
            (Γr.idxOf (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
              (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
              r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) (if l.2 then 0 else 1))))) o
          cases hl2 : l.2 <;> simp only [hl2, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
          · have h2 := length_chunkApplySchema2_le Γr schemaConstTrue
              ![.atom l.1, .atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 1)]
              (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 1)))
              (formulaIff (.atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 1)) Proposition.verum)
              (.atom l.1)
            refine (Nat.add_le_add (Nat.add_le_add h1 le_rfl) (h2 _ _ _)).trans ?_; omega
          · have h2 := length_chunkApplySchema2_le Γr schemaConstFalse
              ![.atom l.1, .atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 0)]
              (formulaIff (.atom l.1) (.atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 0)))
              (formulaIff (.atom (mresExtId (mresExtBase r.1.1.1.1.1.1.1)
                (r.1.1.1.1.1.1.1.univVars.length + 1) (r.1.1.1.1.1.1.2.length + 2)
                r.1.1.1.2 (r.1.1.1.1.1.1.1.univVars.idxOf l.1) 0)) ⊥)
              (Proposition.neg (.atom l.1))
            refine (Nat.add_le_add (Nat.add_le_add h1 le_rfl) (h2 _ _ _)).trans ?_
            omega⟩).of_enc_eq
      fun r ↦ by
        apply congrArg (encPair (encList encQBFeFregeEntry) (encList encNat))
        refine foldl_congr_step_sys _ _ (fun st l ↦ ?_) _ _
        dsimp only [Function.comp_apply, axStepFn]
        by_cases hE : decide (l.1 ∈ r.1.1.1.1.1.1.1.existVars) = true
        · simp only [hE, ↓reduceIte]
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]
  have hoL := binary_add.comp
    ((binary_add.comp ((hOff.comp (fst encQ encNat)).prod (const 1))).prod
      (polyTime_efLen hFold.fst'))
  have hcLift := computableInPolyTime_chunkImpsLift.comp
    ((((hΓ.comp (fst encQ encNat)).prod hClForm).prod
      (hOff.comp (fst encQ encNat))).prod hoL)
  have hiLift := (((listIsEmpty' encFormula).comp (hΓ.comp (fst encQ encNat))).ite'
    (hOff.comp (fst encQ encNat))
    (binary_sub.comp ((binary_add.comp (hoL.prod (binary_mul.comp ((const 2).prod
      (unary_to_binary.comp ((length_list encFormula).comp (hΓ.comp (fst encQ encNat)))))))).prod
      (const 1))))
  have hoE := binary_add.comp (hoL.prod (polyTime_efLen hcLift))
  have hcElim := computableInPolyTime_chunkImpsElim.comp
    ((((((hΓ.comp (fst encQ encNat)).prod (polyTime_clauseAnts.comp hA)).prod
      (const .falsum)).prod hiLift).prod hFold.snd').prod hoE)
  exact ((listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp (hcHyp.prod hFold.fst')).prod hcLift)).prod
      hcElim)).of_enc_eq fun r ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    have hDef : chunkPhase1Step r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2
        r.1.1.1.2 (r.1.1.2.1, .axiomIdx r.2) r.1.2 =
      let Φ := r.1.1.1.1.1.1.1; let ls := r.1.1.1.1.1.1.2; let ls0 := r.1.1.1.1.1.2
      let i := r.1.1.1.2; let L := r.1.1.2.1; let aIdx := r.2; let off := r.1.2
      let Γ := lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i L
      let A := Φ.matrix.getD aIdx []
      let (cArgs, args) := (A.eraseDupsBy (· == ·)).foldl
        (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) l ↦
          let o := off + 1 + st.1.length
          if decide (l.1 ∈ Φ.existVars) then
            let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o
            (st.1 ++ c, st.2 ++ [o + c.length - 1])
          else
            let j := Φ.univVars.idxOf l.1
            let e := mresExtId (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i j
              (if l.2 then 0 else 1)
            let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
            let iMem := o + cMem.length - 1
            let iExt := findExtLineIdx ls0 e
            let o2 := o + cMem.length
            let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
            let iLExt := chunkImpsLiftIdx Γ iExt o2
            let o3 := o2 + cExt.length
            let cApp := if l.2 then
              chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                (Proposition.neg (.atom l.1)) iMem iLExt o3
              else chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                (.atom l.1) iMem iLExt o3
            let c := cMem ++ cExt ++ cApp
            (st.1 ++ c, st.2 ++ [o + c.length - 1])) ([], [])
      let oL := off + 1 + cArgs.length
      let cLift := chunkImpsLift Γ (clauseToFormula A) off oL
      [(clauseToFormula A, .hyp aIdx)] ++ cArgs ++ cLift ++
        chunkImpsElim Γ (clauseAnts A) ⊥ (chunkImpsLiftIdx Γ off oL) args (oL + cLift.length) :=
      rfl
    rw [hDef]
    dsimp only [Function.comp_apply]
    rcases (List.foldl _ ([], []) _) with ⟨cArgs, args⟩
    dsimp only
    simp only [chunkImpsLiftIdx_eq_ite]
    rfl

private theorem polyTime_phase1Ls :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.1.1.1.2) encPhase1Q (encList encMResEntry) :=
  (fst encPhase1Q1 encNat).fst'.fst'.fst'.fst'.snd'

private theorem polyTime_phase1Ls0 :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.1.1.2) encPhase1Q (encList encQBFeFregeEntry) :=
  (fst encPhase1Q1 encNat).fst'.fst'.fst'.snd'

private theorem polyTime_phase1Idxs :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.1.2) encPhase1Q (encList encNat) :=
  (fst encPhase1Q1 encNat).fst'.fst'.snd'

private theorem polyTime_phase1I :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.1.2) encPhase1Q encNat :=
  (fst encPhase1Q1 encNat).fst'.snd'

private theorem polyTime_phase1Entry :
    ComputableInPolyTime (fun q : Phase1Q ↦ q.1.2) encPhase1Q encMResEntry :=
  (fst encPhase1Q1 encNat).snd'

private theorem polyTime_phase1Base :
    ComputableInPolyTime (fun q : Phase1Q ↦ mresExtBase q.1.1.1.1.1.1) encPhase1Q encNat :=
  polyTime_mresExtBase.comp (fst encPhase1Q1 encNat).fst'.fst'.fst'.fst'.fst'

private theorem polyTime_chunkPhase1Step_weak :
    ComputableInPolyTime
      (fun r : Phase1Q × ((ℕ × ℕ) × Bool) ↦
        chunkPhase1Step r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2
          (r.1.1.2.1, .existWeak r.2.1.1 r.2.1.2 r.2.2) r.1.2)
      (encPair encPhase1Q (encPair (encPair encNat encNat) encBool))
      (encList encQBFeFregeEntry) := by
  have hQ := fst encPhase1Q (encPair (encPair encNat encNat) encBool)
  have hOff := (snd encPhase1Q1 encNat).comp hQ
  have hi1 := (snd encPhase1Q (encPair (encPair encNat encNat) encBool)).fst'.fst'
  have hL1 := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (polyTime_phase1Ls.comp hQ) hi1).fst'
  have hiF1 := listGetD_binary (encA := encNat) 0 (polyTime_phase1Idxs.comp hQ) hi1
  have hS := polyTime_chunkAllStratCopy.comp
    (((((((((polyTime_phase1Ls0.comp hQ).prod (polyTime_phase1LineAnts.comp hQ)).prod
      (polyTime_phase1Base.comp hQ)).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod (polyTime_phase1I.comp hQ)).prod hi1).prod
      (polyTime_phase1Entry.comp hQ).fst'.snd').prod (hL1.snd'.prod hOff))
  have hoC := binary_add.comp (hOff.prod (polyTime_efLen hS.fst'))
  have hC := polyTime_chunkAllClauseAnts.comp
    ((((polyTime_phase1LineAnts.comp hQ).prod hL1.fst').prod (const none)).prod hoC)
  have hoL := binary_add.comp (hoC.prod (polyTime_efLen hC.fst'))
  have hLF1 := polyTime_lineFormula.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi1).prod hL1)
  have hcLift := computableInPolyTime_chunkImpsLift.comp
    ((((polyTime_phase1LineAnts.comp hQ).prod hLF1).prod hiF1).prod hoL)
  have hiLift := (((listIsEmpty' encFormula).comp (polyTime_phase1LineAnts.comp hQ)).ite' hiF1
    (binary_sub.comp ((binary_add.comp (hoL.prod (binary_mul.comp ((const 2).prod
      (unary_to_binary.comp ((length_list encFormula).comp
        (polyTime_phase1LineAnts.comp hQ))))))).prod (const 1))))
  have hoE := binary_add.comp (hoL.prod (polyTime_efLen hcLift))
  have hLA1 := polyTime_lineAnts.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi1).prod hL1)
  have hcElim := computableInPolyTime_chunkImpsElim.comp
    ((((((polyTime_phase1LineAnts.comp hQ).prod hLA1).prod (const .falsum)).prod hiLift).prod
      ((listAppend encNat).comp (hS.snd'.prod hC.snd'))).prod hoE)
  exact ((listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp
      (((listAppend encQBFeFregeEntry).comp (hS.fst'.prod hC.fst')).prod hcLift)).prod
      hcElim)).of_enc_eq fun r ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    have hDef : chunkPhase1Step r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2
        r.1.1.1.2 (r.1.1.2.1, .existWeak r.2.1.1 r.2.1.2 r.2.2) r.1.2 =
      let Φ := r.1.1.1.1.1.1.1; let ls := r.1.1.1.1.1.1.2; let ls0 := r.1.1.1.1.1.2
      let lineIdxs := r.1.1.1.1.2; let i := r.1.1.1.2; let L := r.1.1.2.1
      let i₁ := r.2.1.1; let off := r.1.2
      let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
      let Γ := lineAnts base uLen idStride i L
      let L₁ := (ls.getD i₁ dummyMResEntry).1
      let iF₁ := lineIdxs.getD i₁ 0
      let (cS, argsS) := chunkAllStratCopy ls0 Γ base uLen idStride i i₁ L.2 L₁.2 off
      let (cC, argsC) := chunkAllClauseAnts Γ L₁.1 none (off + cS.length)
      let oL := off + cS.length + cC.length
      let cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁) iF₁ oL
      cS ++ cC ++ cLift ++ chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥
        (chunkImpsLiftIdx Γ iF₁ oL) (argsS ++ argsC) (oL + cLift.length) := rfl
    rw [hDef]
    dsimp only [Function.comp_apply]
    rcases chunkAllStratCopy _ _ _ _ _ _ _ _ _ _ with ⟨cS, argsS⟩; dsimp only
    rcases chunkAllClauseAnts _ _ _ _ with ⟨cC, argsC⟩; dsimp only
    simp only [chunkImpsLiftIdx_eq_ite]
    rfl

private abbrev Phase1ResIn : Type := Phase1Q × ((ℕ × ℕ) × ℕ)

private abbrev encPhase1ResIn : Phase1ResIn ↪ List Bool :=
  encPair encPhase1Q (encPair (encPair encNat encNat) encNat)

private def chunkResHalf1 (r : Phase1ResIn) : List (Formula ℕ × QBFeFregeStep) :=
  let Φ := r.1.1.1.1.1.1.1; let ls := r.1.1.1.1.1.1.2; let ls0 := r.1.1.1.1.1.2
  let lineIdxs := r.1.1.1.1.2; let i := r.1.1.1.2; let L := r.1.1.2.1; let off := r.1.2
  let i₁ := r.2.1.1; let i₂ := r.2.1.2; let piv := r.2.2
  let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
  let Γ := lineAnts base uLen idStride i L
  let L₁ := (ls.getD i₁ dummyMResEntry).1; let L₂ := (ls.getD i₂ dummyMResEntry).1
  let iF₁ := lineIdxs.getD i₁ 0
  let Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
  let cNegPiv := chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) off
  let o1 := off + cNegPiv.length
  let (cS1, argsS1) := chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv (o1 - 1)
    L₁.2 L₂.2 L.2 o1
  let (cC1, argsC1) := chunkAllClauseAnts Γ₁ L₁.1 none (o1 + cS1.length)
  let oL1 := o1 + cS1.length + cC1.length
  let cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁) iF₁ oL1
  cNegPiv ++ cS1 ++ cC1 ++ cLift1 ++
    chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥ (chunkImpsLiftIdx Γ₁ iF₁ oL1)
      (argsS1 ++ argsC1) (oL1 + cLift1.length)

private def chunkResMid (p : Phase1ResIn × ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let r := p.1; let oDne := p.2
  let Φ := r.1.1.1.1.1.1.1; let ls := r.1.1.1.1.1.1.2; let i := r.1.1.1.2
  let L := r.1.1.2.1; let piv := r.2.2
  let Γ := lineAnts (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i L
  let cDne : List (Formula ℕ × QBFeFregeStep) :=
    [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
  let oLDne := oDne + 1
  let cLDne := chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula oDne oLDne
  cDne ++ cLDne ++
    chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
      (chunkImpsLiftIdx Γ oDne oLDne) (oDne - 1) (oLDne + cLDne.length)

private def chunkResHalf2 (p : Phase1ResIn × ℕ) : List (Formula ℕ × QBFeFregeStep) :=
  let r := p.1; let o2 := p.2
  let Φ := r.1.1.1.1.1.1.1; let ls := r.1.1.1.1.1.1.2; let ls0 := r.1.1.1.1.1.2
  let lineIdxs := r.1.1.1.1.2; let i := r.1.1.1.2; let L := r.1.1.2.1
  let i₁ := r.2.1.1; let i₂ := r.2.1.2; let piv := r.2.2
  let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
  let Γ := lineAnts base uLen idStride i L
  let L₁ := (ls.getD i₁ dummyMResEntry).1; let L₂ := (ls.getD i₂ dummyMResEntry).1
  let iF₂ := lineIdxs.getD i₂ 0
  let iPiv := o2 - 1
  let (cS2, argsS2) := chunkResStrat2 ls0 Γ base uLen idStride i i₂ piv iPiv
    L₁.2 L₂.2 L.2 o2
  let (cC2, argsC2) := chunkAllClauseAnts Γ L₂.1 (some (piv, iPiv)) (o2 + cS2.length)
  let oL2 := o2 + cS2.length + cC2.length
  let cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂) iF₂ oL2
  cS2 ++ cC2 ++ cLift2 ++
    chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ (chunkImpsLiftIdx Γ iF₂ oL2)
      (argsS2 ++ argsC2) (oL2 + cLift2.length)

private theorem polyTime_chunkResHalf1 :
    ComputableInPolyTime chunkResHalf1 encPhase1ResIn (encList encQBFeFregeEntry) := by
  have hQ := fst encPhase1Q (encPair (encPair encNat encNat) encNat)
  have hOff := (snd encPhase1Q1 encNat).comp hQ
  have hi1 := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).fst'.fst'
  have hi2 := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).fst'.snd'
  have hpiv := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).snd'
  have hL1 := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (polyTime_phase1Ls.comp hQ) hi1).fst'
  have hL2 := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (polyTime_phase1Ls.comp hQ) hi2).fst'
  have hiF1 := listGetD_binary (encA := encNat) 0 (polyTime_phase1Idxs.comp hQ) hi1
  have hNegPiv := polyTime_neg.comp (polyTime_atom.comp hpiv)
  have hΓ1 := (listAppend encFormula).comp
    ((polyTime_phase1LineAnts.comp hQ).prod ((cons encFormula).comp (hNegPiv.prod (const []))))
  have hLift1Len := binary_mul.comp
    ((const 2).prod (unary_to_binary.comp ((length_list encFormula).comp hΓ1)))
  have hcNegPiv := computableInPolyTime_chunkImpsMem.comp
    ((hΓ1.prod (idxOfWithInput hΓ1 hNegPiv)).prod hOff)
  have ho1 := binary_add.comp (hOff.prod (polyTime_efLen hcNegPiv))
  have hiNegPiv := binary_sub.comp (ho1.prod (const 1))
  have hS1 := polyTime_chunkResStrat1.comp
    (((((((((((polyTime_phase1Ls0.comp hQ).prod hΓ1).prod (polyTime_phase1Base.comp hQ)).prod
      (polyTime_phase1ULen.comp hQ)).prod (polyTime_phase1Stride.comp hQ)).prod
      (polyTime_phase1I.comp hQ)).prod hi1).prod hpiv).prod hiNegPiv).prod
      hL1.snd').prod ((hL2.snd'.prod (polyTime_phase1Entry.comp hQ).fst'.snd').prod ho1))
  have hoC1 := binary_add.comp (ho1.prod (polyTime_efLen hS1.fst'))
  have hC1 := polyTime_chunkAllClauseAnts.comp (((hΓ1.prod hL1.fst').prod (const none)).prod hoC1)
  have hoL1 := binary_add.comp (hoC1.prod (polyTime_efLen hC1.fst'))
  have hLF1 := polyTime_lineFormula.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi1).prod hL1)
  have hcLift1 := computableInPolyTime_chunkImpsLift.comp (((hΓ1.prod hLF1).prod hiF1).prod hoL1)
  have hiLift1 := (((listIsEmpty' encFormula).comp hΓ1).ite' hiF1
    (binary_sub.comp ((binary_add.comp (hoL1.prod hLift1Len)).prod (const 1))))
  have hoE1 := binary_add.comp (hoL1.prod (polyTime_efLen hcLift1))
  have hLA1 := polyTime_lineAnts.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi1).prod hL1)
  have hcElim1 := computableInPolyTime_chunkImpsElim.comp
    ((((((hΓ1.prod hLA1).prod (const .falsum)).prod hiLift1).prod
      ((listAppend encNat).comp (hS1.snd'.prod hC1.snd'))).prod hoE1))
  have hApp := listAppend encQBFeFregeEntry
  exact (hApp.comp ((hApp.comp ((hApp.comp
    ((hApp.comp (hcNegPiv.prod hS1.fst')).prod hC1.fst')).prod hcLift1)).prod
    hcElim1)).of_enc_eq fun r ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    dsimp only [chunkResHalf1, Function.comp_apply]
    rcases chunkResStrat1 _ _ _ _ _ _ _ _ _ _ _ _ _ with ⟨cS1, argsS1⟩; dsimp only
    rcases chunkAllClauseAnts _ _ _ _ with ⟨cC1, argsC1⟩; dsimp only
    simp only [chunkImpsLiftIdx_eq_ite]
    rfl

private theorem polyTime_chunkResMid :
    ComputableInPolyTime chunkResMid (encPair encPhase1ResIn encNat)
      (encList encQBFeFregeEntry) := by
  have hR := fst encPhase1ResIn encNat
  have hoDne := snd encPhase1ResIn encNat
  have hQ := (fst encPhase1Q (encPair (encPair encNat encNat) encNat)).comp hR
  have hpiv := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).snd'.comp hR
  have hΓ' := polyTime_phase1LineAnts.comp hQ
  have haPiv := polyTime_atom.comp hpiv
  have hNNPiv := polyTime_neg.comp (polyTime_neg.comp haPiv)
  have hDneF := polyTime_imp.comp (hNNPiv.prod haPiv)
  have hcDne := (cons encQBFeFregeEntry).comp
    ((hDneF.prod (polyTime_dneStep.comp haPiv)).prod (const []))
  have hoLDne := binary_add.comp (hoDne.prod (const 1))
  have hcLDne := computableInPolyTime_chunkImpsLift.comp
    (((hΓ'.prod hDneF).prod hoDne).prod hoLDne)
  have hLiftLen := binary_mul.comp
    ((const 2).prod (unary_to_binary.comp ((length_list encFormula).comp hΓ')))
  have hiLDne := (((listIsEmpty' encFormula).comp hΓ').ite' hoDne
    (binary_sub.comp ((binary_add.comp (hoLDne.prod hLiftLen)).prod (const 1))))
  have hiNNPiv := binary_sub.comp (hoDne.prod (const 1))
  have hoMpPiv := binary_add.comp (hoLDne.prod (polyTime_efLen hcLDne))
  have hcMpPiv := computableInPolyTime_chunkImpsMp.comp
    (((((hΓ'.prod hNNPiv).prod haPiv).prod hiLDne).prod hiNNPiv).prod hoMpPiv)
  exact ((listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp (hcDne.prod hcLDne)).prod hcMpPiv)).of_enc_eq fun p ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    dsimp only [chunkResMid, Function.comp_apply]
    simp only [FregeAxiomTag.formula_dne, chunkImpsLiftIdx_eq_ite]

private theorem polyTime_chunkResHalf2 :
    ComputableInPolyTime chunkResHalf2 (encPair encPhase1ResIn encNat)
      (encList encQBFeFregeEntry) := by
  have hR := fst encPhase1ResIn encNat
  have ho2 := snd encPhase1ResIn encNat
  have hQ := (fst encPhase1Q (encPair (encPair encNat encNat) encNat)).comp hR
  have hi1 := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).fst'.fst'.comp hR
  have hi2 := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).fst'.snd'.comp hR
  have hpiv := (snd encPhase1Q (encPair (encPair encNat encNat) encNat)).snd'.comp hR
  have hL1 := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (polyTime_phase1Ls.comp hQ) hi1).fst'
  have hL2 := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (polyTime_phase1Ls.comp hQ) hi2).fst'
  have hiF2 := listGetD_binary (encA := encNat) 0 (polyTime_phase1Idxs.comp hQ) hi2
  have hΓ' := polyTime_phase1LineAnts.comp hQ
  have hLiftLen := binary_mul.comp
    ((const 2).prod (unary_to_binary.comp ((length_list encFormula).comp hΓ')))
  have hiPiv := binary_sub.comp (ho2.prod (const 1))
  have hS2 := polyTime_chunkResStrat2.comp
    (((((((((((polyTime_phase1Ls0.comp hQ).prod hΓ').prod (polyTime_phase1Base.comp hQ)).prod
      (polyTime_phase1ULen.comp hQ)).prod (polyTime_phase1Stride.comp hQ)).prod
      (polyTime_phase1I.comp hQ)).prod hi2).prod hpiv).prod hiPiv).prod
      hL1.snd').prod ((hL2.snd'.prod (polyTime_phase1Entry.comp hQ).fst'.snd').prod ho2))
  have hoC2 := binary_add.comp (ho2.prod (polyTime_efLen hS2.fst'))
  have hC2 := polyTime_chunkAllClauseAnts.comp
    (((hΓ'.prod hL2.fst').prod ((optionSome (encPair encNat encNat)).comp
      (hpiv.prod hiPiv))).prod hoC2)
  have hoL2 := binary_add.comp (hoC2.prod (polyTime_efLen hC2.fst'))
  have hLF2 := polyTime_lineFormula.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi2).prod hL2)
  have hcLift2 := computableInPolyTime_chunkImpsLift.comp (((hΓ'.prod hLF2).prod hiF2).prod hoL2)
  have hiLift2 := (((listIsEmpty' encFormula).comp hΓ').ite' hiF2
    (binary_sub.comp ((binary_add.comp (hoL2.prod hLiftLen)).prod (const 1))))
  have hoE2 := binary_add.comp (hoL2.prod (polyTime_efLen hcLift2))
  have hLA2 := polyTime_lineAnts.comp
    (((((polyTime_phase1Base.comp hQ).prod (polyTime_phase1ULen.comp hQ)).prod
      (polyTime_phase1Stride.comp hQ)).prod hi2).prod hL2)
  have hcElim2 := computableInPolyTime_chunkImpsElim.comp
    ((((((hΓ'.prod hLA2).prod (const .falsum)).prod hiLift2).prod
      ((listAppend encNat).comp (hS2.snd'.prod hC2.snd'))).prod hoE2))
  have hApp := listAppend encQBFeFregeEntry
  exact (hApp.comp ((hApp.comp ((hApp.comp (hS2.fst'.prod hC2.fst')).prod hcLift2)).prod
    hcElim2)).of_enc_eq fun p ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    dsimp only [chunkResHalf2, Function.comp_apply]
    rcases chunkResStrat2 _ _ _ _ _ _ _ _ _ _ _ _ _ with ⟨cS2, argsS2⟩; dsimp only
    rcases chunkAllClauseAnts _ _ _ _ with ⟨cC2, argsC2⟩; dsimp only
    simp only [chunkImpsLiftIdx_eq_ite]
    rfl

private theorem polyTime_chunkPhase1Step_res :
    ComputableInPolyTime
      (fun r : Phase1ResIn ↦
        chunkPhase1Step r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2
          (r.1.1.2.1, .res r.2.1.1 r.2.1.2 r.2.2) r.1.2)
      encPhase1ResIn (encList encQBFeFregeEntry) := by
  have hOff := (snd encPhase1Q1 encNat).comp
    (fst encPhase1Q (encPair (encPair encNat encNat) encNat))
  have hc1 := polyTime_chunkResHalf1
  have hoDne := binary_add.comp (hOff.prod (polyTime_efLen hc1))
  have hcMid := polyTime_chunkResMid.comp ((id' (encIn := encPhase1ResIn)).prod hoDne)
  have ho2 := binary_add.comp (hoDne.prod (polyTime_efLen hcMid))
  have hc2 := polyTime_chunkResHalf2.comp ((id' (encIn := encPhase1ResIn)).prod ho2)
  exact ((listAppend encQBFeFregeEntry).comp
    (((listAppend encQBFeFregeEntry).comp (hc1.prod hcMid)).prod hc2)).of_enc_eq fun r ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    rcases r with ⟨⟨⟨⟨⟨⟨⟨Φ, ls⟩, ls0⟩, lineIdxs⟩, i⟩, ⟨L, _⟩⟩, off⟩, ⟨⟨i₁, i₂⟩, piv⟩⟩
    dsimp only [Function.comp_apply, id]
    have hDef : chunkPhase1Step Φ ls ls0 lineIdxs i (L, .res i₁ i₂ piv) off =
      let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
      let Γ := lineAnts base uLen idStride i L
      let L₁ := (ls.getD i₁ dummyMResEntry).1; let L₂ := (ls.getD i₂ dummyMResEntry).1
      let iF₁ := lineIdxs.getD i₁ 0; let iF₂ := lineIdxs.getD i₂ 0
      let Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
      let cNegPiv := chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) off
      let o1 := off + cNegPiv.length
      let rS1 := chunkResStrat1 ls0 Γ₁ base uLen idStride i i₁ piv (o1 - 1) L₁.2 L₂.2 L.2 o1
      let rC1 := chunkAllClauseAnts Γ₁ L₁.1 none (o1 + rS1.1.length)
      let oL1 := o1 + rS1.1.length + rC1.1.length
      let cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁) iF₁ oL1
      let oE1 := oL1 + cLift1.length
      let cElim1 := chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥
        (chunkImpsLiftIdx Γ₁ iF₁ oL1) (rS1.2 ++ rC1.2) oE1
      let oDne := oE1 + cElim1.length
      let cDne : List (Formula ℕ × QBFeFregeStep) :=
        [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
      let oLDne := oDne + 1
      let cLDne := chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula oDne oLDne
      let oMpPiv := oLDne + cLDne.length
      let cMpPiv := chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
        (chunkImpsLiftIdx Γ oDne oLDne) (oDne - 1) oMpPiv
      let o2 := oMpPiv + cMpPiv.length
      let rS2 := chunkResStrat2 ls0 Γ base uLen idStride i i₂ piv (o2 - 1) L₁.2 L₂.2 L.2 o2
      let rC2 := chunkAllClauseAnts Γ L₂.1 (some (piv, o2 - 1)) (o2 + rS2.1.length)
      let oL2 := o2 + rS2.1.length + rC2.1.length
      let cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂) iF₂ oL2
      let cElim2 := chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥
        (chunkImpsLiftIdx Γ iF₂ oL2) (rS2.2 ++ rC2.2) (oL2 + cLift2.length)
      cNegPiv ++ rS1.1 ++ rC1.1 ++ cLift1 ++ cElim1 ++ cDne ++ cLDne ++ cMpPiv ++
        rS2.1 ++ rC2.1 ++ cLift2 ++ cElim2 := rfl
    rw [hDef]
    dsimp only [chunkResHalf1, chunkResMid, chunkResHalf2]
    rcases chunkResStrat1 _ _ _ _ _ _ _ _ _ _ _ _ _ with ⟨cS1, argsS1⟩; dsimp only
    rcases chunkAllClauseAnts _ _ _ _ with ⟨cC1, argsC1⟩; dsimp only
    simp only [List.length_append, List.length_singleton, List.append_assoc, ← Nat.add_assoc]

private theorem chunkPhase1Step_univWeak_eq_existWeak (Φ : PCNF) (ls : List (MResLine × MResStep))
    (ls0 : List (Formula ℕ × QBFeFregeStep)) (lineIdxs : List ℕ) (i : ℕ) (L : MResLine)
    (i₁ u : ℕ) (b : Bool) (off : ℕ) :
    chunkPhase1Step Φ ls ls0 lineIdxs i (L, .univWeak i₁ u b) off =
      chunkPhase1Step Φ ls ls0 lineIdxs i (L, .existWeak i₁ u b) off := rfl

private theorem polyTime_chunkPhase1Step :
    ComputableInPolyTime
      (fun q : Phase1Q ↦
        chunkPhase1Step q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      encPhase1Q (encList encQBFeFregeEntry) := by
  have hEntry := (fst encPhase1Q1 encNat).snd'
  have hStepSum : ComputableInPolyTime (fun q ↦ q.1.2.2.toSum) encPhase1Q encMResStepSum :=
    ((id' (encIn := encMResStep)).of_enc_eq (encD := encMResStepSum) fun _ ↦ rfl).comp hEntry.snd'
  let encR := encPair (encPair encNat encNat) encNat
  let encW := encPair (encPair encNat encNat) encBool
  let encB2 := encSum encW encW
  let encB1 := encSum encR encB2
  have hRes := polyTime_chunkPhase1Step_res.comp
    ((fst (encPair encPhase1Q encB1) encR).fst'.prod (snd (encPair encPhase1Q encB1) encR))
  have hWeak := polyTime_chunkPhase1Step_weak.comp
    ((fst (encPair (encPair encPhase1Q encB1) encB2) encW).fst'.fst'.prod
      (snd (encPair (encPair encPhase1Q encB1) encB2) encW))
  exact (polyTime_sumElim hStepSum polyTime_chunkPhase1Step_ax
    (polyTime_sumElim (snd encPhase1Q encB1) hRes
      (polyTime_sumElim (snd (encPair encPhase1Q encB1) encB2) hWeak hWeak))).of_enc_eq fun q ↦ by
    apply congrArg (encList encQBFeFregeEntry)
    rcases q with ⟨⟨⟨⟨⟨⟨Φ, ls⟩, ls0⟩, lineIdxs⟩, i⟩, ⟨L, st⟩⟩, off⟩
    cases st with
    | axiomIdx _ | res _ _ _ | existWeak _ _ _ =>
      simp only [Function.comp_apply, MResStep.toSum_axiomIdx, MResStep.toSum_res,
        MResStep.toSum_existWeak, Sum.elim_inl, Sum.elim_inr]
    | univWeak i₁ u b =>
      simp only [Function.comp_apply, MResStep.toSum_univWeak, Sum.elim_inr]
      exact (chunkPhase1Step_univWeak_eq_existWeak Φ ls ls0 lineIdxs i L i₁ u b off).symm

private theorem polyTime_phase1Run :
    ComputableInPolyTime
      (fun p : (PCNF × List (MResLine × MResStep)) × List (Formula ℕ × QBFeFregeStep) ↦
        phase1Run p.1.1 p.1.2 p.2)
      (encPair (encPair encPCNF (encList encMResEntry)) (encList encQBFeFregeEntry))
      (encPair (encList encQBFeFregeEntry) (encList encNat)) := by
  let encIn := encPair (encPair encPCNF (encList encMResEntry)) (encList encQBFeFregeEntry)
  let p1StepFn := fun (p : (PCNF × List (MResLine × MResStep)) × List (Formula ℕ × QBFeFregeStep))
      (o : ℕ) (idxs : List ℕ) (item : (MResLine × MResStep) × ℕ) ↦
    let c := chunkPhase1Step p.1.1 p.1.2 p.2 idxs item.2 item.1 o
    (c, some (o + c.length - 1))
  let encQ1 := encPair (encPair encIn encNat) (encList encNat)
  let encQ2 := encPair encMResEntry encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × ((MResLine × MResStep) × ℕ) ↦
        p1StepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encQ1 encQ2)
      (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    have hP := (fst encQ1 encQ2).fst'.fst'; have hO := (fst encQ1 encQ2).fst'.snd'
    have hIdxs := (fst encQ1 encQ2).snd'; have hIt := snd encQ1 encQ2
    have hC := polyTime_chunkPhase1Step.comp
      ((((((hP.fst'.prod hP.snd').prod hIdxs).prod (unary_to_binary.comp hIt.snd')).prod
        hIt.fst').prod hO))
    exact (hC.prod ((optionSome encNat).comp (binary_sub.comp ((binary_add.comp (hO.prod
      (unary_to_binary.comp ((length_list encQBFeFregeEntry).comp hC)))).prod
        (const 1))))).of_enc_eq fun q ↦ by
      apply congrArg (encPair (encList encQBFeFregeEntry) (encOption encNat))
      dsimp only [p1StepFn, Function.comp_apply]
  refine (computableInPolyTime_foldl_chunkOpt (f := p1StepFn)
    ((zipIdx encMResEntry).comp (fst (encPair encPCNF (encList encMResEntry))
      (encList encQBFeFregeEntry)).snd')
    (snd (encPair encPCNF (encList encMResEntry)) (encList encQBFeFregeEntry))
    (const 0) hstep ?_).of_enc_eq fun p ↦ by
      apply congrArg (encPair (encList encQBFeFregeEntry) (encList encNat))
      refine foldl_congr_step_sys _ _ (fun st item ↦ ?_) _ _
      dsimp only [p1StepFn]; rw [Nat.zero_add]
  let C1 : ℕ := (dagEquivStepLenBound + 90 + phase1StepConst) * 4 + 2000 + phase1StepConst
  refine ⟨fun p ↦ C1 * (((encPair encPCNF (encList encMResEntry) p.1).length + 1) *
      ((encPair encPCNF (encList encMResEntry) p.1).length + 1)), ?_,
    fun p o idxs item hmem ↦ ?_⟩
  · have hN : PolyBounded (fun p ↦ (encIn p).length)
        (fun p ↦ (encPair encPCNF (encList encMResEntry) p.1).length + 1) :=
      ((fst (encPair encPCNF (encList encMResEntry))
        (encList encQBFeFregeEntry)).polyBounded_length).add (.const 1)
    exact (PolyBounded.const C1).mul (hN.mul hN)
  · dsimp only [p1StepFn]
    have hlen := length_chunkPhase1Step_le p.1.1 p.1.2 p.2 idxs item.2 item.1 o
      (by dsimp only [Function.comp_apply] at hmem
          rcases item with ⟨x, k⟩; obtain ⟨_, hlt, hx⟩ := List.mem_zipIdx hmem
          rw [hx]; exact List.getElem_mem (by omega))
    have hBnd : (chunkPhase1Step p.1.1 p.1.2 p.2 idxs item.2 item.1 o).length ≤
        C1 * (((encPair encPCNF (encList encMResEntry) p.1).length + 1) *
          ((encPair encPCNF (encList encMResEntry) p.1).length + 1)) := by
      set M := (encPair encPCNF (encList encMResEntry) p.1).length + 1
      have hM : 1 ≤ M := Nat.succ_pos _
      dsimp only [C1] at *
      change _ ≤ M * (dagEquivStepLenBound * M + 90 * M + phase1StepConst) * 4 +
        2000 * M ^ 2 + phase1StepConst at hlen
      rw [pow_two] at hlen
      have h1 : M * (dagEquivStepLenBound * M + 90 * M + phase1StepConst) * 4 +
          2000 * (M * M) + phase1StepConst ≤
          ((dagEquivStepLenBound + 90 + phase1StepConst) * 4 + 2000 + phase1StepConst) *
            (M * M) := by
        have hA : M * phase1StepConst ≤ phase1StepConst * (M * M) := by
          rw [Nat.mul_comm M phase1StepConst]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_self M)
        have hB : phase1StepConst ≤ phase1StepConst * (M * M) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hM hM)
        have hL : M * (dagEquivStepLenBound * M + 90 * M + phase1StepConst) * 4 =
            4 * dagEquivStepLenBound * (M * M) + 360 * (M * M) +
              4 * (M * phase1StepConst) := by ring
        have hR : ((dagEquivStepLenBound + 90 + phase1StepConst) * 4 + 2000 + phase1StepConst) *
              (M * M) =
            4 * dagEquivStepLenBound * (M * M) + 360 * (M * M) +
              4 * (phase1StepConst * (M * M)) + 2000 * (M * M) +
              phase1StepConst * (M * M) := by ring
        linarith
      exact hlen.trans h1
    exact ⟨hBnd, fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩

private theorem polyTime_phase2Run :
    ComputableInPolyTime
      (fun p : ((PCNF × List (MResLine × MResStep)) × List (Formula ℕ × QBFeFregeStep)) × ℕ ↦
        phase2Run p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encPCNF (encList encMResEntry))
        (encList encQBFeFregeEntry)) encNat)
      (encList encQBFeFregeEntry) := by
  let encIn0 := encPair encPCNF (encList encMResEntry)
  let encIn1 := encPair encIn0 (encList encQBFeFregeEntry)
  let encIn := encPair encIn1 encNat
  have hBase := polyTime_mresExtBase.comp (fst encIn1 encNat).fst'.fst'
  have hULen := binary_add.comp ((unary_to_binary.comp ((length_list encNat).comp
    (PCNF.computableInPolyTime_univVars.comp (fst encIn1 encNat).fst'.fst'))).prod (const 1))
  have hStride := binary_add.comp ((unary_to_binary.comp ((length_list encMResEntry).comp
    (fst encIn1 encNat).fst'.snd')).prod (const 2))
  have hLastIdx := binary_sub.comp ((unary_to_binary.comp ((length_list encMResEntry).comp
    (fst encIn1 encNat).fst'.snd')).prod (const 1))
  have hLlast := (listGetD_binary (encA := encMResEntry) dummyMResEntry
    (fst encIn1 encNat).fst'.snd' hLastIdx).fst'
  have hPairs := polyTime_stratAntPairs.comp
    (((((hBase.prod hULen).prod hStride).prod hLastIdx).prod hLlast.snd'))
  let p2StepFn := fun (p : ((PCNF × List (MResLine × MResStep)) ×
      List (Formula ℕ × QBFeFregeStep)) × ℕ) (o : ℕ) (idxs : List ℕ) (item : (ℕ × ℕ) × ℕ) ↦
    let curIdx := idxs.reverse.headD p.2
    let u := item.1.1; let s := item.1.2; let k := item.2
    let base := mresExtBase p.1.1.1; let uLen := p.1.1.1.univVars.length + 1
    let idStride := p.1.1.2.length + 2
    let Llast := (p.1.1.2.getD (p.1.1.2.length - 1) dummyMResEntry).1
    let pairs := stratAntPairs base uLen idStride (p.1.1.2.length - 1) Llast.2
    let pref := (pairs.take k).map fun r ↦ formulaIff (.atom r.1) (.atom r.2)
    let fT := imps pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
    let fF := imps pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥)
    let cSc := instSchema schemaUnivElim ![.atom s] (o + 2)
    let iSc := o + 2 + cSc.length - 1
    let oL := o + 2 + cSc.length
    let cL := chunkImpsLift pref (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
      (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)) iSc oL
    let iL := chunkImpsLiftIdx pref iSc oL
    let oM1 := oL + cL.length
    let cM1 := chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
      (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) iL o oM1
    let iM1 := oM1 + cM1.length - 1
    let oM2 := oM1 + cM1.length
    let cM2 := chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
      iM1 (o + 1) oM2
    let c := [(fT, .univRed curIdx u true), (fF, .univRed curIdx u false)] ++
      cSc ++ cL ++ cM1 ++ cM2
    (c, some (o + c.length - 1))
  let encQ1 := encPair (encPair encIn encNat) (encList encNat)
  let encQ2 := encPair (encPair encNat encNat) encUnary
  let encQ := encPair encQ1 encQ2
  have hstep : ComputableInPolyTime
      (fun q : ((_ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦ p2StepFn q.1.1.1 q.1.1.2 q.1.2 q.2)
      encQ (encPair (encList encQBFeFregeEntry) (encOption encNat)) := by
    have hP := (fst encQ1 encQ2).fst'.fst'; have hO := (fst encQ1 encQ2).fst'.snd'
    have hIdxs := (fst encQ1 encQ2).snd'; have hIt := snd encQ1 encQ2
    have hCurIdx := listHeadDWithInput ((listReverse encNat).comp hIdxs) hP.snd'
    have hU := hIt.fst'.fst'; have hS := hIt.fst'.snd'; have hK := hIt.snd'
    have hPref := polyTime_map (listTakeWithInput (hPairs.comp hP) hK)
      (polyTime_iff.comp ((polyTime_atom.comp (snd encQ (encPair encNat encNat)).fst').prod
        (polyTime_atom.comp (snd encQ (encPair encNat encNat)).snd')))
    have hPrefLen := unary_to_binary.comp ((length_list encFormula).comp hPref)
    have hLiftLen := binary_mul.comp ((const 2).prod hPrefLen)
    have hMpLen := binary_add.comp ((const 7).prod (binary_mul.comp ((const 10).prod hPrefLen)))
    have haS := polyTime_atom.comp hS
    have hIffT := polyTime_iff.comp ((const (formulaBool true)).prod haS)
    have hIffF := polyTime_iff.comp ((const (formulaBool false)).prod haS)
    have hImpT := polyTime_imp.comp (hIffT.prod (const .falsum))
    have hImpF := polyTime_imp.comp (hIffF.prod (const .falsum))
    have hFT := computableInPolyTime_imps.comp (hPref.prod hImpT)
    have hFF := computableInPolyTime_imps.comp (hPref.prod hImpF)
    have hUR (b : Bool) := polyTime_univRedStep.comp ((hCurIdx.prod hU).prod (const b))
    have hcUR := (cons encQBFeFregeEntry).comp ((hFT.prod (hUR true)).prod
      ((cons encQBFeFregeEntry).comp ((hFF.prod (hUR false)).prod (const []))))
    have hoSc := binary_add.comp (hO.prod (const 2))
    have hcSc := polyTime_instSchemaUnivElim.comp (haS.prod hoSc)
    have hoL := binary_add.comp (hoSc.prod (const schemaUnivElim.length))
    have hiSc := binary_sub.comp (hoL.prod (const 1))
    have hGoalF := polyTime_imp.comp (hImpT.prod (polyTime_imp.comp (hImpF.prod (const .falsum))))
    have hcL := computableInPolyTime_chunkImpsLift.comp (((hPref.prod hGoalF).prod hiSc).prod hoL)
    have hiL := (((listIsEmpty' encFormula).comp hPref).ite' hiSc
      (binary_sub.comp ((binary_add.comp (hoL.prod hLiftLen)).prod (const 1))))
    have hoM1 := binary_add.comp (hoL.prod hLiftLen)
    have hcM1 := computableInPolyTime_chunkImpsMp.comp
      (((((hPref.prod hImpT).prod (polyTime_imp.comp (hImpF.prod (const .falsum)))).prod hiL).prod
        hO).prod hoM1)
    have hoM2 := binary_add.comp (hoM1.prod hMpLen)
    have hiM1 := binary_sub.comp (hoM2.prod (const 1))
    have hcM2 := computableInPolyTime_chunkImpsMp.comp
      (((((hPref.prod hImpF).prod (const .falsum)).prod hiM1).prod
        (binary_add.comp (hO.prod (const 1)))).prod hoM2)
    have hApp := listAppend encQBFeFregeEntry
    have hC := hApp.comp ((hApp.comp ((hApp.comp ((hApp.comp (hcUR.prod hcSc)).prod hcL)).prod
      hcM1)).prod hcM2)
    have hCLen := binary_add.comp ((binary_add.comp ((binary_add.comp ((binary_add.comp
      ((const 2).prod (const schemaUnivElim.length))).prod hLiftLen)).prod hMpLen)).prod hMpLen)
    exact (hC.prod ((optionSome encNat).comp (binary_sub.comp ((binary_add.comp (hO.prod
      hCLen)).prod (const 1))))).of_enc_eq fun q ↦ by
        apply congrArg (encPair (encList encQBFeFregeEntry) (encOption encNat))
        dsimp only [p2StepFn, Function.comp_apply]
        simp only [List.length_append, List.length_cons, List.length_nil, length_instSchema,
          length_chunkImpsLift, length_chunkImpsMp, chunkImpsLiftIdx_eq_ite]
        rfl
  have hfold := computableInPolyTime_foldl_chunkOpt (f := p2StepFn)
    ((listReverse (encPair (encPair encNat encNat) encUnary)).comp
      ((zipIdx (encPair encNat encNat)).comp hPairs))
    (fst encIn1 encNat).snd' (const 0) hstep
    ⟨fun p ↦ 22 * (encIn p).length + (schemaUnivElim.length + 20),
      ((PolyBounded.const 22).mul PolyBounded.self).add (.const (schemaUnivElim.length + 20)),
      fun p o idxs item _ ↦ by
        dsimp only [p2StepFn]
        set pairs := stratAntPairs (mresExtBase p.1.1.1) (p.1.1.1.univVars.length + 1)
          (p.1.1.2.length + 2) (p.1.1.2.length - 1)
          (p.1.1.2.getD (p.1.1.2.length - 1) dummyMResEntry).1.2
        have hpLen : pairs.length ≤ (encIn p).length := by
          have h1 := length_stratAntPairs_le (mresExtBase p.1.1.1) (p.1.1.1.univVars.length + 1)
            (p.1.1.2.length + 2) (p.1.1.2.length - 1)
            (p.1.1.2.getD (p.1.1.2.length - 1) dummyMResEntry).1.2
          have hlsN : (encList encMResEntry p.1.1.2).length ≤ (encIn p).length := by
            simp only [encIn, encIn1, encIn0, length_encPair]; omega
          have h2 : (p.1.1.2.getD (p.1.1.2.length - 1) dummyMResEntry).1.2.length ≤
              (encIn p).length := by
            by_cases hk : p.1.1.2.length - 1 < p.1.1.2.length
            · rw [List.getD_eq_getElem _ _ hk]
              have hE := (length_mem_le_encList_sys encMResEntry (List.getElem_mem hk)).trans hlsN
              have hM := length_le_encList_sys (encPair encNat encMergeMap)
                (p.1.1.2[p.1.1.2.length - 1]).1.2
              simp only [length_encMResEntry, length_encMResLine] at hE; omega
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; simp
          dsimp only [pairs]; omega
        simp only [List.length_append, List.length_cons, List.length_nil, length_chunkImpsLift,
          length_chunkImpsMp, length_instSchema, List.length_map, List.length_take]
        exact ⟨by omega, fun idx hidx ↦ Or.inl (by simp only [Option.some.injEq] at hidx; omega)⟩⟩
  refine ((fst (encList encQBFeFregeEntry) (encList encNat)).comp hfold).of_enc_eq fun p ↦ ?_
  apply congrArg (encList encQBFeFregeEntry)
  have haux : ∀ (l : List ((ℕ × ℕ) × ℕ)) (acc : List (Formula ℕ × QBFeFregeStep)) (idxs : List ℕ),
      (l.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) item ↦
        let r := p2StepFn p (0 + st.1.length) st.2 item
        (st.1 ++ r.1, match r.2 with | none => st.2 | some idx => st.2 ++ [idx])) (acc, idxs)).1 =
      (l.foldl (fun (st : List (Formula ℕ × QBFeFregeStep) × ℕ) item ↦
        let (a, cIdx) := st; let ((u, s), k) := item
        let pairs := stratAntPairs (mresExtBase p.1.1.1) (p.1.1.1.univVars.length + 1)
          (p.1.1.2.length + 2) (p.1.1.2.length - 1)
          (p.1.1.2.getD (p.1.1.2.length - 1) dummyMResEntry).1.2
        let pref := (pairs.take k).map fun q ↦ formulaIff (.atom q.1) (.atom q.2)
        let fT := imps pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
        let fF := imps pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥)
        let cSc := instSchema schemaUnivElim ![.atom s] (a.length + 2)
        let iSc := a.length + 2 + cSc.length - 1
        let oL := a.length + 2 + cSc.length
        let cL := chunkImpsLift pref (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
          (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)) iSc oL
        let iL := chunkImpsLiftIdx pref iSc oL
        let oM1 := oL + cL.length
        let cM1 := chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
          (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) iL a.length oM1
        let iM1 := oM1 + cM1.length - 1
        let oM2 := oM1 + cM1.length
        let cM2 := chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
          iM1 (a.length + 1) oM2
        let acc' := a ++ [(fT, .univRed cIdx u true), (fF, .univRed cIdx u false)] ++
          cSc ++ cL ++ cM1 ++ cM2
        (acc', acc'.length - 1)) (acc, idxs.reverse.headD p.2)).1 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons item t ih =>
      intro acc idxs
      rcases item with ⟨⟨u, s⟩, k⟩
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only [p2StepFn]
      rw [Nat.zero_add, ih]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.headD_cons, List.length_append, List.append_assoc, Nat.add_assoc]
  exact (haux _ p.1.2 []).symm

/-! ### Polynomial-time Chew–Slivovsky translator, `qbfEFrege`, and p-simulations -/

/-- Polynomial-time computability of the Chew–Slivovsky translator `mResToQBFeFrege`. -/
theorem computableInPolyTime_mResToQBFeFrege :
    ComputableInPolyTime (fun p : PCNF × List (MResLine × MResStep) ↦ mResToQBFeFrege p.1 p.2)
      (encPair encPCNF (encList encMResEntry)) (encList encQBFeFregeEntry) := by
  have h0 := polyTime_phase0Lines
  let encP := encPair encPCNF (encList encMResEntry)
  have h1 := polyTime_phase1Run.comp ((id' (encIn := encP)).prod h0)
  have hLast := listGetD_binary (encA := encNat) 0 h1.snd'
    (binary_sub.comp ((unary_to_binary.comp ((length_list encMResEntry).comp
      (snd encPCNF (encList encMResEntry)))).prod (const 1)))
  exact (polyTime_phase2Run.comp (((id' (encIn := encP)).prod h1.fst').prod hLast)).of_enc_eq
    fun _ ↦ rfl

/-- Refutational completeness of `QBF-eFrege` on `FalsePCNF`. -/
theorem complete_checkQBFeFregeDerivB (Φ : PCNF) (hΦ : Φ ∈ FalsePCNF) :
    ∃ ls : List (Formula ℕ × QBFeFregeStep), checkQBFeFregeDerivB Φ ls = true := by
  obtain ⟨ls, hls⟩ := complete_checkMResDerivB .bothWeak Φ hΦ
  exact ⟨mResToQBFeFrege Φ ls, valid_mResToQBFeFrege Φ ls hls⟩

/-- Cook–Reckhow QBF refutation system for Extended Frege with Universal Reduction
(`QBF-eFrege`). -/
@[expose]
def qbfEFrege : QBFProofSystem :=
  ofCertChecker pcnfDecoder (Decoder.list qbfEFregeEntryDecoder)
    (fun p ↦ checkQBFeFregeDerivB p.1 p.2) computableInPolyTime_checkQBFeFregeDerivB
    sound_checkQBFeFregeDerivB complete_checkQBFeFregeDerivB falseEmptyPCNF_mem_FalsePCNF

/-- `QBF-eFrege` p-simulates `M-ResW_{∃∀}` (Chew–Slivovsky 2022; Mahajan–Sood 2024, Theorem 6.1). -/
theorem psimulates_qbfEFrege_mResWEU : qbfEFrege.PSimulates mResWEU :=
  psimulates_ofCertChecker_of_translate pcnfDecoder (Decoder.list mresEntryDecoder)
    (Decoder.list qbfEFregeEntryDecoder) _ _ _ _ _ _ _ _ _
    (fun p ↦ mResToQBFeFrege p.1 p.2) computableInPolyTime_mResToQBFeFrege
    fun _ _ h ↦ valid_mResToQBFeFrege _ _ h

/-- `QBF-eFrege` p-simulates `M-ResW_∃`. -/
theorem psimulates_qbfEFrege_mResWE : qbfEFrege.PSimulates mResWE :=
  psimulates_qbfEFrege_mResWEU.trans psimulates_mResWEU_mResWE

/-- `QBF-eFrege` p-simulates `M-ResW_∀`. -/
theorem psimulates_qbfEFrege_mResWU : qbfEFrege.PSimulates mResWU :=
  psimulates_qbfEFrege_mResWEU.trans psimulates_mResWEU_mResWU

/-- `QBF-eFrege` p-simulates `M-Res`. -/
theorem psimulates_qbfEFrege_mRes : qbfEFrege.PSimulates mRes :=
  psimulates_qbfEFrege_mResWE.trans psimulates_mResWE_mRes

/-- `QBF-eFrege` p-simulates `Reg-M-Res`. -/
theorem psimulates_qbfEFrege_regMRes : qbfEFrege.PSimulates regMRes :=
  psimulates_qbfEFrege_mRes.trans psimulates_mRes_regMRes

/-- `QBF-eFrege` p-simulates `Reg-M-ResW_∀`. -/
theorem psimulates_qbfEFrege_regMResWU : qbfEFrege.PSimulates regMResWU :=
  psimulates_qbfEFrege_mResWU.trans psimulates_mResWU_regMResWU

end PrenexQBF
end PaperLib
