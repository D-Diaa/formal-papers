module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationSteps
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Chew–Slivovsky Simulation Soundness (`M-ResW_{∃∀} → QBF-eFrege`)

This module proves Phase 1 line-by-line soundness (`isQBFeFregeDeriv_phase1Run`) and end-to-end
refutational soundness (`valid_mResToQBFeFrege`) of the Chew–Slivovsky translator
`mResToQBFeFrege` defined in `PaperLib.Computability.ProofComplexity.ExtendedFrege.SimulationSteps`,
all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.isQBFeFregeDeriv_phase1Run`: Phase 1 soundness.
* `PaperLib.PrenexQBF.valid_mResToQBFeFrege`: every valid `M-ResW_{∃∀}` refutation of `Φ`
  translates to a valid `QBF-eFrege` refutation of `Φ`.

## References

* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
* M. Mahajan and G. Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in
  Computer Science* 20(3):22:1–22:25, 2024, doi:10.46298/lmcs-20(3:22)2024.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Computability.ProofComplexity.ExtendedFrege

private theorem st_append_chunkPhase1Step_weak (Φ : PCNF)
    (ls : List (MResLine × MResStep)) (ls0 st1 : List (Formula ℕ × QBFeFregeStep))
    (lineIdxs : List ℕ) (m i₁ : ℕ) (Lm : MResLine) (step : MResStep)
    (hstep : (∃ x b, step = .existWeak i₁ x b) ∨ (∃ u₀ b, step = .univWeak i₁ u₀ b)) :
    let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
    let Γ := lineAnts base uLen idStride m Lm; let L₁ := (ls.getD i₁ dummyMResEntry).1
    let resS := chunkAllStratCopy ls0 Γ base uLen idStride m i₁ Lm.2 L₁.2 st1.length
    let resC := chunkAllClauseAnts Γ L₁.1 none (st1 ++ resS.1).length
    let iL := chunkImpsLiftIdx Γ (lineIdxs.getD i₁ 0) ((st1 ++ resS.1) ++ resC.1).length
    let cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁)
      (lineIdxs.getD i₁ 0) ((st1 ++ resS.1) ++ resC.1).length
    st1 ++ chunkPhase1Step Φ ls ls0 lineIdxs m (Lm, step) st1.length =
      (((st1 ++ resS.1) ++ resC.1) ++ cLift) ++
        chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥ iL (resS.2 ++ resC.2)
          (((st1 ++ resS.1) ++ resC.1) ++ cLift).length := by
  have hc : chunkPhase1Step Φ ls ls0 lineIdxs m (Lm, step) st1.length =
      let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
      let Γ := lineAnts base uLen idStride m Lm; let L₁ := (ls.getD i₁ dummyMResEntry).1
      let iF₁ := lineIdxs.getD i₁ 0
      let rS := chunkAllStratCopy ls0 Γ base uLen idStride m i₁ Lm.2 L₁.2 st1.length
      let rC := chunkAllClauseAnts Γ L₁.1 none (st1.length + rS.1.length)
      let oL := st1.length + rS.1.length + rC.1.length
      let cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁) iF₁ oL
      let iLift := chunkImpsLiftIdx Γ iF₁ oL
      rS.1 ++ rC.1 ++ cLift ++
        chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥ iLift (rS.2 ++ rC.2)
          (oL + cLift.length) := by
    rcases hstep with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  dsimp only; rw [hc]; dsimp only
  simp only [List.length_append, List.append_assoc, ← Nat.add_assoc]

private theorem st_append_chunkPhase1Step_res (Φ : PCNF)
    (ls : List (MResLine × MResStep)) (ls0 st1 : List (Formula ℕ × QBFeFregeStep))
    (lineIdxs : List ℕ) (m i₁ i₂ piv : ℕ) (Lm : MResLine) :
    let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
    let Γ := lineAnts base uLen idStride m Lm; let L₁ := (ls.getD i₁ dummyMResEntry).1
    let L₂ := (ls.getD i₂ dummyMResEntry).1; let Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
    let sNP := st1 ++ chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) st1.length
    let resS1 := chunkResStrat1 ls0 Γ₁ base uLen idStride m i₁ piv (sNP.length - 1)
      L₁.2 L₂.2 Lm.2 sNP.length
    let resC1 := chunkAllClauseAnts Γ₁ L₁.1 none (sNP ++ resS1.1).length
    let iL1 := chunkImpsLiftIdx Γ₁ (lineIdxs.getD i₁ 0) ((sNP ++ resS1.1) ++ resC1.1).length
    let cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁)
      (lineIdxs.getD i₁ 0) ((sNP ++ resS1.1) ++ resC1.1).length
    let sE1 := (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1) ++
      chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥ iL1 (resS1.2 ++ resC1.2)
        (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1).length
    let sDne := sE1 ++ [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
    let iLDne := chunkImpsLiftIdx Γ sE1.length sDne.length
    let sLDne := sDne ++
      chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula sE1.length sDne.length
    let sPiv := sLDne ++ chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
      iLDne (sE1.length - 1) sLDne.length
    let resS2 := chunkResStrat2 ls0 Γ base uLen idStride m i₂ piv (sPiv.length - 1)
      L₁.2 L₂.2 Lm.2 sPiv.length
    let resC2 := chunkAllClauseAnts Γ L₂.1 (some (piv, sPiv.length - 1)) (sPiv ++ resS2.1).length
    let iL2 := chunkImpsLiftIdx Γ (lineIdxs.getD i₂ 0) ((sPiv ++ resS2.1) ++ resC2.1).length
    let cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂)
      (lineIdxs.getD i₂ 0) ((sPiv ++ resS2.1) ++ resC2.1).length
    st1 ++ chunkPhase1Step Φ ls ls0 lineIdxs m (Lm, .res i₁ i₂ piv) st1.length =
      (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2) ++
        chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iL2 (resS2.2 ++ resC2.2)
          (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length := by
  have hc : chunkPhase1Step Φ ls ls0 lineIdxs m (Lm, .res i₁ i₂ piv) st1.length =
      let base := mresExtBase Φ; let uLen := Φ.univVars.length + 1; let idStride := ls.length + 2
      let Γ := lineAnts base uLen idStride m Lm; let L₁ := (ls.getD i₁ dummyMResEntry).1
      let L₂ := (ls.getD i₂ dummyMResEntry).1; let iF₁ := lineIdxs.getD i₁ 0
      let iF₂ := lineIdxs.getD i₂ 0; let Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
      let cNegPiv := chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) st1.length
      let o1 := st1.length + cNegPiv.length
      let rS1 := chunkResStrat1 ls0 Γ₁ base uLen idStride m i₁ piv (o1 - 1) L₁.2 L₂.2 Lm.2 o1
      let rC1 := chunkAllClauseAnts Γ₁ L₁.1 none (o1 + rS1.1.length)
      let oL1 := o1 + rS1.1.length + rC1.1.length
      let cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁) iF₁ oL1
      let iLift1 := chunkImpsLiftIdx Γ₁ iF₁ oL1; let oE1 := oL1 + cLift1.length
      let cElim1 := chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥ iLift1
        (rS1.2 ++ rC1.2) oE1
      let oDne := oE1 + cElim1.length
      let cDne : List (Formula ℕ × QBFeFregeStep) :=
        [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
      let oLDne := oDne + 1
      let cLDne := chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula oDne oLDne
      let iLDne := chunkImpsLiftIdx Γ oDne oLDne; let oMpPiv := oLDne + cLDne.length
      let cMpPiv := chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv))) (.atom piv)
        iLDne (oDne - 1) oMpPiv
      let o2 := oMpPiv + cMpPiv.length
      let rS2 := chunkResStrat2 ls0 Γ base uLen idStride m i₂ piv (o2 - 1) L₁.2 L₂.2 Lm.2 o2
      let rC2 := chunkAllClauseAnts Γ L₂.1 (some (piv, o2 - 1)) (o2 + rS2.1.length)
      let oL2 := o2 + rS2.1.length + rC2.1.length
      let cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂) iF₂ oL2
      let iLift2 := chunkImpsLiftIdx Γ iF₂ oL2; let oE2 := oL2 + cLift2.length
      let cElim2 := chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iLift2
        (rS2.2 ++ rC2.2) oE2
      cNegPiv ++ rS1.1 ++ rC1.1 ++ cLift1 ++ cElim1 ++ cDne ++ cLDne ++ cMpPiv ++
        rS2.1 ++ rC2.1 ++ cLift2 ++ cElim2 := rfl
  dsimp only; rw [hc]; dsimp only
  simp only [List.length_append, List.length_singleton, List.append_assoc, ← Nat.add_assoc]

/-- Soundness of Phase 1: after `phase1Run`, every line `i < ls.length` has its canonical formula
`lineFormula ... i L_i` at `lineIdxs[i]`, and `ls1` ends with `lineFormula ... (ls.length - 1)`. -/
theorem isQBFeFregeDeriv_phase1Run {Φ : PCNF} {ls : List (MResLine × MResStep)}
    (hwf : Φ.WellFormed) (hderiv : IsMResDeriv .bothWeak Φ ls) :
    let ls0 := phase0Lines Φ ls
    let (ls1, lineIdxs) := phase1Run Φ ls ls0
    IsQBFeFregeDeriv Φ ls1 ∧ (∃ ext, ls1 = ls0 ++ ext) ∧
      ∃ hlen : lineIdxs.length = ls.length,
        (∀ (i : ℕ) (hi : i < ls.length),
          lineIdxs[i]'(hlen ▸ hi) < ls1.length ∧
          (ls1.getD (lineIdxs[i]'(hlen ▸ hi)) (.falsum, .hyp 0)).1 =
            lineFormula (mresExtBase Φ) (Φ.univVars.length + 1) (ls.length + 2) i (ls[i]).1) ∧
        (ls ≠ [] → lineIdxs.getD (ls.length - 1) 0 = ls1.length - 1) := by
  set base := mresExtBase Φ
  set uLen := Φ.univVars.length + 1
  set idStride := ls.length + 2
  set ls0 := phase0Lines Φ ls
  obtain ⟨hd0, _, hExt0⟩ := isQBFeFregeDeriv_phase0Lines hwf hderiv
  -- Helper: given `lsCur` extending `ls0`, `hExt0` gives lookup for any `(i, j, id, nd)` in `ls`.
  have hExtOf : ∀ {lsCur : List (Formula ℕ × QBFeFregeStep)},
      (∃ ext, lsCur = ls0 ++ ext) →
      ∀ (i : ℕ) (hi : i < ls.length) (j : ℕ) (hj : j < Φ.univVars.length)
        (r : ℕ) (ns : List (ℕ × MergeNode)),
      ((ls[i]).1.2.getD j (0, .trivial)) = (Φ.univVars[j], .dag r ns) →
      ∀ p ∈ ns,
        let e := mresExtId base uLen idStride i j p.1
        findExtLineIdx ls0 e < lsCur.length ∧
        (lsCur.getD (findExtLineIdx ls0 e) (.falsum, .hyp 0)).1 =
          formulaIff (.atom e) (mergeNodeFormula base uLen idStride i j p.2) := by
    rintro lsCur ⟨ext, rfl⟩ i hi j hj r ns hget ⟨id, nd⟩ hnd
    obtain ⟨hk, hEq, _⟩ := hExt0 i hi j hj r ns id nd hget hnd
    exact ⟨Nat.lt_of_lt_of_le hk (by rw [List.length_append]; exact Nat.le_add_right _ _),
      by rw [getD_append_left hk]; exact hEq⟩
  let stepFn (st : List (Formula ℕ × QBFeFregeStep) × List ℕ) (p : (MResLine × MResStep) × ℕ) :=
    let c := chunkPhase1Step Φ ls ls0 st.2 p.2 p.1 st.1.length
    (st.1 ++ c, st.2 ++ [st.1.length + c.length - 1])
  have hinv : ∀ (m : ℕ) (hm : m ≤ ls.length),
      let st := (ls.zipIdx.take m).foldl stepFn (ls0, [])
      IsQBFeFregeDeriv Φ st.1 ∧ (∃ ext, st.1 = ls0 ++ ext) ∧
      ∃ hlen : st.2.length = m,
        (∀ (i : ℕ) (hi : i < m),
          st.2[i]'(hlen ▸ hi) < st.1.length ∧
          (st.1.getD (st.2[i]'(hlen ▸ hi)) (.falsum, .hyp 0)).1 =
            lineFormula base uLen idStride i (ls[i]'(hi.trans_le hm)).1) ∧
        (0 < m → st.2.getD (m - 1) 0 = st.1.length - 1) := by
    intro m hm
    induction m with
    | zero => exact ⟨hd0, ⟨[], by simp⟩, rfl, fun _ hi ↦ by omega, fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hd, ⟨ext, hExtEq⟩, hlen, hF, _⟩ := ih (Nat.le_of_succ_le hm)
      have hmLt : m < ls.length := hm
      have htake : ls.zipIdx.take (m + 1) = ls.zipIdx.take m ++ [(ls[m], m)] := by
        rw [List.take_succ_eq_append_getElem (by simp [hmLt])]; simp
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (ls.zipIdx.take m).foldl stepFn (ls0, [])
      change st.1 = ls0 ++ ext at hExtEq
      change st.2.length = m at hlen
      have hStep := hderiv (ls[m], m) (by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hmLt])
      have hWfM := hderiv.lineWfB hmLt
      obtain ⟨-, -, hKeysM, hMapsWfM⟩ := mresLineWfB_eq_true_iff.1 hWfM
      have hLenM : (ls[m]).1.2.length = Φ.univVars.length := by
        have := congrArg List.length hKeysM; simpa using this
      have hKeyM : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
          ((ls[m]).1.2.getD j (0, .trivial)).1 = Φ.univVars[j] := fun j hj ↦ by
        rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)]
        have := congrArg (fun l ↦ l[j]?) hKeysM
        simpa [hj, hLenM ▸ hj] using this
      -- Prove soundness of `chunkPhase1Step` for `ls[m]`!
      set cChunk := chunkPhase1Step Φ ls ls0 st.2 m ls[m] st.1.length
      have hChunk : IsQBFeFregeDeriv Φ (st.1 ++ cChunk) ∧ 0 < cChunk.length ∧
          ((st.1 ++ cChunk).getD ((st.1 ++ cChunk).length - 1) (.falsum, .hyp 0)).1 =
            lineFormula base uLen idStride m (ls[m]).1 := by
        have hcDef : cChunk = chunkPhase1Step Φ ls ls0 st.2 m ls[m] st.1.length := rfl
        clear_value cChunk
        subst hcDef
        rcases hlm : ls[m] with ⟨Lm, step⟩
        rw [hlm] at hStep hKeysM hMapsWfM hLenM hKeyM
        dsimp only at hStep hKeysM hMapsWfM hLenM hKeyM ⊢
        set Γ := lineAnts base uLen idStride m Lm
        have hStratMem : ∀ (j : ℕ) (hj : j < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
            Lm.2.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) →
            formulaIff (.atom Φ.univVars[j]) (.atom (mresExtId base uLen idStride m j r)) ∈ Γ :=
          fun j hj r ns hget ↦ by
            refine List.mem_append_left _ (List.mem_map.2 ⟨(Φ.univVars[j],
              mresExtId base uLen idStride m j r), ?_, rfl⟩)
            refine List.mem_flatMap.2 ⟨(Lm.2[j]'(hLenM ▸ hj), j), ?_, ?_⟩
            · simp [List.mem_zipIdx_iff_getElem?]
            · rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at hget; simp [hget]
        cases step with
        | axiomIdx aIdx =>
          rw [checkMResStepB_axiomIdx] at hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hStep
          obtain ⟨-, ⟨haLt, hNonTaut⟩, hLmEq⟩ := hStep
          set A := Φ.matrix.getD aIdx []
          have hHyp : IsQBFeFregeDeriv Φ (st.1 ++ [(clauseToFormula A, QBFeFregeStep.hyp aIdx)]) ∧
              ((st.1 ++ [(clauseToFormula A, QBFeFregeStep.hyp aIdx)]).getD st.1.length
                (.falsum, .hyp 0)).1 = clauseToFormula A := by
            refine ⟨hd.append_step (by rw [checkQBFeFregeStepB_hyp]; simp [A, haLt]), ?_⟩
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
          obtain ⟨hdH, hgH⟩ := hHyp
          set sH := st.1 ++ [(clauseToFormula A, QBFeFregeStep.hyp aIdx)]
          -- Fold over `A.eraseDupsBy (· == ·)` to prove `imps Γ l.negFormula` for each `l`.
          set dsA := A.eraseDupsBy (· == ·)
          let stepA (acc : List (Formula ℕ × QBFeFregeStep) × List ℕ) (l : Literal ℕ) :=
            let o := st.1.length + 1 + acc.1.length
            if decide (l.1 ∈ Φ.existVars) then
              let c := chunkImpsMem Γ (Γ.idxOf l.negFormula) o
              (acc.1 ++ c, acc.2 ++ [o + c.length - 1])
            else
              let j := Φ.univVars.idxOf l.1
              let e := mresExtId base uLen idStride m j (if l.2 then 0 else 1)
              let cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e))) o
              let iMem := o + cMem.length - 1
              let iExt := findExtLineIdx ls0 e
              let o2 := o + cMem.length
              let cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2))) iExt o2
              let iLExt := chunkImpsLiftIdx Γ iExt o2
              let o3 := o2 + cExt.length
              let cApp :=
                if l.2 then
                  chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                    (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                    (Proposition.neg (.atom l.1)) iMem iLExt o3
                else
                  chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                    (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                    (.atom l.1) iMem iLExt o3
              let c := cMem ++ cExt ++ cApp
              (acc.1 ++ c, acc.2 ++ [o + c.length - 1])
          have hAinv : ∀ (k : ℕ) (hk : k ≤ dsA.length),
              let res := (dsA.take k).foldl stepA ([], [])
              IsQBFeFregeDeriv Φ (sH ++ res.1) ∧ ∃ hlen : res.2.length = k,
              ∀ (r : ℕ) (hr : r < k),
                res.2[r]'(hlen ▸ hr) < (sH ++ res.1).length ∧
                ((sH ++ res.1).getD (res.2[r]'(hlen ▸ hr)) (.falsum, .hyp 0)).1 =
                  imps Γ (dsA[r]'(hr.trans_le hk)).negFormula := by
            intro k hk
            induction k with
            | zero => exact ⟨by simpa using hdH, rfl, fun _ hr ↦ by omega⟩
            | succ k ihk =>
              obtain ⟨hdA, hlenA, hgetA⟩ := ihk (Nat.le_of_succ_le hk)
              have hkLt : k < dsA.length := hk
              rw [List.take_succ_eq_append_getElem hkLt, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
              set res := (dsA.take k).foldl stepA ([], [])
              set l := dsA[k]
              have hlA : l ∈ A := mem_eraseDupsBy_beq.1 (List.getElem_mem hkLt)
              have hsHLen : (sH ++ res.1).length = st.1.length + 1 + res.1.length := by
                simp only [sH, List.length_append, List.length_singleton]
              dsimp only [stepA]
              by_cases hlE : l.1 ∈ Φ.existVars
              · simp only [decide_eq_true hlE, ↓reduceIte]
                have hlMem : l.negFormula ∈ Γ := by
                  refine List.mem_append_right _ (mem_clauseAnts_iff ?_)
                  rw [hLmEq, axiomMResLine_fst]
                  exact mem_eraseDupsBy_beq.2 (List.mem_filter.2 ⟨hlA, decide_eq_true hlE⟩)
                have hidxLt := List.idxOf_lt_length_of_mem hlMem
                obtain ⟨hd2, hlen2, h2⟩ := isQBFeFregeDeriv_append_chunkImpsMem hdA Γ hidxLt
                rw [List.getElem_idxOf hidxLt, hsHLen] at h2
                rw [hsHLen] at hd2
                rw [List.append_assoc] at hd2 h2
                refine ⟨hd2, by simp [hlenA], fun r hr ↦ ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
                · rw [List.getElem_append_left (by omega)]
                  obtain ⟨h1, hg1⟩ := hgetA r hlt
                  exact ⟨by dsimp only [res] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
                    by rw [← List.append_assoc, getD_append_left h1]; exact hg1⟩
                · simp only [List.getElem_append_right (by omega : res.2.length ≤ r),
                    List.getElem_singleton]
                  refine ⟨by simp [sH]; omega, ?_⟩
                  have : st.1.length + 1 + res.1.length + (chunkImpsMem Γ (Γ.idxOf l.negFormula)
                      (st.1.length + 1 + res.1.length)).length - 1 =
                      (sH ++ (res.1 ++ chunkImpsMem Γ (Γ.idxOf l.negFormula)
                        (st.1.length + 1 + res.1.length))).length - 1 := by simp [sH]; omega
                  rw [this]; exact h2
              · simp only [decide_eq_false hlE, Bool.false_eq_true, ↓reduceIte]
                have hlV : l.1 ∈ Φ.vars := hwf.2.2.2 l.1 (CNF.mem_vars.2 ⟨A, by
                  dsimp only [A]; rw [List.getD_eq_getElem _ _ haLt]; exact List.getElem_mem haLt,
                  l.2, hlA⟩)
                have hlU : l.1 ∈ Φ.univVars :=
                  (PCNF.mem_vars_iff_exist_or_univ.1 hlV).resolve_left hlE
                set j := Φ.univVars.idxOf l.1
                have hjU : j < Φ.univVars.length := List.idxOf_lt_length_of_mem hlU
                have hjEq : Φ.univVars[j] = l.1 := List.getElem_idxOf hjU
                set e := mresExtId base uLen idStride m j (if l.2 then 0 else 1)
                have hMapJ : Lm.2.getD j (0, .trivial) =
                    (Φ.univVars[j], MergeMap.mkConst (!l.2)) := by
                  rw [List.getD_eq_getElem _ _ (hLenM ▸ hjU)]
                  have h1 : Lm.2[j]'(hLenM ▸ hjU) =
                      (if decide ((l.1, true) ∈ A) then (l.1, MergeMap.mkConst false)
                       else if decide ((l.1, false) ∈ A) then (l.1, MergeMap.mkConst true)
                       else (l.1, .trivial)) := by
                    simp [hLmEq, axiomMResLine_snd, hjEq]
                  rw [h1, hjEq]
                  rcases l with ⟨u, _ | _⟩
                  · have hnt : (u, true) ∉ A := fun hT ↦
                      mresClauseNonTautB_eq_true_iff.1 hNonTaut (u, false) hlA hT
                    simp [hlA, hnt]
                  · simp [hlA]
                have hDagJ : Lm.2.getD j (0, .trivial) =
                    (Φ.univVars[j], .dag (if l.2 then 0 else 1)
                      [((if l.2 then 0 else 1), .const (!l.2))]) := by
                  rw [hMapJ]; cases l.2 <;> rfl
                have hMemIff : formulaIff (.atom l.1) (.atom e) ∈ Γ := by
                  simpa [hjEq, e] using hStratMem j hjU _ _ hDagJ
                have hidxLt := List.idxOf_lt_length_of_mem hMemIff
                obtain ⟨hd1, hlen1, h1⟩ := isQBFeFregeDeriv_append_chunkImpsMem hdA Γ hidxLt
                rw [List.getElem_idxOf hidxLt, hsHLen] at h1
                rw [hsHLen] at hd1
                set cMem := chunkImpsMem Γ (Γ.idxOf (formulaIff (.atom l.1) (.atom e)))
                  (st.1.length + 1 + res.1.length)
                have hiMem : ((sH ++ res.1) ++ cMem).length - 1 <
                    ((sH ++ res.1) ++ cMem).length := by
                  rw [hsHLen] at hlen1; simp only [cMem, List.length_append]; omega
                obtain ⟨hiExt0, hExtEq0⟩ := hExtOf (lsCur := (sH ++ res.1) ++ cMem)
                    (by simp only [sH, hExtEq, List.append_assoc]; exact ⟨_, rfl⟩)
                    m hmLt j hjU _ _ (by rw [hlm]; exact hDagJ)
                    ((if l.2 then 0 else 1), .const (!l.2)) (by simp)
                obtain ⟨hd2, hlen2, hiLExt, h2⟩ := isQBFeFregeDeriv_append_chunkImpsLift hd1 Γ
                  (formulaIff (.atom e) (formulaBool (!l.2))) hiExt0 hExtEq0
                set iLExt := chunkImpsLiftIdx Γ (findExtLineIdx ls0 e)
                  ((sH ++ res.1) ++ cMem).length
                set cExt := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2)))
                  (findExtLineIdx ls0 e) ((sH ++ res.1) ++ cMem).length
                have hiMem' : ((sH ++ res.1) ++ cMem).length - 1 <
                    (((sH ++ res.1) ++ cMem) ++ cExt).length := by
                  simp only [List.length_append] at hiMem ⊢; omega
                have h1' : ((((sH ++ res.1) ++ cMem) ++ cExt).getD
                    (((sH ++ res.1) ++ cMem).length - 1) (.falsum, .hyp 0)).1 =
                    imps Γ (formulaIff (.atom l.1) (.atom e)) := by
                  rw [getD_append_left hiMem]; exact h1
                set cApp :=
                  if l.2 then
                    chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                      (Proposition.neg (.atom l.1)) (((sH ++ res.1) ++ cMem).length - 1) iLExt
                      (((sH ++ res.1) ++ cMem) ++ cExt).length
                  else
                    chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                      (.atom l.1) (((sH ++ res.1) ++ cMem).length - 1) iLExt
                      (((sH ++ res.1) ++ cMem) ++ cExt).length
                have hApp : IsQBFeFregeDeriv Φ ((((sH ++ res.1) ++ cMem) ++ cExt) ++ cApp) ∧
                    0 < cApp.length ∧
                    (((((sH ++ res.1) ++ cMem) ++ cExt) ++ cApp).getD
                      (((((sH ++ res.1) ++ cMem) ++ cExt) ++ cApp).length -
                        1) (.falsum, .hyp 0)).1 =
                      imps Γ l.negFormula := by
                  cases hlb : l.2 with
                  | true =>
                    have hfb : formulaBool (!l.2) = ⊥ := by rw [hlb]; rfl
                    have hneg : l.negFormula = Proposition.neg (.atom l.1) := by
                      unfold Literal.negFormula; rw [hlb]; rfl
                    have h2'' : ((((sH ++ res.1) ++ cMem) ++ cExt).getD iLExt (.falsum,
                        .hyp 0)).1 = imps Γ (formulaIff (.atom e) ⊥) := by
                      dsimp only [cExt, iLExt]; rw [← hfb]; exact h2
                    have hRes := isQBFeFregeDeriv_append_chunkApplySchema2 hd2 Γ
                      checkSchemaB_schemaConstFalse ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                      (Proposition.neg (.atom l.1)) rfl hiMem' hiLExt h1' h2''
                    have hcApp : cApp = chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                        (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                        (Proposition.neg (.atom l.1)) (((sH ++ res.1) ++ cMem).length - 1) iLExt
                        (((sH ++ res.1) ++ cMem) ++ cExt).length := by
                      dsimp only [cApp]; exact ite_eq_left_of_eq_true _ _ (eq_true hlb)
                    rw [hcApp, hneg]; exact hRes
                  | false =>
                    have hfb : formulaBool (!l.2) = Proposition.verum := by rw [hlb]; rfl
                    have hneg : l.negFormula = .atom l.1 := by
                      unfold Literal.negFormula; rw [hlb]; rfl
                    have h2'' : ((((sH ++ res.1) ++ cMem) ++ cExt).getD iLExt (.falsum,
                        .hyp 0)).1 = imps Γ (formulaIff (.atom e) Proposition.verum) := by
                      dsimp only [cExt, iLExt]; rw [← hfb]; exact h2
                    have hRes := isQBFeFregeDeriv_append_chunkApplySchema2 hd2 Γ
                      checkSchemaB_schemaConstTrue ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                      (.atom l.1) rfl hiMem' hiLExt h1' h2''
                    have hcApp : cApp = chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                        (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                        (.atom l.1) (((sH ++ res.1) ++ cMem).length - 1) iLExt
                        (((sH ++ res.1) ++ cMem) ++ cExt).length := by
                      dsimp only [cApp]
                      exact ite_eq_right_of_eq_false _ _ (eq_false (by rw [hlb]; decide))
                    rw [hcApp, hneg]; exact hRes
                obtain ⟨hd3, hc3Pos, h3⟩ := hApp
                set cExt' := chunkImpsLift Γ (formulaIff (.atom e) (formulaBool (!l.2)))
                  (findExtLineIdx ls0 e) (st.1.length + 1 + res.1.length + cMem.length)
                have hcExtEq : cExt' = cExt := by
                  dsimp only [cExt', cExt]; simp only [List.length_append, hsHLen]
                set cApp' :=
                  if l.2 then
                    chunkApplySchema2 Γ schemaConstFalse ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) ⊥)
                      (Proposition.neg (.atom l.1)) (st.1.length + 1 + res.1.length +
                        cMem.length - 1)
                      (chunkImpsLiftIdx Γ (findExtLineIdx ls0 e)
                        (st.1.length + 1 + res.1.length + cMem.length))
                      (st.1.length + 1 + res.1.length + cMem.length + cExt'.length)
                  else
                    chunkApplySchema2 Γ schemaConstTrue ![.atom l.1, .atom e]
                      (formulaIff (.atom l.1) (.atom e)) (formulaIff (.atom e) Proposition.verum)
                      (.atom l.1) (st.1.length + 1 + res.1.length + cMem.length - 1)
                      (chunkImpsLiftIdx Γ (findExtLineIdx ls0 e)
                        (st.1.length + 1 + res.1.length + cMem.length))
                      (st.1.length + 1 + res.1.length + cMem.length + cExt'.length)
                have hEqS' : sH ++ (res.1 ++ (cMem ++ cExt' ++ cApp')) =
                    (((sH ++ res.1) ++ cMem) ++ cExt) ++ cApp := by
                  rw [hcExtEq]
                  dsimp only [cApp, cApp', cExt, cExt', iLExt]
                  simp only [sH, List.length_append, List.length_singleton, List.append_assoc,
                    Nat.add_assoc]
                have hidxE : st.1.length + 1 + res.1.length + (cMem ++ cExt' ++ cApp').length - 1 =
                    ((((sH ++ res.1) ++ cMem) ++ cExt) ++ cApp).length - 1 := by
                  have hlenAll := congrArg List.length hEqS'
                  simp only [sH, List.length_append, List.length_singleton] at hlenAll ⊢
                  omega
                dsimp only [cMem, cExt', cApp'] at hEqS' hidxE ⊢
                rw [hEqS']
                refine ⟨hd3, by simp [hlenA], fun r hr ↦ ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
                · rw [List.getElem_append_left (by omega)]
                  obtain ⟨h1'', hg1''⟩ := hgetA r hlt
                  exact ⟨by dsimp only [res] at h1'' ⊢; simp only [List.length_append] at h1'' ⊢
                            omega,
                    by rw [← hEqS', ← List.append_assoc, getD_append_left h1'']; exact hg1''⟩
                · simp only [List.getElem_append_right (by omega : res.2.length ≤ r),
                    List.getElem_singleton]
                  refine ⟨by rw [hidxE]; simp only [List.length_append]; omega,
                    by rw [hidxE]; exact h3⟩
          have hAfull := hAinv dsA.length le_rfl
          rw [List.take_length] at hAfull
          obtain ⟨hdA, hlenA, hgetA⟩ := hAfull
          set res := dsA.foldl stepA ([], [])
          have hiH' : st.1.length < (sH ++ res.1).length := by simp [sH]
          have hgH' : ((sH ++ res.1).getD st.1.length (.falsum, .hyp 0)).1 = clauseToFormula A := by
            rw [getD_append_left (by simp [sH])]; exact hgH
          obtain ⟨hdL, hlenL, hiL, hL⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdA Γ _ hiH' hgH'
          set iL := chunkImpsLiftIdx Γ st.1.length (sH ++ res.1).length
          set cLift := chunkImpsLift Γ (clauseToFormula A) st.1.length (sH ++ res.1).length
          have hArgs' : ∀ (r : ℕ) (hr : r < (clauseAnts A).length),
              res.2[r]'(by simpa [length_clauseAnts, dsA, hlenA] using hr) <
                ((sH ++ res.1) ++ cLift).length ∧
              (((sH ++ res.1) ++ cLift).getD
                (res.2[r]'(by simpa [length_clauseAnts, dsA, hlenA] using hr))
                (.falsum, .hyp 0)).1 = imps Γ ((clauseAnts A)[r]) := fun r hr ↦ by
            have hr' : r < dsA.length := by simpa [length_clauseAnts, dsA] using hr
            obtain ⟨h1, hg1⟩ := hgetA r hr'
            exact ⟨by dsimp only [res] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
              by rw [getD_append_left h1, clauseAnts_getElem]; exact hg1⟩
          obtain ⟨hdE, hlenE, _, hE⟩ := isQBFeFregeDeriv_append_chunkImpsElim hdL Γ (clauseAnts A) ⊥
            (by simp [length_clauseAnts, dsA, hlenA]) hiL hL hArgs'
          have hEqAll : st.1 ++ ([(clauseToFormula A, QBFeFregeStep.hyp aIdx)] ++ res.1 ++ cLift ++
              chunkImpsElim Γ (clauseAnts A) ⊥ iL res.2 ((sH ++ res.1) ++ cLift).length) =
              ((sH ++ res.1) ++ cLift) ++
                chunkImpsElim Γ (clauseAnts A) ⊥ iL res.2 ((sH ++ res.1) ++ cLift).length := by
            simp [sH, List.append_assoc]
          have hPosAll : 0 < ([(clauseToFormula A, QBFeFregeStep.hyp aIdx)] ++ res.1 ++ cLift ++
              chunkImpsElim Γ (clauseAnts A) ⊥ iL res.2
                ((sH ++ res.1) ++ cLift).length).length := by
            simp
          have hEqDef : chunkPhase1Step Φ ls ls0 st.2 m (Lm, .axiomIdx aIdx) st.1.length =
              [(clauseToFormula A, QBFeFregeStep.hyp aIdx)] ++ res.1 ++ cLift ++
                chunkImpsElim Γ (clauseAnts A) ⊥ iL res.2 ((sH ++ res.1) ++ cLift).length := by
            have hs1 : (sH ++ res.1).length = st.1.length + 1 + res.1.length := by simp [sH]; omega
            have hs2 : ((sH ++ res.1) ++ cLift).length =
                st.1.length + 1 + res.1.length + cLift.length := by rw [List.length_append, hs1]
            rw [hs2]
            have hcL : cLift = chunkImpsLift Γ (clauseToFormula A) st.1.length
                (st.1.length + 1 + res.1.length) := by rw [← hs1]
            have hiL' : iL = chunkImpsLiftIdx Γ st.1.length (st.1.length + 1 + res.1.length) := by
              rw [← hs1]
            rw [hcL, hiL']; rfl
          rw [hEqDef, hEqAll]
          refine ⟨hdE, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          cases hCA : clauseAnts A with
          | nil =>
            simp only [hCA, chunkImpsElim_nil, List.append_nil] at hE ⊢
            have hidx : ((sH ++ res.1) ++ cLift).length - 1 = iL := by
              have hdsNil : dsA = [] := by
                have := congrArg List.length hCA; simpa [length_clauseAnts] using this
              have hresNil : res.1 = [] := by simp [res, hdsNil]
              cases hΓ : Γ with
              | nil => simp [cLift, iL, hresNil, sH, hΓ]
              | cons _ _ =>
                simp only [iL, hΓ, chunkImpsLiftIdx_cons, List.length_append, hlenL,
                  List.length_cons]
            rw [hidx, lineFormula_eq_imps]; simpa [Γ, hCA] using hE
          | cons a t =>
            rw [hCA] at hlenE hE
            have hidx : (((sH ++ res.1) ++ cLift) ++
                chunkImpsElim Γ (a :: t) ⊥ iL res.2 ((sH ++ res.1) ++ cLift).length).length - 1 =
                chunkImpsElimIdx Γ (a :: t) iL ((sH ++ res.1) ++ cLift).length := by
              rw [List.length_append, hlenE, chunkImpsElimIdx_cons, List.length_cons]
            rw [hidx, lineFormula_eq_imps]; simpa [Γ, hCA] using hE
        | existWeak i₁ x b =>
          rw [checkMResStepB_existWeak] at hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hStep
          obtain ⟨-, ⟨⟨⟨⟨⟨_, hi1⟩, _⟩, _⟩, hCeq⟩, hMapsEq⟩⟩ := hStep
          set L₁ := (ls.getD i₁ dummyMResEntry).1
          have hL1Eq : L₁ = (ls[i₁]'(hi1.trans hmLt)).1 := by
            dsimp only [L₁]; rw [List.getD_eq_getElem _ _ (hi1.trans hmLt)]
          have hMapsEq' : Lm.2 = L₁.2 := hMapsEq
          -- Prove `chunkAllStratCopy` + `chunkAllClauseAnts` + `chunkImpsLift` + `chunkImpsElim`!
          have hlen1 : L₁.2.length = Φ.univVars.length := by rw [← hMapsEq']; exact hLenM
          have hS := isQBFeFregeDeriv_append_chunkAllStratCopy hd Γ hlen1
            (fun j hj _ ↦ by rw [hMapsEq', List.getD_eq_getElem _ _ (hlen1 ▸ hj)])
            (fun j hj ↦ by
              have := hKeyM j hj; rw [hMapsEq',
                List.getD_eq_getElem _ _ (hlen1 ▸ hj)] at this; exact this)
            (fun j hj r ns hMt ↦ by
              have hwfN := hMapsWfM (L₁.2[j]'(hlen1 ▸ hj))
                (by rw [hMapsEq']; exact List.getElem_mem (hlen1 ▸ hj))
              rw [hMt] at hwfN; obtain ⟨hs, hr, hall⟩ := MergeMap.wfB_dag_iff.1 hwfN
              exact ⟨hs, hr, fun p hp ↦ by
                obtain ⟨_, hm'⟩ := hall p hp; cases hnd : p.2 with
                | const _ => trivial
                | branch _ a b => rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1,
                  hm'.2.2.2.2.2⟩⟩)
            (fun j hj r ns hget ↦ hExtOf ⟨ext, hExtEq⟩ m hmLt j hj r ns (by rw [hlm]; exact hget))
            (fun j hj r ns hget ↦ hExtOf ⟨ext,
              hExtEq⟩ i₁ (hi1.trans hmLt) j hj r ns (by rw [← hL1Eq]; exact hget))
            hStratMem
          obtain ⟨hdS, hlenS, hgetS⟩ := hS
          set resS := chunkAllStratCopy ls0 Γ base uLen idStride m i₁ Lm.2 L₁.2 st.1.length
          change resS.2.length = (stratAnts base uLen idStride i₁ L₁.2).length at hlenS
          obtain ⟨hdC, hlenC, hgetC⟩ := isQBFeFregeDeriv_append_chunkAllClauseAnts hdS Γ L₁.1 none
            (fun l hl ↦ List.mem_append_right _ (mem_clauseAnts_iff (by
              rw [hCeq]; exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
                (mem_eraseDupsBy_beq.1 hl)))))
          set resC := chunkAllClauseAnts Γ L₁.1 none (st.1 ++ resS.1).length
          change resC.2.length = (clauseAnts L₁.1).length at hlenC
          obtain ⟨hiF₁, hgF₁⟩ := hF i₁ hi1
          change st.2[i₁]'(hlen ▸ hi1) < st.1.length at hiF₁
          have hiF₁' : st.2.getD i₁ 0 < ((st.1 ++ resS.1) ++ resC.1).length := by
            rw [List.getD_eq_getElem _ _ (by omega)]; simp only [List.length_append]; omega
          have hgF₁' : (((st.1 ++ resS.1) ++ resC.1).getD (st.2.getD i₁ 0) (.falsum, .hyp 0)).1 =
              lineFormula base uLen idStride i₁ L₁ := by
            rw [List.getD_eq_getElem st.2 _ (by omega),
              getD_append_left (by simp only [List.length_append]; omega),
              getD_append_left hiF₁, hL1Eq]; exact hgF₁
          obtain ⟨hdL, hlenL, hiL, hL⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdC Γ _ hiF₁' hgF₁'
          set iL := chunkImpsLiftIdx Γ (st.2.getD i₁ 0) ((st.1 ++ resS.1) ++ resC.1).length
          set cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁) (st.2.getD i₁ 0)
            ((st.1 ++ resS.1) ++ resC.1).length
          have hArgs' : ∀ (k : ℕ) (hk : k < (lineAnts base uLen idStride i₁ L₁).length),
              (resS.2 ++ resC.2)[k]'(by
                simp only [length_lineAnts, List.length_append, hlenS, hlenC] at hk ⊢; omega) <
                (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length ∧
              ((((st.1 ++ resS.1) ++ resC.1) ++ cLift).getD
                ((resS.2 ++ resC.2)[k]'(by
                  simp only [length_lineAnts, List.length_append, hlenS, hlenC] at hk ⊢; omega))
                (.falsum, .hyp 0)).1 = imps Γ ((lineAnts base uLen idStride i₁ L₁)[k]) :=
                  fun k hk ↦ by
            by_cases hks : k < (stratAnts base uLen idStride i₁ L₁.2).length
            · rw [List.getElem_append_left (by omega), lineAnts_getElem_left hks]
              obtain ⟨h1, hg1⟩ := hgetS k hks
              have h1' : resS.2[k]'(hlenS ▸ hks) < ((st.1 ++ resS.1) ++ resC.1).length := by
                dsimp only [resS] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega
              exact ⟨by simp only [List.length_append] at h1' ⊢; omega,
                by rw [getD_append_left h1', getD_append_left h1]; exact hg1⟩
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hks)
              have hj : j < (clauseAnts L₁.1).length := by rw [length_lineAnts] at hk; omega
              rw [List.getElem_append_right (by omega), lineAnts_getElem_right hj]
              simp only [hlenS, Nat.add_sub_cancel_left]
              obtain ⟨h1, hg1⟩ := hgetC j hj
              exact ⟨by dsimp only [resC] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
                by rw [getD_append_left h1]; exact hg1⟩
          obtain ⟨hdE, hlenE, _, hE⟩ := isQBFeFregeDeriv_append_chunkImpsElim hdL Γ
            (lineAnts base uLen idStride i₁ L₁) ⊥ (by simp [hlenS, hlenC]) hiL hL hArgs'
          have hEqAll : st.1 ++ chunkPhase1Step Φ ls ls0 st.2 m (Lm, .existWeak i₁ x b)
              st.1.length = (((st.1 ++ resS.1) ++ resC.1) ++ cLift) ++
                chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥ iL (resS.2 ++ resC.2)
                  (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length :=
            st_append_chunkPhase1Step_weak Φ ls ls0 st.1 st.2 m i₁ Lm
              (.existWeak i₁ x b) (Or.inl ⟨x, b, rfl⟩)
          rw [hEqAll]
          refine ⟨hdE, ?_, ?_⟩
          · have hxIn : Literal.negFormula (x, b) ∈ Γ := List.mem_append_right _
              (mem_clauseAnts_iff (by rw [hCeq]; exact mem_eraseDupsBy_beq.2 (by simp)))
            have hΓne : Γ ≠ [] := fun h ↦ by simp [h] at hxIn
            have hCLpos : 0 < cLift.length := by
              rw [hlenL]; exact Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hΓne)
            have hlenEq := congrArg List.length hEqAll
            simp only [List.length_append] at hlenEq; omega
          · cases hA1 : lineAnts base uLen idStride i₁ L₁ with
            | nil =>
              simp only [hA1, chunkImpsElim_nil, List.append_nil] at hE ⊢
              have hxIn : Literal.negFormula (x, b) ∈ Γ := List.mem_append_right _
                (mem_clauseAnts_iff (by rw [hCeq]; exact mem_eraseDupsBy_beq.2 (by simp)))
              have hΓne : Γ ≠ [] := fun h ↦ by simp [h] at hxIn
              have hidx : (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length - 1 = iL := by
                cases hΓ : Γ with
                | nil => exact absurd hΓ hΓne
                | cons _ _ =>
                  simp only [iL, hΓ, chunkImpsLiftIdx_cons, List.length_append, hlenL,
                    List.length_cons]
              rw [hidx, lineFormula_eq_imps]; simpa [Γ, hA1] using hE
            | cons a t =>
              rw [hA1] at hlenE hE
              have hidx : ((((st.1 ++ resS.1) ++ resC.1) ++ cLift) ++
                  chunkImpsElim Γ (a :: t) ⊥ iL (resS.2 ++ resC.2)
                    (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length).length - 1 =
                  chunkImpsElimIdx Γ (a :: t) iL
                    (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length := by
                rw [List.length_append, hlenE, chunkImpsElimIdx_cons, List.length_cons]
              rw [hidx, lineFormula_eq_imps]; simpa [Γ, hA1] using hE
        | univWeak i₁ u₀ b =>
          rw [checkMResStepB_univWeak] at hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hStep
          obtain ⟨-, ⟨⟨⟨⟨⟨_, hi1⟩, hu0⟩, hCeq⟩, ⟨pu, hpu, hpu1, hpu2⟩⟩, hMapsEq⟩⟩ := hStep
          set L₁ := (ls.getD i₁ dummyMResEntry).1
          have hL1Eq : L₁ = (ls[i₁]'(hi1.trans hmLt)).1 := by
            dsimp only [L₁]; rw [List.getD_eq_getElem _ _ (hi1.trans hmLt)]
          have hlen1 : L₁.2.length = Φ.univVars.length := by
            have := congrArg List.length hMapsEq; simp [hLenM] at this; omega
          have hMapsEq' : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
              (L₁.2[j]'(hlen1 ▸ hj)).2 ≠ .trivial →
              Lm.2.getD j (0, .trivial) = L₁.2[j]'(hlen1 ▸ hj) := fun j hj hne ↦ by
            rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)]
            simp only [hMapsEq, List.getElem_map]
            have hkey1 : (L₁.2[j]'(hlen1 ▸ hj)).1 = Φ.univVars[j] := by
              have := hKeyM j hj
              rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at this
              simp only [hMapsEq, List.getElem_map] at this
              split_ifs at this <;> exact this
            by_cases hju : (L₁.2[j]'(hlen1 ▸ hj)).1 = u₀
            · -- Impossible since `L₁.2.map Prod.fst = Φ.univVars` is `Nodup` and
              -- `pu = (u₀, .trivial)`.
              exfalso
              have hwf1 := hderiv.lineWfB (hi1.trans hmLt)
              obtain ⟨-, -, hkeys1, _⟩ := mresLineWfB_eq_true_iff.1 hwf1
              rw [← hL1Eq] at hkeys1
              have hnd1 : (L₁.2.map Prod.fst).Nodup := hkeys1 ▸ hwf.2.2.1.sublist (by
                rw [PCNF.univVars_of_qprefix_eq rfl, PCNF.vars_of_qprefix_eq rfl]
                exact List.filter_sublist.flatMap _)
              obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hpu
              have hjk : j = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd1)
                (a₁ := ⟨j, by simp [hlen1, hj]⟩) (a₂ := ⟨k, by simp [hk]⟩)
                (by simp [hju, hkeq, hpu1]))
              subst hjk; rw [hkeq] at hne; exact hne hpu2
            · simp [hju]
          have hS := isQBFeFregeDeriv_append_chunkAllStratCopy hd Γ hlen1 hMapsEq'
            (fun j hj ↦ by
              have := hKeyM j hj
              rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at this
              simp only [hMapsEq, List.getElem_map] at this
              split_ifs at this <;> exact this)
            (fun j hj r ns hMt ↦ by
              have hsame := hMapsEq' j hj (by simp [hMt])
              have hwfN := hMapsWfM (Lm.2.getD j (0, .trivial)) (by
                rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)]; exact List.getElem_mem _)
              rw [hsame, hMt] at hwfN; obtain ⟨hs, hr, hall⟩ := MergeMap.wfB_dag_iff.1 hwfN
              exact ⟨hs, hr, fun p hp ↦ by
                obtain ⟨_, hm'⟩ := hall p hp; cases hnd : p.2 with
                | const _ => trivial
                | branch _ a b => rw [hnd] at hm'; exact ⟨hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1,
                  hm'.2.2.2.2.2⟩⟩)
            (fun j hj r ns hget ↦ hExtOf ⟨ext, hExtEq⟩ m hmLt j hj r ns (by rw [hlm]; exact hget))
            (fun j hj r ns hget ↦ hExtOf ⟨ext,
              hExtEq⟩ i₁ (hi1.trans hmLt) j hj r ns (by rw [← hL1Eq]; exact hget))
            hStratMem
          obtain ⟨hdS, hlenS, hgetS⟩ := hS
          set resS := chunkAllStratCopy ls0 Γ base uLen idStride m i₁ Lm.2 L₁.2 st.1.length
          change resS.2.length = (stratAnts base uLen idStride i₁ L₁.2).length at hlenS
          obtain ⟨hdC, hlenC, hgetC⟩ := isQBFeFregeDeriv_append_chunkAllClauseAnts hdS Γ L₁.1 none
            (fun l hl ↦ List.mem_append_right _
              (mem_clauseAnts_iff (hCeq ▸ mem_eraseDupsBy_beq.1 hl)))
          set resC := chunkAllClauseAnts Γ L₁.1 none (st.1 ++ resS.1).length
          change resC.2.length = (clauseAnts L₁.1).length at hlenC
          obtain ⟨hiF₁, hgF₁⟩ := hF i₁ hi1
          change st.2[i₁]'(hlen ▸ hi1) < st.1.length at hiF₁
          have hiF₁' : st.2.getD i₁ 0 < ((st.1 ++ resS.1) ++ resC.1).length := by
            rw [List.getD_eq_getElem _ _ (by omega)]; simp only [List.length_append]; omega
          have hgF₁' : (((st.1 ++ resS.1) ++ resC.1).getD (st.2.getD i₁ 0) (.falsum, .hyp 0)).1 =
              lineFormula base uLen idStride i₁ L₁ := by
            rw [List.getD_eq_getElem st.2 _ (by omega),
              getD_append_left (by simp only [List.length_append]; omega),
              getD_append_left hiF₁, hL1Eq]; exact hgF₁
          obtain ⟨hdL, hlenL, hiL, hL⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdC Γ _ hiF₁' hgF₁'
          set iL := chunkImpsLiftIdx Γ (st.2.getD i₁ 0) ((st.1 ++ resS.1) ++ resC.1).length
          set cLift := chunkImpsLift Γ (lineFormula base uLen idStride i₁ L₁) (st.2.getD i₁ 0)
            ((st.1 ++ resS.1) ++ resC.1).length
          have hArgs' : ∀ (k : ℕ) (hk : k < (lineAnts base uLen idStride i₁ L₁).length),
              (resS.2 ++ resC.2)[k]'(by
                simp only [length_lineAnts, List.length_append, hlenS, hlenC] at hk ⊢; omega) <
                (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length ∧
              ((((st.1 ++ resS.1) ++ resC.1) ++ cLift).getD
                ((resS.2 ++ resC.2)[k]'(by
                  simp only [length_lineAnts, List.length_append, hlenS, hlenC] at hk ⊢; omega))
                (.falsum, .hyp 0)).1 = imps Γ ((lineAnts base uLen idStride i₁ L₁)[k]) :=
                  fun k hk ↦ by
            by_cases hks : k < (stratAnts base uLen idStride i₁ L₁.2).length
            · rw [List.getElem_append_left (by omega), lineAnts_getElem_left hks]
              obtain ⟨h1, hg1⟩ := hgetS k hks
              have h1' : resS.2[k]'(hlenS ▸ hks) < ((st.1 ++ resS.1) ++ resC.1).length := by
                dsimp only [resS] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega
              exact ⟨by simp only [List.length_append] at h1' ⊢; omega,
                by rw [getD_append_left h1', getD_append_left h1]; exact hg1⟩
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hks)
              have hj : j < (clauseAnts L₁.1).length := by rw [length_lineAnts] at hk; omega
              rw [List.getElem_append_right (by omega), lineAnts_getElem_right hj]
              simp only [hlenS, Nat.add_sub_cancel_left]
              obtain ⟨h1, hg1⟩ := hgetC j hj
              exact ⟨by dsimp only [resC] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
                by rw [getD_append_left h1]; exact hg1⟩
          obtain ⟨hdE, hlenE, _, hE⟩ := isQBFeFregeDeriv_append_chunkImpsElim hdL Γ
            (lineAnts base uLen idStride i₁ L₁) ⊥ (by simp [hlenS, hlenC]) hiL hL hArgs'
          have hΓne : Γ ≠ [] := by
            obtain ⟨ju, hju, hjueq⟩ := List.getElem_of_mem hpu
            have hMapU : Lm.2.getD ju (0, .trivial) =
              (Φ.univVars[ju]'(hlen1 ▸ hju), MergeMap.mkConst b) := by
              rw [List.getD_eq_getElem _ _ (hLenM ▸ hlen1 ▸ hju)]
              simp only [hMapsEq, List.getElem_map]
              have hkeyU : pu.1 = Φ.univVars[ju]'(hlen1 ▸ hju) := by
                have := hKeyM ju (hlen1 ▸ hju)
                rw [List.getD_eq_getElem _ _ (hLenM ▸ hlen1 ▸ hju)] at this
                simp only [hMapsEq, List.getElem_map] at this
                rw [hjueq] at this; split_ifs at this; exact this
              rw [hjueq]; simp only [hpu1, ↓reduceIte]; exact Prod.ext (hpu1 ▸ hkeyU) rfl
            have hmemU : formulaIff (.atom (Φ.univVars[ju]'(hlen1 ▸ hju)))
                (.atom (mresExtId base uLen idStride m ju (if b then 1 else 0))) ∈ Γ := by
              refine hStratMem ju (hlen1 ▸ hju) (if b then 1 else 0)
                [((if b then 1 else 0), .const b)] ?_
              rw [hMapU]; cases b <;> rfl
            intro hnil; simp [hnil] at hmemU
          have hEqAll : st.1 ++ chunkPhase1Step Φ ls ls0 st.2 m (Lm, .univWeak i₁ u₀ b)
              st.1.length = (((st.1 ++ resS.1) ++ resC.1) ++ cLift) ++
                chunkImpsElim Γ (lineAnts base uLen idStride i₁ L₁) ⊥ iL (resS.2 ++ resC.2)
                  (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length :=
            st_append_chunkPhase1Step_weak Φ ls ls0 st.1 st.2 m i₁ Lm
              (.univWeak i₁ u₀ b) (Or.inr ⟨u₀, b, rfl⟩)
          rw [hEqAll]
          refine ⟨hdE, ?_, ?_⟩
          · have hCLpos : 0 < cLift.length := by
              rw [hlenL]; exact Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hΓne)
            have hlenEq := congrArg List.length hEqAll
            simp only [List.length_append] at hlenEq; omega
          · cases hA1 : lineAnts base uLen idStride i₁ L₁ with
            | nil =>
              simp only [hA1, chunkImpsElim_nil, List.append_nil] at hE ⊢
              have hidx : (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length - 1 = iL := by
                cases hΓ : Γ with
                | nil => exact absurd hΓ hΓne
                | cons _ _ =>
                  simp only [iL, hΓ, chunkImpsLiftIdx_cons, List.length_append, hlenL,
                    List.length_cons]
              rw [hidx, lineFormula_eq_imps]; simpa [Γ, hA1] using hE
            | cons a t =>
              rw [hA1] at hlenE hE
              have hidx : ((((st.1 ++ resS.1) ++ resC.1) ++ cLift) ++
                  chunkImpsElim Γ (a :: t) ⊥ iL (resS.2 ++ resC.2)
                    (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length).length - 1 =
                  chunkImpsElimIdx Γ (a :: t) iL
                    (((st.1 ++ resS.1) ++ resC.1) ++ cLift).length := by
                rw [List.length_append, hlenE, chunkImpsElimIdx_cons, List.length_cons]
              rw [hidx, lineFormula_eq_imps]; simpa [Γ, hA1] using hE
        | res i₁ i₂ piv =>
          rw [checkMResStepB_res] at hStep
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStep
          obtain ⟨-, ⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hpivE⟩, hp1⟩, hp2⟩, hCeq⟩, hMergeEq⟩⟩ := hStep
          set L₁ := (ls.getD i₁ dummyMResEntry).1
          set L₂ := (ls.getD i₂ dummyMResEntry).1
          have hL1Eq : L₁ = (ls[i₁]'(hi1.trans hmLt)).1 := by
            dsimp only [L₁]; rw [List.getD_eq_getElem _ _ (hi1.trans hmLt)]
          have hL2Eq : L₂ = (ls[i₂]'(hi2.trans hmLt)).1 := by
            dsimp only [L₂]; rw [List.getD_eq_getElem _ _ (hi2.trans hmLt)]
          have hwf1 := hderiv.lineWfB (hi1.trans hmLt)
          have hwf2 := hderiv.lineWfB (hi2.trans hmLt)
          obtain ⟨-, -, hkeys1, hmaps1⟩ := mresLineWfB_eq_true_iff.1 hwf1
          obtain ⟨-, -, hkeys2, hmaps2⟩ := mresLineWfB_eq_true_iff.1 hwf2
          rw [← hL1Eq] at hkeys1 hmaps1; rw [← hL2Eq] at hkeys2 hmaps2
          have hlen1 : L₁.2.length = Φ.univVars.length := by
            have := congrArg List.length hkeys1; simpa using this
          have hlen2 : L₂.2.length = Φ.univVars.length := by
            have := congrArg List.length hkeys2; simpa using this
          have hKey1 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
              (L₁.2[j]'(hlen1 ▸ hj)).1 = Φ.univVars[j] := fun j hj ↦ by
            have := congrArg (fun l ↦ l[j]?) hkeys1
            simpa [hj, hlen1 ▸ hj] using this
          have hKey2 : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
              (L₂.2[j]'(hlen2 ▸ hj)).1 = Φ.univVars[j] := fun j hj ↦ by
            have := congrArg (fun l ↦ l[j]?) hkeys2
            simpa [hj, hlen2 ▸ hj] using this
          -- Extract per-index `mergeStepB` equation from `mergeMapsListsB`.
          have hMergeAt : ∀ (j : ℕ) (hj : j < Φ.univVars.length),
              MergeMap.mergeStepB Φ Φ.univVars[j] piv (m + 2) (L₁.2[j]'(hlen1 ▸ hj)).2
                (L₂.2[j]'(hlen2 ▸ hj)).2 = some (Lm.2[j]'(hLenM ▸ hj)).2 := fun j hj ↦ by
            obtain ⟨_, _, hAt⟩ := mergeMapsListsB_eq_some_iff.1 hMergeEq
            have h3 := (hAt j (hlen1 ▸ hj) (hlen2 ▸ hj) (hLenM ▸ hj)).2.2
            rwa [hKey1 j hj] at h3
          -- Half 1: `Γ₁ = Γ ++ [¬piv]`, derive `imps Γ₁ ⊥ = imps Γ (¬¬piv)`, then `dne` gives
          -- `iPiv`!
          set Γ₁ := Γ ++ [Proposition.neg (.atom piv)]
          have hNegPivMem : Proposition.neg (.atom piv) ∈ Γ₁ := by simp [Γ₁]
          have hIdxNeg := List.idxOf_lt_length_of_mem hNegPivMem
          obtain ⟨hdNP, hlenNP, hNP⟩ := isQBFeFregeDeriv_append_chunkImpsMem hd Γ₁ hIdxNeg
          rw [List.getElem_idxOf hIdxNeg] at hNP
          set sNP := st.1 ++ chunkImpsMem Γ₁ (Γ₁.idxOf (Proposition.neg (.atom piv))) st.1.length
          have hiNegPiv : sNP.length - 1 < sNP.length := by simp [sNP]; omega
          -- `chunkResStrat1` soundness
          have hS1 := isQBFeFregeDeriv_append_chunkResStrat1 hdNP Γ₁ hlen1 hlen2 hLenM
            hKey1 (fun j hj ↦ by
              have := hKeyM j hj; rwa [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at this)
            hMergeAt (fun j hj ↦ by
              have h := hmaps1 _ (List.getElem_mem (hlen1 ▸ hj))
              rw [hKey1 j hj] at h; exact h)
            (fun j hj ↦ by
              have h := hmaps2 _ (List.getElem_mem (hlen2 ▸ hj))
              rw [hKey2 j hj] at h
              cases hM : (L₂.2[j]'(hlen2 ▸ hj)).2 with
              | trivial => rfl
              | dag r ns =>
                rw [hM] at h; rw [MergeMap.wfB_dag_iff] at h ⊢
                exact ⟨h.1, h.2.1, fun p hp ↦ ⟨by have := (h.2.2 p hp).1; omega, (h.2.2 p hp).2⟩⟩)
            (fun j hj ↦ by
              have h := hMapsWfM _ (List.getElem_mem (hLenM ▸ hj))
              have hk := hKeyM j hj; rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at hk
              rw [hk] at h; exact h)
            (fun j hj r ns hget ↦ hExtOf (lsCur := sNP)
              (by simp only [sNP, hExtEq, List.append_assoc]; exact ⟨_, rfl⟩)
              m hmLt j hj r ns (by rw [hlm]; exact hget))
            (fun j hj r ns hget ↦ hExtOf (lsCur := sNP)
              (by simp only [sNP, hExtEq, List.append_assoc]; exact ⟨_, rfl⟩)
              i₁ (hi1.trans hmLt) j hj r ns (by rw [← hL1Eq]; exact hget))
            (fun j hj r ns hget ↦ List.mem_append_left _ (hStratMem j hj r ns hget))
            hiNegPiv hNP
          obtain ⟨hdS1, hlenS1, hgetS1⟩ := hS1
          set resS1 := chunkResStrat1 ls0 Γ₁ base uLen idStride m i₁ piv (sNP.length - 1)
            L₁.2 L₂.2 Lm.2 sNP.length
          change resS1.2.length = (stratAnts base uLen idStride i₁ L₁.2).length at hlenS1
          obtain ⟨hdC1, hlenC1, hgetC1⟩ := isQBFeFregeDeriv_append_chunkAllClauseAnts hdS1 Γ₁ L₁.1
            none (fun l hl ↦ by
              by_cases hlp : l = (piv, true)
              · subst hlp; exact hNegPivMem
              · refine List.mem_append_left _ (List.mem_append_right _ (mem_clauseAnts_iff ?_))
                rw [hCeq]
                exact mem_eraseDupsBy_beq.2 (List.mem_append_left _ (List.mem_filter.2
                  ⟨mem_eraseDupsBy_beq.1 hl, bne_iff_ne.2 hlp⟩)))
          set resC1 := chunkAllClauseAnts Γ₁ L₁.1 none (sNP ++ resS1.1).length
          change resC1.2.length = (clauseAnts L₁.1).length at hlenC1
          obtain ⟨hiF₁, hgF₁⟩ := hF i₁ hi1
          change st.2[i₁]'(hlen ▸ hi1) < st.1.length at hiF₁
          have hiF₁' : st.2.getD i₁ 0 < ((sNP ++ resS1.1) ++ resC1.1).length := by
            rw [List.getD_eq_getElem _ _ (by omega)]; simp only [sNP, List.length_append]; omega
          have hgF₁' : (((sNP ++ resS1.1) ++ resC1.1).getD (st.2.getD i₁ 0) (.falsum, .hyp 0)).1 =
              lineFormula base uLen idStride i₁ L₁ := by
            rw [List.getD_eq_getElem st.2 _ (by omega),
              getD_append_left (by simp only [sNP, List.length_append]; omega),
              getD_append_left (by simp only [sNP, List.length_append]; omega),
              show sNP = st.1 ++ _ from rfl, getD_append_left hiF₁, hL1Eq]; exact hgF₁
          obtain ⟨hdL1, hlenL1, hiL1, hL1⟩ :=
            isQBFeFregeDeriv_append_chunkImpsLift hdC1 Γ₁ _ hiF₁' hgF₁'
          set iL1 := chunkImpsLiftIdx Γ₁ (st.2.getD i₁ 0) ((sNP ++ resS1.1) ++ resC1.1).length
          set cLift1 := chunkImpsLift Γ₁ (lineFormula base uLen idStride i₁ L₁) (st.2.getD i₁ 0)
            ((sNP ++ resS1.1) ++ resC1.1).length
          have hArgs1' : ∀ (k : ℕ) (hk : k < (lineAnts base uLen idStride i₁ L₁).length),
              (resS1.2 ++ resC1.2)[k]'(by
                simp only [length_lineAnts, List.length_append, hlenS1, hlenC1] at hk ⊢; omega) <
                (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1).length ∧
              ((((sNP ++ resS1.1) ++ resC1.1) ++ cLift1).getD
                ((resS1.2 ++ resC1.2)[k]'(by
                  simp only [length_lineAnts, List.length_append, hlenS1, hlenC1] at hk ⊢; omega))
                (.falsum, .hyp 0)).1 = imps Γ₁ ((lineAnts base uLen idStride i₁ L₁)[k]) :=
                  fun k hk ↦ by
            by_cases hks : k < (stratAnts base uLen idStride i₁ L₁.2).length
            · rw [List.getElem_append_left (by omega), lineAnts_getElem_left hks]
              obtain ⟨h1, hg1⟩ := hgetS1 k hks
              have h1' : resS1.2[k]'(hlenS1 ▸ hks) < ((sNP ++ resS1.1) ++ resC1.1).length := by
                dsimp only [resS1] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega
              exact ⟨by simp only [List.length_append] at h1' ⊢; omega,
                by rw [getD_append_left h1', getD_append_left h1]; exact hg1⟩
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hks)
              have hj : j < (clauseAnts L₁.1).length := by rw [length_lineAnts] at hk; omega
              rw [List.getElem_append_right (by omega), lineAnts_getElem_right hj]
              simp only [hlenS1, Nat.add_sub_cancel_left]
              obtain ⟨h1, hg1⟩ := hgetC1 j hj
              exact ⟨by dsimp only [resC1] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
                by rw [getD_append_left h1]; exact hg1⟩
          obtain ⟨hdE1, hlenE1, hiE1, hE1⟩ := isQBFeFregeDeriv_append_chunkImpsElim hdL1 Γ₁
            (lineAnts base uLen idStride i₁ L₁) ⊥ (by simp [hlenS1, hlenC1]) hiL1 hL1 hArgs1'
          set sE1 := (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1) ++
            chunkImpsElim Γ₁ (lineAnts base uLen idStride i₁ L₁) ⊥ iL1 (resS1.2 ++ resC1.2)
              (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1).length
          have hNNPiv : sE1.length - 1 < sE1.length ∧
              (sE1.getD (sE1.length - 1) (.falsum, .hyp 0)).1 =
                imps Γ (Proposition.neg (Proposition.neg (.atom piv))) := by
            have hneA1 : lineAnts base uLen idStride i₁ L₁ ≠ [] := fun hnil ↦ by
              have : Literal.negFormula (piv, true) ∈ lineAnts base uLen idStride i₁ L₁ :=
                List.mem_append_right _ (mem_clauseAnts_iff hp1)
              simp [hnil] at this
            have hidx : sE1.length - 1 =
              chunkImpsElimIdx Γ₁ (lineAnts base uLen idStride i₁ L₁) iL1
                (((sNP ++ resS1.1) ++ resC1.1) ++ cLift1).length := by
              cases hA1 : lineAnts base uLen idStride i₁ L₁ with
              | nil => exact absurd hA1 hneA1
              | cons a t =>
                have hlenE1' := hlenE1; rw [hA1] at hlenE1'
                dsimp only [sE1]
                rw [hA1, List.length_append, hlenE1', chunkImpsElimIdx_cons, List.length_cons]
            refine ⟨by rw [hidx]; exact hiE1, ?_⟩
            rw [hidx, hE1, imps_append]; rfl
          -- DNE gives `iPiv : imps Γ (.atom piv)`!
          obtain ⟨hdDne, hDne⟩ := isQBFeFregeDeriv_append_ax hdE1 (.dne (.atom piv))
          set sDne := sE1 ++ [((FregeAxiomTag.dne (.atom piv)).formula, .ax (.dne (.atom piv)))]
          obtain ⟨hdLDne, hlenLDne, hiLDne, hLDne⟩ :=
            isQBFeFregeDeriv_append_chunkImpsLift hdDne Γ _
            (by simp [sDne]) hDne
          set iLDne := chunkImpsLiftIdx Γ sE1.length sDne.length
          set sLDne := sDne ++
            chunkImpsLift Γ (FregeAxiomTag.dne (.atom piv)).formula sE1.length sDne.length
          have hNNPiv' : sE1.length - 1 < sLDne.length := by simp [sLDne, sDne]; omega
          have hNNPivEq' : (sLDne.getD (sE1.length - 1) (.falsum, .hyp 0)).1 =
              imps Γ (Proposition.neg (Proposition.neg (.atom piv))) := by
            obtain ⟨rest, hrest⟩ : ∃ rest, sLDne = sE1 ++ rest := by
              simp only [sLDne, sDne, List.append_assoc]; exact ⟨_, rfl⟩
            rw [hrest, getD_append_left hNNPiv.1]; exact hNNPiv.2
          obtain ⟨hdPiv, hlenPiv, hPiv⟩ := isQBFeFregeDeriv_append_chunkImpsMp hdLDne Γ
            (Proposition.neg (Proposition.neg (.atom piv)))
              (.atom piv) hiLDne hNNPiv' hLDne hNNPivEq'
          set sPiv := sLDne ++ chunkImpsMp Γ (Proposition.neg (Proposition.neg (.atom piv)))
            (.atom piv)
            iLDne (sE1.length - 1) sLDne.length
          have hiPiv : sPiv.length - 1 < sPiv.length := by simp [sPiv]; omega
          -- Half 2: `chunkResStrat2` + `chunkAllClauseAnts` + `chunkImpsLift` + `chunkImpsElim`!
          have hS2 := isQBFeFregeDeriv_append_chunkResStrat2 hdPiv Γ hlen1 hlen2 hLenM
            hKey2 (fun j hj ↦ by
              have := hKeyM j hj; rwa [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at this)
            hMergeAt
            (fun j hj ↦ by
              have h := hmaps1 _ (List.getElem_mem (hlen1 ▸ hj))
              rw [hKey1 j hj] at h
              cases hM : (L₁.2[j]'(hlen1 ▸ hj)).2 with
              | trivial => rfl
              | dag r ns =>
                rw [hM] at h; rw [MergeMap.wfB_dag_iff] at h ⊢
                exact ⟨h.1, h.2.1, fun p hp ↦ ⟨by have := (h.2.2 p hp).1; omega, (h.2.2 p hp).2⟩⟩)
            (fun j hj ↦ by
              have h := hmaps2 _ (List.getElem_mem (hlen2 ▸ hj))
              rw [hKey2 j hj] at h; exact h)
            (fun j hj ↦ by
              have h := hMapsWfM _ (List.getElem_mem (hLenM ▸ hj))
              have hk := hKeyM j hj; rw [List.getD_eq_getElem _ _ (hLenM ▸ hj)] at hk
              rw [hk] at h; exact h)
            (fun j hj r ns hget ↦ hExtOf (lsCur := sPiv)
              (by simp only [sPiv, sLDne, sDne, sE1, sNP, hExtEq, List.append_assoc]
                  exact ⟨_, rfl⟩)
              m hmLt j hj r ns (by rw [hlm]; exact hget))
            (fun j hj r ns hget ↦ hExtOf (lsCur := sPiv)
              (by simp only [sPiv, sLDne, sDne, sE1, sNP, hExtEq, List.append_assoc]
                  exact ⟨_, rfl⟩)
              i₂ (hi2.trans hmLt) j hj r ns (by rw [← hL2Eq]; exact hget))
            hStratMem hiPiv hPiv
          obtain ⟨hdS2, hlenS2, hgetS2⟩ := hS2
          set resS2 := chunkResStrat2 ls0 Γ base uLen idStride m i₂ piv (sPiv.length - 1)
            L₁.2 L₂.2 Lm.2 sPiv.length
          change resS2.2.length = (stratAnts base uLen idStride i₂ L₂.2).length at hlenS2
          obtain ⟨hdC2, hlenC2, hgetC2⟩ := isQBFeFregeDeriv_append_chunkAllClauseAnts hdS2 Γ L₂.1
            (some (piv, sPiv.length - 1)) (fun l hl ↦ by
              by_cases hlp : l = (piv, false)
              · subst hlp
                simp only [beq_self_eq_true, ↓reduceIte]
                refine ⟨by simp only [List.length_append]; omega, ?_⟩
                rw [getD_append_left hiPiv]; exact hPiv
              · simp only [beq_eq_false_iff_ne.2 hlp, Bool.false_eq_true, ↓reduceIte]
                refine List.mem_append_right _ (mem_clauseAnts_iff ?_)
                rw [hCeq]
                exact mem_eraseDupsBy_beq.2 (List.mem_append_right _ (List.mem_filter.2
                  ⟨mem_eraseDupsBy_beq.1 hl, bne_iff_ne.2 hlp⟩)))
          set resC2 := chunkAllClauseAnts Γ L₂.1 (some (piv, sPiv.length -
            1)) (sPiv ++ resS2.1).length
          change resC2.2.length = (clauseAnts L₂.1).length at hlenC2
          obtain ⟨hiF₂, hgF₂⟩ := hF i₂ hi2
          change st.2[i₂]'(hlen ▸ hi2) < st.1.length at hiF₂
          have hiF₂' : st.2.getD i₂ 0 < ((sPiv ++ resS2.1) ++ resC2.1).length := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp only [sPiv, sLDne, sDne, sE1, sNP, List.length_append]; omega
          have hgF₂' : (((sPiv ++ resS2.1) ++ resC2.1).getD (st.2.getD i₂ 0) (.falsum, .hyp 0)).1 =
              lineFormula base uLen idStride i₂ L₂ := by
            obtain ⟨rest, hrest⟩ : ∃ rest, ((sPiv ++ resS2.1) ++ resC2.1) = st.1 ++ rest := by
              simp only [sPiv, sLDne, sDne, sE1, sNP, List.append_assoc]; exact ⟨_, rfl⟩
            rw [List.getD_eq_getElem st.2 _ (by omega), hrest, getD_append_left hiF₂, hL2Eq]
            exact hgF₂
          obtain ⟨hdL2, hlenL2, hiL2, hL2⟩ :=
            isQBFeFregeDeriv_append_chunkImpsLift hdC2 Γ _ hiF₂' hgF₂'
          set iL2 := chunkImpsLiftIdx Γ (st.2.getD i₂ 0) ((sPiv ++ resS2.1) ++ resC2.1).length
          set cLift2 := chunkImpsLift Γ (lineFormula base uLen idStride i₂ L₂) (st.2.getD i₂ 0)
            ((sPiv ++ resS2.1) ++ resC2.1).length
          have hArgs2' : ∀ (k : ℕ) (hk : k < (lineAnts base uLen idStride i₂ L₂).length),
              (resS2.2 ++ resC2.2)[k]'(by
                simp only [length_lineAnts, List.length_append, hlenS2, hlenC2] at hk ⊢; omega) <
                (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length ∧
              ((((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).getD
                ((resS2.2 ++ resC2.2)[k]'(by
                  simp only [length_lineAnts, List.length_append, hlenS2, hlenC2] at hk ⊢; omega))
                (.falsum, .hyp 0)).1 = imps Γ ((lineAnts base uLen idStride i₂ L₂)[k]) :=
                  fun k hk ↦ by
            by_cases hks : k < (stratAnts base uLen idStride i₂ L₂.2).length
            · rw [List.getElem_append_left (by omega), lineAnts_getElem_left hks]
              obtain ⟨h1, hg1⟩ := hgetS2 k hks
              have h1' : resS2.2[k]'(hlenS2 ▸ hks) < ((sPiv ++ resS2.1) ++ resC2.1).length := by
                dsimp only [resS2] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega
              exact ⟨by simp only [List.length_append] at h1' ⊢; omega,
                by rw [getD_append_left h1', getD_append_left h1]; exact hg1⟩
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hks)
              have hj : j < (clauseAnts L₂.1).length := by rw [length_lineAnts] at hk; omega
              rw [List.getElem_append_right (by omega), lineAnts_getElem_right hj]
              simp only [hlenS2, Nat.add_sub_cancel_left]
              obtain ⟨h1, hg1⟩ := hgetC2 j hj
              exact ⟨by dsimp only [resC2] at h1 ⊢; simp only [List.length_append] at h1 ⊢; omega,
                by rw [getD_append_left h1]; exact hg1⟩
          obtain ⟨hdE2, hlenE2, hiE2, hE2⟩ := isQBFeFregeDeriv_append_chunkImpsElim hdL2 Γ
            (lineAnts base uLen idStride i₂ L₂) ⊥ (by simp [hlenS2, hlenC2]) hiL2 hL2 hArgs2'
          have hneA2 : lineAnts base uLen idStride i₂ L₂ ≠ [] := fun hnil ↦ by
            have : Literal.negFormula (piv, false) ∈ lineAnts base uLen idStride i₂ L₂ :=
              List.mem_append_right _ (mem_clauseAnts_iff hp2)
            simp [hnil] at this
          have hEqAll : st.1 ++ chunkPhase1Step Φ ls ls0 st.2 m (Lm, .res i₁ i₂ piv) st.1.length =
              (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2) ++
                chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iL2 (resS2.2 ++ resC2.2)
                  (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length :=
            st_append_chunkPhase1Step_res Φ ls ls0 st.1 st.2 m i₁ i₂ piv Lm
          rw [hEqAll]
          refine ⟨hdE2, ?_, ?_⟩
          · have hPosE2 : 0 < (chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iL2
                (resS2.2 ++ resC2.2) (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length).length := by
              rw [hlenE2]; exact Nat.mul_pos (List.length_pos_of_ne_nil hneA2) (by omega)
            have hge : st.1.length ≤ (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length := by
              simp only [sPiv, sLDne, sDne, sE1, sNP, List.length_append]; omega
            have hlenEq := congrArg List.length hEqAll
            rw [List.length_append, List.length_append] at hlenEq; omega
          · have hidx : ((((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2) ++
                chunkImpsElim Γ (lineAnts base uLen idStride i₂ L₂) ⊥ iL2 (resS2.2 ++ resC2.2)
                  (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length).length - 1 =
                chunkImpsElimIdx Γ (lineAnts base uLen idStride i₂ L₂) iL2
                  (((sPiv ++ resS2.1) ++ resC2.1) ++ cLift2).length := by
              cases hA2 : lineAnts base uLen idStride i₂ L₂ with
              | nil => exact absurd hA2 hneA2
              | cons a t =>
                have hlenE2' := hlenE2; rw [hA2] at hlenE2'
                rw [List.length_append, hlenE2', chunkImpsElimIdx_cons, List.length_cons]
            rw [hidx, lineFormula_eq_imps]; simpa [Γ] using hE2
      obtain ⟨hd', hcPos, hlast'⟩ := hChunk
      dsimp only [stepFn]
      change IsQBFeFregeDeriv Φ (st.1 ++ cChunk) ∧ (∃ ext, st.1 ++ cChunk = ls0 ++ ext) ∧
        ∃ hlen : (st.2 ++ [st.1.length + cChunk.length - 1]).length = m + 1,
          (∀ (i : ℕ) (hi : i < m + 1),
            (st.2 ++ [st.1.length + cChunk.length - 1])[i]'(hlen ▸ hi) < (st.1 ++ cChunk).length ∧
            ((st.1 ++ cChunk).getD ((st.2 ++ [st.1.length + cChunk.length - 1])[i]'(hlen ▸ hi))
              (.falsum, .hyp 0)).1 = lineFormula base uLen idStride i (ls[i]'(hi.trans_le hm)).1) ∧
          (0 < m + 1 → (st.2 ++ [st.1.length + cChunk.length - 1]).getD (m + 1 - 1) 0 =
            (st.1 ++ cChunk).length - 1)
      refine ⟨hd', ⟨ext ++ cChunk, by rw [hExtEq, List.append_assoc]⟩,
        by simp [hlen], fun i hi ↦ ?_, fun _ ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · rw [List.getElem_append_left (by omega)]
          obtain ⟨h1, hg1⟩ := hF i hlt
          change st.2[i]'(hlen ▸ hlt) < st.1.length at h1
          exact ⟨by rw [List.length_append]; omega,
            by rw [getD_append_left h1]; exact hg1⟩
        · simp only [List.getElem_append_right (by omega : st.2.length ≤ i),
            List.getElem_singleton]
          have hidx : st.1.length + cChunk.length - 1 = (st.1 ++ cChunk).length - 1 := by
            rw [List.length_append]
          refine ⟨by rw [hidx, List.length_append]; omega, by rw [hidx]; exact hlast'⟩
      · rw [show m + 1 - 1 = m by omega, List.getD_eq_getElem _ _ (by simp [hlen]),
          List.getElem_append_right (by omega : st.2.length ≤ m)]
        simp only [List.getElem_singleton, List.length_append]
  have hfull := hinv ls.length le_rfl
  rw [show ls.zipIdx.take ls.length = ls.zipIdx by rw [← List.length_zipIdx (l :=
    ls), List.take_length]] at hfull
  obtain ⟨hd, hext1, hlen, hF, hlast⟩ := hfull
  have hRunEq : phase1Run Φ ls ls0 = ls.zipIdx.foldl stepFn (ls0, []) := rfl
  dsimp only; rw [hRunEq]
  exact ⟨hd, hext1, hlen, hF, fun hne ↦ hlast (List.length_pos_of_ne_nil hne)⟩

/-- Soundness of the complete Chew–Slivovsky translator `mResToQBFeFrege`. -/
theorem valid_mResToQBFeFrege (Φ : PCNF) (ls : List (MResLine × MResStep))
    (h : checkMResDerivB .bothWeak Φ ls = true) :
    checkQBFeFregeDerivB Φ (mResToQBFeFrege Φ ls) = true := by
  rw [checkMResDerivB_eq_true_iff] at h
  obtain ⟨hwf, hne, hderiv, hlastC⟩ := h
  rw [checkQBFeFregeDerivB_eq_true_iff]
  set base := mresExtBase Φ
  set uLen := Φ.univVars.length + 1
  set idStride := ls.length + 2
  set ls0 := phase0Lines Φ ls
  obtain ⟨hd0, _, hExt0⟩ := isQBFeFregeDeriv_phase0Lines hwf hderiv
  obtain ⟨hd1, ⟨ext1, hls1Ext⟩, hlen1, hF1, hLastIdx⟩ := isQBFeFregeDeriv_phase1Run hwf hderiv
  set p1 := phase1Run Φ ls ls0
  set ls1 := p1.1
  set lineIdxs := p1.2
  change lineIdxs.length = ls.length at hlen1
  change ls ≠ [] → lineIdxs.getD (ls.length - 1) 0 = ls1.length - 1 at hLastIdx
  have hLastLt : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  set Llast := (ls.getD (ls.length - 1) dummyMResEntry).1
  have hLlastEq : Llast = (ls[ls.length - 1]).1 := by
    dsimp only [Llast]; rw [List.getD_eq_getElem _ _ hLastLt]
  have hLastF : lineIdxs.getD (ls.length - 1) 0 < ls1.length ∧
      (ls1.getD (lineIdxs.getD (ls.length - 1) 0) (.falsum, .hyp 0)).1 =
        imps (stratAnts base uLen idStride (ls.length - 1) Llast.2) ⊥ := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨h1, hg1⟩ := hF1 (ls.length - 1) hLastLt
    change lineIdxs[ls.length - 1]'(hlen1 ▸ hLastLt) < ls1.length at h1
    change (ls1.getD (lineIdxs[ls.length - 1]'(hlen1 ▸ hLastLt)) (.falsum, .hyp 0)).1 = _ at hg1
    refine ⟨h1, ?_⟩
    rw [hg1, lineFormula_eq, ← hLlastEq, hlastC, clauseToFormula_nil]
  have hls1Pos : 0 < ls1.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hLastF.1
  set pairs := stratAntPairs base uLen idStride (ls.length - 1) Llast.2
  have hwfLast := hderiv.lineWfB hLastLt
  obtain ⟨-, -, hKeysLast, hMapsLast⟩ := mresLineWfB_eq_true_iff.1 hwfLast
  rw [← hLlastEq] at hKeysLast
  have hLenLast : Llast.2.length = Φ.univVars.length := by
    have := congrArg List.length hKeysLast; simpa using this
  let taggedPairs : List ((ℕ × ℕ) × ℕ) :=
    Llast.2.zipIdx.flatMap fun p ↦
      match p.1.2 with
      | .trivial => []
      | .dag r _ => [((p.1.1, mresExtId base uLen idStride (ls.length - 1) p.2 r), p.2)]
  have hpairsEq : pairs = taggedPairs.map Prod.fst := by
    have haux : ∀ k (hk : k ≤ Llast.2.length),
        stratAntPairs base uLen idStride (ls.length - 1) (Llast.2.take k) =
        ((Llast.2.zipIdx.take k).flatMap fun p ↦
          match p.1.2 with
          | .trivial => []
          | .dag r _ => [((p.1.1, mresExtId base uLen idStride (ls.length - 1) p.2 r), p.2)]).map
            Prod.fst := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkLt : k < Llast.2.length := hk
        rw [stratAntPairs_take_succ _ _ _ _ _ hkLt, ih (Nat.le_of_succ_le hk),
          List.take_succ_eq_append_getElem (by simp [hkLt])]
        simp only [List.getElem_zipIdx, Nat.zero_add, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append]
        cases (Llast.2[k]).2 <;> simp
    have h1 := haux Llast.2.length le_rfl
    rw [List.take_length, show Llast.2.zipIdx.take Llast.2.length = Llast.2.zipIdx by
      rw [← List.length_zipIdx (l := Llast.2), List.take_length]] at h1
    exact h1
  have htagPw : (taggedPairs.map Prod.snd).Pairwise (· < ·) := by
    have hpwJ : Llast.2.zipIdx.Pairwise fun a b ↦ a.2 < b.2 := by
      rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simp [hab]
    have htagSnd : taggedPairs.map Prod.snd = Llast.2.zipIdx.flatMap (fun p ↦
        match p.1.2 with | .trivial => [] | .dag _ _ => [p.2]) := by
      unfold taggedPairs; rw [List.map_flatMap]
      refine List.flatMap_congr fun p _ ↦ by cases p.1.2 <;> simp
    rw [htagSnd, List.pairwise_flatMap]
    refine ⟨fun p _ ↦ by cases p.1.2 <;> simp, hpwJ.imp fun {a b} hlt x hx y hy ↦ ?_⟩
    rcases a with ⟨⟨_, _ | _⟩, _⟩ <;> rcases b with ⟨⟨_, _ | _⟩, _⟩
    · exact absurd hx List.not_mem_nil
    · exact absurd hx List.not_mem_nil
    · exact absurd hy List.not_mem_nil
    · simp only [List.mem_singleton] at hx hy; subst hx; subst hy; exact hlt
  have htagOk : ∀ q ∈ taggedPairs,
      ∃ (hj : q.2 < Φ.univVars.length) (r : ℕ) (ns : List (ℕ × MergeNode)),
        q.1.1 = Φ.univVars[q.2] ∧
        q.1.2 = mresExtId base uLen idStride (ls.length - 1) q.2 r ∧
        (ls[ls.length - 1]).1.2.getD q.2 (0, .trivial) = (Φ.univVars[q.2], .dag r ns) ∧
        (extVarsBefore ls0 ls0.length).find? (fun p ↦ p.1 == q.1.2) =
          some (q.1.2, pcnfVarLevel Φ (Φ.univVars[q.2]) - 1) := by
    intro q hq
    obtain ⟨⟨⟨u, M⟩, j⟩, hjMem, hq1⟩ := List.mem_flatMap.1 hq
    have hUM? : Llast.2[j]? = some (u, M) := by
      simpa using List.mem_zipIdx_iff_getElem?.1 hjMem
    obtain ⟨hj, hUM⟩ := List.getElem?_eq_some_iff.1 hUM?
    have hjU : j < Φ.univVars.length := hLenLast ▸ hj
    have huEq : u = Φ.univVars[j] := by
      have := congrArg (fun l ↦ l[j]?) hKeysLast; simpa [hj, hjU, hUM] using this
    cases hM : M with
    | trivial => rw [hM] at hq1; simp at hq1
    | dag r ns =>
      rw [hM] at hq1; simp only [List.mem_singleton] at hq1; subst hq1
      have hget : (ls[ls.length - 1]).1.2.getD j (0, .trivial) = (Φ.univVars[j], .dag r ns) := by
        rw [← hLlastEq, List.getD_eq_getElem _ _ hj, hUM]; exact Prod.ext huEq hM
      have hwfM := hMapsLast (u, .dag r ns)
        (by rw [← hLlastEq, ← hM, ← hUM]; exact List.getElem_mem hj)
      obtain ⟨_, ⟨ndR, hndR⟩, _⟩ := MergeMap.wfB_dag_iff.1 hwfM
      exact ⟨hjU, r, ns, huEq, rfl, hget, (hExt0 (ls.length -
        1) hLastLt j hjU r ns r ndR hget hndR).2.2⟩
  have hndU : Φ.univVars.Nodup := hwf.2.2.1.sublist (by
    rw [PCNF.univVars_of_qprefix_eq rfl, PCNF.vars_of_qprefix_eq rfl]
    exact List.filter_sublist.flatMap _)
  -- Phase 2 step function matching `phase2Run`.
  let stepP2 (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (ℕ × ℕ) × ℕ) :=
    let (acc, curIdx) := st
    let ((u, s), k) := item
    let pref := (pairs.take k).map fun (q : ℕ × ℕ) ↦ formulaIff (.atom q.1) (.atom q.2)
    let fT := imps pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
    let fF := imps pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥)
    let iT := acc.length
    let iF := acc.length + 1
    let oSc := acc.length + 2
    let cSc := instSchema schemaUnivElim ![.atom s] oSc
    let iSc := oSc + cSc.length - 1
    let oL := oSc + cSc.length
    let cL := chunkImpsLift pref
      (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
        (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)) iSc oL
    let iL := chunkImpsLiftIdx pref iSc oL
    let oM1 := oL + cL.length
    let cM1 := chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
      (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) iL iT oM1
    let iM1 := oM1 + cM1.length - 1
    let oM2 := oM1 + cM1.length
    let cM2 := chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
      iM1 iF oM2
    let acc' := acc ++
      [(fT, QBFeFregeStep.univRed curIdx u true), (fF, QBFeFregeStep.univRed curIdx u false)] ++
      cSc ++ cL ++ cM1 ++ cM2
    (acc', acc'.length - 1)
  have hP2inv : ∀ t, t ≤ pairs.length →
      let st := (pairs.zipIdx.reverse.take t).foldl stepP2 (ls1, lineIdxs.getD (ls.length - 1) 0)
      IsQBFeFregeDeriv Φ st.1 ∧ (∃ ext, st.1 = ls0 ++ ext) ∧
      st.2 < st.1.length ∧
      (st.1.getD st.2 (.falsum, .hyp 0)).1 =
        imps ((pairs.take (pairs.length - t)).map fun q ↦ formulaIff (.atom q.1) (.atom q.2)) ⊥ ∧
      (0 < t → st.2 = st.1.length - 1) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨hd1, ⟨ext1, hls1Ext⟩, hLastF.1, ?_, fun h ↦ by omega⟩
      have htk : pairs.take (pairs.length - 0) = pairs := by simp
      rw [htk]; exact hLastF.2
    | succ t iht =>
      obtain ⟨hdP, ⟨extP, hExtP⟩, hcurLt, hcurEq, _⟩ := iht (Nat.le_of_succ_le ht)
      have htLt : t < pairs.zipIdx.reverse.length := by simp; omega
      have htake : pairs.zipIdx.reverse.take (t + 1) =
          pairs.zipIdx.reverse.take t ++ [pairs.zipIdx.reverse[t]] :=
        List.take_succ_eq_append_getElem htLt
      simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (pairs.zipIdx.reverse.take t).foldl stepP2 (ls1, lineIdxs.getD (ls.length - 1) 0)
      change st.1 = ls0 ++ extP at hExtP
      set k := pairs.length - (t + 1)
      have hkLt : k < pairs.length := by omega
      have hitem : pairs.zipIdx.reverse[t] = (pairs[k], k) := by
        rw [List.getElem_reverse]
        simp [k, show pairs.length - 1 - t = pairs.length - (t + 1) by omega]
      rw [hitem]
      set u := (pairs[k]).1
      set s := (pairs[k]).2
      set pref := (pairs.take k).map fun q ↦ formulaIff (.atom q.1) (.atom q.2)
      have htakeSucc : pairs.take (pairs.length - t) = pairs.take k ++ [(u, s)] := by
        rw [show pairs.length - t = k + 1 by omega, List.take_succ_eq_append_getElem hkLt]
      rw [htakeSucc, List.map_append, List.map_singleton, imps_append, imps_cons,
        imps_nil] at hcurEq
      have hkTag : k < taggedPairs.length := by simpa [hpairsEq] using hkLt
      obtain ⟨hjK, rK, nsK, huEqK, hsEqK, _, hfindK⟩ :=
        htagOk (taggedPairs[k]) (List.getElem_mem hkTag)
      have huTag : (taggedPairs[k]).1.1 = u := by simp [u, hpairsEq]
      have hsTag : (taggedPairs[k]).1.2 = s := by simp [s, hpairsEq]
      have huU : u ∈ Φ.univVars := by rw [← huTag, huEqK]; exact List.getElem_mem hjK
      -- Check the `univRed` side condition and `substAtomBool` equality for both `b = true` and `b
      -- = false`!
      have hSubst : ∀ b : Bool,
          substAtomBool (imps pref (.imp (formulaIff (.atom u) (.atom s)) ⊥)) u b =
            imps pref (.imp (formulaIff (formulaBool b) (.atom s)) ⊥) := fun b ↦ by
        rw [substAtomBool_imps]
        have hprefMap : pref.map (fun a ↦ substAtomBool a u b) = pref := by
          refine (List.map_congr_left fun a ha ↦ substAtomBool_of_not_mem ?_ b).trans
            (List.map_id pref)
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
          obtain ⟨m, hm, hmq⟩ := List.getElem_of_mem hq
          have hmk : m < k := by rw [List.length_take] at hm; omega
          have hmTag : m < taggedPairs.length := hmk.trans hkTag
          obtain ⟨hjM, rM, nsM, huEqM, hsEqM, _, _⟩ :=
            htagOk (taggedPairs[m]) (List.getElem_mem hmTag)
          have hq1 : q.1 = Φ.univVars[(taggedPairs[m]).2] := by
            rw [← huEqM]; have := congrArg Prod.fst hmq; simpa [hpairsEq] using this.symm
          have hq2 : q.2 = mresExtId base uLen idStride (ls.length - 1) (taggedPairs[m]).2 rM := by
            rw [← hsEqM]; have := congrArg Prod.snd hmq; simpa [hpairsEq] using this.symm
          have hjmLt : (taggedPairs[m]).2 < (taggedPairs[k]).2 :=
            (List.pairwise_iff_getElem.1 (List.pairwise_map.1 htagPw)) m k hmTag hkTag hmk
          have hq1Ne : q.1 ≠ u := by
            rw [hq1, ← huTag, huEqK]
            intro heq
            have := congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hndU)
              (a₁ := ⟨(taggedPairs[m]).2, hjM⟩) (a₂ := ⟨(taggedPairs[k]).2, hjK⟩) heq)
            dsimp only at this; omega
          have hq2Ne : q.2 ≠ u := by
            have := lt_mresExtBase (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr huU))
            have := le_mresExtId base uLen idStride (ls.length - 1) (taggedPairs[m]).2 rM
            rw [hq2]; omega
          simp [hq1Ne.symm, hq2Ne.symm]
        have hsNe : s ≠ u := by
          have := lt_mresExtBase (PCNF.mem_vars_iff_exist_or_univ.2 (Or.inr huU))
          have := le_mresExtId base uLen idStride (ls.length - 1) (taggedPairs[k]).2 rK
          rw [← hsTag, hsEqK]; omega
        rw [hprefMap]
        simp [hsNe]; rfl
      have hURcond : ∀ v ∈ formulaVars (imps pref (.imp (formulaIff (.atom u) (.atom s)) ⊥)),
          (v = u ∨ v ∈ Φ.univVars) ∨
            (varDefinedWithExtB Φ (extVarsBefore st.1 st.1.length) v = true ∧
              varLevelWithExt Φ (extVarsBefore st.1 st.1.length) v < pcnfVarLevel Φ u) := by
        intro v hv
        rw [formulaVars_imps] at hv
        have hextsApp : extVarsBefore st.1 st.1.length =
            extVarsBefore ls0 ls0.length ++ extVarsBefore extP extP.length := by
          rw [hExtP, extVarsBefore_append_full]
        have hCheckExt : ∀ (m : ℕ) (hm : m ≤ k),
            let q := taggedPairs[m]'(hm.trans_lt hkTag)
            varDefinedWithExtB Φ (extVarsBefore st.1 st.1.length) q.1.2 = true ∧
            varLevelWithExt Φ (extVarsBefore st.1 st.1.length) q.1.2 < pcnfVarLevel Φ u := by
          intro m hm
          obtain ⟨hjM, _, _, _, _, _, hfindM⟩ := htagOk _ (List.getElem_mem (hm.trans_lt hkTag))
          have hfindApp : (extVarsBefore st.1 st.1.length).find?
              (fun p ↦ p.1 == (taggedPairs[m]'(hm.trans_lt hkTag)).1.2) =
              some ((taggedPairs[m]'(hm.trans_lt hkTag)).1.2,
                pcnfVarLevel Φ (Φ.univVars[(taggedPairs[m]'(hm.trans_lt hkTag)).2]) - 1) := by
            rw [hextsApp, List.find?_append, hfindM]; rfl
          have hmemApp := List.mem_of_find?_eq_some hfindApp
          have hmono : pcnfVarLevel Φ (Φ.univVars[(taggedPairs[m]'(hm.trans_lt hkTag)).2]) ≤
              pcnfVarLevel Φ u := by
            rw [← huTag, huEqK]
            refine pcnfVarLevel_univVars_mono hwf hjM hjK ?_
            rcases Nat.lt_or_eq_of_le hm with hlt | rfl
            · exact le_of_lt ((List.pairwise_iff_getElem.1 (List.pairwise_map.1 htagPw)) m k
                (hlt.trans hkTag) hkTag hlt)
            · exact le_rfl
          have hposM : 0 < pcnfVarLevel Φ (Φ.univVars[(taggedPairs[m]'(hm.trans_lt hkTag)).2]) :=
            pcnfVarLevel_pos_of_mem_vars hwf (PCNF.mem_vars_iff_exist_or_univ.2
              (Or.inr (List.getElem_mem hjM)))
          refine ⟨varDefinedWithExtB_eq_true_iff.2 (Or.inr ⟨_, hmemApp, rfl⟩), ?_⟩
          rw [varLevelWithExt_eq_of_find?_eq_some hfindApp]; omega
        rcases List.mem_append.1 hv with hPref | hLast
        · obtain ⟨a, ha, hva⟩ := List.mem_flatMap.1 hPref
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
          obtain ⟨m, hm, hmq⟩ := List.getElem_of_mem hq
          have hmk : m < k := by rw [List.length_take] at hm; omega
          have hmTag : m < taggedPairs.length := hmk.trans hkTag
          obtain ⟨hjM, _, _, huEqM, _, _, _⟩ := htagOk (taggedPairs[m]) (List.getElem_mem hmTag)
          have hq1 : q.1 = Φ.univVars[(taggedPairs[m]).2] := by
            rw [← huEqM]; have := congrArg Prod.fst hmq; simpa [hpairsEq] using this.symm
          have hq2 : q.2 = (taggedPairs[m]).1.2 := by
            have := congrArg Prod.snd hmq; simpa [hpairsEq] using this.symm
          simp only [formulaVars_formulaIff, formulaVars_atom, List.mem_append,
            List.mem_singleton] at hva
          rcases hva with (rfl | rfl) | (rfl | rfl)
          · exact Or.inl (Or.inr (hq1 ▸ List.getElem_mem hjM))
          · exact Or.inr (hq2 ▸ hCheckExt m (le_of_lt hmk))
          · exact Or.inr (hq2 ▸ hCheckExt m (le_of_lt hmk))
          · exact Or.inl (Or.inr (hq1 ▸ List.getElem_mem hjM))
        · rw [show (⊥ : Formula ℕ) = .falsum from rfl] at hLast
          simp only [formulaVars_imp, formulaVars_formulaIff, formulaVars_atom, formulaVars_falsum,
            List.append_nil, List.mem_append, List.mem_singleton] at hLast
          rcases hLast with (rfl | rfl) | (rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (hsTag ▸ hCheckExt k le_rfl)
          · exact Or.inr (hsTag ▸ hCheckExt k le_rfl)
          · exact Or.inl (Or.inl rfl)
      have hStepUR : ∀ (acc : List (Formula ℕ × QBFeFregeStep)) (b : Bool),
          IsQBFeFregeDeriv Φ acc →
          (∀ v ∈ formulaVars (imps pref (.imp (formulaIff (.atom u) (.atom s)) ⊥)),
            (v = u ∨ v ∈ Φ.univVars) ∨
              (varDefinedWithExtB Φ (extVarsBefore acc acc.length) v = true ∧
                varLevelWithExt Φ (extVarsBefore acc acc.length) v < pcnfVarLevel Φ u)) →
          st.2 < acc.length →
          (acc.getD st.2 (.falsum, .hyp 0)).1 =
            imps pref (.imp (formulaIff (.atom u) (.atom s)) ⊥) →
          IsQBFeFregeDeriv Φ (acc ++ [(imps pref (.imp (formulaIff (formulaBool b) (.atom s)) ⊥),
            .univRed st.2 u b)]) := fun acc b hdA hC hltA hEqA ↦
        hdA.append_step (by
          rw [checkQBFeFregeStepB_univRed]
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq]
          rw [extVarsBefore_append_of_le _ _ le_rfl, getD_append_left hltA, hEqA, hSubst b]
          exact ⟨⟨⟨hltA, huU⟩, hC⟩, rfl⟩)
      set fT := imps pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
      set fF := imps pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥)
      have hdT := hStepUR st.1 true hdP hURcond hcurLt hcurEq
      set sT := st.1 ++ [(fT, .univRed st.2 u true)]
      have hURcondT : ∀ v ∈ formulaVars (imps pref (.imp (formulaIff (.atom u) (.atom s)) ⊥)),
          (v = u ∨ v ∈ Φ.univVars) ∨
            (varDefinedWithExtB Φ (extVarsBefore sT sT.length) v = true ∧
              varLevelWithExt Φ (extVarsBefore sT sT.length) v < pcnfVarLevel Φ u) := fun v hv ↦ by
        have : extVarsBefore sT sT.length = extVarsBefore st.1 st.1.length :=
          extVarsBefore_append_of_no_ext fun e he _ _ _ h ↦ by
            simp only [List.mem_singleton] at he; rw [he] at h; cases h
        rw [this]; exact hURcond v hv
      have hdF := hStepUR sT false hdT hURcondT (by simp [sT]; omega)
        (by rw [getD_append_left hcurLt]; exact hcurEq)
      set sF := sT ++ [(fF, .univRed st.2 u false)]
      obtain ⟨hdSc, hSc⟩ := isQBFeFregeDeriv_append_instSchema hdF checkSchemaB_schemaUnivElim
        ![.atom s]
      set sSc := sF ++ instSchema schemaUnivElim ![.atom s] sF.length
      have hcScPos : 0 < (instSchema schemaUnivElim ![.atom s] sF.length).length :=
        length_pos_instSchema_of_checkSchemaB checkSchemaB_schemaUnivElim _ _
      obtain ⟨hdL, _, hiL, hL⟩ := isQBFeFregeDeriv_append_chunkImpsLift hdSc pref
        (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
          (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥))
        (by dsimp only [sSc]; rw [List.length_append]; omega) hSc
      set iL := chunkImpsLiftIdx pref (sSc.length - 1) sSc.length
      set sL := sSc ++ chunkImpsLift pref
        (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
          (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)) (sSc.length - 1) sSc.length
      have hiT : st.1.length < sL.length := by simp [sL, sSc, sF, sT]
      have hTeq : (sL.getD st.1.length (.falsum, .hyp 0)).1 = fT := by
        have hsL : sL = (sT ++ [(fF, QBFeFregeStep.univRed st.2 u false)]) ++
            (instSchema schemaUnivElim ![.atom s] sF.length ++
              chunkImpsLift pref (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
                (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥))
                (sSc.length - 1) sSc.length) := by simp [sL, sSc, sF, List.append_assoc]
        rw [hsL, getD_append_left (by simp [sT]), getD_append_left (by simp [sT]),
          List.getD_eq_getElem _ _ (by simp [sT]), List.getElem_append_right le_rfl]; simp
      obtain ⟨hdM1, hlenM1, hM1⟩ := isQBFeFregeDeriv_append_chunkImpsMp hdL pref
        (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
        (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) hiL hiT hL hTeq
      set sM1 := sL ++ chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
        (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥) iL st.1.length sL.length
      have hiF : st.1.length + 1 < sM1.length := by simp [sM1, sL, sSc, sF, sT]
      have hFeq : (sM1.getD (st.1.length + 1) (.falsum, .hyp 0)).1 = fF := by
        have hsM : sM1 = sF ++ (instSchema schemaUnivElim ![.atom s] sF.length ++
            chunkImpsLift pref (.imp (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
              (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥))
              (sSc.length - 1) sSc.length ++
            chunkImpsMp pref (.imp (formulaIff (formulaBool true) (.atom s)) ⊥)
              (.imp (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥)
              iL st.1.length sL.length) := by simp [sM1, sL, sSc, List.append_assoc]
        rw [hsM, getD_append_left (by simp [sF, sT]), List.getD_eq_getElem _ _ (by simp [sF, sT]),
          List.getElem_append_right (by simp [sT])]; simp [sT]
      obtain ⟨hdM2, hlenM2, hM2⟩ := isQBFeFregeDeriv_append_chunkImpsMp hdM1 pref
        (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
        (by dsimp only [sM1]; rw [List.length_append, hlenM1]; omega)
        hiF hM1 hFeq
      have hEqP2 : (stepP2 st (pairs[k], k)).1 = sM1 ++
          chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
            (sM1.length - 1) (st.1.length + 1) sM1.length := by
        dsimp only [stepP2, sM1, sL, sSc, sF, sT, iL, fT, fF, pref, u, s]
        simp only [List.singleton_append, List.length_append, List.length_cons, List.length_nil,
          List.append_assoc, Nat.add_assoc, Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl]
      have hIdxP2 : (stepP2 st (pairs[k], k)).2 = (stepP2 st (pairs[k], k)).1.length - 1 := rfl
      rw [hIdxP2, hEqP2]
      have hExtNext : ∃ ext, (sM1 ++
          chunkImpsMp pref (.imp (formulaIff (formulaBool false) (.atom s)) ⊥) ⊥
            (sM1.length - 1) (st.1.length + 1) sM1.length) = ls0 ++ ext := by
        simp only [sM1, sL, sSc, sF, sT, hExtP, List.append_assoc]; exact ⟨_, rfl⟩
      refine ⟨hdM2, hExtNext, by simp; omega, ?_, fun _ ↦ rfl⟩
      exact hM2
  have hP2full := hP2inv pairs.length le_rfl
  rw [show pairs.zipIdx.reverse.take pairs.length = pairs.zipIdx.reverse by
    rw [show pairs.length = pairs.zipIdx.reverse.length by simp, List.take_length],
    Nat.sub_self, List.take_zero, List.map_nil, imps_nil] at hP2full
  obtain ⟨hdFinal, _, hcurLtFinal, hcurEqFinal, hlastPosFinal⟩ := hP2full
  change Φ.WellFormed ∧ mResToQBFeFrege Φ ls ≠ [] ∧ IsQBFeFregeDeriv Φ (mResToQBFeFrege Φ ls) ∧
    ((mResToQBFeFrege Φ ls).getD ((mResToQBFeFrege Φ ls).length - 1) (.falsum, .hyp 0)).1 = ⊥
  have hFinalEq : mResToQBFeFrege Φ ls =
      (pairs.zipIdx.reverse.foldl stepP2 (ls1, lineIdxs.getD (ls.length - 1) 0)).1 := rfl
  rw [hFinalEq]
  refine ⟨hwf, List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcurLtFinal),
    hdFinal, ?_⟩
  cases hpl : pairs.length with
  | zero =>
    have hpNil : pairs = [] := List.eq_nil_of_length_eq_zero hpl
    simp only [hpNil, List.zipIdx_nil, List.reverse_nil, List.foldl_nil] at hcurEqFinal ⊢
    rw [← hLastIdx hne]
    exact hcurEqFinal
  | succ k =>
    rw [← hlastPosFinal (by omega)]
    exact hcurEqFinal

end PrenexQBF
end PaperLib
