module

public import PaperLib.Computability.ProofComplexity.ExtendedFrege.Imps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability of `imps`-Prefix Frege Combinators

This module proves polynomial-time computability of `Formula.imps` and the executable `imps`-prefix
Frege proof combinators (`chunkImpsLift`, `chunkImpImpsSelf`, `chunkImpsMem`, `chunkImpsDist`,
`chunkImpsMp`) defined in `PaperLib.Computability.ProofComplexity.ExtendedFrege.Imps`, all under
standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_imps`,
  `PaperLib.PrenexQBF.computableInPolyTime_chunkImpsLift`,
  `PaperLib.PrenexQBF.computableInPolyTime_chunkImpImpsSelf`,
  `PaperLib.PrenexQBF.computableInPolyTime_chunkImpsMem`,
  `PaperLib.PrenexQBF.computableInPolyTime_chunkImpsDist`,
  `PaperLib.PrenexQBF.computableInPolyTime_chunkImpsMp`.

## References

* S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems",
  *Journal of Symbolic Logic* 44(1):36–50, 1979, doi:10.2307/2273702.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-time computability of `imps` and `chunkImps*` -/

private theorem length_encFormula_imp (a b : Formula ℕ) :
    (encFormula (.imp a b)).length = (encFormula a).length + (encFormula b).length + 11 := by
  have happ : ∀ u v : List FormulaTok,
      (encList encFormulaTok (u ++ v)).length =
        (encList encFormulaTok u).length + (encList encFormulaTok v).length := by
    intro u v; induction u with
    | nil => simp
    | cons x t ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega
  have hop : (encFormulaTok (.inr (true, true))).length = 5 := by decide
  change (encList encFormulaTok (.inr (true,
    true) :: (formulaToTokens a ++ formulaToTokens b))).length = _
  simp only [encList_cons, List.length_append, length_frame, happ, hop]
  change _ = (encList encFormulaTok (formulaToTokens a)).length +
    (encList encFormulaTok (formulaToTokens b)).length + 11
  omega

private theorem length_encList_append_eq {α : Type*} (enc : α ↪ List Bool) (u v : List α) :
    (encList enc (u ++ v)).length = (encList enc u).length + (encList enc v).length := by
  induction u with
  | nil => simp
  | cons x t ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega

private theorem length_encList_reverse_eq {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.reverse_cons, length_encList_append_eq, encList_cons, encList_nil,
      List.length_append, List.length_nil, ih]; omega

private theorem length_encList_prefix_le {α : Type*} (enc : α ↪ List Bool) {u v : List α}
    (h : u <+: v) : (encList enc u).length ≤ (encList enc v).length := by
  obtain ⟨t, rfl⟩ := h; rw [length_encList_append_eq]; omega

private theorem length_encList_mem_le {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 ha with rfl | ht
    · omega
    · have := ih ht; omega

private theorem length_encList_take_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.take k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons x t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      have := ih k; omega

private theorem length_encList_drop_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.drop k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons x t ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.drop_succ_cons, encList_cons, List.length_append]
      have := ih k; omega

private theorem length_encNat_eq (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

private theorem encNat_len_le (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq]; exact Nat.size_le_self n

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq, length_encNat_eq]; exact Nat.size_le_size h

private theorem length_encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 2 := by
  have h := Nat.size_add_le a b
  rw [length_encNat_eq, length_encNat_eq, length_encNat_eq]; omega

private theorem length_encEntry_ax_k (a b : Formula ℕ) :
    (encQBFeFregeEntry (.imp a (.imp b a), .ax (.k a b))).length ≤
      8 * (encFormula a).length + 4 * (encFormula b).length + 80 := by
  have h1 : (encQBFeFregeEntry (.imp a (.imp b a), .ax (.k a b))).length =
      2 * (encFormula (.imp a (.imp b a))).length + 1 +
        (encQBFeFregeStep (.ax (.k a b))).length :=
    length_encPair _
  have h2 : (encQBFeFregeStep (.ax (.k a b))).length =
      2 * (encFormula a).length + (encFormula b).length + 4 := by
    change (true :: false :: false :: (Turing.MultiTapeTM.frame (encFormula a) ++
      encFormula b)).length = _
    simp only [List.length_cons, List.length_append, length_frame]; omega
  rw [h1, h2, length_encFormula_imp, length_encFormula_imp]; omega

private theorem length_encEntry_ax_s (a b c : Formula ℕ) :
    (encQBFeFregeEntry (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)),
      .ax (.s a b c))).length ≤
      16 * (encFormula a).length + 8 * (encFormula b).length + 8 * (encFormula c).length + 160 := by
  have h1 : (encQBFeFregeEntry (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)),
      .ax (.s a b c))).length =
      2 * (encFormula (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))).length + 1 +
        (encQBFeFregeStep (.ax (.s a b c))).length :=
    length_encPair _
  have h2 : (encQBFeFregeStep (.ax (.s a b c))).length =
      2 * (encFormula a).length + 2 * (encFormula b).length + (encFormula c).length + 6 := by
    change (true :: false :: true :: false :: (Turing.MultiTapeTM.frame (encFormula a) ++
      (Turing.MultiTapeTM.frame (encFormula b) ++ encFormula c))).length = _
    simp only [List.length_cons, List.length_append, length_frame]; omega
  rw [h1, h2]
  simp only [length_encFormula_imp]; omega

private theorem length_encEntry_mp (φ : Formula ℕ) (i j : ℕ) :
    (encQBFeFregeEntry (φ, .mp i j)).length ≤
      2 * (encFormula φ).length + 2 * (encNat i).length + (encNat j).length + 8 := by
  have h1 : (encQBFeFregeEntry (φ, .mp i j)).length =
      2 * (encFormula φ).length + 1 + (encQBFeFregeStep (.mp i j)).length :=
    length_encPair _
  have h2 : (encQBFeFregeStep (.mp i j)).length =
    2 * (encNat i).length + (encNat j).length + 4 := by
    change (true :: true :: false :: (Turing.MultiTapeTM.frame (encNat i) ++
      encNat j)).length = _
    simp only [List.length_cons, List.length_append, length_frame]; omega
  rw [h1, h2]; omega

private theorem polyTime_fImp :
    ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ Proposition.imp p.1 p.2)
      (encPair encFormula encFormula) encFormula :=
  (((cons encFormulaTok).comp ((const (.inr (true, true))).prod
    ((listAppend encFormulaTok).comp ((fst _ _).prod (snd _ _))))).comp
      (((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (fst _ _)).prod
      ((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (snd _ _)))).of_enc_eq fun _ ↦ rfl

private theorem polyTime_axK :
    ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦
      (Proposition.imp p.1 (.imp p.2 p.1), QBFeFregeStep.ax (.k p.1 p.2)))
      (encPair encFormula encFormula) encQBFeFregeEntry := by
  have hF := polyTime_fImp.comp ((fst _ _).prod (polyTime_fImp.comp ((snd _ _).prod (fst _ _))))
  have hTag : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦
      (FregeAxiomTag.k p.1 p.2).toSum) (encPair encFormula encFormula) encFregeAxiomTagSum :=
    sumInl _ _
  have hTag' : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ FregeAxiomTag.k p.1 p.2)
      (encPair encFormula encFormula) encFregeAxiomTag := hTag.of_enc_eq fun _ ↦ rfl
  have hSt : ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦
      (QBFeFregeStep.ax (.k p.1 p.2)).toSum) (encPair encFormula encFormula) encQBFeFregeStepSum :=
    ((sumInr _ _).comp (sumInl _ _)).comp hTag'
  exact hF.prod (hSt.of_enc_eq fun _ ↦ rfl)

private theorem polyTime_axS :
    ComputableInPolyTime (fun p : Formula ℕ × (Formula ℕ × Formula ℕ) ↦
      (Proposition.imp (.imp p.1 (.imp p.2.1 p.2.2)) (.imp (.imp p.1 p.2.1) (.imp p.1 p.2.2)),
        QBFeFregeStep.ax (.s p.1 p.2.1 p.2.2)))
      (encPair encFormula (encPair encFormula encFormula)) encQBFeFregeEntry := by
  have hF := polyTime_fImp.comp
    ((polyTime_fImp.comp ((fst _ _).prod (polyTime_fImp.comp ((snd _ _).fst'.prod
      (snd _ _).snd')))).prod
      (polyTime_fImp.comp ((polyTime_fImp.comp ((fst _ _).prod (snd _ _).fst')).prod
        (polyTime_fImp.comp ((fst _ _).prod (snd _ _).snd')))))
  have hTag : ComputableInPolyTime (fun p : Formula ℕ × (Formula ℕ × Formula ℕ) ↦
      (FregeAxiomTag.s p.1 p.2.1 p.2.2).toSum)
      (encPair encFormula (encPair encFormula encFormula)) encFregeAxiomTagSum :=
    (sumInr _ _).comp (sumInl _ _)
  have hTag' : ComputableInPolyTime (fun p : Formula ℕ × (Formula ℕ × Formula ℕ) ↦
      FregeAxiomTag.s p.1 p.2.1 p.2.2)
      (encPair encFormula (encPair encFormula encFormula)) encFregeAxiomTag :=
    hTag.of_enc_eq fun _ ↦ rfl
  have hSt : ComputableInPolyTime (fun p : Formula ℕ × (Formula ℕ × Formula ℕ) ↦
      (QBFeFregeStep.ax (.s p.1 p.2.1 p.2.2)).toSum)
      (encPair encFormula (encPair encFormula encFormula)) encQBFeFregeStepSum :=
    ((sumInr _ _).comp (sumInl _ _)).comp hTag'
  exact hF.prod (hSt.of_enc_eq fun _ ↦ rfl)

private theorem polyTime_mpEntry :
    ComputableInPolyTime (fun p : Formula ℕ × (ℕ × ℕ) ↦ (p.1, QBFeFregeStep.mp p.2.1 p.2.2))
      (encPair encFormula (encPair encNat encNat)) encQBFeFregeEntry := by
  have hSt : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (QBFeFregeStep.mp p.1 p.2).toSum)
      (encPair encNat encNat) encQBFeFregeStepSum :=
    (sumInr _ _).comp ((sumInr _ _).comp (sumInl _ _))
  exact (fst _ _).prod ((hSt.comp (snd _ _)).of_enc_eq fun _ ↦ rfl)

/-- Polynomial-time computability of `Formula.imps`. -/
theorem computableInPolyTime_imps :
    ComputableInPolyTime (fun p : List (Formula ℕ) × Formula ℕ ↦ imps p.1 p.2)
      (encPair (encList encFormula) encFormula) encFormula := by
  let encIn := encPair (encList encFormula) encFormula
  have hrev := (listReverse encFormula).comp (fst (encList encFormula) encFormula)
  have hstep : ComputableInPolyTime
      (fun q : (Bool × Formula ℕ) × Formula ℕ ↦ Proposition.imp q.2 q.1.2)
      (encPair (encPair encBool encFormula) encFormula) encFormula :=
    polyTime_fImp.comp ((snd _ _).prod (fst _ _).snd')
  have hpoly : PolyBounded (fun p : List (Formula ℕ) × Formula ℕ ↦ (encIn p).length)
      (fun p ↦ (encIn p).length + 11) := PolyBounded.self.add (.const 11)
  have hfold := foldlWith_of_bounded_growth
    (step := fun (_ : Bool) (acc a : Formula ℕ) ↦ Proposition.imp a acc)
    (const false) hrev (snd _ _) hstep hpoly
    (fun p acc a ha ↦ by
      have hm := length_encList_mem_le encFormula (List.mem_reverse.1 ha)
      dsimp only at hm
      have hlen : (encIn p).length = 2 * (encList encFormula p.1).length + 1 +
          (encFormula p.2).length := length_encPair p
      rw [length_encFormula_imp]; omega)
  exact hfold.of_enc_eq fun p ↦ by
    congr 1
    dsimp only [Function.comp_def]
    rw [List.foldl_reverse]
    rfl

private theorem sq_le_succ_sq (N : ℕ) :
    N * N ≤ (N + 1) * (N + 1) ∧ N ≤ (N + 1) * (N + 1) ∧ 1 ≤ (N + 1) * (N + 1) :=
  ⟨Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N),
   (Nat.le_succ N).trans (Nat.le_mul_self (N + 1)),
   Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le N)) (Nat.succ_le_succ (Nat.zero_le N))⟩

/-- Polynomial-time computability of `chunkImpsLift`. -/
theorem computableInPolyTime_chunkImpsLift :
    ComputableInPolyTime
      (fun p : ((List (Formula ℕ) × Formula ℕ) × ℕ) × ℕ ↦
        chunkImpsLift p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encFormula) encFormula) encNat) encNat)
      (encList encQBFeFregeEntry) := by
  let encIn := encPair (encPair (encPair (encList encFormula) encFormula) encNat) encNat
  let encSt := encPair (encList encQBFeFregeEntry) (encPair encFormula encNat)
  have hP1 := fst (encPair (encPair (encList encFormula) encFormula) encNat) encNat
  have hP2 := snd (encPair (encPair (encList encFormula) encFormula) encNat) encNat
  have hrev := (listReverse encFormula).comp hP1.fst'.fst'
  have hinit : ComputableInPolyTime
      (fun p : ((List (Formula ℕ) × Formula ℕ) × ℕ) × ℕ ↦
        (([] : List (Formula ℕ × QBFeFregeStep)), p.1.1.2, p.1.2)) encIn encSt :=
    (const []).prod (hP1.fst'.snd'.prod hP1.snd')
  let stepFn (off : ℕ) (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) (a : Formula ℕ) :
      List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ :=
    let (acc, cur, curIdx) := st
    let kIdx := off + acc.length
    (acc ++ [(.imp cur (.imp a cur), .ax (.k cur a)), (.imp a cur, .mp curIdx kIdx)],
      .imp a cur, kIdx + 1)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ)) × Formula ℕ ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encSt) encFormula) encSt := by
    have hS1 := fst (encPair encNat encSt) encFormula
    have hOff := hS1.fst'
    have hAcc := hS1.snd'.fst'
    have hCur := hS1.snd'.snd'.fst'
    have hCurIdx := hS1.snd'.snd'.snd'
    have hA := snd (encPair encNat encSt) encFormula
    have hKIdx := binary_add.comp (hOff.prod (unary_to_binary.comp
      ((length_list encQBFeFregeEntry).comp hAcc)))
    have hMpIdx := binary_add.comp (hKIdx.prod (const 1))
    have hE1 := polyTime_axK.comp (hCur.prod hA)
    have hE2 := polyTime_mpEntry.comp
      ((polyTime_fImp.comp (hA.prod hCur)).prod (hCurIdx.prod hKIdx))
    have hPair := (cons encQBFeFregeEntry).comp
      (hE1.prod ((cons encQBFeFregeEntry).comp (hE2.prod (const []))))
    exact ((listAppend encQBFeFregeEntry).comp (hAcc.prod hPair)).prod
      ((polyTime_fImp.comp (hA.prod hCur)).prod hMpIdx)
  -- Bound reachable prefix states explicitly via `foldlWith_spec`
  let inv (p : ((List (Formula ℕ) × Formula ℕ) × ℕ) × ℕ) (pref : List (Formula ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × ℕ) : Prop :=
    st.1.length = 2 * pref.length ∧
    (encFormula st.2.1).length ≤ (encFormula p.1.1.2).length +
      (encList encFormula pref).length + 11 * pref.length ∧
    st.2.2 ≤ p.1.2 + p.2 + 2 * pref.length ∧
    (encList encQBFeFregeEntry st.1).length ≤
      pref.length * (48 * ((encFormula p.1.1.2).length + (encList encFormula p.1.1.1).length +
        11 * p.1.1.1.length + (encNat p.1.2).length + (encNat p.2).length +
        2 * p.1.1.1.length + 100))
  have hpoly : PolyBounded (fun p : ((List (Formula ℕ) × Formula ℕ) × ℕ) × ℕ ↦ (encIn p).length)
      (fun p ↦ 20000 * ((encIn p).length + 1) ^ 2) := by
    refine PolyBounded.of_forall_le 20000 2 fun _ ↦ le_rfl
  have hfold := (foldlWith_spec (step := stepFn) hP2 hrev hinit hstep inv
    (fun p ↦ ⟨rfl, by simp, by simp, by simp⟩)
    (fun p pref st a hpre ⟨hlen, hcur, hidx, hacc⟩ ↦ by
      rcases st with ⟨acc, cur, curIdx⟩
      dsimp only [stepFn] at ⊢
      change acc.length = _ at hlen
      change (encFormula cur).length ≤ _ at hcur
      change curIdx ≤ _ at hidx
      change (encList encQBFeFregeEntry acc).length ≤ _ at hacc
      have haMem : a ∈ p.1.1.1 := List.mem_reverse.1 (hpre.subset (by simp))
      have haLen := length_encList_mem_le encFormula haMem
      have hprefLe : pref.length + 1 ≤ p.1.1.1.length := by
        simpa [List.length_reverse] using hpre.length_le
      set M := (encFormula p.1.1.2).length + (encList encFormula p.1.1.1).length +
        11 * p.1.1.1.length + (encNat p.1.2).length + (encNat p.2).length +
        2 * p.1.1.1.length + 100
      have hlenN : acc.length ≤ 2 * p.1.1.1.length := by omega
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.1.1).length := by
        have h1 := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at h1
        rw [length_encList_append_eq, length_encList_reverse_eq] at h1; omega
      have hcurN : (encFormula cur).length ≤ M := by omega
      have hkEnc : (encNat (p.2 + acc.length)).length ≤ M := by
        have h1 := length_encNat_add_le p.2 acc.length
        have h2 := encNat_len_le acc.length
        omega
      have hcEnc : (encNat curIdx).length ≤ M := by
        have h1 := length_encNat_le_of_le hidx
        have h2 := length_encNat_add_le (p.1.2 + p.2) (2 * pref.length)
        have h3 := length_encNat_add_le p.1.2 p.2
        have h4 := encNat_len_le (2 * pref.length)
        omega
      have he1 := length_encEntry_ax_k cur a
      have he2 := length_encEntry_mp (.imp a cur) curIdx (p.2 + acc.length)
      have hnew : (encList encQBFeFregeEntry [
          (.imp cur (.imp a cur), .ax (.k cur a)),
          (.imp a cur, .mp curIdx (p.2 + acc.length))]).length ≤ 48 * M := by
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        rw [length_encFormula_imp] at he2
        omega
      refine ⟨by simp [hlen]; omega, by
          rw [length_encFormula_imp, length_encList_append_eq]
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
            List.length_singleton]
          omega,
        by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [length_encList_append_eq]
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      dsimp only [M] at hacc hnew; omega)
    hpoly
    (fun p pref st hpre ⟨hlen, hcur, hidx, hacc⟩ ↦ by
      set N := (encIn p).length
      have hN1 : (encList encFormula p.1.1.1).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hN2 : (encFormula p.1.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hN3 : (encNat p.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hN4 : (encNat p.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hLenN : p.1.1.1.length ≤ N := by
        have : p.1.1.1.length ≤ (encList encFormula p.1.1.1).length := by
          induction p.1.1.1 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hprefLe : pref.length ≤ N := by
        have := hpre.length_le; dsimp only [Function.comp_def] at this
        rw [List.length_reverse] at this; omega
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.1.1).length := by
        have := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at this; rw [length_encList_reverse_eq] at this; exact this
      have hcurB : (encFormula st.2.1).length ≤ 13 * N := by omega
      have hidxB : (encNat st.2.2).length ≤ 4 * N + 4 := by
        have h1 := length_encNat_le_of_le hidx
        have h2 := length_encNat_add_le (p.1.2 + p.2) (2 * pref.length)
        have h3 := length_encNat_add_le p.1.2 p.2
        have h4 := encNat_len_le (2 * pref.length)
        omega
      have haccB : (encList encQBFeFregeEntry st.1).length ≤
          N * (48 * (17 * N + 100)) := by
        refine hacc.trans (Nat.mul_le_mul hprefLe ?_)
        omega
      obtain ⟨hsq, hlin, hpos⟩ := sq_le_succ_sq N
      have hexp : ((encIn p).length + 1) ^ 2 = (N + 1) * (N + 1) := pow_two _
      have h1 : N * (48 * (17 * N + 100)) = 816 * (N * N) + 4800 * N := by ring
      rw [h1] at haccB; rw [hexp]
      simp only [encSt, length_encPair]
      omega)).1
  exact ((fst (encList encQBFeFregeEntry) (encPair encFormula encNat)).comp hfold).of_enc_eq
    fun p ↦ by
      congr 1; dsimp only [Function.comp_def]
      exact chunkImpsLift_eq_foldl_reverse p.1.1.1 p.1.1.2 p.1.2 p.2

/-- Polynomial-time computability of `chunkImpImpsSelf`. -/
theorem computableInPolyTime_chunkImpImpsSelf :
    ComputableInPolyTime
      (fun p : (Formula ℕ × List (Formula ℕ)) × ℕ ↦ chunkImpImpsSelf p.1.1 p.1.2 p.2)
      (encPair (encPair encFormula (encList encFormula)) encNat)
      (encList encQBFeFregeEntry) := by
  let encIn := encPair (encPair encFormula (encList encFormula)) encNat
  let encSt := encPair (encList encQBFeFregeEntry) encFormula
  have hP1 := fst (encPair encFormula (encList encFormula)) encNat
  have hP2 := snd (encPair encFormula (encList encFormula)) encNat
  have hrev := (listReverse encFormula).comp hP1.snd'
  have hbase : ComputableInPolyTime
      (fun p : (Formula ℕ × List (Formula ℕ)) × ℕ ↦
        let a := p.1.1
        let off := p.2
        (([(.imp (.imp a (.imp (.imp a a) a)) (.imp (.imp a (.imp a a)) (.imp a a)),
            .ax (.s a (.imp a a) a)),
          (.imp a (.imp (.imp a a) a), .ax (.k a (.imp a a))),
          (.imp (.imp a (.imp a a)) (.imp a a), .mp (off + 1) off),
          (.imp a (.imp a a), .ax (.k a a)),
          (.imp a a, .mp (off + 3) (off + 2))] : List (Formula ℕ × QBFeFregeStep)), a))
      encIn encSt := by
    have hA := hP1.fst'
    have hOff := hP2
    have hAA := polyTime_fImp.comp (hA.prod hA)
    have hAAA := polyTime_fImp.comp ((polyTime_fImp.comp (hA.prod hAA)).prod hAA)
    have hE0 := polyTime_axS.comp (hA.prod (hAA.prod hA))
    have hE1 := polyTime_axK.comp (hA.prod hAA)
    have hE2 := polyTime_mpEntry.comp
      (hAAA.prod ((binary_add.comp (hOff.prod (const 1))).prod hOff))
    have hE3 := polyTime_axK.comp (hA.prod hA)
    have hE4 := polyTime_mpEntry.comp (hAA.prod
      ((binary_add.comp (hOff.prod (const 3))).prod (binary_add.comp (hOff.prod (const 2)))))
    have hL := (cons encQBFeFregeEntry).comp (hE0.prod
      ((cons encQBFeFregeEntry).comp (hE1.prod
        ((cons encQBFeFregeEntry).comp (hE2.prod
          ((cons encQBFeFregeEntry).comp (hE3.prod
            ((cons encQBFeFregeEntry).comp (hE4.prod (const []))))))))))
    exact hL.prod hA
  let stepFn (par : Formula ℕ × ℕ) (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ)
      (b : Formula ℕ) : List (Formula ℕ × QBFeFregeStep) × Formula ℕ :=
    let a := par.1
    let off := par.2
    let (acc, cur) := st
    let curIdx := off + acc.length - 1
    let o := off + acc.length
    let step : List (Formula ℕ × QBFeFregeStep) :=
      [(.imp cur (.imp b cur), .ax (.k cur b)),
       (.imp (.imp cur (.imp b cur)) (.imp a (.imp cur (.imp b cur))),
          .ax (.k (.imp cur (.imp b cur)) a)),
       (.imp a (.imp cur (.imp b cur)), .mp o (o + 1)),
       (.imp (.imp a (.imp cur (.imp b cur))) (.imp (.imp a cur) (.imp a (.imp b cur))),
          .ax (.s a cur (.imp b cur))),
       (.imp (.imp a cur) (.imp a (.imp b cur)), .mp (o + 2) (o + 3)),
       (.imp a (.imp b cur), .mp curIdx (o + 4))]
    (acc ++ step, .imp b cur)
  have hstep : ComputableInPolyTime
      (fun q : ((Formula ℕ × ℕ) × (List (Formula ℕ × QBFeFregeStep) × Formula ℕ)) × Formula ℕ ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encFormula encNat) encSt) encFormula) encSt := by
    have hS1 := fst (encPair (encPair encFormula encNat) encSt) encFormula
    have hA := hS1.fst'.fst'
    have hOff := hS1.fst'.snd'
    have hAcc := hS1.snd'.fst'
    have hCur := hS1.snd'.snd'
    have hB := snd (encPair (encPair encFormula encNat) encSt) encFormula
    have hO := binary_add.comp (hOff.prod (unary_to_binary.comp
      ((length_list encQBFeFregeEntry).comp hAcc)))
    have hCurIdx := binary_sub.comp (hO.prod (const 1))
    have hBC := polyTime_fImp.comp (hB.prod hCur)
    have hCBC := polyTime_fImp.comp (hCur.prod hBC)
    have hACBC := polyTime_fImp.comp (hA.prod hCBC)
    have hAC := polyTime_fImp.comp (hA.prod hCur)
    have hABC := polyTime_fImp.comp (hA.prod hBC)
    have hE0 := polyTime_axK.comp (hCur.prod hB)
    have hE1 := polyTime_axK.comp (hCBC.prod hA)
    have hE2 := polyTime_mpEntry.comp (hACBC.prod (hO.prod (binary_add.comp (hO.prod (const 1)))))
    have hE3 := polyTime_axS.comp (hA.prod (hCur.prod hBC))
    have hE4 := polyTime_mpEntry.comp ((polyTime_fImp.comp (hAC.prod hABC)).prod
      ((binary_add.comp (hO.prod (const 2))).prod (binary_add.comp (hO.prod (const 3)))))
    have hE5 := polyTime_mpEntry.comp
      (hABC.prod (hCurIdx.prod (binary_add.comp (hO.prod (const 4)))))
    have hL := (cons encQBFeFregeEntry).comp (hE0.prod
      ((cons encQBFeFregeEntry).comp (hE1.prod
        ((cons encQBFeFregeEntry).comp (hE2.prod
          ((cons encQBFeFregeEntry).comp (hE3.prod
            ((cons encQBFeFregeEntry).comp (hE4.prod
              ((cons encQBFeFregeEntry).comp (hE5.prod (const []))))))))))))
    exact ((listAppend encQBFeFregeEntry).comp (hAcc.prod hL)).prod hBC
  -- Bound reachable prefix states via `foldlWith_spec`
  let inv (p : (Formula ℕ × List (Formula ℕ)) × ℕ) (pref : List (Formula ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ) : Prop :=
    st.1.length = 5 + 6 * pref.length ∧
    (encFormula st.2).length ≤ (encFormula p.1.1).length +
      (encList encFormula pref).length + 11 * pref.length ∧
    (encList encQBFeFregeEntry st.1).length ≤
      (5 + 6 * pref.length) * (200 * ((encFormula p.1.1).length +
        (encList encFormula p.1.2).length + 11 * p.1.2.length + (encNat p.2).length +
        6 * p.1.2.length + 100))
  have hpoly : PolyBounded (fun p : (Formula ℕ × List (Formula ℕ)) × ℕ ↦ (encIn p).length)
      (fun p ↦ 600000 * ((encIn p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 600000 2 fun _ ↦ le_rfl
  have hpar := hP1.fst'.prod hP2
  have hfold := (foldlWith_spec (step := stepFn) hpar hrev hbase hstep inv
    (fun p ↦ by
      set M := (encFormula p.1.1).length + (encList encFormula p.1.2).length +
        11 * p.1.2.length + (encNat p.2).length + 6 * p.1.2.length + 100
      have h0 := length_encEntry_ax_s p.1.1 (.imp p.1.1 p.1.1) p.1.1
      have h1 := length_encEntry_ax_k p.1.1 (.imp p.1.1 p.1.1)
      have h2 := length_encEntry_mp (.imp (.imp p.1.1 (.imp p.1.1 p.1.1)) (.imp p.1.1 p.1.1))
        (p.2 + 1) p.2
      have h3 := length_encEntry_ax_k p.1.1 p.1.1
      have h4 := length_encEntry_mp (.imp p.1.1 p.1.1) (p.2 + 3) (p.2 + 2)
      have hn1 := length_encNat_add_le p.2 1
      have hn2 := length_encNat_add_le p.2 2
      have hn3 := length_encNat_add_le p.2 3
      have hc1 := encNat_len_le 1; have hc2 := encNat_len_le 2; have hc3 := encNat_len_le 3
      simp only [length_encFormula_imp] at h0 h1 h2 h3 h4
      refine ⟨rfl, by simp, ?_⟩
      simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
        mul_zero, add_zero]
      omega)
    (fun p pref st b hpre ⟨hlen, hcur, hacc⟩ ↦ by
      rcases st with ⟨acc, cur⟩
      dsimp only [stepFn] at ⊢
      change acc.length = _ at hlen
      change (encFormula cur).length ≤ _ at hcur
      change (encList encQBFeFregeEntry acc).length ≤ _ at hacc
      have hbMem : b ∈ p.1.2 := List.mem_reverse.1 (hpre.subset (by simp))
      have hbLen := length_encList_mem_le encFormula hbMem
      have hprefLe : pref.length + 1 ≤ p.1.2.length := by
        simpa [List.length_reverse] using hpre.length_le
      set M := (encFormula p.1.1).length + (encList encFormula p.1.2).length +
        11 * p.1.2.length + (encNat p.2).length + 6 * p.1.2.length + 100
      have hoEnc : (encNat (p.2 + acc.length)).length ≤ M := by
        have h1 := length_encNat_add_le p.2 acc.length
        have h2 := encNat_len_le acc.length
        omega
      have ho1 : (encNat (p.2 + acc.length + 1)).length ≤ M + 4 := by
        have := length_encNat_add_le (p.2 + acc.length) 1; have := encNat_len_le 1; omega
      have ho2 : (encNat (p.2 + acc.length + 2)).length ≤ M + 4 := by
        have := length_encNat_add_le (p.2 + acc.length) 2; have := encNat_len_le 2; omega
      have ho3 : (encNat (p.2 + acc.length + 3)).length ≤ M + 5 := by
        have := length_encNat_add_le (p.2 + acc.length) 3; have := encNat_len_le 3; omega
      have ho4 : (encNat (p.2 + acc.length + 4)).length ≤ M + 6 := by
        have := length_encNat_add_le (p.2 + acc.length) 4; have := encNat_len_le 4; omega
      have hci : (encNat (p.2 + acc.length - 1)).length ≤ M :=
        (length_encNat_le_of_le (Nat.sub_le _ _)).trans hoEnc
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.2).length := by
        have h1 := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at h1
        rw [length_encList_append_eq, length_encList_reverse_eq] at h1; omega
      have hE0 := length_encEntry_ax_k cur b
      have hE1 := length_encEntry_ax_k (.imp cur (.imp b cur)) p.1.1
      have hE2 := length_encEntry_mp (.imp p.1.1 (.imp cur (.imp b cur)))
        (p.2 + acc.length) (p.2 + acc.length + 1)
      have hE3 := length_encEntry_ax_s p.1.1 cur (.imp b cur)
      have hE4 := length_encEntry_mp (.imp (.imp p.1.1 cur) (.imp p.1.1 (.imp b cur)))
        (p.2 + acc.length + 2) (p.2 + acc.length + 3)
      have hE5 := length_encEntry_mp (.imp p.1.1 (.imp b cur))
        (p.2 + acc.length - 1) (p.2 + acc.length + 4)
      simp only [length_encFormula_imp] at hE0 hE1 hE2 hE3 hE4 hE5
      have hstepLen : (encList encQBFeFregeEntry [
          (.imp cur (.imp b cur), .ax (.k cur b)),
          (.imp (.imp cur (.imp b cur)) (.imp p.1.1 (.imp cur (.imp b cur))),
            .ax (.k (.imp cur (.imp b cur)) p.1.1)),
          (.imp p.1.1 (.imp cur (.imp b cur)), .mp (p.2 + acc.length) (p.2 + acc.length + 1)),
          (.imp (.imp p.1.1 (.imp cur (.imp b cur)))
            (.imp (.imp p.1.1 cur) (.imp p.1.1 (.imp b cur))),
            .ax (.s p.1.1 cur (.imp b cur))),
          (.imp (.imp p.1.1 cur) (.imp p.1.1 (.imp b cur)),
            .mp (p.2 + acc.length + 2) (p.2 + acc.length + 3)),
          (.imp p.1.1 (.imp b cur),
            .mp (p.2 + acc.length - 1) (p.2 + acc.length + 4))]).length ≤ 6 * (200 * M) := by
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        omega
      refine ⟨by simp [hlen]; omega, by
          rw [length_encFormula_imp, length_encList_append_eq]
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
            List.length_singleton]
          omega,
        ?_⟩
      rw [length_encList_append_eq]
      have hmul : (5 + 6 * (pref ++ [b]).length) * (200 * M) =
          (5 + 6 * pref.length) * (200 * M) + 6 * (200 * M) := by
        simp only [List.length_append, List.length_singleton]; ring
      rw [hmul]; omega)
    hpoly
    (fun p pref st hpre ⟨hlen, hcur, hacc⟩ ↦ by
      set N := (encIn p).length
      have hN1 : (encFormula p.1.1).length ≤ N := by simp only [N, encIn, length_encPair]; omega
      have hN2 : (encList encFormula p.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hN3 : (encNat p.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
      have hLenN : p.1.2.length ≤ N := by
        have : p.1.2.length ≤ (encList encFormula p.1.2).length := by
          induction p.1.2 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hprefLe : pref.length ≤ N := by
        have := hpre.length_le; dsimp only [Function.comp_def] at this
        rw [List.length_reverse] at this; omega
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.2).length := by
        have := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at this; rw [length_encList_reverse_eq] at this; exact this
      have hcurB : (encFormula st.2).length ≤ 13 * N := by omega
      have haccB : (encList encQBFeFregeEntry st.1).length ≤
          (5 + 6 * N) * (200 * (20 * N + 100)) :=
        hacc.trans (Nat.mul_le_mul (by omega) (by omega))
      obtain ⟨hsq, hlin, hpos⟩ := sq_le_succ_sq N
      have hexp : ((encIn p).length + 1) ^ 2 = (N + 1) * (N + 1) := pow_two _
      have h1 : (5 + 6 * N) * (200 * (20 * N + 100)) = 24000 * (N * N) + 140000 * N + 100000 := by
        ring
      rw [h1] at haccB; rw [hexp]
      simp only [encSt, length_encPair]
      omega)).1
  exact ((fst (encList encQBFeFregeEntry) encFormula).comp hfold).of_enc_eq fun p ↦ by
    congr 1; dsimp only [Function.comp_def]
    exact chunkImpImpsSelf_eq_foldl_reverse p.1.1 p.1.2 p.2

/-- Polynomial-time computability of `chunkImpsMem`. -/
theorem computableInPolyTime_chunkImpsMem :
    ComputableInPolyTime
      (fun p : (List (Formula ℕ) × ℕ) × ℕ ↦ chunkImpsMem p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encFormula) encUnary) encNat)
      (encList encQBFeFregeEntry) := by
  have hP1 := fst (encPair (encList encFormula) encUnary) encNat
  have hΔ := hP1.fst'
  have hK := hP1.snd'
  have hOff := snd (encPair (encList encFormula) encUnary) encNat
  have hA := listGetDWithInput hΔ hK .falsum
  have hDrop1 := listDropWithInput hΔ (unary_add.comp (hK.prod (const 1)))
  have hDrop0 := listDropWithInput hΔ hK
  have hTake := listTakeWithInput hΔ hK
  have hC1 := computableInPolyTime_chunkImpImpsSelf.comp ((hA.prod hDrop1).prod hOff)
  have hOff2 := binary_add.comp (hOff.prod (unary_to_binary.comp
    ((length_list encQBFeFregeEntry).comp hC1)))
  have hI1 := binary_sub.comp (hOff2.prod (const 1))
  have hImps := computableInPolyTime_imps.comp (hDrop0.prod hA)
  have hC2 := computableInPolyTime_chunkImpsLift.comp (((hTake.prod hImps).prod hI1).prod hOff2)
  exact (listAppend encQBFeFregeEntry).comp (hC1.prod hC2)

/-- Polynomial-time computability of `chunkImpsDist`. -/
theorem computableInPolyTime_chunkImpsDist :
    ComputableInPolyTime
      (fun p : ((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ ↦
        chunkImpsDist p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encFormula) encFormula) encFormula) encNat)
      (encList encQBFeFregeEntry) := by
  let encIn := encPair (encPair (encPair (encList encFormula) encFormula) encFormula) encNat
  let encF3 := encPair encFormula (encPair encFormula encFormula)
  let encSt := encPair (encList encQBFeFregeEntry) encF3
  have hP1 := fst (encPair (encPair (encList encFormula) encFormula) encFormula) encNat
  have hP2 := snd (encPair (encPair (encList encFormula) encFormula) encFormula) encNat
  have hrev := (listReverse encFormula).comp hP1.fst'.fst'
  have hbase : ComputableInPolyTime
      (fun p : ((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ ↦
        let φ := p.1.1.2
        let ψ := p.1.2
        let off := p.2
        let q := Formula.imp φ ψ
        (([(.imp (.imp q (.imp (.imp q q) q)) (.imp (.imp q (.imp q q)) (.imp q q)),
            .ax (.s q (.imp q q) q)),
          (.imp q (.imp (.imp q q) q), .ax (.k q (.imp q q))),
          (.imp (.imp q (.imp q q)) (.imp q q), .mp (off + 1) off),
          (.imp q (.imp q q), .ax (.k q q)),
          (.imp q q, .mp (off + 3) (off + 2))] : List (Formula ℕ × QBFeFregeStep)),
          (q, φ, ψ))) encIn encSt := by
    have hΦ := hP1.fst'.snd'
    have hΨ := hP1.snd'
    have hOff := hP2
    have hQ := polyTime_fImp.comp (hΦ.prod hΨ)
    have hQQ := polyTime_fImp.comp (hQ.prod hQ)
    have hQQQ := polyTime_fImp.comp ((polyTime_fImp.comp (hQ.prod hQQ)).prod hQQ)
    have hE0 := polyTime_axS.comp (hQ.prod (hQQ.prod hQ))
    have hE1 := polyTime_axK.comp (hQ.prod hQQ)
    have hE2 := polyTime_mpEntry.comp
      (hQQQ.prod ((binary_add.comp (hOff.prod (const 1))).prod hOff))
    have hE3 := polyTime_axK.comp (hQ.prod hQ)
    have hE4 := polyTime_mpEntry.comp (hQQ.prod
      ((binary_add.comp (hOff.prod (const 3))).prod (binary_add.comp (hOff.prod (const 2)))))
    have hL := (cons encQBFeFregeEntry).comp (hE0.prod
      ((cons encQBFeFregeEntry).comp (hE1.prod
        ((cons encQBFeFregeEntry).comp (hE2.prod
          ((cons encQBFeFregeEntry).comp (hE3.prod
            ((cons encQBFeFregeEntry).comp (hE4.prod (const []))))))))))
    exact hL.prod (hQ.prod (hΦ.prod hΨ))
  let stepFn (off : ℕ)
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) (a : Formula ℕ) :
      List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ :=
    let (acc, P, Q, R) := st
    let curIdx := off + acc.length - 1
    let o := off + acc.length
    let qr := Formula.imp Q R
    let step : List (Formula ℕ × QBFeFregeStep) :=
      [(.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
       (.imp a (.imp P qr), .mp curIdx o),
       (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
       (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
       (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
       (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
          (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
          .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
       (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))), .mp (o + 4) (o + 5)),
       (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
          (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
          .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
       (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))),
          .mp (o + 6) (o + 7)),
       (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))]
    (acc ++ step, .imp a P, .imp a Q, .imp a R)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ)) ×
          Formula ℕ ↦ stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encSt) encFormula) encSt := by
    have hS1 := fst (encPair encNat encSt) encFormula
    have hOff := hS1.fst'
    have hAcc := hS1.snd'.fst'
    have hP := hS1.snd'.snd'.fst'
    have hQ := hS1.snd'.snd'.snd'.fst'
    have hR := hS1.snd'.snd'.snd'.snd'
    have hA := snd (encPair encNat encSt) encFormula
    have hO := binary_add.comp (hOff.prod (unary_to_binary.comp
      ((length_list encQBFeFregeEntry).comp hAcc)))
    have hCurIdx := binary_sub.comp (hO.prod (const 1))
    have hQR := polyTime_fImp.comp (hQ.prod hR)
    have hPQR := polyTime_fImp.comp (hP.prod hQR)
    have hAP := polyTime_fImp.comp (hA.prod hP)
    have hAQ := polyTime_fImp.comp (hA.prod hQ)
    have hAR := polyTime_fImp.comp (hA.prod hR)
    have hAQR := polyTime_fImp.comp (hA.prod hQR)
    have hAPQR := polyTime_fImp.comp (hA.prod hPQR)
    have hAQAR := polyTime_fImp.comp (hAQ.prod hAR)
    have hAPAQR := polyTime_fImp.comp (hAP.prod hAQR)
    have hAPAQAR := polyTime_fImp.comp (hAP.prod hAQAR)
    have hSqr := polyTime_fImp.comp (hAQR.prod hAQAR)
    have hE0 := polyTime_axK.comp (hPQR.prod hA)
    have hE1 := polyTime_mpEntry.comp (hAPQR.prod (hCurIdx.prod hO))
    have hE2 := polyTime_axS.comp (hA.prod (hP.prod hQR))
    have hE3 := polyTime_mpEntry.comp (hAPAQR.prod
      ((binary_add.comp (hO.prod (const 1))).prod (binary_add.comp (hO.prod (const 2)))))
    have hE4 := polyTime_axS.comp (hA.prod (hQ.prod hR))
    have hE5 := polyTime_axK.comp (hSqr.prod hAP)
    have hE6 := polyTime_mpEntry.comp ((polyTime_fImp.comp (hAP.prod hSqr)).prod
      ((binary_add.comp (hO.prod (const 4))).prod (binary_add.comp (hO.prod (const 5)))))
    have hE7 := polyTime_axS.comp (hAP.prod (hAQR.prod hAQAR))
    have hE8 := polyTime_mpEntry.comp ((polyTime_fImp.comp (hAPAQR.prod hAPAQAR)).prod
      ((binary_add.comp (hO.prod (const 6))).prod (binary_add.comp (hO.prod (const 7)))))
    have hE9 := polyTime_mpEntry.comp (hAPAQAR.prod
      ((binary_add.comp (hO.prod (const 3))).prod (binary_add.comp (hO.prod (const 8)))))
    have hL := (cons encQBFeFregeEntry).comp (hE0.prod
      ((cons encQBFeFregeEntry).comp (hE1.prod
        ((cons encQBFeFregeEntry).comp (hE2.prod
          ((cons encQBFeFregeEntry).comp (hE3.prod
            ((cons encQBFeFregeEntry).comp (hE4.prod
              ((cons encQBFeFregeEntry).comp (hE5.prod
                ((cons encQBFeFregeEntry).comp (hE6.prod
                  ((cons encQBFeFregeEntry).comp (hE7.prod
                    ((cons encQBFeFregeEntry).comp (hE8.prod
                      ((cons encQBFeFregeEntry).comp (hE9.prod (const []))))))))))))))))))))
    exact ((listAppend encQBFeFregeEntry).comp (hAcc.prod hL)).prod (hAP.prod (hAQ.prod hAR))
  let inv (p : ((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ) (pref : List (Formula ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) : Prop :=
    st.1.length = 5 + 10 * pref.length ∧
    (encFormula st.2.1).length ≤ (encFormula p.1.1.2).length + (encFormula p.1.2).length + 11 +
      (encList encFormula pref).length + 11 * pref.length ∧
    (encFormula st.2.2.1).length ≤ (encFormula p.1.1.2).length +
      (encList encFormula pref).length + 11 * pref.length ∧
    (encFormula st.2.2.2).length ≤ (encFormula p.1.2).length +
      (encList encFormula pref).length + 11 * pref.length ∧
    (encList encQBFeFregeEntry st.1).length ≤
      (5 + 10 * pref.length) * (2000 * ((encFormula p.1.1.2).length + (encFormula p.1.2).length +
        (encList encFormula p.1.1.1).length + 11 * p.1.1.1.length + (encNat p.2).length + 100))
  have hpoly : PolyBounded (fun p : ((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ ↦
      (encIn p).length) (fun p ↦ 8000000 * ((encIn p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 8000000 2 fun _ ↦ le_rfl
  have hfold := (foldlWith_spec (step := stepFn) hP2 hrev hbase hstep inv
    (fun p ↦ by
      set M := (encFormula p.1.1.2).length + (encFormula p.1.2).length +
        (encList encFormula p.1.1.1).length + 11 * p.1.1.1.length + (encNat p.2).length + 100
      set q := Formula.imp p.1.1.2 p.1.2
      have hq : (encFormula q).length = (encFormula p.1.1.2).length +
          (encFormula p.1.2).length + 11 := length_encFormula_imp _ _
      have h0 := length_encEntry_ax_s q (.imp q q) q
      have h1 := length_encEntry_ax_k q (.imp q q)
      have h2 := length_encEntry_mp (.imp (.imp q (.imp q q)) (.imp q q)) (p.2 + 1) p.2
      have h3 := length_encEntry_ax_k q q
      have h4 := length_encEntry_mp (.imp q q) (p.2 + 3) (p.2 + 2)
      have hn1 := length_encNat_add_le p.2 1
      have hn2 := length_encNat_add_le p.2 2
      have hn3 := length_encNat_add_le p.2 3
      have hc1 := encNat_len_le 1; have hc2 := encNat_len_le 2; have hc3 := encNat_len_le 3
      simp only [length_encFormula_imp] at h0 h1 h2 h3 h4
      refine ⟨rfl, by dsimp only [q] at hq; simp; omega, by simp, by simp, ?_⟩
      dsimp only [q] at h0 h1 h2 h3 h4 hq
      simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
        mul_zero, add_zero]
      omega)
    (fun p pref st a hpre ⟨hlen, hP, hQ, hR, hacc⟩ ↦ by
      rcases st with ⟨acc, P, Q, R⟩
      dsimp only [stepFn] at ⊢
      change acc.length = _ at hlen
      change (encFormula P).length ≤ _ at hP
      change (encFormula Q).length ≤ _ at hQ
      change (encFormula R).length ≤ _ at hR
      change (encList encQBFeFregeEntry acc).length ≤ _ at hacc
      have haMem : a ∈ p.1.1.1 := List.mem_reverse.1 (hpre.subset (by simp))
      have haLen := length_encList_mem_le encFormula haMem
      have hprefLe : pref.length + 1 ≤ p.1.1.1.length := by
        simpa [List.length_reverse] using hpre.length_le
      set M := (encFormula p.1.1.2).length + (encFormula p.1.2).length +
        (encList encFormula p.1.1.1).length + 11 * p.1.1.1.length + (encNat p.2).length + 100
      have hoEnc : (encNat (p.2 + acc.length)).length ≤ 2 * M := by
        have h1 := length_encNat_add_le p.2 acc.length
        have h2 := encNat_len_le acc.length
        omega
      have hoK : ∀ d ≤ 8, (encNat (p.2 + acc.length + d)).length ≤ 2 * M + 10 := fun d hd ↦ by
        have h1 := length_encNat_add_le (p.2 + acc.length) d
        have h2 := encNat_len_le d
        omega
      have hci : (encNat (p.2 + acc.length - 1)).length ≤ 2 * M :=
        (length_encNat_le_of_le (Nat.sub_le _ _)).trans hoEnc
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.1.1).length := by
        have h1 := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at h1
        rw [length_encList_append_eq, length_encList_reverse_eq] at h1; omega
      have hPB : (encFormula P).length ≤ 2 * M := by omega
      have hQB : (encFormula Q).length ≤ 2 * M := by omega
      have hRB : (encFormula R).length ≤ 2 * M := by omega
      set qr := Formula.imp Q R
      set o := p.2 + acc.length
      have hE0 := length_encEntry_ax_k (.imp P qr) a
      have hE1 := length_encEntry_mp (.imp a (.imp P qr)) (o - 1) o
      have hE2 := length_encEntry_ax_s a P qr
      have hE3 := length_encEntry_mp (.imp (.imp a P) (.imp a qr)) (o + 1) (o + 2)
      have hE4 := length_encEntry_ax_s a Q R
      have hE5 := length_encEntry_ax_k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P)
      have hE6 := length_encEntry_mp
        (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
        (o + 4) (o + 5)
      have hE7 := length_encEntry_ax_s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R))
      have hE8 := length_encEntry_mp (.imp (.imp (.imp a P) (.imp a qr))
        (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))) (o + 6) (o + 7)
      have hE9 := length_encEntry_mp (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))) (o + 3) (o + 8)
      have hn1 := hoK 1 (by decide); have hn2 := hoK 2 (by decide)
      have hn3 := hoK 3 (by decide); have hn4 := hoK 4 (by decide)
      have hn5 := hoK 5 (by decide); have hn6 := hoK 6 (by decide)
      have hn7 := hoK 7 (by decide); have hn8 := hoK 8 (by decide)
      simp only [qr, length_encFormula_imp] at hE0 hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hE9
      have hstepLen : (encList encQBFeFregeEntry [
          (.imp (.imp P qr) (.imp a (.imp P qr)), .ax (.k (.imp P qr) a)),
          (.imp a (.imp P qr), .mp (o - 1) o),
          (.imp (.imp a (.imp P qr)) (.imp (.imp a P) (.imp a qr)), .ax (.s a P qr)),
          (.imp (.imp a P) (.imp a qr), .mp (o + 1) (o + 2)),
          (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)), .ax (.s a Q R)),
          (.imp (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))
            (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
            .ax (.k (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))) (.imp a P))),
          (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))), .mp (o + 4) (o + 5)),
          (.imp (.imp (.imp a P) (.imp (.imp a qr) (.imp (.imp a Q) (.imp a R))))
            (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)))),
            .ax (.s (.imp a P) (.imp a qr) (.imp (.imp a Q) (.imp a R)))),
          (.imp (.imp (.imp a P) (.imp a qr)) (.imp (.imp a P) (.imp (.imp a Q) (.imp a R))),
            .mp (o + 6) (o + 7)),
          (.imp (.imp a P) (.imp (.imp a Q) (.imp a R)), .mp (o + 3) (o + 8))]).length ≤
          10 * (2000 * M) := by
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
        dsimp only [qr]; omega
      refine ⟨by simp [hlen]; omega, by
          rw [length_encFormula_imp, length_encList_append_eq]
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
            List.length_singleton]
          omega, by
          rw [length_encFormula_imp, length_encList_append_eq]
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
            List.length_singleton]
          omega, by
          rw [length_encFormula_imp, length_encList_append_eq]
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil,
            List.length_singleton]
          omega,
        ?_⟩
      rw [length_encList_append_eq]
      have hmul : (5 + 10 * (pref ++ [a]).length) * (2000 * M) =
          (5 + 10 * pref.length) * (2000 * M) + 10 * (2000 * M) := by
        simp only [List.length_append, List.length_singleton]; ring
      rw [hmul]; omega)
    hpoly
    (fun p pref st hpre ⟨hlen, hP, hQ, hR, hacc⟩ ↦ by
      set N := (encIn p).length
      have hN1 : (encList encFormula p.1.1.1).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hN2 : (encFormula p.1.1.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
      have hN3 : (encFormula p.1.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
      have hN4 : (encNat p.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
      have hLenN : p.1.1.1.length ≤ N := by
        have : p.1.1.1.length ≤ (encList encFormula p.1.1.1).length := by
          induction p.1.1.1 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hprefLe : pref.length ≤ N := by
        have := hpre.length_le; dsimp only [Function.comp_def] at this
        rw [List.length_reverse] at this; omega
      have hprefEnc : (encList encFormula pref).length ≤ (encList encFormula p.1.1.1).length := by
        have := length_encList_prefix_le encFormula hpre
        dsimp only [Function.comp_def] at this; rw [length_encList_reverse_eq] at this; exact this
      have haccB : (encList encQBFeFregeEntry st.1).length ≤
          (5 + 10 * N) * (2000 * (15 * N + 100)) :=
        hacc.trans (Nat.mul_le_mul (by omega) (by omega))
      obtain ⟨hsq, hlin, hpos⟩ := sq_le_succ_sq N
      have hexp : ((encIn p).length + 1) ^ 2 = (N + 1) * (N + 1) := pow_two _
      have h1 : (5 + 10 * N) * (2000 * (15 * N + 100)) =
          300000 * (N * N) + 2150000 * N + 1000000 := by ring
      rw [h1] at haccB; rw [hexp]
      simp only [encSt, encF3, length_encPair]
      omega)).1
  exact ((fst (encList encQBFeFregeEntry) encF3).comp hfold).of_enc_eq fun p ↦ by
    congr 1; dsimp only [Function.comp_def]
    exact chunkImpsDist_eq_foldl_reverse p.1.1.1 p.1.1.2 p.1.2 p.2

/-- Polynomial-time computability of `chunkImpsMp`. -/
theorem computableInPolyTime_chunkImpsMp :
    ComputableInPolyTime
      (fun p : ((((List (Formula ℕ) × Formula ℕ) × Formula ℕ) × ℕ) × ℕ) × ℕ ↦
        chunkImpsMp p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encList encFormula) encFormula) encFormula)
        encNat) encNat) encNat)
      (encList encQBFeFregeEntry) := by
  have hP1 := fst (encPair (encPair (encPair (encPair (encList encFormula) encFormula) encFormula)
    encNat) encNat) encNat
  have hΔ := hP1.fst'.fst'.fst'.fst'
  have hΦ := hP1.fst'.fst'.fst'.snd'
  have hΨ := hP1.fst'.fst'.snd'
  have hI1 := hP1.fst'.snd'
  have hI2 := hP1.snd'
  have hOff := snd (encPair (encPair (encPair (encPair (encList encFormula) encFormula) encFormula)
    encNat) encNat) encNat
  have hC := computableInPolyTime_chunkImpsDist.comp (((hΔ.prod hΦ).prod hΨ).prod hOff)
  have hDist := binary_sub.comp ((binary_add.comp (hOff.prod (unary_to_binary.comp
    ((length_list encQBFeFregeEntry).comp hC)))).prod (const 1))
  have hImpsΦ := computableInPolyTime_imps.comp (hΔ.prod hΦ)
  have hImpsΨ := computableInPolyTime_imps.comp (hΔ.prod hΨ)
  have hE1 := polyTime_mpEntry.comp
    ((polyTime_fImp.comp (hImpsΦ.prod hImpsΨ)).prod (hI1.prod hDist))
  have hE2 := polyTime_mpEntry.comp
    (hImpsΨ.prod (hI2.prod (binary_add.comp (hDist.prod (const 1)))))
  have hTail := (cons encQBFeFregeEntry).comp
    (hE1.prod ((cons encQBFeFregeEntry).comp (hE2.prod (const []))))
  exact (listAppend encQBFeFregeEntry).comp (hC.prod hTail)

private theorem quad_lt_two_pow (N : ℕ) : 17 * N ^ 2 + 7 * N < 2 ^ (2 * N + 10) := by
  have hlt : ∀ m, m + 1 ≤ 2 ^ m := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ihm => rw [pow_succ]; omega
  have hN := hlt N
  have hsq : N ^ 2 ≤ 2 ^ (2 * N) := by
    have := Nat.pow_le_pow_left (show N ≤ 2 ^ N by omega) 2
    simpa only [← pow_mul, mul_comm N 2] using this
  have h210 : 2 ^ (2 * N + 10) = 1024 * 2 ^ (2 * N) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 from rfl, mul_comm]
  have hpos : 1 ≤ 2 ^ (2 * N) := Nat.one_le_pow _ _ (by omega)
  have hle : 17 * N ^ 2 + 7 * N ≤ 24 * N ^ 2 + 7 := by
    cases N with
    | zero => simp
    | succ k => nlinarith
  omega

private theorem length_enc_chunkImpsDist_le {Γ : List (Formula ℕ)} {a rem : Formula ℕ} {o N : ℕ}
    (hΓlen : Γ.length ≤ N) (hΓenc : (encList encFormula Γ).length ≤ N)
    (haLen : (encFormula a).length ≤ N) (hremLen : (encFormula rem).length ≤ 13 * N)
    (hoEnc : (encNat o).length ≤ 10 * N + 20) :
    (encList encQBFeFregeEntry (chunkImpsDist Γ a rem o)).length ≤
      (5 + 10 * N) * (10000 * (N + 1)) := by
  have haux : ∀ (l : List (Formula ℕ)),
      l.length ≤ N → (encList encFormula l).length ≤ N →
      let res := l.foldr (fun (x : Formula ℕ)
          (s : List (Formula ℕ × QBFeFregeStep) × Formula ℕ × Formula ℕ × Formula ℕ) ↦
        let (acc', P, Q, R) := s
        let curIdx' := o + acc'.length - 1
        let o' := o + acc'.length
        let qr := Formula.imp Q R
        let step' : List (Formula ℕ × QBFeFregeStep) :=
          [(.imp (.imp P qr) (.imp x (.imp P qr)), .ax (.k (.imp P qr) x)),
           (.imp x (.imp P qr), .mp curIdx' o'),
           (.imp (.imp x (.imp P qr)) (.imp (.imp x P) (.imp x qr)), .ax (.s x P qr)),
           (.imp (.imp x P) (.imp x qr), .mp (o' + 1) (o' + 2)),
           (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)), .ax (.s x Q R)),
           (.imp (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)))
              (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)))),
              .ax (.k (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))) (.imp x P))),
           (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))),
              .mp (o' + 4) (o' + 5)),
           (.imp (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))))
              (.imp (.imp (.imp x P) (.imp x qr))
                (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)))),
              .ax (.s (.imp x P) (.imp x qr) (.imp (.imp x Q) (.imp x R)))),
           (.imp (.imp (.imp x P) (.imp x qr))
              (.imp (.imp x P) (.imp (.imp x Q) (.imp x R))), .mp (o' + 6) (o' + 7)),
           (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)), .mp (o' + 3) (o' + 8))]
        (acc' ++ step', .imp x P, .imp x Q, .imp x R))
        ([(.imp (.imp (.imp a rem) (.imp (.imp (.imp a rem) (.imp a rem)) (.imp a rem)))
            (.imp (.imp (.imp a rem) (.imp (.imp a rem) (.imp a rem)))
              (.imp (.imp a rem) (.imp a rem))),
            .ax (.s (.imp a rem) (.imp (.imp a rem) (.imp a rem)) (.imp a rem))),
          (.imp (.imp a rem) (.imp (.imp (.imp a rem) (.imp a rem)) (.imp a rem)),
            .ax (.k (.imp a rem) (.imp (.imp a rem) (.imp a rem)))),
          (.imp (.imp (.imp a rem) (.imp (.imp a rem) (.imp a rem)))
            (.imp (.imp a rem) (.imp a rem)), .mp (o + 1) o),
          (.imp (.imp a rem) (.imp (.imp a rem) (.imp a rem)),
            .ax (.k (.imp a rem) (.imp a rem))),
          (.imp (.imp a rem) (.imp a rem), .mp (o + 3) (o + 2))], .imp a rem, a, rem)
      res.1.length = 5 + 10 * l.length ∧
      (encFormula res.2.1).length ≤ 14 * N + 11 + (encList encFormula l).length + 11 * l.length ∧
      (encFormula res.2.2.1).length ≤ N + (encList encFormula l).length + 11 * l.length ∧
      (encFormula res.2.2.2).length ≤ 13 * N + (encList encFormula l).length + 11 * l.length ∧
      (encList encQBFeFregeEntry res.1).length ≤
        (5 + 10 * l.length) * (10000 * (N + 1)) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      set q := Formula.imp a rem
      have hq : (encFormula q).length ≤ 14 * N + 11 := by
        rw [length_encFormula_imp]; omega
      have h0 := length_encEntry_ax_s q (.imp q q) q
      have h1 := length_encEntry_ax_k q (.imp q q)
      have h2 := length_encEntry_mp (.imp (.imp q (.imp q q)) (.imp q q)) (o + 1) o
      have h3 := length_encEntry_ax_k q q
      have h4 := length_encEntry_mp (.imp q q) (o + 3) (o + 2)
      have hn1 := length_encNat_add_le o 1
      have hn2 := length_encNat_add_le o 2
      have hn3 := length_encNat_add_le o 3
      have hc1 := encNat_len_le 1; have hc2 := encNat_len_le 2; have hc3 := encNat_len_le 3
      simp only [length_encFormula_imp] at h0 h1 h2 h3 h4
      refine ⟨rfl, by dsimp only [q] at hq; simp; omega, by simp; omega, by simp; omega, ?_⟩
      have hqEq : q = Formula.imp a rem := rfl
      rw [hqEq] at h0 h1 h2 h3 h4 hq ⊢
      simp only [List.foldr_nil, encList_cons, encList_nil, List.length_append, length_frame,
        List.length_nil, mul_zero, add_zero]
      omega
    | cons x t ih =>
      intro hlenT hencT
      have hxLen : (encFormula x).length ≤ N := by
        simp only [encList_cons, List.length_append, length_frame] at hencT; omega
      have htEnc : (encList encFormula t).length ≤ N := by
        simp only [encList_cons, List.length_append, length_frame] at hencT; omega
      obtain ⟨hl, hP, hQ, hR, hacc'⟩ := ih (by simp at hlenT; omega) htEnc
      dsimp only at hl hP hQ hR hacc' ⊢
      simp only [List.foldr_cons]
      set res := t.foldr _ _
      set P := res.2.1; set Q := res.2.2.1; set R := res.2.2.2
      set qr := Formula.imp Q R
      set o' := o + res.1.length
      have ho' : (encNat o').length ≤ 24 * N + 40 := by
        have h1 := length_encNat_add_le o res.1.length
        have h2 := encNat_len_le res.1.length
        have h3 : res.1.length ≤ 10 * N + 5 := by simp at hlenT; omega
        dsimp only [o']; omega
      have ho'K : ∀ d ≤ 8, (encNat (o' + d)).length ≤ 24 * N + 50 := fun d hd ↦ by
        have h1 := length_encNat_add_le o' d
        have h2 := encNat_len_le d
        omega
      have hci' : (encNat (o' - 1)).length ≤ 24 * N + 40 :=
        (length_encNat_le_of_le (Nat.sub_le _ _)).trans ho'
      have hE0 := length_encEntry_ax_k (.imp P qr) x
      have hE1 := length_encEntry_mp (.imp x (.imp P qr)) (o' - 1) o'
      have hE2 := length_encEntry_ax_s x P qr
      have hE3 := length_encEntry_mp (.imp (.imp x P) (.imp x qr)) (o' + 1) (o' + 2)
      have hE4 := length_encEntry_ax_s x Q R
      have hE5 := length_encEntry_ax_k (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)))
        (.imp x P)
      have hE6 := length_encEntry_mp (.imp (.imp x P) (.imp (.imp x qr)
        (.imp (.imp x Q) (.imp x R)))) (o' + 4) (o' + 5)
      have hE7 := length_encEntry_ax_s (.imp x P) (.imp x qr) (.imp (.imp x Q) (.imp x R))
      have hE8 := length_encEntry_mp (.imp (.imp (.imp x P) (.imp x qr))
        (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)))) (o' + 6) (o' + 7)
      have hE9 := length_encEntry_mp (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)))
        (o' + 3) (o' + 8)
      have hn1 := ho'K 1 (by decide); have hn2 := ho'K 2 (by decide)
      have hn3 := ho'K 3 (by decide); have hn4 := ho'K 4 (by decide)
      have hn5 := ho'K 5 (by decide); have hn6 := ho'K 6 (by decide)
      have hn7 := ho'K 7 (by decide); have hn8 := ho'K 8 (by decide)
      simp only [qr, length_encFormula_imp] at hE0 hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8 hE9
      have hPB : (encFormula P).length ≤ 26 * N + 11 := by simp at hlenT; omega
      have hQB : (encFormula Q).length ≤ 13 * N := by simp at hlenT; omega
      have hRB : (encFormula R).length ≤ 25 * N := by simp at hlenT; omega
      have hstepL : (encList encQBFeFregeEntry [
          (.imp (.imp P qr) (.imp x (.imp P qr)), .ax (.k (.imp P qr) x)),
          (.imp x (.imp P qr), .mp (o' - 1) o'),
          (.imp (.imp x (.imp P qr)) (.imp (.imp x P) (.imp x qr)), .ax (.s x P qr)),
          (.imp (.imp x P) (.imp x qr), .mp (o' + 1) (o' + 2)),
          (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)), .ax (.s x Q R)),
          (.imp (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)))
            (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R)))),
            .ax (.k (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))) (.imp x P))),
          (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))),
            .mp (o' + 4) (o' + 5)),
          (.imp (.imp (.imp x P) (.imp (.imp x qr) (.imp (.imp x Q) (.imp x R))))
            (.imp (.imp (.imp x P) (.imp x qr))
              (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)))),
            .ax (.s (.imp x P) (.imp x qr) (.imp (.imp x Q) (.imp x R)))),
          (.imp (.imp (.imp x P) (.imp x qr))
            (.imp (.imp x P) (.imp (.imp x Q) (.imp x R))), .mp (o' + 6) (o' + 7)),
          (.imp (.imp x P) (.imp (.imp x Q) (.imp x R)), .mp (o' + 3) (o' + 8))]).length ≤
          10 * (10000 * (N + 1)) := by
        simp only [encList_cons, encList_nil, List.length_append, length_frame,
          List.length_nil]
        dsimp only [qr]; omega
      refine ⟨by simp [hl]; omega,
        by dsimp only [P] at hP ⊢; simp only [length_encFormula_imp, encList_cons,
          List.length_append, length_frame, List.length_cons]; omega,
        by dsimp only [Q] at hQ ⊢; simp only [length_encFormula_imp, encList_cons,
          List.length_append, length_frame, List.length_cons]; omega,
        by dsimp only [R] at hR ⊢; simp only [length_encFormula_imp, encList_cons,
          List.length_append, length_frame, List.length_cons]; omega, ?_⟩
      rw [length_encList_append_eq]
      have hmul : (5 + 10 * (x :: t).length) * (10000 * (N + 1)) =
          (5 + 10 * t.length) * (10000 * (N + 1)) + 10 * (10000 * (N + 1)) := by
        simp only [List.length_cons]; ring
      rw [hmul]; omega
  exact (haux Γ hΓlen hΓenc).2.2.2.2.trans (Nat.mul_le_mul_right _ (by omega))

/-- Polynomial-time computability of `chunkImpsElim`. -/
theorem computableInPolyTime_chunkImpsElim :
    ComputableInPolyTime
      (fun p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ ↦
        chunkImpsElim p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair (encList encFormula) (encList encFormula))
        encFormula) encNat) (encList encNat)) encNat)
      (encList encQBFeFregeEntry) := by
  let encIn := encPair
    (encPair (encPair (encPair (encPair (encList encFormula) (encList encFormula))
      encFormula) encNat) (encList encNat)) encNat
  let encPar := encPair
    (encPair (encPair (encList encFormula) (encList encFormula)) encFormula) encNat
  let encSt := encPair (encList encQBFeFregeEntry) encNat
  let encItem := encPair (encPair encFormula encNat) encUnary
  have hP1 := fst
    (encPair (encPair (encPair (encPair (encList encFormula) (encList encFormula))
      encFormula) encNat) (encList encNat)) encNat
  have hP2 := snd
    (encPair (encPair (encPair (encPair (encList encFormula) (encList encFormula))
      encFormula) encNat) (encList encNat)) encNat
  have hpar : ComputableInPolyTime
      (fun p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ ↦
        (((p.1.1.1.1.1, p.1.1.1.1.2), p.1.1.1.2), p.2)) encIn encPar :=
    (((hP1.fst'.fst'.fst'.fst'.prod hP1.fst'.fst'.fst'.snd').prod
      hP1.fst'.fst'.snd').prod hP2)
  have hlist : ComputableInPolyTime
      (fun p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ ↦
        ((p.1.1.1.1.2.zip p.1.2).zipIdx)) encIn (encList encItem) :=
    (zipIdx (encPair encFormula encNat)).comp
      ((zip encFormula encNat).comp (hP1.fst'.fst'.fst'.snd'.prod hP1.snd'))
  have hinit : ComputableInPolyTime
      (fun p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ ↦
        (([] : List (Formula ℕ × QBFeFregeStep)), p.1.1.2)) encIn encSt :=
    (const []).prod hP1.fst'.snd'
  let stepFn (par : ((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ)
      (st : List (Formula ℕ × QBFeFregeStep) × ℕ) (item : (Formula ℕ × ℕ) × ℕ) :=
    let Γ := par.1.1.1
    let Δ := par.1.1.2
    let φ := par.1.2
    let off := par.2
    let (acc, curIdx) := st
    let ((a, iArg), k) := item
    let c := chunkImpsMp Γ a (imps (Δ.drop (k + 1)) φ) curIdx iArg (off + acc.length)
    (acc ++ c, off + acc.length + c.length - 1)
  have hstep : ComputableInPolyTime
      (fun q : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) ×
          (List (Formula ℕ × QBFeFregeStep) × ℕ)) × ((Formula ℕ × ℕ) × ℕ) ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encPar encSt) encItem) encSt := by
    have hS1 := fst (encPair encPar encSt) encItem
    have hS2 := snd (encPair encPar encSt) encItem
    have hΓ := hS1.fst'.fst'.fst'.fst'
    have hΔ := hS1.fst'.fst'.fst'.snd'
    have hΦ := hS1.fst'.fst'.snd'
    have hOff := hS1.fst'.snd'
    have hAcc := hS1.snd'.fst'
    have hCurIdx := hS1.snd'.snd'
    have hA := hS2.fst'.fst'
    have hIArg := hS2.fst'.snd'
    have hK := hS2.snd'
    have hDrop := listDropWithInput hΔ (unary_add.comp (hK.prod (const 1)))
    have hRem := computableInPolyTime_imps.comp (hDrop.prod hΦ)
    have hO := binary_add.comp (hOff.prod (unary_to_binary.comp
      ((length_list encQBFeFregeEntry).comp hAcc)))
    have hC := computableInPolyTime_chunkImpsMp.comp
      (((((hΓ.prod hA).prod hRem).prod hCurIdx).prod hIArg).prod hO)
    have hNextIdx := binary_sub.comp ((binary_add.comp (hO.prod (unary_to_binary.comp
      ((length_list encQBFeFregeEntry).comp hC)))).prod (const 1))
    exact ((listAppend encQBFeFregeEntry).comp (hAcc.prod hC)).prod hNextIdx
  let inv (p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ)
      (pref : List ((Formula ℕ × ℕ) × ℕ))
      (st : List (Formula ℕ × QBFeFregeStep) × ℕ) : Prop :=
    st.1.length ≤ pref.length * (7 + 10 * p.1.1.1.1.1.length) ∧
    st.2 ≤ p.1.1.2 + p.2 + pref.length * (7 + 10 * p.1.1.1.1.1.length) ∧
    (encList encQBFeFregeEntry st.1).length ≤
      pref.length * (2000000 * ((encIn p).length + 1) ^ 2)
  have hpoly : PolyBounded
      (fun p : ((((List (Formula ℕ) × List (Formula ℕ)) × Formula ℕ) × ℕ) × List ℕ) × ℕ ↦
        (encIn p).length)
      (fun p ↦ 4000100 * ((encIn p).length + 1) ^ 3 + 100) :=
    PolyBounded.of_forall_le 4000200 3 fun p ↦ by
      have h1 : 1 ≤ ((encIn p).length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have h2 : 4000200 * ((encIn p).length + 1) ^ 3 =
          4000100 * ((encIn p).length + 1) ^ 3 + 100 * ((encIn p).length + 1) ^ 3 := by ring
      omega
  have hfold := (foldlWith_spec (step := stepFn) hpar hlist hinit hstep inv
    (fun _ ↦ ⟨by simp, by simp, by simp⟩)
    (fun p pref st item hpre ⟨hlen, hidx, hacc⟩ ↦ by
      rcases st with ⟨acc, curIdx⟩
      rcases item with ⟨⟨a, iArg⟩, k⟩
      dsimp only [stepFn] at ⊢
      change acc.length ≤ _ at hlen
      change curIdx ≤ _ at hidx
      change (encList encQBFeFregeEntry acc).length ≤ _ at hacc
      set N := (encIn p).length
      have hΓenc : (encList encFormula p.1.1.1.1.1).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hΔenc : (encList encFormula p.1.1.1.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hΦenc : (encFormula p.1.1.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hI0enc : (encNat p.1.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hArgsEnc : (encList encNat p.1.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hOffEnc : (encNat p.2).length ≤ N := by
        simp only [N, encIn, length_encPair]; omega
      have hmem : ((a, iArg), k) ∈ (p.1.1.1.1.2.zip p.1.2).zipIdx := hpre.subset (by simp)
      have hΓlen : p.1.1.1.1.1.length ≤ N := by
        have : p.1.1.1.1.1.length ≤ (encList encFormula p.1.1.1.1.1).length := by
          induction p.1.1.1.1.1 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hΔlen : p.1.1.1.1.2.length ≤ N := by
        have : p.1.1.1.1.2.length ≤ (encList encFormula p.1.1.1.1.2).length := by
          induction p.1.1.1.1.2 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hprefLe : pref.length + 1 ≤ N := by
        have h1 := hpre.length_le
        simp only [List.length_append, List.length_singleton] at h1
        have h2 : ((p.1.1.1.1.2.zip p.1.2).zipIdx).length ≤ p.1.1.1.1.2.length := by
          simp [List.length_zip]
        omega
      have hmemZip : (a, iArg) ∈ p.1.1.1.1.2.zip p.1.2 := by
        have hg := (List.mem_zipIdx_iff_getElem? (l := p.1.1.1.1.2.zip p.1.2)).1 hmem
        exact List.mem_of_getElem? hg
      have haLen : (encFormula a).length ≤ N :=
        (length_encList_mem_le encFormula (List.of_mem_zip hmemZip).1).trans hΔenc
      have hiArgLen : (encNat iArg).length ≤ N :=
        (length_encList_mem_le encNat (List.of_mem_zip hmemZip).2).trans hArgsEnc
      have hremLen : (encFormula (imps (p.1.1.1.1.2.drop (k + 1)) p.1.1.1.2)).length ≤ 13 * N := by
        have haux : ∀ (l : List (Formula ℕ)),
            (encFormula (imps l p.1.1.1.2)).length ≤
              (encFormula p.1.1.1.2).length + (encList encFormula l).length + 11 * l.length := by
          intro l; induction l with
          | nil => simp
          | cons x t ih =>
            simp only [imps_cons, length_encFormula_imp, encList_cons, List.length_append,
              length_frame, List.length_cons]
            omega
        have h1 := haux (p.1.1.1.1.2.drop (k + 1))
        have h2 := length_encList_drop_le encFormula p.1.1.1.1.2 (k + 1)
        have h3 : (p.1.1.1.1.2.drop (k + 1)).length ≤ p.1.1.1.1.2.length := by
          simp [List.length_drop]
        omega
      have hcLenEq : (chunkImpsMp p.1.1.1.1.1 a
          (imps (p.1.1.1.1.2.drop (k + 1)) p.1.1.1.2) curIdx iArg
          (p.2 + acc.length)).length = 7 + 10 * p.1.1.1.1.1.length :=
        length_chunkImpsMp _ _ _ _ _ _
      have hcEnc : (encList encQBFeFregeEntry (chunkImpsMp p.1.1.1.1.1 a
          (imps (p.1.1.1.1.2.drop (k + 1)) p.1.1.1.2) curIdx iArg
          (p.2 + acc.length))).length ≤ 2000000 * (N + 1) ^ 2 := by
        set Γ := p.1.1.1.1.1
        set rem := imps (p.1.1.1.1.2.drop (k + 1)) p.1.1.1.2
        set o := p.2 + acc.length
        have hstLenB : acc.length ≤ 17 * N ^ 2 + 7 * N := by
          have h1 : pref.length * (7 + 10 * Γ.length) ≤ N * (7 + 10 * N) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : N * (7 + 10 * N) = 10 * N ^ 2 + 7 * N := by ring
          omega
        have hoEnc : (encNat o).length ≤ 10 * N + 20 := by
          have h1 := length_encNat_add_le p.2 acc.length
          have h2 : (encNat acc.length).length ≤ 8 * N + 16 := by
            have hle := length_encNat_le_of_le hstLenB
            have hsz := Nat.size_le.2 (quad_lt_two_pow N)
            simp only [length_encNat_eq] at hle ⊢; omega
          dsimp only [o]; omega
        have hcurEnc : (encNat curIdx).length ≤ 12 * N + 24 := by
          have h1 := length_encNat_le_of_le hidx
          have h2 := length_encNat_add_le (p.1.1.2 + p.2) (pref.length * (7 + 10 * Γ.length))
          have h3 := length_encNat_add_le p.1.1.2 p.2
          have hle : pref.length * (7 + 10 * Γ.length) ≤ 17 * N ^ 2 + 7 * N := by
            have hA := Nat.mul_le_mul (show pref.length ≤ N by omega)
              (show 7 + 10 * Γ.length ≤ 7 + 10 * N by omega)
            have hB : N * (7 + 10 * N) = 10 * N ^ 2 + 7 * N := by ring
            omega
          have h4 := length_encNat_le_of_le hle
          have hsz := Nat.size_le.2 (quad_lt_two_pow N)
          simp only [length_encNat_eq] at h1 h2 h3 h4 hI0enc hOffEnc ⊢; omega
        have hdistEnc := length_enc_chunkImpsDist_le hΓlen hΓenc haLen hremLen hoEnc
        have htailEnc : (encList encQBFeFregeEntry [
            (.imp (imps Γ a) (imps Γ rem), .mp curIdx (o + (chunkImpsDist Γ a rem o).length - 1)),
            (imps Γ rem, .mp iArg (o + (chunkImpsDist Γ a rem o).length - 1 + 1))]).length ≤
            2000 * (N + 1) := by
          have h1 : (encFormula (imps Γ a)).length ≤ 13 * N := by
            have haux : ∀ (l : List (Formula ℕ)) (f : Formula ℕ),
                (encFormula (imps l f)).length ≤ (encFormula f).length +
                  (encList encFormula l).length + 11 * l.length := by
              intro l f; induction l with
              | nil => simp
              | cons y s ih =>
                simp only [imps_cons, length_encFormula_imp, encList_cons, List.length_append,
                  length_frame, List.length_cons]; omega
            have := haux Γ a; omega
          have h2 : (encFormula (imps Γ rem)).length ≤ 25 * N := by
            have haux : ∀ (l : List (Formula ℕ)) (f : Formula ℕ),
                (encFormula (imps l f)).length ≤ (encFormula f).length +
                  (encList encFormula l).length + 11 * l.length := by
              intro l f; induction l with
              | nil => simp
              | cons y s ih =>
                simp only [imps_cons, length_encFormula_imp, encList_cons, List.length_append,
                  length_frame, List.length_cons]; omega
            have := haux Γ rem; omega
          have hdl := length_chunkImpsDist Γ a rem o
          have hdEnc : (encNat (o + (chunkImpsDist Γ a rem o).length - 1)).length ≤
              24 * N + 50 := by
            have hle : o + (chunkImpsDist Γ a rem o).length - 1 ≤ o + (5 + 10 * N) := by
              rw [hdl]; omega
            have h3 := length_encNat_le_of_le hle
            have h4 := length_encNat_add_le o (5 + 10 * N)
            have h5 := encNat_len_le (5 + 10 * N)
            omega
          have hdEnc1 : (encNat (o + (chunkImpsDist Γ a rem o).length - 1 + 1)).length ≤
              24 * N + 54 := by
            have := length_encNat_add_le (o + (chunkImpsDist Γ a rem o).length - 1) 1
            have := encNat_len_le 1; omega
          have he1 := length_encEntry_mp (.imp (imps Γ a) (imps Γ rem)) curIdx
            (o + (chunkImpsDist Γ a rem o).length - 1)
          have he2 := length_encEntry_mp (imps Γ rem) iArg
            (o + (chunkImpsDist Γ a rem o).length - 1 + 1)
          rw [length_encFormula_imp] at he1
          simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
          omega
        rw [length_encList_chunkImpsMp]
        have hlin : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self (N + 1)
        have hmul1 : (5 + 10 * N) * (10000 * (N + 1)) ≤ 10 * (N + 1) * (10000 * (N + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul2 : 10 * (N + 1) * (10000 * (N + 1)) = 100000 * ((N + 1) * (N + 1)) := by ring
        have hexp : (N + 1) ^ 2 = (N + 1) * (N + 1) := pow_two _
        omega
      refine ⟨by rw [List.length_append, hcLenEq]; simp only [List.length_append,
          List.length_singleton, Nat.add_mul, Nat.one_mul]; omega,
        by rw [hcLenEq]; simp only [List.length_append, List.length_singleton, Nat.add_mul,
          Nat.one_mul]; omega, ?_⟩
      rw [length_encList_append_eq]
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      dsimp only [N] at hacc hcEnc
      omega)
    hpoly
    (fun p pref st hpre ⟨hlen, hidx, hacc⟩ ↦ by
      set N := (encIn p).length
      have hΓlen : p.1.1.1.1.1.length ≤ N := by
        have hΓenc : (encList encFormula p.1.1.1.1.1).length ≤ N := by
          simp only [N, encIn, length_encPair]; omega
        have : p.1.1.1.1.1.length ≤ (encList encFormula p.1.1.1.1.1).length := by
          induction p.1.1.1.1.1 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hprefLe : pref.length ≤ N := by
        have h1 := hpre.length_le
        have h2 : ((p.1.1.1.1.2.zip p.1.2).zipIdx).length ≤ p.1.1.1.1.2.length := by
          simp [List.length_zip]
        have hΔenc : (encList encFormula p.1.1.1.1.2).length ≤ N := by
          simp only [N, encIn, length_encPair]; omega
        have : p.1.1.1.1.2.length ≤ (encList encFormula p.1.1.1.1.2).length := by
          induction p.1.1.1.1.2 with
          | nil => simp
          | cons _ _ ih => simp only [List.length_cons, encList_cons, List.length_append,
            length_frame]; omega
        omega
      have hidxEnc : (encNat st.2).length ≤ 12 * N + 24 := by
        have hI0 : (encNat p.1.1.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
        have hOff : (encNat p.2).length ≤ N := by simp only [N, encIn, length_encPair]; omega
        have h1 := length_encNat_le_of_le hidx
        have h2 := length_encNat_add_le (p.1.1.2 + p.2) (pref.length * (7 +
          10 * p.1.1.1.1.1.length))
        have h3 := length_encNat_add_le p.1.1.2 p.2
        have hle : pref.length * (7 + 10 * p.1.1.1.1.1.length) ≤ 17 * N ^ 2 + 7 * N := by
          have hA := Nat.mul_le_mul hprefLe (show 7 + 10 * p.1.1.1.1.1.length ≤ 7 + 10 * N by omega)
          have hB : N * (7 + 10 * N) = 10 * N ^ 2 + 7 * N := by ring
          omega
        have h4 := length_encNat_le_of_le hle
        have hsz := Nat.size_le.2 (quad_lt_two_pow N)
        simp only [length_encNat_eq] at h1 h2 h3 h4 hI0 hOff ⊢; omega
      have haccB : (encList encQBFeFregeEntry st.1).length ≤ N * (2000000 * (N + 1) ^ 2) :=
        hacc.trans (Nat.mul_le_mul_right _ hprefLe)
      have hmul : N * (2000000 * (N + 1) ^ 2) ≤ (N + 1) * (2000000 * (N + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.le_succ N)
      have hcub : (N + 1) * (2000000 * (N + 1) ^ 2) = 2000000 * (N + 1) ^ 3 := by ring
      have hlin3 : N + 1 ≤ (N + 1) ^ 3 := by
        have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have h2 := Nat.mul_le_mul_left (N + 1) h1
        simp [pow_succ']
      have hNcub : ((encIn p).length + 1) ^ 3 = (N + 1) ^ 3 := rfl
      simp only [encSt, length_encPair]
      omega)).1
  exact ((fst (encList encQBFeFregeEntry) encNat).comp hfold).of_enc_eq fun p ↦ by
    congr 1

end PrenexQBF
end PaperLib

