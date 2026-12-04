module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalCodeScanner

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConstructibleBounds

/-!
# Universal Transition-Table Lookup for Normalized Single-Work-Tape Turing Machines

Formalization under standard Lean axioms of the transition-table lookup subroutines for
normalized single-work-tape Turing machines over multi-tape register programs: reading current
symbols (`readCurrentSyms`), erasing the unary state while skipping `9 * q` entries
(`eraseStateAndSkip9`), advancing across symbol-pair offsets (`skipOffsetCode`), and reading the
target transition entry (`readUnaryToState`, `readEntryCode`).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.readCurrentSyms`: buffered input/work reader.
- `PaperLib.Computability.SchaeferHolantKernel.eraseStateAndSkip9`,
  `PaperLib.Computability.SchaeferHolantKernel.skipOffsetCode`: table-prefix skipping routines.
- `PaperLib.Computability.SchaeferHolantKernel.readUnaryToState`,
  `PaperLib.Computability.SchaeferHolantKernel.readEntryCode`: transition-entry decoders.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_eraseStateAndSkip9`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_skipOffsetCode`: unconditional termination
  and exact row-major index positioning.
- `PaperLib.Computability.SchaeferHolantKernel.exec_readUnaryToState`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_readEntryCode`: slack-bounded entry decoding.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 3, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel


/-! ### Section 1: Tape Helper Lemmas and Symbol Reader -/

private lemma encodeUnaryTape_update_none (m : ℕ) :
    Function.update (encodeUnaryTape (m + 1)) (m : ℤ) none = encodeUnaryTape m := by
  funext j
  by_cases hjm : j = (m : ℤ)
  · subst hjm; rw [Function.update_self, encodeUnaryTape_of_ge (le_refl _)]
  · rw [Function.update_of_ne hjm]
    by_cases hm1 : j = -1
    · rw [hm1, encodeUnaryTape_neg_one, encodeUnaryTape_neg_one]
    · by_cases hlt : 0 ≤ j ∧ j < (m : ℤ)
      · rw [encodeUnaryTape_of_lt hlt.1 (by omega), encodeUnaryTape_of_lt hlt.1 hlt.2]
      · by_cases hlt0 : j < -1
        · rw [encodeUnaryTape_of_lt_neg_one hlt0, encodeUnaryTape_of_lt_neg_one hlt0]
        · rw [encodeUnaryTape_of_ge (by omega), encodeUnaryTape_of_ge (by omega)]

private lemma encodeUnaryTape_update_true (m : ℕ) :
    Function.update (encodeUnaryTape m) (m : ℤ) (some (.bit true)) = encodeUnaryTape (m + 1) := by
  funext j
  by_cases hjm : j = (m : ℤ)
  · subst hjm; rw [Function.update_self, encodeUnaryTape_of_lt (by omega) (by omega)]
  · rw [Function.update_of_ne hjm]
    by_cases hm1 : j = -1
    · rw [hm1, encodeUnaryTape_neg_one, encodeUnaryTape_neg_one]
    · by_cases hlt : 0 ≤ j ∧ j < (m : ℤ)
      · rw [encodeUnaryTape_of_lt hlt.1 hlt.2, encodeUnaryTape_of_lt hlt.1 (by omega)]
      · by_cases hlt0 : j < -1
        · rw [encodeUnaryTape_of_lt_neg_one hlt0, encodeUnaryTape_of_lt_neg_one hlt0]
        · rw [encodeUnaryTape_of_ge (by omega), encodeUnaryTape_of_ge (by omega)]

private lemma simSym_toOptBool_map (o : Option Bool) :
    (match o.map SimSym.bit with | some (.bit b) => some b | _ => none) = o := by
  cases o <;> rfl

private def stepTwo {k : ℕ} (i₁ i₂ : Fin k)
    (f : SimReg → Option SimSym → Option SimSym →
      SimReg × Option SimSym × HeadMove × Option SimSym × HeadMove) :
    RegTapeAction SimReg k Bool SimSym :=
  fun r _ w ↦
    let res := f r (w i₁) (w i₂)
    (res.1,
     fun j ↦ if j = i₁ then res.2.1 else if j = i₂ then res.2.2.2.1 else w j,
     .stay,
     fun j ↦ if j = i₁ then res.2.2.1 else if j = i₂ then res.2.2.2.2 else .stay)

private lemma exec_stepTwo {k : ℕ} (i₁ i₂ : Fin k) (hneq : i₁ ≠ i₂) {input : List Bool}
    {r : SimReg} {s : TapeState k Bool SimSym input} {bound : ℕ}
    (f : SimReg → Option SimSym → Option SimSym →
      SimReg × Option SimSym × HeadMove × Option SimSym × HeadMove)
    (hs : s.UsesSpace bound)
    (hp₁ : |s.workPos i₁ + (f r (s.work i₁ (s.workPos i₁))
        (s.work i₂ (s.workPos i₂))).2.2.1.toInt| ≤ (bound : ℤ))
    (hp₂ : |s.workPos i₂ + (f r (s.work i₁ (s.workPos i₁))
        (s.work i₂ (s.workPos i₂))).2.2.2.2.toInt| ≤ (bound : ℤ)) :
    let res := f r (s.work i₁ (s.workPos i₁)) (s.work i₂ (s.workPos i₂))
    let s' := s.apply ((stepTwo i₁ i₂ f).toTapeAction r)
    (RegProg.act (stepTwo i₁ i₂ f)).Exec input (r, s) (res.1, s') 1 bound ∧
    s'.inPos = s.inPos ∧
    s'.workPos i₁ = s.workPos i₁ + res.2.2.1.toInt ∧
    s'.work i₁ = Function.update (s.work i₁) (s.workPos i₁) res.2.1 ∧
    s'.workPos i₂ = s.workPos i₂ + res.2.2.2.2.toInt ∧
    s'.work i₂ = Function.update (s.work i₂) (s.workPos i₂) res.2.2.2.1 ∧
    (∀ j, j ≠ i₁ → j ≠ i₂ → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
    s'.UsesSpace bound := by
  have hs' : (s.apply ((stepTwo i₁ i₂ f).toTapeAction r)).UsesSpace bound := by
    intro j
    by_cases hj1 : j = i₁
    · subst hj1
      refine ⟨by simpa [stepTwo, RegTapeAction.toTapeAction_apply] using hp₁, fun p hp ↦ ?_⟩
      simp only [TapeState.apply_work, stepTwo, RegTapeAction.toTapeAction_apply, ↓reduceIte]
      have hne : p ≠ s.workPos j := fun h ↦ absurd (hs j).1 (not_le_of_gt (h ▸ hp))
      rw [Function.update_of_ne hne]; exact (hs j).2 p hp
    · by_cases hj2 : j = i₂
      · subst hj2
        refine ⟨by simpa [stepTwo, RegTapeAction.toTapeAction_apply, hj1] using hp₂, fun p hp ↦ ?_⟩
        simp only [TapeState.apply_work, stepTwo, RegTapeAction.toTapeAction_apply, hj1, ↓reduceIte]
        have hne : p ≠ s.workPos j := fun h ↦ absurd (hs j).1 (not_le_of_gt (h ▸ hp))
        rw [Function.update_of_ne hne]; exact (hs j).2 p hp
      · simpa [stepTwo, RegTapeAction.toTapeAction_apply, hj1, hj2] using hs j
  have hin : (s.apply ((stepTwo i₁ i₂ f).toTapeAction r)).inPos = s.inPos := by
    simp [stepTwo, RegTapeAction.toTapeAction_apply]
  refine ⟨RegProg.Exec.act (f := stepTwo i₁ i₂ f) (r := r) hs hs', hin,
    by simp [stepTwo, RegTapeAction.toTapeAction_apply],
    by funext p; simp [stepTwo, RegTapeAction.toTapeAction_apply],
    by simp [stepTwo, RegTapeAction.toTapeAction_apply, hneq.symm],
    by funext p; simp [stepTwo, RegTapeAction.toTapeAction_apply, hneq.symm],
    fun j hj1 hj2 ↦ by simp [stepTwo, RegTapeAction.toTapeAction_apply, hj1, hj2], hs'⟩

/-- Guarded single-step reader loading the current input symbol and `workT` symbol into
`r.symA` and `r.symW` without moving any tape head. -/
def readCurrentSyms {k : ℕ} (workT : Fin k) : RegProg SimReg k Bool SimSym :=
  RegProg.ite (fun r _ _ ↦ !r.halted)
    (.act fun r a w ↦
      let b : Option Bool := match w workT with | some (.bit x) => some x | _ => none
      ({ r with symA := a, symW := b }, w, .stay, fun _ ↦ .stay))
    .skip

@[simp] lemma readCurrentSyms_entry_isSome {k : ℕ} (workT : Fin k) :
    (readCurrentSyms workT).entry.isSome = true := by rfl

/-- Execution theorem for `readCurrentSyms`: preserves the entire tape state and updates
`symA` and `symW` whenever `r.halted = false`. -/
theorem exec_readCurrentSyms {k : ℕ} (workT : Fin k) {input : List Bool}
    {r : SimReg} {s : TapeState k Bool SimSym input} {bound : ℕ} (hs : s.UsesSpace bound) :
    let b : Option Bool :=
      match s.work workT (s.workPos workT) with | some (.bit x) => some x | _ => none
    let r' : SimReg := if r.halted then r else { r with symA := input[s.inPos]?, symW := b }
    ∃ st, (readCurrentSyms workT).Exec input (r, s) (r', s) st bound ∧
      (r.halted = true → st = 1) ∧ (r.halted = false → st = 2) := by
  by_cases hh : r.halted = true
  · have hExec : (readCurrentSyms workT).Exec input (r, s) (r, s) 1 bound :=
      RegProg.Exec.ite_false hs (by simp [hh]) .skip
    exact ⟨1, by simpa [hh] using hExec, fun _ ↦ rfl, fun h ↦ by rw [hh] at h; cases h⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    let fAct : RegTapeAction SimReg k Bool SimSym := fun r a w ↦
      let b : Option Bool := match w workT with | some (.bit x) => some x | _ => none
      ({ r with symA := a, symW := b }, w, .stay, fun _ ↦ .stay)
    have hEq : s.apply (fAct.toTapeAction r) = s := by
      apply TapeState.ext
      · simp [fAct, RegTapeAction.toTapeAction_apply]
      · funext j; simp [fAct, RegTapeAction.toTapeAction_apply]
      · funext j; simp [fAct, RegTapeAction.toTapeAction_apply]
    have hact := RegProg.Exec.act (f := fAct) (r := r) hs (by rw [hEq]; exact hs)
    rw [hEq] at hact
    have hExec : (readCurrentSyms workT).Exec input (r, s)
        ((fAct r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))).1, s) (1 + 1) bound :=
      RegProg.Exec.ite_true (rs₁ := (r, s)) hs (by simp [hlive]) hact
    refine ⟨1 + 1, ?_, (fun h ↦ by rw [hlive] at h; cases h), fun _ ↦ rfl⟩
    convert hExec using 2
    simp only [hlive, Bool.false_eq_true, ↓reduceIte, fAct]
    congr 1

/-! ### Section 2: Repeated Entry Skipping (`eraseStateAndSkip9`, `skipOffsetCode`) -/

/-- Execute `m` copies of `skipEntryCode codeT tick` sequentially with slack accumulation. -/
private lemma exec_skipEntriesN {k : ℕ} (m : ℕ) (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (seqN m (skipEntryCode codeT tick)).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 8 * m) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C →
        StepBudget tc r r' s s' steps (4 * m * (tc.C - 4)) (10 + 8 * m) (8 * m)) ∧
      (∀ n (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) rest,
        entries.length = m → r.halted = false →
        code.drop pos = entries.flatMap (encodeTransitionEntry n) ++ rest →
        (entries.flatMap (encodeTransitionEntry n)).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧
        pos' = pos + (entries.flatMap (encodeTransitionEntry n)).length ∧
        tc.rem s ≤ tc.rem s' + (entries.flatMap (encodeTransitionEntry n)).length) := by
  induction m generalizing r s pos with
  | zero =>
    refine ⟨r, s, 0, pos, by rw [seqN_zero]; exact RegProg.Exec.skip,
      fun _ ↦ ⟨rfl, rfl, le_rfl⟩, rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hInv,
      fun h ↦ ⟨hcode h, le_rfl⟩,
      fun _ ↦ by rw [stepBudget_def]; cases r.halted <;> simp,
      fun n entries rest hlen hl _ _ ↦ ?_⟩
    cases entries with
    | nil => exact ⟨hl, rfl, by simp, by simp⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    rcases exec_skipEntryCode codeT tc hloc hnm hbd hInv hcode with
      ⟨r₁, s₁, st₁, p₁, he₁, hh₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
    rcases ih hI₁ (fun h ↦ (hc₁ h).1) with
      ⟨r₂, s₂, st₂, p₂, he₂, hh₂, hsa₂, hsw₂, hin₂, hm₂, hI₂, hc₂, hbd₂, hex₂⟩
    have hmono1 : r.halted = true → r₁.halted = true := fun h ↦ by rw [(hh₁ h).1]; exact h
    have hmono2 : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hh₂ h).1]; exact h
    refine ⟨r₂, s₂, st₁ + st₂, p₂, by rw [seqN_succ]; exact he₁.seq he₂,
      fun hh ↦ let ⟨hr1, hs1, ht1⟩ := hh₁ hh
        let ⟨hr2, hs2, ht2⟩ := hh₂ (hr1 ▸ hh)
        ⟨hr2.trans hr1, hs2.trans hs1, by omega⟩,
      hsa₂.trans hsa₁, hsw₂.trans hsw₁, hin₂.trans hin₁,
      fun j hjc hnj ↦ ⟨(hm₂ j hjc hnj).1.trans (hm₁ j hjc hnj).1,
        (hm₂ j hjc hnj).2.trans (hm₁ j hjc hnj).2⟩,
      hI₂, fun hl₂ ↦ ?_, fun hc4 ↦ ?_, fun n entries rest hlen hl hdrop hrem ↦ ?_⟩
    · have hl₁ : r₁.halted = false := by
        by_contra h; exact absurd (hmono2 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₂]; decide)
      exact ⟨(hc₂ hl₂).1, le_trans (hc₁ hl₁).2 (hc₂ hl₂).2⟩
    · have hb := stepBudget_seq hmono1 hmono2 (hbd₁ hc4) (hbd₂ hc4)
      exact stepBudget_mono hb
        (le_of_eq (by rw [Nat.mul_add, Nat.add_mul]; omega)) (by omega) (by omega)
    · cases entries with
      | nil => simp at hlen
      | cons e es =>
        simp only [List.flatMap_cons, List.append_assoc, List.length_append] at hdrop hrem ⊢
        rcases hex₁ n e (es.flatMap (encodeTransitionEntry n) ++ rest) hl hdrop (by omega) with
          ⟨hl₁, hacc₁, hp₁, hrem₁⟩
        have hdrop2 : code.drop p₁ = es.flatMap (encodeTransitionEntry n) ++ rest := by
          rw [hp₁, ← List.drop_drop, hdrop, List.drop_left]
        rcases hex₂ n es rest (by simp at hlen; omega) hl₁ hdrop2 (by omega) with
          ⟨hl₂, hacc₂, hp₂, hrem₂⟩
        exact ⟨hl₂, hacc₂.trans hacc₁, by rw [hp₂, hp₁]; omega, by omega⟩

/-- Erase the unary state register `q` on `stateT` down to `0` while skipping `9 * q` encoded
transition entries on `codeT`. -/
def eraseStateAndSkip9 {k : ℕ} (codeT stateT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.ite (fun r _ _ ↦ !r.halted)
      (.act (stepOne stateT fun r sym ↦ (r, sym, .left))) .skip)
    (RegProg.seq
      (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w stateT = some (.bit true)))
        (RegProg.seq
          (.act (stepOne stateT fun r _ ↦ (r, none, .left)))
          (seqN 9 (skipEntryCode codeT tick))))
      (RegProg.ite (fun r _ _ ↦ !r.halted)
        (.act (stepOne stateT fun r sym ↦ (r, sym, .right))) .skip))

/-- Unified execution theorem for `eraseStateAndSkip9`. -/
theorem exec_eraseStateAndSkip9 {k : ℕ} (codeT stateT : Fin k) (hcs : codeT ≠ stateT)
    {input : List Bool} {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc)
    (hnmC : ¬ mod codeT) (hnmS : ¬ mod stateT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos q : ℕ}
    (hbd : max 1 code.length ≤ bound) (hq_bd : q ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos)
    (hstate : r.halted = false → HasUnaryAt s stateT q) :
    ∃ r' s' steps pos',
      (eraseStateAndSkip9 codeT stateT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps = 3) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → j ≠ stateT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos' ∧ HasUnaryAt s' stateT 0) ∧
      (5 ≤ tc.C → steps + tc.Φ s' ≤
        tc.Φ s + (if r.halted then 3 else if r'.halted then tc.haltCost + 90 else 5)) ∧
      (∀ n (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) rest,
        entries.length = 9 * q → r.halted = false →
        code.drop pos = entries.flatMap (encodeTransitionEntry n) ++ rest →
        (entries.flatMap (encodeTransitionEntry n)).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧
        pos' = pos + (entries.flatMap (encodeTransitionEntry n)).length ∧
        tc.rem s ≤ tc.rem s' + (entries.flatMap (encodeTransitionEntry n)).length) := by
  by_cases hh : r.halted = true
  · have hExec : (eraseStateAndSkip9 codeT stateT tick).Exec input (r, s) (r, s) (1 + (1 + 1))
        bound :=
      (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) .skip).seq
        ((RegProg.Exec.while_false (tc.inv_space s hInv) (by simp [hh])).seq
          (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) .skip))
    refine ⟨r, s, 1 + (1 + 1), pos, hExec, fun _ ↦ ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl,
      fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hInv, (fun h ↦ by rw [hh] at h; cases h),
      fun _ ↦ by simp [hh]; omega, (fun _ _ _ _ h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    have hsp0 := tc.inv_space s hInv
    have hst0 := hstate hlive
    have hb1 : 1 ≤ bound := le_trans (le_max_left 1 _) hbd
    have hL0 := exec_stepOne_keep stateT (r := r) .left (fun r ↦ r) hsp0 (by
      rw [hst0.1, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
    set s0 := s.apply ((stepOne stateT fun r sym ↦ (r, sym, .left)).toTapeAction r)
    have hI0 := hloc s s0 (fun j hj ↦ hL0.2.2.2.2.1.2 j (fun heq ↦ hnmS (heq ▸ hj)))
      hL0.2.2.2.2.2 hInv
    have hc0 : HasCodeAt s0 codeT code pos :=
      ⟨(hcode hlive).1, (hL0.2.2.2.2.1.2 codeT hcs).2.trans (hcode hlive).2.1,
       (hL0.2.2.2.2.1.2 codeT hcs).1.trans (hcode hlive).2.2⟩
    have hloop : ∀ (m : ℕ) (r₀ : SimReg) (s₀ : TapeState k Bool SimSym input) (p₀ : ℕ),
        m ≤ bound → tc.Inv s₀ → r₀.halted = false → HasCodeAt s₀ codeT code p₀ →
        s₀.workPos stateT = (m : ℤ) - 1 → s₀.work stateT = encodeUnaryTape m →
        ∃ r₁ s₁ st₁ p₁,
          (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w stateT = some (.bit true)))
            (RegProg.seq (.act (stepOne stateT fun r _ ↦ (r, none, .left)))
              (seqN 9 (skipEntryCode codeT tick)))).Exec input (r₀, s₀) (r₁, s₁) st₁ bound ∧
          r₁.symA = r₀.symA ∧ r₁.symW = r₀.symW ∧ s₁.inPos = s₀.inPos ∧
          (∀ j, j ≠ codeT → j ≠ stateT → ¬ mod j →
            s₁.work j = s₀.work j ∧ s₁.workPos j = s₀.workPos j) ∧
          tc.Inv s₁ ∧
          (r₁.halted = false → HasCodeAt s₁ codeT code p₁ ∧ p₀ ≤ p₁ ∧
            s₁.workPos stateT = -1 ∧ s₁.work stateT = encodeUnaryTape 0) ∧
          (5 ≤ tc.C → st₁ + tc.Φ s₁ ≤ tc.Φ s₀ + (if r₁.halted then tc.haltCost + 85 else 1)) ∧
          (∀ n (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) rest,
            entries.length = 9 * m →
            code.drop p₀ = entries.flatMap (encodeTransitionEntry n) ++ rest →
            (entries.flatMap (encodeTransitionEntry n)).length ≤ tc.rem s₀ →
            r₁.halted = false ∧ r₁.acc = r₀.acc ∧
            p₁ = p₀ + (entries.flatMap (encodeTransitionEntry n)).length ∧
            tc.rem s₀ ≤ tc.rem s₁ + (entries.flatMap (encodeTransitionEntry n)).length) := by
      intro m
      induction m with
      | zero =>
        intro r₀ s₀ p₀ _ hIa hl0 hca hp0 hw0
        have hsep : s₀.work stateT (s₀.workPos stateT) = some .sep := by
          rw [hw0, hp0]; simp [encodeUnaryTape_neg_one]
        refine ⟨r₀, s₀, 1, p₀,
          RegProg.Exec.while_false (tc.inv_space s₀ hIa) (by simp [hl0, hsep]),
          rfl, rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hIa,
          fun _ ↦ ⟨hca, le_rfl, by simpa using hp0, hw0⟩,
          fun _ ↦ by simp [hl0]; omega, fun n entries rest hlen _ _ ↦ ?_⟩
        cases entries with
        | nil => exact ⟨hl0, rfl, by simp, by simp⟩
        | cons _ _ => simp at hlen
      | succ m ih =>
        intro r₀ s₀ p₀ hm hIa hl0 hca hp0 hw0
        have hpos_m : s₀.workPos stateT = (m : ℤ) := by omega
        have hbit : s₀.work stateT (s₀.workPos stateT) = some (.bit true) := by
          rw [hw0, hpos_m, encodeUnaryTape_of_lt (by omega) (by omega)]
        have hEr := exec_stepOne stateT (r := r₀) (fun r _ ↦ (r, none, .left))
          (tc.inv_space s₀ hIa) (by
            change |s₀.workPos stateT + HeadMove.left.toInt| ≤ (bound : ℤ)
            rw [hpos_m, HeadMove.toInt_left]; exact abs_le.mpr ⟨by omega, by omega⟩)
        set sA := s₀.apply ((stepOne stateT fun r _ ↦ (r, none, .left)).toTapeAction r₀)
        have hIA := hloc s₀ sA (fun j hj ↦ hEr.2.2.2.2.1.2 j (fun heq ↦ hnmS (heq ▸ hj)))
          hEr.2.2.2.2.2 hIa
        have hcA : HasCodeAt sA codeT code p₀ :=
          ⟨hca.1, (hEr.2.2.2.2.1.2 codeT hcs).2.trans hca.2.1,
           (hEr.2.2.2.2.1.2 codeT hcs).1.trans hca.2.2⟩
        have hspA_p : sA.workPos stateT = (m : ℤ) - 1 := by
          rw [hEr.2.2.1, hpos_m, HeadMove.toInt_left]; omega
        have hspA_w : sA.work stateT = encodeUnaryTape m := by
          rw [hEr.2.2.2.1, hw0, hpos_m, encodeUnaryTape_update_none]
        rcases exec_skipEntriesN 9 codeT tc hloc hnmC hbd hIA.1 (fun _ ↦ hcA) with
          ⟨rB, sB, stB, pB, heB, _, hsaB, hswB, hinB, hmB, hIB, hcB, hbdB, hexB⟩
        by_cases hrB : rB.halted = true
        · refine ⟨rB, sB, (1 + stB) + 1 + 1, pB,
            RegProg.Exec.while_true (tc.inv_space s₀ hIa) (by simp [hl0, hbit]) (hEr.1.seq heB)
              (RegProg.Exec.while_false (tc.inv_space sB hIB) (by simp [hrB])),
            hsaB, hswB, hinB.trans hEr.2.1,
            fun j hjc hjs hnj ↦ ⟨(hmB j hjc hnj).1.trans (hEr.2.2.2.2.1.2 j hjs).1,
              (hmB j hjc hnj).2.trans (hEr.2.2.2.2.1.2 j hjs).2⟩,
            hIB, (fun h ↦ by rw [hrB] at h; cases h), fun hc5 ↦ ?_,
            fun n entries rest hlen hdrop hrem ↦ ?_⟩
          · have hb := hbdB (by omega); rw [stepBudget_def] at hb
            rw [hIA.2.1] at hb
            simp only [hl0, hrB, Bool.false_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte]
              at hb ⊢
            omega
          · have hsplit : entries = entries.take 9 ++ entries.drop 9 :=
              (List.take_append_drop 9 _).symm
            have hdrop9 : code.drop p₀ = (entries.take 9).flatMap (encodeTransitionEntry n) ++
                ((entries.drop 9).flatMap (encodeTransitionEntry n) ++ rest) := by
              conv_lhs => rw [hdrop, hsplit]; rw [List.flatMap_append, List.append_assoc]
            have hrem9 : ((entries.take 9).flatMap (encodeTransitionEntry n)).length ≤
                tc.rem sA := by
              rw [hIA.2.2]
              have := congrArg (fun l ↦ (l.flatMap (encodeTransitionEntry n)).length) hsplit
              simp only [List.flatMap_append, List.length_append] at this; omega
            have hlB :=
              (hexB n (entries.take 9) _ (by rw [List.length_take]; omega) hl0 hdrop9 hrem9).1
            rw [hrB] at hlB; cases hlB
        · have hlB : rB.halted = false := Bool.eq_false_iff.mpr hrB
          have hstB_p : sB.workPos stateT = (m : ℤ) - 1 :=
            (hmB stateT hcs.symm hnmS).2.trans hspA_p
          have hstB_w : sB.work stateT = encodeUnaryTape m :=
            (hmB stateT hcs.symm hnmS).1.trans hspA_w
          rcases ih rB sB pB (by omega) hIB hlB (hcB hlB).1 hstB_p hstB_w with
            ⟨r₁, s₁, st₁, p₁, he1, hsa1, hsw1, hin1, hm1, hI1, hc1, hbd1, hex1⟩
          refine ⟨r₁, s₁, (1 + stB) + st₁ + 1, p₁,
            RegProg.Exec.while_true (tc.inv_space s₀ hIa) (by simp [hl0, hbit]) (hEr.1.seq heB) he1,
            hsa1.trans hsaB, hsw1.trans hswB, hin1.trans (hinB.trans hEr.2.1),
            fun j hjc hjs hnj ↦
              ⟨(hm1 j hjc hjs hnj).1.trans ((hmB j hjc hnj).1.trans (hEr.2.2.2.2.1.2 j hjs).1),
               (hm1 j hjc hjs hnj).2.trans ((hmB j hjc hnj).2.trans (hEr.2.2.2.2.1.2 j hjs).2)⟩,
            hI1, fun hl1 ↦ ⟨(hc1 hl1).1, le_trans (hcB hlB).2 (hc1 hl1).2.1, (hc1 hl1).2.2⟩,
            fun hc5 ↦ ?_, fun n entries rest hlen hdrop hrem ↦ ?_⟩
          · have hbB := hbdB (by omega); have hb1 := hbd1 hc5
            rw [stepBudget_def] at hbB; rw [hIA.2.1] at hbB
            simp only [hl0, hlB, Bool.false_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
              at hbB
            have h36 : 2 ≤ 4 * 9 * (tc.C - 4) := by omega
            cases hr1 : r₁.halted <;>
              simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢ <;> omega
          · have hsplit : entries = entries.take 9 ++ entries.drop 9 :=
              (List.take_append_drop 9 _).symm
            have hlen_eq : (entries.flatMap (encodeTransitionEntry n)).length =
                ((entries.take 9).flatMap (encodeTransitionEntry n)).length +
                ((entries.drop 9).flatMap (encodeTransitionEntry n)).length := by
              conv_lhs => rw [hsplit]
              rw [List.flatMap_append, List.length_append]
            have hdrop9 : code.drop p₀ = (entries.take 9).flatMap (encodeTransitionEntry n) ++
                ((entries.drop 9).flatMap (encodeTransitionEntry n) ++ rest) := by
              conv_lhs => rw [hdrop, hsplit]; rw [List.flatMap_append, List.append_assoc]
            rcases hexB n (entries.take 9) _ (by rw [List.length_take]; omega) hl0 hdrop9
                (by rw [hIA.2.2]; omega) with ⟨_, haccB, hpB, hremB⟩
            have hdropR : code.drop pB =
                (entries.drop 9).flatMap (encodeTransitionEntry n) ++ rest := by
              rw [hpB, ← List.drop_drop, hdrop9, List.drop_left]
            rcases hex1 n (entries.drop 9) rest (by rw [List.length_drop]; omega) hdropR
                (by rw [hIA.2.2] at hremB; omega) with ⟨hl1, hacc1, hp1, hrem1⟩
            refine ⟨hl1, hacc1.trans haccB, by rw [hp1, hpB, hlen_eq]; omega, ?_⟩
            rw [hIA.2.2] at hremB; omega
    rcases hloop q r s0 pos hq_bd hI0.1 hlive hc0
        (by rw [hL0.2.2.1, hst0.1, HeadMove.toInt_left]; omega)
        (hL0.2.2.2.1.trans hst0.2) with
      ⟨r₁, s₁, st₁, p₁, he₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
    by_cases hr₁ : r₁.halted = true
    · refine ⟨r₁, s₁, (1 + 1) + (st₁ + 1), p₁,
        (RegProg.Exec.ite_true hsp0 (by simp [hlive]) hL0.1).seq
          (he₁.seq (RegProg.Exec.ite_false (tc.inv_space s₁ hI₁) (by simp [hr₁]) .skip)),
        (fun h ↦ by rw [hlive] at h; cases h), hsa₁, hsw₁, hin₁.trans hL0.2.1,
        fun j hjc hjs hnj ↦ ⟨(hm₁ j hjc hjs hnj).1.trans (hL0.2.2.2.2.1.2 j hjs).1,
          (hm₁ j hjc hjs hnj).2.trans (hL0.2.2.2.2.1.2 j hjs).2⟩,
        hI₁, (fun h ↦ by rw [hr₁] at h; cases h), fun hc5 ↦ ?_,
        fun n entries rest hlen _ hdrop hrem ↦ ?_⟩
      · have hb := hbd₁ hc5; rw [hI0.2.1] at hb; simp [hlive, hr₁] at hb ⊢; omega
      · have hl := (hex₁ n entries rest hlen hdrop (by rw [hI0.2.2]; exact hrem)).1
        rw [hr₁] at hl; cases hl
    · have hl₁ : r₁.halted = false := Bool.eq_false_iff.mpr hr₁
      rcases hc₁ hl₁ with ⟨hcc₁, hple₁, hsp1_p, hsp1_w⟩
      have hR1 := exec_stepOne_keep stateT (r := r₁) .right (fun r ↦ r) (tc.inv_space s₁ hI₁) (by
        rw [hsp1_p, HeadMove.toInt_right]; exact abs_le.mpr ⟨by omega, by omega⟩)
      set s₂ := s₁.apply ((stepOne stateT fun r sym ↦ (r, sym, .right)).toTapeAction r₁)
      have hI₂ := hloc s₁ s₂ (fun j hj ↦ hR1.2.2.2.2.1.2 j (fun heq ↦ hnmS (heq ▸ hj)))
        hR1.2.2.2.2.2 hI₁
      refine ⟨r₁, s₂, (1 + 1) + (st₁ + (1 + 1)), p₁,
        (RegProg.Exec.ite_true hsp0 (by simp [hlive]) hL0.1).seq
          (he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁]) hR1.1)),
        (fun h ↦ by rw [hlive] at h; cases h), hsa₁, hsw₁, hR1.2.1.trans (hin₁.trans hL0.2.1),
        fun j hjc hjs hnj ↦
          ⟨(hR1.2.2.2.2.1.2 j hjs).1.trans ((hm₁ j hjc hjs hnj).1.trans (hL0.2.2.2.2.1.2 j hjs).1),
           (hR1.2.2.2.2.1.2 j hjs).2.trans ((hm₁ j hjc hjs hnj).2.trans (hL0.2.2.2.2.1.2 j hjs).2)⟩,
        hI₂.1, fun _ ↦ ⟨⟨hcc₁.1, (hR1.2.2.2.2.1.2 codeT hcs).2.trans hcc₁.2.1,
          (hR1.2.2.2.2.1.2 codeT hcs).1.trans hcc₁.2.2⟩, hple₁,
          ⟨by rw [hR1.2.2.1, hsp1_p, HeadMove.toInt_right]; omega,
           hR1.2.2.2.1.trans hsp1_w⟩⟩,
        fun hc5 ↦ ?_, fun n entries rest hlen _ hdrop hrem ↦ ?_⟩
      · have hb := hbd₁ hc5; rw [hI0.2.1] at hb; rw [hI₂.2.1]; simp [hlive, hl₁] at hb ⊢; omega
      · rcases hex₁ n entries rest hlen hdrop (by rw [hI0.2.2]; exact hrem) with
          ⟨_, hacc₁, hp₁, hrem₁⟩
        exact ⟨hl₁, hacc₁, hp₁, by rw [hI₂.2.2, ← hI0.2.2]; exact hrem₁⟩

/-- Skip `3 * optBoolIdx r.symA + optBoolIdx r.symW` encoded transition entries on `codeT`. -/
def skipOffsetCode {k : ℕ} (codeT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.ite (fun r _ _ ↦ decide (r.symA = some false))
      (seqN 3 (skipEntryCode codeT tick)) .skip)
    (RegProg.seq
      (RegProg.ite (fun r _ _ ↦ decide (r.symA = some true))
        (seqN 6 (skipEntryCode codeT tick)) .skip)
      (RegProg.seq
        (RegProg.ite (fun r _ _ ↦ decide (r.symW = some false))
          (seqN 1 (skipEntryCode codeT tick)) .skip)
        (RegProg.ite (fun r _ _ ↦ decide (r.symW = some true))
          (seqN 2 (skipEntryCode codeT tick)) .skip)))

/-- Unified execution theorem for `skipOffsetCode`. -/
theorem exec_skipOffsetCode {k : ℕ} (codeT : Fin k) {input : List Bool}
    {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc) (hnm : ¬ mod codeT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos) :
    ∃ r' s' steps pos',
      (skipOffsetCode codeT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 100) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos') ∧
      (4 ≤ tc.C → steps + tc.Φ s' ≤
        tc.Φ s + (if r.halted then 100 else if r'.halted then tc.haltCost + 115 else 4)) ∧
      (∀ n (entries : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) rest,
        entries.length = 3 * optBoolIdx r.symA + optBoolIdx r.symW → r.halted = false →
        code.drop pos = entries.flatMap (encodeTransitionEntry n) ++ rest →
        (entries.flatMap (encodeTransitionEntry n)).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧
        pos' = pos + (entries.flatMap (encodeTransitionEntry n)).length ∧
        tc.rem s ≤ tc.rem s' + (entries.flatMap (encodeTransitionEntry n)).length) := by
  have hstepIte : ∀ (cond : SimReg → Bool) (m : ℕ) (r₀ : SimReg)
      (s₀ : TapeState k Bool SimSym input) (p₀ : ℕ),
      tc.Inv s₀ → (r₀.halted = false → HasCodeAt s₀ codeT code p₀) →
      ∃ r₁ s₁ st₁ p₁,
        (RegProg.ite (fun r _ _ ↦ cond r) (seqN m (skipEntryCode codeT tick)) .skip).Exec
          input (r₀, s₀) (r₁, s₁) st₁ bound ∧
        (r₀.halted = true → r₁ = r₀ ∧ s₁ = s₀ ∧ st₁ ≤ 8 * m + 1) ∧
        r₁.symA = r₀.symA ∧ r₁.symW = r₀.symW ∧ s₁.inPos = s₀.inPos ∧
        (∀ j, j ≠ codeT → ¬ mod j → s₁.work j = s₀.work j ∧ s₁.workPos j = s₀.workPos j) ∧
        tc.Inv s₁ ∧ (r₁.halted = false → HasCodeAt s₁ codeT code p₁ ∧ p₀ ≤ p₁) ∧
        (4 ≤ tc.C → st₁ + tc.Φ s₁ ≤ tc.Φ s₀ +
          (if r₀.halted then 8 * m + 1 else if r₁.halted then tc.haltCost + 11 + 8 * m else 1)) ∧
        (cond r₀ = false → r₁ = r₀ ∧ s₁ = s₀ ∧ p₁ = p₀) ∧
        (cond r₀ = true → ∀ n (es : List (Fin (n + 3) × Option Bool × HeadMove × HeadMove)) rest,
          es.length = m → r₀.halted = false →
          code.drop p₀ = es.flatMap (encodeTransitionEntry n) ++ rest →
          (es.flatMap (encodeTransitionEntry n)).length ≤ tc.rem s₀ →
          r₁.halted = false ∧ r₁.acc = r₀.acc ∧
          p₁ = p₀ + (es.flatMap (encodeTransitionEntry n)).length ∧
          tc.rem s₀ ≤ tc.rem s₁ + (es.flatMap (encodeTransitionEntry n)).length) := by
    intro cond m r₀ s₀ p₀ hI0 hc0
    by_cases hcond : cond r₀ = true
    · rcases exec_skipEntriesN m codeT tc hloc hnm hbd hI0 hc0 with
        ⟨r₁, s₁, st₁, p₁, he₁, hh₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
      refine ⟨r₁, s₁, st₁ + 1, p₁, RegProg.Exec.ite_true (tc.inv_space s₀ hI0) hcond he₁,
        fun hh ↦ let ⟨hr, hs, hst⟩ := hh₁ hh; ⟨hr, hs, by omega⟩,
        hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, fun hc4 ↦ ?_, (fun hf ↦ by rw [hcond] at hf; cases hf),
        fun _ ↦ hex₁⟩
      have hb := hbd₁ hc4; rw [stepBudget_def] at hb
      cases hr0 : r₀.halted <;> cases hr1 : r₁.halted <;>
        simp only [hr0, hr1, Bool.false_eq_true, Bool.not_false, Bool.not_true,
          Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte] at hb ⊢ <;> omega
    · have hcf : cond r₀ = false := Bool.eq_false_iff.mpr hcond
      refine ⟨r₀, s₀, 1, p₀,
        RegProg.Exec.ite_false (tc.inv_space s₀ hI0) hcf RegProg.Exec.skip,
        fun _ ↦ ⟨rfl, rfl, by omega⟩, rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hI0,
        fun h ↦ ⟨hc0 h, le_rfl⟩,
        fun _ ↦ by cases r₀.halted <;> simp <;> omega,
        fun _ ↦ ⟨rfl, rfl, rfl⟩, (fun ht ↦ by rw [hcf] at ht; cases ht)⟩
  rcases hstepIte (fun r ↦ decide (r.symA = some false)) 3 r s pos hInv hcode with
    ⟨r₁, s₁, st₁, p₁, he₁, hh₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hf₁, ht₁⟩
  rcases hstepIte (fun r ↦ decide (r.symA = some true)) 6 r₁ s₁ p₁ hI₁ (fun h ↦ (hc₁ h).1) with
    ⟨r₂, s₂, st₂, p₂, he₂, hh₂, hsa₂, hsw₂, hin₂, hm₂, hI₂, hc₂, hbd₂, hf₂, ht₂⟩
  rcases hstepIte (fun r ↦ decide (r.symW = some false)) 1 r₂ s₂ p₂ hI₂ (fun h ↦ (hc₂ h).1) with
    ⟨r₃, s₃, st₃, p₃, he₃, hh₃, hsa₃, hsw₃, hin₃, hm₃, hI₃, hc₃, hbd₃, hf₃, ht₃⟩
  rcases hstepIte (fun r ↦ decide (r.symW = some true)) 2 r₃ s₃ p₃ hI₃ (fun h ↦ (hc₃ h).1) with
    ⟨r₄, s₄, st₄, p₄, he₄, hh₄, hsa₄, hsw₄, hin₄, hm₄, hI₄, hc₄, hbd₄, hf₄, ht₄⟩
  have hmono1 : r.halted = true → r₁.halted = true := fun h ↦ by rw [(hh₁ h).1]; exact h
  have hmono2 : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hh₂ h).1]; exact h
  have hmono3 : r₂.halted = true → r₃.halted = true := fun h ↦ by rw [(hh₃ h).1]; exact h
  have hmono4 : r₃.halted = true → r₄.halted = true := fun h ↦ by rw [(hh₄ h).1]; exact h
  refine ⟨r₄, s₄, st₁ + (st₂ + (st₃ + st₄)), p₄, he₁.seq (he₂.seq (he₃.seq he₄)),
    fun hh ↦ ?_, hsa₄.trans (hsa₃.trans (hsa₂.trans hsa₁)),
    hsw₄.trans (hsw₃.trans (hsw₂.trans hsw₁)), hin₄.trans (hin₃.trans (hin₂.trans hin₁)),
    fun j hjc hnj ↦ ⟨(hm₄ j hjc hnj).1.trans ((hm₃ j hjc hnj).1.trans
        ((hm₂ j hjc hnj).1.trans (hm₁ j hjc hnj).1)),
      (hm₄ j hjc hnj).2.trans ((hm₃ j hjc hnj).2.trans
        ((hm₂ j hjc hnj).2.trans (hm₁ j hjc hnj).2))⟩,
    hI₄, fun hl₄ ↦ ?_, fun hc4 ↦ ?_, fun n entries rest hlen hl hdrop hrem ↦ ?_⟩
  · rcases hh₁ hh with ⟨hr1, hs1, ht1⟩; rcases hh₂ (hr1 ▸ hh) with ⟨hr2, hs2, ht2⟩
    rcases hh₃ (hr2 ▸ hr1 ▸ hh) with ⟨hr3, hs3, ht3⟩
    rcases hh₄ (hr3 ▸ hr2 ▸ hr1 ▸ hh) with ⟨hr4, hs4, ht4⟩
    exact ⟨hr4.trans (hr3.trans (hr2.trans hr1)), hs4.trans (hs3.trans (hs2.trans hs1)), by omega⟩
  · have hl₃ : r₃.halted = false := by
      by_contra h; exact absurd (hmono4 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₄]; decide)
    have hl₂ : r₂.halted = false := by
      by_contra h; exact absurd (hmono3 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₃]; decide)
    have hl₁ : r₁.halted = false := by
      by_contra h; exact absurd (hmono2 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₂]; decide)
    exact ⟨(hc₄ hl₄).1,
      le_trans (hc₁ hl₁).2 (le_trans (hc₂ hl₂).2 (le_trans (hc₃ hl₃).2 (hc₄ hl₄).2))⟩
  · have hb1 := hbd₁ hc4; have hb2 := hbd₂ hc4; have hb3 := hbd₃ hc4; have hb4 := hbd₄ hc4
    cases hr0 : r.halted
    · cases hr1 : r₁.halted
      · cases hr2 : r₂.halted
        · cases hr3 : r₃.halted
          · cases hr4 : r₄.halted <;> simp [hr0, hr1, hr2, hr3, hr4] at hb1 hb2 hb3 hb4 ⊢ <;> omega
          · have hr4 := hmono4 hr3; simp [hr0, hr1, hr2, hr3, hr4] at hb1 hb2 hb3 hb4 ⊢; omega
        · have hr3 := hmono3 hr2; have hr4 := hmono4 hr3
          simp [hr0, hr1, hr2, hr3, hr4] at hb1 hb2 hb3 hb4 ⊢; omega
      · have hr2 := hmono2 hr1; have hr3 := hmono3 hr2; have hr4 := hmono4 hr3
        simp [hr0, hr1, hr2, hr3, hr4] at hb1 hb2 hb3 hb4 ⊢; omega
    · have hr1 := hmono1 hr0; have hr2 := hmono2 hr1; have hr3 := hmono3 hr2
      simp [hr0, hr1, hr2, hr3] at hb1 hb2 hb3 hb4 ⊢; omega
  · have hA_block : r₂.halted = false ∧ r₂.acc = r.acc ∧
        p₂ = pos + ((entries.take (3 * optBoolIdx r.symA)).flatMap
          (encodeTransitionEntry n)).length ∧
        tc.rem s ≤ tc.rem s₂ +
          ((entries.take (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n)).length := by
      have hsp := (List.take_append_drop (3 * optBoolIdx r.symA) entries).symm
      have hlen_sp : (entries.flatMap (encodeTransitionEntry n)).length =
          ((entries.take (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n)).length +
          ((entries.drop (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n)).length := by
        conv_lhs => rw [hsp]; rw [List.flatMap_append, List.length_append]
      have hdropA : code.drop pos =
          (entries.take (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n) ++
          ((entries.drop (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n) ++ rest) := by
        conv_lhs => rw [hdrop, hsp]; rw [List.flatMap_append, List.append_assoc]
      rcases ha : r.symA with _ | b
      · rcases hf₁ (by simp [ha]) with ⟨hr1, hs1, hp1⟩
        rcases hf₂ (by rw [hsa₁, ha]; decide) with ⟨hr2, hs2, hp2⟩
        rw [hr2, hr1, hs2, hs1, hp2, hp1]; simp [optBoolIdx_none, hl]
      · cases b
        · simp only [ha, optBoolIdx_some_false, mul_one] at hlen hlen_sp hdropA ⊢
          rcases ht₁ (by simp [ha]) n (entries.take 3) _
              (by rw [List.length_take]; omega) hl hdropA (by omega) with
            ⟨hl₁, hacc₁, hp₁, hrem₁⟩
          rcases hf₂ (by rw [hsa₁, ha]; decide) with ⟨hr2, hs2, hp2⟩
          rw [hr2, hs2, hp2]; exact ⟨hl₁, hacc₁, hp₁, hrem₁⟩
        · simp only [ha, optBoolIdx_some_true, show 3 * 2 = 6 from rfl] at hlen hlen_sp hdropA ⊢
          rcases hf₁ (by simp [ha]) with ⟨hr1, hs1, hp1⟩
          rcases ht₂ (by rw [hsa₁, ha]; decide) n (entries.take 6) _
              (by rw [List.length_take]; omega) (by rw [hr1]; exact hl)
              (by rw [hp1]; exact hdropA) (by rw [hs1]; omega) with
            ⟨hl₂, hacc₂, hp₂, hrem₂⟩
          rw [hr1] at hacc₂; rw [hs1] at hrem₂; rw [hp1] at hp₂
          exact ⟨hl₂, hacc₂, hp₂, hrem₂⟩
    rcases hA_block with ⟨hl₂, hacc₂, hp₂, hrem₂⟩
    have hsp := (List.take_append_drop (3 * optBoolIdx r.symA) entries).symm
    have hlen_sp : (entries.flatMap (encodeTransitionEntry n)).length =
        ((entries.take (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n)).length +
        ((entries.drop (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n)).length := by
      conv_lhs => rw [hsp]; rw [List.flatMap_append, List.length_append]
    have hdropA : code.drop pos =
        (entries.take (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n) ++
        ((entries.drop (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n) ++ rest) := by
      conv_lhs => rw [hdrop, hsp]; rw [List.flatMap_append, List.append_assoc]
    have hdropW : code.drop p₂ =
        (entries.drop (3 * optBoolIdx r.symA)).flatMap (encodeTransitionEntry n) ++ rest := by
      rw [hp₂, ← List.drop_drop, hdropA, List.drop_left]
    have hlenW : (entries.drop (3 * optBoolIdx r.symA)).length = optBoolIdx r.symW := by
      rw [List.length_drop]; omega
    have hsw2 : r₂.symW = r.symW := hsw₂.trans hsw₁
    rcases hw : r.symW with _ | b
    · rcases hf₃ (by rw [hsw2, hw]; decide) with ⟨hr3, hs3, hp3⟩
      rcases hf₄ (by rw [hsw₃, hsw2, hw]; decide) with ⟨hr4, hs4, hp4⟩
      have hnil : entries.drop (3 * optBoolIdx r.symA) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hlenW, hw, optBoolIdx_none])
      rw [hr4, hr3, hs4, hs3, hp4, hp3, hp₂, hlen_sp, hnil]
      simp only [List.flatMap_nil, List.length_nil, add_zero]
      exact ⟨hl₂, hacc₂, trivial, hrem₂⟩
    · cases b
      · rcases ht₃ (by rw [hsw2, hw]; decide) n (entries.drop (3 * optBoolIdx r.symA)) rest
            (by rw [hlenW, hw, optBoolIdx_some_false]) hl₂ hdropW (by omega) with
          ⟨hl₃, hacc₃, hp₃, hrem₃⟩
        rcases hf₄ (by rw [hsw₃, hsw2, hw]; decide) with ⟨hr4, hs4, hp4⟩
        rw [hr4, hs4, hp4]
        exact ⟨hl₃, hacc₃.trans hacc₂, by rw [hp₃, hp₂, hlen_sp]; omega, by omega⟩
      · rcases hf₃ (by rw [hsw2, hw]; decide) with ⟨hr3, hs3, hp3⟩
        rcases ht₄ (by rw [hsw₃, hsw2, hw]; decide) n (entries.drop (3 * optBoolIdx r.symA)) rest
            (by rw [hlenW, hw, optBoolIdx_some_true]) (by rw [hr3]; exact hl₂)
            (by rw [hp3]; exact hdropW) (by rw [hs3]; omega) with ⟨hl₄, hacc₄, hp₄, hrem₄⟩
        rw [hr3] at hacc₄; rw [hs3] at hrem₄; rw [hp3] at hp₄
        exact ⟨hl₄, hacc₄.trans hacc₂, by rw [hp₄, hp₂, hlen_sp]; omega, by omega⟩

/-! ### Section 3: Entry Reader, Code-Tape Rewind, and Simulated Move Application -/

/-- Read a unary-prefixed natural number from `codeT` directly onto `stateT` (starting from `0`). -/
def readUnaryToState {k : ℕ} (codeT stateT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq
    (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT = some (.bit true)))
      (RegProg.seq tick
        (RegProg.ite (fun r _ _ ↦ !r.halted)
          (.act (stepTwo codeT stateT fun r symC _ ↦ (r, symC, .right, some (.bit true), .right)))
          .skip)))
    (tickActOne codeT tick fun r sym ↦
      match sym with
      | some (.bit false) => (r, sym, .right)
      | _ => ({ r with halted := true, acc := false }, sym, .stay))

/-- Unified execution theorem for `readUnaryToState`. -/
theorem exec_readUnaryToState {k : ℕ} (codeT stateT : Fin k) (hcs : codeT ≠ stateT)
    {input : List Bool} {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc)
    (hnmC : ¬ mod codeT) (hnmS : ¬ mod stateT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos)
    (hstate : r.halted = false → HasUnaryAt s stateT 0) :
    ∃ r' s' steps pos' q',
      (readUnaryToState codeT stateT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 2) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → j ≠ stateT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos' ∧
        HasUnaryAt s' stateT q' ∧ q' ≤ code.length) ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (tc.C - 4) 4 2) ∧
      (∀ m rest, r.halted = false → code.drop pos = encodeUnaryPref m ++ rest → m + 1 ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧ pos' = pos + m + 1 ∧ q' = m ∧
        tc.rem s ≤ tc.rem s' + (m + 1)) := by
  by_cases hh : r.halted = true
  · have hExec : (readUnaryToState codeT stateT tick).Exec input (r, s) (r, s) (1 + 1) bound :=
      (RegProg.Exec.while_false (tc.inv_space s hInv) (by simp [hh])).seq
        (RegProg.Exec.ite_false (tc.inv_space s hInv) (by simp [hh]) .skip)
    refine ⟨r, s, 1 + 1, pos, 0, hExec, fun _ ↦ ⟨rfl, rfl, le_rfl⟩, rfl, rfl, rfl,
      fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hInv, (fun h ↦ by rw [hh] at h; cases h),
      fun _ ↦ by rw [stepBudget_def]; simp [hh]; omega,
      (fun _ _ h ↦ by rw [hh] at h; cases h)⟩
  · have hlive : r.halted = false := Bool.eq_false_iff.mpr hh
    have hloop : ∀ d (r₀ : SimReg) (s₀ : TapeState k Bool SimSym input) (p₀ q₀ : ℕ),
        code.length - p₀ = d → q₀ ≤ p₀ → tc.Inv s₀ → r₀.halted = false →
        HasCodeAt s₀ codeT code p₀ → HasUnaryAt s₀ stateT q₀ →
        ∃ r₁ s₁ st₁ p₁ q₁,
          (RegProg.whileLoop (fun r _ w ↦ !r.halted && decide (w codeT = some (.bit true)))
            (RegProg.seq tick (RegProg.ite (fun r _ _ ↦ !r.halted)
              (.act (stepTwo codeT stateT fun r symC _ ↦
                (r, symC, .right, some (.bit true), .right)))
              .skip))).Exec input (r₀, s₀) (r₁, s₁) st₁ bound ∧
          r₁.symA = r₀.symA ∧ r₁.symW = r₀.symW ∧ s₁.inPos = s₀.inPos ∧
          (∀ j, j ≠ codeT → j ≠ stateT → ¬ mod j →
            s₁.work j = s₀.work j ∧ s₁.workPos j = s₀.workPos j) ∧
          tc.Inv s₁ ∧
          (r₁.halted = false → HasCodeAt s₁ codeT code p₁ ∧ p₀ ≤ p₁ ∧
            HasUnaryAt s₁ stateT q₁ ∧ q₁ ≤ code.length ∧
            s₁.work codeT (s₁.workPos codeT) ≠ some (.bit true)) ∧
          (4 ≤ tc.C → st₁ + tc.Φ s₁ ≤ tc.Φ s₀ + (if r₁.halted then tc.haltCost + 3 else 1)) ∧
          (∀ m rest, code.drop p₀ = encodeUnaryPref m ++ rest → m ≤ tc.rem s₀ →
            r₁.halted = false ∧ r₁.acc = r₀.acc ∧ p₁ = p₀ + m ∧ q₁ = q₀ + m ∧
            tc.rem s₀ ≤ tc.rem s₁ + m) := by
      intro d
      induction d with
      | zero =>
        intro r₀ s₀ p₀ q₀ hd hqp hI0 hl0 hc0 hq0
        have hpeq : p₀ = code.length := by have := hc0.1; omega
        have hnone : s₀.work codeT (s₀.workPos codeT) = none := by
          rw [hc0.2.2, hc0.2.1, encodeBits_ge_len (by omega)]
        refine ⟨r₀, s₀, 1, p₀, q₀,
          RegProg.Exec.while_false (tc.inv_space s₀ hI0) (by simp [hl0, hnone]),
          rfl, rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hI0,
          fun _ ↦ ⟨hc0, le_rfl, hq0, by omega, by simp [hnone]⟩,
          fun _ ↦ by simp [hl0]; omega, fun m rest hdrop _ ↦ ?_⟩
        have hlen := congrArg List.length hdrop
        simp [hpeq, length_encodeUnaryPref] at hlen; omega
      | succ d ih =>
        intro r₀ s₀ p₀ q₀ hd hqp hI0 hl0 hc0 hq0
        have hplt : p₀ < code.length := by omega
        by_cases hbt : s₀.work codeT (s₀.workPos codeT) = some (.bit true)
        · rcases tc.exec_live r₀ s₀ hI0 hl0 with
            ⟨rA, sA, stA, heA, _, hsaA, hswA, _, _, _, hinA, hmodA, hIA, hliveA, hzeroA⟩
          have hcA : HasCodeAt sA codeT code p₀ :=
            ⟨hc0.1, (hmodA codeT hnmC).2.trans hc0.2.1, (hmodA codeT hnmC).1.trans hc0.2.2⟩
          have hqA : HasUnaryAt sA stateT q₀ :=
            ⟨(hmodA stateT hnmS).2.trans hq0.1, (hmodA stateT hnmS).1.trans hq0.2⟩
          by_cases hrA : rA.halted = true
          · refine ⟨rA, sA, (stA + 1) + 1 + 1, p₀, q₀,
              RegProg.Exec.while_true (tc.inv_space s₀ hI0) (by simp [hl0, hbt])
                (heA.seq (RegProg.Exec.ite_false (tc.inv_space sA hIA) (by simp [hrA]) .skip))
                (RegProg.Exec.while_false (tc.inv_space sA hIA) (by simp [hrA])),
              hsaA, hswA, hinA, fun j _ _ hnj ↦ hmodA j hnj, hIA,
              (fun h ↦ by rw [hrA] at h; cases h), fun _ ↦ ?_, fun m rest hdrop hm ↦ ?_⟩
            · have hz : tc.rem s₀ = 0 := by
                by_contra hnz
                have hl := (hliveA (Nat.pos_of_ne_zero hnz)).1; rw [hrA] at hl; cases hl
              have := (hzeroA hz).2.1; simp only [hrA, ↓reduceIte]; omega
            · cases m with
              | zero =>
                have hbit := (code_drop_cons (by simpa [encodeUnaryPref_def] using hdrop)).2.1
                have : s₀.work codeT (s₀.workPos codeT) = some (.bit false) := by
                  rw [hc0.2.2, hc0.2.1, code_get_eq hplt, hbit]
                rw [hbt] at this; cases this
              | succ _ =>
                have hl := (hliveA (by omega)).1; rw [hrA] at hl; cases hl
          · have hlA : rA.halted = false := Bool.eq_false_iff.mpr hrA
            have hrem_pos : 0 < tc.rem s₀ := by
              by_contra h0
              have := (hzeroA (Nat.eq_zero_of_not_pos h0)).1; rw [hlA] at this; cases this
            rcases hliveA hrem_pos with ⟨_, haccA, hremA, hpotA⟩
            have hstep := exec_stepTwo codeT stateT hcs (r := rA)
              (fun r symC _ ↦ (r, symC, .right, some (.bit true), .right)) (tc.inv_space sA hIA)
              (by change |sA.workPos codeT + HeadMove.right.toInt| ≤ (bound : ℤ)
                  rw [hcA.2.1, HeadMove.toInt_right]
                  have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
              (by change |sA.workPos stateT + HeadMove.right.toInt| ≤ (bound : ℤ)
                  rw [hqA.1, HeadMove.toInt_right]
                  have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
            set sB := sA.apply ((stepTwo codeT stateT fun r symC _ ↦
              (r, symC, .right, some (.bit true), .right)).toTapeAction rA)
            have hIB := hloc sA sB (fun j hj ↦ hstep.2.2.2.2.2.2.1 j
              (fun heq ↦ hnmC (heq ▸ hj)) (fun heq ↦ hnmS (heq ▸ hj))) hstep.2.2.2.2.2.2.2 hIA
            have hcB : HasCodeAt sB codeT code (p₀ + 1) :=
              ⟨by omega, by rw [hstep.2.2.1, hcA.2.1, HeadMove.toInt_right]; omega,
               by rw [hstep.2.2.2.1, Function.update_eq_self, hcA.2.2]⟩
            have hqB : HasUnaryAt sB stateT (q₀ + 1) :=
              ⟨by rw [hstep.2.2.2.2.1, hqA.1, HeadMove.toInt_right]; omega,
               by rw [hstep.2.2.2.2.2.1, hqA.2, hqA.1, encodeUnaryTape_update_true]⟩
            rcases ih rA sB (p₀ + 1) (q₀ + 1) (by omega) (by omega) hIB.1 hlA hcB hqB with
              ⟨r₁, s₁, st₁, p₁, q₁, he1, hsa1, hsw1, hin1, hm1, hI1, hc1, hbd1, hex1⟩
            refine ⟨r₁, s₁, (stA + (1 + 1)) + st₁ + 1, p₁, q₁,
              RegProg.Exec.while_true (tc.inv_space s₀ hI0) (by simp [hl0, hbt])
                (heA.seq (RegProg.Exec.ite_true (tc.inv_space sA hIA) (by simp [hlA]) hstep.1)) he1,
              hsa1.trans hsaA, hsw1.trans hswA, hin1.trans (hstep.2.1.trans hinA),
              fun j hjc hjs hnj ↦
                ⟨(hm1 j hjc hjs hnj).1.trans
                    ((hstep.2.2.2.2.2.2.1 j hjc hjs).1.trans (hmodA j hnj).1),
                 (hm1 j hjc hjs hnj).2.trans
                    ((hstep.2.2.2.2.2.2.1 j hjc hjs).2.trans (hmodA j hnj).2)⟩,
              hI1, fun hl1 ↦ let ⟨hcc1, hle1, hqq1, hqle1, hne1⟩ := hc1 hl1
                ⟨hcc1, by omega, hqq1, hqle1, hne1⟩,
              fun hc4 ↦ ?_, fun m rest hdrop hm ↦ ?_⟩
            · have hb1 := hbd1 hc4; rw [hIB.2.1] at hb1
              cases hr1 : r₁.halted <;> simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢ <;>
                omega
            · cases m with
              | zero =>
                have hbit := (code_drop_cons (by simpa [encodeUnaryPref_def] using hdrop)).2.1
                have : s₀.work codeT (s₀.workPos codeT) = some (.bit false) := by
                  rw [hc0.2.2, hc0.2.1, code_get_eq hplt, hbit]
                rw [hbt] at this; cases this
              | succ m' =>
                have hdrop' : code.drop (p₀ + 1) = encodeUnaryPref m' ++ rest :=
                  (code_drop_cons (by
                    rw [encodeUnaryPref_def] at hdrop ⊢
                    simpa [List.replicate_succ, List.cons_append] using hdrop)).2.2
                rcases hex1 m' rest hdrop' (by rw [hIB.2.2]; omega) with
                  ⟨hl1, hacc1, hp1, hq1, hrem1⟩
                refine ⟨hl1, hacc1.trans haccA, by omega, by omega, ?_⟩
                rw [hIB.2.2] at hrem1; omega
        · refine ⟨r₀, s₀, 1, p₀, q₀,
            RegProg.Exec.while_false (tc.inv_space s₀ hI0) (by simp [hl0, hbt]),
            rfl, rfl, rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, hI0,
            fun _ ↦ ⟨hc0, le_rfl, hq0, by omega, hbt⟩,
            fun _ ↦ by simp [hl0]; omega, fun m rest hdrop _ ↦ ?_⟩
          cases m with
          | zero => exact ⟨hl0, rfl, by omega, by omega, by omega⟩
          | succ m' =>
            have hbit := (code_drop_cons (by
              rw [encodeUnaryPref_def] at hdrop
              simpa [List.replicate_succ, List.cons_append] using hdrop)).2.1
            have : s₀.work codeT (s₀.workPos codeT) = some (.bit true) := by
              rw [hc0.2.2, hc0.2.1, code_get_eq hplt, hbit]
            exact absurd this hbt
    rcases hloop (code.length - pos) r s pos 0 rfl (Nat.zero_le _) hInv hlive (hcode hlive)
        (hstate hlive) with
      ⟨r₁, s₁, st₁, p₁, q₁, he₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
    let fEnd : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove := fun r sym ↦
      match sym with
      | some (.bit false) => (r, sym, .right)
      | _ => ({ r with halted := true, acc := false }, sym, .stay)
    by_cases hr₁ : r₁.halted = true
    · refine ⟨r₁, s₁, st₁ + 1, p₁, q₁,
        he₁.seq (RegProg.Exec.ite_false (tc.inv_space s₁ hI₁) (by simp [hr₁]) .skip),
        (fun h ↦ by rw [hlive] at h; cases h), hsa₁, hsw₁, hin₁, hm₁, hI₁,
        (fun h ↦ by rw [hr₁] at h; cases h), fun hc4 ↦ ?_, fun m rest _ hdrop hm ↦ ?_⟩
      · have hb1 := hbd₁ hc4; rw [stepBudget_def]; simp [hlive, hr₁] at hb1 ⊢; omega
      · have hl := (hex₁ m rest hdrop (by omega)).1; rw [hr₁] at hl; cases hl
    · have hl₁ : r₁.halted = false := Bool.eq_false_iff.mpr hr₁
      rcases hc₁ hl₁ with ⟨hcc₁, hple₁, hqq₁, hqle₁, _⟩
      rcases tc.exec_live r₁ s₁ hI₁ hl₁ with
        ⟨r₂, s₂, st₂, he₂, _, hsa₂, hsw₂, _, _, _, hin₂, hm₂, hI₂, hlive₂, hzero₂⟩
      have hc₂ : HasCodeAt s₂ codeT code p₁ :=
        ⟨hcc₁.1, (hm₂ codeT hnmC).2.trans hcc₁.2.1, (hm₂ codeT hnmC).1.trans hcc₁.2.2⟩
      have hq₂ : HasUnaryAt s₂ stateT q₁ :=
        ⟨(hm₂ stateT hnmS).2.trans hqq₁.1, (hm₂ stateT hnmS).1.trans hqq₁.2⟩
      by_cases hr₂ : r₂.halted = true
      · refine ⟨r₂, s₂, st₁ + ((st₂ + 1) + 1), p₁, q₁,
          he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁])
            (he₂.seq (RegProg.Exec.ite_false (tc.inv_space s₂ hI₂) (by simp [hr₂]) .skip))),
          (fun h ↦ by rw [hlive] at h; cases h), hsa₂.trans hsa₁, hsw₂.trans hsw₁,
          hin₂.trans hin₁, fun j hjc hjs hnj ↦
            ⟨(hm₂ j hnj).1.trans (hm₁ j hjc hjs hnj).1, (hm₂ j hnj).2.trans (hm₁ j hjc hjs hnj).2⟩,
          hI₂, (fun h ↦ by rw [hr₂] at h; cases h), fun hc4 ↦ ?_, fun m rest _ hdrop hm ↦ ?_⟩
        · have hz : tc.rem s₁ = 0 := by
            by_contra hnz; have hl := (hlive₂ (Nat.pos_of_ne_zero hnz)).1; rw [hr₂] at hl; cases hl
          have hb1 := hbd₁ hc4; have := (hzero₂ hz).2.1
          rw [stepBudget_def]; simp [hlive, hl₁, hr₂] at hb1 ⊢; omega
        · rcases hex₁ m rest hdrop (by omega) with ⟨_, _, _, _, hrem₁⟩
          have hl := (hlive₂ (by omega)).1; rw [hr₂] at hl; cases hl
      · have hl₂ : r₂.halted = false := Bool.eq_false_iff.mpr hr₂
        have hrem₂_pos : 0 < tc.rem s₁ := by
          by_contra h0; have := (hzero₂ (Nat.eq_zero_of_not_pos h0)).1; rw [hl₂] at this; cases this
        rcases hlive₂ hrem₂_pos with ⟨_, hacc₂, hrem₂, hpot₂⟩
        by_cases hbf : s₂.work codeT (s₂.workPos codeT) = some (.bit false)
        · have hplt : p₁ < code.length := by
            by_contra hge
            have : s₂.work codeT (s₂.workPos codeT) = none := by
              rw [hc₂.2.2, hc₂.2.1, encodeBits_ge_len (by omega)]
            rw [hbf] at this; cases this
          have hact := exec_stepOne codeT (r := r₂) fEnd (tc.inv_space s₂ hI₂) (by
            rw [hbf]; dsimp only [fEnd]; rw [hc₂.2.1, HeadMove.toInt_right]
            have := le_trans (le_max_right 1 _) hbd; exact abs_le.mpr ⟨by omega, by omega⟩)
          set s₃ := s₂.apply ((stepOne codeT fEnd).toTapeAction r₂)
          have hI₃ := hloc s₂ s₃ (fun j hj ↦ hact.2.2.2.2.1.2 j (fun heq ↦ hnmC (heq ▸ hj)))
            hact.2.2.2.2.2 hI₂
          have hfe : (fEnd r₂ (s₂.work codeT (s₂.workPos codeT))).1 = r₂ := by rw [hbf]
          have hc₃ : HasCodeAt s₃ codeT code (p₁ + 1) := by
            refine ⟨by omega, ?_, ?_⟩
            · rw [hact.2.2.1, hbf]; dsimp only [fEnd]; rw [hc₂.2.1, HeadMove.toInt_right]; omega
            · rw [hact.2.2.2.1, hbf]; dsimp only [fEnd]
              rw [← hbf, Function.update_eq_self, hc₂.2.2]
          have hq₃ : HasUnaryAt s₃ stateT q₁ :=
            ⟨(hact.2.2.2.2.1.2 stateT hcs.symm).2.trans hq₂.1,
             (hact.2.2.2.2.1.2 stateT hcs.symm).1.trans hq₂.2⟩
          have hact1 := hact.1; rw [hfe] at hact1
          refine ⟨r₂, s₃, st₁ + ((st₂ + (1 + 1)) + 1), p₁ + 1, q₁,
            he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁])
              (he₂.seq (RegProg.Exec.ite_true (tc.inv_space s₂ hI₂) (by simp [hl₂]) hact1))),
            (fun h ↦ by rw [hlive] at h; cases h), hsa₂.trans hsa₁, hsw₂.trans hsw₁,
            hact.2.1.trans (hin₂.trans hin₁),
            fun j hjc hjs hnj ↦
              ⟨(hact.2.2.2.2.1.2 j hjc).1.trans ((hm₂ j hnj).1.trans (hm₁ j hjc hjs hnj).1),
               (hact.2.2.2.2.1.2 j hjc).2.trans ((hm₂ j hnj).2.trans (hm₁ j hjc hjs hnj).2)⟩,
            hI₃.1, fun _ ↦ ⟨hc₃, by omega, hq₃, hqle₁⟩, fun hc4 ↦ ?_,
            fun m rest _ hdrop hm ↦ ?_⟩
          · have hb1 := hbd₁ hc4; rw [stepBudget_def]; rw [hI₃.2.1]
            simp [hlive, hl₁, hl₂] at hb1 ⊢; omega
          · rcases hex₁ m rest hdrop (by omega) with ⟨_, hacc₁, hp₁, hq1, hrem₁⟩
            exact ⟨hl₂, hacc₂.trans hacc₁, by omega, by omega, by rw [hI₃.2.2]; omega⟩
        · have hfEq : fEnd r₂ (s₂.work codeT (s₂.workPos codeT)) =
              ({ r₂ with halted := true, acc := false },
                s₂.work codeT (s₂.workPos codeT), .stay) := by
            rcases hsym : s₂.work codeT (s₂.workPos codeT) with _ | (b | _)
            · rfl
            · cases b
              · exact absurd hsym hbf
              · rfl
            · rfl
          have hact := exec_stepOne codeT (r := r₂) fEnd (tc.inv_space s₂ hI₂) (by
            rw [hfEq, HeadMove.toInt_stay, add_zero]; exact (tc.inv_space s₂ hI₂ codeT).1)
          set s₃ := s₂.apply ((stepOne codeT fEnd).toTapeAction r₂)
          have hI₃ := hloc s₂ s₃ (fun j hj ↦ hact.2.2.2.2.1.2 j (fun heq ↦ hnmC (heq ▸ hj)))
            hact.2.2.2.2.2 hI₂
          refine ⟨{ r₂ with halted := true, acc := false }, s₃, st₁ + ((st₂ + (1 + 1)) + 1), p₁, q₁,
            he₁.seq (RegProg.Exec.ite_true (tc.inv_space s₁ hI₁) (by simp [hl₁])
              (he₂.seq (RegProg.Exec.ite_true (tc.inv_space s₂ hI₂) (by simp [hl₂])
                (by simpa [hfEq] using hact.1)))),
            (fun h ↦ by rw [hlive] at h; cases h), hsa₂.trans hsa₁, hsw₂.trans hsw₁,
            hact.2.1.trans (hin₂.trans hin₁),
            fun j hjc hjs hnj ↦
              ⟨(hact.2.2.2.2.1.2 j hjc).1.trans ((hm₂ j hnj).1.trans (hm₁ j hjc hjs hnj).1),
               (hact.2.2.2.2.1.2 j hjc).2.trans ((hm₂ j hnj).2.trans (hm₁ j hjc hjs hnj).2)⟩,
            hI₃.1, (fun h ↦ by cases h), fun hc4 ↦ ?_, fun m rest _ hdrop hm ↦ ?_⟩
          · have hb1 := hbd₁ hc4; rw [stepBudget_def]; rw [hI₃.2.1]
            simp [hlive, hl₁] at hb1 ⊢; omega
          · rcases hex₁ m rest hdrop (by omega) with ⟨_, _, hp₁, _, _⟩
            have hdrop_f : code.drop p₁ = false :: rest := by
              rw [hp₁, ← List.drop_drop, hdrop, encodeUnaryPref_def, List.append_assoc,
                List.drop_left' (List.length_replicate ..)]; rfl
            rcases code_drop_cons hdrop_f with ⟨hlt, hget, _⟩
            have : s₂.work codeT (s₂.workPos codeT) = some (.bit false) := by
              rw [hc₂.2.2, hc₂.2.1, code_get_eq hlt, hget]
            exact absurd this hbf

/-- Read one complete `encodeTransitionEntry` from `codeT`, writing the next state in unary onto
`stateT` and loading `wOut`, `dIn`, `dW` into `SimReg`. -/
def readEntryCode {k : ℕ} (codeT stateT : Fin k) (tick : RegProg SimReg k Bool SimSym) :
    RegProg SimReg k Bool SimSym :=
  RegProg.seq (readUnaryToState codeT stateT tick)
    (RegProg.seq (readOptBoolCode codeT tick)
      (RegProg.seq (readHeadMoveCode codeT tick fun r d ↦ { r with dIn := d })
        (readHeadMoveCode codeT tick fun r d ↦ { r with dW := d })))

/-- Unified execution theorem for `readEntryCode`. -/
theorem exec_readEntryCode {k : ℕ} (codeT stateT : Fin k) (hcs : codeT ≠ stateT)
    {input : List Bool} {tick : RegProg SimReg k Bool SimSym} {mod : Fin k → Prop} {bound : ℕ}
    {Inv : SimInv k input} (tc : TickContract (input := input) tick mod bound Inv)
    (hloc : TickLocal tc)
    (hnmC : ¬ mod codeT) (hnmS : ¬ mod stateT)
    {r : SimReg} {s : TapeState k Bool SimSym input} {code : List Bool} {pos : ℕ}
    (hbd : max 1 code.length ≤ bound) (hInv : tc.Inv s)
    (hcode : r.halted = false → HasCodeAt s codeT code pos)
    (hstate : r.halted = false → HasUnaryAt s stateT 0) :
    ∃ r' s' steps pos' q',
      (readEntryCode codeT stateT tick).Exec input (r, s) (r', s') steps bound ∧
      (r.halted = true → r' = r ∧ s' = s ∧ steps ≤ 8) ∧
      r'.symA = r.symA ∧ r'.symW = r.symW ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ codeT → j ≠ stateT → ¬ mod j → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      tc.Inv s' ∧
      (r'.halted = false → HasCodeAt s' codeT code pos' ∧ pos ≤ pos' ∧
        HasUnaryAt s' stateT q' ∧ q' ≤ code.length) ∧
      (4 ≤ tc.C → StepBudget tc r r' s s' steps (4 * (tc.C - 4)) 10 8) ∧
      (∀ n (out : Fin (n + 3) × Option Bool × HeadMove × HeadMove) rest,
        r.halted = false → code.drop pos = encodeTransitionEntry n out ++ rest →
        (encodeTransitionEntry n out).length ≤ tc.rem s →
        r'.halted = false ∧ r'.acc = r.acc ∧ q' = out.1.val ∧
        r'.wOut = out.2.1 ∧ r'.dIn = out.2.2.1 ∧ r'.dW = out.2.2.2 ∧
        pos' = pos + (encodeTransitionEntry n out).length ∧
        tc.rem s ≤ tc.rem s' + (encodeTransitionEntry n out).length) := by
  rcases exec_readUnaryToState codeT stateT hcs tc hloc hnmC hnmS hbd hInv hcode hstate with
    ⟨r₁, s₁, st₁, p₁, q₁, he₁, hh₁, hsa₁, hsw₁, hin₁, hm₁, hI₁, hc₁, hbd₁, hex₁⟩
  rcases exec_readOptBoolCode codeT tc hloc hnmC hbd hI₁ (fun h ↦ (hc₁ h).1) with
    ⟨r₂, s₂, st₂, p₂, he₂, hh₂, hsa₂, hsw₂, hin₂, hm₂, hI₂, hc₂, hbd₂, hex₂⟩
  rcases exec_readHeadMoveCode codeT tc hloc hnmC (fun r d ↦ { r with dIn := d })
      (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) hbd hI₂ (fun h ↦ (hc₂ h).1) with
    ⟨r₃, s₃, st₃, p₃, he₃, hh₃, hsa₃, hsw₃, hin₃, hm₃, hI₃, hc₃, hbd₃, hex₃⟩
  rcases exec_readHeadMoveCode codeT tc hloc hnmC (fun r d ↦ { r with dW := d })
      (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) hbd hI₃ (fun h ↦ (hc₃ h).1) with
    ⟨r₄, s₄, st₄, p₄, he₄, hh₄, hsa₄, hsw₄, hin₄, hm₄, hI₄, hc₄, hbd₄, hex₄⟩
  have hmono1 : r.halted = true → r₁.halted = true := fun h ↦ by rw [(hh₁ h).1]; exact h
  have hmono2 : r₁.halted = true → r₂.halted = true := fun h ↦ by rw [(hh₂ h).1]; exact h
  have hmono3 : r₂.halted = true → r₃.halted = true := fun h ↦ by rw [(hh₃ h).1]; exact h
  have hmono4 : r₃.halted = true → r₄.halted = true := fun h ↦ by rw [(hh₄ h).1]; exact h
  refine ⟨r₄, s₄, st₁ + (st₂ + (st₃ + st₄)), p₄, q₁, he₁.seq (he₂.seq (he₃.seq he₄)),
    fun hh ↦ ?_, hsa₄.trans (hsa₃.trans (hsa₂.trans hsa₁)),
    hsw₄.trans (hsw₃.trans (hsw₂.trans hsw₁)), hin₄.trans (hin₃.trans (hin₂.trans hin₁)),
    fun j hjc hjs hnj ↦ ⟨(hm₄ j hjc hnj).1.trans ((hm₃ j hjc hnj).1.trans
        ((hm₂ j hjc hnj).1.trans (hm₁ j hjc hjs hnj).1)),
      (hm₄ j hjc hnj).2.trans ((hm₃ j hjc hnj).2.trans
        ((hm₂ j hjc hnj).2.trans (hm₁ j hjc hjs hnj).2))⟩,
    hI₄, fun hl₄ ↦ ?_, fun hc4 ↦ ?_, fun n out rest hl hdrop hrem ↦ ?_⟩
  · rcases hh₁ hh with ⟨hr1, hs1, ht1⟩; rcases hh₂ (hr1 ▸ hh) with ⟨hr2, hs2, ht2⟩
    rcases hh₃ (hr2 ▸ hr1 ▸ hh) with ⟨hr3, hs3, ht3⟩
    rcases hh₄ (hr3 ▸ hr2 ▸ hr1 ▸ hh) with ⟨hr4, hs4, ht4⟩
    exact ⟨hr4.trans (hr3.trans (hr2.trans hr1)), hs4.trans (hs3.trans (hs2.trans hs1)), by omega⟩
  · have hl₃ : r₃.halted = false := by
      by_contra h; exact absurd (hmono4 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₄]; decide)
    have hl₂ : r₂.halted = false := by
      by_contra h; exact absurd (hmono3 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₃]; decide)
    have hl₁ : r₁.halted = false := by
      by_contra h; exact absurd (hmono2 (Bool.eq_true_of_not_eq_false h)) (by rw [hl₂]; decide)
    have hq₄ : HasUnaryAt s₄ stateT q₁ :=
      ⟨(hm₄ stateT hcs.symm hnmS).2.trans ((hm₃ stateT hcs.symm hnmS).2.trans
        ((hm₂ stateT hcs.symm hnmS).2.trans (hc₁ hl₁).2.2.1.1)),
       (hm₄ stateT hcs.symm hnmS).1.trans ((hm₃ stateT hcs.symm hnmS).1.trans
        ((hm₂ stateT hcs.symm hnmS).1.trans (hc₁ hl₁).2.2.1.2))⟩
    exact ⟨(hc₄ hl₄).1,
      le_trans (hc₁ hl₁).2.1 (le_trans (hc₂ hl₂).2 (le_trans (hc₃ hl₃).2 (hc₄ hl₄).2)),
      hq₄, (hc₁ hl₁).2.2.2⟩
  · have hb34 := stepBudget_seq hmono3 hmono4 (hbd₃ hc4) (hbd₄ hc4)
    have hb234 := stepBudget_seq hmono2 (fun h ↦ hmono4 (hmono3 h)) (hbd₂ hc4) hb34
    have hb1234 := stepBudget_seq hmono1 (fun h ↦ hmono4 (hmono3 (hmono2 h))) (hbd₁ hc4) hb234
    exact stepBudget_mono hb1234 (by omega) (by omega) (by omega)
  · rcases out with ⟨q', w', dIn', dW'⟩
    have hlDIn : (encodeHeadMove dIn').length = 2 := by cases dIn' <;> rfl
    have hlDW : (encodeHeadMove dW').length = 2 := by cases dW' <;> rfl
    have hlen_entry : (encodeTransitionEntry n (q', w', dIn', dW')).length =
        (q'.val + 1) + (encodeOptBool w').length + 2 + 2 := by
      change (encodeUnaryPref q'.val ++ encodeOptBool w' ++ encodeHeadMove dIn' ++
        encodeHeadMove dW').length = _
      simp only [List.length_append, length_encodeUnaryPref, hlDIn, hlDW]
    have hdrop1 : code.drop pos = encodeUnaryPref q'.val ++
        (encodeOptBool w' ++ (encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest))) := by
      have h' : code.drop pos = encodeUnaryPref q'.val ++ encodeOptBool w' ++
          encodeHeadMove dIn' ++ encodeHeadMove dW' ++ rest := hdrop
      simpa [List.append_assoc] using h'
    rcases hex₁ q'.val _ hl hdrop1 (by omega) with ⟨hl₁, hacc₁, hp₁, hq₁, hrem₁⟩
    have hdrop2 : code.drop p₁ = encodeOptBool w' ++
        (encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest)) := by
      rw [hp₁, show pos + q'.val + 1 = pos + (q'.val + 1) by omega, ← List.drop_drop, hdrop1,
        List.drop_left' (length_encodeUnaryPref q'.val)]
    rcases hex₂ w' _ hl₁ hdrop2 (by omega) with ⟨hl₂, hacc₂, hw₂, hp₂, hrem₂⟩
    have hdrop3 : code.drop p₂ = encodeHeadMove dIn' ++ (encodeHeadMove dW' ++ rest) := by
      rw [hp₂, ← List.drop_drop, hdrop2, List.drop_left]
    rcases hex₃ dIn' _ hl₂ hdrop3 (by omega) with
      ⟨rM3, hlM3, haccM3, hwM3, _, _, hr3_eq, hp₃, hrem₃⟩
    have hdrop4 : code.drop p₃ = encodeHeadMove dW' ++ rest := by
      rw [hp₃, ← List.drop_drop, hdrop3, List.drop_left' hlDIn]
    rcases hex₄ dW' _ (by rw [hr3_eq]; exact hlM3) hdrop4 (by omega) with
      ⟨rM4, hlM4, haccM4, hwM4, hdIM4, _, hr4_eq, hp₄, hrem₄⟩
    refine ⟨by rw [hr4_eq]; exact hlM4,
      by rw [hr4_eq]; exact haccM4.trans (by rw [hr3_eq]; exact haccM3.trans (hacc₂.trans hacc₁)),
      hq₁, by rw [hr4_eq]; exact hwM4.trans (by rw [hr3_eq]; exact hwM3.trans hw₂),
      by rw [hr4_eq]; exact hdIM4.trans (by rw [hr3_eq]),
      by rw [hr4_eq], by rw [hp₄, hp₃, hp₂, hp₁, hlen_entry]; omega, by omega⟩

end PaperLib.Computability.SchaeferHolantKernel
