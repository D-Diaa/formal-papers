module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConstructibleBounds
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeTime

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ExactTimeCompression
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.SpaceCompression
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.TapeNormalization
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalClockContract
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalCodeScanner
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalSimulation
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalStepMachine
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Time Hierarchy Theorem

Formalization under standard Lean axioms of the Hartmanis–Stearns deterministic multi-tape
Time Hierarchy Theorem, combining time-constructible clock initialization, linear-time clocked
universal simulation of normalized single-work-tape Turing machines, and exact linear time
compression.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.timeHierarchy_diagonalSeparation`: deterministic
  multi-tape diagonal time separation theorem.
- `PaperLib.Computability.SchaeferHolantKernel.timeHierarchy_linear_lt_cubic`: linear time
  `n + 1` is strictly contained in cubic time `(n + 2) ^ 3`.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 3, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Space-from-Time, Alphabet Lifting, and Arithmetic Helpers -/

private lemma reachesExact_step_usesSpace {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {input : List αΓ} {m : ℕ} {c : M.Cfg input}
    (h : Relation.ReachesExact (M.Step input) m (M.initCfg input) c) :
    M.UsesSpaceAtMost m c := by
  induction m generalizing c with
  | zero =>
    obtain rfl := (Relation.reachesExact_zero _ _ _).mp h
    exact M.usesSpaceAtMost_initCfg 0 input
  | succ m ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp h with ⟨c', h', hs⟩
    exact hs.usesSpaceAtMost_succ (ih h')

private lemma clog_two_succ_le_self {m : ℕ} (hm : 1 ≤ m) : Nat.clog 2 (m + 1) ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have ih' := ih (Nat.pos_of_ne_zero hm0)
      calc m + 1 + 1 ≤ 2 * (m + 1) := by omega
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma length_natToBits_le_self {m : ℕ} (hm : 1 ≤ m) : (natToBits m).length ≤ m := by
  rw [length_natToBits]; exact clog_two_succ_le_self hm

private lemma encodeBits_unique {u v : List Bool} (h : encodeBits u = encodeBits v) : u = v := by
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrFun h (u.length : ℤ)
      rw [encodeBits_ge_len le_rfl, encodeBits_nat hlt] at h1; cases h1
    · have h1 := congrFun h (v.length : ℤ)
      rw [encodeBits_nat hgt, encodeBits_ge_len le_rfl] at h1; cases h1
  apply List.ext_getElem hlen
  intro d hd1 hd2
  have h1 := congrFun h (d : ℤ)
  rw [encodeBits_nat hd1, encodeBits_nat hd2, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd1, List.getElem?_eq_getElem hd2] at h1
  simpa using h1

private lemma hasBinAt_unique_list {k : ℕ} {input : List Bool}
    (s : TapeState k Bool SimSym input) (i : Fin k) {u v : List Bool}
    (hu : HasBinAt s i u) (hv : HasBinAt s i v) : u = v :=
  encodeBits_unique (hu.2.symm.trans hv.2)

private lemma hasBinAt_congr {k : ℕ} {input : List Bool}
    {s s' : TapeState k Bool SimSym input} {i : Fin k} {v : List Bool}
    (h : s'.work i = s.work i ∧ s'.workPos i = s.workPos i) (hb : HasBinAt s i v) :
    HasBinAt s' i v :=
  ⟨h.2.trans hb.1, h.1.trans hb.2⟩

private lemma encodeBits_nil_eq_unary_zero : encodeBits [] = encodeUnaryTape 0 := by
  funext j
  rw [encodeBits_def, encodeUnaryTape_def]
  simp only [List.length_nil, Nat.cast_zero]
  split_ifs <;> first | rfl | omega

private lemma numStates_add_three_le_encodeNormTM1 (N : NormTM1) :
    N.numStates + 3 ≤ (encodeNormTM1 N).length := by
  rw [encodeNormTM1_eq_table, List.length_append, length_encodeUnaryPref]
  have hflat : ∀ (es : List (Fin (N.numStates + 3) × Option Bool × HeadMove × HeadMove)),
      es.length ≤ (es.flatMap (encodeTransitionEntry N.numStates)).length := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have he : 1 ≤ (encodeTransitionEntry N.numStates e).length := by
        change 1 ≤ (encodeUnaryPref e.1.val ++ encodeOptBool e.2.1 ++
          encodeHeadMove e.2.2.1 ++ encodeHeadMove e.2.2.2).length
        simp only [List.length_append, length_encodeUnaryPref]
        omega
      omega
  have hlen := hflat (normTM1TableEntries N)
  rw [length_normTM1TableEntries] at hlen
  omega

private def unInlSym : Option (SimSym ⊕ Empty) → Option SimSym
  | none => none
  | some (.inl s) => some s
  | some (.inr e) => Empty.elim e

private lemma unInlSym_map_inl (o : Option SimSym) : unInlSym (o.map Sum.inl) = o := by
  cases o <;> rfl

private lemma map_inl_unInlSym (o : Option (SimSym ⊕ Empty)) :
    (unInlSym o).map Sum.inl = o := by
  rcases o with _ | (s | e)
  · rfl
  · rfl
  · exact Empty.elim e

private def liftTMInl {m : ℕ} (M : MultiTapeTM m Bool SimSym) :
    MultiTapeTM m Bool (SimSym ⊕ Empty) :=
  MultiTapeTM.mk M.Q M.qFin M.qDec M.q₀ M.accept M.reject M.disjoint_accept_reject
    fun q a w ↦
      {t | M.trans q a (fun i ↦ unInlSym (w i)) t.1 (fun i ↦ unInlSym (t.2.1 i)) t.2.2.1 t.2.2.2}

private lemma isDeterministic_liftTMInl {m : ℕ} {M : MultiTapeTM m Bool SimSym}
    (hdet : M.IsDeterministic) : (liftTMInl M).IsDeterministic := by
  intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  rcases hdet q a (fun i ↦ unInlSym (w i)) q₁ (fun i ↦ unInlSym (w₁ i)) dIn₁ dW₁
      q₂ (fun i ↦ unInlSym (w₂ i)) dIn₂ dW₂ h₁ h₂ with ⟨hq, hw, hdIn, hdW⟩
  refine ⟨hq, funext fun i ↦ ?_, hdIn, hdW⟩
  rw [← map_inl_unInlSym (w₁ i), ← map_inl_unInlSym (w₂ i), congrFun hw i]

private def liftCfgInl {m : ℕ} {M : MultiTapeTM m Bool SimSym} {input : List Bool}
    (c : M.Cfg input) : (liftTMInl M).Cfg input :=
  ⟨c.q, c.inPos, c.inPos_le, fun i j ↦ (c.work i j).map Sum.inl, c.workPos⟩

private lemma reachesExact_liftTMInl {m : ℕ} {M : MultiTapeTM m Bool SimSym}
    {input : List Bool} {t : ℕ} {c₁ c₂ : M.Cfg input}
    (h : Relation.ReachesExact (M.Step input) t c₁ c₂) :
    Relation.ReachesExact ((liftTMInl M).Step input) t (liftCfgInl c₁) (liftCfgInl c₂) :=
  h.map liftCfgInl fun a b ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hwork⟩ ↦ by
    refine ⟨hna, hnr, fun i ↦ (w' i).map Sum.inl, dIn, dW, ?_, hin, hpos, fun i ↦ ?_⟩
    · change M.trans a.q input[a.inPos]? (fun i ↦ unInlSym ((a.work i (a.workPos i)).map Sum.inl))
        b.q (fun i ↦ unInlSym ((w' i).map Sum.inl)) dIn dW
      simp only [unInlSym_map_inl]
      exact htr
    · funext j
      simp only [liftCfgInl, hwork i]
      by_cases hj : j = a.workPos i <;> simp [Function.update, hj]

/-! ### Section 2: Phase-2 Setup Subroutines (`rewindInPosProg`, `copyInputToCodeProg`) -/

private def rewindInPosProg {m : ℕ} (t0 tmpT : Fin m) : RegProg SimReg m Bool SimSym :=
  .seq (copyBin t0 tmpT)
    (.seq (countDownLoop tmpT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)))
      (clearBin tmpT))

private lemma exec_rewindInPosProg {m : ℕ} (t0 tmpT : Fin m) (hne : t0 ≠ tmpT)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound Tn : ℕ}
    (hTn : input.length + 1 ≤ Tn) (hb : max 1 (natToBits Tn).length ≤ bound)
    (hs : s.UsesSpace bound) (ht0 : HasBinAt s t0 (natToBits Tn)) (htmp : HasBinAt s tmpT []) :
    ∃ r' s' steps,
      (rewindInPosProg t0 tmpT).Exec input (r, s) (r', s') steps bound ∧
      steps ≤ 13 * Tn + 18 * (natToBits Tn).length + 38 ∧
      s'.inPos = 0 ∧ HasBinAt s' t0 (natToBits Tn) ∧ HasBinAt s' tmpT [] ∧
      (∀ j : Fin m, j ≠ t0 → j ≠ tmpT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  rcases exec_copyBin t0 tmpT hne hb hs ht0 htmp with
    ⟨s₁, st₁, he₁, hst₁, h1t0, h1tmp, hmod₁, hsp₁⟩
  let InvLoop : TapeState m Bool SimSym input → Prop := fun st ↦
    (∃ v : List Bool, HasBinAt st tmpT v ∧ st.inPos ≤ bitsVal v + 1) ∧
    (∀ j : Fin m, j ≠ tmpT → st.work j = s₁.work j ∧ st.workPos j = s₁.workPos j) ∧
    st.UsesSpace bound
  let InvDone : TapeState m Bool SimSym input → Prop := fun st ↦
    (∃ v : List Bool, HasBinAt st tmpT v ∧ st.inPos ≤ bitsVal v) ∧
    (∀ j : Fin m, j ≠ tmpT → st.work j = s₁.work j ∧ st.workPos j = s₁.workPos j) ∧
    st.UsesSpace bound
  let fLeft : RegTapeAction SimReg m Bool SimSym := fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)
  have hDec_pos : ∀ (st st' : TapeState m Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st tmpT v → 0 < bitsVal v → HasBinAt st' tmpT (decBits v) →
      (∀ j : Fin m, j ≠ tmpT → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      (0 : ℕ) = 0 ∧ InvLoop st' := by
    rintro st st' v ⟨⟨u, hu, hle⟩, hoth, _⟩ hbv hpos hbv' hmod hin' hsp'
    obtain rfl := hasBinAt_unique_list st tmpT hbv hu
    refine ⟨rfl, ⟨decBits v, hbv', ?_⟩, fun j hj ↦ ?_, hsp'⟩
    · rw [hin', bitsVal_decBits hpos]; omega
    · exact ⟨(hmod j hj).1.trans (hoth j hj).1, (hmod j hj).2.trans (hoth j hj).2⟩
  have hDec_zero : ∀ (st st' : TapeState m Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st tmpT v → bitsVal v = 0 → HasBinAt st' tmpT v →
      (∀ j : Fin m, j ≠ tmpT → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      (0 : ℕ) = 0 ∧ InvDone st' := by
    rintro st st' v ⟨⟨u, hu, hle⟩, hoth, _⟩ hbv _ hbv' hmod hin' hsp'
    obtain rfl := hasBinAt_unique_list st tmpT hbv hu
    exact ⟨rfl, ⟨v, hbv', hin'.symm ▸ hle⟩,
      fun j hj ↦ ⟨(hmod j hj).1.trans (hoth j hj).1, (hmod j hj).2.trans (hoth j hj).2⟩, hsp'⟩
  have hbody : ∀ (r0 : SimReg) (st : TapeState m Bool SimSym input) (v : List Bool),
      InvLoop st → HasBinAt st tmpT v → v.length = (natToBits Tn).length →
      ∃ r1 st1 steps,
        (RegProg.act fLeft).Exec input (r0, st) (r1, st1) steps bound ∧
        InvDone st1 ∧ st1.work tmpT = st.work tmpT ∧ st1.workPos tmpT = st.workPos tmpT ∧
        steps + 0 ≤ 0 + 1 := by
    rintro r0 st v ⟨⟨u, hu, hle⟩, hoth, hsp⟩ hbv _
    obtain rfl := hasBinAt_unique_list st tmpT hbv hu
    let st1 := st.apply (fLeft.toTapeAction r0)
    have hsp1 : st1.UsesSpace bound := fun j ↦ by
      simpa [st1, fLeft, RegTapeAction.toTapeAction_apply, Function.update_eq_self] using hsp j
    have hw_eq : ∀ j : Fin m, st1.work j = st.work j ∧ st1.workPos j = st.workPos j := fun j ↦
      ⟨by funext p; simp [st1, fLeft, Function.update_eq_self], by simp [st1, fLeft]⟩
    have hin1 : st1.inPos = st.inPos - 1 := by simp [st1, fLeft, HeadMove.moveNat_left]
    refine ⟨r0, st1, 1, RegProg.Exec.act (f := fLeft) hsp hsp1,
      ⟨⟨v, hasBinAt_congr (hw_eq tmpT) hbv, by omega⟩,
        fun j hj ↦ ⟨(hw_eq j).1.trans (hoth j hj).1, (hw_eq j).2.trans (hoth j hj).2⟩, hsp1⟩,
      (hw_eq tmpT).1, (hw_eq tmpT).2, le_rfl⟩
  have hInv0 : InvDone s₁ :=
    ⟨⟨natToBits Tn, h1tmp, by rw [bitsVal_natToBits]; have := s₁.inPos_le; omega⟩,
      fun _ _ ↦ ⟨rfl, rfl⟩, hsp₁⟩
  rcases exec_countDownLoop tmpT (.act fLeft) InvLoop InvDone (fun _ ↦ 0) 1 hb
      (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.2) hDec_pos hDec_zero hbody hInv0 h1tmp with
    ⟨r₂, s₂, v₂, st₂, he₂, _, ⟨⟨u, hu, hle2⟩, hoth2, hsp₂⟩, h2tmp, hv2_zero, hv2_len, hst₂⟩
  obtain rfl := hasBinAt_unique_list s₂ tmpT h2tmp hu
  have hs2_in : s₂.inPos = 0 := by omega
  rcases exec_clearBin tmpT (r := r₂) (by rw [hv2_len]; exact hb) hsp₂ h2tmp with
    ⟨s₃, st₃, he₃, hst₃, h3tmp, hmod₃, hsp₃⟩
  have h3t0 : HasBinAt s₃ t0 (natToBits Tn) :=
    hasBinAt_congr (hmod₃.2 t0 hne) (hasBinAt_congr (hoth2 t0 hne) h1t0)
  rw [bitsVal_natToBits] at hst₂
  rw [hv2_len] at hst₃
  refine ⟨r₂, s₃, st₁ + (st₂ + st₃), he₁.seq (he₂.seq he₃), by omega, hmod₃.1.trans hs2_in,
    h3t0, h3tmp, fun j hj0 hjt ↦ ?_, hsp₃⟩
  have h3 := hmod₃.2 j hjt
  have h2 := hoth2 j hjt
  have h1 := hmod₁.2 j hj0 hjt
  exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

private def codePrefixTape (x : List Bool) (d : ℕ) (j : ℤ) : Option SimSym :=
  if j = -1 then some .sep
  else if 0 ≤ j ∧ j < (d : ℤ) then some (.bit (x.getD j.toNat false))
  else none

private lemma codePrefixTape_zero (x : List Bool) : codePrefixTape x 0 = encodeBits [] := by
  funext j; rw [encodeBits_def]; dsimp only [codePrefixTape]; simp only [List.length_nil]
  split_ifs <;> first | rfl | omega

private lemma codePrefixTape_len (x : List Bool) : codePrefixTape x x.length = encodeBits x := by
  funext j; rw [encodeBits_def]; rfl

private def copyInputToCodeProg {m : ℕ} (codeT : Fin m) : RegProg SimReg m Bool SimSym :=
  .seq (initSepBin codeT)
    (.seq (.actOne codeT fun r sym ↦ (r, sym, .right))
      (.seq (.whileLoop (fun _ a _ ↦ a.isSome)
          (.act fun r a w ↦
            (r, Function.update w codeT (a.map SimSym.bit), .right,
              Function.update (fun _ ↦ .stay) codeT .right)))
        (.seq (walkBackSep codeT)
          (.actOne codeT fun r sym ↦ (r, sym, .right)))))

private lemma exec_copyInputToCodeProg {m : ℕ} (codeT : Fin m) {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound : ℕ}
    (hb : max 1 input.length ≤ bound) (hs : s.UsesSpace bound) (hin0 : s.inPos = 0)
    (hp0 : s.workPos codeT = 0) (hw0 : s.work codeT = fun _ ↦ none) :
    ∃ s' steps,
      (copyInputToCodeProg codeT).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 4 * input.length + 8 ∧
      HasCodeAt s' codeT input 0 ∧
      (∀ j : Fin m, j ≠ codeT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left 1 _) hb
  have hbn : input.length ≤ bound := le_trans (le_max_right 1 _) hb
  rcases exec_initSepBin codeT (r := r) hb1 hs hp0 hw0 with ⟨s₁, he₁, h1bin, hmod₁, hsp₁⟩
  rcases stepRightFromSep codeT (r := r) hb1 hsp₁ h1bin.1 h1bin.2 with
    ⟨s₂, he₂, h2p, h2w, hmod₂, hsp₂⟩
  have h2in : s₂.inPos = 0 := hmod₂.1.trans (hmod₁.1.trans hin0)
  let cond : RegTapeTest SimReg m Bool SimSym := fun _ a _ ↦ a.isSome
  let fStep : RegTapeAction SimReg m Bool SimSym := fun r a w ↦
    (r, Function.update w codeT (a.map SimSym.bit), .right,
      Function.update (fun _ ↦ .stay) codeT .right)
  let Inv : RegState SimReg m Bool SimSym input → Prop := fun rs ↦
    rs.1 = r ∧ ∃ d ≤ input.length, rs.2.inPos = d ∧ rs.2.workPos codeT = (d : ℤ) ∧
      rs.2.work codeT = codePrefixTape input d ∧
      (∀ j : Fin m, j ≠ codeT → rs.2.work j = s₂.work j ∧ rs.2.workPos j = s₂.workPos j) ∧
      rs.2.UsesSpace bound
  let Φ : RegState SimReg m Bool SimSym input → ℕ := fun rs ↦ 2 * (input.length - rs.2.inPos)
  have hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps, (RegProg.act fStep).Exec input rs rs' steps bound ∧ Inv rs' ∧
        steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', sc⟩ ⟨hr', d, hd, hdin, hdp, hdw, hoth, hsp⟩ hcond
    dsimp only at hr' hdin hdp hdw hoth hsp hcond
    have hdlt : d < input.length := by
      by_contra hge
      rw [hdin, List.getElem?_eq_none (by omega)] at hcond; cases hcond
    let sn := sc.apply (fStep.toTapeAction r')
    have hspn : sn.UsesSpace bound := fun j ↦ by
      by_cases hj : j = codeT
      · subst hj
        refine ⟨?_, fun p hp ↦ ?_⟩
        · simp only [sn, TapeState.apply_workPos, fStep, RegTapeAction.toTapeAction_apply,
            Function.update_self, hdp, HeadMove.toInt_right, abs_le]
          constructor <;> omega
        · simp only [sn, TapeState.apply_work, fStep, RegTapeAction.toTapeAction_apply,
            Function.update_self]
          by_cases hpe : p = sc.workPos j
          · subst hpe; exact absurd (hsp j).1 (not_le_of_gt hp)
          · rw [Function.update_of_ne hpe]; exact (hsp j).2 p hp
      · refine ⟨?_, fun p hp ↦ ?_⟩
        · simp only [sn, TapeState.apply_workPos, fStep, RegTapeAction.toTapeAction_apply,
            Function.update_of_ne hj, HeadMove.toInt_stay, add_zero]
          exact (hsp j).1
        · simp only [sn, TapeState.apply_work, fStep, RegTapeAction.toTapeAction_apply,
            Function.update_of_ne hj, Function.update_eq_self]
          exact (hsp j).2 p hp
    refine ⟨(r', sn), 1, RegProg.Exec.act (f := fStep) hsp hspn,
      ⟨hr', d + 1, by omega, ?_, ?_, ?_, fun j hj ↦ ?_, hspn⟩, ?_⟩
    · simp only [sn, TapeState.apply_inPos, fStep, RegTapeAction.toTapeAction_apply,
        HeadMove.moveNat_right, hdin]
      omega
    · simp only [sn, TapeState.apply_workPos, fStep, RegTapeAction.toTapeAction_apply,
        Function.update_self, hdp, HeadMove.toInt_right]
      omega
    · funext p
      simp only [sn, TapeState.apply_work, fStep, RegTapeAction.toTapeAction_apply,
        Function.update_self, hdp, hdw, hdin, List.getElem?_eq_getElem hdlt]
      by_cases hp : p = (d : ℤ)
      · subst hp
        rw [Function.update_self]; dsimp only [codePrefixTape]
        simp [show (d : ℤ) ≠ -1 by omega, show 0 ≤ (d : ℤ) ∧ (d : ℤ) < (d : ℤ) + 1 by omega,
          Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt]
      · rw [Function.update_of_ne hp]; dsimp only [codePrefixTape]
        by_cases h1 : p = -1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 0 ≤ p ∧ p < (d : ℤ)
          · have h2' : 0 ≤ p ∧ p < (d : ℤ) + 1 := by omega
            simp [h2, h2']
          · have h2' : ¬ (0 ≤ p ∧ p < (d : ℤ) + 1) := by omega
            simp [h2, h2']
    · exact ⟨by funext p; simp [sn, fStep, Function.update_of_ne hj, Function.update_eq_self,
          (hoth j hj).1],
        by simp [sn, fStep, Function.update_of_ne hj, (hoth j hj).2]⟩
    · dsimp only [Φ]
      simp only [sn, TapeState.apply_inPos, fStep, RegTapeAction.toTapeAction_apply,
        HeadMove.moveNat_right, hdin]
      omega
  have hInv2 : Inv (r, s₂) :=
    ⟨rfl, 0, Nat.zero_le _, h2in, h2p, by rw [h2w, codePrefixTape_zero],
      fun _ _ ↦ ⟨rfl, rfl⟩, hsp₂⟩
  rcases RegProg.Exec.while_potential Inv Φ (fun _ h ↦ h.2.choose_spec.2.2.2.2.2) hstep
      (2 * input.length) (r, s₂) (by simp [Φ, h2in]) hInv2 with
    ⟨⟨r₃, s₃⟩, st₃, he₃, ⟨hr₃, d, hd, h3in, h3p, h3w, h3oth, hsp₃⟩, hfalse, hst₃⟩
  dsimp only at hr₃ h3in h3p h3w h3oth hsp₃ hfalse
  obtain rfl := hr₃.symm
  have hdeq : d = input.length := by
    by_contra hne
    have hlt : d < input.length := by omega
    have ht : cond r (input[s₃.inPos]?) (fun j ↦ s₃.work j (s₃.workPos j)) = true := by
      dsimp only [cond]; rw [h3in, List.getElem?_eq_getElem hlt]; rfl
    rw [ht] at hfalse; cases hfalse
  subst hdeq
  rw [codePrefixTape_len] at h3w
  rcases exec_walkBackSep codeT (r := r) hb1 hsp₃ (encodeBits input) h3w encodeBits_sep
      (d := input.length + 1) (by rw [h3p]; omega) (fun n _ ↦ encodeBits_ne_sep input n)
      (by omega) with ⟨s₄, st₄, he₄, hst₄, h4p, h4w, hmod₄, hsp₄⟩
  rcases stepRightFromSep codeT (r := r) hb1 hsp₄ h4p h4w with
    ⟨s₅, he₅, h5p, h5w, hmod₅, hsp₅⟩
  have hst₃' : st₃ ≤ 2 * input.length + 1 := by simpa [Φ, h2in] using hst₃
  refine ⟨s₅, 2 + (1 + (st₃ + (st₄ + 1))), he₁.seq (he₂.seq (he₃.seq (he₄.seq he₅))), by omega,
    ⟨Nat.zero_le _, h5p, h5w⟩, fun j hj ↦ ?_, hsp₅⟩
  have h5 := hmod₅.2 j hj
  have h4 := hmod₄.2 j hj
  have h3 := h3oth j hj
  have h2 := hmod₂.2 j hj
  have h1 := hmod₁.2 j hj
  exact ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))),
    h5.2.trans (h4.2.trans (h3.2.trans (h2.2.trans h1.2)))⟩

/-! ### Section 3: Clocked Diagonal Simulator Program `timeDiagProg` -/

private def timeDiagSetupProg (k : ℕ) (hk : 1 ≤ k) : RegProg SimReg (k + 5) Bool SimSym :=
  let t0 : Fin (k + 5) := ⟨0, by omega⟩
  let tmpT : Fin (k + 5) := ⟨k, by omega⟩
  let clkT : Fin (k + 5) := ⟨k + 1, by omega⟩
  let codeT : Fin (k + 5) := ⟨k + 3, by omega⟩
  let stateT : Fin (k + 5) := ⟨k + 4, by omega⟩
  .seq (initSepBin tmpT)
    (.seq (rewindInPosProg t0 tmpT)
      (.seq (copyInputToCodeProg codeT)
        (.seq (rewindInPosProg t0 tmpT)
          (.seq (initSepBin clkT)
            (.seq (copyBin t0 clkT)
              (.seq (initSepBin stateT)
                (.seq (.actOne stateT fun r sym ↦ (r, sym, .right))
                  (.act fun _ _ w ↦ (SimReg.init, w, .stay, fun _ ↦ .stay)))))))))

private def timeDiagLoopProg (k : ℕ) : RegProg SimReg (k + 5) Bool SimSym :=
  let clkT : Fin (k + 5) := ⟨k + 1, by omega⟩
  let workT : Fin (k + 5) := ⟨k + 2, by omega⟩
  let codeT : Fin (k + 5) := ⟨k + 3, by omega⟩
  let stateT : Fin (k + 5) := ⟨k + 4, by omega⟩
  .whileLoop (fun r _ _ ↦ !r.halted)
    (simStepProg false workT codeT stateT (tickClock clkT))

private def timeDiagProg (k : ℕ) (hk : 1 ≤ k) : RegProg SimReg (k + 5) Bool SimSym :=
  .seq (timeDiagSetupProg k hk) (timeDiagLoopProg k)

private lemma exec_timeDiagSetupProg (k : ℕ) (hk : 1 ≤ k) {input : List Bool} {r : SimReg}
    {s : TapeState (k + 5) Bool SimSym input} {bound Tn : ℕ}
    (hTn : input.length + 1 ≤ Tn) (hb : max 1 (max input.length (natToBits Tn).length) ≤ bound)
    (hs : s.UsesSpace bound)
    (ht0 : HasBinAt s ⟨0, by omega⟩ (natToBits Tn))
    (hblank : ∀ j : Fin (k + 5), k ≤ j.val → s.workPos j = 0 ∧ s.work j = fun _ ↦ none) :
    ∃ s_init steps,
      (timeDiagSetupProg k hk).Exec input (r, s) (SimReg.init, s_init) steps bound ∧
      steps ≤ 72 * Tn + 100 ∧
      s_init.inPos = 0 ∧
      HasBinAt s_init ⟨k + 1, by omega⟩ (natToBits Tn) ∧
      HasWorkAt s_init ⟨k + 2, by omega⟩ (fun _ ↦ none) 0 ∧
      HasCodeAt s_init ⟨k + 3, by omega⟩ input 0 ∧
      HasUnaryAt s_init ⟨k + 4, by omega⟩ 0 ∧
      s_init.UsesSpace bound := by
  let t0 : Fin (k + 5) := ⟨0, by omega⟩
  let tmpT : Fin (k + 5) := ⟨k, by omega⟩
  let clkT : Fin (k + 5) := ⟨k + 1, by omega⟩
  let workT : Fin (k + 5) := ⟨k + 2, by omega⟩
  let codeT : Fin (k + 5) := ⟨k + 3, by omega⟩
  let stateT : Fin (k + 5) := ⟨k + 4, by omega⟩
  have hne_0_tmp : t0 ≠ tmpT := by
    intro h; have := congrArg Fin.val h; dsimp [t0, tmpT] at this; omega
  have hne_0_clk : t0 ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [t0, clkT] at this; omega
  have hne_0_code : t0 ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [t0, codeT] at this; omega
  have hne_tmp_code : tmpT ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [tmpT, codeT] at this; omega
  have hne_clk_0 : clkT ≠ t0 := hne_0_clk.symm
  have hne_clk_tmp : clkT ≠ tmpT := by
    intro h; have := congrArg Fin.val h; dsimp [clkT, tmpT] at this; omega
  have hne_clk_code : clkT ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [clkT, codeT] at this; omega
  have hne_w_0 : workT ≠ t0 := by
    intro h; have := congrArg Fin.val h; dsimp [workT, t0] at this; omega
  have hne_w_tmp : workT ≠ tmpT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, tmpT] at this; omega
  have hne_w_clk : workT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, clkT] at this; omega
  have hne_w_code : workT ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, codeT] at this; omega
  have hne_w_st : workT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, stateT] at this; omega
  have hne_c_0 : codeT ≠ t0 := hne_0_code.symm
  have hne_c_tmp : codeT ≠ tmpT := hne_tmp_code.symm
  have hne_c_clk : codeT ≠ clkT := hne_clk_code.symm
  have hne_c_st : codeT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [codeT, stateT] at this; omega
  have hne_s_0 : stateT ≠ t0 := by
    intro h; have := congrArg Fin.val h; dsimp [stateT, t0] at this; omega
  have hne_s_tmp : stateT ≠ tmpT := by
    intro h; have := congrArg Fin.val h; dsimp [stateT, tmpT] at this; omega
  have hne_s_clk : stateT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [stateT, clkT] at this; omega
  have hne_s_code : stateT ≠ codeT := hne_c_st.symm
  have hb1 : 1 ≤ bound := le_trans (le_max_left 1 _) hb
  have hb_in : max 1 input.length ≤ bound := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_right 1 _) hb); omega
  have hb_T : max 1 (natToBits Tn).length ≤ bound := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right 1 _) hb); omega
  -- 1. initSepBin tmpT
  rcases exec_initSepBin tmpT (r := r) hb1 hs (hblank tmpT (by dsimp [tmpT]; omega)).1
      (hblank tmpT (by dsimp [tmpT]; omega)).2 with ⟨s1, he1, h1tmp, hm1, hsp1⟩
  have h1t0 : HasBinAt s1 t0 (natToBits Tn) := hasBinAt_congr (hm1.2 t0 hne_0_tmp) ht0
  -- 2. rewindInPosProg t0 tmpT
  rcases exec_rewindInPosProg t0 tmpT hne_0_tmp hTn hb_T hsp1 h1t0 h1tmp with
    ⟨r2, s2, st2, he2, hst2, h2in, h2t0, h2tmp, hm2, hsp2⟩
  -- 3. copyInputToCodeProg codeT
  have h2code_p : s2.workPos codeT = 0 :=
    (hm2 codeT hne_c_0 hne_c_tmp).2.trans
      ((hm1.2 codeT hne_c_tmp).2.trans (hblank codeT (by dsimp [codeT]; omega)).1)
  have h2code_w : s2.work codeT = fun _ ↦ none :=
    (hm2 codeT hne_c_0 hne_c_tmp).1.trans
      ((hm1.2 codeT hne_c_tmp).1.trans (hblank codeT (by dsimp [codeT]; omega)).2)
  rcases exec_copyInputToCodeProg codeT (r := r2) hb_in hsp2 h2in h2code_p h2code_w with
    ⟨s3, st3, he3, hst3, h3code, hm3, hsp3⟩
  have h3t0 : HasBinAt s3 t0 (natToBits Tn) := hasBinAt_congr (hm3 t0 hne_0_code) h2t0
  have h3tmp : HasBinAt s3 tmpT [] := hasBinAt_congr (hm3 tmpT hne_tmp_code) h2tmp
  -- 4. rewindInPosProg t0 tmpT
  rcases exec_rewindInPosProg t0 tmpT hne_0_tmp hTn hb_T hsp3 h3t0 h3tmp with
    ⟨r4, s4, st4, he4, hst4, h4in, h4t0, _, hm4, hsp4⟩
  -- 5. initSepBin clkT
  have h4clk_p : s4.workPos clkT = 0 :=
    (hm4 clkT hne_clk_0 hne_clk_tmp).2.trans ((hm3 clkT hne_clk_code).2.trans
      ((hm2 clkT hne_clk_0 hne_clk_tmp).2.trans ((hm1.2 clkT hne_clk_tmp).2.trans
        (hblank clkT (by dsimp [clkT]; omega)).1)))
  have h4clk_w : s4.work clkT = fun _ ↦ none :=
    (hm4 clkT hne_clk_0 hne_clk_tmp).1.trans ((hm3 clkT hne_clk_code).1.trans
      ((hm2 clkT hne_clk_0 hne_clk_tmp).1.trans ((hm1.2 clkT hne_clk_tmp).1.trans
        (hblank clkT (by dsimp [clkT]; omega)).2)))
  rcases exec_initSepBin clkT (r := r4) hb1 hsp4 h4clk_p h4clk_w with
    ⟨s5, he5, h5clk, hm5, hsp5⟩
  have h5t0 : HasBinAt s5 t0 (natToBits Tn) := hasBinAt_congr (hm5.2 t0 hne_0_clk) h4t0
  -- 6. copyBin t0 clkT
  rcases exec_copyBin t0 clkT hne_0_clk hb_T hsp5 h5t0 h5clk with
    ⟨s6, st6, he6, hst6, _, h6clk, hm6, hsp6⟩
  -- 7. initSepBin stateT
  have h6st_p : s6.workPos stateT = 0 :=
    (hm6.2 stateT hne_s_0 hne_s_clk).2.trans ((hm5.2 stateT hne_s_clk).2.trans
      ((hm4 stateT hne_s_0 hne_s_tmp).2.trans ((hm3 stateT hne_s_code).2.trans
        ((hm2 stateT hne_s_0 hne_s_tmp).2.trans ((hm1.2 stateT hne_s_tmp).2.trans
          (hblank stateT (by dsimp [stateT]; omega)).1)))))
  have h6st_w : s6.work stateT = fun _ ↦ none :=
    (hm6.2 stateT hne_s_0 hne_s_clk).1.trans ((hm5.2 stateT hne_s_clk).1.trans
      ((hm4 stateT hne_s_0 hne_s_tmp).1.trans ((hm3 stateT hne_s_code).1.trans
        ((hm2 stateT hne_s_0 hne_s_tmp).1.trans ((hm1.2 stateT hne_s_tmp).1.trans
          (hblank stateT (by dsimp [stateT]; omega)).2)))))
  rcases exec_initSepBin stateT (r := r4) hb1 hsp6 h6st_p h6st_w with
    ⟨s7, he7, h7st, hm7, hsp7⟩
  -- 8. stepRightFromSep stateT
  rcases stepRightFromSep stateT (r := r4) hb1 hsp7 h7st.1 h7st.2 with
    ⟨s8, he8, h8stp, h8stw, hm8, hsp8⟩
  -- 9. reset SimReg.init
  let fRst : RegTapeAction SimReg (k + 5) Bool SimSym :=
    fun _ _ w ↦ (SimReg.init, w, .stay, fun _ ↦ .stay)
  have hs9_eq : s8.apply (fRst.toTapeAction r4) = s8 := by
    apply TapeState.ext
    · simp [fRst, RegTapeAction.toTapeAction_apply]
    · funext j; simp [fRst, RegTapeAction.toTapeAction_apply]
    · funext j; simp [fRst, RegTapeAction.toTapeAction_apply]
  have he9 : (RegProg.act fRst).Exec input (r4, s8) (SimReg.init, s8) 1 bound := by
    have h := RegProg.Exec.act (f := fRst) (r := r4) hsp8 (by rw [hs9_eq]; exact hsp8)
    simpa [hs9_eq, fRst] using h
  -- Assemble postconditions on s8
  have h8in : s8.inPos = 0 :=
    hm8.1.trans (hm7.1.trans (hm6.1.trans (hm5.1.trans h4in)))
  have h8clk : HasBinAt s8 clkT (natToBits Tn) :=
    hasBinAt_congr (hm8.2 clkT hne_s_clk.symm)
      (hasBinAt_congr (hm7.2 clkT hne_s_clk.symm) h6clk)
  have h8work_p : s8.workPos workT = 0 :=
    (hm8.2 workT hne_w_st).2.trans ((hm7.2 workT hne_w_st).2.trans
      ((hm6.2 workT hne_w_0 hne_w_clk).2.trans ((hm5.2 workT hne_w_clk).2.trans
        ((hm4 workT hne_w_0 hne_w_tmp).2.trans ((hm3 workT hne_w_code).2.trans
          ((hm2 workT hne_w_0 hne_w_tmp).2.trans ((hm1.2 workT hne_w_tmp).2.trans
            (hblank workT (by dsimp [workT]; omega)).1)))))))
  have h8work_w : s8.work workT = fun _ ↦ none :=
    (hm8.2 workT hne_w_st).1.trans ((hm7.2 workT hne_w_st).1.trans
      ((hm6.2 workT hne_w_0 hne_w_clk).1.trans ((hm5.2 workT hne_w_clk).1.trans
        ((hm4 workT hne_w_0 hne_w_tmp).1.trans ((hm3 workT hne_w_code).1.trans
          ((hm2 workT hne_w_0 hne_w_tmp).1.trans ((hm1.2 workT hne_w_tmp).1.trans
            (hblank workT (by dsimp [workT]; omega)).2)))))))
  have h8work : HasWorkAt s8 workT (fun _ ↦ none) 0 :=
    ⟨h8work_p, fun j ↦ by rw [h8work_w]; rfl⟩
  have h8code_p : s8.workPos codeT = 0 :=
    (hm8.2 codeT hne_c_st).2.trans ((hm7.2 codeT hne_c_st).2.trans
      ((hm6.2 codeT hne_c_0 hne_c_clk).2.trans ((hm5.2 codeT hne_c_clk).2.trans
        ((hm4 codeT hne_c_0 hne_c_tmp).2.trans h3code.2.1))))
  have h8code_w : s8.work codeT = encodeBits input :=
    (hm8.2 codeT hne_c_st).1.trans ((hm7.2 codeT hne_c_st).1.trans
      ((hm6.2 codeT hne_c_0 hne_c_clk).1.trans ((hm5.2 codeT hne_c_clk).1.trans
        ((hm4 codeT hne_c_0 hne_c_tmp).1.trans h3code.2.2))))
  have h8state : HasUnaryAt s8 stateT 0 := ⟨h8stp, h8stw.trans encodeBits_nil_eq_unary_zero⟩
  have hlenT : (natToBits Tn).length ≤ Tn := length_natToBits_le_self (by omega)
  refine ⟨s8, 2 + (st2 + (st3 + (st4 + (2 + (st6 + (2 + (1 + 1))))))),
    he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq (he8.seq he9))))))),
    by omega, h8in, h8clk, h8work, ⟨Nat.zero_le _, h8code_p, h8code_w⟩, h8state, hsp8⟩

private lemma exec_timeDiagLoopProg_term (k : ℕ) {input : List Bool}
    {s₀ : TapeState (k + 5) Bool SimSym input} {bound Tn : ℕ}
    (hTn : input.length + 1 ≤ Tn) (hbound : 100 * Tn + 500 ≤ bound)
    (hs₀ : s₀.UsesSpace bound)
    (hclk : HasBinAt s₀ ⟨k + 1, by omega⟩ (natToBits Tn))
    (hwork0 : s₀.workPos ⟨k + 2, by omega⟩ = 0)
    (hcode : HasCodeAt s₀ ⟨k + 3, by omega⟩ input 0)
    (hstate : HasUnaryAt s₀ ⟨k + 4, by omega⟩ 0) :
    ∃ r_end s_end steps,
      (timeDiagLoopProg k).Exec input (SimReg.init, s₀) (r_end, s_end) steps bound ∧
      steps ≤ 34 * Tn + 237 ∧ s_end.UsesSpace bound := by
  let clkT : Fin (k + 5) := ⟨k + 1, by omega⟩
  let workT : Fin (k + 5) := ⟨k + 2, by omega⟩
  let codeT : Fin (k + 5) := ⟨k + 3, by omega⟩
  let stateT : Fin (k + 5) := ⟨k + 4, by omega⟩
  have hwc : workT ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, codeT] at this; omega
  have hws : workT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, stateT] at this; omega
  have hcs : codeT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [codeT, stateT] at this; omega
  have hnmW : workT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, clkT] at this; omega
  have hnmC : codeT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [codeT, clkT] at this; omega
  have hnmS : stateT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [stateT, clkT] at this; omega
  have hlenT : (natToBits Tn).length ≤ Tn := length_natToBits_le_self (by omega)
  have hb_len : max 1 (natToBits Tn).length ≤ bound := by omega
  have hb_code : max 1 input.length ≤ bound := by omega
  let tc := tickClockContract (input := input) clkT (natToBits Tn).length bound 26 hb_len (by omega)
  rcases tickClockContract_spec (input := input) clkT (natToBits Tn).length bound 26 hb_len
      (by omega) with ⟨htcC, htcHalt, htcSpec⟩
  rcases htcSpec hclk rfl hs₀ with ⟨hInv0, hΦ0, _⟩
  have hΦ0_le : tc.Φ s₀ ≤ 30 * Tn := by
    have hz := zerosCount_le_length (natToBits Tn)
    rw [hΦ0, bitsVal_natToBits]; omega
  let Inv : RegState SimReg (k + 5) Bool SimSym input → Prop := fun rs ↦
    tc.Inv rs.2 ∧
    (rs.1.halted = false →
      HasCodeAt rs.2 codeT input 0 ∧
      (∃ q ≤ input.length, HasUnaryAt rs.2 stateT q) ∧
      2 * |rs.2.workPos workT| + (tc.Φ rs.2 : ℤ) ≤ (tc.Φ s₀ : ℤ))
  let Ψ : RegState SimReg (k + 5) Bool SimSym input → ℕ := fun rs ↦
    if rs.1.halted then 0 else tc.Φ rs.2 + tc.haltCost + 226
  have hstep : ∀ rs, Inv rs → (!rs.1.halted) = true →
      ∃ rs' steps, (simStepProg false workT codeT stateT (tickClock clkT)).Exec input rs rs' steps
          bound ∧ Inv rs' ∧ steps + 1 + Ψ rs' ≤ Ψ rs := by
    rintro ⟨r, s⟩ ⟨hInv, hlive_inv⟩ hcond
    dsimp only at hInv hlive_inv hcond
    have hlive : r.halted = false := by simpa using hcond
    rcases hlive_inv hlive with ⟨hc, ⟨q, hq_le, hst⟩, hwp_pot⟩
    have hwork_open : |s.workPos workT| + 1 ≤ (bound : ℤ) := by
      have h1 : 2 * |s.workPos workT| ≤ (tc.Φ s₀ : ℤ) := by omega
      have h2 : (tc.Φ s₀ : ℤ) ≤ (30 * Tn : ℤ) := by exact_mod_cast hΦ0_le
      omega
    rcases exec_simStepProg false workT codeT stateT hwc hws hcs tc
        (tickLocal_clock clkT (natToBits Tn).length bound 26 hb_len (by omega))
        hnmW hnmC hnmS (L := 1) hb_code (by omega) hInv hlive hc hst
        (fun _ ↦ hwork_open) (fun h ↦ by cases h) with
      ⟨r', s', steps, q', he, _, hInv', hwp_step, hpost, _, hbudget, _⟩
    have hb12 := hbudget (by rw [htcC])
    refine ⟨(r', s'), steps, he, ⟨hInv', fun hl' ↦ ?_⟩, ?_⟩
    · dsimp only at hl' ⊢
      rcases hpost hl' with ⟨hc', hst', hq'⟩
      simp only [hl', Bool.false_eq_true, ↓reduceIte] at hb12
      exact ⟨hc', ⟨q', hq', hst'⟩, by omega⟩
    · dsimp only [Ψ]
      cases hr' : r'.halted <;>
        simp only [hlive, hr', Bool.false_eq_true, ↓reduceIte] at hb12 ⊢ <;> omega
  have hInv_init : Inv (SimReg.init, s₀) :=
    ⟨hInv0, fun _ ↦ ⟨hcode, ⟨0, Nat.zero_le _, hstate⟩, by rw [hwork0]; simp⟩⟩
  rcases RegProg.Exec.while_potential (cond := fun (r : SimReg) _ _ ↦ !r.halted)
      (body := simStepProg false workT codeT stateT (tickClock clkT))
      Inv Ψ (fun _ h ↦ tc.inv_space _ h.1) hstep
      (Ψ (SimReg.init, s₀)) (SimReg.init, s₀) le_rfl hInv_init with
    ⟨⟨r_end, s_end⟩, steps, he, hInv_end, _, hsteps⟩
  have hΨ0 : Ψ (SimReg.init, s₀) ≤ 34 * Tn + 236 := by
    dsimp only [Ψ]; rw [show SimReg.init.halted =
      false from rfl, htcHalt]; simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  exact ⟨r_end, s_end, steps, he, by omega, tc.inv_space _ hInv_end.1⟩

private lemma exec_timeDiagLoopProg_sim (k : ℕ) (N : NormTM1) (pad : List Bool)
    {bound Tn : ℕ} (hTn : (encodeNormTM1 N ++ pad).length + 1 ≤ Tn)
    (hbound : 100 * Tn + 500 ≤ bound)
    {qTarget : Fin (N.numStates + 3)} (hqTarget : qTarget = 1 ∨ qTarget = 2) :
    let x := encodeNormTM1 N ++ pad
    let clkT : Fin (k + 5) := ⟨k + 1, by omega⟩
    let workT : Fin (k + 5) := ⟨k + 2, by omega⟩
    let codeT : Fin (k + 5) := ⟨k + 3, by omega⟩
    let stateT : Fin (k + 5) := ⟨k + 4, by omega⟩
    let hb_len : max 1 (natToBits Tn).length ≤ bound := by
      have := length_natToBits_le_self (show 1 ≤ Tn by omega); omega
    let tc := tickClockContract (input := x) clkT (natToBits Tn).length bound 26 hb_len (by omega)
    ∀ (m : ℕ) (r : SimReg) (s : TapeState (k + 5) Bool SimSym x) (c : N.toTM.Cfg x),
      tc.Inv s → r.halted = false →
      HasCodeAt s codeT x 0 →
      HasUnaryAt s stateT (c.q : Fin (N.numStates + 3)).val →
      s.inPos = c.inPos →
      HasWorkAt s workT (c.work 0) (c.workPos 0) →
      |c.workPos 0| + (m : ℤ) + 1 ≤ (bound : ℤ) →
      2 * (encodeNormTM1 N).length * (m + 1) ≤ tc.rem s →
      (((normTM1StepCfg N x)^[m] c).q : Fin (N.numStates + 3)) = qTarget →
      ∃ r_end s_end steps,
        (timeDiagLoopProg k).Exec x (r, s) (r_end, s_end) steps bound ∧
        s_end.UsesSpace bound ∧ r_end.halted = true ∧ r_end.acc = decide (qTarget = 1) := by
  intro x clkT workT codeT stateT hb_len tc
  have hwc : workT ≠ codeT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, codeT] at this; omega
  have hws : workT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, stateT] at this; omega
  have hcs : codeT ≠ stateT := by
    intro h; have := congrArg Fin.val h; dsimp [codeT, stateT] at this; omega
  have hnmW : workT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [workT, clkT] at this; omega
  have hnmC : codeT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [codeT, clkT] at this; omega
  have hnmS : stateT ≠ clkT := by
    intro h; have := congrArg Fin.val h; dsimp [stateT, clkT] at this; omega
  have hb_code : max 1 x.length ≤ bound := by dsimp only [x]; omega
  have hN_le : N.numStates + 3 ≤ bound := by
    have h1 := numStates_add_three_le_encodeNormTM1 N
    have h2 : (encodeNormTM1 N).length ≤ x.length := by simp [x]
    omega
  have h1_val : (1 : Fin (N.numStates + 3)).val = 1 :=
    Nat.mod_eq_of_lt (show 1 < N.numStates + 3 by omega)
  have h2_val : (2 : Fin (N.numStates + 3)).val = 2 :=
    Nat.mod_eq_of_lt (show 2 < N.numStates + 3 by omega)
  have h1_ne_2 : (1 : Fin (N.numStates + 3)) ≠ 2 := by
    intro h; have := congrArg Fin.val h; rw [h1_val, h2_val] at this; omega
  have hstep_halt : ∀ (j : ℕ) (c : N.toTM.Cfg x),
      ((c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) ∨
        (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3))) →
      (normTM1StepCfg N x)^[j] c = c := by
    intro j c hc
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      let q : Fin (N.numStates + 3) := c.q
      change (if q = (1 : Fin (N.numStates + 3)) ∨
        q = (2 : Fin (N.numStates + 3)) then c else _) = c
      split_ifs with h'
      · rfl
      · exact absurd hc h'
  intro m
  induction m with
  | zero =>
    intro r s c hInv hlive hcode hstate hin hwork hwp hrem hq_end
    dsimp only [Function.iterate_zero, id_eq] at hq_end
    have hq_bd : (c.q : Fin (N.numStates + 3)).val ≤ bound := le_trans (le_of_lt c.q.isLt) hN_le
    rcases exec_simStepProg false workT codeT stateT hwc hws hcs tc
        (tickLocal_clock clkT (natToBits Tn).length bound 26 hb_len (by omega))
        hnmW hnmC hnmS (L := 1) hb_code hq_bd hInv hlive hcode hstate
        (fun _ ↦ by rw [hwork.1]; omega) (fun h ↦ by cases h) with
      ⟨r', s', st₁, _, he₁, _, hInv', _, _, _, _, hex₁⟩
    rcases hex₁ N pad c rfl rfl hin hwork (by omega) with ⟨hacc₁, hrej₁, _⟩
    rcases hqTarget with rfl | rfl
    · rcases hacc₁ (by rw [hq_end, h1_val]) with ⟨hr'h, hr'a, _⟩
      exact ⟨r', s', st₁ + 1 + 1,
        RegProg.Exec.while_true (tc.inv_space s hInv) (by simp [hlive]) he₁
          (RegProg.Exec.while_false (tc.inv_space s' hInv') (by simp [hr'h])),
        tc.inv_space s' hInv', hr'h, by simp [hr'a]⟩
    · rcases hrej₁ (by rw [hq_end, h2_val]) with ⟨hr'h, hr'a, _⟩
      exact ⟨r', s', st₁ + 1 + 1,
        RegProg.Exec.while_true (tc.inv_space s hInv) (by simp [hlive]) he₁
          (RegProg.Exec.while_false (tc.inv_space s' hInv') (by simp [hr'h])),
        tc.inv_space s' hInv', hr'h, by simp [hr'a, h1_ne_2.symm]⟩
  | succ m ih =>
    intro r s c hInv hlive hcode hstate hin hwork hwp hrem hq_end
    have hq_bd : (c.q : Fin (N.numStates + 3)).val ≤ bound := le_trans (le_of_lt c.q.isLt) hN_le
    rcases exec_simStepProg false workT codeT stateT hwc hws hcs tc
        (tickLocal_clock clkT (natToBits Tn).length bound 26 hb_len (by omega))
        hnmW hnmC hnmS (L := 1) hb_code hq_bd hInv hlive hcode hstate
        (fun _ ↦ by rw [hwork.1]; omega) (fun h ↦ by cases h) with
      ⟨r', s', st₁, q', he₁, _, hInv', hwp_step, hpost, _, _, hex₁⟩
    rcases hex₁ N pad c rfl rfl hin hwork (by nlinarith) with ⟨hacc₁, hrej₁, hstep₁⟩
    by_cases hq1 : (c.q : Fin (N.numStates + 3)).val = 1
    · have hc1 : (c.q : Fin (N.numStates + 3)) = (1 : Fin (N.numStates + 3)) :=
        Fin.ext (hq1.trans h1_val.symm)
      have hqt1 : qTarget = 1 := by
        rw [← hq_end, hstep_halt (m + 1) c (Or.inl hc1)]; exact hc1
      rcases hacc₁ hq1 with ⟨hr'h, hr'a, _⟩
      exact ⟨r', s', st₁ + 1 + 1,
        RegProg.Exec.while_true (tc.inv_space s hInv) (by simp [hlive]) he₁
          (RegProg.Exec.while_false (tc.inv_space s' hInv') (by simp [hr'h])),
        tc.inv_space s' hInv', hr'h, by simp [hr'a, hqt1]⟩
    · by_cases hq2 : (c.q : Fin (N.numStates + 3)).val = 2
      · have hc2 : (c.q : Fin (N.numStates + 3)) = (2 : Fin (N.numStates + 3)) :=
          Fin.ext (hq2.trans h2_val.symm)
        have hqt2 : qTarget = 2 := by
          rw [← hq_end, hstep_halt (m + 1) c (Or.inr hc2)]; exact hc2
        rcases hrej₁ hq2 with ⟨hr'h, hr'a, _⟩
        exact ⟨r', s', st₁ + 1 + 1,
          RegProg.Exec.while_true (tc.inv_space s hInv) (by simp [hlive]) he₁
            (RegProg.Exec.while_false (tc.inv_space s' hInv') (by simp [hr'h])),
          tc.inv_space s' hInv', hr'h, by simp [hr'a, hqt2, h1_ne_2.symm]⟩
      · rcases hstep₁ hq1 hq2 with ⟨hrem', hopen, _⟩
        rcases hopen rfl with ⟨hl', hq', hin', hwork'⟩
        rcases hpost hl' with ⟨hcode', hstate', _⟩
        rw [hq'] at hstate'
        have hwp' : |(normTM1StepCfg N x c).workPos 0| + (m : ℤ) + 1 ≤ (bound : ℤ) := by
          rw [← hwork'.1]; rw [hwork.1] at hwp_step; omega
        have hrem_next : 2 * (encodeNormTM1 N).length * (m + 1) ≤ tc.rem s' := by nlinarith
        have hq_next : (((normTM1StepCfg N x)^[m] (normTM1StepCfg N x c)).q :
            Fin (N.numStates + 3)) = qTarget := by
          rw [← Function.iterate_succ_apply (normTM1StepCfg N x) m c]; exact hq_end
        rcases ih r' s' (normTM1StepCfg N x c) hInv' hl' hcode' hstate' hin' hwork' hwp'
            hrem_next hq_next with ⟨r_end, s_end, st₂, he₂, hsp_end, hh_end, ha_end⟩
        exact ⟨r_end, s_end, st₁ + st₂ + 1,
          RegProg.Exec.while_true (tc.inv_space s hInv) (by simp [hlive]) he₁ he₂,
          hsp_end, hh_end, ha_end⟩

/-! ### Section 4: Deterministic Time Hierarchy Theorem and Witnesses -/

/-- **Deterministic Time Hierarchy Theorem**: for every time-constructible bound `T` eventually
dominating `c * (t n ^ 2 + n + 1)` for every constant `c`, there exists a binary language
decidable in deterministic multi-tape time `T` that is not decidable in deterministic multi-tape
time `t`. -/
theorem timeHierarchy_diagonalSeparation {t T : ℕ → ℕ}
    (hT_const : IsTimeConstructible T)
    (hsep : ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (t n ^ 2 + n + 1) ≤ T n) :
    ∃ L : Set (List Bool), InMultiTapeDTIME id T L ∧ ¬ InMultiTapeDTIME id t L := by
  rcases hT_const with ⟨hT_ge, k, hk, C_T, M_T, hdetT, hMT⟩
  let M_diag₀ : MultiTapeTM (k + 5) Bool SimSym :=
    (timeDiagProg k hk).toMultiTapeTM SimReg.init (fun r _ _ ↦ !r.acc)
  let M_diag : MultiTapeTM (k + 5) Bool (SimSym ⊕ Empty) := liftTMInl M_diag₀
  let D_multi : MultiTapeTM (k + 5) Bool (SimSym ⊕ Empty) := M_T.seqCompose M_diag
  have hdetD : D_multi.IsDeterministic :=
    M_T.seqCompose_isDeterministic hdetT
      (isDeterministic_liftTMInl (RegProg.isDeterministic_toMultiTapeTM _ _ _))
  let c_tot : ℕ := C_T + 106
  let d_tot : ℕ := 340
  let L_diag : Set (List Bool) :=
    { x : List Bool | D_multi.AcceptsInTime (c_tot * T x.length + d_tot) x }
  have hrun_diag : ∀ (x : List Bool),
      let Tn := T x.length
      let bound := max (C_T * Tn) (100 * Tn + 500)
      ∃ (t₁ : ℕ) (c₁ : M_T.Cfg x) (s_mid : TapeState (k + 5) Bool SimSym x),
        t₁ ≤ C_T * Tn ∧
        Relation.ReachesExact (M_T.Step x) t₁ (M_T.initCfg x) c₁ ∧
        c₁.q ∈ M_T.accept ∧
        s_mid.UsesSpace bound ∧
        HasBinAt s_mid ⟨0, by omega⟩ (natToBits Tn) ∧
        (∀ j : Fin (k + 5), k ≤ j.val → s_mid.workPos j = 0 ∧ s_mid.work j = fun _ ↦ none) ∧
        liftCfgInl (M := M_diag₀)
          ⟨M_diag₀.q₀, s_mid.inPos, s_mid.inPos_le, s_mid.work, s_mid.workPos⟩ =
          seqMidCfg M_T M_diag c₁ := by
    intro x Tn bound
    rcases hMT x with ⟨c₁, hreach, hacc₁, hwp0, hw0⟩
    rcases Relation.reachesWithin_iff.mp hreach with ⟨t₁, ht₁, hex₁⟩
    have hsp₁ : M_T.UsesSpaceAtMost (C_T * Tn) c₁ :=
      (reachesExact_step_usesSpace hex₁).mono ht₁
    let s_mid : TapeState (k + 5) Bool SimSym x :=
      ⟨c₁.inPos, c₁.inPos_le,
       fun i j ↦ if hi : i.val < k then c₁.work ⟨i.val, hi⟩ j else none,
       fun i ↦ if hi : i.val < k then c₁.workPos ⟨i.val, hi⟩ else 0⟩
    have hsp_mid : s_mid.UsesSpace bound := fun i ↦ by
      by_cases hi : i.val < k
      · have h1 := hsp₁ ⟨i.val, hi⟩
        refine ⟨?_, fun j hj ↦ ?_⟩
        · simp only [s_mid, hi, ↓reduceDIte]
          exact h1.1.trans (Int.ofNat_le.mpr (le_max_left _ _))
        · simp only [s_mid, hi, ↓reduceDIte]
          exact h1.2 j (lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_left _ _)) hj)
      · simp [s_mid, hi]
    have hmid_eq : liftCfgInl (M := M_diag₀)
        ⟨M_diag₀.q₀, s_mid.inPos, s_mid.inPos_le, s_mid.work, s_mid.workPos⟩ =
        seqMidCfg M_T M_diag c₁ := by
      apply MultiTapeTM.Cfg.ext
      · rfl
      · rfl
      · funext i j
        change (if hi : i.val < k then c₁.work ⟨i.val, hi⟩ j else none).map Sum.inl =
          if hi : i.val < k then (c₁.work ⟨i.val, hi⟩ j).map Sum.inl else none
        split_ifs <;> rfl
      · funext i; rfl
    have hk0 : 0 < k := by omega
    refine ⟨t₁, c₁, s_mid, ht₁, hex₁, hacc₁, hsp_mid,
      ⟨by simp [s_mid, hk0, hwp0], by funext j; simp [s_mid, hk0, hw0]; rfl⟩,
      fun j hj ↦ ⟨by simp [s_mid, show ¬ j.val < k by omega],
        by funext p; simp [s_mid, show ¬ j.val < k by omega]⟩, hmid_eq⟩
  have hdec_all : ∀ x : List Bool, D_multi.DecidesInTime (c_tot * T x.length + d_tot) x := by
    intro x
    let Tn := T x.length
    let bound := max (C_T * Tn) (100 * Tn + 500)
    rcases hrun_diag x with ⟨t₁, c₁, s_mid, ht₁, hex₁, hacc₁, hsp_mid, ht0, hblank, hmid_eq⟩
    have hTn : x.length + 1 ≤ Tn := hT_ge x.length
    have hlenT : (natToBits Tn).length ≤ Tn := length_natToBits_le_self (by omega)
    have hb_setup : max 1 (max x.length (natToBits Tn).length) ≤ bound := by
      dsimp only [bound]; omega
    rcases exec_timeDiagSetupProg k hk (r := SimReg.init) hTn hb_setup hsp_mid ht0 hblank with
      ⟨s_init, st_setup, he_setup, hst_setup, _, hclk, hwork, hcode, hstate, hsp_init⟩
    rcases exec_timeDiagLoopProg_term k hTn (le_max_right _ _) hsp_init hclk hwork.1 hcode
        hstate with ⟨r_end, s_end, st_loop, he_loop, hst_loop, hsp_end⟩
    rcases (he_setup.seq he_loop).toMultiTapeTM_from (acceptCond := fun r _ _ ↦ !r.acc) hsp_end with
      ⟨c₂, hc₂_q, hrun₂⟩
    have hrun₂_step : Relation.ReachesExact (M_diag.Step x) (st_setup + st_loop + 1)
        (seqMidCfg M_T M_diag c₁) (liftCfgInl c₂) := by
      rw [← hmid_eq]
      exact reachesExact_liftTMInl (hrun₂.mono_rel fun _ _ h ↦ h.2.2)
    have hrun_tot := seqCompose_run_step M_T M_diag hex₁ hacc₁ hrun₂_step
    have htime_tot : t₁ + 1 + (st_setup + st_loop + 1) ≤ c_tot * T x.length + d_tot := by
      dsimp only [c_tot, d_tot, Tn] at ht₁ hst_setup hst_loop ⊢; nlinarith
    cases hacc_end : r_end.acc
    · left
      refine ⟨seqLiftCfg₂ M_T M_diag (liftCfgInl c₂), hrun_tot.reachesWithin htime_tot, ?_⟩
      change Sum.inr c₂.q ∈ Sum.inr '' M_diag.accept
      refine ⟨c₂.q, ?_, rfl⟩
      rw [hc₂_q, hacc_end]; rfl
    · right
      refine ⟨seqLiftCfg₂ M_T M_diag (liftCfgInl c₂), hrun_tot.reachesWithin htime_tot, ?_⟩
      change Sum.inr c₂.q ∈ (Sum.inl '' M_T.reject) ∪ (Sum.inr '' M_diag.reject)
      refine Or.inr ⟨c₂.q, ?_, rfl⟩
      rw [hc₂_q, hacc_end]; rfl
  have hL_in_lin : InMultiTapeDTIME id (fun n ↦ c_tot * T n + d_tot) L_diag :=
    ⟨k + 5, SimSym ⊕ Empty, inferInstance, D_multi, hdetD, fun x ↦ ⟨hdec_all x, Iff.rfl⟩⟩
  have hT_big : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 * n + 3 * N₀ + 20 ≤ T n := by
    rcases hsep 26 with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have h26 := hn₀ n hn
    nlinarith
  have hL_in_T : InMultiTapeDTIME id T L_diag :=
    exists_multiTapeTM_exact_time_of_linear hL_in_lin hT_ge hT_big
  refine ⟨L_diag, hL_in_T, ?_⟩
  rintro ⟨k_s, Γ_s, hfin_s, M_s, hdet_s, hM_s⟩
  rcases exists_normTM1_sim M_s hdet_s with ⟨N, C, hC, _, htime_N⟩
  let L_N : ℕ := (encodeNormTM1 N).length
  rcases hsep (2 * L_N * (C + 1)) with ⟨n₀, hn₀⟩
  let n : ℕ := max n₀ L_N
  let pad : List Bool := List.replicate (n - L_N) false
  let x : List Bool := encodeNormTM1 N ++ pad
  have hx_len : x.length = n := by
    dsimp only [x, pad, L_N, n]; rw [List.length_append, List.length_replicate]; omega
  let B : ℕ := C * (t n ^ 2 + 1)
  have hB_eq : C * (t n * t n + 1) = B := by dsimp only [B]; rw [pow_two]
  have hTn_big : 2 * L_N * (B + 1) ≤ T x.length := by
    rw [hx_len]
    have hsep_n := hn₀ n (le_max_left n₀ L_N)
    have h1 : B + 1 ≤ (C + 1) * (t n ^ 2 + n + 1) := by dsimp only [B]; nlinarith
    have h2 : 2 * L_N * (B + 1) ≤ 2 * L_N * (C + 1) * (t n ^ 2 + n + 1) := by nlinarith
    exact le_trans h2 hsep_n
  have hsim_outcome : ∀ (qTarget : Fin (N.numStates + 3)), (qTarget = 1 ∨ qTarget = 2) →
      ((normTM1RunCfg N x B).q : Fin (N.numStates + 3)) = qTarget →
      (qTarget = 1 → D_multi.Rejects x) ∧ (qTarget = 2 → D_multi.Accepts x) := by
    intro qTarget hqT hqB
    let Tn := T x.length
    let bound := max (C_T * Tn) (100 * Tn + 500)
    rcases hrun_diag x with ⟨t₁, c₁, s_mid, _, hex₁, hacc₁, hsp_mid, ht0, hblank, hmid_eq⟩
    have hTn : x.length + 1 ≤ Tn := hT_ge x.length
    have hlenT : (natToBits Tn).length ≤ Tn := length_natToBits_le_self (by omega)
    have hb_setup : max 1 (max x.length (natToBits Tn).length) ≤ bound := by
      dsimp only [bound]; omega
    rcases exec_timeDiagSetupProg k hk (r := SimReg.init) hTn hb_setup hsp_mid ht0 hblank with
      ⟨s_init, st_setup, he_setup, _, h0in, hclk, hwork, hcode, hstate, hsp_init⟩
    have hb_len : max 1 (natToBits Tn).length ≤ bound := by dsimp only [bound]; omega
    rcases tickClockContract_spec (input := x) (⟨k + 1, by omega⟩ : Fin (k + 5))
        (natToBits Tn).length bound 26 hb_len (by omega) with ⟨_, _, htcSpec⟩
    rcases htcSpec hclk rfl hsp_init with ⟨hInv_init, _, hrem_init⟩
    rw [bitsVal_natToBits] at hrem_init
    have hLN_pos : 1 ≤ L_N := by have := numStates_add_three_le_encodeNormTM1 N; omega
    have hB_le_Tn : B + 1 ≤ Tn := by
      have : 2 * 1 * (B + 1) ≤ 2 * L_N * (B + 1) := by nlinarith
      omega
    rcases exec_timeDiagLoopProg_sim k N pad hTn (le_max_right _ _) hqT B SimReg.init s_init
        (N.toTM.initCfg x) hInv_init rfl hcode hstate h0in hwork
        (by
          simp only [MultiTapeTM.initCfg_workPos, abs_zero, zero_add]
          have : B + 1 ≤ bound := by dsimp only [bound]; omega
          exact_mod_cast this)
        (by rw [hrem_init]; exact hTn_big) hqB with
      ⟨r_end, s_end, st_loop, he_loop, hsp_end, _, ha_end⟩
    rcases (he_setup.seq he_loop).toMultiTapeTM_from (acceptCond := fun r _ _ ↦ !r.acc) hsp_end with
      ⟨c₂, hc₂_q, hrun₂⟩
    have hrun₂_step : Relation.ReachesExact (M_diag.Step x) (st_setup + st_loop + 1)
        (seqMidCfg M_T M_diag c₁) (liftCfgInl c₂) := by
      rw [← hmid_eq]
      exact reachesExact_liftTMInl (hrun₂.mono_rel fun _ _ h ↦ h.2.2)
    have hrun_tot := seqCompose_run_step M_T M_diag hex₁ hacc₁ hrun₂_step
    constructor
    · intro hq1
      refine ⟨seqLiftCfg₂ M_T M_diag (liftCfgInl c₂), hrun_tot.reflTransGen, ?_⟩
      change Sum.inr c₂.q ∈ (Sum.inl '' M_T.reject) ∪ (Sum.inr '' M_diag.reject)
      refine Or.inr ⟨c₂.q, ?_, rfl⟩
      rw [hc₂_q, ha_end, hq1]; rfl
    · intro hq2
      have hne : (2 : Fin (N.numStates + 3)) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        have h1v : (1 : Fin (N.numStates + 3)).val = 1 :=
          Nat.mod_eq_of_lt (show 1 < N.numStates + 3 by omega)
        have h2v : (2 : Fin (N.numStates + 3)).val = 2 :=
          Nat.mod_eq_of_lt (show 2 < N.numStates + 3 by omega)
        rw [h1v, h2v] at hv; omega
      refine ⟨seqLiftCfg₂ M_T M_diag (liftCfgInl c₂), hrun_tot.reflTransGen, ?_⟩
      change Sum.inr c₂.q ∈ Sum.inr '' M_diag.accept
      refine ⟨c₂.q, ?_, rfl⟩
      rw [hc₂_q, ha_end, hq2]; simp [hne]; rfl
  rcases hM_s x with ⟨hdec_s, hiff_s⟩
  dsimp only [id_eq] at hdec_s hiff_s
  rw [hx_len] at hdec_s hiff_s
  rcases hdec_s with hacc_s | hrej_s
  · have hx_in : x ∈ L_diag := hiff_s.mpr hacc_s
    have hacc_N : N.toTM.AcceptsInTime B x := by
      rw [← hB_eq]; exact (htime_N (t n) x).1 hacc_s
    have hq1 := (normTM1RunCfg_accepts_iff N x B).mp hacc_N
    have hrejD : D_multi.Rejects x := (hsim_outcome 1 (Or.inl rfl) hq1).1 rfl
    have haccD : D_multi.Accepts x :=
      let ⟨c, hr, hc⟩ := hx_in; ⟨c, hr.reflTransGen, hc⟩
    exact hdetD.not_accepts_and_rejects ⟨haccD, hrejD⟩
  · have hnot_in : x ∉ L_diag := by
      intro hx_in
      have hacc_s := hiff_s.mp hx_in
      exact hdet_s.not_accepts_and_rejects
        ⟨let ⟨c, hr, hc⟩ := hacc_s; ⟨c, hr.reflTransGen, hc⟩,
         let ⟨c, hr, hc⟩ := hrej_s; ⟨c, hr.reflTransGen, hc⟩⟩
    have hrej_N : N.toTM.RejectsInTime B x := by
      rw [← hB_eq]; exact (htime_N (t n) x).2 hrej_s
    have hq2 := (normTM1RunCfg_rejects_iff N x B).mp hrej_N
    have haccD : D_multi.Accepts x := (hsim_outcome 2 (Or.inr rfl) hq2).2 rfl
    rcases hdec_all x with haccD_t | hrejD_t
    · exact hnot_in haccD_t
    · have hrejD : D_multi.Rejects x :=
        let ⟨c, hr, hc⟩ := hrejD_t; ⟨c, hr.reflTransGen, hc⟩
      exact hdetD.not_accepts_and_rejects ⟨haccD, hrejD⟩

/-- Concrete polynomial separation: deterministic multi-tape time `n + 1` is strictly contained
in deterministic multi-tape time `(n + 2) ^ 3`. -/
theorem timeHierarchy_linear_lt_cubic :
    ∃ L : Set (List Bool),
      InMultiTapeDTIME id (fun n ↦ (n + 2) ^ 3) L ∧
      ¬ InMultiTapeDTIME id (fun n ↦ n + 1) L :=
  timeHierarchy_diagonalSeparation isTimeConstructible_cube_succ fun c ↦
    ⟨c, fun n hn ↦ by
      have h1 : (n + 1) ^ 2 + n + 1 ≤ (n + 2) ^ 2 := by nlinarith
      have h2 : c * ((n + 1) ^ 2 + n + 1) ≤ (n + 2) * (n + 2) ^ 2 :=
        Nat.mul_le_mul (by omega) h1
      linarith [show (n + 2) * (n + 2) ^ 2 = (n + 2) ^ 3 by ring]⟩

/-- Non-vacuity witness jointly inhabiting the time-constructibility and asymptotic dominance
hypotheses and strict separation conclusion of `timeHierarchy_diagonalSeparation`. -/
private theorem witness_timeHierarchy :
    IsTimeConstructible (fun n ↦ (n + 2) ^ 3) ∧
    (∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * ((n + 1) ^ 2 + n + 1) ≤ (n + 2) ^ 3) ∧
    (∃ L : Set (List Bool),
      InMultiTapeDTIME id (fun n ↦ (n + 2) ^ 3) L ∧
      ¬ InMultiTapeDTIME id (fun n ↦ n + 1) L) :=
  ⟨isTimeConstructible_cube_succ,
   fun c ↦ ⟨c, fun n hn ↦ by
     have h1 : (n + 1) ^ 2 + n + 1 ≤ (n + 2) ^ 2 := by nlinarith
     have h2 : c * ((n + 1) ^ 2 + n + 1) ≤ (n + 2) * (n + 2) ^ 2 :=
       Nat.mul_le_mul (by omega) h1
     linarith [show (n + 2) * (n + 2) ^ 2 = (n + 2) ^ 3 by ring]⟩,
   timeHierarchy_linear_lt_cubic⟩

end PaperLib.Computability.SchaeferHolantKernel
