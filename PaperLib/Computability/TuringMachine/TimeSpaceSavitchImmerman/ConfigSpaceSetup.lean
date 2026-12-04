module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigStepVerifier
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConstructibleBounds

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigWordSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Space-Constructible Setup Subroutine for Configuration-Word Simulations

Formalization under standard Lean axioms of the setup phase `setupSpaceAndLen` for space-bounded
configuration-graph simulations (Savitch's theorem and Immerman–Szelepcsényi): given a
deterministic space-constructible machine `M_S : MultiTapeTM kS Bool SimSym` computing
`natToBits (S input.length)` on tape `0` within space `C_S * S input.length`, runs `M_S` while
tracking `inPos`, rewinds `inPos` to `0`, computes `natToBits input.length` on tape `kS`, rewinds
`inPos` to `0` again, and erases the scratch tracking tape back to blank within space
`(C_S + 8) * S input.length + 4`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.liftCfgReg`: embeds a `CfgReg M` program into
  product register `CfgReg M × Q`.
- `PaperLib.Computability.SchaeferHolantKernel.setupSpaceAndLen`: verified setup program producing
  `natToBits (S input.length)` on `sT = 0`, `natToBits input.length` on `nT = kS`, `inPos = 0`,
  and blank workspace on all tapes `j ≥ kS + 1`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_liftCfgReg`: execution lifting into product
  registers `CfgReg M × Q`.
- `PaperLib.Computability.SchaeferHolantKernel.exec_setupSpaceAndLen`: exact execution soundness
  and space bound `(C_S + 8) * S input.length + 4` of `setupSpaceAndLen`.

## References

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. **4** (1970), 177–192, doi:10.1016/S0022-0000(70)80006-X.
- N. Immerman, *Nondeterministic space is closed under complementation*, SIAM J. Comput. **17**
  (1988), 935–938, doi:10.1137/0217058.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Register Product Lifting (`liftCfgReg`) -/

/-- Lift a `RegProg (CfgReg M) k Bool (CfgSym M)` into product register `CfgReg M × Q`, leaving
the `Q` component untouched. -/
@[expose] def liftCfgReg {M : SpaceTM Bool} {Q : Type} {k : ℕ} :
    RegProg (CfgReg M) k Bool (CfgSym M) → RegProg (CfgReg M × Q) k Bool (CfgSym M)
  | .skip => .skip
  | .act f => .act fun rq a w ↦ let res := f rq.1 a w; ((res.1, rq.2), res.2)
  | .seq p₁ p₂ => .seq (liftCfgReg p₁) (liftCfgReg p₂)
  | .ite c p₁ p₂ => .ite (fun rq a w ↦ c rq.1 a w) (liftCfgReg p₁) (liftCfgReg p₂)
  | .whileLoop c b => .whileLoop (fun rq a w ↦ c rq.1 a w) (liftCfgReg b)

private def liftCfgLoc {M : SpaceTM Bool} {Q : Type} {k : ℕ} :
    (p : RegProg (CfgReg M) k Bool (CfgSym M)) → p.Loc → (liftCfgReg (Q := Q) p).Loc
  | .skip, loc => loc
  | .act _, loc => loc
  | .seq p₁ _, .inl l => .inl (liftCfgLoc p₁ l)
  | .seq _ p₂, .inr l => .inr (liftCfgLoc p₂ l)
  | .ite _ _ _, .inl u => .inl u
  | .ite _ p₁ _, .inr (.inl l) => .inr (.inl (liftCfgLoc p₁ l))
  | .ite _ _ p₂, .inr (.inr l) => .inr (.inr (liftCfgLoc p₂ l))
  | .whileLoop _ _, .inl u => .inl u
  | .whileLoop _ b, .inr l => .inr (liftCfgLoc b l)

private lemma liftCfgReg_entry {M : SpaceTM Bool} {Q : Type} {k : ℕ}
    (p : RegProg (CfgReg M) k Bool (CfgSym M)) :
    (liftCfgReg (Q := Q) p).entry = p.entry.map (liftCfgLoc p) := by
  induction p with
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [liftCfgReg, RegProg.entry_seq, ih₁, ih₂]
    cases p₁.entry with | none => cases p₂.entry <;> rfl | some _ => rfl
  | _ => rfl

private lemma liftCfgReg_stepLoc {M : SpaceTM Bool} {Q : Type} {k : ℕ}
    (p : RegProg (CfgReg M) k Bool (CfgSym M))
    (loc : p.Loc) (r : CfgReg M) (q : Q) (a : Option Bool) (w : Fin k → Option (CfgSym M)) :
    (liftCfgReg (Q := Q) p).stepLoc (liftCfgLoc p loc) (r, q) a w =
      let res := p.stepLoc loc r a w; (res.1.map (liftCfgLoc p), (res.2.1, q), res.2.2) := by
  induction p generalizing r with
  | skip => cases loc
  | act _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    cases loc with
    | inl l₁ =>
      simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_seq_inl, ih₁, liftCfgReg_entry]
      cases (p₁.stepLoc l₁ r a w).1 with | none => cases p₂.entry <;> rfl | some _ => rfl
    | inr l₂ =>
      simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_seq_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | ite c p₁ p₂ ih₁ ih₂ =>
    rcases loc with u | (l₁ | l₂)
    · cases u; simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_ite_inl, liftCfgReg_entry]
      cases c r a w <;> [cases p₂.entry <;> rfl; cases p₁.entry <;> rfl]
    · simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_ite_inr_inl, ih₁]
      cases (p₁.stepLoc l₁ r a w).1 <;> rfl
    · simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_ite_inr_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | whileLoop c b ih =>
    rcases loc with u | l
    · cases u; simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_whileLoop_inl, liftCfgReg_entry]
      cases c r a w <;> [rfl; cases b.entry <;> rfl]
    · simp only [liftCfgReg, liftCfgLoc, RegProg.stepLoc_whileLoop_inr, ih]
      cases (b.stepLoc l r a w).1 <;> rfl

/-- Exact execution lifting of `liftCfgReg`. -/
theorem exec_liftCfgReg {M : SpaceTM Bool} {Q : Type} {k : ℕ}
    {p : RegProg (CfgReg M) k Bool (CfgSym M)} {input : List Bool} {r₁ r₂ : CfgReg M} {q : Q}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {steps bound : ℕ}
    (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound) :
    (liftCfgReg (Q := Q) p).Exec input ((r₁, q), s₁) ((r₂, q), s₂) steps bound := by
  rw [RegProg.exec_def] at he ⊢; rw [liftCfgReg_entry]
  refine Relation.ReachesExact.map (R' := (liftCfgReg (Q := Q) p).StepWithin input bound)
    (fun st ↦ (st.1.map (liftCfgLoc p), (st.2.1, q), st.2.2)) (fun ⟨l₁, r, s⟩ ⟨l₂, r',
      s'⟩ h ↦ ?_) he
  rcases h with ⟨h1, h2, loc, hloc, hst⟩
  refine ⟨h1, h2, liftCfgLoc p loc, by dsimp only at hloc ⊢; rw [hloc]; rfl, ?_⟩
  dsimp only at hst ⊢
  rcases Prod.mk.inj hst with ⟨rfl, hst2⟩; rcases Prod.mk.inj hst2 with ⟨rfl, rfl⟩
  simp only [liftCfgReg_stepLoc]

@[simp] lemma liftCfgReg_skip {M : SpaceTM Bool} {Q : Type} {k : ℕ} :
    liftCfgReg (M := M) (Q := Q) (k := k) .skip = .skip := rfl

/-! ### Section 2: Subroutine 8 (`setupSpaceAndLen`) -/

private noncomputable def detSimTrans {kS : ℕ} (M_S : MultiTapeTM kS Bool SimSym) :
    M_S.Q → Option Bool → (Fin kS → Option SimSym) →
      M_S.Q × (Fin kS → Option SimSym) × HeadMove × (Fin kS → HeadMove) := fun q a w ↦ by
  classical
  exact if h : ∃ q' w' dIn dW, M_S.trans q a w q' w' dIn dW then
      let h1 := h.choose_spec; let h2 := h1.choose_spec
      (h.choose, h1.choose, h2.choose, h2.choose_spec.choose)
    else (q, w, .stay, fun _ ↦ .stay)

private lemma detSimTrans_eq {kS : ℕ} {M_S : MultiTapeTM kS Bool SimSym}
    (hdet : M_S.IsDeterministic) {q : M_S.Q} {a : Option Bool} {w : Fin kS → Option SimSym}
    {q' : M_S.Q} {w' : Fin kS → Option SimSym} {dIn : HeadMove} {dW : Fin kS → HeadMove}
    (htr : M_S.trans q a w q' w' dIn dW) : detSimTrans M_S q a w = (q', w', dIn, dW) := by
  classical
  have hex : ∃ q' w' dIn dW, M_S.trans q a w q' w' dIn dW := ⟨q', w', dIn, dW, htr⟩
  simp only [detSimTrans, hex, ↓reduceDIte]
  rcases hdet _ _ _ _ _ _ _ _ _ _ _ hex.choose_spec.choose_spec.choose_spec.choose_spec htr with
    ⟨rfl, rfl, rfl, rfl⟩; rfl

private noncomputable def cfgTrackStepAct {M : SpaceTM Bool} {kS extra : ℕ}
    (M_S : MultiTapeTM kS Bool SimSym) :
    RegTapeAction (CfgReg M × M_S.Q) (kS + 2 + extra) Bool (CfgSym M) := fun rq a w ↦
  let wSub : Fin kS → Option SimSym :=
    fun i ↦ (w ⟨i.1, by omega⟩).bind (Sum.elim some (fun _ ↦ none))
  let res := detSimTrans M_S rq.2 a wSub
  let r' : CfgReg M :=
    { rq.1 with
      sim := { rq.1.sim with
        ok := decide (res.2.2.1 = .right ∧ a.isSome)
        carry := decide (res.2.2.1 = .left) } }
  ((r', res.1),
   fun j ↦ if hj : j.1 < kS then (res.2.1 ⟨j.1, hj⟩).map Sum.inl else w j,
   res.2.2.1,
   fun j ↦ if hj : j.1 < kS then res.2.2.2 ⟨j.1, hj⟩ else .stay)

private def cfgTrackPosUpdate {M : SpaceTM Bool} {kS extra : ℕ}
    (M_S : MultiTapeTM kS Bool SimSym) :
    RegProg (CfgReg M × M_S.Q) (kS + 2 + extra) Bool (CfgSym M) :=
  .ite (fun rq _ _ ↦ rq.1.sim.ok)
    (liftCfgReg (liftSimProg (incBin ⟨kS + 1, by omega⟩)))
    (.ite (fun rq _ _ ↦ rq.1.sim.carry)
      (liftCfgReg (liftSimProg (decOrZeroBin ⟨kS + 1, by omega⟩)))
      .skip)

private noncomputable def cfgTrackInPosLoop {M : SpaceTM Bool} {kS extra : ℕ}
    (M_S : MultiTapeTM kS Bool SimSym) :
    RegProg (CfgReg M × M_S.Q) (kS + 2 + extra) Bool (CfgSym M) := by
  classical
  exact .whileLoop (fun rq _ _ ↦ decide (rq.2 ∉ M_S.accept ∧ rq.2 ∉ M_S.reject))
    (.seq (.act (cfgTrackStepAct M_S)) (cfgTrackPosUpdate M_S))

private def eraseEmptySimBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .actOne t fun r _ ↦ (r, none, .right)

private lemma exec_eraseEmptySimBin {M : SpaceTM Bool} {k : ℕ} (t : Fin k)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    (hsp : st.UsesSpace bound) (ht : HasSimBinAt st t []) :
    ∃ st' : TapeState k Bool (CfgSym M) input,
      (eraseEmptySimBin t).Exec input (r, st) (r, st') 1 bound ∧
      st'.workPos t = 0 ∧ st'.work t = (fun _ ↦ none) ∧
      OnlyModifies t st st' ∧ st'.UsesSpace bound := by
  have hact := RegProg.Exec.actOne t (fun (r' : CfgReg M) (_ : Option (CfgSym M)) ↦
      (r', (none : Option (CfgSym M)), HeadMove.right)) (r := r) hsp
    (by simp [ht.1]) (Or.inl rfl)
  refine ⟨_, hact.1, by simp [ht.1], ?_, hact.2.2, hact.2.1⟩
  funext z
  simp only [Function.update_self, ht.1, ht.2]
  by_cases hz : z = -1
  · subst hz; simp
  · rw [Function.update_of_ne hz]
    by_cases hneg : z < -1
    · rw [encodeBits_lt_neg_one hneg]; rfl
    · rw [encodeBits_ge_len (by simp; omega)]; rfl

private lemma actOne_mask_step_sim {k : ℕ} (t : Fin k)
    (g : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove)
    (loc : (RegProg.actOne (αΓ := Bool) t g).Loc) (r : SimReg) (a : Option Bool)
    (w : Fin k → Option SimSym) (j : Fin k) (hj : j ≠ t) :
    ((RegProg.actOne t g).stepLoc loc r a w).2.2.1 j = w j ∧
    ((RegProg.actOne t g).stepLoc loc r a w).2.2.2.2 j = .stay := by
  cases loc
  exact ⟨Function.update_of_ne hj _ w, Function.update_of_ne hj _ (fun _ ↦ HeadMove.stay)⟩

private lemma exec_lift_scanInputToCount {M : SpaceTM Bool} {k : ℕ} (t : Fin k)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ}
    (hb : max 1 (Nat.clog 2 (input.length + 1)) ≤ bound) (hsp : st.UsesSpace bound)
    (hin0 : st.inPos = 0) (htp : st.workPos t = 0) (htw : st.work t = fun _ ↦ none) :
    ∃ (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (liftSimProg (M := M) (scanInputToCount t)).Exec input (r, st) (r, st') steps bound ∧
      st'.inPos = input.length ∧ HasSimBinAt st' t (natToBits input.length) ∧
      (∀ j : Fin k, j ≠ t → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) ∧
      st'.UsesSpace bound := by
  have hproj_sp : (projSimTapeState st).UsesSpace bound := fun j ↦
    ⟨(hsp j).1, fun z hz ↦ by simp only [projSimTapeState_work, (hsp j).2 z hz]; rfl⟩
  rcases exec_scanInputToCount t (r := r.sim) hb hproj_sp hin0 htp
      (by funext z; simp only [projSimTapeState_work, htw]; rfl) with
    ⟨s₂, steps, he₂, _, hbin₂, hin₂, hoth₂, _⟩
  have hmask : ∀ (loc : (scanInputToCount t).Loc) (r' : SimReg) (a : Option Bool)
      (w : Fin k → Option SimSym) (j : Fin k), ¬ (j = t) →
      ((scanInputToCount t).stepLoc loc r' a w).2.2.1 j = w j ∧
      ((scanInputToCount t).stepLoc loc r' a w).2.2.2.2 j = .stay := by
    rintro ((q₁ | q₂) | (⟨⟩ | (q₃ | q₄))) r' a w j hj
    · exact actOne_mask_step_sim t _ q₁ r' a w j hj
    · exact actOne_mask_step_sim t _ q₂ r' a w j hj
    · exact ⟨rfl, rfl⟩
    · rcases q₃ with q₃a | ((⟨⟩ | q₃b) | (q₃c | (⟨⟩ | q₃d)))
      · exact actOne_mask_step_sim t _ q₃a r' a w j hj
      · exact ⟨rfl, rfl⟩
      · exact actOne_mask_step_sim t _ q₃b r' a w j hj
      · exact actOne_mask_step_sim t _ q₃c r' a w j hj
      · exact ⟨rfl, rfl⟩
      · exact actOne_mask_step_sim t _ q₃d r' a w j hj
    · cases q₄; exact ⟨rfl, rfl⟩
  rcases exec_liftSimProg (M := M) hsp he₂ (fun j ↦ j = t) hmask
      (fun j hj z ↦ by subst hj; exact ⟨none, by rw [htw]; rfl⟩) rfl with ⟨he', hsp'⟩
  exact ⟨_, steps, by simpa using he', hin₂,
    ⟨by simp [hbin₂.1], by funext z; simp [hbin₂.2]⟩,
    fun j hj ↦ ⟨by funext z; simp [hj], by simp [hj]⟩, hsp'⟩

private lemma exec_rewindInPos {M : SpaceTM Bool} {k : ℕ} (cnt : Fin k)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {bound : ℕ} {v : List Bool} (hb : max 1 v.length ≤ bound) (hsp : st.UsesSpace bound)
    (hcnt : HasSimBinAt st cnt v) (hin : st.inPos = bitsVal v) :
    ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (countDownCfgLoop cnt (.act fun r' _ w' ↦ (r', w', .left, fun _ ↦ .stay))).Exec input
        (r, st) (r', st') steps bound ∧
      st'.inPos = 0 ∧ (∃ v', HasSimBinAt st' cnt v' ∧ v'.length = v.length) ∧
      (∀ j : Fin k, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) ∧
      st'.UsesSpace bound := by
  let InvL (d : ℕ) (s' : TapeState k Bool (CfgSym M) input) : Prop :=
    s'.inPos = bitsVal v - d ∧ d ≤ bitsVal v ∧
    (∀ j, j ≠ cnt → s'.work j = st.work j ∧ s'.workPos j = st.workPos j) ∧ s'.UsesSpace bound
  let fL : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .left, fun _ ↦ .stay)
  have hstepL : ∀ d < bitsVal v, ∀ (r' : CfgReg M) (s' : TapeState k Bool (CfgSym M) input),
      InvL d s' →
      ∃ r1 s'' steps, (RegProg.act fL).Exec input (r', s') (r1, s'') steps bound ∧
        InvL (d + 1) s'' ∧ s''.work cnt = s'.work cnt ∧ s''.workPos cnt = s'.workPos cnt := by
    rintro d hd r' s' ⟨hip, _, hoth, hsp'⟩
    let s'' := s'.apply (fL.toTapeAction r')
    have hwk : ∀ j, s''.work j = s'.work j ∧ s''.workPos j = s'.workPos j := fun j ↦
      ⟨by funext z; simp [s'', fL, Function.update_eq_self], by simp [s'', fL]⟩
    have hsp'' : s''.UsesSpace bound := fun j ↦ by rw [(hwk j).1, (hwk j).2]; exact hsp' j
    have hip'' : s''.inPos = bitsVal v - (d + 1) := by
      have h1 : s''.inPos = s'.inPos - 1 := by
        simp [s'', TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, fL]
      rw [h1, hip]; omega
    exact ⟨r', s'', 1, RegProg.Exec.act hsp' hsp'',
      ⟨hip'', by omega, fun j hj ↦ ⟨(hwk j).1.trans (hoth j hj).1, (hwk j).2.trans (hoth j hj).2⟩,
        hsp''⟩, (hwk cnt).1, (hwk cnt).2⟩
  rcases exec_countDownCfgLoop cnt (.act fL) InvL hb
      (fun _ _ h ↦ h.2.2.2)
      (fun d sA sB ⟨hip, hdn, hoth, _⟩ hIn hOth hSp ↦
        ⟨hIn.trans hip, hdn, fun j hj ↦ ⟨(hOth j hj).1.trans (hoth j hj).1,
          (hOth j hj).2.trans (hoth j hj).2⟩, hSp⟩)
      hstepL ⟨by simp [hin], Nat.zero_le _, fun _ _ ↦ ⟨rfl, rfl⟩, hsp⟩ hcnt (r := r) with
    ⟨r', s', v', steps, he, ⟨hin', _, hoth', hsp'⟩, hv', hlen', _⟩
  exact ⟨r', s', steps, he, by simpa using hin', ⟨v', hv', hlen'⟩, hoth', hsp'⟩

/-- Subroutine 8: Given a deterministic space-constructible machine `M_S : MultiTapeTM kS Bool
SimSym` computing `S n` on tape `0`, runs `M_S` on tapes `0..kS-1` while tracking `inPos` on tape
`kS + 1`, rewinds `inPos` to `0`, computes `natToBits input.length` on tape `kS`, rewinds `inPos`
to `0` using tape `kS + 1`, and erases tape `kS + 1` back to blank. Every tape `j ≥ kS + 1`
ends blank at head position `0`. -/
noncomputable def setupSpaceAndLen {M : SpaceTM Bool} {kS : ℕ} (extra : ℕ)
    (M_S : MultiTapeTM kS Bool SimSym) :
    RegProg (CfgReg M × M_S.Q) (kS + 2 + extra) Bool (CfgSym M) :=
  let nT : Fin (kS + 2 + extra) := ⟨kS, by omega⟩
  let posT : Fin (kS + 2 + extra) := ⟨kS + 1, by omega⟩
  .seq (liftCfgReg (liftSimProg (initSepBin posT)))
    (.seq (cfgTrackInPosLoop M_S)
      (.seq (liftCfgReg (countDownCfgLoop posT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay))))
        (.seq (liftCfgReg (liftSimProg (clearBin posT)))
          (.seq (liftCfgReg (liftSimProg (scanInputToCount nT)))
            (.seq (liftCfgReg (liftSimProg (copyBin nT posT)))
              (.seq (liftCfgReg
                  (countDownCfgLoop posT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay))))
                (.seq (liftCfgReg (liftSimProg (clearBin posT)))
                  (liftCfgReg (eraseEmptySimBin posT)))))))))

private lemma reflTransGen_reachesExact {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ∃ d : ℕ, Relation.ReachesExact R d x y := by
  induction h with
  | refl => exact ⟨0, (Relation.reachesExact_zero _ _ _).mpr rfl⟩
  | tail _ hab ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, hd.tail hab⟩

/-- Exact execution correctness and space bound `(C_S + 8) * S input.length + 4` for
`setupSpaceAndLen`: starting from the blank initial state, terminates with `HasSimBinAt` holding
`natToBits (S input.length)` on `sT := ⟨0, _⟩`, `natToBits input.length` on `nT := ⟨kS, _⟩`,
`inPos = 0`, and all tapes `j ≥ kS + 1` completely blank (`workPos j = 0 ∧
  work j = fun _ ↦ none`). -/
theorem exec_setupSpaceAndLen {M : SpaceTM Bool} {kS : ℕ} (hkS : 1 ≤ kS) (extra : ℕ)
    (C_S : ℕ) (S : ℕ → ℕ) (M_S : MultiTapeTM kS Bool SimSym) (hdetS : M_S.IsDeterministic)
    {input : List Bool} (hSpos : 1 ≤ S input.length)
    (hlog : Nat.clog 2 (input.length + 2) ≤ S input.length)
    {c_end : M_S.Cfg input}
    (hreach : Relation.ReflTransGen (M_S.StepWithinSpace input (C_S * S input.length))
      (M_S.initCfg input) c_end)
    (hacc : c_end.q ∈ M_S.accept) (hp0 : c_end.workPos ⟨0, hkS⟩ = -1)
    (hw0 : c_end.work ⟨0, hkS⟩ = encodeBits (natToBits (S input.length))) :
    let bound := (C_S + 8) * S input.length + 4
    let sInit : TapeState (kS + 2 + extra) Bool (CfgSym M) input :=
      ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
    ∃ (r' : CfgReg M) (s' : TapeState (kS + 2 + extra) Bool (CfgSym M) input) (steps : ℕ),
      (setupSpaceAndLen (M := M) extra M_S).Exec input
        ((CfgReg.init M, M_S.q₀), sInit) ((r', c_end.q), s') steps bound ∧
      s'.inPos = 0 ∧
      HasSimBinAt s' ⟨0, by omega⟩ (natToBits (S input.length)) ∧
      HasSimBinAt s' ⟨kS, by omega⟩ (natToBits input.length) ∧
      (∀ j : Fin (kS + 2 + extra), kS + 1 ≤ j.1 →
        s'.workPos j = 0 ∧ s'.work j = fun _ ↦ none) ∧
      s'.UsesSpace bound := by
  classical
  intro bound sInit
  let sT : Fin (kS + 2 + extra) := ⟨0, by omega⟩
  let nT : Fin (kS + 2 + extra) := ⟨kS, by omega⟩
  let posT : Fin (kS + 2 + extra) := ⟨kS + 1, by omega⟩
  have hS0_le : C_S * S input.length ≤ bound := by
    have : C_S * S input.length ≤ (C_S + 8) * S input.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hclog_le : Nat.clog 2 (input.length + 1) ≤ bound := by
    have : Nat.clog 2 (input.length + 1) ≤ Nat.clog 2 (input.length + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have : S input.length ≤ (C_S + 8) * S input.length := by nlinarith
    omega
  have hb1 : 1 ≤ bound := by omega
  have hspInit : sInit.UsesSpace bound := fun _ ↦ ⟨by simp [sInit], fun _ _ ↦ rfl⟩
  have hne_i_pos : ∀ i : Fin kS, (⟨i.1, by omega⟩ : Fin (kS + 2 + extra)) ≠ posT := fun i h ↦ by
    have := congrArg Fin.val h; simp [posT] at this; omega
  have hne_n_pos : nT ≠ posT := fun h ↦ by
    have := congrArg Fin.val h; simp [nT, posT] at this
  have hne_s_pos : sT ≠ posT := fun h ↦ by
    have := congrArg Fin.val h; simp [sT, posT] at this
  have hne_s_n : sT ≠ nT := fun h ↦ by
    have := congrArg Fin.val h; simp [sT, nT] at this; omega
  have hne_j_pos : ∀ j : Fin (kS + 2 + extra), kS + 2 ≤ j.1 → j ≠ posT := fun j hj h ↦ by
    have := congrArg Fin.val h; simp [posT] at this; omega
  have hne_j_n : ∀ j : Fin (kS + 2 + extra), kS + 1 ≤ j.1 → j ≠ nT := fun j hj h ↦ by
    have := congrArg Fin.val h; simp [nT] at this; omega
  rcases exec_lift_initSepBin (M := M) posT hb1 hspInit (r := CfgReg.init M) rfl rfl with
    ⟨s1, he1, hpos1, hmod1, hsp1⟩
  let Inv (c : M_S.Cfg input) (s : TapeState (kS + 2 + extra) Bool (CfgSym M) input)
      (v : List Bool) : Prop :=
    s.UsesSpace bound ∧ s.inPos = c.inPos ∧
    (∀ i : Fin kS, s.work ⟨i.1, by omega⟩ = (fun z ↦ (c.work i z).map Sum.inl) ∧
      s.workPos ⟨i.1, by omega⟩ = c.workPos i) ∧
    HasSimBinAt s posT v ∧ bitsVal v = c.inPos ∧ v.length ≤ Nat.clog 2 (input.length + 1) ∧
    (s.workPos nT = 0 ∧ s.work nT = fun _ ↦ none) ∧
    ∀ j : Fin (kS + 2 + extra), kS + 2 ≤ j.1 → s.workPos j = 0 ∧ s.work j = fun _ ↦ none
  have hsim : ∀ (d : ℕ) (c : M_S.Cfg input) (r : CfgReg M) s v,
      Relation.ReachesExact (M_S.StepWithinSpace input (C_S * S input.length)) d c c_end →
      Inv c s v →
      ∃ r' s' v' steps, (cfgTrackInPosLoop (M := M) (extra := extra) M_S).Exec input
        ((r, c.q), s) ((r', c_end.q), s') steps bound ∧ Inv c_end s' v' := by
    intro d; induction d with
    | zero =>
      intro c r s v hre hI
      obtain rfl := (Relation.reachesExact_zero _ _ _).mp hre
      exact ⟨r, s, v, 1, RegProg.Exec.while_false hI.1 (by simp [hacc]), hI⟩
    | succ d ih =>
      intro c r s v hre ⟨hsp, hin, hw, hpos, hval, hlen, hnbl, hbl⟩
      rcases (Relation.reachesExact_succ _ _ _ _).mp hre with
        ⟨c1, ⟨hcS, hc1S, hna, hnr, w', dIn, dW, htr, hin1, hpos1', hw1⟩, hre1⟩
      have hdet_eq := detSimTrans_eq hdetS htr
      have hread_eq : (fun i : Fin kS ↦
          (s.work ⟨i.1, by omega⟩ (s.workPos ⟨i.1, by omega⟩)).bind
            (Sum.elim some (fun _ ↦ none))) = fun i : Fin kS ↦ c.work i (c.workPos i) := by
        funext i; rw [(hw i).1, (hw i).2]; dsimp only
        cases c.work i (c.workPos i) <;> rfl
      let r1 : CfgReg M :=
        { r with sim := { r.sim with
            ok := decide (dIn = .right ∧ (input[c.inPos]?).isSome)
            carry := decide (dIn = .left) } }
      let sA := s.apply ((cfgTrackStepAct (M := M) (extra := extra) M_S).toTapeAction (r, c.q))
      have hact_rw : cfgTrackStepAct (M := M) (extra := extra) M_S (r, c.q) (input[s.inPos]?)
            (fun j ↦ s.work j (s.workPos j)) =
          ((r1, c1.q),
           fun j ↦ if hj : j.1 < kS then (w' ⟨j.1, hj⟩).map Sum.inl else s.work j (s.workPos j),
           dIn, fun j ↦ if hj : j.1 < kS then dW ⟨j.1, hj⟩ else .stay) := by
        dsimp only [cfgTrackStepAct]; rw [hin, hread_eq, hdet_eq]
      have hsA_in : sA.inPos = c1.inPos := by
        simp only [sA, TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, hact_rw]
        rw [hin, hin1]
      have hsA_lt : ∀ i : Fin kS,
          sA.work ⟨i.1, by omega⟩ = (fun z ↦ (c1.work i z).map Sum.inl) ∧
          sA.workPos ⟨i.1, by omega⟩ = c1.workPos i := fun i ↦ by
        refine ⟨?_, ?_⟩
        · funext z
          simp only [sA, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
            i.isLt, ↓reduceDIte, (hw i).1, (hw i).2, hw1 i]
          by_cases hz : z = c.workPos i
          · subst hz; simp
          · simp [Function.update_of_ne hz]
        · simp [sA, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw,
            i.isLt, (hw i).2, hpos1' i]
      have hsA_ge : ∀ j : Fin (kS + 2 + extra), kS ≤ j.1 →
          sA.work j = s.work j ∧ sA.workPos j = s.workPos j := fun j hj ↦ by
        have hnot : ¬ j.1 < kS := by omega
        exact ⟨by funext z; simp [sA, TapeState.apply_work, RegTapeAction.toTapeAction_apply,
            hact_rw, hnot, Function.update_eq_self],
          by simp [sA, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hnot]⟩
      have hsA_sp : sA.UsesSpace bound := fun j ↦ by
        by_cases hj : j.1 < kS
        · rw [(hsA_lt ⟨j.1, hj⟩).1, (hsA_lt ⟨j.1, hj⟩).2]
          have hcm := hc1S.mono hS0_le ⟨j.1, hj⟩
          exact ⟨hcm.1, fun z hz ↦ by simp [hcm.2 z hz]⟩
        · rw [(hsA_ge j (by omega)).1, (hsA_ge j (by omega)).2]; exact hsp j
      have hact0 : (RegProg.act (cfgTrackStepAct (M := M) (extra := extra) M_S)).Exec input
          ((r, c.q), s) ((r1, c1.q), sA) 1 bound := by
        simpa [hact_rw] using
          RegProg.Exec.act (f := cfgTrackStepAct (M := M) (extra := extra) M_S) (r := (r, c.q))
            hsp hsA_sp
      have hposA : HasSimBinAt sA posT v :=
        ⟨(hsA_ge posT (by simp [posT])).2.trans hpos.1,
         (hsA_ge posT (by simp [posT])).1.trans hpos.2⟩
      have hnblA : sA.workPos nT = 0 ∧ sA.work nT = fun _ ↦ none :=
        ⟨(hsA_ge nT (by simp [nT])).2.trans hnbl.1, (hsA_ge nT (by simp [nT])).1.trans hnbl.2⟩
      have hblA : ∀ j : Fin (kS + 2 + extra), kS + 2 ≤ j.1 →
          sA.workPos j = 0 ∧ sA.work j = fun _ ↦ none := fun j hj ↦
        ⟨(hsA_ge j (by omega)).2.trans (hbl j hj).1, (hsA_ge j (by omega)).1.trans (hbl j hj).2⟩
      have hkeep : ∀ {sB : TapeState (kS + 2 + extra) Bool (CfgSym M) input} {vB : List Bool},
          OnlyModifies posT sA sB → sB.UsesSpace bound → HasSimBinAt sB posT vB →
          bitsVal vB = c1.inPos → vB.length ≤ Nat.clog 2 (input.length + 1) → Inv c1 sB vB :=
        fun hm hspB hposB hvalB hlenB ↦
          ⟨hspB, hm.1.trans hsA_in,
           fun i ↦ ⟨(hm.2 _ (hne_i_pos i)).1.trans (hsA_lt i).1,
                    (hm.2 _ (hne_i_pos i)).2.trans (hsA_lt i).2⟩,
           hposB, hvalB, hlenB,
           ⟨(hm.2 nT hne_n_pos).2.trans hnblA.1, (hm.2 nT hne_n_pos).1.trans hnblA.2⟩,
           fun j hj ↦ ⟨(hm.2 j (hne_j_pos j hj)).2.trans (hblA j hj).1,
                       (hm.2 j (hne_j_pos j hj)).1.trans (hblA j hj).2⟩⟩
      have hbranch : ∃ r2 sB vB stB,
          (cfgTrackPosUpdate (M := M) (extra := extra) M_S).Exec input
            ((r1, c1.q), sA) ((r2, c1.q), sB) stB bound ∧ Inv c1 sB vB := by
        by_cases hinc : dIn = .right ∧ (input[c.inPos]?).isSome
        · have hc_lt : c.inPos < input.length := by
            cases hopt : input[c.inPos]? with
            | none => simp [hopt] at hinc | some _ => exact (List.getElem?_eq_some_iff.mp hopt).1
          have hinc_len : (incBits v).length ≤ Nat.clog 2 (input.length + 1) := by
            rw [incBits_length_eq]; split_ifs with hto
            · have hge : 2 ^ v.length ≤ bitsVal v + 1 := by
                by_contra hlt; push Not at hlt
                have := (trailingOnes_lt_iff_succ_lt v).mpr hlt; omega
              have hpow : 2 ^ v.length < 2 ^ Nat.clog 2 (input.length + 1) :=
                lt_of_le_of_lt (by omega : 2 ^ v.length ≤ input.length) (lt_of_lt_of_le
                  (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) (input.length + 1)))
              have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow; omega
            · exact hlen
          rcases exec_lift_incBin posT (max_le hb1 (le_trans hinc_len hclog_le)) hsA_sp hposA
              (r := r1) with ⟨sB, stB, heB, hposB, hmodB, hspB⟩
          exact ⟨r1, sB, incBits v, _,
            RegProg.Exec.ite_true hsA_sp (by simp [r1, hinc]) (exec_liftCfgReg heB),
            hkeep hmodB hspB hposB
              (by rw [bitsVal_incBits, hval, hin1, hinc.1, HeadMove.moveNat_right]; omega) hinc_len⟩
        · have hok : r1.sim.ok = false := by simp only [r1, decide_eq_false_iff_not]; exact hinc
          by_cases hdec : dIn = .left
          · rcases exec_lift_decOrZeroBin posT (max_le hb1 (le_trans hlen hclog_le)) hsA_sp hposA
                (r := r1) with ⟨sB, stB, heB, hposB, hmodB, hspB⟩
            exact ⟨_, sB, if 0 < bitsVal v then decBits v else v, _,
              RegProg.Exec.ite_false hsA_sp hok
                (RegProg.Exec.ite_true hsA_sp (by simp [r1, hdec]) (exec_liftCfgReg heB)),
              hkeep hmodB hspB hposB
                (by rw [hin1, hdec, HeadMove.moveNat_left]; split_ifs with hp
                    · rw [bitsVal_decBits hp, hval]
                    · omega)
                (by split_ifs; · rw [length_decBits]; exact hlen
                    · exact hlen)⟩
          · have hc1_in : c1.inPos = c.inPos := by
              cases dIn with
              | left => exact absurd rfl hdec
              | stay => rw [hin1, HeadMove.moveNat_stay]
              | right =>
                have hnone : input[c.inPos]? = none := by
                  cases hopt : input[c.inPos]? with
                  | none => rfl | some _ => exfalso; exact hinc ⟨rfl, by rw [hopt]; rfl⟩
                rw [hin1, HeadMove.moveNat_right,
                  le_antisymm c.inPos_le (List.getElem?_eq_none_iff.mp hnone)]; omega
            exact ⟨r1, sA, v, _, RegProg.Exec.ite_false hsA_sp hok
                (RegProg.Exec.ite_false hsA_sp (by simp [r1, hdec]) RegProg.Exec.skip),
              hsA_sp, hsA_in, hsA_lt, hposA, hval.trans hc1_in.symm, hlen, hnblA, hblA⟩
      rcases hbranch with ⟨r2, sB, vB, _, heB, hIB⟩
      rcases ih c1 r2 sB vB hre1 hIB with ⟨r', s', v', _, htail, hI'⟩
      exact ⟨r', s', v', _, RegProg.Exec.while_true hsp
        (by simp only [decide_eq_true_eq]; exact ⟨hna, hnr⟩) (hact0.seq heB) htail, hI'⟩
  rcases reflTransGen_reachesExact hreach with ⟨d, hre⟩
  have hInv1 : Inv (M_S.initCfg input) s1 [] :=
    ⟨hsp1, hmod1.1,
     fun i ↦ ⟨by funext z; rw [congrFun (hmod1.2 _ (hne_i_pos i)).1 z]; rfl,
              (hmod1.2 _ (hne_i_pos i)).2⟩,
     hpos1, rfl, Nat.zero_le _,
     ⟨(hmod1.2 nT hne_n_pos).2, (hmod1.2 nT hne_n_pos).1⟩,
     fun j hj ↦ ⟨(hmod1.2 j (hne_j_pos j hj)).2, (hmod1.2 j (hne_j_pos j hj)).1⟩⟩
  rcases hsim d (M_S.initCfg input) (CfgReg.init M) s1 [] hre hInv1 with
    ⟨r2, s2, v2, st2, he2, hsp2, hin2, hw2, hpos2, hval2, hlen2, hnbl2, hbl2⟩
  have hs2_sT : HasSimBinAt s2 sT (natToBits (S input.length)) :=
    ⟨(hw2 ⟨0, hkS⟩).2.trans hp0, (hw2 ⟨0, hkS⟩).1.trans (by rw [hw0])⟩
  rcases exec_rewindInPos posT (max_le hb1 (le_trans hlen2 hclog_le)) hsp2 hpos2
      (hin2.trans hval2.symm) (r := r2) with
    ⟨r3, s3, st3, he3, hin3, ⟨v3, hpos3, hlen3⟩, hoth3, hsp3⟩
  rcases exec_lift_clearBin posT (max_le hb1 (le_trans (hlen3.le.trans hlen2) hclog_le))
      hsp3 hpos3 (r := r3) with ⟨s4, st4, he4, hpos4, hm4, hsp4⟩
  have hs4_in : s4.inPos = 0 := hm4.1.trans hin3
  have hs4_nbl : s4.workPos nT = 0 ∧ s4.work nT = fun _ ↦ none :=
    ⟨(hm4.2 nT hne_n_pos).2.trans ((hoth3 nT hne_n_pos).2.trans hnbl2.1),
     (hm4.2 nT hne_n_pos).1.trans ((hoth3 nT hne_n_pos).1.trans hnbl2.2)⟩
  rcases exec_lift_scanInputToCount nT (max_le hb1 hclog_le) hsp4 hs4_in hs4_nbl.1 hs4_nbl.2
      (r := r3) with ⟨s5, st5, he5, hin5, hn5, hoth5, hsp5⟩
  have hs5_pos : HasSimBinAt s5 posT [] :=
    ⟨(hoth5 posT hne_n_pos.symm).2.trans hpos4.1, (hoth5 posT hne_n_pos.symm).1.trans hpos4.2⟩
  have hnb_le : (natToBits input.length).length ≤ bound := by
    rw [length_natToBits]; exact hclog_le
  rcases exec_lift_copyBin nT posT hne_n_pos (max_le hb1 hnb_le) hsp5 hn5 hs5_pos (r := r3) with
    ⟨s6, st6, he6, hn6, hpos6, hm6, hsp6⟩
  have hs6_in : s6.inPos = bitsVal (natToBits input.length) := by
    rw [bitsVal_natToBits]; exact hm6.1.trans hin5
  rcases exec_rewindInPos posT (max_le hb1 hnb_le) hsp6 hpos6 hs6_in (r := r3) with
    ⟨r7, s7, st7, he7, hin7, ⟨v7, hpos7, hlen7⟩, hoth7, hsp7⟩
  rcases exec_lift_clearBin posT (max_le hb1 (hlen7.le.trans hnb_le)) hsp7 hpos7 (r := r7) with
    ⟨s8, st8, he8, hpos8, hm8, hsp8⟩
  rcases exec_eraseEmptySimBin posT hsp8 hpos8 (r := r7) with
    ⟨s9, he9, hpos9_p, hpos9_w, hm9, hsp9⟩
  have hs9_in : s9.inPos = 0 := hm9.1.trans (hm8.1.trans hin7)
  have hs9_sT : HasSimBinAt s9 sT (natToBits (S input.length)) := by
    have h1 := hm9.2 sT hne_s_pos
    have h2 := hm8.2 sT hne_s_pos
    have h3 := hoth7 sT hne_s_pos
    have h4 := hm6.2 sT hne_s_n hne_s_pos
    have h5 := hoth5 sT hne_s_n
    have h6 := hm4.2 sT hne_s_pos
    have h7 := hoth3 sT hne_s_pos
    exact ⟨h1.2.trans (h2.2.trans (h3.2.trans (h4.2.trans (h5.2.trans (h6.2.trans
        (h7.2.trans hs2_sT.1)))))),
      h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans (h6.1.trans
        (h7.1.trans hs2_sT.2))))))⟩
  have hs9_nT : HasSimBinAt s9 nT (natToBits input.length) :=
    ⟨(hm9.2 nT hne_n_pos).2.trans
        ((hm8.2 nT hne_n_pos).2.trans ((hoth7 nT hne_n_pos).2.trans hn6.1)),
     (hm9.2 nT hne_n_pos).1.trans
        ((hm8.2 nT hne_n_pos).1.trans ((hoth7 nT hne_n_pos).1.trans hn6.2))⟩
  have hs9_bl : ∀ j : Fin (kS + 2 + extra), kS + 1 ≤ j.1 →
      s9.workPos j = 0 ∧ s9.work j = fun _ ↦ none := fun j hj ↦ by
    by_cases hjp : j = posT
    · subst hjp; exact ⟨hpos9_p, hpos9_w⟩
    · have hj2 : kS + 2 ≤ j.1 := by
        have : j.1 ≠ kS + 1 := fun h ↦ hjp (Fin.ext h)
        omega
      have hjn := hne_j_n j hj
      have h1 := hm9.2 j hjp
      have h2 := hm8.2 j hjp
      have h3 := hoth7 j hjp
      have h4 := hm6.2 j hjn hjp
      have h5 := hoth5 j hjn
      have h6 := hm4.2 j hjp
      have h7 := hoth3 j hjp
      exact ⟨h1.2.trans (h2.2.trans (h3.2.trans (h4.2.trans (h5.2.trans (h6.2.trans
          (h7.2.trans (hbl2 j hj2).1)))))),
        h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans (h6.1.trans
          (h7.1.trans (hbl2 j hj2).2))))))⟩
  have he_full :=
    (exec_liftCfgReg (q := M_S.q₀) he1).seq
      (he2.seq
        ((exec_liftCfgReg (q := c_end.q) he3).seq
          ((exec_liftCfgReg (q := c_end.q) he4).seq
            ((exec_liftCfgReg (q := c_end.q) he5).seq
              ((exec_liftCfgReg (q := c_end.q) he6).seq
                ((exec_liftCfgReg (q := c_end.q) he7).seq
                  ((exec_liftCfgReg (q := c_end.q) he8).seq
                    (exec_liftCfgReg (q := c_end.q) he9))))))))
  exact ⟨r7, s9, _, by unfold setupSpaceAndLen; exact he_full, hs9_in, hs9_sT, hs9_nT, hs9_bl, hsp9⟩

/-! ### Section 3: Non-Vacuity Witness -/

private def toyAcceptSpaceTM : SpaceTM Bool where
  Q := Fin 3
  qFin := inferInstance
  qDec := inferInstance
  W := Unit
  wFin := inferInstance
  wDec := inferInstance
  q₀ := 0
  accept := {1}
  reject := {2}
  disjoint_accept_reject := by
    rw [Set.disjoint_singleton]
    decide
  transSet q _ _ := {t | q = 0 ∧ t.1 = 1 ∧ t.2.1 = some () ∧ t.2.2.1 = .stay ∧ t.2.2.2 = .stay}

private theorem witness_configTapeEncoding_pipeline :
    let M := toyAcceptSpaceTM
    let input : List Bool := [true]
    let s : ℕ := 2
    M.AcceptsInSpace s input ∧
    (∃ v : Fin ((cfgBase M) ^ (2 * s + 1)),
      IsAcceptCfgIdx M input s v ∧ (wordDigraph M input s).Reaches (initCfgIdx M input s) v) ∧
    (cfgBase M) ^ (2 * s + 1) ≤ 2 ^ (cfgDepthConst M * s) := by
  intro M input s
  have hlog : Nat.clog 2 (input.length + 2) ≤ s := by decide
  have hacc : M.AcceptsInSpace s input := by
    rw [SpaceTM.acceptsInSpace_iff]
    refine ⟨{ q := (1 : Fin 3), inPos := 0, inPos_le := Nat.zero_le _,
              work := Function.update (fun _ ↦ none) 0 (some ()), workPos := 0 }, ?_, rfl⟩
    refine Relation.ReflTransGen.single ?_
    rw [SpaceTM.stepWithinSpace_iff, SpaceTM.step_iff]
    refine ⟨SpaceTM.usesSpaceAtMost_initCfg M s input, ?_, ?_, ?_,
      some (), .stay, .stay,
      Set.mem_ofPred_eq.mpr ⟨by rw [SpaceTM.initCfg_q]; rfl, rfl, rfl, rfl, rfl⟩,
      by rw [SpaceTM.initCfg_inPos, HeadMove.moveNat_stay],
      by rw [SpaceTM.initCfg_workPos, HeadMove.toInt_stay, add_zero],
      by rw [SpaceTM.initCfg_work, SpaceTM.initCfg_workPos]⟩
    · rw [SpaceTM.usesSpaceAtMost_iff]
      refine ⟨by simp, fun z hz ↦ ?_⟩
      have hne : z ≠ 0 := by rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      simp [Function.update_of_ne hne]
    · rw [SpaceTM.initCfg_q]; change (0 : Fin 3) ∉ ({1} : Set (Fin 3)); simp
    · rw [SpaceTM.initCfg_q]; change (0 : Fin 3) ∉ ({2} : Set (Fin 3)); simp
  exact ⟨hacc, (acceptsInSpace_iff_wordDigraph_reaches M input s hlog).mp hacc,
    card_wordDigraph_le_two_pow M (by omega)⟩

end PaperLib.Computability.SchaeferHolantKernel
