module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConstructibleBounds

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.SpaceCompression
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.TapeNormalization
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalClockContract
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalCodeScanner
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalSimulation
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.UniversalStepMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Space Hierarchy Theorem

Formalization under standard Lean axioms of the Stearns–Hartmanis–Lewis deterministic Space
Hierarchy Theorem separating `InWorkDSPACE id s` from `InWorkDSPACE id S` whenever `S` is
space-constructible with `Nat.clog 2 (n + 2) ≤ S n` and `s(n) = o(S(n))`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.spaceHierarchy_diagonalSeparation`: deterministic
  multi-tape/work-space diagonal separation theorem.
- `PaperLib.Computability.SchaeferHolantKernel.spaceHierarchy_linear_lt_quadratic`: linear space
  `n + 2` is strictly contained in quadratic space `(n + 2) ^ 2`.

## References

- R. E. Stearns, J. Hartmanis, and P. M. Lewis, *Hierarchies of memory limited computations*,
  IEEE Conf. Record Switching Circuit Theory and Logical Design (1965), 179–190,
  doi:10.1109/FOCS.1965.11.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Register Lifting and Input-Position Tracking Wrapper -/

private lemma finNe {m a b : ℕ} {ha : a < m} {hb : b < m} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)

private def liftReg {σ₁ σ₂ : Type} {m : ℕ} {αΓ Γ : Type} :
    RegProg σ₁ m αΓ Γ → RegProg (σ₁ × σ₂) m αΓ Γ
  | .skip => .skip
  | .act f => .act fun rq a w ↦ let res := f rq.1 a w; ((res.1, rq.2), res.2)
  | .seq p₁ p₂ => .seq (liftReg p₁) (liftReg p₂)
  | .ite c p₁ p₂ => .ite (fun rq a w ↦ c rq.1 a w) (liftReg p₁) (liftReg p₂)
  | .whileLoop c b => .whileLoop (fun rq a w ↦ c rq.1 a w) (liftReg b)

private def liftLoc {σ₁ σ₂ : Type} {m : ℕ} {αΓ Γ : Type} :
    (p : RegProg σ₁ m αΓ Γ) → p.Loc → (liftReg (σ₂ := σ₂) p).Loc
  | .skip, loc => loc
  | .act _, loc => loc
  | .seq p₁ _, .inl l => .inl (liftLoc p₁ l)
  | .seq _ p₂, .inr l => .inr (liftLoc p₂ l)
  | .ite _ _ _, .inl u => .inl u
  | .ite _ p₁ _, .inr (.inl l) => .inr (.inl (liftLoc p₁ l))
  | .ite _ _ p₂, .inr (.inr l) => .inr (.inr (liftLoc p₂ l))
  | .whileLoop _ _, .inl u => .inl u
  | .whileLoop _ b, .inr l => .inr (liftLoc b l)

private lemma liftReg_entry {σ₁ σ₂ : Type} {m : ℕ} {αΓ Γ : Type} (p : RegProg σ₁ m αΓ Γ) :
    (liftReg (σ₂ := σ₂) p).entry = p.entry.map (liftLoc p) := by
  induction p with
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [liftReg, RegProg.entry_seq, ih₁, ih₂]
    cases p₁.entry with | none => cases p₂.entry <;> rfl | some _ => rfl
  | _ => rfl

private lemma liftReg_stepLoc {σ₁ σ₂ : Type} {m : ℕ} {αΓ Γ : Type} (p : RegProg σ₁ m αΓ Γ)
    (loc : p.Loc) (r : σ₁) (q : σ₂) (a : Option αΓ) (w : Fin m → Option Γ) :
    (liftReg (σ₂ := σ₂) p).stepLoc (liftLoc p loc) (r, q) a w =
      let res := p.stepLoc loc r a w; (res.1.map (liftLoc p), (res.2.1, q), res.2.2) := by
  induction p generalizing r with
  | skip => cases loc
  | act _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    cases loc with
    | inl l₁ =>
      simp only [liftReg, liftLoc, RegProg.stepLoc_seq_inl, ih₁, liftReg_entry]
      cases (p₁.stepLoc l₁ r a w).1 with | none => cases p₂.entry <;> rfl | some _ => rfl
    | inr l₂ =>
      simp only [liftReg, liftLoc, RegProg.stepLoc_seq_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | ite c p₁ p₂ ih₁ ih₂ =>
    rcases loc with u | (l₁ | l₂)
    · cases u; simp only [liftReg, liftLoc, RegProg.stepLoc_ite_inl, liftReg_entry]
      cases c r a w <;> [cases p₂.entry <;> rfl; cases p₁.entry <;> rfl]
    · simp only [liftReg, liftLoc, RegProg.stepLoc_ite_inr_inl, ih₁]
      cases (p₁.stepLoc l₁ r a w).1 <;> rfl
    · simp only [liftReg, liftLoc, RegProg.stepLoc_ite_inr_inr, ih₂]
      cases (p₂.stepLoc l₂ r a w).1 <;> rfl
  | whileLoop c b ih =>
    rcases loc with u | l
    · cases u; simp only [liftReg, liftLoc, RegProg.stepLoc_whileLoop_inl, liftReg_entry]
      cases c r a w <;> [rfl; cases b.entry <;> rfl]
    · simp only [liftReg, liftLoc, RegProg.stepLoc_whileLoop_inr, ih]
      cases (b.stepLoc l r a w).1 <;> rfl

private lemma exec_liftReg {σ₁ σ₂ : Type} {m : ℕ} {αΓ Γ : Type} {p : RegProg σ₁ m αΓ Γ}
    {input : List αΓ} {r₁ r₂ : σ₁} {q : σ₂} {s₁ s₂ : TapeState m αΓ Γ input} {steps bound : ℕ}
    (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound) :
    (liftReg (σ₂ := σ₂) p).Exec input ((r₁, q), s₁) ((r₂, q), s₂) steps bound := by
  rw [RegProg.exec_def] at he ⊢; rw [liftReg_entry]
  refine Relation.ReachesExact.map (R' := (liftReg (σ₂ := σ₂) p).StepWithin input bound)
    (fun st ↦ (st.1.map (liftLoc p), (st.2.1, q), st.2.2)) (fun ⟨l₁, r, s⟩ ⟨l₂, r', s'⟩ h ↦ ?_) he
  rcases h with ⟨h1, h2, loc, hloc, hst⟩
  refine ⟨h1, h2, liftLoc p loc, by dsimp only at hloc ⊢; rw [hloc]; rfl, ?_⟩
  dsimp only at hst ⊢
  rcases Prod.mk.inj hst with ⟨rfl, hst2⟩; rcases Prod.mk.inj hst2 with ⟨rfl, rfl⟩
  simp only [liftReg_stepLoc]

private noncomputable def detTrans {k : ℕ} (M : MultiTapeTM k Bool SimSym) :
    M.Q → Option Bool → (Fin k → Option SimSym) →
      M.Q × (Fin k → Option SimSym) × HeadMove × (Fin k → HeadMove) := fun q a w ↦ by
  classical
  exact if h : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW then
      let h1 := h.choose_spec; let h2 := h1.choose_spec
      (h.choose, h1.choose, h2.choose, h2.choose_spec.choose)
    else (q, w, .stay, fun _ ↦ .stay)

private lemma detTrans_eq {k : ℕ} {M : MultiTapeTM k Bool SimSym} (hdet : M.IsDeterministic)
    {q : M.Q} {a : Option Bool} {w : Fin k → Option SimSym}
    {q' : M.Q} {w' : Fin k → Option SimSym} {dIn : HeadMove} {dW : Fin k → HeadMove}
    (htr : M.trans q a w q' w' dIn dW) : detTrans M q a w = (q', w', dIn, dW) := by
  classical
  have hex : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW := ⟨q', w', dIn, dW, htr⟩
  simp only [detTrans, hex, ↓reduceDIte]
  rcases hdet _ _ _ _ _ _ _ _ _ _ _ hex.choose_spec.choose_spec.choose_spec.choose_spec htr with
    ⟨rfl, rfl, rfl, rfl⟩; rfl

private noncomputable def trackStepAct {k : ℕ} (M : MultiTapeTM k Bool SimSym) :
    RegTapeAction (SimReg × M.Q) (k + 6) Bool SimSym := fun rq a w ↦
  let res := detTrans M rq.2 a (fun i : Fin k ↦ w ⟨i.1, by omega⟩)
  let r' := { rq.1 with ok := decide (res.2.2.1 = .right ∧ a.isSome),
                        carry := decide (res.2.2.1 = .left) }
  ((r', res.1), fun j ↦ if hj : j.1 < k then res.2.1 ⟨j.1, hj⟩ else w j,
    res.2.2.1, fun j ↦ if hj : j.1 < k then res.2.2.2 ⟨j.1, hj⟩ else .stay)

private noncomputable def trackPosUpdate {k : ℕ} (M : MultiTapeTM k Bool SimSym) :
    RegProg (SimReg × M.Q) (k + 6) Bool SimSym :=
  .ite (fun rq _ _ ↦ rq.1.ok) (liftReg (incBin ⟨k, by omega⟩))
    (.ite (fun rq _ _ ↦ rq.1.carry) (liftReg (decOrZeroBin ⟨k, by omega⟩)) .skip)

private noncomputable def trackInPosLoop {k : ℕ} (M : MultiTapeTM k Bool SimSym) :
    RegProg (SimReg × M.Q) (k + 6) Bool SimSym := by
  classical
  exact .whileLoop (fun rq _ _ ↦ decide (rq.2 ∉ M.accept ∧ rq.2 ∉ M.reject))
    (.seq (.act (trackStepAct M)) (trackPosUpdate M))

private noncomputable def trackInPosProg {k : ℕ} (M : MultiTapeTM k Bool SimSym) :
    RegProg (SimReg × M.Q) (k + 6) Bool SimSym :=
  .seq (liftReg (initSepBin ⟨k, by omega⟩)) (trackInPosLoop M)

private lemma reflTransGen_exists_reachesExact {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ∃ t : ℕ, Relation.ReachesExact R t x y := by
  induction h with
  | refl => exact ⟨0, (Relation.reachesExact_zero _ _ _).mpr rfl⟩
  | tail _ hab ih => rcases ih with ⟨t, ht⟩; exact ⟨t + 1, ht.tail hab⟩

private lemma encodeBits_none_of_gt {v : List Bool} {bound : ℕ} (hb1 : 1 ≤ bound)
    (hv : v.length ≤ bound) (z : ℤ) (hz : (bound : ℤ) < |z|) : encodeBits v z = none := by
  rw [encodeBits_def]
  have h1 : z ≠ -1 := by rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h2 : ¬ (0 ≤ z ∧ z < (v.length : ℤ)) := by
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  simp [h1, h2]

private lemma exec_trackInPosProg {k : ℕ} {M : MultiTapeTM k Bool SimSym}
    (hdet : M.IsDeterministic) {input : List Bool} {S₀ bound : ℕ} (hb1 : 1 ≤ bound)
    (hS0 : S₀ ≤ bound) (hlog : Nat.clog 2 (input.length + 1) ≤ bound) {c_end : M.Cfg input}
    (hreach : Relation.ReflTransGen (M.StepWithinSpace input S₀) (M.initCfg input) c_end)
    (hEnd : c_end.q ∈ M.accept) :
    ∃ r_end s_end v steps, (trackInPosProg M).Exec input
        ((SimReg.init, M.q₀), ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
        ((r_end, c_end.q), s_end) steps bound ∧ s_end.UsesSpace bound ∧ s_end.inPos = c_end.inPos ∧
      (∀ i : Fin k, s_end.work ⟨i.1, by omega⟩ = c_end.work i ∧
        s_end.workPos ⟨i.1, by omega⟩ = c_end.workPos i) ∧ HasBinAt s_end ⟨k, by omega⟩ v ∧
      bitsVal v = c_end.inPos ∧ v.length ≤ Nat.clog 2 (input.length + 1) ∧
      ∀ j : Fin (k + 6), k + 1 ≤ j.1 → s_end.workPos j = 0 ∧ s_end.work j = fun _ ↦ none := by
  classical
  let posT : Fin (k + 6) := ⟨k, by omega⟩
  rcases exec_initSepBin posT hb1 (s := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
      (fun _ ↦ ⟨by simp, fun _ _ ↦ rfl⟩) rfl rfl (r := SimReg.init) with
    ⟨s1, he1, hpos1, hmod1, hsp1⟩
  have hne_i : ∀ i : Fin k, (⟨i.1, by omega⟩ : Fin (k + 6)) ≠ posT := fun i ↦ finNe (by omega)
  have hne_j : ∀ j : Fin (k + 6), k + 1 ≤ j.1 → j ≠ posT := fun j hj h ↦ by
    have := congrArg Fin.val h; simp [posT] at this; omega
  let Inv (c : M.Cfg input) (s : TapeState (k + 6) Bool SimSym input) (v : List Bool) : Prop :=
    s.UsesSpace bound ∧ s.inPos = c.inPos ∧
    (∀ i : Fin k, s.work ⟨i.1, by omega⟩ = c.work i ∧ s.workPos ⟨i.1, by omega⟩ = c.workPos i) ∧
    HasBinAt s posT v ∧ bitsVal v = c.inPos ∧ v.length ≤ Nat.clog 2 (input.length + 1) ∧
    ∀ j : Fin (k + 6), k + 1 ≤ j.1 → s.workPos j = 0 ∧ s.work j = fun _ ↦ none
  have hsim : ∀ (d : ℕ) (c : M.Cfg input) r s v,
      Relation.ReachesExact (M.StepWithinSpace input S₀) d c c_end → Inv c s v →
      ∃ r' s' v' steps, (trackInPosLoop M).Exec input ((r, c.q), s) ((r', c_end.q), s')
        steps bound ∧ Inv c_end s' v' := by
    intro d; induction d with
    | zero =>
      intro c r s v hre hI; obtain rfl := (Relation.reachesExact_zero _ _ _).mp hre
      exact ⟨r, s, v, 1, RegProg.Exec.while_false hI.1 (by simp [hEnd]), hI⟩
    | succ d ih =>
      intro c r s v hre ⟨hsp, hin, hw, hpos, hval, hlen, hbl⟩
      rcases (Relation.reachesExact_succ _ _ _ _).mp hre with
        ⟨c1, ⟨hcS, hc1S, hna, hnr, w', dIn, dW, htr, hin1, hpos1, hw1⟩, hre1⟩
      have hdet_eq := detTrans_eq hdet htr
      have hread_eq : (fun i : Fin k ↦ s.work ⟨i.1, by omega⟩ (s.workPos ⟨i.1, by omega⟩)) =
          fun i : Fin k ↦ c.work i (c.workPos i) := by funext i; rw [(hw i).1, (hw i).2]
      let r1 : SimReg := { r with ok := decide (dIn = .right ∧ (input[c.inPos]?).isSome),
                                  carry := decide (dIn = .left) }
      let s1 := s.apply ((trackStepAct M).toTapeAction (r, c.q))
      have hact_rw : trackStepAct M (r, c.q) input[s.inPos]? (fun i ↦ s.work i (s.workPos i)) =
          ((r1, c1.q), fun j ↦ if hj : j.1 < k then w' ⟨j.1, hj⟩ else s.work j (s.workPos j), dIn,
            fun j ↦ if hj : j.1 < k then dW ⟨j.1, hj⟩ else .stay) := by
        dsimp only [trackStepAct]; rw [hin, hread_eq, hdet_eq]
      have hs1_in : s1.inPos = c1.inPos := by
        simp only [s1, TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, hact_rw]
        rw [hin, hin1]
      have hs1_lt : ∀ i : Fin k, s1.work ⟨i.1, by omega⟩ = c1.work i ∧
          s1.workPos ⟨i.1, by omega⟩ = c1.workPos i := fun i ↦
        ⟨by simp [s1, RegTapeAction.toTapeAction_apply, hact_rw, i.isLt, (hw i).1, (hw i).2, hw1 i],
         by simp [s1, RegTapeAction.toTapeAction_apply, hact_rw, i.isLt, (hw i).2, hpos1 i]⟩
      have hs1_ge : ∀ j : Fin (k + 6), k ≤ j.1 →
          s1.work j = s.work j ∧ s1.workPos j = s.workPos j := fun j hj ↦
        have hnot : ¬ j.1 < k := by omega
        ⟨by simp [s1, RegTapeAction.toTapeAction_apply, hact_rw, hnot, Function.update_eq_self],
         by simp [s1, RegTapeAction.toTapeAction_apply, hact_rw, hnot]⟩
      have hs1_sp : s1.UsesSpace bound := fun j ↦ by
        by_cases hj : j.1 < k
        · rw [(hs1_lt ⟨j.1, hj⟩).1, (hs1_lt ⟨j.1, hj⟩).2]; exact hc1S.mono hS0 ⟨j.1, hj⟩
        · rw [(hs1_ge j (by omega)).1, (hs1_ge j (by omega)).2]; exact hsp j
      have hact0 : (RegProg.act (trackStepAct M)).Exec input ((r, c.q), s)
          ((r1, c1.q), s1) 1 bound := by
        simpa [hact_rw] using RegProg.Exec.act (f := trackStepAct M) (r := (r, c.q)) hsp hs1_sp
      have hpos1_at : HasBinAt s1 posT v :=
        ⟨(hs1_ge posT (by simp [posT])).2.trans hpos.1,
          (hs1_ge posT (by simp [posT])).1.trans hpos.2⟩
      have hbl1 : ∀ j : Fin (k + 6), k + 1 ≤ j.1 →
          s1.workPos j = 0 ∧ s1.work j = fun _ ↦ none := fun j hj ↦
        ⟨(hs1_ge j (by omega)).2.trans (hbl j hj).1, (hs1_ge j (by omega)).1.trans (hbl j hj).2⟩
      have hkeep : ∀ {s2 : TapeState (k + 6) Bool SimSym input} {v2 : List Bool},
          OnlyModifies posT s1 s2 → s2.UsesSpace bound → HasBinAt s2 posT v2 →
          bitsVal v2 = c1.inPos → v2.length ≤ Nat.clog 2 (input.length + 1) → Inv c1 s2 v2 :=
        fun hm hsp2 hpos2 hval2 hlen2 ↦ ⟨hsp2, hm.1.trans hs1_in,
          fun i ↦ ⟨(hm.2 _ (hne_i i)).1.trans (hs1_lt i).1,
            (hm.2 _ (hne_i i)).2.trans (hs1_lt i).2⟩,
          hpos2, hval2, hlen2, fun j hj ↦ ⟨(hm.2 j (hne_j j hj)).2.trans (hbl1 j hj).1,
            (hm.2 j (hne_j j hj)).1.trans (hbl1 j hj).2⟩⟩
      have hbranch : ∃ r2 s2 v2 st2,
          (trackPosUpdate M).Exec input ((r1, c1.q), s1) ((r2, c1.q), s2) st2 bound ∧
          Inv c1 s2 v2 := by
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
          rcases exec_incBin posT (max_le hb1 (le_trans hinc_len hlog)) hs1_sp hpos1_at (r := r1)
            with ⟨s2, st2, he2, _, _, hpos2, hmod2, hsp2⟩
          exact ⟨r1, s2, incBits v, st2 + 1,
            RegProg.Exec.ite_true hs1_sp (by simp [r1, hinc]) (exec_liftReg he2),
            hkeep hmod2 hsp2 hpos2
              (by rw [bitsVal_incBits, hval, hin1, hinc.1, HeadMove.moveNat_right]; omega) hinc_len⟩
        · have hok : r1.ok = false := by simp only [r1, decide_eq_false_iff_not]; exact hinc
          by_cases hdec : dIn = .left
          · rcases exec_decOrZeroBin posT (max_le hb1 (le_trans hlen hlog)) hs1_sp hpos1_at
                (r := r1) with ⟨s2, st2, he2, _, _, hpos2, hmod2, hsp2⟩
            exact ⟨_, s2, if 0 < bitsVal v then decBits v else v, st2 + 1 + 1,
              RegProg.Exec.ite_false hs1_sp hok
                (RegProg.Exec.ite_true hs1_sp (by simp [r1, hdec]) (exec_liftReg he2)),
              hkeep hmod2 hsp2 hpos2
                (by rw [hin1, hdec, HeadMove.moveNat_left]; split_ifs with hp
                    · rw [bitsVal_decBits hp, hval]
                    · omega)
                (by split_ifs; · rw [length_decBits]; exact hlen
                    · exact hlen)⟩
          · have hc1_in : c1.inPos = c.inPos := by
              cases dIn with
              | left => exact absurd rfl hdec | stay => rw [hin1, HeadMove.moveNat_stay]
              | right =>
                have hnone : input[c.inPos]? = none := by
                  cases hopt : input[c.inPos]? with
                  | none => rfl | some _ => exfalso; exact hinc ⟨rfl, by rw [hopt]; rfl⟩
                rw [hin1, HeadMove.moveNat_right,
                  le_antisymm c.inPos_le (List.getElem?_eq_none_iff.mp hnone)]; omega
            exact ⟨r1, s1, v, _, RegProg.Exec.ite_false hs1_sp hok
                (RegProg.Exec.ite_false hs1_sp (by simp [r1, hdec]) RegProg.Exec.skip),
              hs1_sp, hs1_in, hs1_lt, hpos1_at, hval.trans hc1_in.symm, hlen, hbl1⟩
      rcases hbranch with ⟨r2, s2, v2, _, he2, hI2⟩
      rcases ih c1 r2 s2 v2 hre1 hI2 with ⟨r', s', v', _, htail, hI'⟩
      exact ⟨r', s', v', _, RegProg.Exec.while_true hsp
        (by simp only [decide_eq_true_eq]; exact ⟨hna, hnr⟩) (hact0.seq he2) htail, hI'⟩
  rcases reflTransGen_exists_reachesExact hreach with ⟨d, hre⟩
  rcases hsim d (M.initCfg input) SimReg.init s1 [] hre
      ⟨hsp1, hmod1.1, fun i ↦ ⟨(hmod1.2 _ (hne_i i)).1, (hmod1.2 _ (hne_i i)).2⟩, hpos1, rfl,
        Nat.zero_le _, fun j hj ↦ ⟨(hmod1.2 j (hne_j j hj)).2, (hmod1.2 j (hne_j j hj)).1⟩⟩ with
    ⟨r', s', v', _, hloop, hI'⟩
  exact ⟨r', s', v', _, (exec_liftReg (q := M.q₀) he1).seq hloop, hI'⟩

/-! ### Section 2: Phase-2 Setup Subroutines -/

private lemma natToBits_length_le {L : ℕ} (_ : 1 ≤ L) : (natToBits L).length ≤ L := by
  rw [length_natToBits]
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt Nat.lt_two_pow_self)

private lemma encodeBits_inj {u v : List Bool} (h : encodeBits u = encodeBits v) : u = v := by
  have hlen : u.length = v.length := by
    by_contra hl; cases lt_or_gt_of_ne hl with
    | inl hlt =>
      have hu := congrFun h (u.length : ℤ); rw [encodeBits_ge_len le_rfl, encodeBits_nat hlt] at hu
      cases hu
    | inr hgt =>
      have hv := congrFun h (v.length : ℤ); rw [encodeBits_nat hgt, encodeBits_ge_len le_rfl] at hv
      cases hv
  apply List.ext_getElem hlen; intro idx hi _
  have := congrFun h (idx : ℤ); rw [encodeBits_nat hi, encodeBits_nat (by omega)] at this
  simpa [List.getD_eq_getElem?_getD, hi, show idx < v.length by omega] using
    (by simpa using this : u.getD idx false = v.getD idx false)

private lemma encodeFencedBits_inj_of_len {u v : List Bool}
    (hlen : u.length = v.length) (h : encodeFencedBits u = encodeFencedBits v) : u = v := by
  apply List.ext_getElem hlen; intro idx hi _
  have := congrFun h (idx : ℤ)
  rw [encodeFencedBits_nat hi, encodeFencedBits_nat (by omega)] at this
  simpa [List.getD_eq_getElem?_getD, hi, show idx < v.length by omega] using
    (by simpa using this : u.getD idx false = v.getD idx false)

private lemma encodeBits_update_append (v : List Bool) (b : Bool) :
    Function.update (encodeBits v) (v.length : ℤ) (some (.bit b)) = encodeBits (v ++ [b]) := by
  funext z; rw [encodeBits_def]
  by_cases hz : z = (v.length : ℤ)
  · subst hz; simp [Function.update, show (v.length : ℤ) ≠ -1 by omega,
      show 0 ≤ (v.length : ℤ) ∧ (v.length : ℤ) < ((v.length + 1 : ℕ) : ℤ) by omega,
      List.getD_eq_getElem?_getD]
  · rw [Function.update_of_ne hz, encodeBits_def]
    by_cases h1 : z = -1
    · simp [h1]
    · simp only [h1, ↓reduceIte, List.length_append, List.length_singleton]
      by_cases h2 : 0 ≤ z ∧ z < (v.length : ℤ)
      · simp only [h2, show 0 ≤ z ∧ z < ((v.length + 1 : ℕ) : ℤ) by omega,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : z.toNat < v.length)]
      · simp only [h2, show ¬ (0 ≤ z ∧ z < ((v.length + 1 : ℕ) : ℤ)) by omega, ↓reduceIte]

private lemma bitsVal_replicate_false : ∀ n : ℕ, bitsVal (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, bitsVal_cons, bitsVal_replicate_false n]

private lemma exec_actOne_state {m : ℕ} (i : Fin m)
    (g : SimReg → Option SimSym → SimReg × Option SimSym × HeadMove)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound : ℕ}
    (hs : s.UsesSpace bound)
    (hpos : |s.workPos i + (g r (s.work i (s.workPos i))).2.2.toInt| ≤ (bound : ℤ))
    (hw : (g r (s.work i (s.workPos i))).2.1 = none ∨ |s.workPos i| ≤ (bound : ℤ)) :
    let res := g r (s.work i (s.workPos i))
    ∃ s' : TapeState m Bool SimSym input,
      (RegProg.actOne i g).Exec input (r, s) (res.1, s') 1 bound ∧ s'.inPos = s.inPos ∧
      s'.work i = Function.update (s.work i) (s.workPos i) res.2.1 ∧
      s'.workPos i = s.workPos i + res.2.2.toInt ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have h := RegProg.Exec.actOne i g (r := r) hs hpos hw
  exact ⟨_, h.1, rfl, Function.update_self .., Function.update_self .., h.2.2, h.2.1⟩

private lemma exec_act_regOnly {m : ℕ} {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound : ℕ} (hs : s.UsesSpace bound) (f : SimReg → SimReg) :
    (RegProg.act (fun r _ w ↦ (f r, w, .stay, fun _ ↦ .stay))).Exec input (r, s) (f r, s) 1 bound
    := by
  have heq : s.apply
      (RegTapeAction.toTapeAction (fun r _ w ↦ (f r, w, .stay, fun _ ↦ .stay)) r) = s := by
    cases s with | mk ip hle wk wp =>
    simp only [TapeState.apply_def, RegTapeAction.toTapeAction_apply,
      HeadMove.moveNat_stay, HeadMove.toInt_stay, add_zero, Function.update_eq_self]
  simpa [heq] using RegProg.Exec.act (f := fun r _ w ↦ (f r, w, .stay, fun _ ↦ .stay)) (r := r)
    hs (heq.symm ▸ hs)

private lemma exec_stepInPosLeft {m : ℕ} {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound : ℕ} (hs : s.UsesSpace bound) :
    ∃ s' : TapeState m Bool SimSym input,
      (RegProg.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)).Exec input (r, s) (r, s') 1 bound ∧
      s'.inPos = s.inPos - 1 ∧ (∀ j, s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  let f : RegTapeAction SimReg m Bool SimSym := fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)
  let s' := s.apply (f.toTapeAction r)
  have hwk : ∀ j, s'.work j = s.work j ∧ s'.workPos j = s.workPos j := fun j ↦
    ⟨by funext z; simp [s', f, Function.update_eq_self], by simp [s', f]⟩
  have hsp : s'.UsesSpace bound := fun j ↦ by rw [(hwk j).1, (hwk j).2]; exact hs j
  exact ⟨s', RegProg.Exec.act hs hsp, by simp [s', f, HeadMove.moveNat_left], hwk, hsp⟩

private lemma exec_repeatCount {m : ℕ} (cnt : Fin m) (body : RegProg SimReg m Bool SimSym)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound : ℕ}
    {v₀ : List Bool} (Cstep : ℕ) (Inv : ℕ → TapeState m Bool SimSym input → Prop)
    (hb : max 1 v₀.length ≤ bound) (hSpace : ∀ t st, Inv t st → st.UsesSpace bound)
    (hInv_ext : ∀ t (st st' : TapeState m Bool SimSym input), Inv t st → st'.inPos = st.inPos →
      (∀ j, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.UsesSpace bound → Inv t st')
    (hbody : ∀ t < bitsVal v₀, ∀ (r0 : SimReg) (st : TapeState m Bool SimSym input), Inv t st →
      ∃ r1 st1 steps, body.Exec input (r0, st) (r1, st1) steps bound ∧ Inv (t + 1) st1 ∧
        st1.work cnt = st.work cnt ∧ st1.workPos cnt = st.workPos cnt ∧ steps ≤ Cstep)
    (hInv0 : Inv 0 s) (hv0 : HasBinAt s cnt v₀) :
    ∃ r_end s_end v_end steps, (countDownLoop cnt body).Exec input (r, s) (r_end, s_end) steps bound
      ∧ Inv (bitsVal v₀) s_end ∧ HasBinAt s_end cnt v_end ∧ v_end.length = v₀.length ∧
      steps ≤ (Cstep + 12) * bitsVal v₀ + 8 * v₀.length + 25 := by
  let N := bitsVal v₀
  let InvL : TapeState m Bool SimSym input → Prop := fun st ↦
    ∃ v, HasBinAt st cnt v ∧ bitsVal v < N ∧ Inv (N - 1 - bitsVal v) st
  let InvD : TapeState m Bool SimSym input → Prop := fun st ↦
    ∃ v, HasBinAt st cnt v ∧ bitsVal v ≤ N ∧ Inv (N - bitsVal v) st
  rcases exec_countDownLoop cnt body InvL InvD (fun _ ↦ 0) Cstep hb
      (fun _ ⟨_, _, _, h⟩ ↦ hSpace _ _ h) (fun _ ⟨_, _, _, h⟩ ↦ hSpace _ _ h)
      (fun st st' v ⟨v', hv', hle, hI⟩ hbv hpos hbv' hmod hin hsp' ↦ by
        obtain rfl : v' = v := encodeBits_inj (hv'.2.symm.trans hbv.2)
        refine ⟨rfl, decBits v', hbv', by rw [bitsVal_decBits hpos]; omega, ?_⟩
        rw [bitsVal_decBits hpos, show N - 1 - (bitsVal v' - 1) = N - bitsVal v' by omega]
        exact hInv_ext _ st st' hI hin hmod hsp')
      (fun st st' v ⟨v', hv', hle, hI⟩ hbv _ hbv' hmod hin hsp' ↦ by
        obtain rfl : v' = v := encodeBits_inj (hv'.2.symm.trans hbv.2)
        exact ⟨rfl, v', hbv', hle, hInv_ext _ st st' hI hin hmod hsp'⟩)
      (fun r0 st v ⟨v', hv', hlt, hI⟩ hbv _ ↦ by
        obtain rfl : v' = v := encodeBits_inj (hv'.2.symm.trans hbv.2)
        rcases hbody (N - 1 - bitsVal v') (by omega) r0 st hI with
          ⟨r1, st1, steps, he, hI1, hw, hp, hst⟩
        exact ⟨r1, st1, steps, he, ⟨v', ⟨hp.trans hv'.1, hw.trans hv'.2⟩, by omega,
          by rwa [show N - 1 - bitsVal v' + 1 = N - bitsVal v' by omega] at hI1⟩, hw, hp, by omega⟩)
      ⟨v₀, hv0, le_rfl, by simpa [N] using hInv0⟩ hv0 with
    ⟨r_end, s_end, v_end, steps, he, _, ⟨v', hv', _, hI_end⟩, hv_end, hz_end, hlen_end, hst_end⟩
  rw [encodeBits_inj (hv'.2.symm.trans hv_end.2), hz_end, Nat.sub_zero] at hI_end
  exact ⟨r_end, s_end, v_end, steps, he, hI_end, hv_end, hlen_end, by simpa using hst_end⟩

private def rewindInPosProg {m : ℕ} (posT : Fin m) : RegProg SimReg m Bool SimSym :=
  countDownLoop posT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay))

private lemma exec_rewindInPosProg {m : ℕ} (posT : Fin m) {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound : ℕ} {v₀ : List Bool}
    (hb : max 1 v₀.length ≤ bound) (hs : s.UsesSpace bound)
    (hv : HasBinAt s posT v₀) (hval : s.inPos ≤ bitsVal v₀) :
    ∃ r' s' v' steps, (rewindInPosProg posT).Exec input (r, s) (r', s') steps bound ∧
      s'.inPos = 0 ∧ HasBinAt s' posT v' ∧ v'.length = v₀.length ∧
      (∀ j, j ≠ posT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  let Inv : ℕ → TapeState m Bool SimSym input → Prop := fun t st ↦ st.UsesSpace bound ∧
    st.inPos ≤ bitsVal v₀ - t ∧ ∀ j, j ≠ posT → st.work j = s.work j ∧ st.workPos j = s.workPos j
  rcases exec_repeatCount posT _ 1 Inv hb (fun _ _ h ↦ h.1)
      (fun _ _ _ ⟨_, hin, hk⟩ hin' hmod hsp' ↦ ⟨hsp', hin'.symm ▸ hin, fun j hj ↦
        ⟨(hmod j hj).1.trans (hk j hj).1, (hmod j hj).2.trans (hk j hj).2⟩⟩)
      (fun t _ r0 st ⟨hsp, hin, hk⟩ ↦ by
        rcases exec_stepInPosLeft hsp (r := r0) with ⟨st1, ha, hin1, hwk1, hsp1⟩
        exact ⟨r0, st1, 1, ha, ⟨hsp1, by omega, fun j hj ↦ ⟨(hwk1 j).1.trans (hk j hj).1,
          (hwk1 j).2.trans (hk j hj).2⟩⟩, (hwk1 posT).1, (hwk1 posT).2, le_rfl⟩)
      ⟨hs, by omega, fun _ _ ↦ ⟨rfl, rfl⟩⟩ hv with
    ⟨r', s', v', steps, he, ⟨hsp', hin', hk'⟩, hv', hlen', _⟩
  exact ⟨r', s', v', steps, he, by omega, hv', hlen', hk', hsp'⟩

private def repeatS {m : ℕ} (sT tmpT : Fin m) (body : RegProg SimReg m Bool SimSym) :
    RegProg SimReg m Bool SimSym :=
  .seq (copyBin sT tmpT) (.seq (countDownLoop tmpT body) (clearBin tmpT))

private lemma exec_repeatS {m : ℕ} (sT tmpT : Fin m) (hst : sT ≠ tmpT)
    (body : RegProg SimReg m Bool SimSym) {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound L : ℕ} (Cstep : ℕ)
    (Inv : ℕ → TapeState m Bool SimSym input → Prop) (hL : 1 ≤ L) (hLb : L ≤ bound)
    (hSpace : ∀ t st, Inv t st → st.UsesSpace bound)
    (hInv_ext : ∀ t (st st' : TapeState m Bool SimSym input), Inv t st → st'.inPos = st.inPos →
      (∀ j, j ≠ tmpT → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.UsesSpace bound → Inv t st')
    (hbody : ∀ t < L, ∀ (r0 : SimReg) (st : TapeState m Bool SimSym input), Inv t st →
      ∃ r1 st1 steps, body.Exec input (r0, st) (r1, st1) steps bound ∧ Inv (t + 1) st1 ∧
        st1.work tmpT = st.work tmpT ∧ st1.workPos tmpT = st.workPos tmpT ∧
        st1.work sT = st.work sT ∧ st1.workPos sT = st.workPos sT ∧ steps ≤ Cstep)
    (hInv0 : Inv 0 s) (hS : HasBinAt s sT (natToBits L)) (hTmp : HasBinAt s tmpT []) :
    ∃ r' s' steps, (repeatS sT tmpT body).Exec input (r, s) (r', s') steps bound ∧ Inv L s' ∧
      HasBinAt s' sT (natToBits L) ∧ HasBinAt s' tmpT [] ∧ steps ≤ (Cstep + 35) * L + 100 := by
  have hnb : max 1 (natToBits L).length ≤ bound :=
    max_le (by omega) (le_trans (natToBits_length_le hL) hLb)
  rcases exec_copyBin sT tmpT hst hnb (hSpace 0 s hInv0) hS hTmp (r := r) with
    ⟨s1, st1, he1, hs1, hS1, hTmp1, hmod1, hsp1⟩
  have hkeep1 : ∀ j, j ≠ tmpT → s1.work j = s.work j ∧ s1.workPos j = s.workPos j := fun j hj ↦ by
    by_cases hjs : j = sT
    · rw [hjs]; exact ⟨hS1.2.trans hS.2.symm, hS1.1.trans hS.1.symm⟩
    · exact hmod1.2 j hjs hj
  rcases exec_repeatCount tmpT body Cstep (fun t st ↦ Inv t st ∧ HasBinAt st sT (natToBits L))
      hnb (fun t st h ↦ hSpace t st h.1)
      (fun t st st' ⟨hI, hSs⟩ hin hmod hsp' ↦ ⟨hInv_ext t st st' hI hin hmod hsp',
        ⟨(hmod sT hst).2.trans hSs.1, (hmod sT hst).1.trans hSs.2⟩⟩)
      (fun t ht r0 st ⟨hI, hSs⟩ ↦ by
        rw [bitsVal_natToBits] at ht
        rcases hbody t ht r0 st hI with ⟨r1, st1, steps, he, hI1, hwt, hpt, hws, hps, hst'⟩
        exact ⟨r1, st1, steps, he, ⟨hI1, ⟨hps.trans hSs.1, hws.trans hSs.2⟩⟩, hwt, hpt, hst'⟩)
      ⟨hInv_ext 0 s s1 hInv0 hmod1.1 hkeep1 hsp1, hS1⟩ hTmp1 (r := r) with
    ⟨r2, s2, v2, st2, he2, ⟨hI2, hS2⟩, hv2, hlen2, hs2⟩
  rw [bitsVal_natToBits] at hI2 hs2
  rcases exec_clearBin tmpT (r := r2) (by rw [hlen2]; exact hnb) (hSpace L s2 hI2) hv2 with
    ⟨s3, st3, he3, hs3, hTmp3, hmod3, hsp3⟩
  have hnl := natToBits_length_le hL; rw [hlen2] at hs3
  have hmul : (Cstep + 12) * L + 23 * L = (Cstep + 35) * L := by ring
  exact ⟨r2, s3, st1 + (st2 + st3), he1.seq (he2.seq he3),
    hInv_ext L s2 s3 hI2 hmod3.1 hmod3.2 hsp3,
    ⟨(hmod3.2 sT hst).2.trans hS2.1, (hmod3.2 sT hst).1.trans hS2.2⟩, hTmp3, by omega⟩

private def moveTapeBy {m : ℕ} (sT tmpT tgt : Fin m) (d : HeadMove) :
    RegProg SimReg m Bool SimSym :=
  repeatS sT tmpT (.actOne tgt fun r sym ↦ (r, sym, d))

private lemma exec_moveTapeBy {m : ℕ} (sT tmpT tgt : Fin m)
    (hst : sT ≠ tmpT) (hstgt : sT ≠ tgt) (hgt : tgt ≠ tmpT) (d : HeadMove)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : L ≤ bound) (hs : s.UsesSpace bound)
    (hS : HasBinAt s sT (natToBits L)) (hTmp : HasBinAt s tmpT [])
    (hpos_ok : ∀ t ≤ L, |s.workPos tgt + (t : ℤ) * d.toInt| ≤ (bound : ℤ)) :
    ∃ r' s' steps, (moveTapeBy sT tmpT tgt d).Exec input (r, s) (r', s') steps bound ∧
      HasBinAt s' sT (natToBits L) ∧ HasBinAt s' tmpT [] ∧
      s'.work tgt = s.work tgt ∧ s'.workPos tgt = s.workPos tgt + (L : ℤ) * d.toInt ∧
      s'.inPos = s.inPos ∧
      (∀ j, j ≠ tmpT → j ≠ tgt → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  let Inv : ℕ → TapeState m Bool SimSym input → Prop := fun t st ↦
    st.UsesSpace bound ∧ st.inPos = s.inPos ∧ st.work tgt = s.work tgt ∧
    st.workPos tgt = s.workPos tgt + (t : ℤ) * d.toInt ∧
    ∀ j, j ≠ tmpT → j ≠ tgt → st.work j = s.work j ∧ st.workPos j = s.workPos j
  rcases exec_repeatS sT tmpT hst _ 1 Inv hL hLb (fun _ _ h ↦ h.1)
      (fun _ _ _ ⟨_, hin, hwt, hpt, hk⟩ hin' hmod hsp' ↦
        ⟨hsp', hin'.trans hin, (hmod tgt hgt).1.trans hwt, (hmod tgt hgt).2.trans hpt,
          fun j hj1 hj2 ↦ ⟨(hmod j hj1).1.trans (hk j hj1 hj2).1,
            (hmod j hj1).2.trans (hk j hj1 hj2).2⟩⟩)
      (fun t ht r0 st ⟨hsp, hin, hwt, hpt, hk⟩ ↦ by
        have heq : st.workPos tgt + d.toInt = s.workPos tgt + ((t + 1 : ℕ) : ℤ) * d.toInt := by
          rw [hpt]; push_cast; ring
        rcases exec_actOne_state tgt (fun r sym ↦ (r, sym, d)) hsp
            (by rw [heq]; exact hpos_ok (t + 1) (by omega)) (Or.inr (hsp tgt).1) (r := r0) with
          ⟨st1, ha, hin1, hw1, hp1, hmod, hsp1⟩
        exact ⟨r0, st1, 1, ha, ⟨hsp1, hin1.trans hin,
            hw1.trans (by rw [Function.update_eq_self, hwt]), hp1.trans heq, fun j hj1 hj2 ↦
              ⟨(hmod.2 j hj2).1.trans (hk j hj1 hj2).1, (hmod.2 j hj2).2.trans (hk j hj1 hj2).2⟩⟩,
          (hmod.2 tmpT hgt.symm).1, (hmod.2 tmpT hgt.symm).2,
          (hmod.2 sT hstgt).1, (hmod.2 sT hstgt).2, le_rfl⟩)
      ⟨hs, rfl, rfl, by simp, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ hS hTmp (r := r) with
    ⟨r', s', _, he, ⟨hsp', hin', hwt', hpt', hk'⟩, hS', hTmp', _⟩
  exact ⟨r', s', _, he, hS', hTmp', hwt', hpt', hin', hk', hsp'⟩

private def copyInputPrefixProg {m : ℕ} (sT tmpT codeT : Fin m) :
    RegProg SimReg m Bool SimSym :=
  .seq (initSepBin tmpT) (.seq (initSepBin codeT) (.seq (.actOne codeT fun r sym ↦ (r, sym, .right))
    (.seq (repeatS sT tmpT (.act fun r a w ↦
        match a with
        | some b => (r, Function.update w codeT (some (.bit b)), .right,
            fun j ↦ if j = codeT then .right else .stay)
        | none => (r, w, .stay, fun _ ↦ .stay)))
      (.seq (walkBackSep codeT) (.seq (.actOne codeT fun r sym ↦ (r, sym, .right))
        (repeatS sT tmpT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay))))))))

private lemma exec_copyInputPrefixProg {m : ℕ} (sT tmpT codeT : Fin m)
    (hst : sT ≠ tmpT) (hsc : sT ≠ codeT) (htc : tmpT ≠ codeT)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : L ≤ bound) (hs : s.UsesSpace bound) (hin0 : s.inPos = 0)
    (hS : HasBinAt s sT (natToBits L))
    (hTmp_p : s.workPos tmpT = 0) (hTmp_w : s.work tmpT = fun _ ↦ none)
    (hCode_p : s.workPos codeT = 0) (hCode_w : s.work codeT = fun _ ↦ none) :
    ∃ r' s' steps, (copyInputPrefixProg sT tmpT codeT).Exec input (r, s) (r', s') steps bound ∧
      s'.inPos = 0 ∧ HasBinAt s' sT (natToBits L) ∧ HasBinAt s' tmpT [] ∧
      HasCodeAt s' codeT (input.take L) 0 ∧
      (∀ j, j ≠ tmpT → j ≠ codeT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  rcases exec_initSepBin tmpT hb1 hs hTmp_p hTmp_w (r := r) with ⟨s1, he1, hTmp1, hmod1, hsp1⟩
  rcases exec_initSepBin codeT hb1 hsp1 ((hmod1.2 codeT htc.symm).2.trans hCode_p)
      ((hmod1.2 codeT htc.symm).1.trans hCode_w) (r := r) with ⟨s2, he2, hCode2, hmod2, hsp2⟩
  rcases stepRightFromSep codeT hb1 hsp2 hCode2.1 hCode2.2 (r := r) with
    ⟨s3, he3, hCode3p, hCode3w, hmod3, hsp3⟩
  have h31 : ∀ j, j ≠ codeT → s3.work j = s1.work j ∧ s3.workPos j = s1.workPos j := fun j hj ↦
    ⟨(hmod3.2 j hj).1.trans (hmod2.2 j hj).1, (hmod3.2 j hj).2.trans (hmod2.2 j hj).2⟩
  let copyAct : RegTapeAction SimReg m Bool SimSym := fun r a w ↦
    match a with
    | some b => (r, Function.update w codeT (some (.bit b)), .right,
        fun j ↦ if j = codeT then .right else .stay)
    | none => (r, w, .stay, fun _ ↦ .stay)
  let Inv : ℕ → TapeState m Bool SimSym input → Prop := fun t st ↦
    st.UsesSpace bound ∧ st.inPos = min t input.length ∧
    st.workPos codeT = (min t input.length : ℤ) ∧ st.work codeT = encodeBits (input.take t) ∧
    ∀ j, j ≠ tmpT → j ≠ codeT → st.work j = s.work j ∧ st.workPos j = s.workPos j
  rcases exec_repeatS sT tmpT hst (.act copyAct) 1 Inv hL hLb (fun _ _ h ↦ h.1)
      (fun _ _ _ ⟨_, hin, hcp, hcw, hk⟩ hin' hmod hsp' ↦
        ⟨hsp', hin'.trans hin, (hmod codeT htc.symm).2.trans hcp, (hmod codeT htc.symm).1.trans hcw,
          fun j hj1 hj2 ↦ ⟨(hmod j hj1).1.trans (hk j hj1 hj2).1,
            (hmod j hj1).2.trans (hk j hj1 hj2).2⟩⟩)
      (fun t ht r0 st ⟨hsp, hin, hcp, hcw, hk⟩ ↦ by
        let st1 := st.apply (copyAct.toTapeAction r0)
        by_cases hlt : t < input.length
        · have hin_eq : st.inPos = t := by rw [hin]; omega
          have hcp_eq : st.workPos codeT = (t : ℤ) := by rw [hcp]; omega
          have hget : input[st.inPos]? = some input[t] := by
            rw [hin_eq, List.getElem?_eq_getElem hlt]
          have hst1_in : st1.inPos = t + 1 := by
            have : st1.inPos = HeadMove.moveNat st.inPos input.length .right := by
              simp [st1, copyAct, hget]
            rw [this, HeadMove.moveNat_right, hin_eq]; omega
          have hst1_p : ∀ j, st1.workPos j = if j = codeT then (t + 1 : ℤ) else st.workPos j := by
            intro j; by_cases hj : j = codeT
            · rw [hj]; simp [st1, copyAct, hget, hcp_eq, HeadMove.toInt_right]
            · simp [st1, copyAct, hget, hj]
          have hst1_w_ne : ∀ j, j ≠ codeT → st1.work j = st.work j := fun j hj ↦ by
            funext z; simp [st1, copyAct, hget, Function.update_of_ne hj]
          have hst1_cw : st1.work codeT = encodeBits (input.take (t + 1)) := by
            have hupd : st1.work codeT = Function.update (encodeBits (input.take t))
                ((input.take t).length : ℤ) (some (.bit input[t])) := by
              funext z; simp only [st1, TapeState.apply_work, copyAct,
                RegTapeAction.toTapeAction_apply, hget, Function.update_self, hcp_eq, hcw,
                List.length_take, show min t input.length = t by omega]
            rw [hupd, encodeBits_update_append, List.take_succ_eq_append_getElem hlt]
          have hst1_sp : st1.UsesSpace bound := fun j ↦ by
            by_cases hj : j = codeT
            · rw [hj]; constructor
              · rw [hst1_p codeT]; simp only [↓reduceIte]; rw [abs_of_nonneg (by omega)]; omega
              · intro z hz; rw [hst1_cw]
                exact encodeBits_none_of_gt hb1 (by rw [List.length_take]; omega) z hz
            · rw [hst1_w_ne j hj, hst1_p j]; simp only [hj, ↓reduceIte]; exact hsp j
          exact ⟨r0, st1, 1,
            by simpa [copyAct, hget] using RegProg.Exec.act (f := copyAct) (r := r0) hsp hst1_sp,
            ⟨hst1_sp, by rw [hst1_in]; omega, by rw [hst1_p codeT]; simp only [↓reduceIte]; omega,
              hst1_cw, fun j hj1 hj2 ↦ ⟨(hst1_w_ne j hj2).trans (hk j hj1 hj2).1,
                by rw [hst1_p j]; simp only [hj2, ↓reduceIte]; exact (hk j hj1 hj2).2⟩⟩,
            hst1_w_ne tmpT htc, by rw [hst1_p tmpT]; simp only [htc, ↓reduceIte],
            hst1_w_ne sT hsc, by rw [hst1_p sT]; simp only [hsc, ↓reduceIte], le_rfl⟩
        · have hin_eq : st.inPos = input.length := by rw [hin]; omega
          have hget : input[st.inPos]? = none := List.getElem?_eq_none (by omega)
          have hst1_eq : st1 = st := by
            cases st with | mk ip hle wk wp =>
            simp only [st1, TapeState.apply_def, copyAct, RegTapeAction.toTapeAction_apply, hget,
              HeadMove.moveNat_stay, HeadMove.toInt_stay, add_zero, Function.update_eq_self]
          have hsp1 : st1.UsesSpace bound := by rw [hst1_eq]; exact hsp
          have ha : (RegProg.act copyAct).Exec input (r0, st) (r0, st1) 1 bound := by
            simpa [copyAct, hget] using RegProg.Exec.act (f := copyAct) (r := r0) hsp hsp1
          exact ⟨r0, st1, 1, ha,
            by rw [hst1_eq]; exact ⟨hsp, by rw [hin_eq]; omega, by rw [hcp]; omega,
              by rw [hcw, List.take_of_length_le (by omega),
                List.take_of_length_le (by omega)], hk⟩,
            by rw [hst1_eq], by rw [hst1_eq], by rw [hst1_eq], by rw [hst1_eq], le_rfl⟩)
      ⟨hsp3, by simp [hmod3.1.trans (hmod2.1.trans (hmod1.1.trans hin0))], by simp [hCode3p],
        by simp [hCode3w], fun j hj1 hj2 ↦ ⟨(h31 j hj2).1.trans (hmod1.2 j hj1).1,
          (h31 j hj2).2.trans (hmod1.2 j hj1).2⟩⟩
      ⟨(h31 sT hsc).2.trans ((hmod1.2 sT hst).2.trans hS.1),
        (h31 sT hsc).1.trans ((hmod1.2 sT hst).1.trans hS.2)⟩
      ⟨(h31 tmpT htc).2.trans hTmp1.1, (h31 tmpT htc).1.trans hTmp1.2⟩ (r := r) with
    ⟨r4, s4, _, he4, ⟨hsp4, hin4, hcp4, hcw4, hk4⟩, hS4, hTmp4, _⟩
  rcases exec_walkBackSep codeT hb1 hsp4 (encodeBits (input.take L)) hcw4 encodeBits_sep
      (d := (input.take L).length + 1) (by rw [hcp4, List.length_take]; omega)
      (fun n _ ↦ encodeBits_ne_sep _ n) (by rw [List.length_take]; omega) (r := r4) with
    ⟨s5, _, he5, _, hcp5, hcw5, hmod5, hsp5⟩
  rcases stepRightFromSep codeT hb1 hsp5 hcp5 hcw5 (r := r4) with
    ⟨s6, he6, hcp6, hcw6, hmod6, hsp6⟩
  have h64 : ∀ j, j ≠ codeT → s6.work j = s4.work j ∧ s6.workPos j = s4.workPos j := fun j hj ↦
    ⟨(hmod6.2 j hj).1.trans (hmod5.2 j hj).1, (hmod6.2 j hj).2.trans (hmod5.2 j hj).2⟩
  rcases exec_repeatS sT tmpT hst (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)) 1
      (fun t st ↦ st.UsesSpace bound ∧ st.inPos ≤ L - t ∧ st.workPos codeT = 0 ∧
        st.work codeT = encodeBits (input.take L) ∧
        ∀ j, j ≠ tmpT → j ≠ codeT → st.work j = s.work j ∧ st.workPos j = s.workPos j)
      hL hLb (fun _ _ h ↦ h.1)
      (fun _ _ _ ⟨_, hin, hcp, hcw, hk⟩ hin' hmod hsp' ↦ ⟨hsp', hin'.symm ▸ hin,
        (hmod codeT htc.symm).2.trans hcp, (hmod codeT htc.symm).1.trans hcw, fun j hj1 hj2 ↦
          ⟨(hmod j hj1).1.trans (hk j hj1 hj2).1, (hmod j hj1).2.trans (hk j hj1 hj2).2⟩⟩)
      (fun t _ r0 st ⟨hsp, hin, hcp, hcw, hk⟩ ↦ by
        rcases exec_stepInPosLeft hsp (r := r0) with ⟨st1, ha, hin1, hwk1, hsp1⟩
        exact ⟨r0, st1, 1, ha, ⟨hsp1, by omega, (hwk1 codeT).2.trans hcp, (hwk1 codeT).1.trans hcw,
          fun j hj1 hj2 ↦ ⟨(hwk1 j).1.trans (hk j hj1 hj2).1, (hwk1 j).2.trans (hk j hj1 hj2).2⟩⟩,
          (hwk1 tmpT).1, (hwk1 tmpT).2, (hwk1 sT).1, (hwk1 sT).2, le_rfl⟩)
      ⟨hsp6, by rw [hmod6.1, hmod5.1, hin4]; exact min_le_left _ _, hcp6, hcw6,
        fun j hj1 hj2 ↦ ⟨(h64 j hj2).1.trans (hk4 j hj1 hj2).1,
          (h64 j hj2).2.trans (hk4 j hj1 hj2).2⟩⟩
      ⟨(h64 sT hsc).2.trans hS4.1, (h64 sT hsc).1.trans hS4.2⟩
      ⟨(h64 tmpT htc).2.trans hTmp4.1, (h64 tmpT htc).1.trans hTmp4.2⟩ (r := r4) with
    ⟨r7, s7, _, he7, ⟨hsp7, hin7, hcp7, hcw7, hk7⟩, hS7, hTmp7, _⟩
  exact ⟨r7, s7, _, he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq he7))))),
    by omega, hS7, hTmp7, ⟨Nat.zero_le _, hcp7, hcw7⟩, hk7, hsp7⟩

private def markFenceProg {m : ℕ} (workT : Fin m) (d₁ d₂ : HeadMove) :
    RegProg SimReg m Bool SimSym :=
  .seq (.actOne workT fun r sym ↦ (r, sym, d₁)) (.actOne workT fun r _ ↦ (r, some .sep, d₂))

private lemma exec_markFenceProg {m : ℕ} (workT : Fin m) (d₁ d₂ : HeadMove)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound : ℕ}
    (hs : s.UsesSpace bound) (hd : d₁.toInt + d₂.toInt = 0)
    (h1 : |s.workPos workT + d₁.toInt| ≤ (bound : ℤ)) :
    ∃ s' : TapeState m Bool SimSym input, (markFenceProg workT d₁ d₂).Exec input (r, s) (r, s')
        2 bound ∧ s'.inPos = s.inPos ∧ s'.workPos workT = s.workPos workT ∧
      s'.work workT = Function.update (s.work workT) (s.workPos workT + d₁.toInt) (some .sep) ∧
      OnlyModifies workT s s' ∧ s'.UsesSpace bound := by
  rcases exec_actOne_state workT (fun r sym ↦ (r, sym, d₁)) hs h1 (Or.inr (hs workT).1) (r := r)
    with ⟨s1, ha1, hin1, hw1, hp1, hm1, hsp1⟩
  rw [Function.update_eq_self] at hw1
  rcases exec_actOne_state workT (fun r _ ↦ (r, some .sep, d₂)) hsp1
      (by rw [hp1, add_assoc, hd, add_zero]; exact (hs workT).1) (Or.inr (by rw [hp1]; exact h1))
      (r := r) with ⟨s2, ha2, hin2, hw2, hp2, hm2, hsp2⟩
  exact ⟨s2, ha1.seq ha2, hin2.trans hin1, by rw [hp2, hp1, add_assoc, hd, add_zero],
    by rw [hw2, hw1, hp1], ⟨hin2.trans hin1, fun j hj ↦ ⟨(hm2.2 j hj).1.trans (hm1.2 j hj).1,
      (hm2.2 j hj).2.trans (hm1.2 j hj).2⟩⟩, hsp2⟩

private def fenceWorkTapeProg {m : ℕ} (sT tmpT workT : Fin m) :
    RegProg SimReg m Bool SimSym :=
  .seq (moveTapeBy sT tmpT workT .right) (.seq (markFenceProg workT .right .left)
    (.seq (moveTapeBy sT tmpT workT .left) (.seq (moveTapeBy sT tmpT workT .left)
      (.seq (markFenceProg workT .left .right) (moveTapeBy sT tmpT workT .right)))))

private lemma exec_fenceWorkTapeProg {m : ℕ} (sT tmpT workT : Fin m)
    (hst : sT ≠ tmpT) (hsw : sT ≠ workT) (htw : tmpT ≠ workT)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : L + 1 ≤ bound) (hs : s.UsesSpace bound)
    (hS : HasBinAt s sT (natToBits L)) (hTmp : HasBinAt s tmpT [])
    (hWp : s.workPos workT = 0) (hWw : s.work workT = fun _ ↦ none) :
    ∃ r' s' steps, (fenceWorkTapeProg sT tmpT workT).Exec input (r, s) (r', s') steps bound ∧
      HasBinAt s' sT (natToBits L) ∧ HasBinAt s' tmpT [] ∧
      HasFencedWorkAt s' workT L (fun _ ↦ none) 0 ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ tmpT → j ≠ workT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  have hLb0 : L ≤ bound := by omega
  rcases exec_moveTapeBy sT tmpT workT hst hsw htw.symm .right hL hLb0 hs hS hTmp
      (fun t ht ↦ by rw [hWp]; simp [HeadMove.toInt_right]; omega) with
    ⟨r1, s1, _, he1, hS1, hTmp1, hw1, hp1, hin1, hk1, hsp1⟩
  rw [hWp, HeadMove.toInt_right, mul_one, zero_add] at hp1
  rcases exec_markFenceProg workT .right .left hsp1
      (by simp [HeadMove.toInt_right, HeadMove.toInt_left])
      (by rw [hp1, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega) (r := r1) with
    ⟨s3, ha3, hin3, hp3, hw3, hm3, hsp3⟩
  rw [hp1] at hp3 hw3; rw [hw1, HeadMove.toInt_right] at hw3
  rcases exec_moveTapeBy sT tmpT workT hst hsw htw.symm .left hL hLb0 hsp3
      ⟨(hm3.2 sT hsw).2.trans hS1.1, (hm3.2 sT hsw).1.trans hS1.2⟩
      ⟨(hm3.2 tmpT htw).2.trans hTmp1.1, (hm3.2 tmpT htw).1.trans hTmp1.2⟩
      (fun t ht ↦ by rw [hp3, HeadMove.toInt_left, abs_of_nonneg (by omega)]; omega) with
    ⟨r4, s4, _, he4, hS4, hTmp4, hw4, hp4, hin4, hk4, hsp4⟩
  have hp4' : s4.workPos workT = 0 := by rw [hp4, hp3, HeadMove.toInt_left]; omega
  rcases exec_moveTapeBy sT tmpT workT hst hsw htw.symm .left hL hLb0 hsp4 hS4 hTmp4
      (fun t ht ↦ by rw [hp4', HeadMove.toInt_left]; simp; omega) with
    ⟨r5, s5, _, he5, hS5, hTmp5, hw5, hp5, hin5, hk5, hsp5⟩
  have hp5' : s5.workPos workT = -(L : ℤ) := by rw [hp5, hp4', HeadMove.toInt_left]; omega
  rcases exec_markFenceProg workT .left .right hsp5
      (by simp [HeadMove.toInt_right, HeadMove.toInt_left])
      (by rw [hp5', HeadMove.toInt_left, abs_of_neg (by omega)]; omega) (r := r5) with
    ⟨s7, ha7, hin7, hp7, hw7, hm7, hsp7⟩
  rw [hp5'] at hp7 hw7; rw [hw5, HeadMove.toInt_left] at hw7
  rcases exec_moveTapeBy sT tmpT workT hst hsw htw.symm .right hL hLb0 hsp7
      ⟨(hm7.2 sT hsw).2.trans hS5.1, (hm7.2 sT hsw).1.trans hS5.2⟩
      ⟨(hm7.2 tmpT htw).2.trans hTmp5.1, (hm7.2 tmpT htw).1.trans hTmp5.2⟩
      (fun t ht ↦ by rw [hp7, HeadMove.toInt_right, abs_of_nonpos (by omega)]; omega) with
    ⟨r8, s8, _, he8, hS8, hTmp8, hw8, hp8, hin8, hk8, hsp8⟩
  have hw8_eq : ∀ z : ℤ, s8.work workT z =
      if z = -((L : ℤ) + 1) ∨ z = (L : ℤ) + 1 then some .sep else none := fun z ↦ by
    rw [hw8, hw7, hw4, hw3, hWw, show -(L : ℤ) + -1 = -((L : ℤ) + 1) by omega]
    by_cases h1 : z = -((L : ℤ) + 1)
    · subst h1; simp [Function.update]
    · rw [Function.update_of_ne h1]; by_cases h2 : z = (L : ℤ) + 1
      · subst h2; simp only [Function.update_self, or_true, ↓reduceIte]
      · rw [Function.update_of_ne h2]; simp only [h1, h2, or_self, ↓reduceIte]
  have hnone : ∀ j : ℤ, |j| ≠ (L : ℤ) + 1 → s8.work workT j = none := fun j hj ↦ by
    rw [hw8_eq]; split_ifs with h
    · rcases h with rfl | rfl <;> [rw [abs_neg, abs_of_nonneg (by omega)] at hj;
        rw [abs_of_nonneg (by omega)] at hj] <;> omega
    · rfl
  exact ⟨r8, s8, _, he1.seq (ha3.seq (he4.seq (he5.seq (ha7.seq he8)))), hS8, hTmp8,
    ⟨by simp, by rw [hp8, hp7, HeadMove.toInt_right]; omega, fun j hj ↦ hnone j (by omega),
      by rw [hw8_eq]; simp, by rw [hw8_eq]; simp, fun j hj ↦ hnone j (by omega)⟩,
    hin8.trans (hin7.trans (hin5.trans (hin4.trans (hin3.trans hin1)))),
    fun j hj1 hj2 ↦ ⟨(hk8 j hj1 hj2).1.trans ((hm7.2 j hj2).1.trans ((hk5 j hj1 hj2).1.trans
        ((hk4 j hj1 hj2).1.trans ((hm3.2 j hj2).1.trans (hk1 j hj1 hj2).1)))),
      (hk8 j hj1 hj2).2.trans ((hm7.2 j hj2).2.trans ((hk5 j hj1 hj2).2.trans
        ((hk4 j hj1 hj2).2.trans ((hm3.2 j hj2).2.trans (hk1 j hj1 hj2).2))))⟩, hsp8⟩

private def initFencedCtrProg {m : ℕ} (sT tmpT ctrT : Fin m) : RegProg SimReg m Bool SimSym :=
  .seq (initSepBin ctrT) (.seq (.actOne ctrT fun r sym ↦ (r, sym, .right))
    (.seq (seqN 11 (repeatS sT tmpT (.actOne ctrT fun r _ ↦ (r, some (.bit false), .right))))
      (.seq (.actOne ctrT fun r _ ↦ (r, some .sep, .left)) (walkBackSep ctrT))))

private lemma exec_initFencedCtrProg {m : ℕ} (sT tmpT ctrT : Fin m)
    (hst : sT ≠ tmpT) (hsc : sT ≠ ctrT) (htc : tmpT ≠ ctrT)
    {input : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : 11 * L + 1 ≤ bound) (hs : s.UsesSpace bound)
    (hS : HasBinAt s sT (natToBits L)) (hTmp : HasBinAt s tmpT [])
    (hCp : s.workPos ctrT = 0) (hCw : s.work ctrT = fun _ ↦ none) :
    ∃ r' s' steps, (initFencedCtrProg sT tmpT ctrT).Exec input (r, s) (r', s') steps bound ∧
      HasFencedBinAt s' ctrT (List.replicate (11 * L) false) ∧ s'.inPos = s.inPos ∧
      (∀ j, j ≠ tmpT → j ≠ ctrT → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  rcases exec_initSepBin ctrT hb1 hs hCp hCw (r := r) with ⟨s1, he1, hC1, hmod1, hsp1⟩
  rcases stepRightFromSep ctrT hb1 hsp1 hC1.1 hC1.2 (r := r) with
    ⟨s2, he2, hCp2, hCw2, hmod2, hsp2⟩
  have h20 : ∀ j, j ≠ ctrT → s2.work j = s.work j ∧ s2.workPos j = s.workPos j := fun j hj ↦
    ⟨(hmod2.2 j hj).1.trans (hmod1.2 j hj).1, (hmod2.2 j hj).2.trans (hmod1.2 j hj).2⟩
  rcases exec_seqN 11 (repeatS sT tmpT (.actOne ctrT fun r _ ↦ (r, some (.bit false), .right)))
      (tStep := 36 * L + 100) (fun i rs ↦ rs.2.UsesSpace bound ∧ rs.2.inPos = s.inPos ∧
        HasBinAt rs.2 sT (natToBits L) ∧ HasBinAt rs.2 tmpT [] ∧
        rs.2.workPos ctrT = ((i * L : ℕ) : ℤ) ∧
        rs.2.work ctrT = encodeBits (List.replicate (i * L) false) ∧
        ∀ j, j ≠ tmpT → j ≠ ctrT → rs.2.work j = s.work j ∧ rs.2.workPos j = s.workPos j)
      (fun i hi ⟨r0, st0⟩ ⟨hsp0, hin0, hS0, hTmp0, hcp0, hcw0, hk0⟩ ↦ by
        rcases exec_repeatS sT tmpT hst _ 1 (fun t st ↦ st.UsesSpace bound ∧ st.inPos = s.inPos ∧
            st.workPos ctrT = ((i * L + t : ℕ) : ℤ) ∧
            st.work ctrT = encodeBits (List.replicate (i * L + t) false) ∧
            ∀ j, j ≠ tmpT → j ≠ ctrT → st.work j = s.work j ∧ st.workPos j = s.workPos j)
            hL (by omega) (fun _ _ h ↦ h.1)
            (fun _ _ _ ⟨_, hin, hcp, hcw, hk⟩ hin' hmod hsp' ↦ ⟨hsp', hin'.trans hin,
              (hmod ctrT htc.symm).2.trans hcp, (hmod ctrT htc.symm).1.trans hcw, fun j hj1 hj2 ↦
                ⟨(hmod j hj1).1.trans (hk j hj1 hj2).1, (hmod j hj1).2.trans (hk j hj1 hj2).2⟩⟩)
            (fun t ht ra st ⟨hsp, hin, hcp, hcw, hk⟩ ↦ by
              have hle_b : i * L + t + 1 ≤ 11 * L := by nlinarith
              rcases exec_actOne_state ctrT (fun r _ ↦ (r, some (.bit false), .right)) hsp
                  (by rw [hcp, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
                  (Or.inr (hsp ctrT).1) (r := ra) with ⟨stb, ha, hinb, hwb, hpb, hmod, hspb⟩
              refine ⟨ra, stb, 1, ha, ⟨hspb, hinb.trans hin,
                hpb.trans (by rw [hcp, HeadMove.toInt_right]; push_cast; ring), ?_, fun j hj1 hj2 ↦
                  ⟨(hmod.2 j hj2).1.trans (hk j hj1 hj2).1,
                    (hmod.2 j hj2).2.trans (hk j hj1 hj2).2⟩⟩, (hmod.2 tmpT htc).1,
                (hmod.2 tmpT htc).2, (hmod.2 sT hsc).1, (hmod.2 sT hsc).2, le_rfl⟩
              rw [hwb, hcp, hcw]; dsimp only
              simpa [List.length_replicate, ← List.replicate_succ', Nat.add_assoc] using
                encodeBits_update_append (List.replicate (i * L + t) false) false)
            ⟨hsp0, hin0, by simpa using hcp0, by simpa using hcw0, hk0⟩ hS0 hTmp0 (r := r0) with
          ⟨r2, st2, stp, he', ⟨hsp2, hin2, hcp2, hcw2, hk2⟩, hS2, hTmp2, hs'⟩
        have hmul : i * L + L = (i + 1) * L := by ring
        exact ⟨(r2, st2), stp, he', ⟨hsp2, hin2, hS2, hTmp2, by rw [hcp2, hmul], by rw [hcw2, hmul],
          hk2⟩, hs'⟩) (r, s2)
      ⟨hsp2, hmod2.1.trans hmod1.1, ⟨(h20 sT hsc).2.trans hS.1, (h20 sT hsc).1.trans hS.2⟩,
        ⟨(h20 tmpT htc).2.trans hTmp.1, (h20 tmpT htc).1.trans hTmp.2⟩, by simp [hCp2],
        by simp [hCw2], fun j _ hj2 ↦ h20 j hj2⟩ with
    ⟨⟨r3, s3⟩, _, he3, ⟨hsp3, hin3, _, _, hcp3, hcw3, hk3⟩, _⟩
  rcases exec_actOne_state ctrT (fun r _ ↦ (r, some .sep, .left)) hsp3
      (by rw [hcp3, HeadMove.toInt_left, abs_of_nonneg (by omega)]; omega)
      (Or.inr (hsp3 ctrT).1) (r := r3) with ⟨s4, ha4, hin4, hw4, hp4, hmod4, hsp4⟩
  have hcw4 : s4.work ctrT = encodeFencedBits (List.replicate (11 * L) false) := by
    rw [hw4, hcp3, hcw3]; funext z; rw [encodeFencedBits_def, List.length_replicate]
    by_cases hz : z = ((11 * L : ℕ) : ℤ)
    · subst hz; simp only [Function.update_self, or_true, ↓reduceIte]
    · rw [Function.update_of_ne hz, encodeBits_def, List.length_replicate]
      by_cases h1 : z = -1
      · simp [h1]
      · simp only [h1, hz, or_self, ↓reduceIte]
  rcases exec_walkBackSep ctrT hb1 hsp4 (encodeFencedBits (List.replicate (11 * L) false)) hcw4
      encodeFencedBits_sep_left (d := 11 * L) (by rw [hp4, hcp3, HeadMove.toInt_left]; omega)
      (fun n hn ↦ encodeFencedBits_ne_sep _ (by simpa using hn)) (by omega) (r := r3) with
    ⟨s5, _, he5, _, hcp5, hcw5, hmod5, hsp5⟩
  exact ⟨r3, s5, _, he1.seq (he2.seq (he3.seq (ha4.seq he5))), ⟨hcp5, hcw5⟩,
    hmod5.1.trans (hin4.trans hin3), fun j hj1 hj2 ↦
      ⟨(hmod5.2 j hj2).1.trans ((hmod4.2 j hj2).1.trans (hk3 j hj1 hj2).1),
       (hmod5.2 j hj2).2.trans ((hmod4.2 j hj2).2.trans (hk3 j hj1 hj2).2)⟩, hsp5⟩

/-! ### Section 3: Universal Space-Bounded Diagonal Loop and Exact `NormTM1` Simulation -/

private def spaceSimInc {m : ℕ} (ctrT : Fin m) : RegProg SimReg m Bool SimSym :=
  .seq (incFencedBin ctrT) (.act fun r _ w ↦
    (if r.ok then r else { r with halted := true, acc := false }, w, .stay, fun _ ↦ .stay))

private lemma exec_spaceSimInc {m : ℕ} (ctrT : Fin m) {input : List Bool} {r : SimReg}
    {s : TapeState m Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : v.length + 1 ≤ bound) (hs : s.UsesSpace bound) (hctr : HasFencedBinAt s ctrT v) :
    let r2 : SimReg := { r with ok := decide (bitsVal v + 1 < 2 ^ v.length) }
    ∃ s' steps, (spaceSimInc ctrT).Exec input (r, s)
        (if r2.ok then r2 else { r2 with halted := true, acc := false }, s') steps bound ∧
      HasFencedBinAt s' ctrT (incFencedBits v) ∧ OnlyModifies ctrT s s' ∧ s'.UsesSpace bound := by
  rcases exec_incFencedBin ctrT hb hs hctr (r := r) with ⟨s', _, he2, _, hctr', hmod, hsp'⟩
  exact ⟨s', _, he2.seq (exec_act_regOnly hsp'
    (fun r ↦ if r.ok then r else { r with halted := true, acc := false })), hctr', hmod, hsp'⟩

private def spaceSimLoop {m : ℕ} (workT codeT stateT ctrT : Fin m) :
    RegProg SimReg m Bool SimSym :=
  .whileLoop (fun r _ _ ↦ !r.halted)
    (.seq (simStepProg true workT codeT stateT .skip)
      (.ite (fun r _ _ ↦ !r.halted) (spaceSimInc ctrT) .skip))

private lemma while_measure {σ : Type} {k : ℕ} {αΓ Γ : Type} {cond : RegTapeTest σ k αΓ Γ}
    {body : RegProg σ k αΓ Γ} {input : List αΓ} {bound : ℕ}
    (Inv : RegState σ k αΓ Γ input → Prop) (Φ : RegState σ k αΓ Γ input → ℕ)
    (hSpace : ∀ rs, Inv rs → rs.2.UsesSpace bound)
    (hstep : ∀ rs, Inv rs →
      cond rs.1 input[rs.2.inPos]? (fun i ↦ rs.2.work i (rs.2.workPos i)) = true →
      ∃ rs' steps, body.Exec input rs rs' steps bound ∧ Inv rs' ∧ Φ rs' < Φ rs) :
    ∀ (m : ℕ) (rs₀ : RegState σ k αΓ Γ input), Φ rs₀ ≤ m → Inv rs₀ →
      ∃ rs_end steps, (RegProg.whileLoop cond body).Exec input rs₀ rs_end steps bound ∧
        Inv rs_end ∧
        cond rs_end.1 input[rs_end.2.inPos]? (fun i ↦ rs_end.2.work i (rs_end.2.workPos i)) =
          false := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rs₀ hm hInv
    cases hc : cond rs₀.1 input[rs₀.2.inPos]? (fun i ↦ rs₀.2.work i (rs₀.2.workPos i)) with
    | false => exact ⟨rs₀, 1, RegProg.Exec.while_false (hSpace rs₀ hInv) hc, hInv, hc⟩
    | true =>
      rcases hstep rs₀ hInv hc with ⟨rs₁, s₁, hb, hInv₁, hlt⟩
      rcases ih (Φ rs₁) (lt_of_lt_of_le hlt hm) rs₁ le_rfl hInv₁ with ⟨re, s₂, hl, hIe, hce⟩
      exact ⟨re, s₁ + s₂ + 1, RegProg.Exec.while_true (hSpace rs₀ hInv) hc hb hl, hIe, hce⟩

private lemma exec_spaceSimLoop_halts {m : ℕ} (workT codeT stateT ctrT : Fin m)
    (hwc : workT ≠ codeT) (hws : workT ≠ stateT) (hcs : codeT ≠ stateT)
    (hwk : workT ≠ ctrT) (hck : codeT ≠ ctrT) (hsk : stateT ≠ ctrT)
    {input code : List Bool} {r : SimReg} {s : TapeState m Bool SimSym input} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : 11 * L + 1 ≤ bound) (hcode_len : code.length ≤ L)
    (hs : s.UsesSpace bound) (hcode : HasCodeAt s codeT code 0) (hstate : HasUnaryAt s stateT 0)
    (hwork : HasFencedWorkAt s workT L (fun _ ↦ none) 0)
    (hctr : HasFencedBinAt s ctrT (List.replicate (11 * L) false)) :
    ∃ r_end s_end steps,
      (spaceSimLoop workT codeT stateT ctrT).Exec input (r, s) (r_end, s_end) steps bound ∧
      r_end.halted = true ∧ s_end.UsesSpace bound := by
  classical
  let Inv : RegState SimReg m Bool SimSym input → Prop := fun rs ↦ rs.2.UsesSpace bound ∧
    (rs.1.halted = false → HasCodeAt rs.2 codeT code 0 ∧
      (∃ q, HasUnaryAt rs.2 stateT q ∧ q ≤ code.length) ∧ |rs.2.workPos workT| ≤ (L : ℤ) ∧
      rs.2.work workT (-(L + 1 : ℤ)) = some .sep ∧ rs.2.work workT (L + 1 : ℤ) = some .sep ∧
      (∀ p : ℤ, |p| ≤ (L : ℤ) → rs.2.work workT p ≠ some .sep) ∧
      ∃ v, HasFencedBinAt rs.2 ctrT v ∧ v.length = 11 * L)
  let Φ : RegState SimReg m Bool SimSym input → ℕ := fun rs ↦
    if rs.1.halted then 0 else if h : ∃ v, HasFencedBinAt rs.2 ctrT v ∧ v.length = 11 * L then
      2 ^ (11 * L) - bitsVal h.choose else 0
  have hΦ_eq : ∀ (r0 : SimReg) (st : TapeState m Bool SimSym input) (v : List Bool),
      r0.halted = false → HasFencedBinAt st ctrT v → v.length = 11 * L →
      Φ (r0, st) = 2 ^ (11 * L) - bitsVal v := fun r0 st v h0 hv hl ↦ by
    have hex : ∃ v', HasFencedBinAt st ctrT v' ∧ v'.length = 11 * L := ⟨v, hv, hl⟩
    simp only [Φ, h0, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte]
    rw [encodeFencedBits_inj_of_len (hex.choose_spec.2.trans hl.symm)
      (hex.choose_spec.1.2.symm.trans hv.2)]
  have hstep : ∀ rs, Inv rs → (!rs.1.halted) = true → ∃ rs' steps,
      (RegProg.seq (simStepProg true workT codeT stateT .skip)
        (.ite (fun r _ _ ↦ !r.halted) (spaceSimInc ctrT) .skip)).Exec input rs rs' steps bound ∧
      Inv rs' ∧ Φ rs' < Φ rs := by
    rintro ⟨r0, st0⟩ ⟨hsp0, hlive0⟩ hcond
    have h0 : r0.halted = false := by simpa using hcond
    rcases hlive0 h0 with ⟨hc0, ⟨q0, hq0, hq0_le⟩, hwp0, hfl0, hfr0, hns0, v0, hv0, hv0_len⟩
    have hΦ0 := hΦ_eq r0 st0 v0 h0 hv0 hv0_len
    have hv0_lt : bitsVal v0 < 2 ^ (11 * L) := hv0_len ▸ bitsVal_lt_two_pow_length v0
    let tc := tickSkipContract (k := m) (input := input) bound 0
    rcases exec_simStepProg true workT codeT stateT hwc hws hcs tc (tickLocal_skip bound 0)
        not_false not_false not_false (by omega) (by omega) hsp0 h0 hc0 hq0 (fun h ↦ by cases h)
        (fun _ ↦ ⟨hL, by omega, hwp0, hfl0, hfr0, hns0⟩) with
      ⟨r1, s1, _, q1, he1, hmod1, hsp1_inv, _, hlive1, hfen1, _, _⟩
    have hsp1 : s1.UsesSpace bound := tc.inv_space s1 hsp1_inv
    cases hr1 : r1.halted with
    | true =>
      have hite := RegProg.Exec.ite_false (cond := fun (r : SimReg) _ _ ↦ !r.halted)
        (p₁ := spaceSimInc ctrT) hsp1 (by simp [hr1])
        (RegProg.Exec.skip (input := input) (rs := (r1, s1)) (bound := bound))
      exact ⟨(r1, s1), _, he1.seq hite, ⟨hsp1, fun h ↦ by simp [hr1] at h⟩,
        by rw [hΦ0]; simp only [Φ, hr1, ↓reduceIte]; omega⟩
    | false =>
      rcases hlive1 hr1 with ⟨hc1, hq1, hq1_le⟩; rcases hfen1 rfl hr1 with ⟨hwp1, hfl1, hfr1, hns1⟩
      rcases exec_spaceSimInc ctrT (by rw [hv0_len]; omega) hsp1
          ⟨(hmod1 ctrT hwk.symm hck.symm hsk.symm not_false).2.trans hv0.1,
            (hmod1 ctrT hwk.symm hck.symm hsk.symm not_false).1.trans hv0.2⟩ (r := r1) with
        ⟨s2, _, hinc2, hctr2, hmod2, hsp2⟩
      let r2 : SimReg := { r1 with ok := decide (bitsVal v0 + 1 < 2 ^ v0.length) }
      have hite := RegProg.Exec.ite_true (cond := fun (r : SimReg) _ _ ↦ !r.halted)
        (p₂ := .skip) hsp1 (by simp [hr1]) hinc2
      by_cases hov : bitsVal v0 + 1 < 2 ^ (11 * L)
      · have hlen2 : (incFencedBits v0).length = 11 * L := by rw [length_incFencedBits, hv0_len]
        have hval2 : bitsVal (incFencedBits v0) = bitsVal v0 + 1 := by
          rw [bitsVal_incFencedBits, hv0_len]; simp [hov]
        refine ⟨(r2, s2), _, by simpa [r2, hv0_len, hov] using he1.seq hite, ⟨hsp2, fun _ ↦ ?_⟩,
          by rw [hΦ_eq r2 s2 (incFencedBits v0) hr1 hctr2 hlen2, hval2, hΦ0]; omega⟩
        exact ⟨⟨hc1.1, (hmod2.2 codeT hck).2.trans hc1.2.1, (hmod2.2 codeT hck).1.trans hc1.2.2⟩,
          ⟨q1, ⟨(hmod2.2 stateT hsk).2.trans hq1.1, (hmod2.2 stateT hsk).1.trans hq1.2⟩, hq1_le⟩,
          (hmod2.2 workT hwk).2.symm ▸ hwp1, (hmod2.2 workT hwk).1.symm ▸ hfl1,
          (hmod2.2 workT hwk).1.symm ▸ hfr1, fun p hp ↦ (hmod2.2 workT hwk).1.symm ▸ hns1 p hp,
          incFencedBits v0, hctr2, hlen2⟩
      · exact ⟨({ r2 with halted := true, acc := false }, s2), _,
          by simpa [r2, hv0_len, hov] using he1.seq hite, ⟨hsp2, fun h ↦ by simp at h⟩,
          by rw [hΦ0]; simp only [Φ, ↓reduceIte]; omega⟩
  rcases while_measure (cond := fun r _ _ ↦ !r.halted)
      (body := .seq (simStepProg true workT codeT stateT .skip)
        (.ite (fun r _ _ ↦ !r.halted) (spaceSimInc ctrT) .skip)) Inv Φ (fun _ h ↦ h.1) hstep
      (Φ (r, s)) (r, s) le_rfl ⟨hs, fun _ ↦ ⟨hcode, ⟨0, hstate, Nat.zero_le _⟩,
        hwork.2.1.symm ▸ hwork.1, hwork.2.2.2.1, hwork.2.2.2.2.1,
        fun p hp ↦ by rw [hwork.2.2.1 p hp]; simp, List.replicate (11 * L) false, hctr,
        List.length_replicate⟩⟩ with ⟨⟨r_end, s_end⟩, steps, he, hInv_end, hcond_end⟩
  exact ⟨r_end, s_end, steps, he, by simpa using hcond_end, hInv_end.1⟩

private lemma normTM1_step_eq {N : NormTM1} {input : List Bool}
    {c₁ c₂ : MultiTapeTM.Cfg N.toTM input} (hs : N.toTM.Step input c₁ c₂) :
    (c₁.q : Fin (N.numStates + 3)).val ≠ 1 ∧ (c₁.q : Fin (N.numStates + 3)).val ≠ 2 ∧
    normTM1StepCfg N input c₁ = c₂ := by
  rcases hs with ⟨hna, hnr, w', dIn, dW, htr, hin, hp, hw⟩
  let q : Fin (N.numStates + 3) := c₁.q
  have hq1 : q ≠ 1 := hna; have hq2 : q ≠ 2 := hnr
  refine ⟨fun h ↦ hq1 (Fin.ext (by rw [h]; exact (Nat.mod_eq_of_lt (by omega)).symm)),
    fun h ↦ hq2 (Fin.ext (by rw [h]; exact (Nat.mod_eq_of_lt (by omega)).symm)), ?_⟩
  let r := N.δ c₁.q (input[c₁.inPos]?) (c₁.work 0 (c₁.workPos 0))
  have htr' : (r.1, fun _ : Fin 1 ↦ r.2.1, r.2.2.1, fun _ : Fin 1 ↦ r.2.2.2) =
      (c₂.q, w', dIn, dW) := htr
  rcases Prod.mk.inj htr' with ⟨h1, h234⟩; rcases Prod.mk.inj h234 with ⟨h2, h34⟩
  rcases Prod.mk.inj h34 with ⟨h3, h4⟩
  change (if q = 1 ∨ q = 2 then c₁ else _) = c₂; split_ifs with h
  · rcases h with h | h <;> [exact absurd h hq1; exact absurd h hq2]
  · apply MultiTapeTM.Cfg.ext
    · exact h1
    · change r.2.2.1.moveNat c₁.inPos input.length = c₂.inPos; rw [hin, h3]
    · funext i j; obtain rfl := Fin.eq_zero i
      change Function.update (c₁.work 0) (c₁.workPos 0) r.2.1 j = c₂.work 0 j
      rw [hw 0, ← congrFun h2 0]
    · funext i; obtain rfl := Fin.eq_zero i
      change c₁.workPos 0 + r.2.2.2.toInt = c₂.workPos 0; rw [hp 0, ← congrFun h4 0]

private lemma exec_spaceSimLoop_sim {m : ℕ} (workT codeT stateT ctrT : Fin m)
    (hwc : workT ≠ codeT) (hws : workT ≠ stateT) (hcs : codeT ≠ stateT)
    (hwk : workT ≠ ctrT) (hck : codeT ≠ ctrT) (hsk : stateT ≠ ctrT)
    {N : NormTM1} {input pad : List Bool} {bound L : ℕ}
    (hL : 1 ≤ L) (hLb : 11 * L + 1 ≤ bound) (hcode_len : (encodeNormTM1 N ++ pad).length ≤ L)
    (hN_bound : N.numStates + 3 ≤ bound) {c_end : MultiTapeTM.Cfg N.toTM input}
    (hEnd : (c_end.q : Fin (N.numStates + 3)).val = 1 ∨ (c_end.q : Fin (N.numStates + 3)).val = 2) :
    ∀ (d : ℕ) (c : MultiTapeTM.Cfg N.toTM input) (r : SimReg)
      (s : TapeState m Bool SimSym input) (v : List Bool),
      Relation.ReachesExact (N.toTM.StepWithinSpace input L) d c c_end →
      r.halted = false → s.UsesSpace bound → s.inPos = c.inPos →
      HasCodeAt s codeT (encodeNormTM1 N ++ pad) 0 →
      HasUnaryAt s stateT (c.q : Fin (N.numStates + 3)).val →
      HasFencedWorkAt s workT L (c.work 0) (c.workPos 0) →
      HasFencedBinAt s ctrT v → v.length = 11 * L → bitsVal v + d + 1 < 2 ^ (11 * L) →
      ∃ r_end s_end steps,
        (spaceSimLoop workT codeT stateT ctrT).Exec input (r, s) (r_end, s_end) steps bound ∧
        r_end.halted = true ∧ r_end.acc = decide ((c_end.q : Fin (N.numStates + 3)).val = 1) ∧
        s_end.UsesSpace bound := by
  let tc := tickSkipContract (k := m) (input := input) bound (2 * (encodeNormTM1 N).length)
  intro d; induction d with
  | zero =>
    intro c r s v hre hlive hs hin hc hst hwk_at _ _ _
    obtain rfl := (Relation.reachesExact_zero _ _ _).mp hre
    rcases exec_simStepProg true workT codeT stateT hwc hws hcs tc (tickLocal_skip _ _)
        not_false not_false not_false (by omega) (by have := c.q.isLt; omega) hs hlive hc hst
        (fun h ↦ by cases h) (fun _ ↦ ⟨hL, by omega, hwk_at.2.1.symm ▸ hwk_at.1, hwk_at.2.2.2.1,
          hwk_at.2.2.2.2.1, fun p hp ↦ by rw [hwk_at.2.2.1 p hp]; simp⟩) with
      ⟨r1, s1, _, _, he1, _, hsp1_inv, _, _, _, _, hsim⟩
    have hsp1 : s1.UsesSpace bound := tc.inv_space s1 hsp1_inv
    have hsim' := hsim N pad c rfl rfl hin hwk_at
      (show 2 * (encodeNormTM1 N).length ≤ 2 * (encodeNormTM1 N).length + 1 from
        Nat.le_succ _)
    have hhalt : r1.halted = true ∧ r1.acc = decide ((c.q : Fin (N.numStates + 3)).val = 1) := by
      rcases hEnd with h1 | h2
      · rcases hsim'.1 h1 with ⟨hh, ha, _⟩; exact ⟨hh, by simp [h1, ha]⟩
      · rcases hsim'.2.1 h2 with ⟨hh, ha, _⟩; exact ⟨hh, by simp [h2, ha]⟩
    exact ⟨r1, s1, _, RegProg.Exec.while_true (cond := fun (r : SimReg) _ _ ↦ !r.halted) hs
      (by simp [hlive]) (he1.seq (RegProg.Exec.ite_false (cond := fun (r : SimReg) _ _ ↦ !r.halted)
        (p₁ := spaceSimInc ctrT) hsp1 (by simp [hhalt.1])
        (RegProg.Exec.skip (input := input) (rs := (r1, s1)) (bound := bound))))
      (RegProg.Exec.while_false hsp1 (by simp [hhalt.1])), hhalt.1, hhalt.2, hsp1⟩
  | succ d ih =>
    intro c r s v hre hlive hs hin hc hst hwk_at hctr hvlen hbud
    rcases (Relation.reachesExact_succ _ _ _ _).mp hre with ⟨c1, ⟨_, hc1_sp, hstep⟩, hre1⟩
    rcases normTM1_step_eq hstep with ⟨hq1, hq2, hnext⟩
    rcases exec_simStepProg true workT codeT stateT hwc hws hcs tc (tickLocal_skip _ _)
        not_false not_false not_false (by omega) (by have := c.q.isLt; omega) hs hlive hc hst
        (fun h ↦ by cases h) (fun _ ↦ ⟨hL, by omega, hwk_at.2.1.symm ▸ hwk_at.1, hwk_at.2.2.2.1,
          hwk_at.2.2.2.2.1, fun p hp ↦ by rw [hwk_at.2.2.1 p hp]; simp⟩) with
      ⟨r1, s1, _, q1, he1, hmod1, hsp1_inv, _, hlive1, _, _, hsim⟩
    have hsp1 : s1.UsesSpace bound := tc.inv_space s1 hsp1_inv
    have hsim' := (hsim N pad c rfl rfl hin hwk_at (show 2 * (encodeNormTM1 N).length ≤
      2 * (encodeNormTM1 N).length + 1 from Nat.le_succ _)).2.2 hq1 hq2
    rw [hnext] at hsim'
    rcases (hsim'.2.2 rfl).1 (hc1_sp 0).1 with ⟨hr1_h, hq1_eq, hin1, hwk1⟩
    rcases hlive1 hr1_h with ⟨hc1, hst1, _⟩; rw [hq1_eq] at hst1
    rcases exec_spaceSimInc ctrT (by omega) hsp1
        ⟨(hmod1 ctrT hwk.symm hck.symm hsk.symm not_false).2.trans hctr.1,
          (hmod1 ctrT hwk.symm hck.symm hsk.symm not_false).1.trans hctr.2⟩ (r := r1) with
      ⟨s2, st_inc, hinc2, hctr2, hmod2, hsp2⟩
    have hov : bitsVal v + 1 < 2 ^ v.length := by rw [hvlen]; omega
    let r2 : SimReg := { r1 with ok := decide (bitsVal v + 1 < 2 ^ v.length) }
    have hite := RegProg.Exec.ite_true (cond := fun (r : SimReg) _ _ ↦ !r.halted) (p₂ := .skip)
      hsp1 (by simp [hr1_h]) (by simpa [r2, hov] using hinc2 :
        (spaceSimInc ctrT).Exec input (r1, s1) (r2, s2) st_inc bound)
    rcases ih c1 r2 s2 (incFencedBits v) hre1 hr1_h hsp2 (hmod2.1.trans hin1)
        ⟨hc1.1, (hmod2.2 codeT hck).2.trans hc1.2.1, (hmod2.2 codeT hck).1.trans hc1.2.2⟩
        ⟨(hmod2.2 stateT hsk).2.trans hst1.1, (hmod2.2 stateT hsk).1.trans hst1.2⟩
        ⟨hwk1.1, (hmod2.2 workT hwk).2.trans hwk1.2.1,
          fun j hj ↦ (hmod2.2 workT hwk).1.symm ▸ hwk1.2.2.1 j hj,
          (hmod2.2 workT hwk).1.symm ▸ hwk1.2.2.2.1, (hmod2.2 workT hwk).1.symm ▸ hwk1.2.2.2.2.1,
          fun j hj ↦ (hmod2.2 workT hwk).1.symm ▸ hwk1.2.2.2.2.2 j hj⟩
        hctr2 (by rw [length_incFencedBits, hvlen])
        (by rw [bitsVal_incFencedBits]; simp only [hov, ↓reduceIte]; omega) with
      ⟨r_end, s_end, _, htail, hhalt, hacc, hsp_end⟩
    exact ⟨r_end, s_end, _,
      RegProg.Exec.while_true hs (by simp [hlive]) (he1.seq hite) htail, hhalt, hacc, hsp_end⟩

private def spaceSetupProg (k : ℕ) (hk : 1 ≤ k) : RegProg SimReg (k + 6) Bool SimSym :=
  .seq (rewindInPosProg ⟨k, by omega⟩)
    (.seq (copyInputPrefixProg ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩)
      (.seq (fenceWorkTapeProg ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩)
        (.seq (initSepBin ⟨k + 4, by omega⟩)
          (.seq (.actOne ⟨k + 4, by omega⟩ fun r s ↦ (r, s, .right))
            (.seq (initFencedCtrProg ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 5, by omega⟩)
              (.act fun r _ w ↦ ({ r with halted := false, acc := false }, w, .stay,
                fun _ ↦ .stay)))))))

private lemma exec_spaceSetupProg {k : ℕ} (hk : 1 ≤ k) {input : List Bool} {r₀ : SimReg}
    {s₀ : TapeState (k + 6) Bool SimSym input} {bound L : ℕ} {vPos : List Bool}
    (hL : 1 ≤ L) (hLb : 11 * L + 1 ≤ bound) (hvLen : vPos.length ≤ L)
    (hs₀ : s₀.UsesSpace bound) (hS : HasBinAt s₀ ⟨0, by omega⟩ (natToBits L))
    (hPos : HasBinAt s₀ ⟨k, by omega⟩ vPos) (hPosVal : bitsVal vPos = s₀.inPos)
    (hBlank : ∀ j : Fin (k + 6), k + 1 ≤ j.1 → s₀.workPos j = 0 ∧ s₀.work j = fun _ ↦ none) :
    ∃ r s steps, (spaceSetupProg k hk).Exec input (r₀, s₀) (r, s) steps bound ∧
      r.halted = false ∧ s.UsesSpace bound ∧ s.inPos = 0 ∧
      HasCodeAt s ⟨k + 3, by omega⟩ (input.take L) 0 ∧ HasUnaryAt s ⟨k + 4, by omega⟩ 0 ∧
      HasFencedWorkAt s ⟨k + 2, by omega⟩ L (fun _ ↦ none) 0 ∧
      HasFencedBinAt s ⟨k + 5, by omega⟩ (List.replicate (11 * L) false) := by
  let sT : Fin (k + 6) := ⟨0, by omega⟩; let posT : Fin (k + 6) := ⟨k, by omega⟩
  let tmpT : Fin (k + 6) := ⟨k + 1, by omega⟩; let workT : Fin (k + 6) := ⟨k + 2, by omega⟩
  let codeT : Fin (k + 6) := ⟨k + 3, by omega⟩; let stateT : Fin (k + 6) := ⟨k + 4, by omega⟩
  let ctrT : Fin (k + 6) := ⟨k + 5, by omega⟩
  rcases exec_rewindInPosProg posT (by omega) hs₀ hPos (by omega) (r := r₀) with
    ⟨r1, s1, _, _, he1, hin1, _, _, hk1, hsp1⟩
  have h1S := hk1 sT (finNe (by omega)); have h1T := hk1 tmpT (finNe (by omega))
  have h1C := hk1 codeT (finNe (by omega))
  rcases exec_copyInputPrefixProg sT tmpT codeT (finNe (by omega)) (finNe (by omega))
      (finNe (by omega)) hL (by omega) hsp1 hin1 ⟨h1S.2.trans hS.1, h1S.1.trans hS.2⟩
      (h1T.2.trans (hBlank tmpT (by simp [tmpT])).1) (h1T.1.trans (hBlank tmpT (by simp [tmpT])).2)
      (h1C.2.trans (hBlank codeT (by simp [codeT])).1)
      (h1C.1.trans (hBlank codeT (by simp [codeT])).2) (r := r1) with
    ⟨r2, s2, _, he2, hin2, hS2, hTmp2, hCode2, hk2, hsp2⟩
  have h2W := hk2 workT (finNe (by omega)) (finNe (by omega))
  have h1W := hk1 workT (finNe (by omega))
  rcases exec_fenceWorkTapeProg sT tmpT workT (finNe (by omega)) (finNe (by omega))
      (finNe (by omega)) hL (by omega) hsp2 hS2 hTmp2
      (h2W.2.trans (h1W.2.trans (hBlank workT (by simp [workT])).1))
      (h2W.1.trans (h1W.1.trans (hBlank workT (by simp [workT])).2)) (r := r2) with
    ⟨r3, s3, _, he3, hS3, hTmp3, hWork3, hin3, hk3, hsp3⟩
  have h30 : ∀ j, j ≠ posT → j ≠ tmpT → j ≠ workT → j ≠ codeT → s3.work j = s₀.work j ∧
      s3.workPos j = s₀.workPos j := fun j h1 h2 h3 h4 ↦
    ⟨(hk3 j h2 h3).1.trans ((hk2 j h2 h4).1.trans (hk1 j h1).1),
     (hk3 j h2 h3).2.trans ((hk2 j h2 h4).2.trans (hk1 j h1).2)⟩
  have h3St := h30 stateT (finNe (by omega)) (finNe (by omega)) (finNe (by omega))
    (finNe (by omega))
  rcases exec_initSepBin stateT (by omega) hsp3
      (h3St.2.trans (hBlank stateT (by simp [stateT])).1)
      (h3St.1.trans (hBlank stateT (by simp [stateT])).2) (r := r3) with
    ⟨s4, he4, hSt4, hmod4, hsp4⟩
  rcases stepRightFromSep stateT (by omega) hsp4 hSt4.1 hSt4.2 (r := r3) with
    ⟨s5, he5, hSt5p, hSt5w, hmod5, hsp5⟩
  have h53 : ∀ j, j ≠ stateT → s5.work j = s3.work j ∧ s5.workPos j = s3.workPos j := fun j hj ↦
    ⟨(hmod5.2 j hj).1.trans (hmod4.2 j hj).1, (hmod5.2 j hj).2.trans (hmod4.2 j hj).2⟩
  have hctr5 := h53 ctrT (finNe (by omega))
  have hctr3 := h30 ctrT (finNe (by omega)) (finNe (by omega)) (finNe (by omega)) (finNe (by omega))
  rcases exec_initFencedCtrProg sT tmpT ctrT (finNe (by omega)) (finNe (by omega))
      (finNe (by omega)) hL hLb hsp5
      ⟨(h53 sT (finNe (by omega))).2.trans hS3.1, (h53 sT (finNe (by omega))).1.trans hS3.2⟩
      ⟨(h53 tmpT (finNe (by omega))).2.trans hTmp3.1, (h53 tmpT (finNe (by omega))).1.trans hTmp3.2⟩
      (hctr5.2.trans (hctr3.2.trans (hBlank ctrT (by simp [ctrT])).1))
      (hctr5.1.trans (hctr3.1.trans (hBlank ctrT (by simp [ctrT])).2)) (r := r3) with
    ⟨r6, s6, _, he6, hCtr6, hin6, hk6, hsp6⟩
  have hc65 := hk6 codeT (finNe (by omega)) (finNe (by omega))
  have hc53 := h53 codeT (finNe (by omega))
  have hc32 := hk3 codeT (finNe (by omega)) (finNe (by omega))
  have hs65 := hk6 stateT (finNe (by omega)) (finNe (by omega))
  have hw65 := hk6 workT (finNe (by omega)) (finNe (by omega))
  have hw53 := h53 workT (finNe (by omega))
  have hw_eq : s6.work workT = s3.work workT := hw65.1.trans hw53.1
  have henc0 : encodeBits [] = encodeUnaryTape 0 := by
    funext z; rw [encodeBits_def, encodeUnaryTape_def]
    by_cases h1 : z = -1 <;> simp [h1, show ¬ (0 ≤ z ∧ z < (0 : ℤ)) by omega]
  exact ⟨{ r6 with halted := false, acc := false }, s6, _,
    he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq
      (exec_act_regOnly hsp6 (r := r6) (fun r ↦ { r with halted := false, acc := false }))))))),
    rfl, hsp6, hin6.trans (hmod5.1.trans (hmod4.1.trans (hin3.trans hin2))),
    ⟨hCode2.1, hc65.2.trans (hc53.2.trans (hc32.2.trans hCode2.2.1)),
      hc65.1.trans (hc53.1.trans (hc32.1.trans hCode2.2.2))⟩,
    ⟨hs65.2.trans hSt5p, hs65.1.trans (hSt5w.trans henc0)⟩,
    ⟨hWork3.1, (hw65.2.trans hw53.2).trans hWork3.2.1, fun j hj ↦ hw_eq.symm ▸ hWork3.2.2.1 j hj,
      hw_eq.symm ▸ hWork3.2.2.2.1, hw_eq.symm ▸ hWork3.2.2.2.2.1,
      fun j hj ↦ hw_eq.symm ▸ hWork3.2.2.2.2.2 j hj⟩, hCtr6⟩

/-! ### Section 4: Configuration Horizon Bound and Deterministic Space Hierarchy Theorems -/

private lemma length_le_length_flatMap {α β : Type*} (f : α → List β) :
    ∀ l : List α, (∀ x ∈ l, 1 ≤ (f x).length) → l.length ≤ (l.flatMap f).length
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have hx := h x List.mem_cons_self
    have hxs := length_le_length_flatMap f xs fun y hy ↦ h y (List.mem_cons_of_mem x hy); omega

private lemma normTM1_states_le_table_len (N : NormTM1) :
    N.numStates + 3 ≤ (encodeNormTM1 N).length := by
  have hf := length_le_length_flatMap (encodeTransitionEntry N.numStates) (normTM1TableEntries N)
    fun e _ ↦ by
      change 1 ≤ (((encodeUnaryPref e.1.val ++ _) ++ _) ++ _).length
      simp only [List.length_append, length_encodeUnaryPref]; omega
  rw [length_normTM1TableEntries] at hf; rw [encodeNormTM1_eq_table, List.length_append]; omega

private lemma normTM1SpaceHorizon_succ_lt_two_pow {N : NormTM1} {n L : ℕ}
    (hL : 1 ≤ L) (hlog : Nat.clog 2 (n + 2) ≤ L) (hE : (encodeNormTM1 N).length ≤ L) :
    normTM1SpaceHorizon N.numStates n L + 1 < 2 ^ (11 * L) := by
  have hlt1 : N.numStates + 3 < 2 ^ L :=
    lt_of_le_of_lt (le_trans (normTM1_states_le_table_len N) hE) Nat.lt_two_pow_self
  have hlt2 : n + 1 < 2 ^ L := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlog; omega
  have hlt3 : 2 * L + 1 < 2 ^ (2 * L) := by
    clear hlog hE hlt1 hlt2; induction L with
    | zero => omega
    | succ m ih =>
      by_cases h0 : m = 0
      · subst h0; decide
      · have := ih (by omega); rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]; omega
  have hle4 : 3 ^ (2 * L + 1) ≤ 2 ^ (6 * L) := calc
    3 ^ (2 * L + 1) ≤ (2 ^ 2) ^ (2 * L + 1) := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ (4 * L + 2) := by rw [← Nat.pow_mul]; ring_nf
    _ ≤ 2 ^ (6 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : normTM1SpaceHorizon N.numStates n L < 2 ^ (10 * L) := calc
    _ < (2 ^ L * 2 ^ L) * (2 ^ (2 * L) * 2 ^ (6 * L)) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt1 hlt2)
        (Nat.mul_lt_mul_of_lt_of_le hlt3 hle4 (Nat.pos_of_ne_zero (by positivity)))
    _ = 2 ^ (10 * L) := by simp only [← Nat.pow_add]; congr 1; omega
  have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 10 * L < 11 * L); omega

/-- **Deterministic Space Hierarchy Theorem**: if `S : ℕ → ℕ` is space-constructible with
`Nat.clog 2 (n + 2) ≤ S n` and `∀ c, ∃ n₀, ∀ n ≥ n₀, c * (s n + 1) ≤ S n`, then there exists
`L : Set (List Bool)` with `InWorkDSPACE id S L ∧ ¬ InWorkDSPACE id s L`. -/
theorem spaceHierarchy_diagonalSeparation {s S : ℕ → ℕ}
    (hS_const : IsSpaceConstructible S) (hS_log : ∀ n : ℕ, Nat.clog 2 (n + 2) ≤ S n)
    (hsep : ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (s n + 1) ≤ S n) :
    ∃ L : Set (List Bool), InWorkDSPACE id S L ∧ ¬ InWorkDSPACE id s L := by
  classical
  rcases hS_const with ⟨hS_pos, k, hk, C_S, M_S, hdetS, hrunS⟩
  let _ : Fintype M_S.Q := M_S.qFin; let _ : DecidableEq M_S.Q := M_S.qDec
  let fullProg : RegProg (SimReg × M_S.Q) (k + 6) Bool SimSym :=
    .seq (.seq (trackInPosProg M_S) (liftReg (spaceSetupProg k hk)))
      (liftReg (spaceSimLoop ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩
        ⟨k + 4, by omega⟩ ⟨k + 5, by omega⟩))
  let M_diag : MultiTapeTM (k + 6) Bool SimSym :=
    fullProg.toMultiTapeTM (SimReg.init, M_S.q₀) (fun rq _ _ ↦ !rq.1.acc)
  rcases exists_spaceTM_compress M_diag (RegProg.isDeterministic_toMultiTapeTM _ _ _) (C_S + 12) 2
    with ⟨M_final, hdet_final, hcomp_spec⟩
  let L_diag : Set (List Bool) := {x : List Bool | M_final.AcceptsInSpace (S x.length) x}
  have hsetup_all : ∀ x : List Bool,
      let L := S x.length; let B := (C_S + 12) * L + 2
      ∃ (q₁ : M_S.Q) (r_s : SimReg) (s_s : TapeState (k + 6) Bool SimSym x) (steps : ℕ),
        (RegProg.seq (trackInPosProg M_S) (liftReg (spaceSetupProg k hk))).Exec x
          ((SimReg.init, M_S.q₀), ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
          ((r_s, q₁), s_s) steps B ∧ r_s.halted = false ∧ s_s.UsesSpace B ∧ s_s.inPos = 0 ∧
        HasCodeAt s_s ⟨k + 3, by omega⟩ (x.take L) 0 ∧ HasUnaryAt s_s ⟨k + 4, by omega⟩ 0 ∧
        HasFencedWorkAt s_s ⟨k + 2, by omega⟩ L (fun _ ↦ none) 0 ∧
        HasFencedBinAt s_s ⟨k + 5, by omega⟩ (List.replicate (11 * L) false) := by
    intro x; let L := S x.length; let B := (C_S + 12) * L + 2
    have hL1 : 1 ≤ L := hS_pos x.length
    have hlog1 : Nat.clog 2 (x.length + 1) ≤ L :=
      le_trans (Nat.clog_mono_right 2 (Nat.le_succ _)) (hS_log x.length)
    rcases hrunS x with ⟨c, hreach, hacc, hp0, hw0⟩
    rcases exec_trackInPosProg hdetS (bound := B) (by dsimp [B]; omega)
        (by dsimp [B, L]; nlinarith) (by dsimp [B]; nlinarith) hreach hacc with
      ⟨r1, s1, vPos, _, he1, hsp1, hin1, hw1, hpos1, hval1, hlen1, hbl1⟩
    rcases exec_spaceSetupProg hk hL1 (by dsimp [B]; nlinarith) (le_trans hlen1 hlog1) hsp1
        ⟨(hw1 ⟨0, hk⟩).2.trans hp0, (hw1 ⟨0, hk⟩).1.trans hw0⟩ hpos1 (hval1.trans hin1.symm)
        hbl1 (r₀ := r1) with ⟨r_s, s_s, _, he_s, hr_s, hsp_s, hin_s, hc_s, hst_s, hwk_s, hctr_s⟩
    exact ⟨c.q, r_s, s_s, _, he1.seq (exec_liftReg he_s), hr_s, hsp_s, hin_s, hc_s, hst_s,
      hwk_s, hctr_s⟩
  refine ⟨L_diag, ?_, ?_⟩
  · refine inWorkDSPACE_iff.mpr ⟨M_final, hdet_final, fun x ↦ ⟨?_, Iff.rfl⟩⟩
    let L := S x.length; let B := (C_S + 12) * L + 2; have hL1 : 1 ≤ L := hS_pos x.length
    rcases hsetup_all x with ⟨q₁, r_s, s_s, _, he_s, _, hsp_s, _, hc_s, hst_s, hwk_s, hctr_s⟩
    rcases exec_spaceSimLoop_halts ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ ⟨k + 4, by omega⟩
        ⟨k + 5, by omega⟩ (finNe (by omega)) (finNe (by omega)) (finNe (by omega))
        (finNe (by omega)) (finNe (by omega)) (finNe (by omega)) hL1 (by nlinarith)
        (by rw [List.length_take]; exact min_le_left _ _) hsp_s hc_s hst_s hwk_s hctr_s with
      ⟨r_end, s_end, _, he_loop, _, hsp_end⟩
    have hfull := he_s.seq (exec_liftReg he_loop)
    rw [SpaceTM.decidesInSpace_iff]; cases hr : r_end.acc with
    | false => exact Or.inl ((hcomp_spec L x).1 (hfull.acceptsInSpace hsp_end (by simp [hr])))
    | true => exact Or.inr ((hcomp_spec L x).2 (hfull.rejectsInSpace hsp_end (by simp [hr])))
  · intro hsmall
    rcases inWorkDSPACE_iff.mp hsmall with ⟨M_small, hdet_small, hM_small⟩
    rcases exists_normTM1_sim (spaceTMToMultiTapeTM M_small)
        (isDeterministic_spaceTMToMultiTapeTM hdet_small) with ⟨N, C, hC, hN_space, _⟩
    let E := (encodeNormTM1 N).length; rcases hsep (max C E) with ⟨n₀, hn₀⟩
    let n := max n₀ E; let L := S n; let B := (C_S + 12) * L + 2; have hL1 : 1 ≤ L := hS_pos n
    have hmul_le : max C E * (s n + 1) ≤ L := hn₀ n (le_max_left _ _)
    have hCs_le : C * (s n + 1) ≤ L :=
      le_trans (Nat.mul_le_mul_right _ (le_max_left C E)) hmul_le
    have hE_le : E ≤ L := le_trans (by nlinarith [le_max_right C E]) hmul_le
    let pad0 := List.replicate (n - E) false; let x : List Bool := encodeNormTM1 N ++ pad0
    have hx_len : x.length = n := by simp [x, pad0, E]; omega
    have hL_eq : S x.length = L := congrArg S hx_len
    have htake : x.take L = encodeNormTM1 N ++ pad0.take (L - E) := by
      simp only [x, List.take_append, E, List.take_of_length_le hE_le]
    have hHor := normTM1SpaceHorizon_succ_lt_two_pow hL1 (hS_log n) hE_le
    have hcard_eq : Fintype.card (N.toTM.SpaceCfg x L) = normTM1SpaceHorizon N.numStates n L := by
      rw [N.toTM.card_spaceCfg x L, hx_len]
      have hq : Fintype.card N.toTM.Q = N.numStates + 3 := Fintype.card_fin _
      rw [hq]; change _ = (N.numStates + 3) * (n + 1) * ((2 * L + 1) * 3 ^ (2 * L + 1))
      simp [Fintype.card_bool]
    have hN_le_B : N.numStates + 3 ≤ B := by
      have := le_trans (normTM1_states_le_table_len N) hE_le; dsimp [B]; nlinarith
    rcases hsetup_all x with ⟨q₁, r_s, s_s, _, he_s, hr_s, hsp_s, hin_s, hc_s, hst_s, hwk_s, hctr_s⟩
    rw [show (C_S + 12) * S x.length + 2 = B by dsimp [B]; rw [hL_eq]] at he_s hsp_s
    rw [hL_eq, htake] at hc_s; rw [hL_eq] at hwk_s hctr_s
    have hsim_diag : ∀ {c_end : MultiTapeTM.Cfg N.toTM x},
        Relation.ReflTransGen (N.toTM.StepWithinSpace x (C * (s n + 1))) (N.toTM.initCfg x) c_end →
        ((c_end.q : Fin (N.numStates + 3)).val = 1 ∨ (c_end.q : Fin (N.numStates + 3)).val = 2) →
        ∃ r_end s_end steps,
          fullProg.Exec x
            ((SimReg.init, M_S.q₀), ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
            ((r_end, q₁), s_end) steps B ∧
          r_end.acc = decide ((c_end.q : Fin (N.numStates + 3)).val = 1) ∧ s_end.UsesSpace B := by
      intro c_end hr hEnd
      have hmono : Relation.ReflTransGen (N.toTM.StepWithinSpace x L) (N.toTM.initCfg x) c_end :=
        Relation.ReflTransGen.mono
          (fun _ _ ⟨h1, h2, hs⟩ ↦ ⟨h1.mono hCs_le, h2.mono hCs_le, hs⟩) _ _ hr
      rcases Relation.reachesWithin_iff.mp (N.toTM.deterministic_halting_time_le_card_spaceCfg
          x L hmono) with ⟨d, hd, hre_d⟩
      rcases exec_spaceSimLoop_sim ⟨k + 2, by omega⟩ ⟨k + 3, by omega⟩ ⟨k + 4, by omega⟩
          ⟨k + 5, by omega⟩ (finNe (by omega)) (finNe (by omega)) (finNe (by omega))
          (finNe (by omega)) (finNe (by omega)) (finNe (by omega)) hL1 (by dsimp [B]; nlinarith)
          (by rw [← htake, List.length_take]; exact min_le_left _ _) hN_le_B hEnd d
          (N.toTM.initCfg x) r_s s_s (List.replicate (11 * L) false) hre_d hr_s hsp_s hin_s hc_s
          hst_s hwk_s hctr_s List.length_replicate (by rw [bitsVal_replicate_false]; omega) with
        ⟨r_end, s_end, _, he_loop, _, hacc_end, hsp_end⟩
      exact ⟨r_end, s_end, _, he_s.seq (exec_liftReg he_loop), hacc_end, hsp_end⟩
    rcases hM_small x with ⟨hdec_x, hiff_x⟩; rw [id_eq, hx_len] at hdec_x hiff_x
    rcases SpaceTM.decidesInSpace_iff.mp hdec_x with hacc_s | hrej_s
    · rcases (hN_space (s n) x).1 ((acceptsInSpace_spaceTMToMultiTapeTM_iff M_small _ x).mpr hacc_s)
        with ⟨c_end, hr, hq_end⟩
      have hq1 : (c_end.q : Fin (N.numStates + 3)).val = 1 := by
        let q : Fin (N.numStates + 3) := c_end.q; have hq : q = 1 := hq_end; change q.val = 1
        rw [hq]; exact Nat.mod_eq_of_lt (show (1 : ℕ) < N.numStates + 3 by omega)
      rcases hsim_diag hr (Or.inl hq1) with ⟨r_end, s_end, _, hfull, hacc_end, hsp_end⟩
      exact hdet_final.not_acceptsInSpace_and_rejectsInSpace
        ⟨by simpa [L_diag, hx_len] using hiff_x.mpr hacc_s, (hcomp_spec L x).2
          (hfull.rejectsInSpace hsp_end (by simp [hq1] at hacc_end; simp [hacc_end]))⟩
    · rcases (hN_space (s n) x).2 ((rejectsInSpace_spaceTMToMultiTapeTM_iff M_small _ x).mpr hrej_s)
        with ⟨c_end, hr, hq_end⟩
      have hq2 : (c_end.q : Fin (N.numStates + 3)).val = 2 := by
        let q : Fin (N.numStates + 3) := c_end.q; have hq : q = 2 := hq_end; change q.val = 2
        rw [hq]; exact Nat.mod_eq_of_lt (show (2 : ℕ) < N.numStates + 3 by omega)
      rcases hsim_diag hr (Or.inr hq2) with ⟨r_end, s_end, _, hfull, hacc_end, hsp_end⟩
      have hacc_f : M_final.AcceptsInSpace L x := (hcomp_spec L x).1
        (hfull.acceptsInSpace hsp_end (by simp [hq2] at hacc_end; simp [hacc_end]))
      exact hdet_small.not_acceptsInSpace_and_rejectsInSpace
        ⟨hiff_x.mp (by simpa [L_diag, hx_len] using hacc_f), hrej_s⟩

/-- Non-vacuity specialization: deterministic quadratic space strictly contains linear space. -/
theorem spaceHierarchy_linear_lt_quadratic :
    ∃ L : Set (List Bool),
      InWorkDSPACE id (fun n ↦ (n + 2) ^ 2) L ∧ ¬ InWorkDSPACE id (fun n ↦ n + 2) L := by
  refine spaceHierarchy_diagonalSeparation isSpaceConstructible_sq_succ (fun n ↦ ?_)
    (fun c ↦ ⟨2 * c, fun n hn ↦ by nlinarith⟩)
  have h1 : Nat.clog 2 (n + 2) ≤ n + 2 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
  nlinarith

end PaperLib.Computability.SchaeferHolantKernel
