module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigStepAlgebra
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigWordSubroutines

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Configuration Step Verifier and Acceptance Checker (`isAcceptCfgWord`, `checkEqOrStepCfgWord`)

Formalization under standard Lean axioms of the verified `RegProg` subroutines over
`CfgSym M := SimSym ⊕ CfgCell M` checking acceptance and one-step transitions on fenced
configuration words:

1. `isAcceptCfgWord`: single-pass acceptance check verifying `IsAcceptCfgIdx M input s` directly
   from a fenced configuration word and the binary input-length tape `nT`.
2. `checkEqOrStepCfgWord`: verifies `w₁ = w₂ ∨ (wordDigraph M input s).Adj u₁ u₂` using one
   scratch binary tape `tmpT` to move the read-only input head to `inPos₁`, latch
   `input[inPos₁]?`, restore `inPos = 0`, and check all work-tape, head-displacement, and
   input-head carry invariants in a single lockstep pass over `t₁` and `t₂`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.isAcceptCfgWord`: single-pass acceptance checker.
- `PaperLib.Computability.SchaeferHolantKernel.checkEqOrStepCfgWord`: equality-or-step verifier.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_isAcceptCfgWord`: exact execution soundness
  and workspace bound of `isAcceptCfgWord`.
- `PaperLib.Computability.SchaeferHolantKernel.exec_checkEqOrStepCfgWord`: exact execution
  soundness and workspace bound of `checkEqOrStepCfgWord`.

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

/-! ### Section 1: Shared Single-Pass Scan Helper and Subroutine 6 (`isAcceptCfgWord`) -/

private def scanBitLeHead {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) :
    RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w ↦
  let b₂ : Bool := match w nT with | some (.inl (.bit b)) => b | _ => false
  let m₂ : HeadMove := match w nT with | some (.inl (.bit _)) => .right | _ => .stay
  match w t with
  | some (.inr c) =>
      let r' : CfgReg M :=
        { r with
          sim := { r.sim with carry := bitGtStep r.sim.carry c.inBit b₂ }
          h1Count := if c.head.isSome then satInc3 r.h1Count else r.h1Count
          q1 := match c.head with | some q => some q | none => r.q1 }
      (r', w, .stay, fun j ↦ if j = t then .right else if j = nT then m₂ else .stay)
  | _ => (r, w, .stay, fun _ ↦ .stay)

private def scanBitLeHeadPass {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦
      ({ r with sim := { r.sim with carry := false }, h1Count := 0, q1 := none },
       w, .stay, fun j ↦ if j = t ∨ j = nT then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ match w t with | some (.inr _) => true | _ => false)
        (.act (scanBitLeHead nT t)))
      (.seq (.act fun r _ w ↦
          (r, w, .stay, fun j ↦ if j = t ∨ j = nT then .left else .stay))
        (.seq (walkBackCfgSep t) (walkBackCfgSep nT))))

private lemma exec_scanBitLeHeadPass {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) (hne : nT ≠ t)
    {input : List Bool} {s bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w : List (CfgCell M)}
    (hwLen : w.length = 2 * s + 1) (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) (hsp : st.UsesSpace bound)
    (hn : HasSimBinAt st nT (natToBits input.length)) (ht : HasCfgWordAt st t w) :
    ∃ (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (scanBitLeHeadPass nT t).Exec input (r, st)
        ({ r with
           sim := { r.sim with
             carry := bitGtPrefix (w.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) }
           h1Count := headCountPrefix w (2 * s + 1)
           q1 := headQPrefix w (2 * s + 1) }, st') steps bound ∧
      HasSimBinAt st' nT (natToBits input.length) ∧ HasCfgWordAt st' t w ∧
      OnlyModifies₂ nT t st st' ∧ st'.UsesSpace bound := by
  set nb := natToBits input.length
  have hnb_le : nb.length ≤ 2 * s + 1 := length_natToBits_le_of_clog hlog
  have hb1 : 1 ≤ bound := by omega
  let f0 : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    ({ r' with sim := { r'.sim with carry := false }, h1Count := 0, q1 := none },
     w', .stay, fun j ↦ if j = t ∨ j = nT then .right else .stay)
  let r0 : CfgReg M := { r with sim := { r.sim with carry := false }, h1Count := 0, q1 := none }
  let s0 := st.apply (f0.toTapeAction r)
  have hs0_w : ∀ j, s0.work j = st.work j := fun j ↦ by
    funext z; simp [s0, f0, Function.update_eq_self]
  have hs0_pt : s0.workPos t = 0 := by simp [s0, f0, ht.1]
  have hs0_pn : s0.workPos nT = 0 := by simp [s0, f0, hn.1]
  have hs0_po : ∀ j, j ≠ nT → j ≠ t → s0.workPos j = st.workPos j := fun j h1 h2 ↦ by
    simp [s0, f0, h1, h2]
  have hs0_sp : s0.UsesSpace bound := fun j ↦ by
    by_cases hjt : j = t
    · rw [hjt]; refine ⟨by rw [hs0_pt]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp t).2 z hz⟩
    · by_cases hjn : j = nT
      · rw [hjn]; refine ⟨by rw [hs0_pn]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp nT).2 z hz⟩
      · rw [hs0_w j, hs0_po j hjn hjt]; exact hsp j
  have he0 : (RegProg.act f0).Exec input (r, st) (r0, s0) 1 bound := RegProg.Exec.act hsp hs0_sp
  have hm0 : OnlyModifies₂ nT t st s0 :=
    ⟨by simp [s0, f0], fun j h1 h2 ↦ ⟨hs0_w j, hs0_po j h1 h2⟩⟩
  let rAt (m : ℕ) : CfgReg M :=
    { r with
      sim := { r.sim with carry := bitGtPrefix (w.map CfgCell.inBit) nb m }
      h1Count := headCountPrefix w m
      q1 := headQPrefix w m }
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ 2 * s + 1,
      rs.1 = rAt m ∧ rs.2.workPos t = (m : ℤ) ∧ rs.2.workPos nT = ((min m nb.length : ℕ) : ℤ) ∧
      rs.2.work t = encodeCfgWord w ∧
      rs.2.work nT = (fun z ↦ (encodeBits nb z).map Sum.inl) ∧
      OnlyModifies₂ nT t s0 rs.2 ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (2 * s + 1 - (rs.2.workPos t).toNat)
  have hloop_step : ∀ rs, Inv rs →
      (match (fun j ↦ rs.2.work j (rs.2.workPos j)) t with
        | some (.inr _) => true | _ => false) = true →
      ∃ rs' steps, (RegProg.act (scanBitLeHead nT t)).Exec input rs rs' steps bound ∧
        Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r1, s1⟩ ⟨m, hm, hr1, hpt, hpn, hwt, hwn, hm1, hsp1⟩ hcond
    dsimp only at hr1 hpt hpn hwt hwn hm1 hsp1 hcond
    by_cases hlt : m < 2 * s + 1
    · have hm_lt_w : m < w.length := by omega
      have hread_t : s1.work t (s1.workPos t) = some (.inr (w[m]'hm_lt_w)) := by
        rw [hpt, hwt]; exact encodeCfgWord_nat w hm_lt_w
      have hread_n : s1.work nT (s1.workPos nT) =
          if m < nb.length then some (.inl (.bit (nb.getD m false))) else none := by
        rw [hpn, hwn]; dsimp only
        by_cases hmn : m < nb.length
        · have hmin : min m nb.length = m := Nat.min_eq_left (by omega)
          rw [hmin, encodeBits_nat hmn, ite_eq_left hmn]; rfl
        · have hmin : min m nb.length = nb.length := Nat.min_eq_right (by omega)
          rw [hmin, encodeBits_ge_len le_rfl, ite_eq_right hmn]; rfl
      have hbit_n : (match s1.work nT (s1.workPos nT) with
          | some (.inl (.bit b)) => b | _ => false) = nb.getD m false := by
        rw [hread_n]
        by_cases hmn : m < nb.length
        · rw [ite_eq_left hmn]
        · rw [ite_eq_right hmn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega)]; rfl
      have hmov_n : (match s1.work nT (s1.workPos nT) with
          | some (.inl (.bit _)) => HeadMove.right | _ => .stay) =
          if m < nb.length then .right else .stay := by
        rw [hread_n]; split_ifs <;> rfl
      have hact_rw : scanBitLeHead nT t r1 (input[s1.inPos]?)
            (fun j ↦ s1.work j (s1.workPos j)) =
          (rAt (m + 1), fun j ↦ s1.work j (s1.workPos j), .stay,
           fun j ↦ if j = t then .right
             else if j = nT then (if m < nb.length then .right else .stay) else .stay) := by
        dsimp only [scanBitLeHead]
        rw [hread_t, hbit_n, hmov_n]
        refine Prod.ext ?_ rfl
        rw [hr1]
        have hget_map : (w.map CfgCell.inBit).getD m false = (w[m]'hm_lt_w).inBit := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm_lt_w]; rfl
        have hget_w : w[m]? = some (w[m]'hm_lt_w) := List.getElem?_eq_getElem hm_lt_w
        simp only [rAt, bitGtPrefix_succ, headCountPrefix_succ, headQPrefix_succ, hget_map, hget_w]
        rfl
      let s2 := s1.apply ((scanBitLeHead nT t).toTapeAction r1)
      have hs2_w : ∀ j, s2.work j = s1.work j := fun j ↦ by
        funext z
        simp [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
          Function.update_eq_self]
      have hs2_pt : s2.workPos t = ((m + 1 : ℕ) : ℤ) := by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hpt]
      have hs2_pn : s2.workPos nT = ((min (m + 1) nb.length : ℕ) : ℤ) := by
        simp only [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw,
          hne, ↓reduceIte, hpn]
        split_ifs with hmn
        · simp only [HeadMove.toInt_right]; omega
        · simp only [HeadMove.toInt_stay, add_zero]; omega
      have hs2_po : ∀ j, j ≠ nT → j ≠ t → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, h1, h2]
      have hs2_sp : s2.UsesSpace bound := fun j ↦ by
        by_cases hjt : j = t
        · rw [hjt]; refine ⟨by rw [hs2_pt, abs_le]; constructor <;> omega,
            fun z hz ↦ by rw [hs2_w]; exact (hsp1 t).2 z hz⟩
        · by_cases hjn : j = nT
          · rw [hjn]; refine ⟨by rw [hs2_pn, abs_le]; constructor <;> omega,
              fun z hz ↦ by rw [hs2_w]; exact (hsp1 nT).2 z hz⟩
          · rw [hs2_w j, hs2_po j hjn hjt]; exact hsp1 j
      have hm2 : OnlyModifies₂ nT t s1 s2 :=
        ⟨by simp [s2, TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, hact_rw],
         fun j h1 h2 ↦ ⟨hs2_w j, hs2_po j h1 h2⟩⟩
      have he2 : (RegProg.act (scanBitLeHead nT t)).Exec input (r1, s1)
          (rAt (m + 1), s2) 1 bound := by
        simpa [hact_rw] using RegProg.Exec.act (f := scanBitLeHead nT t) (r := r1) hsp1 hs2_sp
      exact ⟨(rAt (m + 1), s2), 1, he2,
        ⟨m + 1, by omega, rfl, hs2_pt, hs2_pn, (hs2_w t).trans hwt, (hs2_w nT).trans hwn,
          hm1.trans hm2, hs2_sp⟩,
        by dsimp only [Φ]; rw [hpt, hs2_pt]; omega⟩
    · have hmeq : m = 2 * s + 1 := by omega
      have hread_t : s1.work t (s1.workPos t) = some (.inl .sep) := by
        rw [hpt, hwt, hmeq, ← hwLen, encodeCfgWord_sep_right]
      rw [hread_t] at hcond; cases hcond
  have hInv0 : Inv (r0, s0) :=
    ⟨0, Nat.zero_le _, rfl, hs0_pt, by simp [hs0_pn], (hs0_w t).trans ht.2,
      (hs0_w nT).trans hn.2, OnlyModifies₂.refl nT t s0, hs0_sp⟩
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        match w' t with | some (.inr _) => true | _ => false)
      (body := RegProg.act (scanBitLeHead nT t))
      Inv Φ (fun _ hI ↦ by rcases hI with ⟨_, _, _, _, _, _, _, _, hsp'⟩; exact hsp')
      hloop_step (2 * (2 * s + 1)) (r0, s0) (by simp [Φ, hs0_pt]) hInv0 with
    ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hr1, hpt1, hpn1, hwt1, hwn1, hm1, hsp1⟩, hfalse1, _⟩
  dsimp only at hr1 hpt1 hpn1 hwt1 hwn1 hm1 hsp1 hfalse1
  have hm_end : m = 2 * s + 1 := by
    by_contra hne_m
    have hlt : m < w.length := by omega
    have hread : s1.work t (s1.workPos t) = some (.inr (w[m]'hlt)) := by
      rw [hpt1, hwt1]; exact encodeCfgWord_nat w hlt
    rw [hread] at hfalse1; cases hfalse1
  subst hm_end
  have hpn1_eq : s1.workPos nT = (nb.length : ℤ) := by
    rw [hpn1, Nat.min_eq_right hnb_le]
  let fBack : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    (r', w', .stay, fun j ↦ if j = t ∨ j = nT then .left else .stay)
  let s2 := s1.apply (fBack.toTapeAction r1)
  have hs2_w : ∀ j, s2.work j = s1.work j := fun j ↦ by
    funext z; simp [s2, fBack, Function.update_eq_self]
  have hs2_pt : s2.workPos t = ((2 * s + 1 : ℕ) : ℤ) - 1 := by simp [s2, fBack, hpt1]
  have hs2_pn : s2.workPos nT = (nb.length : ℤ) - 1 := by simp [s2, fBack, hpn1_eq]; ring
  have hs2_po : ∀ j, j ≠ nT → j ≠ t → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
    simp [s2, fBack, h1, h2]
  have hs2_sp : s2.UsesSpace bound := fun j ↦ by
    by_cases hjt : j = t
    · rw [hjt]; refine ⟨by rw [hs2_pt, abs_le]; constructor <;> omega,
        fun z hz ↦ by rw [hs2_w]; exact (hsp1 t).2 z hz⟩
    · by_cases hjn : j = nT
      · rw [hjn]; refine ⟨by rw [hs2_pn, abs_le]; constructor <;> omega,
          fun z hz ↦ by rw [hs2_w]; exact (hsp1 nT).2 z hz⟩
      · rw [hs2_w j, hs2_po j hjn hjt]; exact hsp1 j
  have he2 : (RegProg.act fBack).Exec input (r1, s1) (r1, s2) 1 bound :=
    RegProg.Exec.act hsp1 hs2_sp
  have hm2 : OnlyModifies₂ nT t s1 s2 :=
    ⟨by simp [s2, fBack], fun j h1 h2 ↦ ⟨hs2_w j, hs2_po j h1 h2⟩⟩
  rcases exec_walkBackCfgSep t hb1 hs2_sp (encodeCfgWord w) ((hs2_w t).trans hwt1)
      (encodeCfgWord_sep_left w) hs2_pt
      (fun d hd ↦ encodeCfgWord_ne_sep w (by omega)) (by omega) (r := r1) with
    ⟨s3, st3, he3, hpt3, hwt3, hm3, hsp3⟩
  have hs3_pn : s3.workPos nT = (nb.length : ℤ) - 1 := (hm3.2 nT hne).2.trans hs2_pn
  have hs3_wn : s3.work nT = fun z ↦ (encodeBits nb z).map Sum.inl :=
    (hm3.2 nT hne).1.trans ((hs2_w nT).trans hwn1)
  rcases exec_walkBackCfgSep nT hb1 hsp3 (fun z ↦ (encodeBits nb z).map Sum.inl) hs3_wn
      (by simp [encodeBits_sep]) hs3_pn
      (fun d _ h ↦ by
        have := encodeBits_ne_sep nb d
        cases hopt : encodeBits nb (d : ℤ) with
        | none => rw [hopt] at h; cases h
        | some sym =>
          rw [hopt] at h; simp only [Option.map_some, Option.some.injEq, Sum.inl.injEq] at h
          subst h; exact this hopt)
      (by omega) (r := r1) with
    ⟨s4, st4, he4, hpn4, hwn4, hm4, hsp4⟩
  have hs4_pt : s4.workPos t = -1 := (hm4.2 t hne.symm).2.trans hpt3
  have hs4_wt : s4.work t = encodeCfgWord w := (hm4.2 t hne.symm).1.trans hwt3
  refine ⟨s4, 1 + (st1 + (1 + (st3 + st4))), ?_, ⟨hpn4, hwn4⟩, ⟨hs4_pt, hs4_wt⟩,
    hm0.trans (hm1.trans (hm2.trans (hm3.onlyModifies₂_right.trans hm4.onlyModifies₂_left))),
    hsp4⟩
  simpa [scanBitLeHeadPass, hr1, rAt] using he0.seq (he1.seq (he2.seq (he3.seq he4)))

private noncomputable def isAcceptFinishAct {M : SpaceTM Bool} {k : ℕ} :
    RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w ↦ by
  classical
  let ok : Bool :=
    !r.sim.carry && decide (r.h1Count = 1) &&
      match r.q1 with
      | some q => decide (q ∈ M.accept)
      | none => false
  exact ({ r with sim := { r.sim with ok := ok } }, w, .stay, fun _ ↦ .stay)

/-- Subroutine 6: Single-pass acceptance checker on a fenced configuration word `t` and binary
input-length tape `nT` (`nT ≠ t`). Sets `r.sim.ok := decide (IsAcceptCfgIdx M input s ...)`
without modifying any tape contents or `inPos`. -/
noncomputable def isAcceptCfgWord {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (scanBitLeHeadPass nT t) (.act isAcceptFinishAct)

@[simp] lemma isAcceptCfgWord_entry_isSome {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) :
    (isAcceptCfgWord (M := M) nT t).entry.isSome = true := by
  simp only [isAcceptCfgWord, scanBitLeHeadPass]; rfl

/-- Exact execution correctness of `isAcceptCfgWord`: sets `r'.sim.ok` to the decidable truth
value of `IsAcceptCfgIdx M input s (cfgWordToFin M w hw)` while preserving `nT`, `t`, all other
tapes, and `inPos`. -/
theorem exec_isAcceptCfgWord {M : SpaceTM Bool} {k : ℕ} (nT t : Fin k) (hne : nT ≠ t)
    {input : List Bool} {s bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w : List (CfgCell M)}
    (hwLen : w.length = 2 * s + 1) (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) (hsp : st.UsesSpace bound)
    (hn : HasSimBinAt st nT (natToBits input.length)) (ht : HasCfgWordAt st t w) :
    ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (isAcceptCfgWord nT t).Exec input (r, st) (r', st') steps bound ∧
      r'.sim.ok = (by classical exact decide (IsAcceptCfgIdx M input s (cfgWordToFin M w hwLen))) ∧
      HasSimBinAt st' nT (natToBits input.length) ∧ HasCfgWordAt st' t w ∧
      OnlyModifies₂ nT t st st' ∧ st'.UsesSpace bound := by
  classical
  rcases exec_scanBitLeHeadPass nT t hne hwLen hlog hb hsp hn ht (r := r) with
    ⟨s1, st1, he1, hn1, ht1, hm1, hsp1⟩
  let r1 : CfgReg M :=
    { r with
      sim := { r.sim with
        carry := bitGtPrefix (w.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) }
      h1Count := headCountPrefix w (2 * s + 1)
      q1 := headQPrefix w (2 * s + 1) }
  let okFin : Bool :=
    !r1.sim.carry && decide (r1.h1Count = 1) &&
      match r1.q1 with | some q => decide (q ∈ M.accept) | none => false
  let rFin : CfgReg M := { r1 with sim := { r1.sim with ok := okFin } }
  have hs1_app : s1.apply (isAcceptFinishAct.toTapeAction r1) = s1 := by
    apply TapeState.ext
    · simp [isAcceptFinishAct]
    · funext j z; simp [isAcceptFinishAct, Function.update_eq_self]
    · funext j; simp [isAcceptFinishAct]
  have he2 : (RegProg.act isAcceptFinishAct).Exec input (r1, s1) (rFin, s1) 1 bound := by
    have hact := RegProg.Exec.act (f := isAcceptFinishAct) (r := r1) hsp1 (hs1_app.symm ▸ hsp1)
    simpa [isAcceptFinishAct, rFin, okFin, hs1_app] using hact
  have hok_eq : okFin = decide (IsAcceptCfgIdx M input s (cfgWordToFin M w hwLen)) := by
    apply Bool.eq_iff_iff.mpr
    rw [isAcceptCfgIdx_iff_prefix w hwLen hlog]
    simp only [okFin, r1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hgt, hcnt⟩, hq⟩
      cases hopt : headQPrefix w (2 * s + 1) with
      | none => rw [hopt] at hq; cases hq
      | some q =>
        rw [hopt] at hq
        exact ⟨hgt, hcnt, q, of_decide_eq_true hq, rfl⟩
    · rintro ⟨hgt, hcnt, q, hqacc, hqeq⟩
      rw [hqeq]
      exact ⟨⟨hgt, hcnt⟩, decide_eq_true hqacc⟩
  exact ⟨rFin, s1, _, he1.seq he2, hok_eq, hn1, ht1, hm1, hsp1⟩

/-! ### Section 2: Input-Symbol Reading and Lockstep Transition Scan -/

private def extractInBits {M : SpaceTM Bool} {k : ℕ} (t tmpT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = t ∨ j = tmpT then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ match w t with | some (.inr _) => true | _ => false)
        (.act fun r _ w ↦
          match w t with
          | some (.inr c) =>
              (r, Function.update w tmpT (some (.inl (.bit c.inBit))), .stay,
               fun j ↦ if j = t ∨ j = tmpT then .right else .stay)
          | _ => (r, w, .stay, fun _ ↦ .stay)))
      (.seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = t ∨ j = tmpT then .left else .stay))
        (.seq (walkBackCfgSep t) (walkBackCfgSep tmpT))))

private lemma encodeBits_map_update_take {M : SpaceTM Bool} {v : List Bool} {m : ℕ}
    (hm : m < v.length) :
    Function.update (fun z ↦ (encodeBits (v.take m) z).map (Sum.inl : SimSym → CfgSym M)) (m : ℤ)
        (some (Sum.inl (SimSym.bit (v[m]'hm)))) =
      fun z ↦ (encodeBits (v.take (m + 1)) z).map (Sum.inl : SimSym → CfgSym M) := by
  have htake : v.take (m + 1) = v.take m ++ [v[m]'hm] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some]
  have hlen : (v.take m).length = m := List.length_take_of_le (by omega)
  funext z
  by_cases hz : z = (m : ℤ)
  · subst hz
    rw [Function.update_self, htake, encodeBits_nat (by simp [hm])]
    simp only [Option.map_some, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : (v.take m).length ≤ m),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [Function.update_of_ne hz]
    by_cases h1 : z = -1
    · subst h1; simp [encodeBits_sep]
    · by_cases h2 : 0 ≤ z ∧ z < (m : ℤ)
      · have hd : z.toNat < (v.take m).length := by omega
        have hd' : z.toNat < (v.take (m + 1)).length := by rw [htake]; simp; omega
        have hzeq : z = (z.toNat : ℤ) := by omega
        conv_lhs => rw [hzeq, encodeBits_nat hd]
        conv_rhs => rw [hzeq, encodeBits_nat hd']
        simp only [List.getD_eq_getElem?_getD, htake, List.getElem?_append_left hd]
      · have hge1 : ((v.take m).length : ℤ) ≤ z ∨ z < -1 := by omega
        rcases hge1 with h | h
        · rw [encodeBits_ge_len h, encodeBits_ge_len (by rw [htake]; simp; omega)]
        · rw [encodeBits_lt_neg_one h, encodeBits_lt_neg_one h]

private lemma exec_extractInBits {M : SpaceTM Bool} {k : ℕ} (t tmpT : Fin k) (hne : t ≠ tmpT)
    {input : List Bool} {bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w : List (CfgCell M)}
    (hb : w.length + 1 ≤ bound) (hsp : st.UsesSpace bound)
    (ht : HasCfgWordAt st t w) (htmp : HasSimBinAt st tmpT []) :
    ∃ (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (extractInBits t tmpT).Exec input (r, st) (r, st') steps bound ∧
      HasCfgWordAt st' t w ∧ HasSimBinAt st' tmpT (w.map CfgCell.inBit) ∧
      OnlyModifies₂ t tmpT st st' ∧ st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  let f0 : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .stay, fun j ↦ if j = t ∨ j = tmpT then .right else .stay)
  let s0 := st.apply (f0.toTapeAction r)
  have hs0_w : ∀ j, s0.work j = st.work j := fun j ↦ by
    funext z; simp [s0, f0, Function.update_eq_self]
  have hs0_pt : s0.workPos t = 0 := by simp [s0, f0, ht.1]
  have hs0_pm : s0.workPos tmpT = 0 := by simp [s0, f0, htmp.1]
  have hs0_po : ∀ j, j ≠ t → j ≠ tmpT → s0.workPos j = st.workPos j := fun j h1 h2 ↦ by
    simp [s0, f0, h1, h2]
  have hs0_sp : s0.UsesSpace bound := fun j ↦ by
    by_cases hjt : j = t
    · rw [hjt]; refine ⟨by rw [hs0_pt]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp t).2 z hz⟩
    · by_cases hjm : j = tmpT
      · rw [hjm]; refine ⟨by rw [hs0_pm]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp tmpT).2 z hz⟩
      · rw [hs0_w j, hs0_po j hjt hjm]; exact hsp j
  have he0 : (RegProg.act f0).Exec input (r, st) (r, s0) 1 bound := RegProg.Exec.act hsp hs0_sp
  have hm0 : OnlyModifies₂ t tmpT st s0 :=
    ⟨by simp [s0, f0], fun j h1 h2 ↦ ⟨hs0_w j, hs0_po j h1 h2⟩⟩
  let fStep : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    match w' t with
    | some (.inr c) =>
        (r', Function.update w' tmpT (some (.inl (.bit c.inBit))), .stay,
         fun j ↦ if j = t ∨ j = tmpT then .right else .stay)
    | _ => (r', w', .stay, fun _ ↦ .stay)
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ w.length,
      rs.1 = r ∧ rs.2.workPos t = (m : ℤ) ∧ rs.2.workPos tmpT = (m : ℤ) ∧
      rs.2.work t = encodeCfgWord w ∧
      rs.2.work tmpT = (fun z ↦ (encodeBits ((w.map CfgCell.inBit).take m) z).map Sum.inl) ∧
      OnlyModifies₂ t tmpT s0 rs.2 ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (w.length - (rs.2.workPos t).toNat)
  have hloop_step : ∀ rs, Inv rs →
      (match (fun j ↦ rs.2.work j (rs.2.workPos j)) t with
        | some (.inr _) => true | _ => false) = true →
      ∃ rs' steps, (RegProg.act fStep).Exec input rs rs' steps bound ∧
        Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r1, s1⟩ ⟨m, hm, hr1, hpt, hpm, hwt, hwm, hm1, hsp1⟩ hcond
    dsimp only at hr1 hpt hpm hwt hwm hm1 hsp1 hcond
    by_cases hlt : m < w.length
    · have hread : s1.work t (s1.workPos t) = some (.inr (w[m]'hlt)) := by
        rw [hpt, hwt]; exact encodeCfgWord_nat w hlt
      have hact_rw : fStep r1 (input[s1.inPos]?) (fun j ↦ s1.work j (s1.workPos j)) =
          (r1, Function.update (fun j ↦ s1.work j (s1.workPos j)) tmpT
            (some (.inl (.bit (w[m]'hlt).inBit))), .stay,
           fun j ↦ if j = t ∨ j = tmpT then .right else .stay) := by
        dsimp only [fStep]; rw [hread]
      let s2 := s1.apply (fStep.toTapeAction r1)
      have hs2_wt : s2.work t = encodeCfgWord w := by
        funext z
        simp [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
          Function.update_of_ne hne, Function.update_eq_self, hwt]
      have hs2_wm : s2.work tmpT =
          fun z ↦ (encodeBits ((w.map CfgCell.inBit).take (m + 1)) z).map Sum.inl := by
        simp only [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
          Function.update_self, hpm, hwm]
        have hltm : m < (w.map CfgCell.inBit).length := by simp [hlt]
        have hget : (w.map CfgCell.inBit)[m]'hltm = (w[m]'hlt).inBit := by simp
        rw [← hget]
        exact encodeBits_map_update_take (M := M) hltm
      have hs2_pt : s2.workPos t = ((m + 1 : ℕ) : ℤ) := by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hpt]
      have hs2_pm : s2.workPos tmpT = ((m + 1 : ℕ) : ℤ) := by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hpm]
      have hs2_wo : ∀ j, j ≠ t → j ≠ tmpT → s2.work j = s1.work j := fun j _ h2 ↦ by
        funext z
        simp [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
          Function.update_of_ne h2, Function.update_eq_self]
      have hs2_po : ∀ j, j ≠ t → j ≠ tmpT → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, h1, h2]
      have hs2_sp : s2.UsesSpace bound := fun j ↦ by
        by_cases hjt : j = t
        · rw [hjt]; refine ⟨by rw [hs2_pt, abs_le]; constructor <;> omega,
            fun z hz ↦ by rw [hs2_wt]; exact encodeCfgWord_none_of_gt w hb hz⟩
        · by_cases hjm : j = tmpT
          · rw [hjm]; refine ⟨by rw [hs2_pm, abs_le]; constructor <;> omega, fun z hz ↦ ?_⟩
            rw [hs2_wm]; dsimp only
            have hlt_b : (((w.map CfgCell.inBit).take (m + 1)).length : ℤ) ≤ (bound : ℤ) := by
              have : ((w.map CfgCell.inBit).take (m + 1)).length ≤ m + 1 := List.length_take_le _ _
              omega
            rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [encodeBits_ge_len (by omega)]; rfl
            · rw [encodeBits_lt_neg_one (by omega)]; rfl
          · rw [hs2_wo j hjt hjm, hs2_po j hjt hjm]; exact hsp1 j
      have hm2 : OnlyModifies₂ t tmpT s1 s2 :=
        ⟨by simp [s2, TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, hact_rw],
         fun j h1 h2 ↦ ⟨hs2_wo j h1 h2, hs2_po j h1 h2⟩⟩
      have he2 : (RegProg.act fStep).Exec input (r1, s1) (r1, s2) 1 bound := by
        simpa [hact_rw] using RegProg.Exec.act (f := fStep) (r := r1) hsp1 hs2_sp
      exact ⟨(r1, s2), 1, he2,
        ⟨m + 1, by omega, hr1, hs2_pt, hs2_pm, hs2_wt, hs2_wm, hm1.trans hm2, hs2_sp⟩,
        by dsimp only [Φ]; rw [hpt, hs2_pt]; omega⟩
    · have hmeq : m = w.length := by omega
      have hread : s1.work t (s1.workPos t) = some (.inl .sep) := by
        rw [hpt, hwt, hmeq, encodeCfgWord_sep_right]
      rw [hread] at hcond; cases hcond
  have hInv0 : Inv (r, s0) :=
    ⟨0, Nat.zero_le _, rfl, hs0_pt, hs0_pm, (hs0_w t).trans ht.2,
      (hs0_w tmpT).trans htmp.2, OnlyModifies₂.refl t tmpT s0, hs0_sp⟩
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        match w' t with | some (.inr _) => true | _ => false)
      (body := RegProg.act fStep)
      Inv Φ (fun _ hI ↦ by rcases hI with ⟨_, _, _, _, _, _, _, _, hsp'⟩; exact hsp')
      hloop_step (2 * w.length) (r, s0) (by simp [Φ, hs0_pt]) hInv0 with
    ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hr1, hpt1, hpm1, hwt1, hwm1, hm1, hsp1⟩, hfalse1, _⟩
  dsimp only at hr1 hpt1 hpm1 hwt1 hwm1 hm1 hsp1 hfalse1
  cases hr1
  have hm_end : m = w.length := by
    by_contra hne_m
    have hlt : m < w.length := by omega
    have hread : s1.work t (s1.workPos t) = some (.inr (w[m]'hlt)) := by
      rw [hpt1, hwt1]; exact encodeCfgWord_nat w hlt
    rw [hread] at hfalse1; cases hfalse1
  subst hm_end
  have hwm1' : s1.work tmpT = fun z ↦ (encodeBits (w.map CfgCell.inBit) z).map Sum.inl := by
    rw [hwm1, List.take_of_length_le (by simp)]
  let fBack : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .stay, fun j ↦ if j = t ∨ j = tmpT then .left else .stay)
  let s2 := s1.apply (fBack.toTapeAction r)
  have hs2_w : ∀ j, s2.work j = s1.work j := fun j ↦ by
    funext z; simp [s2, fBack, Function.update_eq_self]
  have hs2_pt : s2.workPos t = (w.length : ℤ) - 1 := by simp [s2, fBack, hpt1]; ring
  have hs2_pm : s2.workPos tmpT = (w.length : ℤ) - 1 := by simp [s2, fBack, hpm1]; ring
  have hs2_po : ∀ j, j ≠ t → j ≠ tmpT → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
    simp [s2, fBack, h1, h2]
  have hs2_sp : s2.UsesSpace bound := fun j ↦ by
    by_cases hjt : j = t
    · rw [hjt]; refine ⟨by rw [hs2_pt, abs_le]; constructor <;> omega,
        fun z hz ↦ by rw [hs2_w]; exact (hsp1 t).2 z hz⟩
    · by_cases hjm : j = tmpT
      · rw [hjm]; refine ⟨by rw [hs2_pm, abs_le]; constructor <;> omega,
          fun z hz ↦ by rw [hs2_w]; exact (hsp1 tmpT).2 z hz⟩
      · rw [hs2_w j, hs2_po j hjt hjm]; exact hsp1 j
  have he2 : (RegProg.act fBack).Exec input (r, s1) (r, s2) 1 bound :=
    RegProg.Exec.act hsp1 hs2_sp
  have hm2 : OnlyModifies₂ t tmpT s1 s2 :=
    ⟨by simp [s2, fBack], fun j h1 h2 ↦ ⟨hs2_w j, hs2_po j h1 h2⟩⟩
  rcases exec_walkBackCfgSep t hb1 hs2_sp (encodeCfgWord w) ((hs2_w t).trans hwt1)
      (encodeCfgWord_sep_left w) hs2_pt
      (fun d hd ↦ encodeCfgWord_ne_sep w hd) (by omega) (r := r) with
    ⟨s3, st3, he3, hpt3, hwt3, hm3, hsp3⟩
  have hs3_pm : s3.workPos tmpT = (w.length : ℤ) - 1 := (hm3.2 tmpT hne.symm).2.trans hs2_pm
  have hs3_wm : s3.work tmpT = fun z ↦ (encodeBits (w.map CfgCell.inBit) z).map Sum.inl :=
    (hm3.2 tmpT hne.symm).1.trans ((hs2_w tmpT).trans hwm1')
  rcases exec_walkBackCfgSep tmpT hb1 hsp3
      (fun z ↦ (encodeBits (w.map CfgCell.inBit) z).map Sum.inl) hs3_wm
      (by simp [encodeBits_sep]) hs3_pm
      (fun d _ h ↦ by
        have := encodeBits_ne_sep (w.map CfgCell.inBit) d
        cases hopt : encodeBits (w.map CfgCell.inBit) (d : ℤ) with
        | none => rw [hopt] at h; cases h
        | some sym =>
          rw [hopt] at h; simp only [Option.map_some, Option.some.injEq, Sum.inl.injEq] at h
          subst h; exact this hopt)
      (by omega) (r := r) with
    ⟨s4, st4, he4, hpm4, hwm4, hm4, hsp4⟩
  have hs4_pt : s4.workPos t = -1 := (hm4.2 t hne).2.trans hpt3
  have hs4_wt : s4.work t = encodeCfgWord w := (hm4.2 t hne).1.trans hwt3
  exact ⟨s4, _, he0.seq (he1.seq (he2.seq (he3.seq he4))), ⟨hs4_pt, hs4_wt⟩, ⟨hpm4, hwm4⟩,
    hm0.trans (hm1.trans (hm2.trans (hm3.onlyModifies₂_left.trans hm4.onlyModifies₂_right))),
    hsp4⟩

private def readInputAtWord {M : SpaceTM Bool} {k : ℕ} (t tmpT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (extractInBits t tmpT)
    (.seq (countDownCfgLoop tmpT (.act fun r _ w ↦ (r, w, .right, fun _ ↦ .stay)))
      (.seq (.act fun r a w ↦ ({ r with inSym := a }, w, .stay, fun _ ↦ .stay))
        (.seq (liftSimProg (clearBin tmpT))
          (.seq (extractInBits t tmpT)
            (.seq (countDownCfgLoop tmpT (.act fun r _ w ↦ (r, w, .left, fun _ ↦ .stay)))
              (liftSimProg (clearBin tmpT)))))))

private lemma exec_readInputAtWord {M : SpaceTM Bool} {k : ℕ} (t tmpT : Fin k) (hne : t ≠ tmpT)
    {input : List Bool} {bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w : List (CfgCell M)}
    (hin0 : st.inPos = 0) (hinLe : bitsVal (w.map CfgCell.inBit) ≤ input.length)
    (hb : w.length + 1 ≤ bound) (hsp : st.UsesSpace bound)
    (ht : HasCfgWordAt st t w) (htmp : HasSimBinAt st tmpT []) :
    ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (readInputAtWord t tmpT).Exec input (r, st) (r', st') steps bound ∧
      r'.in1Valid = r.in1Valid ∧ r'.in2Valid = r.in2Valid ∧
      r'.inSym = input[bitsVal (w.map CfgCell.inBit)]? ∧
      st'.inPos = 0 ∧ HasCfgWordAt st' t w ∧ HasSimBinAt st' tmpT [] ∧
      OnlyModifies₂ t tmpT st st' ∧ st'.UsesSpace bound := by
  set n := bitsVal (w.map CfgCell.inBit)
  have hblen : max 1 (w.map CfgCell.inBit).length ≤ bound := by simp; omega
  rcases exec_extractInBits t tmpT hne hb hsp ht htmp (r := r) with
    ⟨s1, st1, he1, ht1, htmp1, hm1, hsp1⟩
  have hs1_in : s1.inPos = 0 := hm1.1.trans hin0
  let InvR (d : ℕ) (s' : TapeState k Bool (CfgSym M) input) : Prop :=
    s'.inPos = d ∧ d ≤ n ∧ (∀ j, j ≠ tmpT → s'.work j = s1.work j ∧
      s'.workPos j = s1.workPos j) ∧ s'.UsesSpace bound
  let fR : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .right, fun _ ↦ .stay)
  have hstepR : ∀ d < n, ∀ (r' : CfgReg M) (s' : TapeState k Bool (CfgSym M) input), InvR d s' →
      ∃ r1 s'' steps, (RegProg.act fR).Exec input (r', s') (r1, s'') steps bound ∧
        InvR (d + 1) s'' ∧
        s''.work tmpT = s'.work tmpT ∧ s''.workPos tmpT = s'.workPos tmpT := by
    rintro d hd r' s' ⟨hip, _, hoth, hsp'⟩
    let s'' := s'.apply (fR.toTapeAction r')
    have hwk : ∀ j, s''.work j = s'.work j ∧ s''.workPos j = s'.workPos j := fun j ↦
      ⟨by funext z; simp [s'', fR, Function.update_eq_self], by simp [s'', fR]⟩
    have hsp'' : s''.UsesSpace bound := fun j ↦ by rw [(hwk j).1, (hwk j).2]; exact hsp' j
    have hip'' : s''.inPos = d + 1 := by
      have h1 : s''.inPos = min input.length (s'.inPos + 1) := by
        simp [s'', TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, fR]
      rw [h1, hip]; omega
    exact ⟨r', s'', 1, RegProg.Exec.act hsp' hsp'',
      ⟨hip'', by omega, fun j hj ↦ ⟨(hwk j).1.trans (hoth j hj).1, (hwk j).2.trans (hoth j hj).2⟩,
        hsp''⟩, (hwk tmpT).1, (hwk tmpT).2⟩
  rcases exec_countDownCfgLoop tmpT (.act fR) InvR hblen
      (fun _ _ h ↦ h.2.2.2)
      (fun d sA sB ⟨hip, hdn, hoth, _⟩ hIn hOth hSp ↦
        ⟨hIn.trans hip, hdn, fun j hj ↦ ⟨(hOth j hj).1.trans (hoth j hj).1,
          (hOth j hj).2.trans (hoth j hj).2⟩, hSp⟩)
      hstepR ⟨hs1_in, Nat.zero_le _, fun _ _ ↦ ⟨rfl, rfl⟩, hsp1⟩ htmp1 (r := r) with
    ⟨r2, s2, v2, st2, he2, ⟨hs2_in, _, hs2_oth, hsp2⟩, htmp2, hlen2, _⟩
  let r3 : CfgReg M := { r2 with inSym := input[n]? }
  let fRead : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' a w' ↦ ({ r' with inSym := a }, w', .stay, fun _ ↦ .stay)
  have hs2_app : s2.apply (fRead.toTapeAction r2) = s2 := by
    apply TapeState.ext
    · simp [fRead]
    · funext j z; simp [fRead, Function.update_eq_self]
    · funext j; simp [fRead]
  have he3 : (RegProg.act fRead).Exec input (r2, s2) (r3, s2) 1 bound := by
    have hact := RegProg.Exec.act (f := fRead) (r := r2) hsp2 (hs2_app.symm ▸ hsp2)
    simpa [fRead, r3, hs2_in, hs2_app] using hact
  rcases exec_lift_clearBin tmpT (by rw [hlen2]; exact hblen) hsp2 htmp2 (r := r3) with
    ⟨s3, st3, he4, htmp3, hm4, hsp3⟩
  have hs3_in : s3.inPos = n := hm4.1.trans hs2_in
  have hs3_t : HasCfgWordAt s3 t w :=
    ⟨(hm4.2 t hne).2.trans ((hs2_oth t hne).2.trans ht1.1),
     (hm4.2 t hne).1.trans ((hs2_oth t hne).1.trans ht1.2)⟩
  rcases exec_extractInBits t tmpT hne hb hsp3 hs3_t htmp3 (r := r3) with
    ⟨s4, st4, he5, ht4, htmp4, hm5, hsp4⟩
  have hs4_in : s4.inPos = n := hm5.1.trans hs3_in
  let InvL (d : ℕ) (s' : TapeState k Bool (CfgSym M) input) : Prop :=
    s'.inPos = n - d ∧ d ≤ n ∧ (∀ j, j ≠ tmpT → s'.work j = s4.work j ∧
      s'.workPos j = s4.workPos j) ∧ s'.UsesSpace bound
  let fL : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .left, fun _ ↦ .stay)
  have hstepL : ∀ d < n, ∀ (r' : CfgReg M) (s' : TapeState k Bool (CfgSym M) input), InvL d s' →
      ∃ r1 s'' steps, (RegProg.act fL).Exec input (r', s') (r1, s'') steps bound ∧
        InvL (d + 1) s'' ∧
        s''.work tmpT = s'.work tmpT ∧ s''.workPos tmpT = s'.workPos tmpT := by
    rintro d hd r' s' ⟨hip, _, hoth, hsp'⟩
    let s'' := s'.apply (fL.toTapeAction r')
    have hwk : ∀ j, s''.work j = s'.work j ∧ s''.workPos j = s'.workPos j := fun j ↦
      ⟨by funext z; simp [s'', fL, Function.update_eq_self], by simp [s'', fL]⟩
    have hsp'' : s''.UsesSpace bound := fun j ↦ by rw [(hwk j).1, (hwk j).2]; exact hsp' j
    have hip'' : s''.inPos = n - (d + 1) := by
      have h1 : s''.inPos = s'.inPos - 1 := by
        simp [s'', TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, fL]
      rw [h1, hip]; omega
    exact ⟨r', s'', 1, RegProg.Exec.act hsp' hsp'',
      ⟨hip'', by omega, fun j hj ↦ ⟨(hwk j).1.trans (hoth j hj).1, (hwk j).2.trans (hoth j hj).2⟩,
        hsp''⟩, (hwk tmpT).1, (hwk tmpT).2⟩
  rcases exec_countDownCfgLoop tmpT (.act fL) InvL hblen
      (fun _ _ h ↦ h.2.2.2)
      (fun d sA sB ⟨hip, hdn, hoth, _⟩ hIn hOth hSp ↦
        ⟨hIn.trans hip, hdn, fun j hj ↦ ⟨(hOth j hj).1.trans (hoth j hj).1,
          (hOth j hj).2.trans (hoth j hj).2⟩, hSp⟩)
      hstepL ⟨by simp [hs4_in], Nat.zero_le _, fun _ _ ↦ ⟨rfl, rfl⟩, hsp4⟩ htmp4 (r := r3) with
    ⟨r5, s5, v5, st5, he6, ⟨hs5_in, _, hs5_oth, hsp5⟩, htmp5, hlen5, _⟩
  have hs5_in0 : s5.inPos = 0 := by rw [hs5_in]; simp [n]
  have hr2_inv : r2.in1Valid = r.in1Valid ∧ r2.in2Valid = r.in2Valid := by
    have hinv : ∀ (rA rB : CfgReg M) (sA sB : TapeState k Bool (CfgSym M) input) (st : ℕ),
        (countDownCfgLoop tmpT (.act fR)).Exec input (rA, sA) (rB, sB) st bound →
        rB.in1Valid = rA.in1Valid ∧ rB.in2Valid = rA.in2Valid := by
      intro rA rB sA sB st hex
      rw [RegProg.exec_def] at hex
      have hstep_pres : ∀ a b,
          ((countDownCfgLoop tmpT (.act fR)).StepWithin input bound) a b →
          b.2.1.in1Valid = a.2.1.in1Valid ∧ b.2.1.in2Valid = a.2.1.in2Valid := by
        rintro ⟨l₁, rX, sX⟩ ⟨l₂, rY, sY⟩ ⟨_, _, loc, hloc, hst⟩
        dsimp only at hst
        have hrY : rY = ((countDownCfgLoop tmpT (.act fR)).stepLoc loc rX (input[sX.inPos]?)
            (fun j ↦ sX.work j (sX.workPos j))).2.1 := (Prod.mk.inj (Prod.mk.inj hst).2).1
        rw [hrY]
        have hlift_pres : ∀ (p : RegProg SimReg k Bool SimSym) (q : (liftSimProg (M := M) p).Loc)
            (rZ : CfgReg M) a' w',
            ((liftSimProg (M := M) p).stepLoc q rZ a' w').2.1.in1Valid = rZ.in1Valid ∧
            ((liftSimProg (M := M) p).stepLoc q rZ a' w').2.1.in2Valid = rZ.in2Valid := by
          intro p; induction p with
          | skip => intro q; exact Empty.elim q
          | act _ => intro q rZ a' w'; cases q; exact ⟨rfl, rfl⟩
          | seq p₁ p₂ ih₁ ih₂ =>
            rintro (q₁ | q₂) rZ a' w'
            · exact ih₁ q₁ rZ a' w'
            · exact ih₂ q₂ rZ a' w'
          | ite _ p₁ p₂ ih₁ ih₂ =>
            rintro (⟨⟩ | (q₁ | q₂)) rZ a' w'
            · exact ⟨rfl, rfl⟩
            · exact ih₁ q₁ rZ a' w'
            · exact ih₂ q₂ rZ a' w'
          | whileLoop _ b ih =>
            rintro (⟨⟩ | q) rZ a' w'
            · exact ⟨rfl, rfl⟩
            · exact ih q rZ a' w'
        rcases loc with q₁ | (⟨⟩ | (q₂ | q₃))
        · exact hlift_pres _ q₁ _ _ _
        · exact ⟨rfl, rfl⟩
        · cases q₂; exact ⟨rfl, rfl⟩
        · exact hlift_pres _ q₃ _ _ _
      have hre : ∀ (m : ℕ) a b,
          Relation.ReachesExact ((countDownCfgLoop tmpT (.act fR)).StepWithin input bound) m a b →
          b.2.1.in1Valid = a.2.1.in1Valid ∧ b.2.1.in2Valid = a.2.1.in2Valid := by
        intro m; induction m with
        | zero =>
          intro a b h; obtain rfl := (Relation.reachesExact_zero _ _ _).mp h; exact ⟨rfl, rfl⟩
        | succ m ih =>
          intro a b h
          rcases (Relation.reachesExact_succ_right _ _ _ _).mp h with ⟨mid, h1, h2⟩
          exact ⟨(hstep_pres mid b h2).1.trans (ih a mid h1).1,
                 (hstep_pres mid b h2).2.trans (ih a mid h1).2⟩
      exact hre st _ _ hex
    exact hinv r r2 s1 s2 st2 he2
  have hr5_inv : r5.in1Valid = r3.in1Valid ∧ r5.in2Valid = r3.in2Valid ∧ r5.inSym = r3.inSym := by
    have hinv : ∀ (rA rB : CfgReg M) (sA sB : TapeState k Bool (CfgSym M) input) (st : ℕ),
        (countDownCfgLoop tmpT (.act fL)).Exec input (rA, sA) (rB, sB) st bound →
        rB.in1Valid = rA.in1Valid ∧ rB.in2Valid = rA.in2Valid ∧ rB.inSym = rA.inSym := by
      intro rA rB sA sB st hex
      rw [RegProg.exec_def] at hex
      have hstep_pres : ∀ a b,
          ((countDownCfgLoop tmpT (.act fL)).StepWithin input bound) a b →
          b.2.1.in1Valid = a.2.1.in1Valid ∧ b.2.1.in2Valid = a.2.1.in2Valid ∧
          b.2.1.inSym = a.2.1.inSym := by
        rintro ⟨l₁, rX, sX⟩ ⟨l₂, rY, sY⟩ ⟨_, _, loc, hloc, hst⟩
        dsimp only at hst
        have hrY : rY = ((countDownCfgLoop tmpT (.act fL)).stepLoc loc rX (input[sX.inPos]?)
            (fun j ↦ sX.work j (sX.workPos j))).2.1 := (Prod.mk.inj (Prod.mk.inj hst).2).1
        rw [hrY]
        have hlift_pres : ∀ (p : RegProg SimReg k Bool SimSym) (q : (liftSimProg (M := M) p).Loc)
            (rZ : CfgReg M) a' w',
            ((liftSimProg (M := M) p).stepLoc q rZ a' w').2.1.in1Valid = rZ.in1Valid ∧
            ((liftSimProg (M := M) p).stepLoc q rZ a' w').2.1.in2Valid = rZ.in2Valid ∧
            ((liftSimProg (M := M) p).stepLoc q rZ a' w').2.1.inSym = rZ.inSym := by
          intro p; induction p with
          | skip => intro q; exact Empty.elim q
          | act _ => intro q rZ a' w'; cases q; exact ⟨rfl, rfl, rfl⟩
          | seq p₁ p₂ ih₁ ih₂ =>
            rintro (q₁ | q₂) rZ a' w'
            · exact ih₁ q₁ rZ a' w'
            · exact ih₂ q₂ rZ a' w'
          | ite _ p₁ p₂ ih₁ ih₂ =>
            rintro (⟨⟩ | (q₁ | q₂)) rZ a' w'
            · exact ⟨rfl, rfl, rfl⟩
            · exact ih₁ q₁ rZ a' w'
            · exact ih₂ q₂ rZ a' w'
          | whileLoop _ b ih =>
            rintro (⟨⟩ | q) rZ a' w'
            · exact ⟨rfl, rfl, rfl⟩
            · exact ih q rZ a' w'
        rcases loc with q₁ | (⟨⟩ | (q₂ | q₃))
        · exact hlift_pres _ q₁ _ _ _
        · exact ⟨rfl, rfl, rfl⟩
        · cases q₂; exact ⟨rfl, rfl, rfl⟩
        · exact hlift_pres _ q₃ _ _ _
      have hre : ∀ (m : ℕ) a b,
          Relation.ReachesExact ((countDownCfgLoop tmpT (.act fL)).StepWithin input bound) m a b →
          b.2.1.in1Valid = a.2.1.in1Valid ∧ b.2.1.in2Valid = a.2.1.in2Valid ∧
          b.2.1.inSym = a.2.1.inSym := by
        intro m; induction m with
        | zero =>
          intro a b h; obtain rfl := (Relation.reachesExact_zero _ _ _).mp h; exact ⟨rfl, rfl, rfl⟩
        | succ m ih =>
          intro a b h
          rcases (Relation.reachesExact_succ_right _ _ _ _).mp h with ⟨mid, h1, h2⟩
          exact ⟨(hstep_pres mid b h2).1.trans (ih a mid h1).1,
                 (hstep_pres mid b h2).2.1.trans (ih a mid h1).2.1,
                 (hstep_pres mid b h2).2.2.trans (ih a mid h1).2.2⟩
      exact hre st _ _ hex
    exact hinv r3 r5 s4 s5 st5 he6
  rcases exec_lift_clearBin tmpT (by rw [hlen5]; exact hblen) hsp5 htmp5 (r := r5) with
    ⟨s6, st6, he7, htmp6, hm7, hsp6⟩
  have hs6_in : s6.inPos = 0 := hm7.1.trans hs5_in0
  have hs6_t : HasCfgWordAt s6 t w :=
    ⟨(hm7.2 t hne).2.trans ((hs5_oth t hne).2.trans ht4.1),
     (hm7.2 t hne).1.trans ((hs5_oth t hne).1.trans ht4.2)⟩
  have hmod_all : OnlyModifies₂ t tmpT st s6 := by
    refine ⟨hs6_in.trans hin0.symm, fun j h1 h2 ↦ ?_⟩
    have ha := hm7.2 j h2
    have hb' := hs5_oth j h2
    have hc := hm5.2 j h1 h2
    have hd := hm4.2 j h2
    have he := hs2_oth j h2
    have hf := hm1.2 j h1 h2
    exact ⟨ha.1.trans (hb'.1.trans (hc.1.trans (hd.1.trans (he.1.trans hf.1)))),
           ha.2.trans (hb'.2.trans (hc.2.trans (hd.2.trans (he.2.trans hf.2))))⟩
  exact ⟨r5, s6, _, he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq he7))))),
    hr5_inv.1.trans hr2_inv.1, hr5_inv.2.1.trans hr2_inv.2, hr5_inv.2.2,
    hs6_in, hs6_t, htmp6, hmod_all, hsp6⟩

private def stepLockstepAct {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) :
    RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w ↦
  match w t₁, w t₂ with
  | some (.inr c₁), some (.inr c₂) =>
      let r' : CfgReg M :=
        { r with
          h1Count := if c₁.head.isSome then satInc3 r.h1Count else r.h1Count
          h2Count := if c₂.head.isSome then satInc3 r.h2Count else r.h2Count
          q1 := match c₁.head with | some q => some q | none => r.q1
          q2 := match c₂.head with | some q => some q | none => r.q2
          w1AtHead := if c₁.head.isSome then c₁.work else r.w1AtHead
          w2AtHead := if c₁.head.isSome then c₂.work else r.w2AtHead
          workAgree := r.workAgree && (c₁.head.isSome || decide (c₁.work = c₂.work))
          headRel := headRelStep r.headRel c₁.head.isSome c₂.head.isSome
          inEq := r.inEq && (c₁.inBit == c₂.inBit)
          inSuccOk := r.inSuccOk && (c₂.inBit == xor c₁.inBit r.inSuccCarry)
          inSuccCarry := c₁.inBit && r.inSuccCarry
          inPredOk := r.inPredOk && (c₁.inBit == xor c₂.inBit r.inPredCarry)
          inPredCarry := c₂.inBit && r.inPredCarry
          inZero1 := r.inZero1 && !c₁.inBit
          inZero2 := r.inZero2 && !c₂.inBit }
      (r', w, .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay)
  | _, _ => (r, w, .stay, fun _ ↦ .stay)

private noncomputable def stepDecideAct {M : SpaceTM Bool} {k : ℕ} :
    RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w ↦ by
  classical
  let ok : Bool :=
    r.in1Valid && r.in2Valid && decide (r.h1Count = 1) && decide (r.h2Count = 1) && r.workAgree &&
      match r.q1, r.q2 with
      | some q₁, some q₂ =>
          decide (q₁ ∉ M.accept ∧ q₁ ∉ M.reject) &&
            decide (∃ dIn dW : HeadMove,
              M.trans q₁ r.inSym r.w1AtHead q₂ r.w2AtHead dIn dW ∧
              r.headRel = (match dW with | .stay => 3 | .right => 4 | .left => 5) ∧
              (match dIn with
               | .stay => r.inEq = true
               | .left => (r.inZero1 && r.inZero2) = true ∨ (r.inPredOk && !r.inPredCarry) = true
               | .right =>
                   (r.inSym.isNone && r.inEq) = true ∨
                   (r.inSym.isSome && r.inSuccOk && !r.inSuccCarry) = true))
      | _, _ => false
  exact ({ r with sim := { r.sim with ok := ok } }, w, .stay, fun _ ↦ .stay)

private def stepLockstepPass {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦
      ({ r with
         h1Count := 0, h2Count := 0, q1 := none, q2 := none,
         w1AtHead := none, w2AtHead := none, workAgree := true, headRel := 0,
         inEq := true, inSuccOk := true, inSuccCarry := true,
         inPredOk := true, inPredCarry := true, inZero1 := true, inZero2 := true },
       w, .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ match w t₁ with | some (.inr _) => true | _ => false)
        (.act (stepLockstepAct t₁ t₂)))
      (.seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .left else .stay))
        (.seq (walkBackCfgSep t₁) (walkBackCfgSep t₂))))

private lemma exec_stepLockstepPass {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) (hne : t₁ ≠ t₂)
    {input : List Bool} {L bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w₁ w₂ : List (CfgCell M)}
    (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) (hb : L + 1 ≤ bound)
    (hsp : st.UsesSpace bound) (ht₁ : HasCfgWordAt st t₁ w₁) (ht₂ : HasCfgWordAt st t₂ w₂) :
    ∃ (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (stepLockstepPass t₁ t₂).Exec input (r, st)
        ({ r with
           h1Count := headCountPrefix w₁ L, h2Count := headCountPrefix w₂ L,
           q1 := headQPrefix w₁ L, q2 := headQPrefix w₂ L,
           w1AtHead := wAtHead1Prefix w₁ L, w2AtHead := wAtHead2Prefix w₁ w₂ L,
           workAgree := workAgreePrefix w₁ w₂ L, headRel := headRelPrefix w₁ w₂ L,
           inEq := inEqPrefix w₁ w₂ L,
           inSuccOk := (inSuccState w₁ w₂ L).1, inSuccCarry := (inSuccState w₁ w₂ L).2,
           inPredOk := (inSuccState w₂ w₁ L).1, inPredCarry := (inSuccState w₂ w₁ L).2,
           inZero1 := inZeroPrefix w₁ L, inZero2 := inZeroPrefix w₂ L }, st') steps bound ∧
      HasCfgWordAt st' t₁ w₁ ∧ HasCfgWordAt st' t₂ w₂ ∧
      OnlyModifies₂ t₁ t₂ st st' ∧ st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  let rAt (m : ℕ) : CfgReg M :=
    { r with
      h1Count := headCountPrefix w₁ m, h2Count := headCountPrefix w₂ m,
      q1 := headQPrefix w₁ m, q2 := headQPrefix w₂ m,
      w1AtHead := wAtHead1Prefix w₁ m, w2AtHead := wAtHead2Prefix w₁ w₂ m,
      workAgree := workAgreePrefix w₁ w₂ m, headRel := headRelPrefix w₁ w₂ m,
      inEq := inEqPrefix w₁ w₂ m,
      inSuccOk := (inSuccState w₁ w₂ m).1, inSuccCarry := (inSuccState w₁ w₂ m).2,
      inPredOk := (inSuccState w₂ w₁ m).1, inPredCarry := (inSuccState w₂ w₁ m).2,
      inZero1 := inZeroPrefix w₁ m, inZero2 := inZeroPrefix w₂ m }
  let f0 : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r' _ w' ↦
    ({ r' with
       h1Count := 0, h2Count := 0, q1 := none, q2 := none,
       w1AtHead := none, w2AtHead := none, workAgree := true, headRel := 0,
       inEq := true, inSuccOk := true, inSuccCarry := true,
       inPredOk := true, inPredCarry := true, inZero1 := true, inZero2 := true },
     w', .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay)
  let s0 := st.apply (f0.toTapeAction r)
  have hs0_w : ∀ j, s0.work j = st.work j := fun j ↦ by
    funext z; simp [s0, f0, Function.update_eq_self]
  have hs0_p1 : s0.workPos t₁ = 0 := by simp [s0, f0, ht₁.1]
  have hs0_p2 : s0.workPos t₂ = 0 := by simp [s0, f0, ht₂.1]
  have hs0_po : ∀ j, j ≠ t₁ → j ≠ t₂ → s0.workPos j = st.workPos j := fun j h1 h2 ↦ by
    simp [s0, f0, h1, h2]
  have hs0_sp : s0.UsesSpace bound := fun j ↦ by
    by_cases h1 : j = t₁
    · rw [h1]; refine ⟨by rw [hs0_p1]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp t₁).2 z hz⟩
    · by_cases h2 : j = t₂
      · rw [h2]; refine ⟨by rw [hs0_p2]; simp, fun z hz ↦ by rw [hs0_w]; exact (hsp t₂).2 z hz⟩
      · rw [hs0_w j, hs0_po j h1 h2]; exact hsp j
  have he0 : (RegProg.act f0).Exec input (r, st) (rAt 0, s0) 1 bound := RegProg.Exec.act hsp hs0_sp
  have hm0 : OnlyModifies₂ t₁ t₂ st s0 :=
    ⟨by simp [s0, f0], fun j h1 h2 ↦ ⟨hs0_w j, hs0_po j h1 h2⟩⟩
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m ≤ L,
      rs.1 = rAt m ∧ rs.2.workPos t₁ = (m : ℤ) ∧ rs.2.workPos t₂ = (m : ℤ) ∧
      rs.2.work t₁ = encodeCfgWord w₁ ∧ rs.2.work t₂ = encodeCfgWord w₂ ∧
      OnlyModifies₂ t₁ t₂ s0 rs.2 ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (L - (rs.2.workPos t₁).toNat)
  have hloop_step : ∀ rs, Inv rs →
      (match (fun j ↦ rs.2.work j (rs.2.workPos j)) t₁ with
        | some (.inr _) => true | _ => false) = true →
      ∃ rs' steps, (RegProg.act (stepLockstepAct t₁ t₂)).Exec input rs rs' steps bound ∧
        Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r1, s1⟩ ⟨m, hm, hr1, hp1, hp2, hw1, hw2, hm1, hsp1⟩ hcond
    dsimp only at hr1 hp1 hp2 hw1 hw2 hm1 hsp1 hcond
    by_cases hlt : m < L
    · have hlt₁ : m < w₁.length := by omega
      have hlt₂ : m < w₂.length := by omega
      have hread₁ : s1.work t₁ (s1.workPos t₁) = some (.inr (w₁[m]'hlt₁)) := by
        rw [hp1, hw1]; exact encodeCfgWord_nat w₁ hlt₁
      have hread₂ : s1.work t₂ (s1.workPos t₂) = some (.inr (w₂[m]'hlt₂)) := by
        rw [hp2, hw2]; exact encodeCfgWord_nat w₂ hlt₂
      have hact_rw : stepLockstepAct t₁ t₂ r1 (input[s1.inPos]?)
            (fun j ↦ s1.work j (s1.workPos j)) =
          (rAt (m + 1), fun j ↦ s1.work j (s1.workPos j), .stay,
           fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay) := by
        dsimp only [stepLockstepAct]
        rw [hread₁, hread₂]
        refine Prod.ext ?_ rfl
        rw [hr1]
        have hg₁ : w₁[m]? = some (w₁[m]'hlt₁) := List.getElem?_eq_getElem hlt₁
        have hg₂ : w₂[m]? = some (w₂[m]'hlt₂) := List.getElem?_eq_getElem hlt₂
        simp only [rAt, headCountPrefix_succ, headQPrefix_succ, wAtHead1Prefix_succ,
          wAtHead2Prefix_succ, workAgreePrefix_succ, headRelPrefix_succ, inEqPrefix_succ,
          inSuccState_succ, inZeroPrefix_succ, hg₁, hg₂]
        rfl
      let s2 := s1.apply ((stepLockstepAct t₁ t₂).toTapeAction r1)
      have hs2_w : ∀ j, s2.work j = s1.work j := fun j ↦ by
        funext z
        simp [s2, TapeState.apply_work, RegTapeAction.toTapeAction_apply, hact_rw,
          Function.update_eq_self]
      have hs2_p1 : s2.workPos t₁ = ((m + 1 : ℕ) : ℤ) := by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hp1]
      have hs2_p2 : s2.workPos t₂ = ((m + 1 : ℕ) : ℤ) := by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, hp2]
      have hs2_po : ∀ j, j ≠ t₁ → j ≠ t₂ → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
        simp [s2, TapeState.apply_workPos, RegTapeAction.toTapeAction_apply, hact_rw, h1, h2]
      have hs2_sp : s2.UsesSpace bound := fun j ↦ by
        by_cases h1 : j = t₁
        · rw [h1]; refine ⟨by rw [hs2_p1, abs_le]; constructor <;> omega,
            fun z hz ↦ by rw [hs2_w]; exact (hsp1 t₁).2 z hz⟩
        · by_cases h2 : j = t₂
          · rw [h2]; refine ⟨by rw [hs2_p2, abs_le]; constructor <;> omega,
              fun z hz ↦ by rw [hs2_w]; exact (hsp1 t₂).2 z hz⟩
          · rw [hs2_w j, hs2_po j h1 h2]; exact hsp1 j
      have hm2 : OnlyModifies₂ t₁ t₂ s1 s2 :=
        ⟨by simp [s2, TapeState.apply_inPos, RegTapeAction.toTapeAction_apply, hact_rw],
         fun j h1 h2 ↦ ⟨hs2_w j, hs2_po j h1 h2⟩⟩
      have he2 : (RegProg.act (stepLockstepAct t₁ t₂)).Exec input (r1, s1)
          (rAt (m + 1), s2) 1 bound := by
        simpa [hact_rw] using RegProg.Exec.act (f := stepLockstepAct t₁ t₂) (r := r1) hsp1 hs2_sp
      exact ⟨(rAt (m + 1), s2), 1, he2,
        ⟨m + 1, by omega, rfl, hs2_p1, hs2_p2, (hs2_w t₁).trans hw1, (hs2_w t₂).trans hw2,
          hm1.trans hm2, hs2_sp⟩,
        by dsimp only [Φ]; rw [hp1, hs2_p1]; omega⟩
    · have hmeq : m = L := by omega
      have hread₁ : s1.work t₁ (s1.workPos t₁) = some (.inl .sep) := by
        rw [hp1, hw1, hmeq, ← hw₁, encodeCfgWord_sep_right]
      rw [hread₁] at hcond; cases hcond
  have hInv0 : Inv (rAt 0, s0) :=
    ⟨0, Nat.zero_le _, rfl, hs0_p1, hs0_p2, (hs0_w t₁).trans ht₁.2, (hs0_w t₂).trans ht₂.2,
      OnlyModifies₂.refl t₁ t₂ s0, hs0_sp⟩
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        match w' t₁ with | some (.inr _) => true | _ => false)
      (body := RegProg.act (stepLockstepAct t₁ t₂))
      Inv Φ (fun _ hI ↦ by rcases hI with ⟨_, _, _, _, _, _, _, _, hsp'⟩; exact hsp')
      hloop_step (2 * L) (rAt 0, s0) (by simp [Φ, hs0_p1]) hInv0 with
    ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hr1, hp1, hp2, hw1, hw2, hm1, hsp1⟩, hfalse1, _⟩
  dsimp only at hr1 hp1 hp2 hw1 hw2 hm1 hsp1 hfalse1
  have hm_end : m = L := by
    by_contra hne_m
    have hlt : m < w₁.length := by omega
    have hread : s1.work t₁ (s1.workPos t₁) = some (.inr (w₁[m]'hlt)) := by
      rw [hp1, hw1]; exact encodeCfgWord_nat w₁ hlt
    rw [hread] at hfalse1; cases hfalse1
  rw [hm_end] at hr1 hp1 hp2
  let fBack : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
    fun r' _ w' ↦ (r', w', .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .left else .stay)
  let s2 := s1.apply (fBack.toTapeAction r1)
  have hs2_w : ∀ j, s2.work j = s1.work j := fun j ↦ by
    funext z; simp [s2, fBack, Function.update_eq_self]
  have hs2_p1 : s2.workPos t₁ = (L : ℤ) - 1 := by simp [s2, fBack, hp1]; ring
  have hs2_p2 : s2.workPos t₂ = (L : ℤ) - 1 := by simp [s2, fBack, hp2]; ring
  have hs2_po : ∀ j, j ≠ t₁ → j ≠ t₂ → s2.workPos j = s1.workPos j := fun j h1 h2 ↦ by
    simp [s2, fBack, h1, h2]
  have hs2_sp : s2.UsesSpace bound := fun j ↦ by
    by_cases h1 : j = t₁
    · rw [h1]; refine ⟨by rw [hs2_p1, abs_le]; constructor <;> omega,
        fun z hz ↦ by rw [hs2_w]; exact (hsp1 t₁).2 z hz⟩
    · by_cases h2 : j = t₂
      · rw [h2]; refine ⟨by rw [hs2_p2, abs_le]; constructor <;> omega,
          fun z hz ↦ by rw [hs2_w]; exact (hsp1 t₂).2 z hz⟩
      · rw [hs2_w j, hs2_po j h1 h2]; exact hsp1 j
  have he2 : (RegProg.act fBack).Exec input (r1, s1) (r1, s2) 1 bound :=
    RegProg.Exec.act hsp1 hs2_sp
  have hm2 : OnlyModifies₂ t₁ t₂ s1 s2 :=
    ⟨by simp [s2, fBack], fun j h1 h2 ↦ ⟨hs2_w j, hs2_po j h1 h2⟩⟩
  rcases exec_walkBackCfgSep t₁ hb1 hs2_sp (encodeCfgWord w₁) ((hs2_w t₁).trans hw1)
      (encodeCfgWord_sep_left w₁) hs2_p1
      (fun d hd ↦ encodeCfgWord_ne_sep w₁ (by omega)) (by omega) (r := r1) with
    ⟨s3, st3, he3, hp3, hw3, hm3, hsp3⟩
  have hs3_p2 : s3.workPos t₂ = (L : ℤ) - 1 := (hm3.2 t₂ hne.symm).2.trans hs2_p2
  have hs3_w2 : s3.work t₂ = encodeCfgWord w₂ := (hm3.2 t₂ hne.symm).1.trans ((hs2_w t₂).trans hw2)
  rcases exec_walkBackCfgSep t₂ hb1 hsp3 (encodeCfgWord w₂) hs3_w2
      (encodeCfgWord_sep_left w₂) hs3_p2
      (fun d hd ↦ encodeCfgWord_ne_sep w₂ (by omega)) (by omega) (r := r1) with
    ⟨s4, st4, he4, hp4, hw4, hm4, hsp4⟩
  have hs4_p1 : s4.workPos t₁ = -1 := (hm4.2 t₁ hne).2.trans hp3
  have hs4_w1 : s4.work t₁ = encodeCfgWord w₁ := (hm4.2 t₁ hne).1.trans hw3
  refine ⟨s4, 1 + (st1 + (1 + (st3 + st4))), ?_, ⟨hs4_p1, hs4_w1⟩, ⟨hp4, hw4⟩,
    hm0.trans (hm1.trans (hm2.trans (hm3.onlyModifies₂_left.trans hm4.onlyModifies₂_right))),
    hsp4⟩
  simpa [stepLockstepPass, hr1, rAt] using he0.seq (he1.seq (he2.seq (he3.seq he4)))

/-! ### Section 3: Subroutine 7 (`checkEqOrStepCfgWord`) -/

/-- Subroutine 7: Equality-or-transition verifier on fenced configuration words `t₁, t₂` given
`nT` holding `natToBits input.length`, empty scratch binary tape `tmpT`, and `inPos = 0`.
Sets `r.sim.ok := decide (w₁ = w₂ ∨ (wordDigraph M input s).Adj u₁ u₂)` and restores `inPos = 0`
and all tape contents. -/
noncomputable def checkEqOrStepCfgWord {M : SpaceTM Bool} {k : ℕ}
    (nT tmpT t₁ t₂ : Fin k) : RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (eqCfgWord t₁ t₂)
    (.ite (fun r _ _ ↦ r.sim.ok) .skip
      (.seq (scanBitLeHeadPass nT t₁)
        (.seq (.act fun r _ w ↦ ({ r with in1Valid := !r.sim.carry }, w, .stay, fun _ ↦ .stay))
          (.seq (scanBitLeHeadPass nT t₂)
            (.seq (.act fun r _ w ↦ ({ r with in2Valid := !r.sim.carry }, w, .stay, fun _ ↦ .stay))
              (.seq (.ite (fun r _ _ ↦ r.in1Valid) (readInputAtWord t₁ tmpT) .skip)
                (.seq (stepLockstepPass t₁ t₂)
                  (.act stepDecideAct))))))))

@[simp] lemma checkEqOrStepCfgWord_entry_isSome {M : SpaceTM Bool} {k : ℕ}
    (nT tmpT t₁ t₂ : Fin k) :
    (checkEqOrStepCfgWord (M := M) nT tmpT t₁ t₂).entry.isSome = true := by
  simp only [checkEqOrStepCfgWord]; rfl

/-- Exact execution correctness of `checkEqOrStepCfgWord`: sets `r'.sim.ok` to the decidable truth
value of `w₁ = w₂ ∨ (wordDigraph M input s).Adj (cfgWordToFin M w₁ hw₁) (cfgWordToFin M w₂ hw₂)`,
restores `inPos = 0`, preserves `nT`, `tmpT`, `t₁`, `t₂`, and leaves every other tape untouched. -/
theorem exec_checkEqOrStepCfgWord {M : SpaceTM Bool} {k : ℕ} (nT tmpT t₁ t₂ : Fin k)
    (hne_nt1 : nT ≠ t₁) (hne_nt2 : nT ≠ t₂) (hne_m1 : t₁ ≠ tmpT) (hne_12 : t₁ ≠ t₂)
    (hne_nm : nT ≠ tmpT) (hne_m2 : tmpT ≠ t₂)
    {input : List Bool} {s bound : ℕ} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {w₁ w₂ : List (CfgCell M)}
    (hw₁ : w₁.length = 2 * s + 1) (hw₂ : w₂.length = 2 * s + 1)
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hb : 2 * s + 2 ≤ bound)
    (hsp : st.UsesSpace bound) (hin0 : st.inPos = 0)
    (hn : HasSimBinAt st nT (natToBits input.length)) (htmp : HasSimBinAt st tmpT [])
    (ht₁ : HasCfgWordAt st t₁ w₁) (ht₂ : HasCfgWordAt st t₂ w₂) :
    ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (steps : ℕ),
      (checkEqOrStepCfgWord nT tmpT t₁ t₂).Exec input (r, st) (r', st') steps bound ∧
      r'.sim.ok = (by
        classical
        exact decide (w₁ = w₂ ∨
          (wordDigraph M input s).Adj (cfgWordToFin M w₁ hw₁) (cfgWordToFin M w₂ hw₂))) ∧
      st'.inPos = 0 ∧ HasSimBinAt st' nT (natToBits input.length) ∧ HasSimBinAt st' tmpT [] ∧
      HasCfgWordAt st' t₁ w₁ ∧ HasCfgWordAt st' t₂ w₂ ∧
      (∀ j : Fin k, j ≠ nT → j ≠ tmpT → j ≠ t₁ → j ≠ t₂ →
        st'.work j = st.work j ∧ st'.workPos j = st.workPos j) ∧
      st'.UsesSpace bound := by
  classical
  have hbw : w₁.length + 1 ≤ bound := by omega
  rcases exec_eqCfgWord t₁ t₂ hne_12 (hw₁.trans hw₂.symm) hbw hsp ht₁ ht₂ (r := r) with
    ⟨s1, st1, he1, hs1_eq⟩
  cases hs1_eq
  let r1 : CfgReg M := { r with sim := { r.sim with ok := decide (w₁ = w₂) } }
  by_cases heq : w₁ = w₂
  · have hok1 : r1.sim.ok = true := by simp [r1, heq]
    have he_ite := RegProg.Exec.ite_true
      (cond := fun (r' : CfgReg M) (_ : Option Bool) (_ : Fin k → Option (CfgSym M)) ↦ r'.sim.ok)
      (p₂ := .seq (scanBitLeHeadPass nT t₁)
        (.seq (.act fun r _ w ↦ ({ r with in1Valid := !r.sim.carry }, w, .stay, fun _ ↦ .stay))
          (.seq (scanBitLeHeadPass nT t₂)
            (.seq (.act fun r _ w ↦ ({ r with in2Valid := !r.sim.carry }, w, .stay, fun _ ↦ .stay))
              (.seq (.ite (fun r _ _ ↦ r.in1Valid) (readInputAtWord t₁ tmpT) .skip)
                (.seq (stepLockstepPass t₁ t₂) (.act stepDecideAct)))))))
      hsp hok1 (RegProg.Exec.skip (input := input) (rs := (r1, st)) (bound := bound))
    exact ⟨r1, st, _, he1.seq he_ite, by simp [r1, heq], hin0, hn, htmp, ht₁, ht₂,
      fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩, hsp⟩
  · have hok1 : r1.sim.ok = false := by simp [r1, heq]
    rcases exec_scanBitLeHeadPass nT t₁ hne_nt1 hw₁ hlog hb hsp hn ht₁ (r := r1) with
      ⟨s2, st2, he2, hn2, ht2_1, hm2, hsp2⟩
    have hs2_in : s2.inPos = 0 := hm2.1.trans hin0
    have hs2_tmp : HasSimBinAt s2 tmpT [] :=
      ⟨(hm2.2 tmpT hne_nm.symm hne_m1.symm).2.trans htmp.1,
       (hm2.2 tmpT hne_nm.symm hne_m1.symm).1.trans htmp.2⟩
    have hs2_t2 : HasCfgWordAt s2 t₂ w₂ :=
      ⟨(hm2.2 t₂ hne_nt2.symm hne_12.symm).2.trans ht₂.1,
       (hm2.2 t₂ hne_nt2.symm hne_12.symm).1.trans ht₂.2⟩
    let r2 : CfgReg M :=
      { r1 with
        sim := { r1.sim with
          carry := bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) }
        h1Count := headCountPrefix w₁ (2 * s + 1)
        q1 := headQPrefix w₁ (2 * s + 1) }
    let r2' : CfgReg M := { r2 with in1Valid := !r2.sim.carry }
    let fLat1 : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
      fun r' _ w' ↦ ({ r' with in1Valid := !r'.sim.carry }, w', .stay, fun _ ↦ .stay)
    have hs2_app : s2.apply (fLat1.toTapeAction r2) = s2 := by
      apply TapeState.ext
      · simp [fLat1]
      · funext j z; simp [fLat1, Function.update_eq_self]
      · funext j; simp [fLat1]
    have he3 : (RegProg.act fLat1).Exec input (r2, s2) (r2', s2) 1 bound := by
      simpa [fLat1, r2', hs2_app] using
        RegProg.Exec.act (f := fLat1) (r := r2) hsp2 (hs2_app.symm ▸ hsp2)
    rcases exec_scanBitLeHeadPass nT t₂ hne_nt2 hw₂ hlog hb hsp2 hn2 hs2_t2 (r := r2') with
      ⟨s3, st3, he4, hn3, ht3_2, hm4, hsp3⟩
    have hs3_in : s3.inPos = 0 := hm4.1.trans hs2_in
    have hs3_tmp : HasSimBinAt s3 tmpT [] :=
      ⟨(hm4.2 tmpT hne_nm.symm hne_m2).2.trans hs2_tmp.1,
       (hm4.2 tmpT hne_nm.symm hne_m2).1.trans hs2_tmp.2⟩
    have hs3_t1 : HasCfgWordAt s3 t₁ w₁ :=
      ⟨(hm4.2 t₁ hne_nt1.symm hne_12).2.trans ht2_1.1,
       (hm4.2 t₁ hne_nt1.symm hne_12).1.trans ht2_1.2⟩
    let r3 : CfgReg M :=
      { r2' with
        sim := { r2'.sim with
          carry := bitGtPrefix (w₂.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) }
        h1Count := headCountPrefix w₂ (2 * s + 1)
        q1 := headQPrefix w₂ (2 * s + 1) }
    let r3' : CfgReg M := { r3 with in2Valid := !r3.sim.carry }
    let fLat2 : RegTapeAction (CfgReg M) k Bool (CfgSym M) :=
      fun r' _ w' ↦ ({ r' with in2Valid := !r'.sim.carry }, w', .stay, fun _ ↦ .stay)
    have hs3_app : s3.apply (fLat2.toTapeAction r3) = s3 := by
      apply TapeState.ext
      · simp [fLat2]
      · funext j z; simp [fLat2, Function.update_eq_self]
      · funext j; simp [fLat2]
    have he5 : (RegProg.act fLat2).Exec input (r3, s3) (r3', s3) 1 bound := by
      simpa [fLat2, r3', hs3_app] using
        RegProg.Exec.act (f := fLat2) (r := r3) hsp3 (hs3_app.symm ▸ hsp3)
    have hbranch_in : ∃ (r4 : CfgReg M) (s4 : TapeState k Bool (CfgSym M) input) (st4 : ℕ),
        (RegProg.ite (fun (r' : CfgReg M) _ _ ↦ r'.in1Valid)
          (readInputAtWord t₁ tmpT) .skip).Exec input (r3', s3) (r4, s4) st4 bound ∧
        r4.in1Valid = r3'.in1Valid ∧ r4.in2Valid = r3'.in2Valid ∧
        (r3'.in1Valid = true → r4.inSym = input[bitsVal (w₁.map CfgCell.inBit)]?) ∧
        s4.inPos = 0 ∧ HasSimBinAt s4 nT (natToBits input.length) ∧ HasSimBinAt s4 tmpT [] ∧
        HasCfgWordAt s4 t₁ w₁ ∧ HasCfgWordAt s4 t₂ w₂ ∧
        OnlyModifies₂ t₁ tmpT s3 s4 ∧ s4.UsesSpace bound := by
      by_cases hv1 : r3'.in1Valid = true
      · have hgt1 : bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) =
        false := by
          simpa [r3', r3, r2', r2] using hv1
        have hinLe : bitsVal (w₁.map CfgCell.inBit) ≤ input.length := by
          have h := bitsVal_le_iff_bitGtPrefix_false (w₁.map CfgCell.inBit) (natToBits input.length)
            (by simp [hw₁]) (length_natToBits_le_of_clog hlog)
          rw [bitsVal_natToBits] at h
          exact h.mpr hgt1
        rcases exec_readInputAtWord t₁ tmpT hne_m1 hs3_in hinLe (by omega) hsp3 hs3_t1 hs3_tmp
            (r := r3') with ⟨r4, s4, st4, he6, hv1', hv2', hsym', hs4_in, ht4_1, htmp4, hm6, hsp4⟩
        refine ⟨r4, s4, _, RegProg.Exec.ite_true hsp3 hv1 he6, hv1', hv2', fun _ ↦ hsym', hs4_in,
          ⟨(hm6.2 nT hne_nt1 hne_nm).2.trans hn3.1, (hm6.2 nT hne_nt1 hne_nm).1.trans hn3.2⟩,
          htmp4, ht4_1,
          ⟨(hm6.2 t₂ hne_12.symm hne_m2.symm).2.trans ht3_2.1,
           (hm6.2 t₂ hne_12.symm hne_m2.symm).1.trans ht3_2.2⟩, hm6, hsp4⟩
      · have hv1f : r3'.in1Valid = false := Bool.eq_false_iff.mpr hv1
        exact ⟨r3', s3, _, RegProg.Exec.ite_false hsp3 hv1f RegProg.Exec.skip, rfl, rfl,
          fun h ↦ absurd h hv1, hs3_in, hn3, hs3_tmp, hs3_t1, ht3_2,
          OnlyModifies₂.refl t₁ tmpT s3, hsp3⟩
    rcases hbranch_in with
      ⟨r4, s4, st4, he6, hr4_v1, hr4_v2, hr4_sym, hs4_in, hn4, htmp4, ht4_1, ht4_2, hm6, hsp4⟩
    rcases exec_stepLockstepPass t₁ t₂ hne_12 hw₁ hw₂ hb hsp4 ht4_1 ht4_2 (r := r4) with
      ⟨s5, st5, he7, ht5_1, ht5_2, hm7, hsp5⟩
    set r5 : CfgReg M :=
      { r4 with
        h1Count := headCountPrefix w₁ (2 * s + 1), h2Count := headCountPrefix w₂ (2 * s + 1),
        q1 := headQPrefix w₁ (2 * s + 1), q2 := headQPrefix w₂ (2 * s + 1),
        w1AtHead := wAtHead1Prefix w₁ (2 * s + 1), w2AtHead := wAtHead2Prefix w₁ w₂ (2 * s + 1),
        workAgree := workAgreePrefix w₁ w₂ (2 * s + 1), headRel := headRelPrefix w₁ w₂ (2 * s + 1),
        inEq := inEqPrefix w₁ w₂ (2 * s + 1),
        inSuccOk := (inSuccState w₁ w₂ (2 * s + 1)).1,
        inSuccCarry := (inSuccState w₁ w₂ (2 * s + 1)).2,
        inPredOk := (inSuccState w₂ w₁ (2 * s + 1)).1,
        inPredCarry := (inSuccState w₂ w₁ (2 * s + 1)).2,
        inZero1 := inZeroPrefix w₁ (2 * s + 1), inZero2 := inZeroPrefix w₂ (2 * s + 1) }
    have hs5_app : s5.apply (stepDecideAct.toTapeAction r5) = s5 := by
      apply TapeState.ext
      · simp [stepDecideAct]
      · funext j z; simp [stepDecideAct, Function.update_eq_self]
      · funext j; simp [stepDecideAct]
    let okFin : Bool :=
      r5.in1Valid && r5.in2Valid && decide (r5.h1Count = 1) && decide (r5.h2Count = 1) &&
        r5.workAgree &&
        match r5.q1, r5.q2 with
        | some q₁, some q₂ =>
            decide (q₁ ∉ M.accept ∧ q₁ ∉ M.reject) &&
              decide (∃ dIn dW : HeadMove,
                M.trans q₁ r5.inSym r5.w1AtHead q₂ r5.w2AtHead dIn dW ∧
                r5.headRel = (match dW with | .stay => 3 | .right => 4 | .left => 5) ∧
                (match dIn with
                 | .stay => r5.inEq = true
                 | .left => (r5.inZero1 && r5.inZero2) = true ∨
                     (r5.inPredOk && !r5.inPredCarry) = true
                 | .right =>
                     (r5.inSym.isNone && r5.inEq) = true ∨
                     (r5.inSym.isSome && r5.inSuccOk && !r5.inSuccCarry) = true))
        | _, _ => false
    let rFin : CfgReg M := { r5 with sim := { r5.sim with ok := okFin } }
    have he8 : (RegProg.act stepDecideAct).Exec input (r5, s5) (rFin, s5) 1 bound := by
      have hact := RegProg.Exec.act (f := stepDecideAct) (r := r5) hsp5 (hs5_app.symm ▸ hsp5)
      simpa [stepDecideAct, rFin, okFin, hs5_app] using hact
    have hok_eq : okFin =
        decide (w₁ = w₂ ∨
          (wordDigraph M input s).Adj (cfgWordToFin M w₁ hw₁) (cfgWordToFin M w₂ hw₂)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, heq, false_or]
      rw [adj_wordDigraph_iff_prefix w₁ w₂ hw₁ hw₂ hlog]
      have hv1_eq : r5.in1Valid =
          !bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) := by
        change r4.in1Valid = _; exact hr4_v1
      have hv2_eq : r5.in2Valid =
          !bitGtPrefix (w₂.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) := by
        change r4.in2Valid = _; exact hr4_v2
      have hsym_of : bitGtPrefix (w₁.map CfgCell.inBit) (natToBits input.length) (2 * s + 1) =
          false → r5.inSym = input[bitsVal (w₁.map CfgCell.inBit)]? := fun hgt1 ↦ by
        change r4.inSym = _
        apply hr4_sym
        rw [← hr4_v1]; change r5.in1Valid = true; rw [hv1_eq, hgt1]; rfl
      have hok_split : okFin = true ↔
          r5.in1Valid = true ∧ r5.in2Valid = true ∧ r5.h1Count = 1 ∧ r5.h2Count = 1 ∧
          r5.workAgree = true ∧
          ∃ q₁ q₂ : M.Q, r5.q1 = some q₁ ∧ r5.q2 = some q₂ ∧
            q₁ ∉ M.accept ∧ q₁ ∉ M.reject ∧
            ∃ dIn dW : HeadMove,
              M.trans q₁ r5.inSym r5.w1AtHead q₂ r5.w2AtHead dIn dW ∧
              r5.headRel = (match dW with | .stay => 3 | .right => 4 | .left => 5) ∧
              (match dIn with
               | .stay => r5.inEq = true
               | .left => (r5.inZero1 && r5.inZero2) = true ∨
                   (r5.inPredOk && !r5.inPredCarry) = true
               | .right =>
                   (r5.inSym.isNone && r5.inEq) = true ∨
                   (r5.inSym.isSome && r5.inSuccOk && !r5.inSuccCarry) = true) := by
        dsimp only [okFin]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
          refine ⟨h1, h2, h3, h4, h5, ?_⟩
          cases hq1 : r5.q1 with
          | none => rw [hq1] at h6; cases h6
          | some q₁ =>
            cases hq2 : r5.q2 with
            | none => rw [hq1, hq2] at h6; cases h6
            | some q₂ =>
              rw [hq1, hq2, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h6
              exact ⟨q₁, q₂, rfl, rfl, h6.1.1, h6.1.2, h6.2⟩
        · rintro ⟨h1, h2, h3, h4, h5, q₁, q₂, hq1, hq2, hna, hnr, htr⟩
          refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩
          rw [hq1, hq2, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨⟨hna, hnr⟩, htr⟩
      rw [hok_split, hv1_eq, hv2_eq, Bool.not_eq_true', Bool.not_eq_true']
      constructor
      · rintro ⟨hgt1, hgt2, hc1, hc2, hwa, q₁, q₂, hq1, hq2, hna, hnr, dIn, dW, htr, hrel, hmv⟩
        have hsym := hsym_of hgt1
        rw [hsym] at htr hmv
        exact ⟨hgt1, hgt2, hc1, hc2, hwa, q₁, q₂, hq1, hq2, hna, hnr, dIn, dW, htr, hrel, hmv⟩
      · rintro ⟨hgt1, hgt2, hc1, hc2, hwa, q₁, q₂, hq1, hq2, hna, hnr, dIn, dW, htr, hrel, hmv⟩
        have hsym := hsym_of hgt1
        refine ⟨hgt1, hgt2, hc1, hc2, hwa, q₁, q₂, hq1, hq2, hna, hnr, dIn, dW, ?_, hrel, ?_⟩
        · rw [hsym]; exact htr
        · rw [hsym]; exact hmv
    have he_body := he2.seq (he3.seq (he4.seq (he5.seq (he6.seq (he7.seq he8)))))
    have he_ite := RegProg.Exec.ite_false
      (cond := fun (r' : CfgReg M) (_ : Option Bool) (_ : Fin k → Option (CfgSym M)) ↦ r'.sim.ok)
      (p₁ := .skip) hsp hok1 he_body
    refine ⟨rFin, s5, _, he1.seq he_ite, hok_eq, hm7.1.trans hs4_in,
      ⟨(hm7.2 nT hne_nt1 hne_nt2).2.trans hn4.1, (hm7.2 nT hne_nt1 hne_nt2).1.trans hn4.2⟩,
      ⟨(hm7.2 tmpT hne_m1.symm hne_m2).2.trans htmp4.1,
       (hm7.2 tmpT hne_m1.symm hne_m2).1.trans htmp4.2⟩,
      ht5_1, ht5_2, fun j h1 h2 h3 h4 ↦ ?_, hsp5⟩
    have ha := hm7.2 j h3 h4
    have hb' := hm6.2 j h3 h2
    have hc := hm4.2 j h1 h4
    have hd := hm2.2 j h1 h3
    exact ⟨ha.1.trans (hb'.1.trans (hc.1.trans hd.1)),
           ha.2.trans (hb'.2.trans (hc.2.trans hd.2))⟩

end PaperLib.Computability.SchaeferHolantKernel
