module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.Complexity.SpaceComplexity
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized `RegProg` Loop Combinators and Constructible Time/Space Bounds

Formalization under standard Lean axioms of verified `RegProg` loop combinators (`seqN`,
`scanInputToCount`, `countDownLoop`), space- and time-constructibility predicates
(`IsSpaceConstructible`, `IsTimeConstructible`), and concrete constructibility witnesses for
`n + 2`, `(n + 2)^2`, and `(n + 2)^3`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.seqN`,
  `PaperLib.Computability.SchaeferHolantKernel.scanInputToCount`,
  `PaperLib.Computability.SchaeferHolantKernel.countDownLoop`: amortized `RegProg` combinators.
- `PaperLib.Computability.SchaeferHolantKernel.IsSpaceConstructible`,
  `PaperLib.Computability.SchaeferHolantKernel.IsTimeConstructible`: constructible bounds.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_seqN`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_scanInputToCount`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_countDownLoop`: step-bounded combinator
  theorems.
- `PaperLib.Computability.SchaeferHolantKernel.isSpaceConstructible_succ`,
  `PaperLib.Computability.SchaeferHolantKernel.isSpaceConstructible_sq_succ`,
  `PaperLib.Computability.SchaeferHolantKernel.isTimeConstructible_cube_succ`: concrete
  constructibility theorems.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- R. E. Stearns, J. Hartmanis, and P. M. Lewis, *Hierarchies of memory limited computations*,
  IEEE Conf. Record Switching Circuit Theory and Logical Design (1965), 179–190,
  doi:10.1109/FOCS.1965.11.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 2: Amortized `RegProg` Combinators -/

/-- Bounded `n`-fold sequential repetition of a `RegProg` action. -/
@[expose] def seqN {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v} :
    ℕ → RegProg σ k αΓ Γ → RegProg σ k αΓ Γ
  | 0, _ => .skip
  | m + 1, p => .seq p (seqN m p)

@[simp, grind =] lemma seqN_zero {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (p : RegProg σ k αΓ Γ) : seqN 0 p = .skip := rfl

@[simp, grind =] lemma seqN_succ {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v} (m : ℕ)
    (p : RegProg σ k αΓ Γ) : seqN (m + 1) p = .seq p (seqN m p) := rfl

lemma seqN_entry_zero {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v} (p : RegProg σ k αΓ Γ) :
    (seqN 0 p).entry = none := rfl

/-- Execute `seqN m p` across an invariant `Inv : ℕ → RegState → Prop`. -/
theorem exec_seqN {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (m : ℕ) (p : RegProg σ k αΓ Γ) {input : List αΓ} {bound tStep : ℕ}
    (Inv : ℕ → RegState σ k αΓ Γ input → Prop)
    (hstep : ∀ i < m, ∀ rs, Inv i rs →
      ∃ rs' steps, p.Exec input rs rs' steps bound ∧ Inv (i + 1) rs' ∧ steps ≤ tStep) :
    ∀ rs₀, Inv 0 rs₀ →
      ∃ rs₁ steps, (seqN m p).Exec input rs₀ rs₁ steps bound ∧ Inv m rs₁ ∧
        steps ≤ m * tStep := by
  have hgen : ∀ d ≤ m, ∀ rs, Inv (m - d) rs →
      ∃ rs' steps, (seqN d p).Exec input rs rs' steps bound ∧ Inv m rs' ∧
        steps ≤ d * tStep := by
    intro d hd
    induction d with
    | zero =>
      intro rs hrs
      exact ⟨rs, 0, RegProg.Exec.skip, by simpa using hrs, by simp⟩
    | succ d ih =>
      intro rs hrs
      have hlt : m - (d + 1) < m := by omega
      rcases hstep (m - (d + 1)) hlt rs hrs with ⟨rs1, s1, he1, hinv1, hs1⟩
      have heq : m - (d + 1) + 1 = m - d := by omega
      rw [heq] at hinv1
      rcases ih (by omega) rs1 hinv1 with ⟨rs2, s2, he2, hinv2, hs2⟩
      refine ⟨rs2, s1 + s2, he1.seq he2, hinv2, ?_⟩
      have : (d + 1) * tStep = d * tStep + tStep := by ring
      omega
  intro rs₀ hrs₀
  exact hgen m le_rfl rs₀ (by simpa using hrs₀)

/-- Scan read-only input left-to-right from `0` and accumulate its length `x.length` on tape `i`
in open binary coding `HasBinAt · i (natToBits x.length)`. -/
@[expose] def scanInputToCount {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (initSepBin i)
    (.whileLoop (fun _ a _ ↦ a.isSome)
      (.seq (incBin i) (.act fun r _ w ↦ (r, w, .right, fun _ ↦ .stay))))

@[simp] lemma scanInputToCount_entry {k : ℕ} (i : Fin k) :
    (scanInputToCount i).entry = some (.inl (.inl ())) := rfl

private lemma nat_clog_two_mono {a b : ℕ} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  Nat.clog_mono_right 2 h

/-- Correctness and amortized step bound for `scanInputToCount`: leaves `natToBits input.length` on
tape `i`, preserves all other work tapes, and takes at most `13 * input.length + 3` steps. -/
theorem exec_scanInputToCount {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ}
    (hb : max 1 (Nat.clog 2 (input.length + 1)) ≤ bound)
    (hs : s.UsesSpace bound) (hin0 : s.inPos = 0)
    (hi0 : s.workPos i = 0) (hw0 : s.work i = fun _ ↦ none) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (scanInputToCount i).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 13 * input.length + 3 ∧
      HasBinAt s' i (natToBits input.length) ∧
      s'.inPos = input.length ∧
      (∀ j : Fin k, j ≠ i → s'.work j = s.work j ∧ s'.workPos j = s.workPos j) ∧
      s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  rcases exec_initSepBin i (r := r) hb1 hs hi0 hw0 with ⟨s₀, he₀, hbin₀, hmod₀, hsp₀⟩
  let Inv : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
    rs.1 = r ∧ HasBinAt rs.2 i (natToBits rs.2.inPos) ∧
    (∀ j : Fin k, j ≠ i → rs.2.work j = s.work j ∧ rs.2.workPos j = s.workPos j) ∧
    rs.2.UsesSpace bound
  let Φ : RegState SimReg k Bool SimSym input → ℕ := fun rs ↦
    13 * (input.length - rs.2.inPos) + 4 * onesCount (natToBits rs.2.inPos)
  have hstep : ∀ rs, Inv rs →
      (fun (_ : SimReg) (a : Option Bool) _ ↦ a.isSome) rs.1 (input[rs.2.inPos]?)
        (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps,
        (RegProg.seq (incBin i) (.act fun r _ w ↦ (r, w, .right, fun _ ↦ .stay))).Exec
          input rs rs' steps bound ∧
        Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r1, s1⟩ ⟨hr1, hbin1, hother1, hsp1⟩ hcond
    dsimp only at hr1 hbin1 hother1 hsp1 hcond
    cases hr1
    have hlt : s1.inPos < input.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hcond
      simp at hcond
    have hinc_len : (incBits (natToBits s1.inPos)).length ≤ Nat.clog 2 (input.length + 1) := by
      rw [incBits_natToBits, length_natToBits]
      exact nat_clog_two_mono (by omega)
    have hbi : max 1 (incBits (natToBits s1.inPos)).length ≤ bound := by
      have := le_trans (le_max_right 1 (Nat.clog 2 (input.length + 1))) hb
      omega
    rcases exec_incBin i (r := r) hbi hsp1 hbin1 with
      ⟨s2, st2, he2, _, hpot2, hbin2, hmod2, hsp2⟩
    let fR : RegTapeAction SimReg k Bool SimSym := fun r _ w ↦ (r, w, .right, fun _ ↦ .stay)
    let s3 := s2.apply (fR.toTapeAction r)
    have hs3_sp : s3.UsesSpace bound := fun j ↦ by
      simpa [s3, fR, RegTapeAction.toTapeAction_apply, Function.update_eq_self] using hsp2 j
    have he3 := RegProg.Exec.act (f := fR) hsp2 hs3_sp
    have hs2in : s2.inPos = s1.inPos := hmod2.1
    have hs3in : s3.inPos = s1.inPos + 1 := by
      simp [s3, fR, HeadMove.moveNat_right, hs2in, min_eq_right (by omega : s1.inPos + 1 ≤
        input.length)]
    have hbin3 : HasBinAt s3 i (natToBits s3.inPos) := by
      refine ⟨by simpa [s3, fR, HeadMove.toInt_stay] using hbin2.1, ?_⟩
      rw [hs3in, ← incBits_natToBits]
      simpa [s3, fR, Function.update_eq_self] using hbin2.2
    have hother3 : ∀ j : Fin k, j ≠ i → s3.work j = s.work j ∧ s3.workPos j = s.workPos j := by
      intro j hj
      have hj2 := hmod2.2 j hj
      have hj1 := hother1 j hj
      exact ⟨by simpa [s3, fR, Function.update_eq_self] using hj2.1.trans hj1.1,
        by simpa [s3, fR, HeadMove.toInt_stay] using hj2.2.trans hj1.2⟩
    refine ⟨(r, s3), st2 + 1, he2.seq he3, ⟨rfl, hbin3, hother3, hs3_sp⟩, ?_⟩
    dsimp only [Φ]
    rw [hs3in, ← incBits_natToBits]
    omega
  have hinv0 : Inv (r, s₀) := by
    refine ⟨rfl, ?_, fun j hj ↦ ?_, hsp₀⟩
    · have h0 : s₀.inPos = 0 := hmod₀.1.trans hin0
      simpa [h0, natToBits_zero] using hbin₀
    · exact hmod₀.2 j hj
  have hΦ0 : Φ (r, s₀) = 13 * input.length := by
    dsimp only [Φ]; rw [hmod₀.1, hin0, Nat.sub_zero, natToBits_zero]; rfl
  rcases RegProg.Exec.while_potential (cond := fun (_ : SimReg) (a : Option Bool) _ ↦ a.isSome)
      (body := RegProg.seq (incBin i) (.act fun r _ w ↦ (r, w, .right, fun _ ↦ .stay)))
      Inv Φ (fun _ h ↦ h.2.2.2) hstep
      (13 * input.length) (r, s₀) (le_of_eq hΦ0) hinv0 with
    ⟨⟨rEnd, sEnd⟩, stW, heW, ⟨hrEnd, hbinEnd, hotherEnd, hspEnd⟩, hfalse, hstW⟩
  dsimp only at hrEnd hbinEnd hotherEnd hspEnd hfalse
  cases hrEnd
  rw [hΦ0] at hstW
  have hge_len : input.length ≤ sEnd.inPos := by
    by_contra hlt
    rw [List.getElem?_eq_getElem (by omega)] at hfalse
    simp at hfalse
  have heq_len : sEnd.inPos = input.length := le_antisymm sEnd.inPos_le hge_len
  refine ⟨sEnd, 2 + stW, he₀.seq heW, by omega, ?_, heq_len, hotherEnd, hspEnd⟩
  simpa [heq_len] using hbinEnd

/-- Decrement-and-loop combinator on binary counter tape `cnt`: repeats `body` exactly
`bitsVal v₀` times until tape `cnt` holds value `0`. -/
@[expose] def countDownLoop {k : ℕ} (cnt : Fin k)
    (body : RegProg SimReg k Bool SimSym) : RegProg SimReg k Bool SimSym :=
  .seq (decOrZeroBin cnt) (.whileLoop (fun r _ _ ↦ r.ok) (.seq body (decOrZeroBin cnt)))

@[simp] lemma countDownLoop_entry {k : ℕ} (cnt : Fin k)
    (body : RegProg SimReg k Bool SimSym) :
    (countDownLoop cnt body).entry = some (.inl (.inl ())) := rfl

private lemma while_potential_rem {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    {cond : RegTapeTest σ k αΓ Γ} {body : RegProg σ k αΓ Γ}
    {input : List αΓ} {bound : ℕ}
    (Inv : RegState σ k αΓ Γ input → Prop) (Φ : RegState σ k αΓ Γ input → ℕ)
    (hInv_space : ∀ rs, Inv rs → rs.2.UsesSpace bound)
    (hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = true →
      ∃ rs' steps, body.Exec input rs rs' steps bound ∧ Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs) :
    ∀ (m : ℕ) (rs₀ : RegState σ k αΓ Γ input), Φ rs₀ ≤ m → Inv rs₀ →
      ∃ rs_end steps, (RegProg.whileLoop cond body).Exec input rs₀ rs_end steps bound ∧
        Inv rs_end ∧
        cond rs_end.1 (input[rs_end.2.inPos]?) (fun i ↦ rs_end.2.work i (rs_end.2.workPos i)) =
          false ∧
        steps + Φ rs_end ≤ Φ rs₀ + 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rs₀ hm hInv
    cases hcond : cond rs₀.1 (input[rs₀.2.inPos]?)
        (fun i ↦ rs₀.2.work i (rs₀.2.workPos i)) with
    | false =>
      exact ⟨rs₀, 1, RegProg.Exec.while_false (hInv_space rs₀ hInv) hcond, hInv, hcond, by omega⟩
    | true =>
      rcases hstep rs₀ hInv hcond with ⟨rs₁, s₁, hb, hInv₁, hpot⟩
      have hΦlt : Φ rs₁ < m := by omega
      rcases ih (Φ rs₁) hΦlt rs₁ le_rfl hInv₁ with ⟨rs_end, s₂, hl, hInv_end, hcond_end, hs₂⟩
      refine ⟨rs_end, s₁ + s₂ + 1, RegProg.Exec.while_true (hInv_space rs₀ hInv) hcond hb hl,
        hInv_end, hcond_end, by omega⟩

private lemma hasBinAt_unique {k : ℕ} {αΓ : Type u} {input : List αΓ}
    (st : TapeState k αΓ SimSym input) (i : Fin k) {u w : List Bool}
    (hu : HasBinAt st i u) (hw : HasBinAt st i w) : u = w := by
  have heq : encodeBits u = encodeBits w := hu.2.symm.trans hw.2
  have hlen : u.length = w.length := by
    by_contra hne
    cases lt_or_gt_of_ne hne with
    | inl hlt =>
      have h1 := congrFun heq (u.length : ℤ)
      rw [encodeBits_ge_len le_rfl, encodeBits_nat hlt] at h1
      cases h1
    | inr hgt =>
      have h1 := congrFun heq (w.length : ℤ)
      rw [encodeBits_nat hgt, encodeBits_ge_len le_rfl] at h1
      cases h1
  apply List.ext_getElem hlen
  intro idx hi _
  have h1 := congrFun heq (idx : ℤ)
  rw [encodeBits_nat hi, encodeBits_nat (by omega)] at h1
  have hbit : u.getD idx false = w.getD idx false := by simpa using h1
  simpa [List.getD_eq_getElem?_getD, hi, show idx < w.length by omega] using hbit

private lemma hasBinAt_of_pair {k : ℕ} {αΓ : Type u} {input : List αΓ}
    {s s' : TapeState k αΓ SimSym input} {i : Fin k} {v : List Bool}
    (h : s'.work i = s.work i ∧ s'.workPos i = s.workPos i) (hb : HasBinAt s i v) :
    HasBinAt s' i v :=
  ⟨h.2.trans hb.1, h.1.trans hb.2⟩

/-- Amortized potential-based correctness theorem for `countDownLoop`: given loop invariant
`InvLoop` (before each body invocation) and exit/post invariant `InvDone` (after each body and
upon loop exit), `countDownLoop cnt body` terminates with `bitsVal v_end = 0`, `InvDone s_end`,
and steps bounded by `Φ s + (Cstep + 12) * bitsVal v₀ + 8 * v₀.length + 25`. -/
theorem exec_countDownLoop {k : ℕ} (cnt : Fin k) (body : RegProg SimReg k Bool SimSym)
    {input : List Bool} {r : SimReg} {s : TapeState k Bool SimSym input}
    {bound : ℕ} {v₀ : List Bool}
    (InvLoop InvDone : TapeState k Bool SimSym input → Prop)
    (Φ : TapeState k Bool SimSym input → ℕ) (Cstep : ℕ)
    (hb : max 1 v₀.length ≤ bound)
    (hLoop_space : ∀ st, InvLoop st → st.UsesSpace bound)
    (hDone_space : ∀ st, InvDone st → st.UsesSpace bound)
    (hDec_pos : ∀ (st st' : TapeState k Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st cnt v → 0 < bitsVal v → HasBinAt st' cnt (decBits v) →
      (∀ j : Fin k, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound → Φ st' = Φ st ∧ InvLoop st')
    (hDec_zero : ∀ (st st' : TapeState k Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st cnt v → bitsVal v = 0 → HasBinAt st' cnt v →
      (∀ j : Fin k, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound → Φ st' = Φ st ∧ InvDone st')
    (hbody : ∀ (r0 : SimReg) (st : TapeState k Bool SimSym input) (v : List Bool),
      InvLoop st → HasBinAt st cnt v → v.length = v₀.length →
      ∃ r1 st1 steps,
        body.Exec input (r0, st) (r1, st1) steps bound ∧
        InvDone st1 ∧ st1.work cnt = st.work cnt ∧ st1.workPos cnt = st.workPos cnt ∧
        steps + Φ st1 ≤ Φ st + Cstep)
    (hInv0 : InvDone s) (hv0 : HasBinAt s cnt v₀) :
    ∃ r_end : SimReg, ∃ s_end : TapeState k Bool SimSym input, ∃ v_end : List Bool, ∃ steps : ℕ,
      (countDownLoop cnt body).Exec input (r, s) (r_end, s_end) steps bound ∧
      r_end.ok = false ∧
      InvDone s_end ∧ HasBinAt s_end cnt v_end ∧ bitsVal v_end = 0 ∧ v_end.length = v₀.length ∧
      steps + Φ s_end ≤ Φ s + (Cstep + 12) * bitsVal v₀ + 8 * v₀.length + 25 := by
  classical
  have hs := hDone_space s hInv0
  rcases exec_decOrZeroBin cnt (r := r) hb hs hv0 with
    ⟨s₀, st0, he0, hst0, hpot0, hv0', hmod0, hsp0⟩
  by_cases hpos0 : 0 < bitsVal v₀
  · simp only [hpos0, ↓reduceIte] at he0 hst0 hv0'
    rcases hDec_pos s s₀ v₀ hInv0 hv0 hpos0 hv0' hmod0.2 hmod0.1 hsp0 with ⟨hΦ0, hInv0'⟩
    let InvL : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
      (if rs.1.ok = true then InvLoop rs.2 else InvDone rs.2) ∧
      ∃ v : List Bool, HasBinAt rs.2 cnt v ∧ v.length = v₀.length ∧
        (rs.1.ok = false → bitsVal v = 0)
    let ΦL : RegState SimReg k Bool SimSym input → ℕ := fun rs ↦
      if _h : rs.1.ok = true then
        if hEx : ∃ v : List Bool, HasBinAt rs.2 cnt v ∧ v.length = v₀.length then
          Φ rs.2 + 4 * zerosCount hEx.choose + (Cstep + 12) * bitsVal hEx.choose +
            (4 * v₀.length + Cstep + 9)
        else Φ rs.2
      else Φ rs.2
    have hstepL : ∀ rs, InvL rs → rs.1.ok = true →
        ∃ rs' steps, (RegProg.seq body (decOrZeroBin cnt)).Exec input rs rs' steps bound ∧
          InvL rs' ∧ steps + 1 + ΦL rs' ≤ ΦL rs := by
      rintro ⟨rc, sc⟩ ⟨hInvc, v, hbinv, hvlen, _⟩ hrok
      rw [ite_eq_left hrok] at hInvc
      have hbdv : max 1 v.length ≤ bound := by simpa [hvlen] using hb
      rcases hbody rc sc v hInvc hbinv hvlen with
        ⟨r1, s1, sb, heb, hInv1, hw1, hwp1, hpotb⟩
      have hbin1 : HasBinAt s1 cnt v := ⟨hwp1.trans hbinv.1, hw1.trans hbinv.2⟩
      have hsp1 := hDone_space s1 hInv1
      rcases exec_decOrZeroBin cnt (r := r1) hbdv hsp1 hbin1 with
        ⟨s2, sd, hed, hsd, hpotd, hbin2, hmod2, hsp2⟩
      have hv_choose : ∃ u : List Bool, HasBinAt sc cnt u ∧ u.length = v₀.length :=
        ⟨v, hbinv, hvlen⟩
      have hc_eq : hv_choose.choose = v :=
        hasBinAt_unique sc cnt hv_choose.choose_spec.1 hbinv
      have hΦL_c : ΦL (rc, sc) =
          Φ sc + 4 * zerosCount v + (Cstep + 12) * bitsVal v + (4 * v₀.length + Cstep + 9) := by
        dsimp only [ΦL]
        rw [dite_eq_left hrok, dite_eq_left hv_choose, hc_eq]
      by_cases hposv : 0 < bitsVal v
      · simp only [hposv, ↓reduceIte] at hed hsd hbin2
        rcases hDec_pos s1 s2 v hInv1 hbin1 hposv hbin2 hmod2.2 hmod2.1 hsp2 with ⟨hΦ2, hInv2⟩
        have hpotd' := hpotd hposv
        have hv2_len : (decBits v).length = v₀.length := by rw [length_decBits, hvlen]
        have hok2 : ({ r1 with ok := true } : SimReg).ok = true := rfl
        have hv2_ex : ∃ u : List Bool, HasBinAt s2 cnt u ∧ u.length = v₀.length :=
          ⟨decBits v, hbin2, hv2_len⟩
        have h2_eq : hv2_ex.choose = decBits v :=
          hasBinAt_unique s2 cnt hv2_ex.choose_spec.1 hbin2
        have hΦL_2 : ΦL ({ r1 with ok := true }, s2) =
            Φ s2 + 4 * zerosCount (decBits v) + (Cstep + 12) * bitsVal (decBits v) +
              (4 * v₀.length + Cstep + 9) := by
          dsimp only [ΦL]
          rw [dite_eq_left hok2, dite_eq_left hv2_ex, h2_eq]
        refine ⟨({ r1 with ok := true }, s2), sb + sd, heb.seq hed,
          ⟨by rw [ite_eq_left hok2]; exact hInv2, decBits v, hbin2, hv2_len,
            fun h ↦ by cases h⟩, ?_⟩
        rw [hΦL_c, hΦL_2, hΦ2, bitsVal_decBits hposv]
        have hmul : (Cstep + 12) * (bitsVal v - 1) + (Cstep + 12) = (Cstep + 12) * bitsVal v := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hposv]
        omega
      · simp only [hposv, ↓reduceIte] at hed hsd hbin2
        have hbv0 : bitsVal v = 0 := Nat.eq_zero_of_not_pos hposv
        rcases hDec_zero s1 s2 v hInv1 hbin1 hbv0 hbin2 hmod2.2 hmod2.1 hsp2 with ⟨hΦ2, hInv2⟩
        have hΦL_2 : ΦL ({ r1 with ok := false }, s2) = Φ s2 := by
          dsimp only [ΦL]
          rw [dite_eq_right (by simp)]
        refine ⟨({ r1 with ok := false }, s2), sb + sd, heb.seq hed,
          ⟨by rw [ite_eq_right (by simp)]; exact hInv2, v, hbin2, hvlen, fun _ ↦ hbv0⟩, ?_⟩
        rw [hΦL_c, hΦL_2, hΦ2, hvlen] at *
        omega
    have hv0'_len : (decBits v₀).length = v₀.length := length_decBits v₀
    have hok0 : ({ r with ok := true } : SimReg).ok = true := rfl
    have hinvL0 : InvL ({ r with ok := true }, s₀) :=
      ⟨by rw [ite_eq_left hok0]; exact hInv0', decBits v₀, hv0', hv0'_len, fun h ↦ by cases h⟩
    have hΦL0_eq : ΦL ({ r with ok := true }, s₀) =
        Φ s + 4 * zerosCount (decBits v₀) + (Cstep + 12) * (bitsVal v₀ - 1) +
          (4 * v₀.length + Cstep + 9) := by
      dsimp only [ΦL]
      have hex0 : ∃ v : List Bool, HasBinAt s₀ cnt v ∧ v.length = v₀.length :=
        ⟨decBits v₀, hv0', hv0'_len⟩
      rw [dite_eq_left hok0, dite_eq_left hex0, hasBinAt_unique s₀ cnt hex0.choose_spec.1 hv0', hΦ0,
        bitsVal_decBits hpos0]
    rcases while_potential_rem (cond := fun (r : SimReg) _ _ ↦ r.ok)
        (body := RegProg.seq body (decOrZeroBin cnt)) InvL ΦL (fun rs h ↦ by
        rcases h with ⟨hi, _⟩; split_ifs at hi with hok <;>
          first | exact hLoop_space rs.2 hi | exact hDone_space rs.2 hi)
        hstepL (ΦL ({ r with ok := true }, s₀)) ({ r with ok := true }, s₀) le_rfl hinvL0 with
      ⟨⟨rEnd, sEnd⟩, stW, heW, ⟨hInvEnd_raw, vEnd, hbinEnd, hvEnd_len, hEnd_zero⟩,
        hok_false, hstW⟩
    have hok_f : rEnd.ok = false := hok_false
    have hInvEnd : InvDone sEnd := by
      simpa [hok_f] using hInvEnd_raw
    have hΦLEnd : ΦL (rEnd, sEnd) = Φ sEnd := by
      dsimp only [ΦL]; rw [dite_eq_right (by simp [hok_f])]
    rw [hΦLEnd, hΦL0_eq] at hstW
    have hpot0' := hpot0 hpos0
    have hmul : (Cstep + 12) * (bitsVal v₀ - 1) + (Cstep + 12) = (Cstep + 12) * bitsVal v₀ := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos0]
    have hz0 := zerosCount_le_length v₀
    refine ⟨rEnd, sEnd, vEnd, st0 + stW, he0.seq heW, hok_f, hInvEnd, hbinEnd,
      hEnd_zero hok_f, hvEnd_len, ?_⟩
    omega
  · simp only [hpos0, ↓reduceIte] at he0 hst0 hv0'
    have hbv0 : bitsVal v₀ = 0 := Nat.eq_zero_of_not_pos hpos0
    rcases hDec_zero s s₀ v₀ hInv0 hv0 hbv0 hv0' hmod0.2 hmod0.1 hsp0 with ⟨hΦ0, hInv0'⟩
    have hok_f : ({ r with ok := false } : SimReg).ok = false := rfl
    have heW := RegProg.Exec.while_false (cond := fun (r : SimReg) _ _ ↦ r.ok)
      (body := RegProg.seq body (decOrZeroBin cnt)) (rs := ({ r with ok := false }, s₀)) hsp0 hok_f
    refine ⟨{ r with ok := false }, s₀, v₀, st0 + 1, he0.seq heW, hok_f, hInv0', hv0',
      hbv0, rfl, ?_⟩
    rw [hΦ0, hbv0]
    omega

/-! ### Section 3: Space and Time Constructibility with Polynomial Witnesses -/

private lemma regProg_exec_toMultiTapeTM_exact {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    [Fintype σ] [DecidableEq σ]
    {p : RegProg σ k αΓ Γ} {r₀ : σ} {acceptCond : RegTapeTest σ k αΓ Γ}
    {input : List αΓ} {s : TapeState k αΓ Γ input} {r : σ} {steps bound : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound) :
    let M := p.toMultiTapeTM r₀ acceptCond
    let b := acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
    let c : M.Cfg input := ⟨.inr b, s.inPos, s.inPos_le, s.work, s.workPos⟩
    Relation.ReachesExact (M.StepWithinSpace input bound) (steps + 1) (M.initCfg input) c := by
  let M := p.toMultiTapeTM r₀ acceptCond
  let toCfg : Option p.Loc × RegState σ k αΓ Γ input → M.Cfg input :=
    fun st ↦ ⟨.inl (st.1, st.2.1), st.2.2.inPos, st.2.2.inPos_le, st.2.2.work, st.2.2.workPos⟩
  have hrun : Relation.ReachesExact (M.StepWithinSpace input bound) steps
      (M.initCfg input) (toCfg (none, r, s)) :=
    (RegProg.exec_def p input _ _ _ _ |>.mp he).map toCfg
      fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦ by
        subst hst
        refine ⟨h1, h2, by rintro ⟨⟩, by rintro ⟨⟩, _, _, _, ?_, rfl, fun _ ↦ rfl,
          fun _ ↦ rfl⟩
        simp only [toCfg, hloc]; rfl
  let b := acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
  refine hrun.tail ?_
  exact ⟨hs, hs, by rintro ⟨⟩, by rintro ⟨⟩, fun i ↦ s.work i (s.workPos i), .stay,
    fun _ ↦ .stay, rfl, by simp [toCfg], fun _ ↦ by simp [toCfg], fun _ ↦ by simp [toCfg]⟩

private noncomputable def fourOnesOn {k : ℕ} {input : List Bool} (i : Fin k)
    (st : TapeState k Bool SimSym input) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ u : List Bool, HasBinAt st i u then 4 * onesCount h.choose else 0

private lemma fourOnesOn_eq {k : ℕ} {input : List Bool} (i : Fin k)
    (st : TapeState k Bool SimSym input) {u : List Bool} (h : HasBinAt st i u) :
    fourOnesOn i st = 4 * onesCount u := by
  classical
  have hex : ∃ w : List Bool, HasBinAt st i w := ⟨u, h⟩
  dsimp only [fourOnesOn]
  rw [dite_eq_left hex, hasBinAt_unique st i hex.choose_spec h]

private lemma fourOnesOn_congr {k : ℕ} {input : List Bool} (i : Fin k)
    {st st' : TapeState k Bool SimSym input}
    (hw : st'.work i = st.work i) (hpos : st'.workPos i = st.workPos i) :
    fourOnesOn i st' = fourOnesOn i st := by
  have hiff : ∀ u, HasBinAt st' i u ↔ HasBinAt st i u := fun u ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hpos.symm.trans h1, hw.symm.trans h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨hpos.trans h1, hw.trans h2⟩⟩
  have heq : (∃ u, HasBinAt st' i u) ↔ (∃ u, HasBinAt st i u) := exists_congr hiff
  by_cases h : ∃ u, HasBinAt st i u
  · rcases h with ⟨u, hu⟩
    rw [fourOnesOn_eq i st' ((hiff u).mpr hu), fourOnesOn_eq i st hu]
  · have h' : ¬ ∃ u, HasBinAt st' i u := fun hx ↦ h (heq.mp hx)
    dsimp only [fourOnesOn]
    rw [dite_eq_right h', dite_eq_right h]

private lemma clog_two_add_three_le (n : ℕ) : Nat.clog 2 (n + 3) ≤ n + 2 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  induction n with
  | zero => decide
  | succ n ih =>
    calc n + 1 + 3 ≤ 2 * (n + 3) := by omega
      _ ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 + 2) := by rw [show n + 1 + 2 = (n + 2) + 1 by omega, ← pow_succ']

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

private lemma exec_countDown_incBin {k : ℕ} [NeZero k] (cnt : Fin k) (hne : cnt ≠ 0)
    {input : List Bool} {r : SimReg} {s : TapeState k Bool SimSym input}
    {bound cur : ℕ} {v₀ : List Bool}
    (hb_cnt : max 1 v₀.length ≤ bound)
    (hb_acc : max 1 (Nat.clog 2 (cur + bitsVal v₀ + 1)) ≤ bound)
    (hs : s.UsesSpace bound)
    (hacc : HasBinAt s 0 (natToBits cur)) (hcnt : HasBinAt s cnt v₀) :
    ∃ r_end : SimReg, ∃ s_end : TapeState k Bool SimSym input, ∃ v_end : List Bool, ∃ steps : ℕ,
      (countDownLoop cnt (incBin 0)).Exec input (r, s) (r_end, s_end) steps bound ∧
      HasBinAt s_end 0 (natToBits (cur + bitsVal v₀)) ∧
      HasBinAt s_end cnt v_end ∧ bitsVal v_end = 0 ∧ v_end.length = v₀.length ∧
      s_end.inPos = s.inPos ∧
      (∀ j : Fin k, j ≠ 0 → j ≠ cnt → s_end.work j = s.work j ∧ s_end.workPos j = s.workPos j) ∧
      s_end.UsesSpace bound ∧
      steps + fourOnesOn 0 s_end ≤
        fourOnesOn 0 s + 23 * bitsVal v₀ + 8 * v₀.length + 25 := by
  let d₀ := bitsVal v₀
  let InvLoop : TapeState k Bool SimSym input → Prop := fun st ↦
    ∃ v : List Bool, HasBinAt st cnt v ∧ bitsVal v < d₀ ∧ v.length = v₀.length ∧
      HasBinAt st 0 (natToBits (cur + (d₀ - 1 - bitsVal v))) ∧
      st.inPos = s.inPos ∧
      (∀ j : Fin k, j ≠ 0 → j ≠ cnt → st.work j = s.work j ∧ st.workPos j = s.workPos j) ∧
      st.UsesSpace bound
  let InvDone : TapeState k Bool SimSym input → Prop := fun st ↦
    ∃ v : List Bool, HasBinAt st cnt v ∧ bitsVal v ≤ d₀ ∧ v.length = v₀.length ∧
      HasBinAt st 0 (natToBits (cur + (d₀ - bitsVal v))) ∧
      st.inPos = s.inPos ∧
      (∀ j : Fin k, j ≠ 0 → j ≠ cnt → st.work j = s.work j ∧ st.workPos j = s.workPos j) ∧
      st.UsesSpace bound
  have hDec_pos : ∀ (st st' : TapeState k Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st cnt v → 0 < bitsVal v → HasBinAt st' cnt (decBits v) →
      (∀ j : Fin k, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvLoop st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, hacc', hin, hoth, _⟩ hbv hpos hbv' hmod hin' hsp'
    obtain rfl := hasBinAt_unique st cnt hbv hbu
    have h0 := hmod 0 hne.symm
    refine ⟨fourOnesOn_congr 0 h0.1 h0.2, decBits v, hbv', ?_, ?_, ?_, hin'.trans hin, ?_, hsp'⟩
    · rw [bitsVal_decBits hpos]; omega
    · rw [length_decBits, hulen]
    · have hsub : d₀ - 1 - bitsVal (decBits v) = d₀ - bitsVal v := by
        rw [bitsVal_decBits hpos]; omega
      rw [hsub]
      exact ⟨h0.2.trans hacc'.1, h0.1.trans hacc'.2⟩
    · intro j hj0 hjc
      have hj := hmod j hjc
      exact ⟨hj.1.trans (hoth j hj0 hjc).1, hj.2.trans (hoth j hj0 hjc).2⟩
  have hDec_zero : ∀ (st st' : TapeState k Bool SimSym input) (v : List Bool),
      InvDone st → HasBinAt st cnt v → bitsVal v = 0 → HasBinAt st' cnt v →
      (∀ j : Fin k, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvDone st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, hacc', hin, hoth, _⟩ hbv h0v hbv' hmod hin' hsp'
    obtain rfl := hasBinAt_unique st cnt hbv hbu
    have h0 := hmod 0 hne.symm
    refine ⟨fourOnesOn_congr 0 h0.1 h0.2, v, hbv', hle, hulen,
      ⟨h0.2.trans hacc'.1, h0.1.trans hacc'.2⟩, hin'.trans hin, fun j hj0 hjc ↦ ?_, hsp'⟩
    have hj := hmod j hjc
    exact ⟨hj.1.trans (hoth j hj0 hjc).1, hj.2.trans (hoth j hj0 hjc).2⟩
  have hbody : ∀ (r0 : SimReg) (st : TapeState k Bool SimSym input) (v : List Bool),
      InvLoop st → HasBinAt st cnt v → v.length = v₀.length →
      ∃ r1 st1 steps,
        (incBin 0).Exec input (r0, st) (r1, st1) steps bound ∧
        InvDone st1 ∧ st1.work cnt = st.work cnt ∧ st1.workPos cnt = st.workPos cnt ∧
        steps + fourOnesOn 0 st1 ≤ fourOnesOn 0 st + 11 := by
    rintro r0 st v ⟨u, hbu, hlt, hulen, hacc', hin, hoth, hsp⟩ hbv _
    obtain rfl := hasBinAt_unique st cnt hbv hbu
    have hbi : max 1 (incBits (natToBits (cur + (d₀ - 1 - bitsVal v)))).length ≤ bound := by
      rw [incBits_natToBits, length_natToBits]
      have hmn : Nat.clog 2 (cur + (d₀ - 1 - bitsVal v) + 1 + 1) ≤ Nat.clog 2 (cur + d₀ + 1) :=
        nat_clog_two_mono (by omega)
      dsimp only [d₀] at hmn ⊢
      have := le_trans (le_max_right _ _) hb_acc
      have := le_trans (le_max_left 1 _) hb_acc
      omega
    rcases exec_incBin 0 (r := r0) hbi hsp hacc' with
      ⟨s1, st1, he1, _, hpot1, hacc1, hmod1, hsp1⟩
    rw [incBits_natToBits] at hacc1
    have hsub : cur + (d₀ - 1 - bitsVal v) + 1 = cur + (d₀ - bitsVal v) := by omega
    rw [hsub] at hacc1
    have hc1 := hmod1.2 cnt hne
    refine ⟨r0, s1, st1, he1, ⟨v, ⟨hc1.2.trans hbv.1, hc1.1.trans hbv.2⟩, by omega, hulen,
      hacc1, hmod1.1.trans hin, fun j hj0 hjc ↦ ?_, hsp1⟩, hc1.1, hc1.2, ?_⟩
    · have hj := hmod1.2 j hj0
      exact ⟨hj.1.trans (hoth j hj0 hjc).1, hj.2.trans (hoth j hj0 hjc).2⟩
    · rw [fourOnesOn_eq 0 s1 hacc1, fourOnesOn_eq 0 st hacc']
      simpa [incBits_natToBits, hsub] using hpot1
  have hInv0 : InvDone s :=
    ⟨v₀, hcnt, le_rfl, rfl, by simpa [d₀] using hacc, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, hs⟩
  rcases exec_countDownLoop cnt (incBin 0) InvLoop InvDone (fourOnesOn 0) 11 hb_cnt
      (fun _ h ↦ h.choose_spec.2.2.2.2.2.2) (fun _ h ↦ h.choose_spec.2.2.2.2.2.2)
      hDec_pos hDec_zero hbody hInv0 hcnt with
    ⟨rEnd, sEnd, vEnd, steps, he, _, ⟨u, hbu, _, _, haccEnd, hinEnd, hothEnd, hspEnd⟩,
      hbinEnd, hvalEnd, hlenEnd, hpotEnd⟩
  obtain rfl := hasBinAt_unique sEnd cnt hbinEnd hbu
  rw [hvalEnd, Nat.sub_zero] at haccEnd
  exact ⟨rEnd, sEnd, vEnd, steps, he, haccEnd, hbinEnd, hvalEnd, hlenEnd, hinEnd, hothEnd,
    hspEnd, by simpa [d₀] using hpotEnd⟩

/-- Space-constructible functions: `S` has `S n ≥ 1` everywhere and is computed in unary/length on
any `x` by a deterministic multi-tape Turing machine within workspace `C * S x.length` leaving
`encodeBits (natToBits (S x.length))` on tape `0`. -/
@[expose] def IsSpaceConstructible (S : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ S n) ∧
  ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
    M.IsDeterministic ∧
    ∀ x : List Bool,
      ∃ c : M.Cfg x,
        Relation.ReflTransGen (M.StepWithinSpace x (C * S x.length)) (M.initCfg x) c ∧
        c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
        c.work ⟨0, hk⟩ = encodeBits (natToBits (S x.length))

lemma isSpaceConstructible_def (S : ℕ → ℕ) :
    IsSpaceConstructible S =
      ((∀ n : ℕ, 1 ≤ S n) ∧
        ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
          M.IsDeterministic ∧
          ∀ x : List Bool,
            ∃ c : M.Cfg x,
              Relation.ReflTransGen (M.StepWithinSpace x (C * S x.length)) (M.initCfg x) c ∧
              c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
              c.work ⟨0, hk⟩ = encodeBits (natToBits (S x.length))) := rfl

@[grind =] lemma isSpaceConstructible_iff {S : ℕ → ℕ} :
    IsSpaceConstructible S ↔
      (∀ n : ℕ, 1 ≤ S n) ∧
      ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
        M.IsDeterministic ∧
        ∀ x : List Bool,
          ∃ c : M.Cfg x,
            Relation.ReflTransGen (M.StepWithinSpace x (C * S x.length)) (M.initCfg x) c ∧
            c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
            c.work ⟨0, hk⟩ = encodeBits (natToBits (S x.length)) := Iff.rfl

/-- Time-constructible functions: `T` has `T n ≥ n + 1` everywhere and is computed on any `x`
by a deterministic multi-tape Turing machine within `C * T x.length` steps leaving
`encodeBits (natToBits (T x.length))` on tape `0`. -/
@[expose] def IsTimeConstructible (T : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, n + 1 ≤ T n) ∧
  ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
    M.IsDeterministic ∧
    ∀ x : List Bool,
      ∃ c : M.Cfg x,
        Relation.ReachesWithin (M.Step x) (C * T x.length) (M.initCfg x) c ∧
        c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
        c.work ⟨0, hk⟩ = encodeBits (natToBits (T x.length))

lemma isTimeConstructible_def (T : ℕ → ℕ) :
    IsTimeConstructible T =
      ((∀ n : ℕ, n + 1 ≤ T n) ∧
        ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
          M.IsDeterministic ∧
          ∀ x : List Bool,
            ∃ c : M.Cfg x,
              Relation.ReachesWithin (M.Step x) (C * T x.length) (M.initCfg x) c ∧
              c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
              c.work ⟨0, hk⟩ = encodeBits (natToBits (T x.length))) := rfl

@[grind =] lemma isTimeConstructible_iff {T : ℕ → ℕ} :
    IsTimeConstructible T ↔
      (∀ n : ℕ, n + 1 ≤ T n) ∧
      ∃ (k : ℕ) (hk : 1 ≤ k) (C : ℕ) (M : MultiTapeTM k Bool SimSym),
        M.IsDeterministic ∧
        ∀ x : List Bool,
          ∃ c : M.Cfg x,
            Relation.ReachesWithin (M.Step x) (C * T x.length) (M.initCfg x) c ∧
            c.q ∈ M.accept ∧ c.workPos ⟨0, hk⟩ = -1 ∧
            c.work ⟨0, hk⟩ = encodeBits (natToBits (T x.length)) := Iff.rfl

/-- Concrete space-constructible function `fun n ↦ n + 2`. -/
theorem isSpaceConstructible_succ : IsSpaceConstructible (fun n ↦ n + 2) := by
  refine ⟨fun n ↦ by dsimp only; omega, 1, le_rfl, 1, ?_⟩
  let prog : RegProg SimReg 1 Bool SimSym :=
    .seq (scanInputToCount 0) (.seq (incBin 0) (incBin 0))
  let M := prog.toMultiTapeTM SimReg.init (fun _ _ _ ↦ true)
  refine ⟨M, RegProg.isDeterministic_toMultiTapeTM _ _ _, fun x ↦ ?_⟩
  let bound := x.length + 2
  have hb_scan : max 1 (Nat.clog 2 (x.length + 1)) ≤ bound := by
    have := clog_two_add_three_le x.length
    have : Nat.clog 2 (x.length + 1) ≤ Nat.clog 2 (x.length + 3) := nat_clog_two_mono (by omega)
    omega
  let s₀ : TapeState 1 Bool SimSym x := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hs₀ : s₀.UsesSpace bound := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  rcases exec_scanInputToCount 0 (r := SimReg.init) hb_scan hs₀ rfl rfl rfl with
    ⟨s1, st1, he1, _, hb1, _, _, hsp1⟩
  have hclog : Nat.clog 2 (x.length + 3) ≤ bound := clog_two_add_three_le x.length
  have hb_inc1 : max 1 (incBits (natToBits x.length)).length ≤ bound := by
    rw [incBits_natToBits, length_natToBits]
    have : Nat.clog 2 (x.length + 1 + 1) ≤ Nat.clog 2 (x.length + 3) := nat_clog_two_mono (by omega)
    omega
  rcases exec_incBin 0 (r := SimReg.init) hb_inc1 hsp1 hb1 with
    ⟨s2, st2, he2, _, _, hb2, _, hsp2⟩
  rw [incBits_natToBits] at hb2
  have hb_inc2 : max 1 (incBits (natToBits (x.length + 1))).length ≤ bound := by
    rw [incBits_natToBits, length_natToBits, show x.length + 1 + 1 + 1 = x.length + 3 by omega]
    omega
  rcases exec_incBin 0 (r := SimReg.init) hb_inc2 hsp2 hb2 with
    ⟨s3, st3, he3, _, _, hb3, _, hsp3⟩
  rw [incBits_natToBits] at hb3
  have hre := regProg_exec_toMultiTapeTM_exact (r₀ := SimReg.init)
    (acceptCond := fun _ _ _ ↦ true) hsp3 (he1.seq (he2.seq he3))
  simp only [one_mul]
  exact ⟨⟨.inr true, s3.inPos, s3.inPos_le, s3.work, s3.workPos⟩, hre.reflTransGen,
    rfl, hb3.1, hb3.2⟩

/-- Concrete space-constructible function `fun n ↦ (n + 2)^2`. -/
theorem isSpaceConstructible_sq_succ : IsSpaceConstructible (fun n ↦ (n + 2) ^ 2) := by
  refine ⟨fun n ↦ Nat.one_le_pow 2 (n + 2) (by omega), 4, by omega, 1, ?_⟩
  let bodySq : RegProg SimReg 4 Bool SimSym :=
    .seq (copyBin 3 2) (.seq (countDownLoop 2 (incBin 0)) (clearBin 2))
  let prog : RegProg SimReg 4 Bool SimSym :=
    .seq (initSepBin 0) (.seq (initSepBin 1) (.seq (initSepBin 2)
      (.seq (scanInputToCount 3) (.seq (incBin 3) (.seq (incBin 3)
        (.seq (copyBin 3 1) (countDownLoop 1 bodySq)))))))
  let M := prog.toMultiTapeTM SimReg.init (fun _ _ _ ↦ true)
  refine ⟨M, RegProg.isDeterministic_toMultiTapeTM _ _ _, fun x ↦ ?_⟩
  let m := x.length + 2
  let bound := m ^ 2
  have hm2 : 2 ≤ m := by omega
  have hmbd : m ≤ bound := by dsimp only [bound]; nlinarith
  have hbd1 : 1 ≤ bound := by dsimp only [bound]; nlinarith
  have hlen_m : (natToBits m).length ≤ bound := by
    rw [length_natToBits]; exact le_trans (clog_two_add_three_le x.length) hmbd
  have hlen_sq : Nat.clog 2 (bound + 1) ≤ bound := clog_two_succ_le_self hbd1
  let s₀ : TapeState 4 Bool SimSym x := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hs₀ : s₀.UsesSpace bound := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  rcases exec_initSepBin (k := 4) 0 (r := SimReg.init) hbd1 hs₀ rfl rfl with
    ⟨s1, he1, h10, hm1, hsp1⟩
  rcases exec_initSepBin (k := 4) 1 (r := SimReg.init) hbd1 hsp1 (hm1.2 1 (by decide)).2
      (hm1.2 1 (by decide)).1 with ⟨s2, he2, h21, hm2', hsp2⟩
  rcases exec_initSepBin (k := 4) 2 (r := SimReg.init) hbd1 hsp2
      ((hm2'.2 2 (by decide)).2.trans (hm1.2 2 (by decide)).2)
      ((hm2'.2 2 (by decide)).1.trans (hm1.2 2 (by decide)).1) with ⟨s3, he3, h32, hm3, hsp3⟩
  have hb_scan : max 1 (Nat.clog 2 (x.length + 1)) ≤ bound := by
    have := nat_clog_two_mono (show x.length + 1 ≤ m + 1 by omega)
    rw [← length_natToBits m] at this; omega
  rcases exec_scanInputToCount 3 (r := SimReg.init) hb_scan hsp3
      (hm3.1.trans (hm2'.1.trans hm1.1))
      ((hm3.2 3 (by decide)).2.trans ((hm2'.2 3 (by decide)).2.trans (hm1.2 3 (by decide)).2))
      ((hm3.2 3 (by decide)).1.trans ((hm2'.2 3 (by decide)).1.trans (hm1.2 3 (by decide)).1))
      with ⟨s5, _, he5, _, h53, _, h5oth, hsp5⟩
  have h50 : HasBinAt s5 0 [] :=
    hasBinAt_of_pair (h5oth 0 (by decide))
      (hasBinAt_of_pair (hm3.2 0 (by decide)) (hasBinAt_of_pair (hm2'.2 0 (by decide)) h10))
  have h51 : HasBinAt s5 1 [] :=
    hasBinAt_of_pair (h5oth 1 (by decide)) (hasBinAt_of_pair (hm3.2 1 (by decide)) h21)
  have h52 : HasBinAt s5 2 [] :=
    hasBinAt_of_pair (h5oth 2 (by decide)) h32
  have hb_i1 : max 1 (incBits (natToBits x.length)).length ≤ bound := by
    rw [incBits_natToBits, length_natToBits]
    have := nat_clog_two_mono (show x.length + 1 + 1 ≤ m + 1 by omega)
    rw [← length_natToBits m] at this; omega
  rcases exec_incBin 3 (r := SimReg.init) hb_i1 hsp5 h53 with ⟨s6, _, he6, _, _, h63, hm6, hsp6⟩
  rw [incBits_natToBits] at h63
  have hb_i2 : max 1 (incBits (natToBits (x.length + 1))).length ≤ bound := by
    rw [incBits_natToBits, show x.length + 1 + 1 = m by omega]; omega
  rcases exec_incBin 3 (r := SimReg.init) hb_i2 hsp6 h63 with ⟨s7, _, he7, _, _, h73, hm7, hsp7⟩
  rw [incBits_natToBits, show x.length + 1 + 1 = m by omega] at h73
  have h70 := hasBinAt_of_pair (hm7.2 0 (by decide)) (hasBinAt_of_pair (hm6.2 0 (by decide)) h50)
  have h71 := hasBinAt_of_pair (hm7.2 1 (by decide)) (hasBinAt_of_pair (hm6.2 1 (by decide)) h51)
  have h72 := hasBinAt_of_pair (hm7.2 2 (by decide)) (hasBinAt_of_pair (hm6.2 2 (by decide)) h52)
  rcases exec_copyBin (3 : Fin 4) 1 (by decide) (by omega) hsp7 h73 h71 with
    ⟨s8, _, he8, _, h83, h81, hm8, hsp8⟩
  have h80 := hasBinAt_of_pair (hm8.2 0 (by decide) (by decide)) h70
  have h82 := hasBinAt_of_pair (hm8.2 2 (by decide) (by decide)) h72
  let InvLoopSq : TapeState 4 Bool SimSym x → Prop := fun st ↦
    ∃ v1 : List Bool, HasBinAt st 1 v1 ∧ bitsVal v1 < m ∧ v1.length = (natToBits m).length ∧
      HasBinAt st 0 (natToBits ((m - 1 - bitsVal v1) * m)) ∧
      HasBinAt st 2 [] ∧ HasBinAt st 3 (natToBits m) ∧ st.UsesSpace bound
  let InvDoneSq : TapeState 4 Bool SimSym x → Prop := fun st ↦
    ∃ v1 : List Bool, HasBinAt st 1 v1 ∧ bitsVal v1 ≤ m ∧ v1.length = (natToBits m).length ∧
      HasBinAt st 0 (natToBits ((m - bitsVal v1) * m)) ∧
      HasBinAt st 2 [] ∧ HasBinAt st 3 (natToBits m) ∧ st.UsesSpace bound
  have hDec_pos : ∀ (st st' : TapeState 4 Bool SimSym x) (v : List Bool),
      InvDoneSq st → HasBinAt st 1 v → 0 < bitsVal v → HasBinAt st' 1 (decBits v) →
      (∀ j : Fin 4, j ≠ 1 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvLoopSq st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, h0, h2, h3, _⟩ hbv hpos hbv' hmod _ hsp'
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    refine ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2,
      decBits v, hbv', by rw [bitsVal_decBits hpos]; omega,
      by rw [length_decBits, hulen], ?_, hasBinAt_of_pair (hmod 2 (by decide)) h2,
      hasBinAt_of_pair (hmod 3 (by decide)) h3, hsp'⟩
    have hsub : (m - 1 - bitsVal (decBits v)) * m = (m - bitsVal v) * m := by
      rw [bitsVal_decBits hpos]; congr 1; omega
    rw [hsub]; exact hasBinAt_of_pair (hmod 0 (by decide)) h0
  have hDec_zero : ∀ (st st' : TapeState 4 Bool SimSym x) (v : List Bool),
      InvDoneSq st → HasBinAt st 1 v → bitsVal v = 0 → HasBinAt st' 1 v →
      (∀ j : Fin 4, j ≠ 1 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvDoneSq st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, h0, h2, h3, _⟩ hbv _ hbv' hmod _ hsp'
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    exact ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2,
      v, hbv', hle, hulen, hasBinAt_of_pair (hmod 0 (by decide)) h0,
      hasBinAt_of_pair (hmod 2 (by decide)) h2, hasBinAt_of_pair (hmod 3 (by decide)) h3, hsp'⟩
  have hbody : ∀ (r0 : SimReg) (st : TapeState 4 Bool SimSym x) (v : List Bool),
      InvLoopSq st → HasBinAt st 1 v → v.length = (natToBits m).length →
      ∃ r1 st1 steps,
        bodySq.Exec x (r0, st) (r1, st1) steps bound ∧
        InvDoneSq st1 ∧ st1.work 1 = st.work 1 ∧ st1.workPos 1 = st.workPos 1 ∧
        steps + fourOnesOn 0 st1 ≤
          fourOnesOn 0 st + (23 * m + 18 * (natToBits m).length + 38) := by
    rintro r0 st v ⟨u, hbu, hlt, hulen, h0, h2, h3, hsp⟩ hbv _
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    rcases exec_copyBin (3 : Fin 4) 2 (by decide) (by omega) hsp h3 h2 with
      ⟨sa, sta, hea, hsta, ha3, ha2, hma, hspa⟩
    have ha0 := hasBinAt_of_pair (hma.2 0 (by decide) (by decide)) h0
    have ha1 := hasBinAt_of_pair (hma.2 1 (by decide) (by decide)) hbv
    have hb_acc : max 1 (Nat.clog 2 ((m - 1 - bitsVal v) * m + bitsVal (natToBits m) + 1)) ≤
        bound := by
      rw [bitsVal_natToBits]
      have hmul : (m - 1 - bitsVal v) * m + m ≤ m * m := by
        have h1 : m - 1 - bitsVal v + 1 ≤ m := by omega
        calc (m - 1 - bitsVal v) * m + m = (m - 1 - bitsVal v + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m h1
      have := nat_clog_two_mono (show (m - 1 - bitsVal v) * m + m + 1 ≤ bound + 1 by
        dsimp only [bound]; nlinarith)
      omega
    rcases exec_countDown_incBin (2 : Fin 4) (by decide) (by omega) hb_acc hspa ha0 ha2 with
      ⟨rb, sb, vb, stb, heb, hb0, hb2, _, hvb_len, _, hothb, hspb, hstb⟩
    rw [bitsVal_natToBits] at hb0
    have hmul_eq : (m - 1 - bitsVal v) * m + m = (m - bitsVal v) * m := by
      have h1 : m - 1 - bitsVal v + 1 = m - bitsVal v := by omega
      calc (m - 1 - bitsVal v) * m + m = (m - 1 - bitsVal v + 1) * m := by ring
        _ = (m - bitsVal v) * m := by rw [h1]
    rw [hmul_eq] at hb0
    have hb1 := hasBinAt_of_pair (hothb 1 (by decide) (by decide)) ha1
    have hb3 := hasBinAt_of_pair (hothb 3 (by decide) (by decide)) ha3
    rcases exec_clearBin 2 (r := rb) (by omega) hspb hb2 with
      ⟨sc, stc, hec, hstc, hc2, hmc, hspc⟩
    have hc0 := hasBinAt_of_pair (hmc.2 0 (by decide)) hb0
    have hc1 := hasBinAt_of_pair (hmc.2 1 (by decide)) hb1
    have hc3 := hasBinAt_of_pair (hmc.2 3 (by decide)) hb3
    have h4eq : fourOnesOn 0 sa = fourOnesOn 0 st :=
      fourOnesOn_congr 0 (hma.2 0 (by decide) (by decide)).1 (hma.2 0 (by decide) (by decide)).2
    have h4eq' : fourOnesOn 0 sc = fourOnesOn 0 sb :=
      fourOnesOn_congr 0 (hmc.2 0 (by decide)).1 (hmc.2 0 (by decide)).2
    refine ⟨rb, sc, sta + (stb + stc), hea.seq (heb.seq hec),
      ⟨v, hc1, by omega, hulen, hc0, hc2, hc3, hspc⟩, hc1.2.trans hbv.2.symm,
      hc1.1.trans hbv.1.symm, ?_⟩
    rw [h4eq', ← h4eq]; rw [bitsVal_natToBits] at hstb; rw [hvb_len] at hstc; omega
  have hInv0 : InvDoneSq s8 :=
    ⟨natToBits m, h81, by rw [bitsVal_natToBits], rfl,
      by simpa [bitsVal_natToBits] using h80, h82, h83, hsp8⟩
  rcases exec_countDownLoop 1 bodySq InvLoopSq InvDoneSq (fourOnesOn 0)
      (23 * m + 18 * (natToBits m).length + 38) (by omega)
      (fun _ h ↦ h.choose_spec.2.2.2.2.2.2) (fun _ h ↦ h.choose_spec.2.2.2.2.2.2)
      hDec_pos hDec_zero hbody hInv0 h81 with
    ⟨rEnd, sEnd, vEnd, st9, he9, _, ⟨u, hbu, _, _, h0End, _, _, hspEnd⟩, hbinEnd, hvEnd, _, _⟩
  obtain rfl := hasBinAt_unique sEnd 1 hbinEnd hbu
  rw [hvEnd, Nat.sub_zero] at h0End
  have heAll := he1.seq (he2.seq (he3.seq (he5.seq (he6.seq (he7.seq (he8.seq he9))))))
  have hre := regProg_exec_toMultiTapeTM_exact (r₀ := SimReg.init)
    (acceptCond := fun _ _ _ ↦ true) hspEnd heAll
  simp only [one_mul]
  exact ⟨⟨.inr true, sEnd.inPos, sEnd.inPos_le, sEnd.work, sEnd.workPos⟩, hre.reflTransGen,
    rfl, h0End.1, by simpa [bound, m, pow_two] using h0End.2⟩

/-- Concrete time-constructible function `fun n ↦ (n + 2)^3`. -/
theorem isTimeConstructible_cube_succ : IsTimeConstructible (fun n ↦ (n + 2) ^ 3) := by
  refine ⟨fun n ↦ le_trans (by omega) (Nat.le_self_pow (by decide) (n + 2)), 5, by omega, 125, ?_⟩
  let bodyInner : RegProg SimReg 5 Bool SimSym :=
    .seq (copyBin 4 3) (.seq (countDownLoop 3 (incBin 0)) (clearBin 3))
  let bodyOuter : RegProg SimReg 5 Bool SimSym :=
    .seq (copyBin 4 2) (.seq (countDownLoop 2 bodyInner) (clearBin 2))
  let prog : RegProg SimReg 5 Bool SimSym :=
    .seq (initSepBin 0) (.seq (initSepBin 1) (.seq (initSepBin 2) (.seq (initSepBin 3)
      (.seq (scanInputToCount 4) (.seq (incBin 4) (.seq (incBin 4)
        (.seq (copyBin 4 1) (countDownLoop 1 bodyOuter))))))))
  let M := prog.toMultiTapeTM SimReg.init (fun _ _ _ ↦ true)
  refine ⟨M, RegProg.isDeterministic_toMultiTapeTM _ _ _, fun x ↦ ?_⟩
  let m := x.length + 2
  let bound := m ^ 3
  have hm2 : 2 ≤ m := by omega
  have hm_sq : m ≤ m ^ 2 := by nlinarith
  have hm_cb : m ^ 2 ≤ bound := by dsimp only [bound]; nlinarith
  have hbd1 : 1 ≤ bound := by nlinarith
  have hlen_m : (natToBits m).length ≤ m := by
    rw [length_natToBits]; exact clog_two_add_three_le x.length
  let s₀ : TapeState 5 Bool SimSym x := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hs₀ : s₀.UsesSpace bound := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  rcases exec_initSepBin (k := 5) 0 (r := SimReg.init) hbd1 hs₀ rfl rfl with
    ⟨s1, he1, h10, hm1, hsp1⟩
  rcases exec_initSepBin (k := 5) 1 (r := SimReg.init) hbd1 hsp1 (hm1.2 1 (by decide)).2
      (hm1.2 1 (by decide)).1 with ⟨s2, he2, h21, hm2', hsp2⟩
  rcases exec_initSepBin (k := 5) 2 (r := SimReg.init) hbd1 hsp2
      ((hm2'.2 2 (by decide)).2.trans (hm1.2 2 (by decide)).2)
      ((hm2'.2 2 (by decide)).1.trans (hm1.2 2 (by decide)).1) with ⟨s3, he3, h32, hm3, hsp3⟩
  rcases exec_initSepBin (k := 5) 3 (r := SimReg.init) hbd1 hsp3
      ((hm3.2 3 (by decide)).2.trans ((hm2'.2 3 (by decide)).2.trans (hm1.2 3 (by decide)).2))
      ((hm3.2 3 (by decide)).1.trans ((hm2'.2 3 (by decide)).1.trans (hm1.2 3 (by decide)).1)) with
    ⟨s4, he4, h43, hm4, hsp4⟩
  have hb_scan : max 1 (Nat.clog 2 (x.length + 1)) ≤ bound := by
    have := nat_clog_two_mono (show x.length + 1 ≤ m + 1 by omega)
    rw [← length_natToBits m] at this; omega
  rcases exec_scanInputToCount 4 (r := SimReg.init) hb_scan hsp4
      (hm4.1.trans (hm3.1.trans (hm2'.1.trans hm1.1)))
      ((hm4.2 4 (by decide)).2.trans ((hm3.2 4 (by decide)).2.trans
        ((hm2'.2 4 (by decide)).2.trans (hm1.2 4 (by decide)).2)))
      ((hm4.2 4 (by decide)).1.trans ((hm3.2 4 (by decide)).1.trans
        ((hm2'.2 4 (by decide)).1.trans (hm1.2 4 (by decide)).1))) with
    ⟨s6, st6, he6, hst6, h64, _, h6oth, hsp6⟩
  have h60 := hasBinAt_of_pair (h6oth 0 (by decide)) (hasBinAt_of_pair (hm4.2 0 (by decide))
    (hasBinAt_of_pair (hm3.2 0 (by decide)) (hasBinAt_of_pair (hm2'.2 0 (by decide)) h10)))
  have h61 := hasBinAt_of_pair (h6oth 1 (by decide)) (hasBinAt_of_pair (hm4.2 1 (by decide))
    (hasBinAt_of_pair (hm3.2 1 (by decide)) h21))
  have h62 := hasBinAt_of_pair (h6oth 2 (by decide)) (hasBinAt_of_pair (hm4.2 2 (by decide)) h32)
  have h63 := hasBinAt_of_pair (h6oth 3 (by decide)) h43
  have hb_i1 : max 1 (incBits (natToBits x.length)).length ≤ bound := by
    rw [incBits_natToBits, length_natToBits]
    have := nat_clog_two_mono (show x.length + 1 + 1 ≤ m + 1 by omega)
    rw [← length_natToBits m] at this; omega
  rcases exec_incBin 4 (r :=
    SimReg.init) hb_i1 hsp6 h64 with ⟨s7, st7, he7, hst7, _, h74, hm7, hsp7⟩
  rw [incBits_natToBits] at h74
  have hb_i2 : max 1 (incBits (natToBits (x.length + 1))).length ≤ bound := by
    rw [incBits_natToBits, show x.length + 1 + 1 = m by omega]; omega
  rcases exec_incBin 4 (r :=
    SimReg.init) hb_i2 hsp7 h74 with ⟨s8, st8, he8, hst8, _, h84, hm8, hsp8⟩
  rw [incBits_natToBits, show x.length + 1 + 1 = m by omega] at h84
  have h80 := hasBinAt_of_pair (hm8.2 0 (by decide)) (hasBinAt_of_pair (hm7.2 0 (by decide)) h60)
  have h81 := hasBinAt_of_pair (hm8.2 1 (by decide)) (hasBinAt_of_pair (hm7.2 1 (by decide)) h61)
  have h82 := hasBinAt_of_pair (hm8.2 2 (by decide)) (hasBinAt_of_pair (hm7.2 2 (by decide)) h62)
  have h83 := hasBinAt_of_pair (hm8.2 3 (by decide)) (hasBinAt_of_pair (hm7.2 3 (by decide)) h63)
  rcases exec_copyBin (4 : Fin 5) 1 (by decide) (by omega) hsp8 h84 h81 with
    ⟨s9, st9, he9, hst9, h94, h91, hm9, hsp9⟩
  have h90 := hasBinAt_of_pair (hm9.2 0 (by decide) (by decide)) h80
  have h92 := hasBinAt_of_pair (hm9.2 2 (by decide) (by decide)) h82
  have h93 := hasBinAt_of_pair (hm9.2 3 (by decide) (by decide)) h83
  have hmid_exec : ∀ (rM : SimReg) (stM : TapeState 5 Bool SimSym x) (v1 : List Bool) (cur : ℕ),
      HasBinAt stM 1 v1 → HasBinAt stM 2 (natToBits m) → HasBinAt stM 3 [] →
      HasBinAt stM 4 (natToBits m) → HasBinAt stM 0 (natToBits cur) →
      cur + m ^ 2 ≤ bound → stM.UsesSpace bound →
      ∃ rM' stM' stepsM,
        (countDownLoop 2 bodyInner).Exec x (rM, stM) (rM', stM') stepsM bound ∧
        HasBinAt stM' 0 (natToBits (cur + m ^ 2)) ∧
        HasBinAt stM' 1 v1 ∧ (∃ v2, HasBinAt stM' 2 v2 ∧ bitsVal v2 = 0 ∧
          v2.length = (natToBits m).length) ∧
        HasBinAt stM' 3 [] ∧ HasBinAt stM' 4 (natToBits m) ∧ stM'.UsesSpace bound ∧
        stepsM + fourOnesOn 0 stM' ≤ fourOnesOn 0 stM + 77 * m ^ 2 := by
    intro rM stM v1 cur hv1 hv2 hv3 hv4 hv0 hcur hspM
    let InvLoopM : TapeState 5 Bool SimSym x → Prop := fun st ↦
      ∃ v2 : List Bool, HasBinAt st 2 v2 ∧ bitsVal v2 < m ∧ v2.length = (natToBits m).length ∧
        HasBinAt st 0 (natToBits (cur + (m - 1 - bitsVal v2) * m)) ∧
        HasBinAt st 1 v1 ∧ HasBinAt st 3 [] ∧ HasBinAt st 4 (natToBits m) ∧ st.UsesSpace bound
    let InvDoneM : TapeState 5 Bool SimSym x → Prop := fun st ↦
      ∃ v2 : List Bool, HasBinAt st 2 v2 ∧ bitsVal v2 ≤ m ∧ v2.length = (natToBits m).length ∧
        HasBinAt st 0 (natToBits (cur + (m - bitsVal v2) * m)) ∧
        HasBinAt st 1 v1 ∧ HasBinAt st 3 [] ∧ HasBinAt st 4 (natToBits m) ∧ st.UsesSpace bound
    have hDecM_pos : ∀ (st st' : TapeState 5 Bool SimSym x) (v : List Bool),
        InvDoneM st → HasBinAt st 2 v → 0 < bitsVal v → HasBinAt st' 2 (decBits v) →
        (∀ j : Fin 5, j ≠ 2 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
        st'.inPos = st.inPos → st'.UsesSpace bound →
        fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvLoopM st' := by
      rintro st st' v ⟨u, hbu, hle, hulen, h0, h1, h3, h4, _⟩ hbv hpos hbv' hmod _ hsp'
      obtain rfl := hasBinAt_unique st 2 hbv hbu
      refine ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2,
        decBits v, hbv', by rw [bitsVal_decBits hpos]; omega, by rw [length_decBits, hulen], ?_,
        hasBinAt_of_pair (hmod 1 (by decide)) h1, hasBinAt_of_pair (hmod 3 (by decide)) h3,
        hasBinAt_of_pair (hmod 4 (by decide)) h4, hsp'⟩
      have hsub : cur + (m - 1 - bitsVal (decBits v)) * m = cur + (m - bitsVal v) * m := by
        rw [bitsVal_decBits hpos]; congr 2; omega
      rw [hsub]; exact hasBinAt_of_pair (hmod 0 (by decide)) h0
    have hDecM_zero : ∀ (st st' : TapeState 5 Bool SimSym x) (v : List Bool),
        InvDoneM st → HasBinAt st 2 v → bitsVal v = 0 → HasBinAt st' 2 v →
        (∀ j : Fin 5, j ≠ 2 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
        st'.inPos = st.inPos → st'.UsesSpace bound →
        fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvDoneM st' := by
      rintro st st' v ⟨u, hbu, hle, hulen, h0, h1, h3, h4, _⟩ hbv _ hbv' hmod _ hsp'
      obtain rfl := hasBinAt_unique st 2 hbv hbu
      exact ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2, v, hbv', hle, hulen,
        hasBinAt_of_pair (hmod 0 (by decide)) h0, hasBinAt_of_pair (hmod 1 (by decide)) h1,
        hasBinAt_of_pair (hmod 3 (by decide)) h3, hasBinAt_of_pair (hmod 4 (by decide)) h4, hsp'⟩
    have hbodyM : ∀ (r0 : SimReg) (st : TapeState 5 Bool SimSym x) (v : List Bool),
        InvLoopM st → HasBinAt st 2 v → v.length = (natToBits m).length →
        ∃ r1 st1 steps,
          bodyInner.Exec x (r0, st) (r1, st1) steps bound ∧
          InvDoneM st1 ∧ st1.work 2 = st.work 2 ∧ st1.workPos 2 = st.workPos 2 ∧
          steps + fourOnesOn 0 st1 ≤ fourOnesOn 0 st + 60 * m := by
      rintro r0 st v ⟨u, hbu, hlt, hulen, h0, h1, h3, h4, hsp⟩ hbv _
      obtain rfl := hasBinAt_unique st 2 hbv hbu
      rcases exec_copyBin (4 : Fin 5) 3 (by decide) (by omega) hsp h4 h3 with
        ⟨sa, sta, hea, hsta, ha4, ha3, hma, hspa⟩
      have ha0 := hasBinAt_of_pair (hma.2 0 (by decide) (by decide)) h0
      have ha1 := hasBinAt_of_pair (hma.2 1 (by decide) (by decide)) h1
      have ha2 := hasBinAt_of_pair (hma.2 2 (by decide) (by decide)) hbv
      have hb_acc : max 1 (Nat.clog 2
          (cur + (m - 1 - bitsVal v) * m + bitsVal (natToBits m) + 1)) ≤ bound := by
        rw [bitsVal_natToBits]
        have hmul : (m - 1 - bitsVal v) * m + m ≤ m ^ 2 := by
          have h1 : m - 1 - bitsVal v + 1 ≤ m := by omega
          calc (m - 1 - bitsVal v) * m + m = (m - 1 - bitsVal v + 1) * m := by ring
            _ ≤ m * m := Nat.mul_le_mul_right m h1
            _ = m ^ 2 := by ring
        have := nat_clog_two_mono (show cur + (m - 1 - bitsVal v) * m + m + 1 ≤ bound + 1 by omega)
        have := clog_two_succ_le_self hbd1
        omega
      rcases exec_countDown_incBin (3 : Fin 5) (by decide) (by omega) hb_acc hspa ha0 ha3 with
        ⟨rb, sb, vb, stb, heb, hb0, hb3, _, hvb_len, _, hothb, hspb, hstb⟩
      rw [bitsVal_natToBits] at hb0
      have hmul_eq : cur + (m - 1 - bitsVal v) * m + m = cur + (m - bitsVal v) * m := by
        have h1 : m - 1 - bitsVal v + 1 = m - bitsVal v := by omega
        calc cur + (m - 1 - bitsVal v) * m + m = cur + (m - 1 - bitsVal v + 1) * m := by ring
          _ = cur + (m - bitsVal v) * m := by rw [h1]
      rw [hmul_eq] at hb0
      have hb1 := hasBinAt_of_pair (hothb 1 (by decide) (by decide)) ha1
      have hb2 := hasBinAt_of_pair (hothb 2 (by decide) (by decide)) ha2
      have hb4 := hasBinAt_of_pair (hothb 4 (by decide) (by decide)) ha4
      rcases exec_clearBin 3 (r := rb) (by omega) hspb hb3 with
        ⟨sc, stc, hec, hstc, hc3, hmc, hspc⟩
      have hc0 := hasBinAt_of_pair (hmc.2 0 (by decide)) hb0
      have hc1 := hasBinAt_of_pair (hmc.2 1 (by decide)) hb1
      have hc2 := hasBinAt_of_pair (hmc.2 2 (by decide)) hb2
      have hc4 := hasBinAt_of_pair (hmc.2 4 (by decide)) hb4
      have h4eq : fourOnesOn 0 sa = fourOnesOn 0 st :=
        fourOnesOn_congr 0 (hma.2 0 (by decide) (by decide)).1 (hma.2 0 (by decide) (by decide)).2
      have h4eq' : fourOnesOn 0 sc = fourOnesOn 0 sb :=
        fourOnesOn_congr 0 (hmc.2 0 (by decide)).1 (hmc.2 0 (by decide)).2
      refine ⟨rb, sc, sta + (stb + stc), hea.seq (heb.seq hec),
        ⟨v, hc2, by omega, hulen, hc0, hc1, hc3, hc4, hspc⟩,
        hc2.2.trans hbv.2.symm, hc2.1.trans hbv.1.symm, ?_⟩
      rw [h4eq', ← h4eq]; rw [bitsVal_natToBits] at hstb; rw [hvb_len] at hstc; omega
    have hInvM0 : InvDoneM stM :=
      ⟨natToBits m, hv2, by rw [bitsVal_natToBits], rfl,
        by simpa [bitsVal_natToBits] using hv0, hv1, hv3, hv4, hspM⟩
    rcases exec_countDownLoop 2 bodyInner InvLoopM InvDoneM (fourOnesOn 0) (60 * m)
        (by omega) (fun _ h ↦ h.choose_spec.2.2.2.2.2.2.2)
        (fun _ h ↦ h.choose_spec.2.2.2.2.2.2.2) hDecM_pos hDecM_zero hbodyM hInvM0 hv2 with
      ⟨rM', stM', v2End, stM, heM, _, ⟨u, hbu, _, _, h0M', h1M', h3M', h4M', hspM'⟩,
        hbin2M, hv2M, hv2lenM, hstM⟩
    obtain rfl := hasBinAt_unique stM' 2 hbin2M hbu
    rw [hv2M, Nat.sub_zero, ← pow_two] at h0M'
    rw [bitsVal_natToBits] at hstM
    have hbdM : (60 * m + 12) * m + 8 * (natToBits m).length + 25 ≤ 77 * m ^ 2 := by
      nlinarith only [hm2, hlen_m]
    exact ⟨rM', stM', stM, heM, h0M', h1M', ⟨v2End, hbin2M, hv2M, hv2lenM⟩, h3M', h4M',
      hspM', by omega⟩
  let InvLoopO : TapeState 5 Bool SimSym x → Prop := fun st ↦
    ∃ v1 : List Bool, HasBinAt st 1 v1 ∧ bitsVal v1 < m ∧ v1.length = (natToBits m).length ∧
      HasBinAt st 0 (natToBits ((m - 1 - bitsVal v1) * m ^ 2)) ∧
      HasBinAt st 2 [] ∧ HasBinAt st 3 [] ∧ HasBinAt st 4 (natToBits m) ∧ st.UsesSpace bound
  let InvDoneO : TapeState 5 Bool SimSym x → Prop := fun st ↦
    ∃ v1 : List Bool, HasBinAt st 1 v1 ∧ bitsVal v1 ≤ m ∧ v1.length = (natToBits m).length ∧
      HasBinAt st 0 (natToBits ((m - bitsVal v1) * m ^ 2)) ∧
      HasBinAt st 2 [] ∧ HasBinAt st 3 [] ∧ HasBinAt st 4 (natToBits m) ∧ st.UsesSpace bound
  have hDecO_pos : ∀ (st st' : TapeState 5 Bool SimSym x) (v : List Bool),
      InvDoneO st → HasBinAt st 1 v → 0 < bitsVal v → HasBinAt st' 1 (decBits v) →
      (∀ j : Fin 5, j ≠ 1 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvLoopO st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, h0, h2, h3, h4, _⟩ hbv hpos hbv' hmod _ hsp'
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    refine ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2,
      decBits v, hbv', by rw [bitsVal_decBits hpos]; omega, by rw [length_decBits, hulen], ?_,
      hasBinAt_of_pair (hmod 2 (by decide)) h2, hasBinAt_of_pair (hmod 3 (by decide)) h3,
      hasBinAt_of_pair (hmod 4 (by decide)) h4, hsp'⟩
    have hsub : (m - 1 - bitsVal (decBits v)) * m ^ 2 = (m - bitsVal v) * m ^ 2 := by
      rw [bitsVal_decBits hpos]; congr 1; omega
    rw [hsub]; exact hasBinAt_of_pair (hmod 0 (by decide)) h0
  have hDecO_zero : ∀ (st st' : TapeState 5 Bool SimSym x) (v : List Bool),
      InvDoneO st → HasBinAt st 1 v → bitsVal v = 0 → HasBinAt st' 1 v →
      (∀ j : Fin 5, j ≠ 1 → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.inPos = st.inPos → st'.UsesSpace bound →
      fourOnesOn 0 st' = fourOnesOn 0 st ∧ InvDoneO st' := by
    rintro st st' v ⟨u, hbu, hle, hulen, h0, h2, h3, h4, _⟩ hbv _ hbv' hmod _ hsp'
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    exact ⟨fourOnesOn_congr 0 (hmod 0 (by decide)).1 (hmod 0 (by decide)).2, v, hbv', hle, hulen,
      hasBinAt_of_pair (hmod 0 (by decide)) h0, hasBinAt_of_pair (hmod 2 (by decide)) h2,
      hasBinAt_of_pair (hmod 3 (by decide)) h3, hasBinAt_of_pair (hmod 4 (by decide)) h4, hsp'⟩
  have hbodyO : ∀ (r0 : SimReg) (st : TapeState 5 Bool SimSym x) (v : List Bool),
      InvLoopO st → HasBinAt st 1 v → v.length = (natToBits m).length →
      ∃ r1 st1 steps,
        bodyOuter.Exec x (r0, st) (r1, st1) steps bound ∧
        InvDoneO st1 ∧ st1.work 1 = st.work 1 ∧ st1.workPos 1 = st.workPos 1 ∧
        steps + fourOnesOn 0 st1 ≤ fourOnesOn 0 st + 86 * m ^ 2 := by
    rintro r0 st v ⟨u, hbu, hlt, hulen, h0, h2, h3, h4, hsp⟩ hbv _
    obtain rfl := hasBinAt_unique st 1 hbv hbu
    rcases exec_copyBin (4 : Fin 5) 2 (by decide) (by omega) hsp h4 h2 with
      ⟨sa, sta, hea, hsta, ha4, ha2, hma, hspa⟩
    have ha0 := hasBinAt_of_pair (hma.2 0 (by decide) (by decide)) h0
    have ha1 := hasBinAt_of_pair (hma.2 1 (by decide) (by decide)) hbv
    have ha3 := hasBinAt_of_pair (hma.2 3 (by decide) (by decide)) h3
    have hcur_le : (m - 1 - bitsVal v) * m ^ 2 + m ^ 2 ≤ bound := by
      have h1 : m - 1 - bitsVal v + 1 ≤ m := by omega
      calc (m - 1 - bitsVal v) * m ^ 2 + m ^ 2 = (m - 1 - bitsVal v + 1) * m ^ 2 := by ring
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) h1
        _ = bound := by dsimp only [bound]; ring
    rcases hmid_exec r0 sa v ((m - 1 - bitsVal v) * m ^ 2) ha1 ha2 ha3 ha4 ha0 hcur_le hspa with
      ⟨rb, sb, stb, heb, hb0, hb1, ⟨v2, hb2, _, hv2len⟩, hb3, hb4, hspb, hstb⟩
    have hmul_eq : (m - 1 - bitsVal v) * m ^ 2 + m ^ 2 = (m - bitsVal v) * m ^ 2 := by
      have h1 : m - 1 - bitsVal v + 1 = m - bitsVal v := by omega
      calc (m - 1 - bitsVal v) * m ^ 2 + m ^ 2 = (m - 1 - bitsVal v + 1) * m ^ 2 := by ring
        _ = (m - bitsVal v) * m ^ 2 := by rw [h1]
    rw [hmul_eq] at hb0
    rcases exec_clearBin 2 (r := rb) (by omega) hspb hb2 with
      ⟨sc, stc, hec, hstc, hc2, hmc, hspc⟩
    have hc0 := hasBinAt_of_pair (hmc.2 0 (by decide)) hb0
    have hc1 := hasBinAt_of_pair (hmc.2 1 (by decide)) hb1
    have hc3 := hasBinAt_of_pair (hmc.2 3 (by decide)) hb3
    have hc4 := hasBinAt_of_pair (hmc.2 4 (by decide)) hb4
    have h4eq : fourOnesOn 0 sa = fourOnesOn 0 st :=
      fourOnesOn_congr 0 (hma.2 0 (by decide) (by decide)).1 (hma.2 0 (by decide) (by decide)).2
    have h4eq' : fourOnesOn 0 sc = fourOnesOn 0 sb :=
      fourOnesOn_congr 0 (hmc.2 0 (by decide)).1 (hmc.2 0 (by decide)).2
    refine ⟨rb, sc, sta + (stb + stc), hea.seq (heb.seq hec),
      ⟨v, hc1, by omega, hulen, hc0, hc2, hc3, hc4, hspc⟩, hc1.2.trans hbv.2.symm,
      hc1.1.trans hbv.1.symm, ?_⟩
    rw [h4eq', ← h4eq]; rw [hv2len] at hstc
    nlinarith only [hm2, hlen_m, hsta, hstb, hstc]
  have hInvO0 : InvDoneO s9 :=
    ⟨natToBits m, h91, by rw [bitsVal_natToBits], rfl,
      by simpa [bitsVal_natToBits] using h90, h92, h93, h94, hsp9⟩
  rcases exec_countDownLoop 1 bodyOuter InvLoopO InvDoneO (fourOnesOn 0) (86 * m ^ 2)
      (by omega) (fun _ h ↦ h.choose_spec.2.2.2.2.2.2.2)
      (fun _ h ↦ h.choose_spec.2.2.2.2.2.2.2) hDecO_pos hDecO_zero hbodyO hInvO0 h91 with
    ⟨rEnd, sEnd, vEnd, st10, he10, _, ⟨u, hbu, _, _, h0End, _, _, _, hspEnd⟩,
      hbinEnd, hvEnd, _, hst10⟩
  obtain rfl := hasBinAt_unique sEnd 1 hbinEnd hbu
  rw [hvEnd, Nat.sub_zero] at h0End
  have hcb_eq : m * m ^ 2 = (x.length + 2) ^ 3 := by dsimp only [m]; ring
  rw [hcb_eq] at h0End
  have heAll := he1.seq (he2.seq (he3.seq (he4.seq (he6.seq (he7.seq (he8.seq (he9.seq he10)))))))
  have hre := regProg_exec_toMultiTapeTM_exact (r₀ := SimReg.init)
    (acceptCond := fun _ _ _ ↦ true) hspEnd heAll
  have h4s9 : fourOnesOn 0 s9 = 0 := by rw [fourOnesOn_eq 0 s9 h90]; rfl
  rw [h4s9, bitsVal_natToBits] at hst10
  have htime : 2 + (2 + (2 + (2 + (st6 + (st7 + (st8 + (st9 + st10))))))) + 1 ≤
      125 * (x.length + 2) ^ 3 := by
    have hst10' : st10 ≤ (86 * m ^ 2 + 12) * m + 8 * (natToBits m).length + 25 := by omega
    have hto1 : trailingOnes (natToBits x.length) ≤ m :=
      le_trans (trailingOnes_le_length _) (by
        rw [length_natToBits]; exact le_trans (nat_clog_two_mono (by omega))
          (clog_two_add_three_le x.length))
    have hto2 : trailingOnes (natToBits (x.length + 1)) ≤ m :=
      le_trans (trailingOnes_le_length _) (by
        rw [length_natToBits]; exact le_trans (nat_clog_two_mono (by omega))
          (clog_two_add_three_le x.length))
    have hlen_m' : (natToBits (x.length + 1 + 1)).length ≤ m := hlen_m
    have hmc : m ^ 3 = (x.length + 2) ^ 3 := rfl
    have hm_le_cb : 4 * m ≤ m ^ 3 := by
      have : 4 ≤ m ^ 2 := by nlinarith only [hm2]
      nlinarith only [this, hm2]
    have h8_le_cb : 8 ≤ m ^ 3 := by nlinarith only [hm2, hm_le_cb]
    have hst10'' : st10 ≤ 86 * m ^ 3 + 12 * m + 8 * m + 25 := by
      have : (86 * m ^ 2 + 12) * m = 86 * m ^ 3 + 12 * m := by ring
      omega
    omega
  exact ⟨⟨.inr true, sEnd.inPos, sEnd.inPos_le, sEnd.work, sEnd.workPos⟩,
    (hre.mono_rel fun _ _ h ↦ h.2.2).reachesWithin htime, rfl, h0End.1, h0End.2⟩

/-- Non-vacuity witness exercising concrete space- and time-constructible bounds. -/
private theorem witness_constructibleBounds :
    IsSpaceConstructible (fun n ↦ n + 2) ∧
    IsSpaceConstructible (fun n ↦ (n + 2) ^ 2) ∧
    IsTimeConstructible (fun n ↦ (n + 2) ^ 3) :=
  ⟨isSpaceConstructible_succ, isSpaceConstructible_sq_succ, isTimeConstructible_cube_succ⟩

end PaperLib.Computability.SchaeferHolantKernel
