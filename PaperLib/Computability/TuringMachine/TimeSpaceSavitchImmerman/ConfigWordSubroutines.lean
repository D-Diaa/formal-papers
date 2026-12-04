module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Configuration-Word Subroutines: Initialization, Copy, Equality, and Base-`B` Increment

Formalization under standard Lean axioms of the core fenced configuration-word `RegProg`
subroutines over `CfgSym M := SimSym ⊕ CfgCell M`: left-sentinel walking (`walkBackCfgSep`),
binary countdown loops (`countDownCfgLoop`, `repeatCfgS`), initialization of the all-zero and
initial space-`s` configuration words (`initZeroCfgWord`, `initStartCfgWord`), copying
(`copyCfgWord`), equality checking (`eqCfgWord`), and little-endian base-`cfgBase M` increment
(`incCfgWord`).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.walkBackCfgSep`,
  `PaperLib.Computability.SchaeferHolantKernel.countDownCfgLoop`,
  `PaperLib.Computability.SchaeferHolantKernel.repeatCfgS`: configuration-tape loop combinators.
- `PaperLib.Computability.SchaeferHolantKernel.initZeroCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.initStartCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.copyCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.eqCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.incCfgWord`: verified configuration-word programs.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exec_initZeroCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_initStartCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_copyCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_eqCfgWord`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_incCfgWord`: exact execution soundness and
  workspace bounds for all configuration-word subroutines.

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

/-! ### Section 1: Walk-Back and Countdown Combinators on `CfgSym M` -/

/-- Walk left on tape `t` over `CfgSym M` until hitting `.inl .sep`. -/
@[expose] def walkBackCfgSep {M : SpaceTM Bool} {k : ℕ} (t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .whileLoop (fun _ _ w ↦ decide (w t ≠ some (.inl .sep)))
    (.actOne t fun r sym ↦ (r, sym, .left))

/-- Execution correctness for `walkBackCfgSep`. -/
theorem exec_walkBackCfgSep {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {s : TapeState k Bool (CfgSym M) input} {bound d : ℕ}
    (hb1 : 1 ≤ bound) (hs : s.UsesSpace bound) (f : ℤ → Option (CfgSym M)) (hf : s.work t = f)
    (hsep : f (-1) = some (.inl .sep)) (hd : s.workPos t = (d : ℤ) - 1)
    (hnsep : ∀ m : ℕ, m < d → f (m : ℤ) ≠ some (.inl .sep)) (hbd : d - 1 ≤ bound) :
    ∃ s' : TapeState k Bool (CfgSym M) input, ∃ steps : ℕ,
      (walkBackCfgSep t).Exec input (r, s) (r, s') steps bound ∧
      s'.workPos t = -1 ∧ s'.work t = f ∧ OnlyModifies t s s' ∧ s'.UsesSpace bound := by
  let cond : RegTapeTest (CfgReg M) k Bool (CfgSym M) :=
    fun _ _ w ↦ decide (w t ≠ some (.inl .sep))
  let body : RegProg (CfgReg M) k Bool (CfgSym M) := .actOne t fun r sym ↦ (r, sym, .left)
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ d ∧ rs.2.workPos t = (m : ℤ) - 1 ∧ rs.2.work t = f ∧
      OnlyModifies t s rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (rs.2.workPos t + 1).toNat
  have hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps, body.Exec input rs rs' steps bound ∧ Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hmpos, hmw, hmod, hreq, hsp⟩ hcond
    dsimp only at hmpos hmw hmod hreq hsp
    cases m with
    | zero =>
      have hc : s'.work t (s'.workPos t) ≠ some (.inl .sep) := by simpa [cond] using hcond
      simp only [Nat.cast_zero, zero_sub] at hmpos
      rw [hmpos, hmw, hsep] at hc; exact absurd rfl hc
    | succ m' =>
      have hm' : m' ≤ d - 1 := by omega
      have hpos : |s'.workPos t + HeadMove.left.toInt| ≤ (bound : ℤ) := by
        have h1 : (m' : ℤ) ≤ bound := by exact_mod_cast le_trans hm' hbd
        have hb1' : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
        rw [hmpos, HeadMove.toInt_left, abs_le]; constructor <;> omega
      have hact := RegProg.Exec.actOne t
        (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ (r, sym, HeadMove.left))
        (r := r') hsp hpos (Or.inr (hsp t).1)
      dsimp only at hact
      refine ⟨_, 1, hact.1, ⟨m', by omega, ?_, ?_, hmod.trans hact.2.2, hreq, hact.2.1⟩, ?_⟩
      · simp only [Function.update_self, HeadMove.toInt_left, hmpos]; omega
      · dsimp only; rw [Function.update_self, Function.update_eq_self, hmw]
      · simp only [Φ, Function.update_self, HeadMove.toInt_left, hmpos]; omega
  rcases RegProg.Exec.while_potential Inv Φ (fun _ ⟨_, _, _, _, _, _, hsp⟩ ↦ hsp) hstep
      (2 * d) (r, s) (by simp only [Φ, hd]; ring_nf; omega)
      ⟨d, le_rfl, hd, hf, OnlyModifies.refl t s, rfl, hs⟩ with
    ⟨⟨r_end, s_end⟩, steps, he, ⟨m, hm, hmpos, hmw, hmod, hr_eq, hsp_end⟩, hfalse, _⟩
  dsimp only at hmpos hmw hmod hr_eq hsp_end
  have hm0 : m = 0 := by
    by_contra hne
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hne' : s_end.work t (s_end.workPos t) ≠ some (.inl .sep) := by
      rw [hmpos, hmw]; convert hnsep m' (by omega); omega
    dsimp only [cond] at hfalse
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse
    exact hne' hfalse
  subst hm0; subst hr_eq
  exact ⟨s_end, steps, he, by rw [hmpos]; rfl, hmw, hmod, hsp_end⟩

/-- Repeat `body` exactly `bitsVal v₀` times using binary counter tape `cnt` over `CfgSym M`. -/
@[expose] def countDownCfgLoop {M : SpaceTM Bool} {k : ℕ} (cnt : Fin k)
    (body : RegProg (CfgReg M) k Bool (CfgSym M)) : RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (liftSimProg (decOrZeroBin cnt))
    (.whileLoop (fun r _ _ ↦ r.sim.ok) (.seq body (liftSimProg (decOrZeroBin cnt))))

/-- Correctness of `countDownCfgLoop` with invariant `Inv : ℕ → TapeState → Prop`. -/
theorem exec_countDownCfgLoop {M : SpaceTM Bool} {k : ℕ} (cnt : Fin k)
    (body : RegProg (CfgReg M) k Bool (CfgSym M)) {input : List Bool} {r : CfgReg M}
    {s : TapeState k Bool (CfgSym M) input} {bound : ℕ} {v₀ : List Bool}
    (Inv : ℕ → TapeState k Bool (CfgSym M) input → Prop)
    (hb : max 1 v₀.length ≤ bound)
    (hSpace : ∀ t st, Inv t st → st.UsesSpace bound)
    (hExt : ∀ t (st st' : TapeState k Bool (CfgSym M) input), Inv t st → st'.inPos = st.inPos →
      (∀ j, j ≠ cnt → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.UsesSpace bound → Inv t st')
    (hbody : ∀ t < bitsVal v₀, ∀ (r0 : CfgReg M) (st : TapeState k Bool (CfgSym M) input),
      Inv t st → ∃ r1 st1 steps, body.Exec input (r0, st) (r1, st1) steps bound ∧
        Inv (t + 1) st1 ∧ st1.work cnt = st.work cnt ∧ st1.workPos cnt = st.workPos cnt)
    (hInv0 : Inv 0 s) (hv0 : HasSimBinAt s cnt v₀) :
    ∃ r_end s_end v_end steps,
      (countDownCfgLoop cnt body).Exec input (r, s) (r_end, s_end) steps bound ∧
      Inv (bitsVal v₀) s_end ∧ HasSimBinAt s_end cnt v_end ∧ v_end.length = v₀.length ∧
      s_end.UsesSpace bound := by
  let N := bitsVal v₀
  have hdec0 := exec_lift_decOrZeroBin cnt hb (hSpace 0 s hInv0) hv0 (r := r)
  rcases hdec0 with ⟨s0, st0, he0, hv0', hmod0, hsp0⟩
  let InvW : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ v : List Bool, HasSimBinAt rs.2 cnt v ∧ v.length = v₀.length ∧ rs.2.UsesSpace bound ∧
      (rs.1.sim.ok = true → bitsVal v < N ∧ Inv (N - 1 - bitsVal v) rs.2) ∧
      (rs.1.sim.ok = false → bitsVal v = 0 ∧ Inv N rs.2)
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ := fun rs ↦
    if rs.1.sim.ok then
      by
        classical
        exact if h : ∃ v, HasSimBinAt rs.2 cnt v then bitsVal h.choose + 1 else 0
    else 0
  have hbin_uniq : ∀ (st : TapeState k Bool (CfgSym M) input) {u w : List Bool},
      HasSimBinAt st cnt u → HasSimBinAt st cnt w → u = w := fun st u w hu hw ↦ by
    have h1 := (hasSimBinAt_proj hu).2.symm.trans (hasSimBinAt_proj hw).2
    have hlen : u.length = w.length := by
      by_contra hne; cases lt_or_gt_of_ne hne with
      | inl hlt =>
        have hc := congrFun h1 (u.length : ℤ)
        rw [encodeBits_ge_len le_rfl, encodeBits_nat hlt] at hc; cases hc
      | inr hgt =>
        have hc := congrFun h1 (w.length : ℤ)
        rw [encodeBits_nat hgt, encodeBits_ge_len le_rfl] at hc; cases hc
    apply List.ext_getElem hlen; intro i hi _
    have hc := congrFun h1 (i : ℤ)
    rw [encodeBits_nat hi, encodeBits_nat (by omega)] at hc
    have hbit : u.getD i false = w.getD i false := by simpa using hc
    simpa [List.getD_eq_getElem?_getD, hi, show i < w.length by omega] using hbit
  have hΦ_eq : ∀ (r' : CfgReg M) (st : TapeState k Bool (CfgSym M) input) (v : List Bool),
      r'.sim.ok = true → HasSimBinAt st cnt v → Φ (r', st) = bitsVal v + 1 :=
    fun r' st v hok hv ↦ by
      classical
      have hex : ∃ u, HasSimBinAt st cnt u := ⟨v, hv⟩
      simp only [Φ, hok, ↓reduceIte, hex, ↓reduceDIte]
      rw [hbin_uniq st hex.choose_spec hv]
  have hwhile : ∀ (m : ℕ) (rs : RegState (CfgReg M) k Bool (CfgSym M) input),
      Φ rs ≤ m → InvW rs →
      ∃ rs' steps, (RegProg.whileLoop (fun r _ _ ↦ r.sim.ok)
        (.seq body (liftSimProg (decOrZeroBin cnt)))).Exec input rs rs' steps bound ∧
        InvW rs' ∧ rs'.1.sim.ok = false := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro rs hm hI
      cases hok : rs.1.sim.ok with
      | false =>
        exact ⟨rs, 1, RegProg.Exec.while_false hI.choose_spec.2.2.1 hok, hI, hok⟩
      | true =>
        rcases hI with ⟨v, hv, hvlen, hsp, ht, _⟩
        rcases ht hok with ⟨hvlt, hInv_t⟩
        have hΦrs : Φ rs = bitsVal v + 1 := by
          rcases rs with ⟨r', s'⟩; exact hΦ_eq r' s' v hok hv
        rcases hbody (N - 1 - bitsVal v) (by omega) rs.1 rs.2 hInv_t with
          ⟨r1, s1, st1, heb, hInv1, hwc, hpc⟩
        have hv1 : HasSimBinAt s1 cnt v := ⟨hpc.trans hv.1, hwc.trans hv.2⟩
        rcases exec_lift_decOrZeroBin cnt (hvlen ▸ hb) (hSpace _ s1 hInv1) hv1 (r := r1) with
          ⟨s2, st2, hed, hv2, hmod2, hsp2⟩
        let r2 := { r1 with sim := { r1.sim with ok := decide (0 < bitsVal v) } }
        have hI2 : InvW (r2, s2) := by
          by_cases hpos : 0 < bitsVal v
          · refine ⟨decBits v, by simpa [hpos] using hv2, by rw [length_decBits, hvlen], hsp2,
              fun _ ↦ ⟨by rw [bitsVal_decBits hpos]; omega, ?_⟩, fun hf ↦ by simp [r2, hpos] at hf⟩
            have hsub : N - 1 - bitsVal (decBits v) = N - 1 - bitsVal v + 1 := by
              rw [bitsVal_decBits hpos]; omega
            rw [hsub]
            exact hExt _ s1 s2 hInv1 hmod2.1 hmod2.2 hsp2
          · have hvz : bitsVal v = 0 := Nat.eq_zero_of_not_pos hpos
            refine ⟨v, by simpa [hpos] using hv2, hvlen, hsp2,
              fun ht' ↦ by simp [r2, hpos] at ht', fun _ ↦ ⟨hvz, ?_⟩⟩
            have hsub : N - 1 - bitsVal v + 1 = N := by omega
            rw [← hsub]
            exact hExt _ s1 s2 hInv1 hmod2.1 hmod2.2 hsp2
        have hΦlt : Φ (r2, s2) < m := by
          by_cases hpos : 0 < bitsVal v
          · have hok2 : r2.sim.ok = true := by simp [r2, hpos]
            rw [hΦ_eq r2 s2 (decBits v) hok2 (by simpa [hpos] using hv2), bitsVal_decBits hpos]
            omega
          · have hok2 : r2.sim.ok = false := by simp [r2, hpos]
            simp only [Φ, hok2, Bool.false_eq_true, ↓reduceIte]; omega
        rcases ih (Φ (r2, s2)) hΦlt (r2, s2) le_rfl hI2 with ⟨re, stW, heW, hIe, hoke⟩
        exact ⟨re, st1 + st2 + stW + 1,
          RegProg.Exec.while_true hsp hok (heb.seq hed) heW, hIe, hoke⟩
  let r0 := { r with sim := { r.sim with ok := decide (0 < bitsVal v₀) } }
  have hI0 : InvW (r0, s0) := by
    by_cases hpos : 0 < bitsVal v₀
    · refine ⟨decBits v₀, by simpa [hpos] using hv0', length_decBits v₀, hsp0,
        fun _ ↦ ⟨by rw [bitsVal_decBits hpos]; omega, ?_⟩, fun hf ↦ by simp [r0, hpos] at hf⟩
      have hsub : N - 1 - bitsVal (decBits v₀) = 0 := by rw [bitsVal_decBits hpos]; omega
      rw [hsub]
      exact hExt 0 s s0 hInv0 hmod0.1 hmod0.2 hsp0
    · have hvz : bitsVal v₀ = 0 := Nat.eq_zero_of_not_pos hpos
      refine ⟨v₀, by simpa [hpos] using hv0', rfl, hsp0,
        fun ht' ↦ by simp [r0, hpos] at ht', fun _ ↦ ⟨hvz, ?_⟩⟩
      change Inv (bitsVal v₀) s0; rw [hvz]
      exact hExt 0 s s0 hInv0 hmod0.1 hmod0.2 hsp0
  rcases hwhile (Φ (r0, s0)) (r0, s0) le_rfl hI0 with
    ⟨⟨re, se⟩, stW, heW, ⟨ve, hve, hvelen, hspe, _, hfe⟩, hoke⟩
  exact ⟨re, se, ve, st0 + stW, he0.seq heW, (hfe hoke).2, hve, hvelen, hspe⟩

/-- Repeat `body` exactly `L` times where `sT` holds `natToBits L` and `tmpT` holds `[]`. -/
@[expose] def repeatCfgS {M : SpaceTM Bool} {k : ℕ} (sT tmpT : Fin k)
    (body : RegProg (CfgReg M) k Bool (CfgSym M)) : RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (liftSimProg (copyBin sT tmpT))
    (.seq (countDownCfgLoop tmpT body) (liftSimProg (clearBin tmpT)))

/-- Correctness of `repeatCfgS`. -/
theorem exec_repeatCfgS {M : SpaceTM Bool} {k : ℕ} (sT tmpT : Fin k) (hst : sT ≠ tmpT)
    (body : RegProg (CfgReg M) k Bool (CfgSym M)) {input : List Bool} {r : CfgReg M}
    {s : TapeState k Bool (CfgSym M) input} {bound L : ℕ}
    (Inv : ℕ → TapeState k Bool (CfgSym M) input → Prop) (hL : 1 ≤ L) (hLb : L ≤ bound)
    (hSpace : ∀ t st, Inv t st → st.UsesSpace bound)
    (hExt : ∀ t (st st' : TapeState k Bool (CfgSym M) input), Inv t st → st'.inPos = st.inPos →
      (∀ j, j ≠ tmpT → st'.work j = st.work j ∧ st'.workPos j = st.workPos j) →
      st'.UsesSpace bound → Inv t st')
    (hbody : ∀ t < L, ∀ (r0 : CfgReg M) (st : TapeState k Bool (CfgSym M) input), Inv t st →
      ∃ r1 st1 steps, body.Exec input (r0, st) (r1, st1) steps bound ∧ Inv (t + 1) st1 ∧
        st1.work tmpT = st.work tmpT ∧ st1.workPos tmpT = st.workPos tmpT ∧
        st1.work sT = st.work sT ∧ st1.workPos sT = st.workPos sT)
    (hInv0 : Inv 0 s) (hS : HasSimBinAt s sT (natToBits L)) (hTmp : HasSimBinAt s tmpT []) :
    ∃ r' s' steps, (repeatCfgS sT tmpT body).Exec input (r, s) (r', s') steps bound ∧ Inv L s' ∧
      HasSimBinAt s' sT (natToBits L) ∧ HasSimBinAt s' tmpT [] ∧ s'.UsesSpace bound := by
  have hlenL : (natToBits L).length ≤ L := by
    rw [length_natToBits]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hnb : max 1 (natToBits L).length ≤ bound := max_le (by omega) (le_trans hlenL hLb)
  rcases exec_lift_copyBin sT tmpT hst hnb (hSpace 0 s hInv0) hS hTmp (r := r) with
    ⟨s1, st1, he1, hS1, hTmp1, hmod1, hsp1⟩
  have hkeep1 : ∀ j, j ≠ tmpT → s1.work j = s.work j ∧ s1.workPos j = s.workPos j := fun j hj ↦ by
    by_cases hjs : j = sT
    · rw [hjs]; exact ⟨hS1.2.trans hS.2.symm, hS1.1.trans hS.1.symm⟩
    · exact hmod1.2 j hjs hj
  rcases exec_countDownCfgLoop tmpT body (fun t st ↦ Inv t st ∧ HasSimBinAt st sT (natToBits L))
      hnb (fun t st h ↦ hSpace t st h.1)
      (fun t st st' ⟨hI, hSs⟩ hin hmod hsp' ↦ ⟨hExt t st st' hI hin hmod hsp',
        ⟨(hmod sT hst).2.trans hSs.1, (hmod sT hst).1.trans hSs.2⟩⟩)
      (fun t ht r0 st ⟨hI, hSs⟩ ↦ by
        rw [bitsVal_natToBits] at ht
        rcases hbody t ht r0 st hI with ⟨r1, st1, steps, he, hI1, hwt, hpt, hws, hps⟩
        exact ⟨r1, st1, steps, he, ⟨hI1, ⟨hps.trans hSs.1, hws.trans hSs.2⟩⟩, hwt, hpt⟩)
      ⟨hExt 0 s s1 hInv0 hmod1.1 hkeep1 hsp1, hS1⟩ hTmp1 (r := r) with
    ⟨r2, s2, v2, st2, he2, ⟨hI2, hS2⟩, hv2, hlen2, hsp2⟩
  rw [bitsVal_natToBits] at hI2
  rcases exec_lift_clearBin tmpT (r := r2) (by rw [hlen2]; exact hnb) hsp2 hv2 with
    ⟨s3, st3, he3, hTmp3, hmod3, hsp3⟩
  exact ⟨r2, s3, st1 + (st2 + st3), he1.seq (he2.seq he3),
    hExt L s2 s3 hI2 hmod3.1 hmod3.2 hsp3,
    ⟨(hmod3.2 sT hst).2.trans hS2.1, (hmod3.2 sT hst).1.trans hS2.2⟩, hTmp3, hsp3⟩

/-! ### Section 2: `initZeroCfgWord`, `initStartCfgWord`, `copyCfgWord`, `eqCfgWord`,
`incCfgWord` -/

private def cfgPrefixTape {M : SpaceTM Bool} (w : List (CfgCell M)) (m : ℕ) (z : ℤ) :
    Option (CfgSym M) :=
  if z = -1 then some (.inl .sep)
  else if hz : 0 ≤ z ∧ z < (m : ℤ) ∧ z.toNat < w.length then some (.inr (w[z.toNat]'hz.2.2))
  else none

private lemma cfgPrefixTape_zero {M : SpaceTM Bool} (w : List (CfgCell M)) :
    cfgPrefixTape w 0 = fun z ↦ (encodeBits [] z).map Sum.inl := by
  funext z; dsimp only [cfgPrefixTape]; rw [encodeBits_def]
  by_cases h1 : z = -1
  · simp [h1]
  · have h0 : ¬ (0 ≤ z ∧ z < (0 : ℤ) ∧ z.toNat < w.length) := by omega
    have h0' : ¬ (0 ≤ z ∧ z < (0 : ℤ)) := by omega
    simp [h1, h0, h0']

private lemma update_cfgPrefixTape {M : SpaceTM Bool} (w : List (CfgCell M)) {m : ℕ}
    (hm : m < w.length) :
    Function.update (cfgPrefixTape w m) (m : ℤ) (some (.inr (w[m]'hm))) =
      cfgPrefixTape w (m + 1) := by
  funext z
  by_cases hz : z = (m : ℤ)
  · subst hz; rw [Function.update_self]; dsimp only [cfgPrefixTape]
    have h1 : (m : ℤ) ≠ -1 := by omega
    have h2 : 0 ≤ (m : ℤ) ∧ (m : ℤ) < ((m + 1 : ℕ) : ℤ) ∧ (m : ℤ).toNat < w.length := by
      simp [hm]
    simp only [h1, ↓reduceIte, h2]
    congr 2
  · rw [Function.update_of_ne hz]; dsimp only [cfgPrefixTape]
    by_cases h1 : z = -1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 0 ≤ z ∧ z < (m : ℤ) ∧ z.toNat < w.length
      · have h2' : 0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ) ∧ z.toNat < w.length := by omega
        simp only [h2, h2']
      · have h2' : ¬ (0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ) ∧ z.toNat < w.length) := by omega
        simp only [h2, h2', ↓reduceDIte]

private lemma update_cfgPrefixTape_sep {M : SpaceTM Bool} (w : List (CfgCell M)) :
    Function.update (cfgPrefixTape w w.length) (w.length : ℤ) (some (.inl .sep)) =
      encodeCfgWord w := by
  funext z
  by_cases hz : z = (w.length : ℤ)
  · subst hz; rw [Function.update_self, encodeCfgWord_sep_right]
  · rw [Function.update_of_ne hz]; dsimp only [cfgPrefixTape]
    by_cases h1 : z = -1
    · subst h1; rw [ite_eq_left rfl, encodeCfgWord_sep_left]
    · rw [ite_eq_right h1]
      by_cases h2 : 0 ≤ z ∧ z < (w.length : ℤ)
      · have h2' : 0 ≤ z ∧ z < (w.length : ℤ) ∧ z.toNat < w.length := ⟨h2.1, h2.2, by omega⟩
        rw [dite_eq_left h2', encodeCfgWord_of_mem w h2.1 h2.2]
      · have h2' : ¬ (0 ≤ z ∧ z < (w.length : ℤ) ∧ z.toNat < w.length) := fun h ↦ h2 ⟨h.1, h.2.1⟩
        rw [dite_eq_right h2', encodeCfgWord_none_of_out w (by omega)]

/-- Subroutine 1: Initialize fenced all-zero configuration word `List.replicate (2 * s + 1)
(cfgZeroCell M)` on blank tape `dstT`, given `HasSimBinAt st sT (natToBits s)` and
`HasSimBinAt st tmpT []`. -/
noncomputable def initZeroCfgWord {M : SpaceTM Bool} {k : ℕ} (sT tmpT dstT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (liftSimProg (initSepBin dstT))
    (.seq (.actOne dstT fun r sym ↦ (r, sym, .right))
      (.seq (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right)))
        (.seq (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right)))
          (.seq (.actOne dstT fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right))
            (.seq (.actOne dstT fun r _ ↦ (r, some (.inl .sep), .left))
              (walkBackCfgSep dstT))))))

/-- Correctness of `initZeroCfgWord`. -/
theorem exec_initZeroCfgWord {M : SpaceTM Bool} {k : ℕ} (sT tmpT dstT : Fin k)
    (hst : sT ≠ tmpT) (hsd : sT ≠ dstT) (htd : tmpT ≠ dstT)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {bound s : ℕ} (hs1 : 1 ≤ s) (hb : 2 * s + 2 ≤ bound) (hsp : st.UsesSpace bound)
    (hS : HasSimBinAt st sT (natToBits s)) (hTmp : HasSimBinAt st tmpT [])
    (hdp : st.workPos dstT = 0) (hdw : st.work dstT = fun _ ↦ none) :
    ∃ r' st' steps, (initZeroCfgWord (M := M) sT tmpT dstT).Exec input (r, st) (r', st')
        steps bound ∧
      HasCfgWordAt st' dstT (List.replicate (2 * s + 1) (cfgZeroCell M)) ∧
      HasSimBinAt st' sT (natToBits s) ∧ HasSimBinAt st' tmpT [] ∧
      OnlyModifies₂ tmpT dstT st st' ∧ st'.UsesSpace bound := by
  let w0 := List.replicate (2 * s + 1) (cfgZeroCell M)
  have hw0_len : w0.length = 2 * s + 1 := List.length_replicate
  have hb1 : 1 ≤ bound := by omega
  rcases exec_lift_initSepBin dstT hb1 hsp hdp hdw (r := r) with ⟨s1, he1, hd1, hm1, hsp1⟩
  have hact2 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ (r, sym, HeadMove.right))
    (r := r) hsp1 (by rw [hd1.1]; simp) (Or.inr (hsp1 dstT).1)
  dsimp only at hact2
  set s2 : TapeState k Bool (CfgSym M) input :=
    ⟨s1.inPos, s1.inPos_le,
     Function.update s1.work dstT (Function.update (s1.work dstT) (s1.workPos dstT)
       (s1.work dstT (s1.workPos dstT))),
     Function.update s1.workPos dstT (s1.workPos dstT + HeadMove.right.toInt)⟩
  have hs2p : s2.workPos dstT = 0 := by simp [s2, hd1.1]
  have hs2w : s2.work dstT = cfgPrefixTape w0 0 := by
    simp only [s2, Function.update_self, Function.update_eq_self, hd1.2, cfgPrefixTape_zero]
  have hm20 : OnlyModifies dstT st s2 := hm1.trans hact2.2.2
  have hwrite_pass : ∀ (off : ℕ) (hoff : off + s ≤ 2 * s) (ra : CfgReg M)
      (sa : TapeState k Bool (CfgSym M) input),
      sa.UsesSpace bound → HasSimBinAt sa sT (natToBits s) → HasSimBinAt sa tmpT [] →
      sa.workPos dstT = (off : ℤ) → sa.work dstT = cfgPrefixTape w0 off →
      OnlyModifies₂ tmpT dstT st sa →
      ∃ rb sb steps,
        (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right))).Exec
          input (ra, sa) (rb, sb) steps bound ∧
        HasSimBinAt sb sT (natToBits s) ∧ HasSimBinAt sb tmpT [] ∧
        sb.workPos dstT = ((off + s : ℕ) : ℤ) ∧ sb.work dstT = cfgPrefixTape w0 (off + s) ∧
        OnlyModifies₂ tmpT dstT st sb ∧ sb.UsesSpace bound := by
    intro off hoff ra sa hspa hSa hTmpa hp_a hw_a hma
    let Inv : ℕ → TapeState k Bool (CfgSym M) input → Prop := fun t x ↦
      x.UsesSpace bound ∧ x.workPos dstT = ((off + t : ℕ) : ℤ) ∧
      x.work dstT = cfgPrefixTape w0 (off + t) ∧ OnlyModifies₂ tmpT dstT st x
    rcases exec_repeatCfgS sT tmpT hst _ Inv hs1 (by omega) (fun _ _ h ↦ h.1)
        (fun _ x y ⟨_, hpx, hwx, hmx⟩ hin hmod hspy ↦
          ⟨hspy, (hmod dstT htd.symm).2.trans hpx, (hmod dstT htd.symm).1.trans hwx,
            hmx.trans ⟨hin, fun j hj1 _ ↦ hmod j hj1⟩⟩)
        (fun t ht r0 x ⟨hspx, hpx, hwx, hmx⟩ ↦ by
          have hlt : off + t < w0.length := by rw [hw0_len]; omega
          have hact := RegProg.Exec.actOne dstT
            (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦
              (r, some (.inr (cfgZeroCell M)), HeadMove.right))
            (r := r0) hspx (by rw [hpx, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
            (Or.inr (hspx dstT).1)
          dsimp only at hact
          have hcell : w0[off + t]'hlt = cfgZeroCell M := by simp [w0]
          refine ⟨r0, _, 1, hact.1, ⟨hact.2.1, ?_, ?_, hmx.trans hact.2.2.onlyModifies₂_right⟩,
            (hact.2.2.2 tmpT htd).1, (hact.2.2.2 tmpT htd).2,
            (hact.2.2.2 sT hsd).1, (hact.2.2.2 sT hsd).2⟩
          · simp only [Function.update_self, hpx, HeadMove.toInt_right]; push_cast; ring
          · simp only [Function.update_self, hpx, hwx]
            simpa [hcell, Nat.add_assoc] using update_cfgPrefixTape w0 hlt)
        ⟨hspa, by simpa using hp_a, by simpa using hw_a, hma⟩ hSa hTmpa (r := ra) with
      ⟨rb, sb, stp, heb, ⟨hspb, hpb, hwb, hmb⟩, hSb, hTmpb, _⟩
    exact ⟨rb, sb, stp, heb, hSb, hTmpb, hpb, hwb, hmb, hspb⟩
  have h2S : HasSimBinAt s2 sT (natToBits s) :=
    ⟨(hm20.2 sT hsd).2.trans hS.1, (hm20.2 sT hsd).1.trans hS.2⟩
  have h2Tmp : HasSimBinAt s2 tmpT [] :=
    ⟨(hm20.2 tmpT htd).2.trans hTmp.1, (hm20.2 tmpT htd).1.trans hTmp.2⟩
  rcases hwrite_pass 0 (by omega) r s2 hact2.2.1 h2S h2Tmp hs2p hs2w hm20.onlyModifies₂_right with
    ⟨r3, s3, st3, he3, hS3, hTmp3, hp3, hw3, hm3, hsp3⟩
  rw [Nat.zero_add] at hp3 hw3
  rcases hwrite_pass s (by omega) r3 s3 hsp3 hS3 hTmp3 hp3 hw3 hm3 with
    ⟨r4, s4, st4, he4, hS4, hTmp4, hp4, hw4, hm4, hsp4⟩
  have hss : s + s = 2 * s := by omega
  rw [hss] at hp4 hw4
  have hlt_last : 2 * s < w0.length := by rw [hw0_len]; omega
  have hact5 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦
      (r, some (.inr (cfgZeroCell M)), HeadMove.right))
    (r := r4) hsp4 (by rw [hp4, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
    (Or.inr (hsp4 dstT).1)
  dsimp only at hact5
  set s5 : TapeState k Bool (CfgSym M) input :=
    ⟨s4.inPos, s4.inPos_le,
     Function.update s4.work dstT (Function.update (s4.work dstT) (s4.workPos dstT)
       (some (.inr (cfgZeroCell M)))),
     Function.update s4.workPos dstT (s4.workPos dstT + HeadMove.right.toInt)⟩
  have hp5 : s5.workPos dstT = (w0.length : ℤ) := by
    simp only [s5, Function.update_self, hp4, HeadMove.toInt_right, hw0_len]; push_cast; ring
  have hw5 : s5.work dstT = cfgPrefixTape w0 w0.length := by
    have hcell : w0[2 * s]'hlt_last = cfgZeroCell M := by simp [w0]
    simp only [s5, Function.update_self, hp4, hw4, hw0_len]
    simpa [hcell] using update_cfgPrefixTape w0 hlt_last
  have hact6 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦ (r, some (.inl .sep), HeadMove.left))
    (r := r4) hact5.2.1 (by rw [hp5, hw0_len, HeadMove.toInt_left, abs_of_nonneg (by omega)]; omega)
    (Or.inr (hact5.2.1 dstT).1)
  dsimp only at hact6
  set s6 : TapeState k Bool (CfgSym M) input :=
    ⟨s5.inPos, s5.inPos_le,
     Function.update s5.work dstT (Function.update (s5.work dstT) (s5.workPos dstT)
       (some (.inl .sep))),
     Function.update s5.workPos dstT (s5.workPos dstT + HeadMove.left.toInt)⟩
  have hp6 : s6.workPos dstT = (w0.length : ℤ) - 1 := by
    simp only [s6, Function.update_self, hp5, HeadMove.toInt_left]; ring
  have hw6 : s6.work dstT = encodeCfgWord w0 := by
    simp only [s6, Function.update_self, hp5, hw5]
    exact update_cfgPrefixTape_sep w0
  rcases exec_walkBackCfgSep dstT hb1 hact6.2.1 (encodeCfgWord w0) hw6 (encodeCfgWord_sep_left w0)
      hp6 (fun m hm ↦ encodeCfgWord_ne_sep w0 hm) (by rw [hw0_len]; omega) (r := r4) with
    ⟨s7, st7, he7, hp7, hw7, hm7, hsp7⟩
  have hm47 : OnlyModifies dstT s4 s7 := hact5.2.2.trans (hact6.2.2.trans hm7)
  exact ⟨r4, s7, _, he1.seq (hact2.1.seq (he3.seq (he4.seq (hact5.1.seq (hact6.1.seq he7))))),
    ⟨hp7, hw7⟩, ⟨(hm47.2 sT hsd).2.trans hS4.1, (hm47.2 sT hsd).1.trans hS4.2⟩,
    ⟨(hm47.2 tmpT htd).2.trans hTmp4.1, (hm47.2 tmpT htd).1.trans hTmp4.2⟩,
    hm4.trans hm47.onlyModifies₂_right, hsp7⟩

/-- Subroutine 2: Initialize the initial configuration word
`cfgEncode M input s (M.initSpaceCfg input s)` on blank tape `dstT`. -/
def initStartCfgWord {M : SpaceTM Bool} {k : ℕ} (sT tmpT dstT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  let blankCell : CfgCell M := { inBit := false, work := none, head := none }
  let startCell : CfgCell M := { inBit := false, work := none, head := some M.q₀ }
  .seq (liftSimProg (initSepBin dstT))
    (.seq (.actOne dstT fun r sym ↦ (r, sym, .right))
      (.seq (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr blankCell), .right)))
        (.seq (.actOne dstT fun r _ ↦ (r, some (.inr startCell), .right))
          (.seq (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr blankCell), .right)))
            (.seq (.actOne dstT fun r _ ↦ (r, some (.inl .sep), .left))
              (walkBackCfgSep dstT))))))

/-- Correctness of `initStartCfgWord`. -/
theorem exec_initStartCfgWord {M : SpaceTM Bool} {k : ℕ} (sT tmpT dstT : Fin k)
    (hst : sT ≠ tmpT) (hsd : sT ≠ dstT) (htd : tmpT ≠ dstT)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {bound s : ℕ} (hs1 : 1 ≤ s) (hb : 2 * s + 2 ≤ bound) (hsp : st.UsesSpace bound)
    (hS : HasSimBinAt st sT (natToBits s)) (hTmp : HasSimBinAt st tmpT [])
    (hdp : st.workPos dstT = 0) (hdw : st.work dstT = fun _ ↦ none) :
    ∃ r' st' steps, (initStartCfgWord (M := M) sT tmpT dstT).Exec input (r, st) (r', st')
        steps bound ∧
      HasCfgWordAt st' dstT (cfgEncode M input s (M.initSpaceCfg input s)) ∧
      HasSimBinAt st' sT (natToBits s) ∧ HasSimBinAt st' tmpT [] ∧
      OnlyModifies₂ tmpT dstT st st' ∧ st'.UsesSpace bound := by
  let wInit := cfgEncode M input s (M.initSpaceCfg input s)
  let blankCell : CfgCell M := { inBit := false, work := none, head := none }
  let startCell : CfgCell M := { inBit := false, work := none, head := some M.q₀ }
  have hwInit_len : wInit.length = 2 * s + 1 := length_cfgEncode M input s _
  have hwInit_at : ∀ (j : ℕ) (hj : j < wInit.length),
      wInit[j]'hj = if j = s then startCell else blankCell := fun j hj ↦ by
    have hj' : j < 2 * s + 1 := by rw [← hwInit_len]; exact hj
    rw [show wInit[j]'hj = (cfgEncode M input s (M.initSpaceCfg input s))[j]'(by
      rw [length_cfgEncode]; exact hj') from rfl, getElem_cfgEncode M input s _ hj']
    have hzero : (M.initSpaceCfg input s).cfg.inPos = 0 := by simp
    have hwk : (M.initSpaceCfg input s).cfg.work ((j : ℤ) - (s : ℤ)) = none := by simp
    have hwp : (M.initSpaceCfg input s).cfg.workPos = 0 := by simp
    have hq : (M.initSpaceCfg input s).cfg.q = M.q₀ := by simp
    have hiff : ((j : ℤ) - (s : ℤ) = 0) ↔ j = s := by omega
    simp only [hzero, Nat.zero_testBit, hwk, hwp, hq, hiff]
    split_ifs <;> rfl
  have hb1 : 1 ≤ bound := by omega
  rcases exec_lift_initSepBin dstT hb1 hsp hdp hdw (r := r) with ⟨s1, he1, hd1, hm1, hsp1⟩
  have hact2 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ (r, sym, HeadMove.right))
    (r := r) hsp1 (by rw [hd1.1]; simp) (Or.inr (hsp1 dstT).1)
  dsimp only at hact2
  set s2 : TapeState k Bool (CfgSym M) input :=
    ⟨s1.inPos, s1.inPos_le,
     Function.update s1.work dstT (Function.update (s1.work dstT) (s1.workPos dstT)
       (s1.work dstT (s1.workPos dstT))),
     Function.update s1.workPos dstT (s1.workPos dstT + HeadMove.right.toInt)⟩
  have hs2p : s2.workPos dstT = 0 := by simp [s2, hd1.1]
  have hs2w : s2.work dstT = cfgPrefixTape wInit 0 := by
    simp only [s2, Function.update_self, Function.update_eq_self, hd1.2, cfgPrefixTape_zero]
  have hm20 : OnlyModifies dstT st s2 := hm1.trans hact2.2.2
  have hwrite_blank : ∀ (off : ℕ) (hno : ∀ t < s, off + t ≠ s ∧ off + t < 2 * s + 1)
      (ra : CfgReg M) (sa : TapeState k Bool (CfgSym M) input),
      sa.UsesSpace bound → HasSimBinAt sa sT (natToBits s) → HasSimBinAt sa tmpT [] →
      sa.workPos dstT = (off : ℤ) → sa.work dstT = cfgPrefixTape wInit off →
      OnlyModifies₂ tmpT dstT st sa →
      ∃ rb sb steps,
        (repeatCfgS sT tmpT (.actOne dstT fun r _ ↦ (r, some (.inr blankCell), .right))).Exec
          input (ra, sa) (rb, sb) steps bound ∧
        HasSimBinAt sb sT (natToBits s) ∧ HasSimBinAt sb tmpT [] ∧
        sb.workPos dstT = ((off + s : ℕ) : ℤ) ∧ sb.work dstT = cfgPrefixTape wInit (off + s) ∧
        OnlyModifies₂ tmpT dstT st sb ∧ sb.UsesSpace bound := by
    intro off hno ra sa hspa hSa hTmpa hp_a hw_a hma
    let Inv : ℕ → TapeState k Bool (CfgSym M) input → Prop := fun t x ↦
      x.UsesSpace bound ∧ x.workPos dstT = ((off + t : ℕ) : ℤ) ∧
      x.work dstT = cfgPrefixTape wInit (off + t) ∧ OnlyModifies₂ tmpT dstT st x
    rcases exec_repeatCfgS sT tmpT hst _ Inv hs1 (by omega) (fun _ _ h ↦ h.1)
        (fun _ x y ⟨_, hpx, hwx, hmx⟩ hin hmod hspy ↦
          ⟨hspy, (hmod dstT htd.symm).2.trans hpx, (hmod dstT htd.symm).1.trans hwx,
            hmx.trans ⟨hin, fun j hj1 _ ↦ hmod j hj1⟩⟩)
        (fun t ht r0 x ⟨hspx, hpx, hwx, hmx⟩ ↦ by
          rcases hno t ht with ⟨hne_s, hlt_s⟩
          have hlt : off + t < wInit.length := by rw [hwInit_len]; exact hlt_s
          have hact := RegProg.Exec.actOne dstT
            (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦
              (r, some (.inr blankCell), HeadMove.right))
            (r := r0) hspx (by rw [hpx, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
            (Or.inr (hspx dstT).1)
          dsimp only at hact
          have hcell : wInit[off + t]'hlt = blankCell := by
            rw [hwInit_at _ hlt, ite_eq_right hne_s]
          refine ⟨r0, _, 1, hact.1, ⟨hact.2.1, ?_, ?_, hmx.trans hact.2.2.onlyModifies₂_right⟩,
            (hact.2.2.2 tmpT htd).1, (hact.2.2.2 tmpT htd).2,
            (hact.2.2.2 sT hsd).1, (hact.2.2.2 sT hsd).2⟩
          · simp only [Function.update_self, hpx, HeadMove.toInt_right]; push_cast; ring
          · simp only [Function.update_self, hpx, hwx]
            simpa [hcell, Nat.add_assoc] using update_cfgPrefixTape wInit hlt)
        ⟨hspa, by simpa using hp_a, by simpa using hw_a, hma⟩ hSa hTmpa (r := ra) with
      ⟨rb, sb, stp, heb, ⟨hspb, hpb, hwb, hmb⟩, hSb, hTmpb, _⟩
    exact ⟨rb, sb, stp, heb, hSb, hTmpb, hpb, hwb, hmb, hspb⟩
  have h2S : HasSimBinAt s2 sT (natToBits s) :=
    ⟨(hm20.2 sT hsd).2.trans hS.1, (hm20.2 sT hsd).1.trans hS.2⟩
  have h2Tmp : HasSimBinAt s2 tmpT [] :=
    ⟨(hm20.2 tmpT htd).2.trans hTmp.1, (hm20.2 tmpT htd).1.trans hTmp.2⟩
  rcases hwrite_blank 0 (fun t ht ↦ ⟨by omega, by omega⟩) r s2 hact2.2.1 h2S h2Tmp hs2p hs2w
      hm20.onlyModifies₂_right with ⟨r3, s3, st3, he3, hS3, hTmp3, hp3, hw3, hm3, hsp3⟩
  rw [Nat.zero_add] at hp3 hw3
  have hlt_mid : s < wInit.length := by rw [hwInit_len]; omega
  have hact4 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦ (r, some (.inr startCell), HeadMove.right))
    (r := r3) hsp3 (by rw [hp3, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
    (Or.inr (hsp3 dstT).1)
  dsimp only at hact4
  set s4 : TapeState k Bool (CfgSym M) input :=
    ⟨s3.inPos, s3.inPos_le,
     Function.update s3.work dstT (Function.update (s3.work dstT) (s3.workPos dstT)
       (some (.inr startCell))),
     Function.update s3.workPos dstT (s3.workPos dstT + HeadMove.right.toInt)⟩
  have hp4 : s4.workPos dstT = ((s + 1 : ℕ) : ℤ) := by
    simp only [s4, Function.update_self, hp3, HeadMove.toInt_right]; push_cast; ring
  have hw4 : s4.work dstT = cfgPrefixTape wInit (s + 1) := by
    have hcell : wInit[s]'hlt_mid = startCell := by rw [hwInit_at s hlt_mid]; simp
    simp only [s4, Function.update_self, hp3, hw3]
    simpa [hcell] using update_cfgPrefixTape wInit hlt_mid
  have h4S : HasSimBinAt s4 sT (natToBits s) :=
    ⟨(hact4.2.2.2 sT hsd).2.trans hS3.1, (hact4.2.2.2 sT hsd).1.trans hS3.2⟩
  have h4Tmp : HasSimBinAt s4 tmpT [] :=
    ⟨(hact4.2.2.2 tmpT htd).2.trans hTmp3.1, (hact4.2.2.2 tmpT htd).1.trans hTmp3.2⟩
  rcases hwrite_blank (s + 1) (fun t ht ↦ ⟨by omega, by omega⟩) r3 s4 hact4.2.1 h4S h4Tmp hp4 hw4
      (hm3.trans hact4.2.2.onlyModifies₂_right) with
    ⟨r5, s5, st5, he5, hS5, hTmp5, hp5, hw5, hm5, hsp5⟩
  have hlen_eq : s + 1 + s = wInit.length := by rw [hwInit_len]; omega
  rw [hlen_eq] at hp5 hw5
  have hact6 := RegProg.Exec.actOne dstT
    (fun (r : CfgReg M) (_ : Option (CfgSym M)) ↦ (r, some (.inl .sep), HeadMove.left))
    (r := r5) hsp5 (by rw [hp5, hwInit_len, HeadMove.toInt_left, abs_of_nonneg (by omega)]; omega)
    (Or.inr (hsp5 dstT).1)
  dsimp only at hact6
  set s6 : TapeState k Bool (CfgSym M) input :=
    ⟨s5.inPos, s5.inPos_le,
     Function.update s5.work dstT (Function.update (s5.work dstT) (s5.workPos dstT)
       (some (.inl .sep))),
     Function.update s5.workPos dstT (s5.workPos dstT + HeadMove.left.toInt)⟩
  have hp6 : s6.workPos dstT = (wInit.length : ℤ) - 1 := by
    simp only [s6, Function.update_self, hp5, HeadMove.toInt_left]; ring
  have hw6 : s6.work dstT = encodeCfgWord wInit := by
    simp only [s6, Function.update_self, hp5, hw5]
    exact update_cfgPrefixTape_sep wInit
  rcases exec_walkBackCfgSep dstT hb1 hact6.2.1 (encodeCfgWord wInit) hw6
      (encodeCfgWord_sep_left wInit) hp6 (fun m hm ↦ encodeCfgWord_ne_sep wInit hm)
      (by rw [hwInit_len]; omega) (r := r5) with ⟨s7, st7, he7, hp7, hw7, hm7, hsp7⟩
  have hm57 : OnlyModifies dstT s5 s7 := hact6.2.2.trans hm7
  exact ⟨r5, s7, _, he1.seq (hact2.1.seq (he3.seq (hact4.1.seq (he5.seq (hact6.1.seq he7))))),
    ⟨hp7, hw7⟩, ⟨(hm57.2 sT hsd).2.trans hS5.1, (hm57.2 sT hsd).1.trans hS5.2⟩,
    ⟨(hm57.2 tmpT htd).2.trans hTmp5.1, (hm57.2 tmpT htd).1.trans hTmp5.2⟩,
    hm5.trans hm57.onlyModifies₂_right, hsp7⟩

/-- Subroutine 3: Copy fenced configuration word `w` from `srcT` onto `dstT`. -/
@[expose] def copyCfgWord {M : SpaceTM Bool} {k : ℕ} (srcT dstT : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦ (r, Function.update w dstT (some (.inl .sep)), .stay,
      fun j ↦ if j = srcT ∨ j = dstT then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w srcT ≠ some (.inl .sep)))
        (.act fun r _ w ↦ (r, Function.update w dstT (w srcT), .stay,
          fun j ↦ if j = srcT ∨ j = dstT then .right else .stay)))
      (.seq (.act fun r _ w ↦ (r, Function.update w dstT (some (.inl .sep)), .stay,
          fun j ↦ if j = srcT ∨ j = dstT then .left else .stay))
        (.seq (walkBackCfgSep srcT) (walkBackCfgSep dstT))))

/-- Correctness of `copyCfgWord`. -/
theorem exec_copyCfgWord {M : SpaceTM Bool} {k : ℕ} (srcT dstT : Fin k) (hne : srcT ≠ dstT)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {bound : ℕ} {w : List (CfgCell M)} (hb : w.length + 1 ≤ bound) (hsp : st.UsesSpace bound)
    (hsrc : HasCfgWordAt st srcT w) (hdst_pos : st.workPos dstT = -1)
    (hdst_out : ∀ z : ℤ, z < -1 ∨ (w.length : ℤ) < z → st.work dstT z = none) :
    ∃ st' steps, (copyCfgWord srcT dstT).Exec input (r, st) (r, st') steps bound ∧
      HasCfgWordAt st' srcT w ∧ HasCfgWordAt st' dstT w ∧ OnlyModifies₂ srcT dstT st st' ∧
      st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  let f₀ : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    (r, Function.update w' dstT (some (.inl .sep)), .stay,
      fun j ↦ if j = srcT ∨ j = dstT then .right else .stay)
  let s0 := st.apply (f₀.toTapeAction r)
  have hs0_sp : s0.UsesSpace bound := fun j ↦ by
    by_cases h1 : j = srcT
    · subst h1; refine ⟨by simp [s0, f₀, hsrc.1], fun z hz ↦ ?_⟩
      simp [s0, f₀, Function.update_of_ne hne, Function.update_eq_self, (hsp j).2 z hz]
    · by_cases h2 : j = dstT
      · subst h2; refine ⟨by simp [s0, f₀, hdst_pos], fun z hz ↦ ?_⟩
        simp only [s0, TapeState.apply_work, f₀, RegTapeAction.toTapeAction_apply,
          Function.update_self]
        by_cases hz1 : z = st.workPos j
        · rw [hz1, hdst_pos] at hz; simp at hz; omega
        · rw [Function.update_of_ne hz1]; exact (hsp j).2 z hz
      · exact ⟨by simpa [s0, f₀, h1, h2] using (hsp j).1, fun z hz ↦ by
          simp [s0, f₀, Function.update_of_ne h2, Function.update_eq_self, (hsp j).2 z hz]⟩
  have he0 : (RegProg.act f₀).Exec input (r, st) (r, s0) 1 bound := RegProg.Exec.act hsp hs0_sp
  have hm0 : OnlyModifies₂ srcT dstT st s0 := ⟨by simp [s0, f₀], fun j h1 h2 ↦
    ⟨by funext z; simp [s0, f₀, Function.update_of_ne h2, Function.update_eq_self],
     by simp [s0, f₀, h1, h2]⟩⟩
  let dstTape (m : ℕ) (z : ℤ) : Option (CfgSym M) :=
    if z = -1 then some (.inl .sep)
    else if hz : 0 ≤ z ∧ z < (m : ℤ) ∧ z.toNat < w.length then some (.inr (w[z.toNat]'hz.2.2))
    else st.work dstT z
  have hs0_p1 : s0.workPos srcT = 0 := by simp [s0, f₀, hsrc.1]
  have hs0_p2 : s0.workPos dstT = 0 := by simp [s0, f₀, hdst_pos]
  have hs0_w1 : s0.work srcT = encodeCfgWord w := by
    funext z; simp [s0, f₀, Function.update_of_ne hne, Function.update_eq_self, hsrc.2]
  have hs0_w2 : s0.work dstT = dstTape 0 := by
    funext z; dsimp only [dstTape]
    simp only [s0, TapeState.apply_work, f₀, RegTapeAction.toTapeAction_apply, Function.update_self,
      hdst_pos]
    by_cases hz : z = -1
    · simp [hz]
    · have h0 : ¬ (0 ≤ z ∧ z < (0 : ℤ) ∧ z.toNat < w.length) := by omega
      simp [hz, h0]
  let fL : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    (r, Function.update w' dstT (w' srcT), .stay,
      fun j ↦ if j = srcT ∨ j = dstT then .right else .stay)
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ w.length ∧ rs.2.workPos srcT = (m : ℤ) ∧ rs.2.workPos dstT = (m : ℤ) ∧
      rs.2.work srcT = encodeCfgWord w ∧ rs.2.work dstT = dstTape m ∧
      OnlyModifies₂ srcT dstT s0 rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (w.length - (rs.2.workPos srcT).toNat)
  have hstep : ∀ rs, Inv rs →
      decide (rs.2.work srcT (rs.2.workPos srcT) ≠ some (.inl .sep)) = true →
      ∃ rs' steps, (RegProg.act fL).Exec input rs rs' steps bound ∧ Inv rs' ∧
        steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hp1, hp2, hw1, hw2, hmod, hr', hsp'⟩ hcond
    dsimp only at hp1 hp2 hw1 hw2 hmod hr' hsp'
    have hmlt : m < w.length := by
      by_contra hge
      have hmeq : m = w.length := by omega
      subst hmeq
      simp only [decide_eq_true_eq, hp1, hw1, encodeCfgWord_sep_right, ne_eq,
        not_true_eq_false] at hcond
    let s'' := s'.apply (fL.toTapeAction r')
    have hs''_sp : s''.UsesSpace bound := fun j ↦ by
      by_cases h1 : j = srcT
      · subst h1; refine ⟨?_, fun z hz ↦ ?_⟩
        · simp only [s'', TapeState.apply_workPos, fL, RegTapeAction.toTapeAction_apply,
            ↓reduceIte, true_or, hp1, HeadMove.toInt_right, abs_le]; constructor <;> omega
        · simp [s'', fL, Function.update_of_ne hne, Function.update_eq_self, (hsp' j).2 z hz]
      · by_cases h2 : j = dstT
        · subst h2; refine ⟨?_, fun z hz ↦ ?_⟩
          · simp only [s'', TapeState.apply_workPos, fL, RegTapeAction.toTapeAction_apply,
              ↓reduceIte, or_true, hp2, HeadMove.toInt_right, abs_le]; constructor <;> omega
          · simp only [s'', TapeState.apply_work, fL, RegTapeAction.toTapeAction_apply,
              Function.update_self]
            by_cases hzm : z = s'.workPos j
            · subst hzm; have := (hsp' j).1; omega
            · rw [Function.update_of_ne hzm]; exact (hsp' j).2 z hz
        · exact ⟨by simpa [s'', fL, h1, h2] using (hsp' j).1, fun z hz ↦ by
            simp [s'', fL, Function.update_of_ne h2, Function.update_eq_self, (hsp' j).2 z hz]⟩
    refine ⟨(r', s''), 1, hr' ▸ RegProg.Exec.act (f := fL) hsp' hs''_sp,
      ⟨m + 1, by omega, by simp [s'', fL, hp1], by simp [s'', fL, hp2], ?_, ?_, ?_, hr', hs''_sp⟩,
      by simp [Φ, s'', fL, hp1]; omega⟩
    · funext z; simp [s'', fL, Function.update_of_ne hne, Function.update_eq_self, hw1]
    · funext z; simp only [s'', TapeState.apply_work, fL, RegTapeAction.toTapeAction_apply,
        Function.update_self, hp2, hp1, hw1, encodeCfgWord_nat w hmlt, hw2]
      by_cases hzm : z = (m : ℤ)
      · subst hzm; rw [Function.update_self]; dsimp only [dstTape]
        have h1 : (m : ℤ) ≠ -1 := by omega
        have h2 : 0 ≤ (m : ℤ) ∧ (m : ℤ) < ((m + 1 : ℕ) : ℤ) ∧ (m : ℤ).toNat < w.length := by
          simp [hmlt]
        simp only [h1, ↓reduceIte, h2]; congr 2
      · rw [Function.update_of_ne hzm]; dsimp only [dstTape]
        by_cases h1 : z = -1
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 0 ≤ z ∧ z < (m : ℤ) ∧ z.toNat < w.length
          · have h2' : 0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ) ∧ z.toNat < w.length := by omega
            simp only [h2, h2']
          · have h2' : ¬ (0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ) ∧ z.toNat < w.length) := by omega
            simp only [h2, h2', ↓reduceDIte]
    · exact hmod.trans ⟨by simp [s'', fL], fun j h1 h2 ↦
        ⟨by funext z; simp [s'', fL, Function.update_of_ne h2, Function.update_eq_self],
         by simp [s'', fL, h1, h2]⟩⟩
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        decide (w' srcT ≠ some (.inl .sep)))
      (body := RegProg.act fL)
      Inv Φ (fun _ h ↦ by rcases h with ⟨_, _, _, _, _, _, _, _, hsp'⟩; exact hsp') hstep
      (2 * w.length) (r, s0) (by simp [Φ, hs0_p1])
      ⟨0, Nat.zero_le _, hs0_p1, hs0_p2, hs0_w1, hs0_w2, OnlyModifies₂.refl _ _ s0, rfl, hs0_sp⟩
      with ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hp1, hp2, hw1, hw2, hm1, hr1, hsp1⟩, hfalse, _⟩
  dsimp only at hp1 hp2 hw1 hw2 hm1 hr1 hsp1
  have hmeq : m = w.length := by
    by_contra hne'
    have hmlt : m < w.length := by omega
    have ht : decide (s1.work srcT (s1.workPos srcT) ≠ some (.inl .sep)) = true := by
      rw [hp1, hw1, encodeCfgWord_nat w hmlt]; simp
    rw [ht] at hfalse; cases hfalse
  subst hmeq; cases hr1
  let fE : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    (r, Function.update w' dstT (some (.inl .sep)), .stay,
      fun j ↦ if j = srcT ∨ j = dstT then .left else .stay)
  let s2 := s1.apply (fE.toTapeAction r)
  have hs2_sp : s2.UsesSpace bound := fun j ↦ by
    by_cases h1 : j = srcT
    · subst h1; refine ⟨?_, fun z hz ↦ ?_⟩
      · simp only [s2, TapeState.apply_workPos, fE, RegTapeAction.toTapeAction_apply, ↓reduceIte,
          true_or, hp1, HeadMove.toInt_left, abs_le]; constructor <;> omega
      · simp [s2, fE, Function.update_of_ne hne, Function.update_eq_self, (hsp1 j).2 z hz]
    · by_cases h2 : j = dstT
      · subst h2; refine ⟨?_, fun z hz ↦ ?_⟩
        · simp only [s2, TapeState.apply_workPos, fE, RegTapeAction.toTapeAction_apply, ↓reduceIte,
            or_true, hp2, HeadMove.toInt_left, abs_le]; constructor <;> omega
        · simp only [s2, TapeState.apply_work, fE, RegTapeAction.toTapeAction_apply,
            Function.update_self]
          by_cases hzm : z = s1.workPos j
          · subst hzm; have := (hsp1 j).1; omega
          · rw [Function.update_of_ne hzm]; exact (hsp1 j).2 z hz
      · exact ⟨by simpa [s2, fE, h1, h2] using (hsp1 j).1, fun z hz ↦ by
          simp [s2, fE, Function.update_of_ne h2, Function.update_eq_self, (hsp1 j).2 z hz]⟩
  have he2 : (RegProg.act fE).Exec input (r, s1) (r, s2) 1 bound := RegProg.Exec.act hsp1 hs2_sp
  have hm2 : OnlyModifies₂ srcT dstT s1 s2 := ⟨by simp [s2, fE], fun j h1 h2 ↦
    ⟨by funext z; simp [s2, fE, Function.update_of_ne h2, Function.update_eq_self],
     by simp [s2, fE, h1, h2]⟩⟩
  have hs2_w1 : s2.work srcT = encodeCfgWord w := by
    funext z; simp [s2, fE, Function.update_of_ne hne, Function.update_eq_self, hw1]
  have hs2_w2 : s2.work dstT = encodeCfgWord w := by
    funext z; simp only [s2, TapeState.apply_work, fE, RegTapeAction.toTapeAction_apply,
      Function.update_self, hp2, hw2]
    by_cases hz : z = (w.length : ℤ)
    · subst hz; rw [Function.update_self, encodeCfgWord_sep_right]
    · rw [Function.update_of_ne hz]; dsimp only [dstTape]
      by_cases h1 : z = -1
      · subst h1; rw [ite_eq_left rfl, encodeCfgWord_sep_left]
      · rw [ite_eq_right h1]
        by_cases h2 : 0 ≤ z ∧ z < (w.length : ℤ)
        · have h2' : 0 ≤ z ∧ z < (w.length : ℤ) ∧ z.toNat < w.length := ⟨h2.1, h2.2, by omega⟩
          rw [dite_eq_left h2', encodeCfgWord_of_mem w h2.1 h2.2]
        · have h2' : ¬ (0 ≤ z ∧ z < (w.length : ℤ) ∧ z.toNat < w.length) := fun h ↦ h2 ⟨h.1, h.2.1⟩
          rw [dite_eq_right h2', encodeCfgWord_none_of_out w (by omega)]
          exact hdst_out z (by omega)
  have hs2_p1 : s2.workPos srcT = (w.length : ℤ) - 1 := by simp [s2, fE, hp1]; ring
  have hs2_p2 : s2.workPos dstT = (w.length : ℤ) - 1 := by simp [s2, fE, hp2]; ring
  rcases exec_walkBackCfgSep srcT hb1 hs2_sp (encodeCfgWord w) hs2_w1 (encodeCfgWord_sep_left w)
      hs2_p1 (fun m hm ↦ encodeCfgWord_ne_sep w hm) (by omega) (r := r) with
    ⟨s3, st3, he3, hp3, hw3, hm3, hsp3⟩
  have hs3_p2 : s3.workPos dstT = (w.length : ℤ) - 1 := (hm3.2 dstT hne.symm).2.trans hs2_p2
  have hs3_w2 : s3.work dstT = encodeCfgWord w := (hm3.2 dstT hne.symm).1.trans hs2_w2
  rcases exec_walkBackCfgSep dstT hb1 hsp3 (encodeCfgWord w) hs3_w2 (encodeCfgWord_sep_left w)
      hs3_p2 (fun m hm ↦ encodeCfgWord_ne_sep w hm) (by omega) (r := r) with
    ⟨s4, st4, he4, hp4, hw4, hm4, hsp4⟩
  exact ⟨s4, _, he0.seq (he1.seq (he2.seq (he3.seq he4))),
    ⟨(hm4.2 srcT hne).2.trans hp3, (hm4.2 srcT hne).1.trans hw3⟩, ⟨hp4, hw4⟩,
    hm0.trans (hm1.trans (hm2.trans (hm3.onlyModifies₂_left.trans hm4.onlyModifies₂_right))), hsp4⟩

/-- Subroutine 4: Equality test on two equal-length fenced configuration words `t₁ ≠ t₂`, setting
`r.sim.ok := decide (w₁ = w₂)` while preserving all tapes and head positions. -/
@[expose] def eqCfgWord {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦ ({ r with sim := { r.sim with ok := true } }, w, .stay,
      fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay))
    (.seq (.whileLoop (fun _ _ w ↦ decide (w t₁ ≠ some (.inl .sep)))
        (.act fun r _ w ↦
          ({ r with sim := { r.sim with ok := r.sim.ok && decide (w t₁ = w t₂) } }, w, .stay,
            fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay)))
      (.seq (.act fun r _ w ↦ (r, w, .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .left else .stay))
        (.seq (walkBackCfgSep t₁) (walkBackCfgSep t₂))))

/-- Correctness of `eqCfgWord`. -/
theorem exec_eqCfgWord {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) (hne : t₁ ≠ t₂)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {bound : ℕ} {w₁ w₂ : List (CfgCell M)} (hlen : w₁.length = w₂.length)
    (hb : w₁.length + 1 ≤ bound) (hsp : st.UsesSpace bound)
    (hw₁ : HasCfgWordAt st t₁ w₁) (hw₂ : HasCfgWordAt st t₂ w₂) :
    ∃ st' steps, (eqCfgWord t₁ t₂).Exec input (r, st)
        ({ r with sim := { r.sim with ok := decide (w₁ = w₂) } }, st') steps bound ∧
      st' = st := by
  have hb1 : 1 ≤ bound := by omega
  let f₀ : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    ({ r with sim := { r.sim with ok := true } }, w', .stay,
      fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay)
  let s0 := st.apply (f₀.toTapeAction r)
  have hs0_w : s0.work = st.work := by funext j z; simp [s0, f₀, Function.update_eq_self]
  have hs0_sp : s0.UsesSpace bound := fun j ↦ by
    refine ⟨?_, fun z hz ↦ by rw [hs0_w]; exact (hsp j).2 z hz⟩
    by_cases hj : j = t₁ ∨ j = t₂
    · rcases hj with rfl | rfl <;> simp [s0, f₀, hw₁.1, hw₂.1]
    · simpa [s0, f₀, hj] using (hsp j).1
  have he0 : (RegProg.act f₀).Exec input (r, st)
      ({ r with sim := { r.sim with ok := true } }, s0) 1 bound := RegProg.Exec.act hsp hs0_sp
  let fL : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    ({ r with sim := { r.sim with ok := r.sim.ok && decide (w' t₁ = w' t₂) } }, w', .stay,
      fun j ↦ if j = t₁ ∨ j = t₂ then .right else .stay)
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ w₁.length ∧ rs.2.inPos = st.inPos ∧ rs.2.work = st.work ∧
      rs.2.workPos t₁ = (m : ℤ) ∧ rs.2.workPos t₂ = (m : ℤ) ∧
      (∀ j, j ≠ t₁ → j ≠ t₂ → rs.2.workPos j = st.workPos j) ∧
      rs.1 = { r with sim := { r.sim with ok := decide (w₁.take m = w₂.take m) } } ∧
      rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (w₁.length - (rs.2.workPos t₁).toNat)
  have hstep : ∀ rs, Inv rs →
      decide (rs.2.work t₁ (rs.2.workPos t₁) ≠ some (.inl .sep)) = true →
      ∃ rs' steps, (RegProg.act fL).Exec input rs rs' steps bound ∧ Inv rs' ∧
        steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hin, hwk, hp1, hp2, hoth, hr', hsp'⟩ hcond
    dsimp only at hin hwk hp1 hp2 hoth hr' hsp'
    have hmlt : m < w₁.length := by
      by_contra hge
      have hmeq : m = w₁.length := by omega
      subst hmeq
      simp only [decide_eq_true_eq, hp1, hwk, hw₁.2, encodeCfgWord_sep_right, ne_eq,
        not_true_eq_false] at hcond
    have hmlt2 : m < w₂.length := by omega
    let s'' := s'.apply (fL.toTapeAction r')
    have hs''_w : s''.work = st.work := by funext j z; simp [s'', fL, Function.update_eq_self, hwk]
    have hs''_sp : s''.UsesSpace bound := fun j ↦ by
      refine ⟨?_, fun z hz ↦ by rw [hs''_w]; exact (hsp j).2 z hz⟩
      by_cases hj : j = t₁ ∨ j = t₂
      · rcases hj with rfl | rfl <;> (
          simp only [s'', TapeState.apply_workPos, fL, RegTapeAction.toTapeAction_apply,
            ↓reduceIte, true_or, or_true, hp1, hp2, HeadMove.toInt_right, abs_le]
          constructor <;> omega)
      · simpa [s'', fL, hj] using (hsp' j).1
    have ha := RegProg.Exec.act (f := fL) hsp' hs''_sp
    have hreg : (fL r' input[s'.inPos]? (fun j ↦ s'.work j (s'.workPos j))).1 =
        { r with sim := { r.sim with ok := decide (w₁.take (m + 1) = w₂.take (m + 1)) } } := by
      have hsym1 : s'.work t₁ (s'.workPos t₁) = some (.inr (w₁[m]'hmlt)) := by
        rw [hwk, hp1, hw₁.2, encodeCfgWord_nat w₁ hmlt]
      have hsym2 : s'.work t₂ (s'.workPos t₂) = some (.inr (w₂[m]'hmlt2)) := by
        rw [hwk, hp2, hw₂.2, encodeCfgWord_nat w₂ hmlt2]
      have htake : (w₁.take m = w₂.take m ∧ w₁[m]'hmlt = w₂[m]'hmlt2) ↔
          w₁.take (m + 1) = w₂.take (m + 1) := by
        rw [List.take_succ_eq_append_getElem hmlt, List.take_succ_eq_append_getElem hmlt2]
        constructor
        · rintro ⟨h1, h2⟩; rw [h1, h2]
        · intro h
          have hlen_t : (w₁.take m).length = (w₂.take m).length := by simp; omega
          have := List.append_inj h hlen_t
          exact ⟨this.1, by simpa using this.2⟩
      simp only [fL, hr', hsym1, hsym2, Option.some.injEq, Sum.inr.injEq]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simp [htake]
    rw [hreg] at ha
    refine ⟨_, 1, ha, ⟨m + 1, by omega, by simpa [s'', fL] using hin, hs''_w,
      by simp [fL, hp1], by simp [fL, hp2],
      fun j h1 h2 ↦ by simp [fL, h1, h2, hoth j h1 h2], rfl, hs''_sp⟩,
      by simp [Φ, fL, hp1]; omega⟩
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        decide (w' t₁ ≠ some (.inl .sep)))
      (body := RegProg.act fL)
      Inv Φ (fun _ h ↦ by rcases h with ⟨_, _, _, _, _, _, _, _, hsp'⟩; exact hsp') hstep
      (2 * w₁.length) ({ r with sim := { r.sim with ok := true } }, s0) (by simp [Φ, s0, f₀, hw₁.1])
      ⟨0, Nat.zero_le _, by simp [s0, f₀], hs0_w, by simp [s0, f₀, hw₁.1], by simp [s0, f₀, hw₂.1],
        fun j h1 h2 ↦ by simp [s0, f₀, h1, h2], by simp, hs0_sp⟩ with
    ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hin1, hwk1, hp1, hp2, hoth1, hr1, hsp1⟩, hfalse, _⟩
  dsimp only at hin1 hwk1 hp1 hp2 hoth1 hr1 hsp1
  have hmeq : m = w₁.length := by
    by_contra hne'
    have hmlt : m < w₁.length := by omega
    have ht : decide (s1.work t₁ (s1.workPos t₁) ≠ some (.inl .sep)) = true := by
      rw [hwk1, hp1, hw₁.2, encodeCfgWord_nat w₁ hmlt]; simp
    rw [ht] at hfalse; cases hfalse
  subst hmeq
  have hr1_eq : r1 = { r with sim := { r.sim with ok := decide (w₁ = w₂) } } := by
    rw [hr1, List.take_length, hlen, List.take_length]
  subst hr1_eq
  let fE : RegTapeAction (CfgReg M) k Bool (CfgSym M) := fun r _ w' ↦
    (r, w', .stay, fun j ↦ if j = t₁ ∨ j = t₂ then .left else .stay)
  let s2 := s1.apply (fE.toTapeAction { r with sim := { r.sim with ok := decide (w₁ = w₂) } })
  have hs2_w : s2.work = st.work := by funext j z; simp [s2, fE, Function.update_eq_self, hwk1]
  have hs2_sp : s2.UsesSpace bound := fun j ↦ by
    refine ⟨?_, fun z hz ↦ by rw [hs2_w]; exact (hsp j).2 z hz⟩
    by_cases hj : j = t₁ ∨ j = t₂
    · rcases hj with rfl | rfl <;> (
        simp only [s2, TapeState.apply_workPos, fE, RegTapeAction.toTapeAction_apply, ↓reduceIte,
          true_or, or_true, hp1, hp2, HeadMove.toInt_left, abs_le]
        constructor <;> omega)
    · simpa [s2, fE, hj] using (hsp1 j).1
  have he2 : (RegProg.act fE).Exec input (_, s1) (_, s2) 1 bound := RegProg.Exec.act hsp1 hs2_sp
  have hs2_p1 : s2.workPos t₁ = (w₁.length : ℤ) - 1 := by simp [s2, fE, hp1]; ring
  have hs2_p2 : s2.workPos t₂ = (w₂.length : ℤ) - 1 := by simp [s2, fE, hp2, hlen]; ring
  rcases exec_walkBackCfgSep t₁ hb1 hs2_sp (encodeCfgWord w₁) (by rw [hs2_w, hw₁.2])
      (encodeCfgWord_sep_left w₁) hs2_p1 (fun m hm ↦ encodeCfgWord_ne_sep w₁ hm) (by omega)
      (r := { r with sim := { r.sim with ok := decide (w₁ = w₂) } }) with
    ⟨s3, st3, he3, hp3, hw3, hm3, hsp3⟩
  have hs3_p2 : s3.workPos t₂ = (w₂.length : ℤ) - 1 := (hm3.2 t₂ hne.symm).2.trans hs2_p2
  have hs3_w2 : s3.work t₂ = encodeCfgWord w₂ :=
    (hm3.2 t₂ hne.symm).1.trans (by rw [hs2_w, hw₂.2])
  rcases exec_walkBackCfgSep t₂ hb1 hsp3 (encodeCfgWord w₂) hs3_w2
      (encodeCfgWord_sep_left w₂) hs3_p2 (fun m hm ↦ encodeCfgWord_ne_sep w₂ hm) (by omega)
      (r := { r with sim := { r.sim with ok := decide (w₁ = w₂) } }) with
    ⟨s4, st4, he4, hp4, hw4, hm4, _⟩
  refine ⟨s4, _, he0.seq (he1.seq (he2.seq (he3.seq he4))), ?_⟩
  apply TapeState.ext
  · exact hm4.1.trans (hm3.1.trans (by simpa [s2, fE] using hin1))
  · funext j z
    by_cases h1 : j = t₁
    · rw [h1]; exact congrFun ((hm4.2 t₁ hne).1.trans (hw3.trans hw₁.2.symm)) z
    · by_cases h2 : j = t₂
      · rw [h2]; exact congrFun (hw4.trans hw₂.2.symm) z
      · exact congrFun ((hm4.2 j h2).1.trans ((hm3.2 j h1).1.trans (congrFun hs2_w j))) z
  · funext j
    by_cases h1 : j = t₁
    · rw [h1]; exact (hm4.2 t₁ hne).2.trans (hp3.trans hw₁.1.symm)
    · by_cases h2 : j = t₂
      · rw [h2]; exact hp4.trans hw₂.1.symm
      · exact (hm4.2 j h2).2.trans ((hm3.2 j h1).2.trans (by simp [s2, fE, h1, h2, hoth1 j h1 h2]))

/-- Subroutine 5: Increment a fenced configuration word on tape `t` in little-endian base
`cfgBase M`, setting `r.sim.ok := decide (cfgWordToNat M w + 1 < (cfgBase M) ^ w.length)` and
wrapping to all-zero on overflow. -/
noncomputable def incCfgWord {M : SpaceTM Bool} {k : ℕ} (t : Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.actOne t fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ match w t with
          | some (.inr c) => cfgCellIsMax M c
          | _ => false)
        (.actOne t fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right)))
      (.seq (.ite (fun _ _ w ↦ match w t with | some (.inr _) => true | _ => false)
          (.actOne t fun r sym ↦ match sym with
            | some (.inr c) =>
                ({ r with sim := { r.sim with ok := true } }, some (.inr (cfgCellNext M c)), .left)
            | _ => ({ r with sim := { r.sim with ok := false } }, sym, .left))
          (.actOne t fun r sym ↦ ({ r with sim := { r.sim with ok := false } }, sym, .left)))
        (walkBackCfgSep t)))

private noncomputable def trailingMaxCfg {M : SpaceTM Bool} : List (CfgCell M) → ℕ
  | [] => 0
  | c :: cs => if cfgCellIsMax M c then trailingMaxCfg cs + 1 else 0

private lemma trailingMaxCfg_le {M : SpaceTM Bool} (w : List (CfgCell M)) :
    trailingMaxCfg w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    unfold trailingMaxCfg; split_ifs
    · simp; omega
    · simp

private lemma trailingMaxCfg_lt_iff {M : SpaceTM Bool} (w : List (CfgCell M)) :
    trailingMaxCfg w < w.length ↔ cfgWordToNat M w + 1 < (cfgBase M) ^ w.length := by
  induction w with
  | nil => simp [trailingMaxCfg]
  | cons c cs ih =>
    have hB : 2 ≤ cfgBase M := two_le_cfgBase M
    have hlt_cs := cfgWordToNat_lt M cs
    have hlt_c := (cfgCellEquiv M c).isLt
    unfold trailingMaxCfg
    cases hmax : cfgCellIsMax M c with
    | false =>
      have hlt_c1 : (cfgCellEquiv M c).val + 1 < cfgBase M := by
        have hne := cfgCellIsMax_eq_false_iff.mp hmax; omega
      have hno : (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs + 1 <
          (cfgBase M) ^ (cs.length + 1) := by
        rw [pow_succ']
        have : cfgWordToNat M cs + 1 ≤ (cfgBase M) ^ cs.length := hlt_cs
        nlinarith
      simp [hno]
    | true =>
      have hmax_eq : (cfgCellEquiv M c).val + 1 = cfgBase M := cfgCellIsMax_eq_true_iff.mp hmax
      have hrew : (cfgCellEquiv M c).val + cfgBase M * cfgWordToNat M cs + 1 =
          cfgBase M * (cfgWordToNat M cs + 1) := by rw [Nat.mul_add_one]; omega
      simp only [↓reduceIte, List.length_cons, cfgWordToNat_cons, pow_succ', hrew,
        Nat.add_lt_add_iff_right]
      rw [ih, Nat.mul_lt_mul_left (by omega)]

private lemma getElem_lt_trailingMaxCfg {M : SpaceTM Bool} {w : List (CfgCell M)} {m : ℕ}
    (hm : m < trailingMaxCfg w) :
    cfgCellIsMax M (w[m]'(lt_of_lt_of_le hm (trailingMaxCfg_le w))) = true := by
  induction w generalizing m with
  | nil => simp [trailingMaxCfg] at hm
  | cons c cs ih =>
    unfold trailingMaxCfg at hm
    cases hmax : cfgCellIsMax M c with
    | false => simp [hmax] at hm
    | true =>
      simp only [hmax, ↓reduceIte] at hm
      cases m with
      | zero => simpa using hmax
      | succ m' => exact ih (by omega)

private lemma getElem_trailingMaxCfg_false {M : SpaceTM Bool} {w : List (CfgCell M)}
    (h : trailingMaxCfg w < w.length) :
    cfgCellIsMax M (w[trailingMaxCfg w]'h) = false := by
  induction w with
  | nil => simp [trailingMaxCfg] at h
  | cons c cs ih =>
    by_cases hmax : cfgCellIsMax M c = true
    · have htm : trailingMaxCfg (c :: cs) = trailingMaxCfg cs + 1 := by
        simp [trailingMaxCfg, hmax]
      have hcs : trailingMaxCfg cs < cs.length := by
        simp only [htm, List.length_cons] at h; omega
      have hget : (c :: cs)[trailingMaxCfg (c :: cs)]'h = cs[trailingMaxCfg cs]'hcs := by
        simp [htm]
      rw [hget]
      exact ih hcs
    · have hmf : cfgCellIsMax M c = false := Bool.eq_false_iff.mpr hmax
      have htm : trailingMaxCfg (c :: cs) = 0 := by simp [trailingMaxCfg, hmf]
      have hget : (c :: cs)[trailingMaxCfg (c :: cs)]'h = c := by simp [htm]
      rw [hget]; exact hmf

private lemma getElem_incCfgWordAux {M : SpaceTM Bool} (w : List (CfgCell M)) {j : ℕ}
    (hj : j < w.length) :
    (incCfgWordAux M w)[j]'(by rw [length_incCfgWordAux]; exact hj) =
      if j < trailingMaxCfg w then cfgZeroCell M
      else if j = trailingMaxCfg w then cfgCellNext M (w[j]'hj)
      else w[j]'hj := by
  induction w generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
    by_cases hmax : cfgCellIsMax M c = true
    · have hinc : incCfgWordAux M (c :: cs) = cfgZeroCell M :: incCfgWordAux M cs := by
        simp [incCfgWordAux_cons, hmax]
      have htm : trailingMaxCfg (c :: cs) = trailingMaxCfg cs + 1 := by
        simp [trailingMaxCfg, hmax]
      cases j with
      | zero => simp [hinc, htm]
      | succ j' =>
        simp only [List.length_cons] at hj
        have hget : (incCfgWordAux M (c :: cs))[j' + 1]'(by rw [length_incCfgWordAux]; omega) =
            (incCfgWordAux M cs)[j']'(by rw [length_incCfgWordAux]; omega) := by
          simp [hinc]
        rw [hget, ih (by omega), htm]
        simp only [List.getElem_cons_succ]
        split_ifs <;> first | omega | rfl
    · have hmf : cfgCellIsMax M c = false := Bool.eq_false_iff.mpr hmax
      have hinc : incCfgWordAux M (c :: cs) = cfgCellNext M c :: cs := by
        simp [incCfgWordAux_cons, hmf]
      have htm : trailingMaxCfg (c :: cs) = 0 := by simp [trailingMaxCfg, hmf]
      cases j with
      | zero => simp [hinc, htm]
      | succ j' => simp [hinc, htm]

/-- Correctness of `incCfgWord`. -/
theorem exec_incCfgWord {M : SpaceTM Bool} {k : ℕ} (t : Fin k) {input : List Bool}
    {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound : ℕ} {w : List (CfgCell M)}
    (hb : w.length + 1 ≤ bound) (hsp : st.UsesSpace bound) (hw : HasCfgWordAt st t w) :
    ∃ st' steps, (incCfgWord (M := M) t).Exec input (r, st)
        ({ r with sim := { r.sim with
            ok := decide (cfgWordToNat M w + 1 < (cfgBase M) ^ w.length) } }, st')
        steps bound ∧
      HasCfgWordAt st' t (incCfgWordAux M w) ∧ OnlyModifies t st st' ∧ st'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := by omega
  have htm_le := trailingMaxCfg_le w
  have hact0 := RegProg.Exec.actOne t
    (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ (r, sym, HeadMove.right))
    (r := r) hsp (by rw [hw.1]; simp) (Or.inr (hsp t).1)
  dsimp only at hact0
  set s0 : TapeState k Bool (CfgSym M) input :=
    ⟨st.inPos, st.inPos_le,
     Function.update st.work t
       (Function.update (st.work t) (st.workPos t) (st.work t (st.workPos t))),
     Function.update st.workPos t (st.workPos t + HeadMove.right.toInt)⟩
  have hs0p : s0.workPos t = 0 := by simp [s0, hw.1]
  have hs0w : s0.work t = encodeCfgWord w := by
    simp only [s0, Function.update_self, Function.update_eq_self, hw.2]
  let zeroPref (m : ℕ) (z : ℤ) : Option (CfgSym M) :=
    if 0 ≤ z ∧ z < (m : ℤ) then some (.inr (cfgZeroCell M)) else encodeCfgWord w z
  let Inv : RegState (CfgReg M) k Bool (CfgSym M) input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ trailingMaxCfg w ∧ rs.2.workPos t = (m : ℤ) ∧ rs.2.work t = zeroPref m ∧
      OnlyModifies t s0 rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState (CfgReg M) k Bool (CfgSym M) input → ℕ :=
    fun rs ↦ 2 * (trailingMaxCfg w - (rs.2.workPos t).toNat)
  have hcond_step : ∀ rs, Inv rs →
      (match rs.2.work t (rs.2.workPos t) with
        | some (.inr c) => cfgCellIsMax M c | _ => false) = true →
      ∃ rs' steps, (RegProg.actOne t fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right)).Exec
          input rs rs' steps bound ∧ Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hp, hwk, hmod, hr', hsp'⟩ hcond
    dsimp only at hp hwk hmod hr' hsp'
    have hmlt : m < trailingMaxCfg w := by
      by_contra hge; have hmeq : m = trailingMaxCfg w := by omega
      subst hmeq; rw [hp, hwk] at hcond
      have hzp : zeroPref (trailingMaxCfg w) (trailingMaxCfg w : ℤ) =
          encodeCfgWord w (trailingMaxCfg w : ℤ) := by simp [zeroPref]
      rw [hzp] at hcond
      by_cases hlt : trailingMaxCfg w < w.length
      · rw [encodeCfgWord_nat w hlt] at hcond; simp [getElem_trailingMaxCfg_false hlt] at hcond
      · have heq : trailingMaxCfg w = w.length := by omega
        rw [heq, encodeCfgWord_sep_right] at hcond; cases hcond
    have hact := RegProg.Exec.actOne t
      (fun (r : CfgReg M) _ ↦ (r, some (.inr (cfgZeroCell M)), HeadMove.right))
      (r := r') hsp' (by rw [hp, HeadMove.toInt_right, abs_of_nonneg (by omega)]; omega)
      (Or.inr (hsp' t).1)
    dsimp only at hact
    refine ⟨_, 1, hact.1, ⟨m + 1, by omega, by simp [hp], ?_, hmod.trans hact.2.2, hr',
      hact.2.1⟩, by simp [Φ, hp]; omega⟩
    funext z; simp only [Function.update_self, hp, hwk]
    by_cases hzm : z = (m : ℤ)
    · subst hzm; rw [Function.update_self]; dsimp only [zeroPref]
      simp [show 0 ≤ (m : ℤ) ∧ (m : ℤ) < ((m + 1 : ℕ) : ℤ) by omega]
    · rw [Function.update_of_ne hzm]; dsimp only [zeroPref]
      by_cases h1 : 0 ≤ z ∧ z < (m : ℤ)
      · have h1' : 0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ) := by omega
        simp only [h1, h1']
      · have h1' : ¬ (0 ≤ z ∧ z < ((m + 1 : ℕ) : ℤ)) := by omega
        simp only [h1, h1', ↓reduceIte]
  rcases RegProg.Exec.while_potential
      (cond := fun (_ : CfgReg M) (_ : Option Bool) (w' : Fin k → Option (CfgSym M)) ↦
        match w' t with | some (.inr c) => cfgCellIsMax M c | _ => false)
      (body := RegProg.actOne t fun r _ ↦ (r, some (.inr (cfgZeroCell M)), .right))
      Inv Φ (fun _ h ↦ by rcases h with ⟨_, _, _, _, _, _, hsp'⟩; exact hsp') hcond_step
      (2 * trailingMaxCfg w) (r, s0) (by simp [Φ, hs0p])
      ⟨0, Nat.zero_le _, hs0p, by rw [hs0w]; funext z; simp [zeroPref], OnlyModifies.refl t s0,
        rfl, hact0.2.1⟩ with
    ⟨⟨r1, s1⟩, st1, he1, ⟨m, hm, hp1, hw1, hm1, hr1, hsp1⟩, hfalse, _⟩
  dsimp only at hp1 hw1 hm1 hr1 hsp1
  have hmeq : m = trailingMaxCfg w := by
    by_contra hne'; have hmlt : m < trailingMaxCfg w := by omega
    have hlt_w : m < w.length := lt_of_lt_of_le hmlt htm_le
    have htrue : (match s1.work t (s1.workPos t) with
        | some (.inr c) => cfgCellIsMax M c | _ => false) = true := by
      rw [hp1, hw1]; dsimp only [zeroPref]
      simp only [lt_self_iff_false, and_false, ↓reduceIte, encodeCfgWord_nat w hlt_w]
      exact getElem_lt_trailingMaxCfg hmlt
    rw [htrue] at hfalse; cases hfalse
  subst hmeq; cases hr1
  by_cases hlt : trailingMaxCfg w < w.length
  · have hov : cfgWordToNat M w + 1 < (cfgBase M) ^ w.length := (trailingMaxCfg_lt_iff w).mp hlt
    have hs1_at : s1.work t (s1.workPos t) = some (.inr (w[trailingMaxCfg w]'hlt)) := by
      rw [hp1, hw1]; dsimp only [zeroPref]; simp [encodeCfgWord_nat w hlt]
    have hcond_t : (match s1.work t (s1.workPos t) with
        | some (.inr _) => true | _ => false) = true := by rw [hs1_at]
    have hact2 := RegProg.Exec.actOne t
      (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ match sym with
        | some (.inr c) =>
            ({ r with sim := { r.sim with ok := true } }, some (.inr (cfgCellNext M c)), .left)
        | _ => ({ r with sim := { r.sim with ok := false } }, sym, .left))
      (r := r) hsp1 (by rw [hs1_at, hp1, HeadMove.toInt_left, abs_le]; constructor <;> omega)
      (Or.inr (hsp1 t).1)
    dsimp only at hact2; rw [hs1_at] at hact2; dsimp only at hact2
    set s2 : TapeState k Bool (CfgSym M) input :=
      ⟨s1.inPos, s1.inPos_le,
       Function.update s1.work t (Function.update (s1.work t) (s1.workPos t)
         (some (.inr (cfgCellNext M (w[trailingMaxCfg w]'hlt))))),
       Function.update s1.workPos t (s1.workPos t + HeadMove.left.toInt)⟩
    have hs2p : s2.workPos t = (trailingMaxCfg w : ℤ) - 1 := by simp [s2, hp1]; ring
    have hs2w : s2.work t = encodeCfgWord (incCfgWordAux M w) := by
      funext z; simp only [s2, Function.update_self, hp1, hw1]
      have hlen_inc : (incCfgWordAux M w).length = w.length := length_incCfgWordAux M w
      by_cases hzm : z = (trailingMaxCfg w : ℤ)
      · subst hzm
        rw [Function.update_self, encodeCfgWord_of_mem _ (by omega) (by rw [hlen_inc]; omega)]
        congr 2; have hget := getElem_incCfgWordAux w hlt; simpa using hget.symm
      · rw [Function.update_of_ne hzm]; dsimp only [zeroPref]
        by_cases h1 : z = -1
        · subst h1; rw [ite_eq_right (by omega), encodeCfgWord_sep_left, encodeCfgWord_sep_left]
        · by_cases h1r : z = (w.length : ℤ)
          · subst h1r
            rw [ite_eq_right (by omega), encodeCfgWord_sep_right,
              ← hlen_inc, encodeCfgWord_sep_right]
          · by_cases h2 : 0 ≤ z ∧ z < (w.length : ℤ)
            · rw [encodeCfgWord_of_mem (incCfgWordAux M w) h2.1 (by rw [hlen_inc]; exact h2.2)]
              have hzt : z.toNat < w.length := by omega
              by_cases h3 : 0 ≤ z ∧ z < (trailingMaxCfg w : ℤ)
              · rw [ite_eq_left h3]; congr 2
                have hget := getElem_incCfgWordAux w hzt
                rw [ite_eq_left (by omega)] at hget; exact hget.symm
              · rw [ite_eq_right h3, encodeCfgWord_of_mem w h2.1 h2.2]; congr 2
                have hget := getElem_incCfgWordAux w hzt
                rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hget; exact hget.symm
            · rw [ite_eq_right (by omega), encodeCfgWord_none_of_out w (by omega),
                encodeCfgWord_none_of_out (incCfgWordAux M w) (by rw [hlen_inc]; omega)]
    rcases exec_walkBackCfgSep t hb1 hact2.2.1 (encodeCfgWord (incCfgWordAux M w)) hs2w
        (encodeCfgWord_sep_left _) hs2p
        (fun m hm ↦ encodeCfgWord_ne_sep _ (by rw [length_incCfgWordAux]; omega)) (by omega)
        (r := { r with sim := { r.sim with ok := true } }) with
      ⟨s3, st3, he3, hp3, hw3, hm3, hsp3⟩
    have he_ite := RegProg.Exec.ite_true
      (cond := fun _ _ w' ↦ match w' t with | some (.inr _) => true | _ => false)
      (p₂ := .actOne t fun r sym ↦ ({ r with sim := { r.sim with ok := false } }, sym, .left))
      hsp1 hcond_t hact2.1
    refine ⟨s3, 1 + (st1 + ((1 + 1) + st3)), ?_, ⟨hp3, hw3⟩,
      hact0.2.2.trans (hm1.trans (hact2.2.2.trans hm3)), hsp3⟩
    simpa [incCfgWord, hov] using hact0.1.seq (he1.seq (he_ite.seq he3))
  · have hmeq : trailingMaxCfg w = w.length := by omega
    have hnov : ¬ (cfgWordToNat M w + 1 < (cfgBase M) ^ w.length) := by
      rw [← trailingMaxCfg_lt_iff w]; omega
    have hs1_at : s1.work t (s1.workPos t) = some (.inl .sep) := by
      rw [hp1, hw1]; dsimp only [zeroPref]
      simp [hmeq, encodeCfgWord_sep_right]
    have hcond_f : (match s1.work t (s1.workPos t) with
        | some (.inr _) => true | _ => false) = false := by rw [hs1_at]
    have hact2 := RegProg.Exec.actOne t
      (fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦
        ({ r with sim := { r.sim with ok := false } }, sym, HeadMove.left))
      (r := r) hsp1 (by rw [hp1, hmeq, HeadMove.toInt_left, abs_le]; constructor <;> omega)
      (Or.inr (hsp1 t).1)
    dsimp only at hact2
    set s2 : TapeState k Bool (CfgSym M) input :=
      ⟨s1.inPos, s1.inPos_le,
       Function.update s1.work t (Function.update (s1.work t) (s1.workPos t)
         (s1.work t (s1.workPos t))),
       Function.update s1.workPos t (s1.workPos t + HeadMove.left.toInt)⟩
    have hs2p : s2.workPos t = (w.length : ℤ) - 1 := by simp [s2, hp1, hmeq]; ring
    have hs2w : s2.work t = encodeCfgWord (incCfgWordAux M w) := by
      rw [incCfgWordAux_eq_replicate_of_overflow M hnov]
      funext z; simp only [s2, Function.update_self, Function.update_eq_self, hw1]
      dsimp only [zeroPref]
      have hrep_len : (List.replicate w.length (cfgZeroCell M)).length = w.length :=
        List.length_replicate
      by_cases h1 : z = -1
      · subst h1; rw [ite_eq_right (by omega), encodeCfgWord_sep_left, encodeCfgWord_sep_left]
      · by_cases h1r : z = (w.length : ℤ)
        · subst h1r
          rw [ite_eq_right (by omega), encodeCfgWord_sep_right]
          have hr := encodeCfgWord_sep_right (List.replicate w.length (cfgZeroCell M))
          rw [hrep_len] at hr
          exact hr.symm
        · by_cases h2 : 0 ≤ z ∧ z < (w.length : ℤ)
          · rw [ite_eq_left (by omega),
              encodeCfgWord_of_mem _ h2.1 (by rw [hrep_len]; exact h2.2)]; simp
          · rw [ite_eq_right (by omega), encodeCfgWord_none_of_out w (by omega),
              encodeCfgWord_none_of_out _ (by rw [hrep_len]; omega)]
    rcases exec_walkBackCfgSep t hb1 hact2.2.1 (encodeCfgWord (incCfgWordAux M w)) hs2w
        (encodeCfgWord_sep_left _) hs2p
        (fun m hm ↦ encodeCfgWord_ne_sep _ (by rw [length_incCfgWordAux]; exact hm)) (by omega)
        (r := { r with sim := { r.sim with ok := false } }) with
      ⟨s3, st3, he3, hp3, hw3, hm3, hsp3⟩
    have he_ite := RegProg.Exec.ite_false
      (cond := fun _ _ w' ↦ match w' t with | some (.inr _) => true | _ => false)
      (p₁ := .actOne t fun (r : CfgReg M) (sym : Option (CfgSym M)) ↦ match sym with
        | some (.inr c) =>
            ({ r with sim := { r.sim with ok := true } }, some (.inr (cfgCellNext M c)), .left)
        | _ => ({ r with sim := { r.sim with ok := false } }, sym, .left))
      hsp1 hcond_f hact2.1
    refine ⟨s3, 1 + (st1 + ((1 + 1) + st3)), ?_, ⟨hp3, hw3⟩,
      hact0.2.2.trans (hm1.trans (hact2.2.2.trans hm3)), hsp3⟩
    simpa [incCfgWord, hnov] using hact0.1.seq (he1.seq (he_ite.seq he3))

@[simp] lemma walkBackCfgSep_entry {M : SpaceTM Bool} {k : ℕ} (t : Fin k) :
    (walkBackCfgSep (M := M) t).entry = some (Sum.inl ()) := rfl

@[simp] lemma copyCfgWord_entry {M : SpaceTM Bool} {k : ℕ} (srcT dstT : Fin k) :
    (copyCfgWord (M := M) srcT dstT).entry = some (Sum.inl ()) := rfl

@[simp] lemma eqCfgWord_entry {M : SpaceTM Bool} {k : ℕ} (t₁ t₂ : Fin k) :
    (eqCfgWord (M := M) t₁ t₂).entry = some (Sum.inl ()) := rfl

end PaperLib.Computability.SchaeferHolantKernel
