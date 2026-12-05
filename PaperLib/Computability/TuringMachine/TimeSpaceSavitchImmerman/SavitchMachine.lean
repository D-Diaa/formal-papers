module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConstructibleBounds

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.BinaryTapeSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigSpaceSetup
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigStepVerifier
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigTapeEncoding
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ConfigWordSubroutines
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.NondetSpaceCompression
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.SavitchStackPrimitives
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
# Turing-Machine-Level Savitch's Theorem (`NSPACE(S) ⊆ DSPACE(S^2)`)

Formalization under standard Lean axioms of Savitch's theorem directly at the offline work-tape
Turing machine level (`Computability.InNSPACE` to `Computability.InWorkDSPACE`): every language
`L : Set (List Bool)` accepted by a nondeterministic `SpaceTM Bool` in space `S n` for a
space-constructible bound `S` with `Nat.clog 2 (n + 2) ≤ S n` is decided by a deterministic
single-work-tape `SpaceTM Bool` in exact work space `(S n) ^ 2`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.savitch_nspace_quadratic_dspace`: genuine
  Turing-machine-level Savitch's theorem `InNSPACE id S L → InWorkDSPACE id (fun n ↦ S n ^ 2) L`.

## Implementation notes

Given `M : SpaceTM Bool` deciding `L` nondeterministically in space `S n` and a deterministic
space-constructor `M_S` for `S`, the deterministic multi-tape simulator allocates constant-many
extra work tapes on top of `setupSpaceAndLen`: binary `S n`, binary `n`, empty binary scratch
tape, constant all-zero and initial configuration words, enumerated target word, active `(u, v, w)`
words of length `2 * s + 1`, unary depth stack (`≤ cfgDepthConst M * s`), delimited configuration
word stack (`≤ 3 * cfgDepthConst M * s` words), and Boolean phase stack (`≤ cfgDepthConst M * s`).
An outer loop enumerates all `(cfgBase M) ^ (2 * s + 1)` candidate target words, invokes
`isAcceptCfgWord`, and runs an explicit iterative stack machine realizing `Digraph.SavitchReach`
at depth `cfgDepthConst M * s` using `checkEqOrStepCfgWord` at depth `0`. The entire multi-tape
program runs in space `C * (S n) ^ 2 + 4`, and `exists_nondet_spaceTM_compress` compresses it to a
deterministic single-work-tape `SpaceTM Bool` running in exact space `(S n) ^ 2`.

## References

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. **4** (1970), 177–192, doi:10.1016/S0022-0000(70)80006-X.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 2: Iterative Savitch Reachability Engine (`savitchReachProg`) -/

private lemma cfgWordToFin_val (M : SpaceTM Bool) {L : ℕ} (w : List (CfgCell M))
    (hw : w.length = L) : (cfgWordToFin M w hw).val = cfgWordToNat M w := by
  have h1 := cfgNatToWord_cfgWordToFin M w hw
  have h2 := cfgWordToNat_cfgNatToWord M L (cfgWordToFin M w hw).val (cfgWordToFin M w hw).isLt
  rw [h1] at h2; exact h2.symm

private lemma cfgWordToFin_eq_iff (M : SpaceTM Bool) {L : ℕ} {w₁ w₂ : List (CfgCell M)}
    (hw₁ : w₁.length = L) (hw₂ : w₂.length = L) :
    cfgWordToFin M w₁ hw₁ = cfgWordToFin M w₂ hw₂ ↔ w₁ = w₂ := by
  constructor
  · intro h
    have hval := congrArg Fin.val h; rw [cfgWordToFin_val, cfgWordToFin_val] at hval
    exact cfgWordToNat_inj_of_length_eq (hw₁.trans hw₂.symm) hval
  · rintro rfl; rfl

private lemma exec_copyCfgWord_over {M : SpaceTM Bool} {k : ℕ} (srcT dstT : Fin k)
    (hne : srcT ≠ dstT) {input : List Bool} {r : CfgReg M}
    {st : TapeState k Bool (CfgSym M) input} {bound L : ℕ}
    {w wOld : List (CfgCell M)} (hw : w.length = L) (hwOld : wOld.length = L)
    (hb : L + 1 ≤ bound) (hsp : st.UsesSpace bound)
    (hsrc : HasCfgWordAt st srcT w) (hdst : HasCfgWordAt st dstT wOld) :
    ∃ st' steps, (copyCfgWord srcT dstT).Exec input (r, st) (r, st') steps bound ∧
      HasCfgWordAt st' srcT w ∧ HasCfgWordAt st' dstT w ∧ OnlyModifies₂ srcT dstT st st' ∧
      st'.UsesSpace bound :=
  exec_copyCfgWord srcT dstT hne (by omega) hsp hsrc hdst.1
    (fun z hz ↦ by rw [hdst.2]; exact encodeCfgWord_none_of_out wOld (by omega))

private structure SavTapes (k : ℕ) : Type where
  idx : Fin 9 → Fin k
  inj : Function.Injective idx

private abbrev SavTapes.nT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 0

private abbrev SavTapes.tmpT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 1

private abbrev SavTapes.zeroT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 2

private abbrev SavTapes.uT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 3

private abbrev SavTapes.vT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 4

private abbrev SavTapes.wT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 5

private abbrev SavTapes.dT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 6

private abbrev SavTapes.stkT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 7

private abbrev SavTapes.phT {k : ℕ} (T : SavTapes k) : Fin k := T.idx 8

private def PreservesOutside {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) {input : List Bool}
    (s₁ s₂ : TapeState k Bool (CfgSym M) input) : Prop :=
  ∀ j : Fin k, (∀ i : Fin 9, j ≠ T.idx i) → s₂.work j = s₁.work j ∧ s₂.workPos j = s₁.workPos j

private lemma po_trans {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s₁ s₂ s₃ : TapeState k Bool (CfgSym M) input}
    (h₁ : PreservesOutside T s₁ s₂) (h₂ : PreservesOutside T s₂ s₃) :
    PreservesOutside T s₁ s₃ :=
  fun j hj ↦ ⟨(h₂ j hj).1.trans (h₁ j hj).1, (h₂ j hj).2.trans (h₁ j hj).2⟩

private lemma po_one {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (i : Fin 9) (hm : OnlyModifies (T.idx i) s₁ s₂) :
    PreservesOutside T s₁ s₂ := fun j hj ↦ hm.2 j (hj i)

private lemma po_two {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} (i₁ i₂ : Fin 9)
    (hm : OnlyModifies₂ (T.idx i₁) (T.idx i₂) s₁ s₂) : PreservesOutside T s₁ s₂ :=
  fun j hj ↦ hm.2 j (hj i₁) (hj i₂)

private structure SavState (M : SpaceTM Bool) {k : ℕ} (T : SavTapes k)
    (input : List Bool) (s bound : ℕ) (st : TapeState k Bool (CfgSym M) input)
    (u v w : List (CfgCell M)) (d : ℕ)
    (stk : List (List (CfgCell M))) (ph : List Bool) : Prop where
  usesSpace : st.UsesSpace bound
  inPos0 : st.inPos = 0
  nT_ok : HasSimBinAt st T.nT (natToBits input.length)
  tmpT_ok : HasSimBinAt st T.tmpT []
  zeroT_ok : HasCfgWordAt st T.zeroT (List.replicate (2 * s + 1) (cfgZeroCell M))
  uT_ok : HasCfgWordAt st T.uT u
  vT_ok : HasCfgWordAt st T.vT v
  wT_ok : HasCfgWordAt st T.wT w
  dT_ok : HasBitStackAt st T.dT (List.replicate d true)
  stkT_ok : HasWordStackAt st T.stkT (2 * s + 1) stk
  phT_ok : HasBitStackAt st T.phT ph
  u_len : u.length = 2 * s + 1
  v_len : v.length = 2 * s + 1
  w_len : w.length = 2 * s + 1

private lemma bin_eq {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {t : Fin k} {v : List Bool}
    (h : s₂.work t = s₁.work t ∧ s₂.workPos t = s₁.workPos t) (hb : HasSimBinAt s₁ t v) :
    HasSimBinAt s₂ t v := ⟨h.2.trans hb.1, h.1.trans hb.2⟩

private lemma cfg_eq {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {t : Fin k} {w : List (CfgCell M)}
    (h : s₂.work t = s₁.work t ∧ s₂.workPos t = s₁.workPos t) (hw : HasCfgWordAt s₁ t w) :
    HasCfgWordAt s₂ t w := ⟨h.2.trans hw.1, h.1.trans hw.2⟩

private lemma bit_eq {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {t : Fin k} {ps : List Bool}
    (h : s₂.work t = s₁.work t ∧ s₂.workPos t = s₁.workPos t) (hp : HasBitStackAt s₁ t ps) :
    HasBitStackAt s₂ t ps := ⟨h.2.trans hp.1, h.1.trans hp.2⟩

private lemma stk_eq {M : SpaceTM Bool} {k : ℕ} {input : List Bool}
    {s₁ s₂ : TapeState k Bool (CfgSym M) input} {t : Fin k} {L : ℕ}
    {fs : List (List (CfgCell M))}
    (h : s₂.work t = s₁.work t ∧ s₂.workPos t = s₁.workPos t) (hs : HasWordStackAt s₁ t L fs) :
    HasWordStackAt s₂ t L fs := ⟨h.2.trans hs.1, h.1.trans hs.2⟩

private lemma keep_copy {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {st st' : TapeState k Bool (CfgSym M) input} {a b : Fin 9} {wa : List (CfgCell M)}
    (ha : HasCfgWordAt st (T.idx a) wa) (ha' : HasCfgWordAt st' (T.idx a) wa)
    (hm : OnlyModifies₂ (T.idx a) (T.idx b) st st') :
    ∀ i : Fin 9, i ≠ b → st'.work (T.idx i) = st.work (T.idx i) ∧
      st'.workPos (T.idx i) = st.workPos (T.idx i) := fun i hi ↦ by
  by_cases hia : i = a
  · subst hia; exact ⟨ha'.2.trans ha.2.symm, ha'.1.trans ha.1.symm⟩
  · exact hm.2 (T.idx i) (T.inj.ne hia) (T.inj.ne hi)

private lemma sav_upd {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d d' : ℕ} {st st' : TapeState k Bool (CfgSym M) input}
    {u u' v v' w w' : List (CfgCell M)} {stk stk' : List (List (CfgCell M))} {ph ph' : List Bool}
    (hS : SavState M T input s bound st u v w d stk ph) (hsp' : st'.UsesSpace bound)
    (hin' : st'.inPos = 0)
    (h012 : ∀ i : Fin 9, (i = 0 ∨ i = 1 ∨ i = 2) →
      st'.work (T.idx i) = st.work (T.idx i) ∧ st'.workPos (T.idx i) = st.workPos (T.idx i))
    (hu : HasCfgWordAt st' T.uT u' ∧ u'.length = 2 * s + 1)
    (hv : HasCfgWordAt st' T.vT v' ∧ v'.length = 2 * s + 1)
    (hw : HasCfgWordAt st' T.wT w' ∧ w'.length = 2 * s + 1)
    (hd : HasBitStackAt st' T.dT (List.replicate d' true))
    (hstk : HasWordStackAt st' T.stkT (2 * s + 1) stk')
    (hph : HasBitStackAt st' T.phT ph') :
    SavState M T input s bound st' u' v' w' d' stk' ph' :=
  ⟨hsp', hin', bin_eq (h012 0 (by decide)) hS.nT_ok, bin_eq (h012 1 (by decide)) hS.tmpT_ok,
    cfg_eq (h012 2 (by decide)) hS.zeroT_ok, hu.1, hv.1, hw.1, hd, hstk, hph, hu.2, hv.2, hw.2⟩

private lemma sav_upd_d {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d d' : ℕ} {st st' : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hS : SavState M T input s bound st u v w d stk ph) (hsp' : st'.UsesSpace bound)
    (hm : OnlyModifies T.dT st st') (hd' : HasBitStackAt st' T.dT (List.replicate d' true)) :
    SavState M T input s bound st' u v w d' stk ph :=
  let hk (i : Fin 9) (hi : i ≠ 6) := hm.2 (T.idx i) (T.inj.ne hi)
  sav_upd hS hsp' (hm.1.trans hS.inPos0)
    (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
    ⟨cfg_eq (hk 3 (by decide)) hS.uT_ok, hS.u_len⟩ ⟨cfg_eq (hk 4 (by decide)) hS.vT_ok, hS.v_len⟩
    ⟨cfg_eq (hk 5 (by decide)) hS.wT_ok, hS.w_len⟩ hd'
    (stk_eq (hk 7 (by decide)) hS.stkT_ok) (bit_eq (hk 8 (by decide)) hS.phT_ok)

private lemma sav_upd_ph {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d : ℕ} {st st' : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph ph' : List Bool}
    (hS : SavState M T input s bound st u v w d stk ph) (hsp' : st'.UsesSpace bound)
    (hm : OnlyModifies T.phT st st') (hph' : HasBitStackAt st' T.phT ph') :
    SavState M T input s bound st' u v w d stk ph' :=
  let hk (i : Fin 9) (hi : i ≠ 8) := hm.2 (T.idx i) (T.inj.ne hi)
  sav_upd hS hsp' (hm.1.trans hS.inPos0)
    (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
    ⟨cfg_eq (hk 3 (by decide)) hS.uT_ok, hS.u_len⟩ ⟨cfg_eq (hk 4 (by decide)) hS.vT_ok, hS.v_len⟩
    ⟨cfg_eq (hk 5 (by decide)) hS.wT_ok, hS.w_len⟩ (bit_eq (hk 6 (by decide)) hS.dT_ok)
    (stk_eq (hk 7 (by decide)) hS.stkT_ok) hph'

private def pushFrame3 {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (pushCfgWord T.uT T.stkT) (.seq (pushCfgWord T.vT T.stkT) (pushCfgWord T.wT T.stkT))

private def popFrame3 {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (popCfgWord T.stkT T.wT) (.seq (popCfgWord T.stkT T.vT) (popCfgWord T.stkT T.uT))

private lemma exec_pushFrame3 {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k)
    {input : List Bool} {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hbL : 2 * s + 2 ≤ bound) (hbStk : (stk.length + 3) * (2 * s + 2) ≤ bound)
    (hS : SavState M T input s bound st u v w d stk ph) :
    ∃ st' steps, (pushFrame3 T).Exec input (r, st) (r, st') steps bound ∧
      SavState M T input s bound st' u v w d (w :: v :: u :: stk) ph ∧
      PreservesOutside T st st' := by
  rcases exec_pushCfgWord T.uT T.stkT (T.inj.ne (by decide)) hS.u_len hbL (by nlinarith)
      hS.usesSpace hS.uT_ok hS.stkT_ok (r := r) with ⟨s1, _, he1, hu1, hstk1, hm1, hsp1⟩
  have hk1 := keep_copy (a := 3) (b := 7) hS.uT_ok hu1 hm1
  rcases exec_pushCfgWord T.vT T.stkT (T.inj.ne (by decide)) hS.v_len hbL
      (by simp only [List.length_cons]; nlinarith) hsp1 (cfg_eq (hk1 4 (by decide)) hS.vT_ok) hstk1
      (r := r) with ⟨s2, _, he2, hv2, hstk2, hm2, hsp2⟩
  have hk2 := keep_copy (a := 4) (b := 7) (cfg_eq (hk1 4 (by decide)) hS.vT_ok) hv2 hm2
  have hk02 : ∀ i : Fin 9, i ≠ 7 → s2.work (T.idx i) = st.work (T.idx i) ∧
      s2.workPos (T.idx i) = st.workPos (T.idx i) := fun i hi ↦
    ⟨(hk2 i hi).1.trans (hk1 i hi).1, (hk2 i hi).2.trans (hk1 i hi).2⟩
  rcases exec_pushCfgWord T.wT T.stkT (T.inj.ne (by decide)) hS.w_len hbL
      (by simp only [List.length_cons]; nlinarith) hsp2 (cfg_eq (hk02 5 (by decide)) hS.wT_ok) hstk2
      (r := r) with ⟨s3, _, he3, hw3, hstk3, hm3, hsp3⟩
  have hk3 := keep_copy (a := 5) (b := 7) (cfg_eq (hk02 5 (by decide)) hS.wT_ok) hw3 hm3
  have hk03 : ∀ i : Fin 9, i ≠ 7 → s3.work (T.idx i) = st.work (T.idx i) ∧
      s3.workPos (T.idx i) = st.workPos (T.idx i) := fun i hi ↦
    ⟨(hk3 i hi).1.trans (hk02 i hi).1, (hk3 i hi).2.trans (hk02 i hi).2⟩
  exact ⟨s3, _, he1.seq (he2.seq he3),
    sav_upd hS hsp3 (hm3.1.trans (hm2.1.trans (hm1.1.trans hS.inPos0)))
      (fun i hi ↦ hk03 i (by rcases hi with rfl | rfl | rfl <;> decide))
      ⟨cfg_eq (hk03 3 (by decide)) hS.uT_ok, hS.u_len⟩
      ⟨cfg_eq (hk03 4 (by decide)) hS.vT_ok, hS.v_len⟩
      ⟨hw3, hS.w_len⟩ (bit_eq (hk03 6 (by decide)) hS.dT_ok) hstk3
      (bit_eq (hk03 8 (by decide)) hS.phT_ok),
    po_trans (po_two 3 7 hm1) (po_trans (po_two 4 7 hm2) (po_two 5 7 hm3))⟩

private lemma exec_popFrame3 {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k)
    {input : List Bool} {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {uC vC wC u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hu : u.length = 2 * s + 1) (hv : v.length = 2 * s + 1) (hw : w.length = 2 * s + 1)
    (hbL : 2 * s + 2 ≤ bound) (hbStk : (stk.length + 3) * (2 * s + 2) ≤ bound)
    (hS : SavState M T input s bound st uC vC wC d (w :: v :: u :: stk) ph) :
    ∃ st' steps, (popFrame3 T).Exec input (r, st) (r, st') steps bound ∧
      SavState M T input s bound st' u v w d stk ph ∧ PreservesOutside T st st' := by
  rcases exec_popCfgWord T.stkT T.wT (T.inj.ne (by decide)) hw hS.w_len hbL
      (by simp only [List.length_cons]; nlinarith) hS.usesSpace hS.stkT_ok hS.wT_ok (r := r)
      with ⟨s1, _, he1, hstk1, hw1, hm1, hsp1⟩
  rcases exec_popCfgWord T.stkT T.vT (T.inj.ne (by decide)) hv hS.v_len hbL
      (by simp only [List.length_cons]; nlinarith) hsp1 hstk1
      (cfg_eq (hm1.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))) hS.vT_ok) (r := r)
      with ⟨s2, _, he2, hstk2, hv2, hm2, hsp2⟩
  rcases exec_popCfgWord T.stkT T.uT (T.inj.ne (by decide)) hu hS.u_len hbL (by nlinarith) hsp2
      hstk2 (cfg_eq ⟨(hm2.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).1.trans
          (hm1.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).1,
        (hm2.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).2.trans
          (hm1.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).2⟩ hS.uT_ok) (r := r)
      with ⟨s3, _, he3, hstk3, hu3, hm3, hsp3⟩
  have hk : ∀ i : Fin 9, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 →
      s3.work (T.idx i) = st.work (T.idx i) ∧ s3.workPos (T.idx i) = st.workPos (T.idx i) :=
    fun i h3 h4 h5 h7 ↦
      ⟨(hm3.2 _ (T.inj.ne h7) (T.inj.ne h3)).1.trans ((hm2.2 _ (T.inj.ne h7) (T.inj.ne h4)).1.trans
        (hm1.2 _ (T.inj.ne h7) (T.inj.ne h5)).1),
       (hm3.2 _ (T.inj.ne h7) (T.inj.ne h3)).2.trans ((hm2.2 _ (T.inj.ne h7) (T.inj.ne h4)).2.trans
        (hm1.2 _ (T.inj.ne h7) (T.inj.ne h5)).2)⟩
  have hv3 : HasCfgWordAt s3 T.vT v :=
    cfg_eq (hm3.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))) hv2
  have hw3 : HasCfgWordAt s3 T.wT w :=
    cfg_eq ⟨(hm3.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).1.trans
        (hm2.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).1,
      (hm3.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).2.trans
        (hm2.2 _ (T.inj.ne (by decide)) (T.inj.ne (by decide))).2⟩ hw1
  exact ⟨s3, _, he1.seq (he2.seq he3),
    sav_upd hS hsp3 (hm3.1.trans (hm2.1.trans (hm1.1.trans hS.inPos0)))
      (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide)
        (by rcases hi with rfl | rfl | rfl <;> decide)
        (by rcases hi with rfl | rfl | rfl <;> decide)
        (by rcases hi with rfl | rfl | rfl <;> decide))
      ⟨hu3, hu⟩ ⟨hv3, hv⟩ ⟨hw3, hw⟩
      (bit_eq (hk 6 (by decide) (by decide) (by decide) (by decide)) hS.dT_ok) hstk3
      (bit_eq (hk 8 (by decide) (by decide) (by decide) (by decide)) hS.phT_ok),
    po_trans (po_two 7 5 hm1) (po_trans (po_two 7 4 hm2) (po_two 7 3 hm3))⟩

private noncomputable def savitchBody {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .ite (fun r _ _ ↦ r.in2Valid)
    (.ite (fun r _ _ ↦ r.sim.ok)
      (.ite (fun _ _ w ↦ match w T.phT with | some (.inl (.bit true)) => true | _ => false)
        (.seq (popFrame3 T) (.seq (popBit T.phT) (.seq (pushBit T.dT true)
          (.act fun r _ w ↦
            ({ r with in2Valid := true, sim := { r.sim with ok := true } },
             w, .stay, fun _ ↦ .stay)))))
        (.seq (popFrame3 T) (.seq (pushFrame3 T) (.seq (copyCfgWord T.wT T.uT)
          (.seq (setTopBit T.phT true)
            (.act fun r _ w ↦ ({ r with in2Valid := false }, w, .stay, fun _ ↦ .stay)))))))
      (.seq (popFrame3 T) (.seq (incCfgWord T.wT)
        (.ite (fun r _ _ ↦ r.sim.ok)
          (.seq (pushFrame3 T) (.seq (copyCfgWord T.wT T.vT) (.seq (setTopBit T.phT false)
            (.act fun r _ w ↦ ({ r with in2Valid := false }, w, .stay, fun _ ↦ .stay)))))
          (.seq (popBit T.phT) (.seq (pushBit T.dT true)
            (.act fun r _ w ↦
              ({ r with in2Valid := true, sim := { r.sim with ok := false } },
               w, .stay, fun _ ↦ .stay))))))))
    (.ite (fun _ _ w ↦ match w T.dT with | some (.inl (.bit true)) => true | _ => false)
      (.seq (copyCfgWord T.zeroT T.wT) (.seq (pushFrame3 T) (.seq (pushBit T.phT false)
        (.seq (popBit T.dT) (copyCfgWord T.wT T.vT)))))
      (.seq (checkEqOrStepCfgWord T.nT T.tmpT T.uT T.vT)
        (.act fun r _ w ↦ ({ r with in2Valid := true }, w, .stay, fun _ ↦ .stay))))

private def savitchLoopCond {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegTapeTest (CfgReg M) k Bool (CfgSym M) :=
  fun r _ w ↦ !(r.in2Valid && decide (w T.phT = some (.inl .sep)))

private noncomputable def savitchLoop {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .whileLoop (savitchLoopCond T) (savitchBody T)

private noncomputable def savitchReachProg {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (.act fun r _ w ↦ ({ r with in2Valid := false }, w, .stay, fun _ ↦ .stay))
    (savitchLoop T)

private lemma sav_copy_w {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hbL : 2 * s + 2 ≤ bound) (hS : SavState M T input s bound st u v w d stk ph) :
    let w0 := List.replicate (2 * s + 1) (cfgZeroCell M)
    ∃ st' steps, (copyCfgWord T.zeroT T.wT).Exec input (r, st) (r, st') steps bound ∧
      SavState M T input s bound st' u v w0 d stk ph ∧ PreservesOutside T st st' := by
  let w0 := List.replicate (2 * s + 1) (cfgZeroCell M)
  have hw0 : w0.length = 2 * s + 1 := List.length_replicate
  rcases exec_copyCfgWord_over T.zeroT T.wT (T.inj.ne (by decide)) hw0 hS.w_len hbL hS.usesSpace
      hS.zeroT_ok hS.wT_ok (r := r) with ⟨s1, _, he1, hz1, hw1, hm1, hsp1⟩
  have hk := keep_copy (a := 2) (b := 5) hS.zeroT_ok hz1 hm1
  exact ⟨s1, _, he1, sav_upd hS hsp1 (hm1.1.trans hS.inPos0)
      (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
      ⟨cfg_eq (hk 3 (by decide)) hS.uT_ok, hS.u_len⟩
      ⟨cfg_eq (hk 4 (by decide)) hS.vT_ok, hS.v_len⟩ ⟨hw1, hw0⟩
      (bit_eq (hk 6 (by decide)) hS.dT_ok) (stk_eq (hk 7 (by decide)) hS.stkT_ok)
      (bit_eq (hk 8 (by decide)) hS.phT_ok), po_two 2 5 hm1⟩

private lemma sav_copy_wv {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hbL : 2 * s + 2 ≤ bound) (hS : SavState M T input s bound st u v w d stk ph) :
    ∃ st' steps, (copyCfgWord T.wT T.vT).Exec input (r, st) (r, st') steps bound ∧
      SavState M T input s bound st' u w w d stk ph ∧ PreservesOutside T st st' := by
  rcases exec_copyCfgWord_over T.wT T.vT (T.inj.ne (by decide)) hS.w_len hS.v_len hbL hS.usesSpace
      hS.wT_ok hS.vT_ok (r := r) with ⟨s1, _, he1, hw1, hv1, hm1, hsp1⟩
  have hk := keep_copy (a := 5) (b := 4) hS.wT_ok hw1 hm1
  exact ⟨s1, _, he1, sav_upd hS hsp1 (hm1.1.trans hS.inPos0)
      (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
      ⟨cfg_eq (hk 3 (by decide)) hS.uT_ok, hS.u_len⟩ ⟨hv1, hS.w_len⟩ ⟨hw1, hS.w_len⟩
      (bit_eq (hk 6 (by decide)) hS.dT_ok) (stk_eq (hk 7 (by decide)) hS.stkT_ok)
      (bit_eq (hk 8 (by decide)) hS.phT_ok), po_two 5 4 hm1⟩

private lemma sav_copy_wu {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {ph : List Bool}
    (hbL : 2 * s + 2 ≤ bound) (hS : SavState M T input s bound st u v w d stk ph) :
    ∃ st' steps, (copyCfgWord T.wT T.uT).Exec input (r, st) (r, st') steps bound ∧
      SavState M T input s bound st' w v w d stk ph ∧ PreservesOutside T st st' := by
  rcases exec_copyCfgWord_over T.wT T.uT (T.inj.ne (by decide)) hS.w_len hS.u_len hbL hS.usesSpace
      hS.wT_ok hS.uT_ok (r := r) with ⟨s1, _, he1, hw1, hu1, hm1, hsp1⟩
  have hk := keep_copy (a := 5) (b := 3) hS.wT_ok hw1 hm1
  exact ⟨s1, _, he1, sav_upd hS hsp1 (hm1.1.trans hS.inPos0)
      (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
      ⟨hu1, hS.w_len⟩ ⟨cfg_eq (hk 4 (by decide)) hS.vT_ok, hS.v_len⟩ ⟨hw1, hS.w_len⟩
      (bit_eq (hk 6 (by decide)) hS.dT_ok) (stk_eq (hk 7 (by decide)) hS.stkT_ok)
      (bit_eq (hk 8 (by decide)) hS.phT_ok), po_two 5 3 hm1⟩

private lemma sav_pop_ph_inc_d {M : SpaceTM Bool} {k : ℕ} {T : SavTapes k} {input : List Bool}
    {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)} {stk : List (List (CfgCell M))} {bP : Bool} {ph : List Bool}
    (bRet : Bool) (hb1 : 1 ≤ bound) (hbd : d ≤ bound)
    (hS : SavState M T input s bound st u v w d stk (bP :: ph)) :
    ∃ st' steps,
      (RegProg.seq (popBit T.phT) (.seq (pushBit T.dT true)
        (.act fun r' _ w' ↦ ({ r' with in2Valid := true, sim := { r'.sim with ok := bRet } },
          w', .stay, fun _ ↦ .stay)))).Exec input
        (r, st) ({ r with in2Valid := true, sim := { r.sim with ok := bRet } }, st') steps bound ∧
      SavState M T input s bound st' u v w (d + 1) stk ph ∧ PreservesOutside T st st' := by
  rcases exec_popBit T.phT hb1 hS.usesSpace hS.phT_ok (r := r) with ⟨s1, he1, hph1, hm1, hsp1⟩
  have hS1 := sav_upd_ph hS hsp1 hm1 hph1
  rcases exec_pushBit T.dT true (by rw [List.length_replicate]; exact hbd)
      hS1.usesSpace hS1.dT_ok (r := r) with ⟨s2, he2, hd2, hm2, hsp2⟩
  have hd2' : HasBitStackAt s2 T.dT (List.replicate (d + 1) true) := by
    rw [List.replicate_succ]; exact hd2
  have hS2 := sav_upd_d hS1 hsp2 hm2 hd2'
  have he3 := exec_regOnly (fun r' : CfgReg M ↦
    { r' with in2Valid := true, sim := { r'.sim with ok := bRet } }) hsp2 (r := r)
  exact ⟨s2, _, he1.seq (he2.seq he3), hS2, po_trans (po_one 8 hm1) (po_one 6 hm2)⟩

private lemma eval_savitchLoop {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k)
    {input : List Bool} {s bound : ℕ}
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hbL : 2 * s + 2 ≤ bound) :
    ∀ (d : ℕ) (r : CfgReg M) (st : TapeState k Bool (CfgSym M) input)
      (u v w : List (CfgCell M)) (stk : List (List (CfgCell M))) (ph : List Bool),
      r.in2Valid = false → (stk.length + 3 * d) * (2 * s + 2) ≤ bound →
      ph.length + d ≤ bound → d ≤ bound →
      (hS : SavState M T input s bound st u v w d stk ph) →
      ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (w' : List (CfgCell M))
        (steps : ℕ),
        Relation.ReachesExact ((savitchLoop T).StepWithin input bound) steps
          (some (.inl ()), (r, st)) (some (.inl ()), (r', st')) ∧
        r'.in2Valid = true ∧
        r'.sim.ok = (by
          classical
          exact decide ((wordDigraph M input s).SavitchReach d
            (cfgWordToFin M u hS.u_len) (cfgWordToFin M v hS.v_len))) ∧
        SavState M T input s bound st' u v w' d stk ph ∧ PreservesOutside T st st' := by
  classical
  have hb1 : 1 ≤ bound := by omega
  intro d; induction d with
  | zero =>
    intro r st u v w stk ph hret _ _ _ hS
    have hd0 : st.work T.dT (st.workPos T.dT) = some (.inl .sep) := by
      rw [hS.dT_ok.1, hS.dT_ok.2]; simp
    rcases exec_checkEqOrStepCfgWord T.nT T.tmpT T.uT T.vT
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        (T.inj.ne (by decide)) (T.inj.ne (by decide)) (T.inj.ne (by decide))
        hS.u_len hS.v_len hlog hbL hS.usesSpace hS.inPos0 hS.nT_ok hS.tmpT_ok
        hS.uT_ok hS.vT_ok (r := r) with
      ⟨r1, s1, _, he1, hok1, hin1, hn1, htmp1, hu1, hv1, hoth1, hsp1⟩
    have hk : ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 4 →
        s1.work (T.idx i) = st.work (T.idx i) ∧ s1.workPos (T.idx i) = st.workPos (T.idx i) :=
      fun i h0 h1 h3 h4 ↦ hoth1 _ (T.inj.ne h0) (T.inj.ne h1) (T.inj.ne h3) (T.inj.ne h4)
    have hS1 : SavState M T input s bound s1 u v w 0 stk ph :=
      ⟨hsp1, hin1, hn1, htmp1,
        cfg_eq (hk 2 (by decide) (by decide) (by decide) (by decide)) hS.zeroT_ok, hu1, hv1,
        cfg_eq (hk 5 (by decide) (by decide) (by decide) (by decide)) hS.wT_ok,
        bit_eq (hk 6 (by decide) (by decide) (by decide) (by decide)) hS.dT_ok,
        stk_eq (hk 7 (by decide) (by decide) (by decide) (by decide)) hS.stkT_ok,
        bit_eq (hk 8 (by decide) (by decide) (by decide) (by decide)) hS.phT_ok,
        hS.u_len, hS.v_len, hS.w_len⟩
    have he2 := exec_regOnly (fun r' : CfgReg M ↦ { r' with in2Valid := true }) hsp1 (r := r1)
    have hbody : (savitchBody T).Exec input (r, st) ({ r1 with in2Valid := true }, s1) _ bound :=
      RegProg.Exec.ite_false hS.usesSpace hret
        (RegProg.Exec.ite_false hS.usesSpace (by simp [hd0]) (he1.seq he2))
    have hiff : (u = v ∨ (wordDigraph M input s).Adj (cfgWordToFin M u hS.u_len)
        (cfgWordToFin M v hS.v_len)) ↔
        (wordDigraph M input s).SavitchReach 0
          (cfgWordToFin M u hS.u_len) (cfgWordToFin M v hS.v_len) := by
      rw [Digraph.savitchReach_iff, Relation.savitchReach_zero,
        cfgWordToFin_eq_iff M hS.u_len hS.v_len]
    exact ⟨{ r1 with in2Valid := true }, s1, w, _,
      whileLoop_iter (cond := savitchLoopCond T) hS.usesSpace
        (by simp [savitchLoopCond, hret]) hbody,
      rfl, by simp [hok1, hiff], hS1, fun j hj ↦ hoth1 j (hj 0) (hj 1) (hj 3) (hj 4)⟩
  | succ d ih =>
    intro r st u v w stk ph hret hbStk hbPh hbd hS
    let uF := cfgWordToFin M u hS.u_len
    let vF := cfgWordToFin M v hS.v_len
    let D := wordDigraph M input s
    have hmid : ∀ (rem : ℕ) (wM : List (CfgCell M)) (hwM : wM.length = 2 * s + 1)
        (r0 : CfgReg M) (st0 : TapeState k Bool (CfgSym M) input) (wCur : List (CfgCell M)),
        (cfgBase M) ^ (2 * s + 1) - cfgWordToNat M wM = rem → r0.in2Valid = false →
        SavState M T input s bound st0 u wM wCur d (wM :: v :: u :: stk) (false :: ph) →
        ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (wEnd : List (CfgCell M))
          (steps : ℕ),
          Relation.ReachesExact ((savitchLoop T).StepWithin input bound) steps
            (some (.inl ()), (r0, st0)) (some (.inl ()), (r', st')) ∧
          r'.in2Valid = true ∧
          r'.sim.ok = decide (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
            cfgWordToNat M wM ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF) ∧
          SavState M T input s bound st' u v wEnd (d + 1) stk ph ∧
          PreservesOutside T st0 st' := by
      intro rem; induction rem with
      | zero =>
        intro wM hwM _ _ _ hrem
        have hlt := cfgWordToNat_lt M wM; rw [hwM] at hlt; omega
      | succ rem' ihMid =>
        intro wM hwM r0 st0 wCur hrem hret0 hS0
        let wMF := cfgWordToFin M wM hwM
        have hwMF_val : wMF.val = cfgWordToNat M wM := cfgWordToFin_val M wM hwM
        rcases ih r0 st0 u wM wCur (wM :: v :: u :: stk) (false :: ph) hret0
            (by simp only [List.length_cons]; nlinarith) (by simp only [List.length_cons]; omega)
            (by omega) hS0 with ⟨r1, s1, w1, _, hr1, hret1, hok1, hS1, hpo1⟩
        have hph1_f : s1.work T.phT (s1.workPos T.phT) = some (.inl (.bit false)) := by
          rw [hS1.phT_ok.1, hS1.phT_ok.2]; simp
        have hguard1 : savitchLoopCond T r1 (input[s1.inPos]?)
            (fun i ↦ s1.work i (s1.workPos i)) = true := by simp [savitchLoopCond, hph1_f]
        have hadv : ∀ (bP : Bool) (rA : CfgReg M) (sA : TapeState k Bool (CfgSym M) input)
            (uA vA wA : List (CfgCell M)),
            rA.in2Valid = true → rA.sim.ok = false →
            ¬ (D.SavitchReach d uF wMF ∧ D.SavitchReach d wMF vF) →
            SavState M T input s bound sA uA vA wA d (wM :: v :: u :: stk) (bP :: ph) →
            ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (wEnd : List (CfgCell M))
              (steps : ℕ),
              Relation.ReachesExact ((savitchLoop T).StepWithin input bound) steps
                (some (.inl ()), (rA, sA)) (some (.inl ()), (r', st')) ∧
              r'.in2Valid = true ∧
              r'.sim.ok = decide (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
                cfgWordToNat M wM ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF) ∧
              SavState M T input s bound st' u v wEnd (d + 1) stk ph ∧
              PreservesOutside T sA st' := by
          intro bP rA sA uA vA wA hretA hokA hnoPair hSA
          have hphA : sA.work T.phT (sA.workPos T.phT) = some (.inl (.bit bP)) := by
            rw [hSA.phT_ok.1, hSA.phT_ok.2]; simp
          have hguardA : savitchLoopCond T rA (input[sA.inPos]?)
              (fun i ↦ sA.work i (sA.workPos i)) = true := by simp [savitchLoopCond, hphA]
          rcases exec_popFrame3 T hS.u_len hS.v_len hwM hbL (by nlinarith) hSA (r := rA) with
            ⟨sP, _, heP, hSP, hpoP⟩
          rcases exec_incCfgWord T.wT (by omega) hSP.usesSpace hSP.wT_ok (r := rA) with
            ⟨sI, _, heI, hwI, hmI, hspI⟩
          let wM' := incCfgWordAux M wM
          have hwM'_len : wM'.length = 2 * s + 1 := by rw [length_incCfgWordAux, hwM]
          let rI : CfgReg M := { rA with sim := { rA.sim with
              ok := decide (cfgWordToNat M wM + 1 < (cfgBase M) ^ wM.length) } }
          have hSI : SavState M T input s bound sI u v wM' d stk (bP :: ph) :=
            let hk (i : Fin 9) (hi : i ≠ 5) := hmI.2 (T.idx i) (T.inj.ne hi)
            sav_upd hSP hspI (hmI.1.trans hSP.inPos0)
              (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
              ⟨cfg_eq (hk 3 (by decide)) hSP.uT_ok, hSP.u_len⟩
              ⟨cfg_eq (hk 4 (by decide)) hSP.vT_ok, hSP.v_len⟩ ⟨hwI, hwM'_len⟩
              (bit_eq (hk 6 (by decide)) hSP.dT_ok) (stk_eq (hk 7 (by decide)) hSP.stkT_ok)
              (bit_eq (hk 8 (by decide)) hSP.phT_ok)
          by_cases hnext : cfgWordToNat M wM + 1 < (cfgBase M) ^ (2 * s + 1)
          · have hokI : rI.sim.ok = true := by simp [rI, hwM, hnext]
            rcases exec_pushFrame3 T hbL (by nlinarith) hSI (r := rI) with ⟨sF, _, heF, hSF, hpoF⟩
            rcases sav_copy_wv hbL hSF (r := rI) with ⟨sC, _, heC, hSC, hpoC⟩
            rcases exec_setTopBit T.phT false hSC.usesSpace hSC.phT_ok (r := rI) with
              ⟨sT, heT, hphT, hmT, hspT⟩
            have hST := sav_upd_ph hSC hspT hmT hphT
            have heR := exec_regOnly (fun r' : CfgReg M ↦ { r' with in2Valid := false })
              hspT (r := rI)
            have hbodyB : (savitchBody T).Exec input (rA, sA) ({ rI with in2Valid := false }, sT)
                _ bound :=
              RegProg.Exec.ite_true hSA.usesSpace hretA
                (RegProg.Exec.ite_false hSA.usesSpace hokA
                  (heP.seq (heI.seq (RegProg.Exec.ite_true (cond := fun r _ _ ↦ r.sim.ok)
                    hspI hokI (heF.seq (heC.seq (heT.seq heR)))))))
            have hwM'_val : cfgWordToNat M wM' = cfgWordToNat M wM + 1 := by
              rw [cfgWordToNat_incCfgWordAux, hwM, ite_eq_left_iff.mpr (fun h ↦ absurd hnext h)]
            rcases ihMid wM' hwM'_len { rI with in2Valid := false } sT wM'
                (by rw [hwM'_val]; omega) rfl hST with
              ⟨rE, sE, wE, _, hrE, hretE, hokE, hSE, hpoE⟩
            have hiff_ex : (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
                cfgWordToNat M wM' ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF) ↔
                (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
                  cfgWordToNat M wM ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF) := by
              rw [hwM'_val]; constructor
              · rintro ⟨z, hz, h1, h2⟩; exact ⟨z, by omega, h1, h2⟩
              · rintro ⟨z, hz, h1, h2⟩
                by_cases hzeq : z.val = cfgWordToNat M wM
                · have hzf : wMF = z := Fin.ext (hwMF_val.trans hzeq.symm)
                  exact absurd ⟨hzf ▸ h1, hzf ▸ h2⟩ hnoPair
                · exact ⟨z, by omega, h1, h2⟩
            exact ⟨rE, sE, wE, _, (whileLoop_iter hSA.usesSpace hguardA hbodyB).trans hrE, hretE,
              by rw [hokE, decide_eq_decide]; exact hiff_ex, hSE,
              po_trans hpoP (po_trans (po_one 5 hmI)
                (po_trans hpoF (po_trans hpoC (po_trans (po_one 8 hmT) hpoE))))⟩
          · have hokI : rI.sim.ok = false := by simp [rI, hwM, hnext]
            rcases sav_pop_ph_inc_d false hb1 (by omega) hSI (r := rI) with ⟨sD, _, heD, hSD, hpoD⟩
            have hbodyB : (savitchBody T).Exec input (rA, sA)
                ({ rI with in2Valid := true, sim := { rI.sim with ok := false } }, sD) _ bound :=
              RegProg.Exec.ite_true hSA.usesSpace hretA
                (RegProg.Exec.ite_false hSA.usesSpace hokA
                  (heP.seq (heI.seq (RegProg.Exec.ite_false (cond := fun r _ _ ↦ r.sim.ok)
                    hspI hokI heD))))
            have hno_ex : ¬ ∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
                cfgWordToNat M wM ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF := by
              rintro ⟨z, hz, h1, h2⟩
              have hzeq : z.val = cfgWordToNat M wM := by have := z.isLt; omega
              have hzf : wMF = z := Fin.ext (hwMF_val.trans hzeq.symm)
              exact hnoPair ⟨hzf ▸ h1, hzf ▸ h2⟩
            exact ⟨_, sD, wM', _, whileLoop_iter hSA.usesSpace hguardA hbodyB, rfl,
              (decide_eq_false hno_ex).symm, hSD, po_trans hpoP (po_trans (po_one 5 hmI) hpoD)⟩
        by_cases h1 : D.SavitchReach d uF wMF
        · have hok1_t : r1.sim.ok = true := by rw [hok1]; exact decide_eq_true h1
          rcases exec_popFrame3 T hS.u_len hS.v_len hwM hbL (by nlinarith) hS1 (r := r1) with
            ⟨s2a, _, he2a, hS2a, hpo2a⟩
          rcases exec_pushFrame3 T hbL (by nlinarith) hS2a (r := r1) with
            ⟨s2b, _, he2b, hS2b, hpo2b⟩
          rcases sav_copy_wu hbL hS2b (r := r1) with ⟨s2c, _, he2c, hS2c, hpo2c⟩
          rcases exec_setTopBit T.phT true hS2c.usesSpace hS2c.phT_ok (r := r1) with
            ⟨s2, he2d, hph2, hm2d, hsp2⟩
          have hS2 := sav_upd_ph hS2c hsp2 hm2d hph2
          have he2e := exec_regOnly (fun r' : CfgReg M ↦ { r' with in2Valid := false })
            hsp2 (r := r1)
          have hbody2 : (savitchBody T).Exec input (r1, s1)
              ({ r1 with in2Valid := false }, s2) _ bound :=
            RegProg.Exec.ite_true hS1.usesSpace hret1
              (RegProg.Exec.ite_true hS1.usesSpace hok1_t
                (RegProg.Exec.ite_false hS1.usesSpace (by simp [hph1_f])
                  (he2a.seq (he2b.seq (he2c.seq (he2d.seq he2e))))))
          have hr2 := whileLoop_iter hS1.usesSpace hguard1 hbody2
          have hpo2 := po_trans hpo2a (po_trans hpo2b (po_trans hpo2c (po_one 8 hm2d)))
          rcases ih { r1 with in2Valid := false } s2 wM v wM (wM :: v :: u :: stk) (true :: ph)
              rfl (by simp only [List.length_cons]; nlinarith)
              (by simp only [List.length_cons]; omega)
              (by omega) hS2 with ⟨r3, s3, w3, _, hr3, hret3, hok3, hS3, hpo3⟩
          have hph3_t : s3.work T.phT (s3.workPos T.phT) = some (.inl (.bit true)) := by
            rw [hS3.phT_ok.1, hS3.phT_ok.2]; simp
          have hguard3 : savitchLoopCond T r3 (input[s3.inPos]?)
              (fun i ↦ s3.work i (s3.workPos i)) = true := by simp [savitchLoopCond, hph3_t]
          by_cases h2 : D.SavitchReach d wMF vF
          · have hok3_t : r3.sim.ok = true := by rw [hok3]; exact decide_eq_true h2
            rcases exec_popFrame3 T hS.u_len hS.v_len hwM hbL (by nlinarith) hS3 (r := r3) with
              ⟨s4a, _, he4a, hS4a, hpo4a⟩
            rcases sav_pop_ph_inc_d true hb1 (by omega) hS4a (r := r3) with
              ⟨s4, _, he4b, hS4, hpo4b⟩
            have hbody4 : (savitchBody T).Exec input (r3, s3)
                ({ r3 with in2Valid := true, sim := { r3.sim with ok := true } }, s4) _ bound :=
              RegProg.Exec.ite_true hS3.usesSpace hret3
                (RegProg.Exec.ite_true hS3.usesSpace hok3_t
                  (RegProg.Exec.ite_true hS3.usesSpace (by simp [hph3_t]) (he4a.seq he4b)))
            have hex : ∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
                cfgWordToNat M wM ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF :=
              ⟨wMF, le_of_eq hwMF_val.symm, h1, h2⟩
            exact ⟨_, s4, wM, _, hr1.trans (hr2.trans (hr3.trans
                (whileLoop_iter hS3.usesSpace hguard3 hbody4))),
              rfl, (decide_eq_true hex).symm, hS4,
              po_trans hpo1 (po_trans hpo2 (po_trans hpo3 (po_trans hpo4a hpo4b)))⟩
          · have hok3_f : r3.sim.ok = false := by rw [hok3]; exact decide_eq_false h2
            rcases hadv true r3 s3 wM v w3 hret3 hok3_f (fun h ↦ h2 h.2) hS3 with
              ⟨rE, sE, wE, _, hrE, hretE, hokE, hSE, hpoE⟩
            exact ⟨rE, sE, wE, _, hr1.trans (hr2.trans (hr3.trans hrE)), hretE, hokE, hSE,
              po_trans hpo1 (po_trans hpo2 (po_trans hpo3 hpoE))⟩
        · have hok1_f : r1.sim.ok = false := by rw [hok1]; exact decide_eq_false h1
          rcases hadv false r1 s1 u wM w1 hret1 hok1_f (fun h ↦ h1 h.1) hS1 with
            ⟨rE, sE, wE, _, hrE, hretE, hokE, hSE, hpoE⟩
          exact ⟨rE, sE, wE, _, hr1.trans hrE, hretE, hokE, hSE, po_trans hpo1 hpoE⟩
    have hd_pos : st.work T.dT (st.workPos T.dT) = some (.inl (.bit true)) := by
      rw [hS.dT_ok.1, hS.dT_ok.2, List.replicate_succ]
      simpa using (encodeBitStack_top_cons (M := M) true (List.replicate d true))
    rcases sav_copy_w hbL hS (r := r) with ⟨s1a, _, he1a, hS1a, hpo1a⟩
    rcases exec_pushFrame3 T hbL (by nlinarith) hS1a (r := r) with ⟨s1b, _, he1b, hS1b, hpo1b⟩
    rcases exec_pushBit T.phT false (by omega) hS1b.usesSpace hS1b.phT_ok (r := r) with
      ⟨s1c, he1c, hph1c, hm1c, hsp1c⟩
    have hS1c := sav_upd_ph hS1b hsp1c hm1c hph1c
    rcases exec_popBit T.dT hb1 hS1c.usesSpace
        (by simpa [List.replicate_succ] using hS1c.dT_ok) (r := r) with
      ⟨s1d, he1d, hd1d, hm1d, hsp1d⟩
    have hS1d := sav_upd_d hS1c hsp1d hm1d hd1d
    rcases sav_copy_wv hbL hS1d (r := r) with ⟨s1, _, he1e, hS1, hpo1e⟩
    have hbody1 : (savitchBody T).Exec input (r, st) (r, s1) _ bound :=
      RegProg.Exec.ite_false hS.usesSpace hret
        (RegProg.Exec.ite_true hS.usesSpace (by simp [hd_pos])
          (he1a.seq (he1b.seq (he1c.seq (he1d.seq he1e)))))
    have hr1 := whileLoop_iter (cond := savitchLoopCond T) hS.usesSpace
      (by simp [savitchLoopCond, hret]) hbody1
    have hpo1 := po_trans hpo1a (po_trans hpo1b
      (po_trans (po_one 8 hm1c) (po_trans (po_one 6 hm1d) hpo1e)))
    let w0 := List.replicate (2 * s + 1) (cfgZeroCell M)
    have hw0_len : w0.length = 2 * s + 1 := List.length_replicate
    have hw0_val : cfgWordToNat M w0 = 0 := cfgWordToNat_replicate_zero M (2 * s + 1)
    rcases hmid ((cfgBase M) ^ (2 * s + 1)) w0 hw0_len r s1 w0
        (by rw [hw0_val, Nat.sub_zero]) hret hS1 with
      ⟨rE, sE, wE, _, hrE, hretE, hokE, hSE, hpoE⟩
    have hiff_top : (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
        cfgWordToNat M w0 ≤ z.val ∧ D.SavitchReach d uF z ∧ D.SavitchReach d z vF) ↔
        D.SavitchReach (d + 1) uF vF := by
      rw [hw0_val, Digraph.savitchReach_iff, Relation.savitchReach_succ]
      simp [Digraph.savitchReach_iff]
    exact ⟨rE, sE, wE, _, hr1.trans hrE, hretE, by rw [hokE, decide_eq_decide]; exact hiff_top,
      hSE, po_trans hpo1 hpoE⟩

private lemma exec_savitchReachProg {M : SpaceTM Bool} {k : ℕ} (T : SavTapes k)
    {input : List Bool} {s bound d : ℕ} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input}
    {u v w : List (CfgCell M)}
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hbL : 2 * s + 2 ≤ bound)
    (hbStk : 3 * d * (2 * s + 2) ≤ bound) (hbd : d ≤ bound)
    (hS : SavState M T input s bound st u v w d [] []) :
    ∃ (r' : CfgReg M) (st' : TapeState k Bool (CfgSym M) input) (w' : List (CfgCell M))
      (steps : ℕ),
      (savitchReachProg T).Exec input (r, st) (r', st') steps bound ∧
      r'.sim.ok = (by
        classical
        exact decide ((wordDigraph M input s).SavitchReach d
          (cfgWordToFin M u hS.u_len) (cfgWordToFin M v hS.v_len))) ∧
      SavState M T input s bound st' u v w' d [] [] ∧ PreservesOutside T st st' := by
  classical
  have he0 := exec_regOnly (fun r' : CfgReg M ↦ { r' with in2Valid := false }) hS.usesSpace (r := r)
  rcases eval_savitchLoop T hlog hbL d { r with in2Valid := false } st u v w [] [] rfl
      (by simpa using hbStk) (by simpa using hbd) hbd hS with
    ⟨r', st', w', stL, hrL, hret', hok', hS', hpo⟩
  have hph_nil : st'.work T.phT (st'.workPos T.phT) = some (.inl .sep) := by
    rw [hS'.phT_ok.1, hS'.phT_ok.2]; simp
  have hexit : (savitchLoop T).Exec input ({ r with in2Valid := false }, st) (r', st')
      (stL + 1) bound :=
    hrL.trans (RegProg.Exec.while_false hS'.usesSpace (by simp [savitchLoopCond, hret', hph_nil]))
  exact ⟨r', st', w', _, he0.seq hexit, hok', hS', hpo⟩

/-! ### Section 3: Full Savitch Simulator, Outer Target Search, and Main Theorem -/

private def mkSavTapes (kS : ℕ) : SavTapes (kS + 2 + 9) where
  idx i := ⟨kS + i.1, by omega⟩
  inj i j h := Fin.ext (by simp only [Fin.mk.injEq] at h; omega)

private lemma exec_seqN_pushBit {M : SpaceTM Bool} {k : ℕ} (t : Fin k) (c : ℕ)
    {input : List Bool} {r : CfgReg M} {st : TapeState k Bool (CfgSym M) input} {bound a : ℕ}
    (hb : a + c ≤ bound) (hsp : st.UsesSpace bound)
    (ht : HasBitStackAt st t (List.replicate a true)) :
    ∃ st' steps, (seqN c (pushBit t true)).Exec input (r, st) (r, st') steps bound ∧
      HasBitStackAt st' t (List.replicate (a + c) true) ∧ OnlyModifies t st st' ∧
      st'.UsesSpace bound := by
  induction c generalizing a st with
  | zero =>
    exact ⟨st, 0, by rw [seqN_zero]; exact RegProg.Exec.skip, ht, OnlyModifies.refl t st, hsp⟩
  | succ c ih =>
    rcases exec_pushBit t true (by rw [List.length_replicate]; omega) hsp ht (r := r) with
      ⟨s1, he1, ht1, hm1, hsp1⟩
    have ht1' : HasBitStackAt s1 t (List.replicate (a + 1) true) := by
      rw [List.replicate_succ]; exact ht1
    rcases ih (a := a + 1) (st := s1) (by omega) hsp1 ht1' with ⟨s2, steps2, he2, ht2, hm2, hsp2⟩
    have hseq : (seqN (c + 1) (pushBit t true)).Exec input (r, st) (r, s2) (2 + steps2) bound := by
      rw [seqN_succ]; exact he1.seq he2
    exact ⟨s2, 2 + steps2, hseq, by simpa [Nat.add_assoc, Nat.add_comm 1 c] using ht2,
      hm1.trans hm2, hsp2⟩

private noncomputable def savitchInitProg {M : SpaceTM Bool} (kS : ℕ) :
    RegProg (CfgReg M) (kS + 2 + 9) Bool (CfgSym M) :=
  let sT : Fin (kS + 2 + 9) := ⟨0, by omega⟩
  let T := mkSavTapes kS
  let srcT : Fin (kS + 2 + 9) := ⟨kS + 9, by omega⟩
  let tgtT : Fin (kS + 2 + 9) := ⟨kS + 10, by omega⟩
  .seq (liftSimProg (initSepBin T.tmpT))
    (.seq (initZeroCfgWord sT T.tmpT T.zeroT)
      (.seq (initZeroCfgWord sT T.tmpT T.uT)
        (.seq (initZeroCfgWord sT T.tmpT T.vT)
          (.seq (initZeroCfgWord sT T.tmpT T.wT)
            (.seq (liftSimProg (initSepBin T.dT))
              (.seq (repeatCfgS sT T.tmpT (seqN (cfgDepthConst M) (pushBit T.dT true)))
                (.seq (liftSimProg (initSepBin T.stkT))
                  (.seq (liftSimProg (initSepBin T.phT))
                    (.seq (initStartCfgWord sT T.tmpT srcT)
                      (initZeroCfgWord sT T.tmpT tgtT))))))))))

private lemma exec_savitchInitProg {M : SpaceTM Bool} {kS : ℕ} (hkS : 1 ≤ kS)
    {input : List Bool} {s bound : ℕ} {r : CfgReg M}
    {st : TapeState (kS + 2 + 9) Bool (CfgSym M) input}
    (hs1 : 1 ≤ s) (hbL : 2 * s + 2 ≤ bound) (hbD : cfgDepthConst M * s ≤ bound)
    (hsp : st.UsesSpace bound) (hin0 : st.inPos = 0)
    (hS : HasSimBinAt st ⟨0, by omega⟩ (natToBits s))
    (hN : HasSimBinAt st ⟨kS, by omega⟩ (natToBits input.length))
    (hblank : ∀ j : Fin (kS + 2 + 9), kS + 1 ≤ j.1 → st.workPos j = 0 ∧ st.work j = fun _ ↦ none) :
    let w0 := List.replicate (2 * s + 1) (cfgZeroCell M)
    let wStart := cfgEncode M input s (M.initSpaceCfg input s)
    ∃ r' st' steps, (savitchInitProg kS).Exec input (r, st) (r', st') steps bound ∧
      SavState M (mkSavTapes kS) input s bound st' w0 w0 w0 (cfgDepthConst M * s) [] [] ∧
      HasCfgWordAt st' ⟨kS + 9, by omega⟩ wStart ∧
      HasCfgWordAt st' ⟨kS + 10, by omega⟩ w0 := by
  let sT : Fin (kS + 2 + 9) := ⟨0, by omega⟩
  let T := mkSavTapes kS
  let srcT : Fin (kS + 2 + 9) := ⟨kS + 9, by omega⟩
  let tgtT : Fin (kS + 2 + 9) := ⟨kS + 10, by omega⟩
  have hb1 : 1 ≤ bound := by omega
  have ne_of_lt : ∀ {a b : Fin (kS + 2 + 9)}, a.1 ≠ b.1 → a ≠ b :=
    fun h heq ↦ h (congrArg Fin.val heq)
  have hblank_step : ∀ {m : ℕ} {a b : Fin (kS + 2 + 9)}
      {s₁ s₂ : TapeState (kS + 2 + 9) Bool (CfgSym M) input},
      a.1 < m → b.1 < m → OnlyModifies₂ a b s₁ s₂ →
      (∀ j : Fin (kS + 2 + 9), m ≤ j.1 → s₁.workPos j = 0 ∧ s₁.work j = fun _ ↦ none) →
      ∀ j : Fin (kS + 2 + 9), m ≤ j.1 → s₂.workPos j = 0 ∧ s₂.work j = fun _ ↦ none :=
    fun ha hb hm hbl j hj ↦
      let h := hm.2 j (ne_of_lt (by omega)) (ne_of_lt (by omega))
      ⟨h.2.trans (hbl j hj).1, h.1.trans (hbl j hj).2⟩
  have hblank_step1 : ∀ {m : ℕ} {a : Fin (kS + 2 + 9)}
      {s₁ s₂ : TapeState (kS + 2 + 9) Bool (CfgSym M) input},
      a.1 < m → OnlyModifies a s₁ s₂ →
      (∀ j : Fin (kS + 2 + 9), m ≤ j.1 → s₁.workPos j = 0 ∧ s₁.work j = fun _ ↦ none) →
      ∀ j : Fin (kS + 2 + 9), m ≤ j.1 → s₂.workPos j = 0 ∧ s₂.work j = fun _ ↦ none :=
    fun ha hm hbl j hj ↦
      let h := hm.2 j (ne_of_lt (by omega))
      ⟨h.2.trans (hbl j hj).1, h.1.trans (hbl j hj).2⟩
  rcases exec_lift_initSepBin T.tmpT hb1 hsp (hblank T.tmpT (by dsimp [T, mkSavTapes]; omega)).1
      (hblank T.tmpT (by dsimp [T, mkSavTapes]; omega)).2 (r := r) with ⟨s1, he1, htmp1, hm1, hsp1⟩
  have hS1 : HasSimBinAt s1 sT (natToBits s) :=
    bin_eq (hm1.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))) hS
  have hN1 : HasSimBinAt s1 T.nT (natToBits input.length) :=
    bin_eq (hm1.2 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hN
  have hbl1 := hblank_step1 (m := kS + 2) (by dsimp [T, mkSavTapes]; omega)
    hm1 (fun j hj ↦ hblank j (by omega))
  rcases exec_initZeroCfgWord sT T.tmpT T.zeroT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
      hs1 hbL hsp1 hS1 htmp1 (hbl1 T.zeroT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl1 T.zeroT (by dsimp [T, mkSavTapes]; omega)).2 (r := r) with
    ⟨r2, s2, _, he2, hzero2, hS2, htmp2, hm2, hsp2⟩
  have hN2 := bin_eq (hm2.2 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hN1
  have hbl2 := hblank_step (m := kS + 3) (by dsimp [T, mkSavTapes]; omega)
    (by dsimp [T, mkSavTapes]; omega) hm2 (fun j hj ↦ hbl1 j (by omega))
  rcases exec_initZeroCfgWord sT T.tmpT T.uT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
      hs1 hbL hsp2 hS2 htmp2 (hbl2 T.uT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl2 T.uT (by dsimp [T, mkSavTapes]; omega)).2 (r := r2) with
    ⟨r3, s3, _, he3, hu3, hS3, htmp3, hm3, hsp3⟩
  have hN3 := bin_eq (hm3.2 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hN2
  have hzero3 := cfg_eq (hm3.2 T.zeroT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hzero2
  have hbl3 := hblank_step (m := kS + 4) (by dsimp [T, mkSavTapes]; omega)
    (by dsimp [T, mkSavTapes]; omega) hm3 (fun j hj ↦ hbl2 j (by omega))
  rcases exec_initZeroCfgWord sT T.tmpT T.vT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
      hs1 hbL hsp3 hS3 htmp3 (hbl3 T.vT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl3 T.vT (by dsimp [T, mkSavTapes]; omega)).2 (r := r3) with
    ⟨r4, s4, _, he4, hv4, hS4, htmp4, hm4, hsp4⟩
  have hN4 := bin_eq (hm4.2 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hN3
  have hzero4 := cfg_eq (hm4.2 T.zeroT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hzero3
  have hu4 := cfg_eq (hm4.2 T.uT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hu3
  have hbl4 := hblank_step (m := kS + 5) (by dsimp [T, mkSavTapes]; omega)
    (by dsimp [T, mkSavTapes]; omega) hm4 (fun j hj ↦ hbl3 j (by omega))
  rcases exec_initZeroCfgWord sT T.tmpT T.wT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
      hs1 hbL hsp4 hS4 htmp4 (hbl4 T.wT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl4 T.wT (by dsimp [T, mkSavTapes]; omega)).2 (r := r4) with
    ⟨r5, s5, _, he5, hw5, hS5, htmp5, hm5, hsp5⟩
  have hN5 := bin_eq (hm5.2 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hN4
  have hzero5 := cfg_eq (hm5.2 T.zeroT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hzero4
  have hu5 := cfg_eq (hm5.2 T.uT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hu4
  have hv5 := cfg_eq (hm5.2 T.vT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
    (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) hv4
  have hbl5 := hblank_step (m := kS + 6) (by dsimp [T, mkSavTapes]; omega)
    (by dsimp [T, mkSavTapes]; omega) hm5 (fun j hj ↦ hbl4 j (by omega))
  rcases exec_lift_initSepBin T.dT hb1 hsp5 (hbl5 T.dT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl5 T.dT (by dsimp [T, mkSavTapes]; omega)).2 (r := r5) with ⟨s6, he6, hd6_b, hm6, hsp6⟩
  have hS6 := bin_eq (hm6.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))) hS5
  have htmp6 := bin_eq (hm6.2 T.tmpT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) htmp5
  let InvD : ℕ → TapeState (kS + 2 + 9) Bool (CfgSym M) input → Prop := fun t stD ↦
    stD.UsesSpace bound ∧ stD.inPos = 0 ∧
    HasBitStackAt stD T.dT (List.replicate (t * cfgDepthConst M) true) ∧
    ∀ j : Fin (kS + 2 + 9), j ≠ T.tmpT → j ≠ T.dT →
      stD.work j = s6.work j ∧ stD.workPos j = s6.workPos j
  rcases exec_repeatCfgS sT T.tmpT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (seqN (cfgDepthConst M) (pushBit T.dT true)) InvD hs1 (by omega)
      (fun _ _ h ↦ h.1)
      (fun t sA sB hA hin hoth hspB ↦
        ⟨hspB, hin.trans hA.2.1, bit_eq (hoth T.dT (ne_of_lt (by dsimp [T, mkSavTapes]; omega)))
          hA.2.2.1, fun j h1 h2 ↦
            ⟨(hoth j h1).1.trans (hA.2.2.2 j h1 h2).1, (hoth j h1).2.trans (hA.2.2.2 j h1 h2).2⟩⟩)
      (fun t ht r0 st0 h0 ↦ by
        rcases exec_seqN_pushBit T.dT (cfgDepthConst M)
            (by have : (t + 1) * cfgDepthConst M ≤ s * cfgDepthConst M :=
                  Nat.mul_le_mul_right _ ht
                nlinarith) h0.1 h0.2.2.1 (r := r0) with ⟨st1, _, he1', hd1', hm1', hsp1'⟩
        refine ⟨r0, st1, _, he1', ⟨hsp1', hm1'.1.trans h0.2.1,
            by simpa [Nat.succ_mul] using hd1', fun j h1 h2 ↦
              ⟨(hm1'.2 j h2).1.trans (h0.2.2.2 j h1 h2).1,
               (hm1'.2 j h2).2.trans (h0.2.2.2 j h1 h2).2⟩⟩,
          (hm1'.2 T.tmpT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))).1,
          (hm1'.2 T.tmpT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))).2,
          (hm1'.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))).1,
          (hm1'.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))).2⟩)
      ⟨hsp6, hm6.1.trans (hm5.1.trans (hm4.1.trans (hm3.1.trans (hm2.1.trans
        (hm1.1.trans hin0))))), by simpa using hasBitStackAt_nil_of_simBin hd6_b,
        fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
      hS6 htmp6 (r := r5) with ⟨r7, s7, _, he7, ⟨hsp7, hin7, hd7, hoth7⟩, hS7, htmp7, _⟩
  have hkeep67 : ∀ j : Fin (kS + 2 + 9), j ≠ T.tmpT → j ≠ T.dT →
      s7.work j = s5.work j ∧ s7.workPos j = s5.workPos j := fun j h1 h2 ↦
    ⟨(hoth7 j h1 h2).1.trans (hm6.2 j h2).1, (hoth7 j h1 h2).2.trans (hm6.2 j h2).2⟩
  have hbl7 : ∀ j : Fin (kS + 2 + 9), kS + 7 ≤ j.1 → s7.workPos j = 0 ∧ s7.work j = fun _ ↦ none :=
    fun j hj ↦
      let h := hkeep67 j (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
      ⟨h.2.trans (hbl5 j (by omega)).1, h.1.trans (hbl5 j (by omega)).2⟩
  rcases exec_lift_initSepBin T.stkT hb1 hsp7 (hbl7 T.stkT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl7 T.stkT (by dsimp [T, mkSavTapes]; omega)).2 (r := r7) with ⟨s8, he8, hstk8_b, hm8, hsp8⟩
  have hbl8 := hblank_step1 (m := kS + 8) (by dsimp [T, mkSavTapes]; omega)
    hm8 (fun j hj ↦ hbl7 j (by omega))
  rcases exec_lift_initSepBin T.phT hb1 hsp8 (hbl8 T.phT (by dsimp [T, mkSavTapes]; omega)).1
      (hbl8 T.phT (by dsimp [T, mkSavTapes]; omega)).2 (r := r7) with ⟨s9, he9, hph9_b, hm9, hsp9⟩
  have hbl9 := hblank_step1 (m := kS + 9) (by dsimp [T, mkSavTapes]; omega)
    hm9 (fun j hj ↦ hbl8 j (by omega))
  have hS9 := bin_eq (hm9.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega)))
    (bin_eq (hm8.2 sT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))) hS7)
  have htmp9 := bin_eq (hm9.2 T.tmpT (ne_of_lt (by dsimp [T, mkSavTapes]; omega)))
    (bin_eq (hm8.2 T.tmpT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))) htmp7)
  rcases exec_initStartCfgWord sT T.tmpT srcT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, srcT]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
      hs1 hbL hsp9 hS9 htmp9 (hbl9 srcT (by dsimp [srcT]; omega)).1
      (hbl9 srcT (by dsimp [srcT]; omega)).2 (r := r7) with
    ⟨r10, s10, _, he10, hsrc10, hS10, htmp10, hm10, hsp10⟩
  have hbl10 := hblank_step (m := kS + 10) (by dsimp [T, mkSavTapes]; omega)
    (by dsimp [srcT]; omega) hm10 (fun j hj ↦ hbl9 j (by omega))
  rcases exec_initZeroCfgWord sT T.tmpT tgtT (ne_of_lt (by dsimp [sT, T, mkSavTapes]; omega))
      (ne_of_lt (by dsimp [sT, tgtT]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))
      hs1 hbL hsp10 hS10 htmp10 (hbl10 tgtT (by dsimp [tgtT]; omega)).1
      (hbl10 tgtT (by dsimp [tgtT]; omega)).2 (r := r10) with
    ⟨r11, s11, _, he11, htgt11, _, htmp11, hm11, hsp11⟩
  have hk7_11 : ∀ j : Fin (kS + 2 + 9), j ≠ T.tmpT → j ≠ T.stkT → j ≠ T.phT →
      j ≠ srcT → j ≠ tgtT → s11.work j = s7.work j ∧ s11.workPos j = s7.workPos j := by
    intro j h1 h2 h3 h4 h5
    exact ⟨(hm11.2 j h1 h5).1.trans
        ((hm10.2 j h1 h4).1.trans ((hm9.2 j h3).1.trans (hm8.2 j h2).1)),
      (hm11.2 j h1 h5).2.trans ((hm10.2 j h1 h4).2.trans ((hm9.2 j h3).2.trans (hm8.2 j h2).2))⟩
  have hk5_11 : ∀ j : Fin (kS + 2 + 9), j ≠ T.tmpT → j ≠ T.dT → j ≠ T.stkT → j ≠ T.phT →
      j ≠ srcT → j ≠ tgtT → s11.work j = s5.work j ∧ s11.workPos j = s5.workPos j :=
    fun j h1 h2 h3 h4 h5 h6 ↦
      ⟨(hk7_11 j h1 h3 h4 h5 h6).1.trans (hkeep67 j h1 h2).1,
       (hk7_11 j h1 h3 h4 h5 h6).2.trans (hkeep67 j h1 h2).2⟩
  refine ⟨r11, s11, _,
    he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq
      (he7.seq (he8.seq (he9.seq (he10.seq he11))))))))),
    ⟨hsp11, hm11.1.trans (hm10.1.trans (hm9.1.trans (hm8.1.trans hin7))),
      bin_eq (hk5_11 T.nT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))) hN5,
      htmp11,
      cfg_eq (hk5_11 T.zeroT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))) hzero5,
      cfg_eq (hk5_11 T.uT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))) hu5,
      cfg_eq (hk5_11 T.vT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))) hv5,
      cfg_eq (hk5_11 T.wT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))) hw5,
      bit_eq (hk7_11 T.dT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes]; omega)) (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
        (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega)))
        (by simpa [Nat.mul_comm] using hd7),
      stk_eq ⟨(hm11.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))).1.trans
          ((hm10.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))).1.trans
          (hm9.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))).1),
        (hm11.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))).2.trans
          ((hm10.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))).2.trans
          (hm9.2 T.stkT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))).2)⟩
        (hasWordStackAt_nil_of_simBin hstk8_b),
      bit_eq ⟨(hm11.2 T.phT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))).1.trans
          (hm10.2 T.phT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))).1,
        (hm11.2 T.phT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, tgtT]; omega))).2.trans
          (hm10.2 T.phT (ne_of_lt (by dsimp [T, mkSavTapes]; omega))
            (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))).2⟩
        (hasBitStackAt_nil_of_simBin hph9_b),
      List.length_replicate, List.length_replicate, List.length_replicate⟩,
    cfg_eq (hm11.2 srcT (ne_of_lt (by dsimp [T, mkSavTapes, srcT]; omega))
      (ne_of_lt (by dsimp [srcT, tgtT]; omega))) hsrc10,
    htgt11⟩

private noncomputable def savitchOuterLoop {M : SpaceTM Bool} (kS : ℕ) :
    RegProg (CfgReg M) (kS + 2 + 9) Bool (CfgSym M) :=
  let T := mkSavTapes kS
  let srcT : Fin (kS + 2 + 9) := ⟨kS + 9, by omega⟩
  let tgtT : Fin (kS + 2 + 9) := ⟨kS + 10, by omega⟩
  .whileLoop (fun r _ _ ↦ r.in1Valid && !r.inEq)
    (.seq (isAcceptCfgWord T.nT tgtT)
      (.seq (.ite (fun r _ _ ↦ r.sim.ok)
          (.seq (copyCfgWord srcT T.uT)
            (.seq (copyCfgWord tgtT T.vT)
              (.seq (savitchReachProg T)
                (.ite (fun r _ _ ↦ r.sim.ok)
                  (.act fun r _ w ↦ ({ r with inEq := true }, w, .stay, fun _ ↦ .stay))
                  (.act fun r _ w ↦ ({ r with inEq := false }, w, .stay, fun _ ↦ .stay))))))
          (.act fun r _ w ↦ ({ r with inEq := false }, w, .stay, fun _ ↦ .stay)))
        (.seq (incCfgWord tgtT)
          (.act fun r _ w ↦ ({ r with in1Valid := r.sim.ok }, w, .stay, fun _ ↦ .stay)))))

private noncomputable def savitchOuterProg {M : SpaceTM Bool} (kS : ℕ) :
    RegProg (CfgReg M) (kS + 2 + 9) Bool (CfgSym M) :=
  .seq (savitchInitProg kS)
    (.seq (.act fun r _ w ↦ ({ r with inEq := false, in1Valid := true }, w, .stay, fun _ ↦ .stay))
      (savitchOuterLoop kS))

private lemma exec_savitchOuterLoop {M : SpaceTM Bool} {kS : ℕ} {input : List Bool}
    {s bound d : ℕ} (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hbL : 2 * s + 2 ≤ bound)
    (hbStk : 3 * d * (2 * s + 2) ≤ bound) (hbd : d ≤ bound)
    {wStart : List (CfgCell M)} (hwStart : wStart.length = 2 * s + 1) :
    let T := mkSavTapes kS
    let srcT : Fin (kS + 2 + 9) := ⟨kS + 9, by omega⟩
    let tgtT : Fin (kS + 2 + 9) := ⟨kS + 10, by omega⟩
    let D := wordDigraph M input s
    let startF := cfgWordToFin M wStart hwStart
    ∀ (rem : ℕ) (wTgt : List (CfgCell M)) (_hwTgt : wTgt.length = 2 * s + 1)
      (r : CfgReg M) (st : TapeState (kS + 2 + 9) Bool (CfgSym M) input)
      (u v w : List (CfgCell M)),
      (cfgBase M) ^ (2 * s + 1) - cfgWordToNat M wTgt = rem →
      r.inEq = false → r.in1Valid = true →
      SavState M T input s bound st u v w d [] [] →
      HasCfgWordAt st srcT wStart → HasCfgWordAt st tgtT wTgt →
      ∃ r' st' steps, (savitchOuterLoop kS).Exec input (r, st) (r', st') steps bound ∧
        r'.inEq = (by
          classical
          exact decide (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
            cfgWordToNat M wTgt ≤ z.val ∧ IsAcceptCfgIdx M input s z ∧ D.SavitchReach d startF z)) ∧
        st'.UsesSpace bound := by
  classical
  let T := mkSavTapes kS
  let srcT : Fin (kS + 2 + 9) := ⟨kS + 9, by omega⟩
  let tgtT : Fin (kS + 2 + 9) := ⟨kS + 10, by omega⟩
  let D := wordDigraph M input s
  let startF := cfgWordToFin M wStart hwStart
  have hsrc_out : ∀ i : Fin 9, srcT ≠ T.idx i := fun i h ↦ by
    have := congrArg Fin.val h; dsimp [srcT, T, mkSavTapes] at this; omega
  have htgt_out : ∀ i : Fin 9, tgtT ≠ T.idx i := fun i h ↦ by
    have := congrArg Fin.val h; dsimp [tgtT, T, mkSavTapes] at this; omega
  have hst_ne : srcT ≠ tgtT := fun h ↦ by
    have := congrArg Fin.val h; dsimp [srcT, tgtT] at this; omega
  dsimp only
  intro rem; induction rem with
  | zero =>
    intro wTgt hwTgt _ _ _ _ _ hrem
    have hlt := cfgWordToNat_lt M wTgt; rw [hwTgt] at hlt; omega
  | succ rem' ih =>
    intro wTgt hwTgt r st u v w hrem heq0 hmore0 hS hsrc htgt
    let tgtF := cfgWordToFin M wTgt hwTgt
    have htgtF_val : tgtF.val = cfgWordToNat M wTgt := cfgWordToFin_val M wTgt hwTgt
    rcases exec_isAcceptCfgWord T.nT tgtT (htgt_out 0).symm hwTgt hlog hbL hS.usesSpace
        hS.nT_ok htgt (r := r) with ⟨r1, s1, _, he1, hacc1, hn1, htgt1, hm1, hsp1⟩
    have hS1 : SavState M T input s bound s1 u v w d [] [] := by
      have hk : ∀ i : Fin 9, i ≠ 0 → s1.work (T.idx i) = st.work (T.idx i) ∧
          s1.workPos (T.idx i) = st.workPos (T.idx i) :=
        fun i hi ↦ hm1.2 (T.idx i) (T.inj.ne hi) (htgt_out i).symm
      exact ⟨hsp1, hm1.1.trans hS.inPos0, hn1, bin_eq (hk 1 (by decide)) hS.tmpT_ok,
        cfg_eq (hk 2 (by decide)) hS.zeroT_ok, cfg_eq (hk 3 (by decide)) hS.uT_ok,
        cfg_eq (hk 4 (by decide)) hS.vT_ok, cfg_eq (hk 5 (by decide)) hS.wT_ok,
        bit_eq (hk 6 (by decide)) hS.dT_ok, stk_eq (hk 7 (by decide)) hS.stkT_ok,
        bit_eq (hk 8 (by decide)) hS.phT_ok, hS.u_len, hS.v_len, hS.w_len⟩
    have hsrc1 : HasCfgWordAt s1 srcT wStart := cfg_eq (hm1.2 srcT (hsrc_out 0) hst_ne) hsrc
    have hchk : ∃ r2 s2 u2 v2 w2 steps2,
        (RegProg.ite (fun r' _ _ ↦ r'.sim.ok)
          (.seq (copyCfgWord srcT T.uT)
            (.seq (copyCfgWord tgtT T.vT)
              (.seq (savitchReachProg T)
                (.ite (fun r' _ _ ↦ r'.sim.ok)
                  (.act fun r' _ w' ↦ ({ r' with inEq := true }, w', .stay, fun _ ↦ .stay))
                  (.act fun r' _ w' ↦ ({ r' with inEq := false }, w', .stay, fun _ ↦ .stay))))))
          (.act fun r' _ w' ↦ ({ r' with inEq := false }, w', .stay, fun _ ↦ .stay))).Exec
          input (r1, s1) (r2, s2) steps2 bound ∧
        r2.inEq = decide (IsAcceptCfgIdx M input s tgtF ∧ D.SavitchReach d startF tgtF) ∧
        SavState M T input s bound s2 u2 v2 w2 d [] [] ∧
        HasCfgWordAt s2 srcT wStart ∧ HasCfgWordAt s2 tgtT wTgt := by
      by_cases hacc : IsAcceptCfgIdx M input s tgtF
      · have hok1 : r1.sim.ok = true := by rw [hacc1]; exact decide_eq_true hacc
        rcases exec_copyCfgWord_over srcT T.uT (hsrc_out 3) hwStart hS1.u_len hbL hsp1 hsrc1
            hS1.uT_ok (r := r1) with ⟨s2a, _, he2a, hsrc2a, hu2a, hm2a, hsp2a⟩
        have hS2a : SavState M T input s bound s2a wStart v w d [] [] :=
          let hk (i : Fin 9) (hi : i ≠ 3) := hm2a.2 (T.idx i) (hsrc_out i).symm (T.inj.ne hi)
          sav_upd hS1 hsp2a (hm2a.1.trans hS1.inPos0)
            (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
            ⟨hu2a, hwStart⟩ ⟨cfg_eq (hk 4 (by decide)) hS1.vT_ok, hS1.v_len⟩
            ⟨cfg_eq (hk 5 (by decide)) hS1.wT_ok, hS1.w_len⟩
            (bit_eq (hk 6 (by decide)) hS1.dT_ok) (stk_eq (hk 7 (by decide)) hS1.stkT_ok)
            (bit_eq (hk 8 (by decide)) hS1.phT_ok)
        have htgt2a : HasCfgWordAt s2a tgtT wTgt :=
          cfg_eq (hm2a.2 tgtT hst_ne.symm (htgt_out 3)) htgt1
        rcases exec_copyCfgWord_over tgtT T.vT (htgt_out 4) hwTgt hS2a.v_len hbL hsp2a htgt2a
            hS2a.vT_ok (r := r1) with ⟨s2b, _, he2b, htgt2b, hv2b, hm2b, hsp2b⟩
        have hS2b : SavState M T input s bound s2b wStart wTgt w d [] [] :=
          let hk (i : Fin 9) (hi : i ≠ 4) := hm2b.2 (T.idx i) (htgt_out i).symm (T.inj.ne hi)
          sav_upd hS2a hsp2b (hm2b.1.trans hS2a.inPos0)
            (fun i hi ↦ hk i (by rcases hi with rfl | rfl | rfl <;> decide))
            ⟨cfg_eq (hk 3 (by decide)) hS2a.uT_ok, hS2a.u_len⟩ ⟨hv2b, hwTgt⟩
            ⟨cfg_eq (hk 5 (by decide)) hS2a.wT_ok, hS2a.w_len⟩
            (bit_eq (hk 6 (by decide)) hS2a.dT_ok) (stk_eq (hk 7 (by decide)) hS2a.stkT_ok)
            (bit_eq (hk 8 (by decide)) hS2a.phT_ok)
        have hsrc2b : HasCfgWordAt s2b srcT wStart :=
          cfg_eq (hm2b.2 srcT hst_ne (hsrc_out 4)) hsrc2a
        rcases exec_savitchReachProg T hlog hbL hbStk hbd hS2b (r := r1) with
          ⟨r2c, s2c, w2c, _, he2c, hok2c, hS2c, hpo2c⟩
        have hsrc2c : HasCfgWordAt s2c srcT wStart := cfg_eq (hpo2c srcT hsrc_out) hsrc2b
        have htgt2c : HasCfgWordAt s2c tgtT wTgt := cfg_eq (hpo2c tgtT htgt_out) htgt2b
        by_cases hreach : D.SavitchReach d startF tgtF
        · have hok2c_t : r2c.sim.ok = true := by rw [hok2c]; exact decide_eq_true hreach
          have he2d := exec_regOnly (fun r' : CfgReg M ↦ { r' with inEq := true })
            hS2c.usesSpace (r := r2c)
          exact ⟨_, s2c, wStart, wTgt, w2c, _,
            RegProg.Exec.ite_true (cond := fun r' _ _ ↦ r'.sim.ok) hsp1 hok1
              (he2a.seq (he2b.seq (he2c.seq
                (RegProg.Exec.ite_true (cond := fun r' _ _ ↦ r'.sim.ok) hS2c.usesSpace hok2c_t
                  he2d)))),
            (decide_eq_true ⟨hacc, hreach⟩).symm, hS2c, hsrc2c, htgt2c⟩
        · have hok2c_f : r2c.sim.ok = false := by rw [hok2c]; exact decide_eq_false hreach
          have hno : ¬ (IsAcceptCfgIdx M input s tgtF ∧ D.SavitchReach d startF tgtF) :=
            fun h ↦ hreach h.2
          have he2d := exec_regOnly (fun r' : CfgReg M ↦ { r' with inEq := false })
            hS2c.usesSpace (r := r2c)
          exact ⟨_, s2c, wStart, wTgt, w2c, _,
            RegProg.Exec.ite_true (cond := fun r' _ _ ↦ r'.sim.ok) hsp1 hok1
              (he2a.seq (he2b.seq (he2c.seq
                (RegProg.Exec.ite_false (cond := fun r' _ _ ↦ r'.sim.ok) hS2c.usesSpace hok2c_f
                  he2d)))),
            (decide_eq_false hno).symm, hS2c, hsrc2c, htgt2c⟩
      · have hok1 : r1.sim.ok = false := by rw [hacc1]; exact decide_eq_false hacc
        have hno : ¬ (IsAcceptCfgIdx M input s tgtF ∧ D.SavitchReach d startF tgtF) :=
          fun h ↦ hacc h.1
        have he2f := exec_regOnly (fun r' : CfgReg M ↦ { r' with inEq := false }) hsp1 (r := r1)
        exact ⟨_, s1, u, v, w, _,
          RegProg.Exec.ite_false (cond := fun r' _ _ ↦ r'.sim.ok) hsp1 hok1 he2f,
          (decide_eq_false hno).symm, hS1, hsrc1, htgt1⟩
    rcases hchk with ⟨r2, s2, u2, v2, w2, _, he2, hres2, hS2, hsrc2, htgt2⟩
    rcases exec_incCfgWord tgtT (by rw [hwTgt]; omega) hS2.usesSpace htgt2 (r := r2) with
      ⟨s3, _, he3, htgt3, hm3, hsp3⟩
    let r3 : CfgReg M := { r2 with sim := { r2.sim with
      ok := decide (cfgWordToNat M wTgt + 1 < (cfgBase M) ^ wTgt.length) } }
    have he4 := exec_regOnly (fun r' : CfgReg M ↦ { r' with in1Valid := r'.sim.ok }) hsp3 (r := r3)
    let r4 : CfgReg M := { r3 with in1Valid := r3.sim.ok }
    have hr4_eq : r4.inEq = r2.inEq := rfl
    have hr4_val : r4.in1Valid = decide (cfgWordToNat M wTgt + 1 < (cfgBase M) ^ wTgt.length) :=
      rfl
    have hS3 : SavState M T input s bound s3 u2 v2 w2 d [] [] :=
      let hk (i : Fin 9) := hm3.2 (T.idx i) (htgt_out i).symm
      sav_upd hS2 hsp3 (hm3.1.trans hS2.inPos0) (fun i _ ↦ hk i)
        ⟨cfg_eq (hk 3) hS2.uT_ok, hS2.u_len⟩ ⟨cfg_eq (hk 4) hS2.vT_ok, hS2.v_len⟩
        ⟨cfg_eq (hk 5) hS2.wT_ok, hS2.w_len⟩ (bit_eq (hk 6) hS2.dT_ok)
        (stk_eq (hk 7) hS2.stkT_ok) (bit_eq (hk 8) hS2.phT_ok)
    have hsrc3 : HasCfgWordAt s3 srcT wStart := cfg_eq (hm3.2 srcT hst_ne) hsrc2
    have heBody := he1.seq (he2.seq (he3.seq he4))
    have hcond0 : (r.in1Valid && !r.inEq) = true := by simp [hmore0, heq0]
    cases hfound : r2.inEq with
    | true =>
      have hcond4 : (r4.in1Valid && !r4.inEq) = false := by simp [hr4_eq, hfound]
      have hhit : IsAcceptCfgIdx M input s tgtF ∧ D.SavitchReach d startF tgtF := by
        rw [hfound] at hres2; exact of_decide_eq_true hres2.symm
      have hex : ∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
          cfgWordToNat M wTgt ≤ z.val ∧ IsAcceptCfgIdx M input s z ∧ D.SavitchReach d startF z :=
        ⟨tgtF, htgtF_val.ge, hhit.1, hhit.2⟩
      exact ⟨r4, s3, _,
        by
          unfold savitchOuterLoop
          exact RegProg.Exec.while_true (cond := fun (r' : CfgReg M) _ _ ↦ r'.in1Valid && !r'.inEq)
            hS.usesSpace hcond0 heBody (RegProg.Exec.while_false hsp3 hcond4),
        by rw [hr4_eq, hfound]; exact (decide_eq_true hex).symm, hsp3⟩
    | false =>
      have hmiss : ¬ (IsAcceptCfgIdx M input s tgtF ∧ D.SavitchReach d startF tgtF) := by
        rw [hfound] at hres2; exact of_decide_eq_false hres2.symm
      cases rem' with
      | zero =>
        have hnotlt : ¬ (cfgWordToNat M wTgt + 1 < (cfgBase M) ^ wTgt.length) := by
          have hlt := cfgWordToNat_lt M wTgt; rw [hwTgt] at hlt ⊢; omega
        have hvalF : r4.in1Valid = false := by rw [hr4_val]; exact decide_eq_false hnotlt
        have hcond4 : (r4.in1Valid && !r4.inEq) = false := by simp [hvalF]
        have hnoex : ¬ ∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
            cfgWordToNat M wTgt ≤ z.val ∧ IsAcceptCfgIdx M input s z ∧
              D.SavitchReach d startF z := by
          rintro ⟨z, hzle, hzacc, hzreach⟩
          have hz_eq : z = tgtF := Fin.ext (by
            have hlt := cfgWordToNat_lt M wTgt; rw [hwTgt] at hlt; omega)
          exact hmiss (hz_eq ▸ ⟨hzacc, hzreach⟩)
        exact ⟨r4, s3, _,
          by
            unfold savitchOuterLoop
            exact RegProg.Exec.while_true
              (cond := fun (r' : CfgReg M) _ _ ↦ r'.in1Valid && !r'.inEq)
              hS.usesSpace hcond0 heBody (RegProg.Exec.while_false hsp3 hcond4),
          by rw [hr4_eq, hfound]; exact (decide_eq_false hnoex).symm, hsp3⟩
      | succ rem'' =>
        have hlt_next : cfgWordToNat M wTgt + 1 < (cfgBase M) ^ wTgt.length := by
          have hlt := cfgWordToNat_lt M wTgt; rw [hwTgt] at hlt ⊢; omega
        have hvalT : r4.in1Valid = true := by rw [hr4_val]; exact decide_eq_true hlt_next
        let wNext := incCfgWordAux M wTgt
        have hwNext : wNext.length = 2 * s + 1 := (length_incCfgWordAux M wTgt).trans hwTgt
        have hnatNext : cfgWordToNat M wNext = cfgWordToNat M wTgt + 1 := by
          rw [cfgWordToNat_incCfgWordAux]; simp only [hlt_next, ↓reduceIte]
        rcases ih wNext hwNext r4 s3 u2 v2 w2 (by omega) (hr4_eq.trans hfound) hvalT hS3 hsrc3
            htgt3 with ⟨r', st', _, heRest, hres', hsp'⟩
        have hiff : (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
              cfgWordToNat M wNext ≤ z.val ∧ IsAcceptCfgIdx M input s z ∧
                D.SavitchReach d startF z) ↔
            (∃ z : Fin ((cfgBase M) ^ (2 * s + 1)),
              cfgWordToNat M wTgt ≤ z.val ∧ IsAcceptCfgIdx M input s z ∧
                D.SavitchReach d startF z) := by
          constructor
          · rintro ⟨z, hzle, hza, hzr⟩; exact ⟨z, by omega, hza, hzr⟩
          · rintro ⟨z, hzle, hza, hzr⟩
            by_cases hzeq : z.val = cfgWordToNat M wTgt
            · exact (hmiss ((Fin.ext (hzeq.trans htgtF_val.symm) : z = tgtF) ▸ ⟨hza, hzr⟩)).elim
            · exact ⟨z, by omega, hza, hzr⟩
        exact ⟨r', st', _,
          by
            unfold savitchOuterLoop at heRest ⊢
            exact RegProg.Exec.while_true
              (cond := fun (r' : CfgReg M) _ _ ↦ r'.in1Valid && !r'.inEq)
              hS.usesSpace hcond0 heBody heRest,
          by rw [hres']; exact decide_eq_decide.mpr hiff, hsp'⟩

private noncomputable def savitchFullProg {M : SpaceTM Bool} {kS : ℕ}
    (M_S : MultiTapeTM kS Bool SimSym) :
    RegProg (CfgReg M × M_S.Q) (kS + 2 + 9) Bool (CfgSym M) :=
  .seq (setupSpaceAndLen (M := M) 9 M_S) (liftCfgReg (Q := M_S.Q) (savitchOuterProg kS))

/-- Genuine Turing-machine-level Savitch's theorem (`NSPACE(S) ⊆ DSPACE(S^2)`): for every
space-constructible bound `S : ℕ → ℕ` with `Nat.clog 2 (n + 2) ≤ S n`, every language
`L : Set (List Bool)` in `Computability.InNSPACE id S L` belongs to
`Computability.InWorkDSPACE id (fun n ↦ S n ^ 2) L`. -/
theorem savitch_nspace_quadratic_dspace {S : ℕ → ℕ} {L : Set (List Bool)}
    (hL : InNSPACE id S L) (hS_const : IsSpaceConstructible S)
    (hlog : ∀ n : ℕ, Nat.clog 2 (n + 2) ≤ S n) :
    InWorkDSPACE id (fun n ↦ S n ^ 2) L := by
  classical
  rcases inNSPACE_iff.mp hL with ⟨M, hM⟩
  rcases hS_const with ⟨hSpos, kS, hkS, C_S, M_S, hdetS, hMS⟩
  let prog := savitchFullProg (M := M) M_S
  let M_sav : MultiTapeTM (kS + 2 + 9) Bool (CfgSym M) :=
    prog.toMultiTapeTM (CfgReg.init M, M_S.q₀) (fun rq _ _ ↦ rq.1.inEq)
  have hdet_sav : M_sav.IsDeterministic := RegProg.isDeterministic_toMultiTapeTM _ _ _
  let C : ℕ := C_S + 12 * cfgDepthConst M + 12
  rcases exists_nondet_spaceTM_compress M_sav C 4 with ⟨M', hdet_imp, hfwd, _⟩
  have hdet' : M'.IsDeterministic := hdet_imp hdet_sav
  refine inWorkDSPACE_iff.mpr ⟨M', hdet', fun input ↦ ?_⟩
  let s := S input.length
  let d := cfgDepthConst M * s
  let bound := C * s ^ 2 + 4
  have hs1 : 1 ≤ s := hSpos input.length
  have hlogx : Nat.clog 2 (input.length + 2) ≤ s := hlog input.length
  have hb_setup : (C_S + 8) * s + 4 ≤ bound := by
    have hs_le : s ≤ s ^ 2 := by nlinarith
    dsimp only [bound, C]; nlinarith
  have hbL : 2 * s + 2 ≤ bound := by
    have hs_le : s ≤ s ^ 2 := by nlinarith
    dsimp only [bound, C]; nlinarith
  have hbD : d ≤ bound := by
    have hs_le : s ≤ s ^ 2 := by nlinarith
    dsimp only [bound, C, d]; nlinarith
  have hbStk : 3 * d * (2 * s + 2) ≤ bound := by
    have : 2 * s + 2 ≤ 4 * s := by omega
    have hmul : 3 * d * (2 * s + 2) ≤ 3 * d * (4 * s) := Nat.mul_le_mul_left _ this
    have h12 : 3 * d * (4 * s) = 12 * cfgDepthConst M * s ^ 2 := by dsimp only [d]; ring
    dsimp only [bound, C]; nlinarith
  rcases hMS input with ⟨c_end, hreach, hacc, hp0, hw0⟩
  rcases exec_setupSpaceAndLen (M := M) hkS 9 C_S S M_S hdetS hs1 hlogx hreach hacc hp0 hw0 with
    ⟨r1, s1, _, he1, hin1, hs1B, hn1B, hbl1, hsp1⟩
  have he1' := he1.mono hb_setup
  have hsp1' : s1.UsesSpace bound := fun i ↦
    ⟨(hsp1 i).1.trans (Int.ofNat_le.mpr hb_setup),
     fun j hj ↦ (hsp1 i).2 j (lt_of_le_of_lt (Int.ofNat_le.mpr hb_setup) hj)⟩
  rcases exec_savitchInitProg (M := M) hkS hs1 hbL hbD hsp1' hin1 hs1B hn1B hbl1 (r := r1) with
    ⟨r2, s2, _, he2, hS2, hsrc2, htgt2⟩
  have he3 := exec_regOnly (fun r' : CfgReg M ↦ { r' with inEq := false, in1Valid := true })
    hS2.usesSpace (r := r2)
  let r3 : CfgReg M := { r2 with inEq := false, in1Valid := true }
  let w0 : List (CfgCell M) := List.replicate (2 * s + 1) (cfgZeroCell M)
  have hw0_len : w0.length = 2 * s + 1 := List.length_replicate
  have hwStart_len : (cfgEncode M input s (M.initSpaceCfg input s)).length = 2 * s + 1 :=
    length_cfgEncode M input s _
  rcases exec_savitchOuterLoop hlogx hbL hbStk hbD hwStart_len ((cfgBase M) ^ (2 * s + 1)) w0
      hw0_len r3 s2 w0 w0 w0 (by simp [w0]) rfl rfl hS2 hsrc2 htgt2 with
    ⟨r4, s4, _, he4, hres4, hsp4⟩
  have heFull : prog.Exec input
      ((CfgReg.init M, M_S.q₀), ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
      ((r4, c_end.q), s4) _ bound :=
    he1'.seq (exec_liftCfgReg (he2.seq (he3.seq he4)))
  have hiff_inL : input ∈ L ↔ r4.inEq = true := by
    have hM_iff : input ∈ L ↔ M.AcceptsInSpace s input :=
      ⟨(hM input).1, fun h ↦ (hM input).2 h.accepts⟩
    rw [hM_iff, acceptsInSpace_iff_wordDigraph_reaches M input s hlogx, hres4, decide_eq_true_iff]
    have hcard : Fintype.card (Fin ((cfgBase M) ^ (2 * s + 1))) ≤ 2 ^ d + 1 := by
      rw [Fintype.card_fin]
      exact (card_wordDigraph_le_two_pow M hs1).trans (Nat.le_succ _)
    have hstart_eq :
        cfgWordToFin M (cfgEncode M input s (M.initSpaceCfg input s)) hwStart_len =
          initCfgIdx M input s := (initCfgIdx_eq M input s).symm
    rw [hstart_eq]
    constructor
    · rintro ⟨z, hzacc, hzreach⟩
      exact ⟨z, by simp [w0], hzacc,
        (Digraph.savitchReach_iff_reflTransGen_of_card_le hcard _ _).mpr
          (Digraph.reaches_iff.mp hzreach)⟩
    · rintro ⟨z, _, hzacc, hzreach⟩
      exact ⟨z, hzacc, Digraph.reaches_iff.mpr
        ((Digraph.savitchReach_iff_reflTransGen_of_card_le hcard _ _).mp hzreach)⟩
  by_cases hin : input ∈ L
  · have ht : r4.inEq = true := hiff_inL.mp hin
    have hacc_sav : M_sav.AcceptsInSpace bound input := heFull.acceptsInSpace hsp4 ht
    have hacc' : M'.AcceptsInSpace (s ^ 2) input := (hfwd (s ^ 2) input).1 hacc_sav
    exact ⟨SpaceTM.decidesInSpace_iff.mpr (Or.inl hacc'), ⟨fun _ ↦ hacc', fun _ ↦ hin⟩⟩
  · have hf : r4.inEq = false := Bool.eq_false_iff.mpr fun ht ↦ hin (hiff_inL.mpr ht)
    have hrej_sav : M_sav.RejectsInSpace bound input := heFull.rejectsInSpace hsp4 hf
    have hrej' : M'.RejectsInSpace (s ^ 2) input := (hfwd (s ^ 2) input).2 hrej_sav
    have hnot_acc' : ¬ M'.AcceptsInSpace (s ^ 2) input := fun hacc' ↦
      hdet'.not_acceptsInSpace_and_rejectsInSpace ⟨hacc', hrej'⟩
    exact ⟨SpaceTM.decidesInSpace_iff.mpr (Or.inr hrej'),
      ⟨fun h ↦ (hin h).elim, fun h ↦ (hnot_acc' h).elim⟩⟩

private abbrev headTrueSavSpaceTM : SpaceTM Bool where
  Q := Fin 3; qFin := inferInstance; qDec := inferInstance
  W := Unit; wFin := inferInstance; wDec := inferInstance
  q₀ := 0; accept := {1}; reject := {2}
  disjoint_accept_reject := by rw [Set.disjoint_singleton]; decide
  transSet q a _ :=
    {t | q = 0 ∧ a = some true ∧ t.1 = 1 ∧ t.2.1 = none ∧ t.2.2.1 = .stay ∧ t.2.2.2 = .stay}

private theorem witness_savitchMachine :
    let L : Set (List Bool) := {x | x.head? = some true}
    InWorkDSPACE id (fun n ↦ (n + 2) ^ 2) L ∧
    ∃ M' : SpaceTM Bool, M'.IsDeterministic ∧
      M'.AcceptsInSpace 9 [true] ∧ M'.RejectsInSpace 9 [false] := by
  intro L
  have hL : InNSPACE id (fun n ↦ n + 2) L := by
    refine inNSPACE_iff.mpr ⟨headTrueSavSpaceTM, fun x ↦ ⟨fun hx ↦ ?_, fun hacc ↦ ?_⟩⟩
    · rw [SpaceTM.acceptsInSpace_iff]
      refine ⟨⟨1, 0, Nat.zero_le _, fun _ ↦ none, 0⟩, Relation.ReflTransGen.single ?_, rfl⟩
      rw [SpaceTM.stepWithinSpace_iff, SpaceTM.step_iff]
      have h0 : x[0]? = some true := by simpa [L, List.head?_eq_getElem?] using hx
      refine ⟨SpaceTM.usesSpaceAtMost_initCfg _ _ _,
        SpaceTM.usesSpaceAtMost_iff.mpr ⟨by simp; omega, fun _ _ ↦ rfl⟩,
        by rw [SpaceTM.initCfg_q]; change (0 : Fin 3) ∉ ({1} : Set (Fin 3)); simp,
        by rw [SpaceTM.initCfg_q]; change (0 : Fin 3) ∉ ({2} : Set (Fin 3)); simp,
        none, .stay, .stay,
        ⟨by rw [SpaceTM.initCfg_q], by simpa [SpaceTM.initCfg_inPos] using h0, rfl, rfl, rfl, rfl⟩,
        by rw [SpaceTM.initCfg_inPos, HeadMove.moveNat_stay],
        by rw [SpaceTM.initCfg_workPos, HeadMove.toInt_stay, add_zero],
        by funext z; simp [SpaceTM.initCfg_work, Function.update_eq_self]⟩
    · rcases SpaceTM.accepts_iff.mp hacc with ⟨c, hr, hcacc⟩
      cases Relation.ReflTransGen.cases_head hr with
      | inl heq =>
        have hq : (0 : Fin 3) = 1 := by
          have := (congrArg SpaceTM.Cfg.q heq).trans hcacc
          rwa [SpaceTM.initCfg_q] at this
        exact absurd hq (by decide)
      | inr hstep =>
        rcases hstep with ⟨c1, hs, _⟩
        rcases SpaceTM.step_iff.mp hs with ⟨_, _, _, _, _, htr, _, _, _⟩
        have h0 : x[0]? = some true := by
          simpa [headTrueSavSpaceTM, SpaceTM.initCfg_inPos] using htr.2.1
        simpa [L, List.head?_eq_getElem?] using h0
  have hlog : ∀ n : ℕ, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦ by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    induction n with | zero => decide | succ n ih => rw [pow_succ]; omega
  have hds : InWorkDSPACE id (fun n ↦ (n + 2) ^ 2) L :=
    savitch_nspace_quadratic_dspace hL isSpaceConstructible_succ hlog
  rcases inWorkDSPACE_iff.mp hds with ⟨M', hdet', hM'⟩
  have haccT : M'.AcceptsInSpace 9 [true] := by simpa [L] using (hM' [true]).2.mp (by simp [L])
  have hdecF : M'.DecidesInSpace 9 [false] := by simpa using (hM' [false]).1
  have hnotT : ¬ M'.AcceptsInSpace 9 [false] := fun h ↦ by
    have : ([false] : List Bool) ∈ L := (hM' [false]).2.mpr (by simpa using h)
    simp [L] at this
  have hrejF : M'.RejectsInSpace 9 [false] :=
    (SpaceTM.decidesInSpace_iff.mp hdecF).resolve_left hnotT
  exact ⟨hds, M', hdet', haccT, hrejF⟩

end PaperLib.Computability.SchaeferHolantKernel
