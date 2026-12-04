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
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ImmermanTapePrimitives
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.NondetRegProg
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.NondetSpaceCompression
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.SavitchImmerman
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turing-Machine-Level Immerman–Szelepcsényi Theorem

Formalization under standard Lean axioms of the genuine Turing-machine-level
Immerman–Szelepcsényi Theorem (`immermanSzelepcsenyi_nspace_compl`): for every space-constructible
function `S : ℕ → ℕ` with `Nat.clog 2 (n + 2) ≤ S n`, nondeterministic space `NSPACE(S)` is
closed under complementation (`InNSPACE id S L → InNSPACE id S Lᶜ`).

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.immermanSzelepcsenyi_nspace_compl`:
  `InNSPACE id S L → IsSpaceConstructible S → (∀ n, Nat.clog 2 (n + 2) ≤ S n) →
   InNSPACE id S Lᶜ`.

## References

- N. Immerman, *Nondeterministic space is closed under complementation*, SIAM J. Comput. **17**
  (1988), 935–938, doi:10.1137/0217058.
- R. Szelepcsényi, *The method of forced enumeration for nondeterministic automata*, Acta Inform.
  **26** (1988), 279–284, doi:10.1007/BF00299636.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

section ImmPrimitives

variable {M : SpaceTM Bool} {Q : Type} {k : ℕ}

/-! ### Section 3: Stuttering Walk Verifier (`verifyReachWithin`) -/

private lemma card_reachBall_zero {V : Type*} [Fintype V] (D : Digraph V) (src : V) :
    (reachBall D src 0).card = 1 := by
  classical
  have : reachBall D src 0 = {src} := by ext v; simp [eq_comm]
  simp [this]

private lemma mem_reachBall_succ_iff' {V : Type*} [Fintype V] (D : Digraph V) (src v : V)
    (d : ℕ) : v ∈ reachBall D src (d + 1) ↔ ∃ u ∈ reachBall D src d, u = v ∨ D.Adj u v := by
  simp only [mem_reachBall_iff, Relation.reachesWithin_iff]
  constructor
  · rintro ⟨m, hm, hex⟩; cases m with
    | zero =>
      obtain rfl := (Relation.reachesExact_zero _ _ _).mp hex
      exact ⟨src, ⟨0, Nat.zero_le _, (Relation.reachesExact_zero _ _ _).mpr rfl⟩, Or.inl rfl⟩
    | succ m =>
      rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨u, hu, hadj⟩
      exact ⟨u, ⟨m, Nat.le_of_succ_le_succ hm, hu⟩, Or.inr hadj⟩
  · rintro ⟨u, ⟨m, hm, hu⟩, rfl | hadj⟩
    · exact ⟨m, Nat.le_succ_of_le hm, hu⟩
    · exact ⟨m + 1, Nat.succ_le_succ hm,
        (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨u, hu, hadj⟩⟩

private lemma reachesWithin_step_succ {V : Type*} {D : Digraph V} {d : ℕ} {src u v : V}
    (hu : Relation.ReachesWithin D.Adj d src u) (huv : u = v ∨ D.Adj u v) :
    Relation.ReachesWithin D.Adj (d + 1) src v := by
  rcases Relation.reachesWithin_iff.mp hu with ⟨m, hm, hex⟩
  rcases huv with rfl | hadj
  · exact Relation.reachesWithin_iff.mpr ⟨m, Nat.le_succ_of_le hm, hex⟩
  · exact Relation.reachesWithin_iff.mpr ⟨m + 1, Nat.succ_le_succ hm,
      (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨u, hex, hadj⟩⟩

private noncomputable def verifyReachWithin (Q : Type) (t : Fin 14 → Fin k) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (liftDet Q (copyCfgWord (t 3) (t 11)))
    (.seq (liftDet Q (copyCfgWord (t 4) (t 13)))
      (.seq (liftDet Q (eqCfgWord (t 13) (t 5)))
        (.seq (.whileLoop (fun rq _ _ ↦ !rq.1.1.sim.ok)
            (.seq (guessCfgWord (t 12))
              (.seq (liftDet Q (checkEqOrStepCfgWord (t 1) (t 2) (t 11) (t 12)))
                (.seq (assertFlag fun rq ↦ rq.1.1.sim.ok)
                  (.seq (liftDet Q (copyCfgWord (t 12) (t 11)))
                    (.seq (liftDet Q (incCfgWord (t 13)))
                      (liftDet Q (eqCfgWord (t 13) (t 5)))))))))
          (.seq (liftDet Q (eqCfgWord (t 11) (t 9)))
            (assertFlag fun rq ↦ rq.1.1.sim.ok)))))

private lemma execSpec_verifyReachWithin {fwd : Bool} {t : Fin 14 → Fin k}
    (ht : Function.Injective t) {input : List Bool} {s bound d u : ℕ}
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hb : 2 * s + 2 ≤ bound)
    (hd : d < (cfgBase M) ^ (2 * s + 1)) (hu : u < (cfgBase M) ^ (2 * s + 1))
    (hreach : fwd = true → Relation.ReachesWithin (wordDigraph M input s).Adj d
      (initCfgIdx M input s) ⟨u, hu⟩)
    {r : CfgReg M} {q : Q} {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input}
    (hI : ImmInv t input s bound st)
    (hdT : HasVal st (t 5) (2 * s + 1) d) (huT : HasVal st (t 9) (2 * s + 1) u) :
    ExecSpec fwd (verifyReachWithin (M := M) Q t) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.1.1.2 = q ∧ rs'.1.2 = fl ∧
        Relation.ReachesWithin (wordDigraph M input s).Adj d (initCfgIdx M input s) ⟨u, hu⟩ ∧
        ImmInv t input s bound rs'.2 ∧ PreservesBelow t 11 st rs'.2) := by
  classical
  let wkOpt : Option (BoundedWalk (wordDigraph M input s) d (initCfgIdx M input s) ⟨u, hu⟩) :=
    if h : fwd = true then
      some (Classical.choice ((nonempty_boundedWalk_iff_reachesWithin _ _ _ _).mpr (hreach h)))
    else none
  rcases immCopy ht 3 11 (by decide) (by decide) hb hI (hasVal_src hI.srcW) (r := r) with
    ⟨s1, _, he1, hI1, hcur1, hm1⟩
  refine ExecSpec.seq_det he1 ?_
  rcases immCopy ht 4 13 (by decide) (by decide) hb hI1 (hasVal_zero hI1.zeroW) (r := r) with
    ⟨s2, _, he2, hI2, hk2, hm2⟩
  refine ExecSpec.seq_det he2 ?_
  have hp2 : PreservesBelow t 11 st s2 :=
    (hm1.preservesBelow ht 11 (by decide)).trans (hm2.preservesBelow ht 11 (by decide))
  rcases immEq ht 13 5 (by decide) (by omega) hd hb hI2 hk2 (hp2.hasVal (by decide) hdT)
      (r := r) with ⟨_, he3⟩
  refine ExecSpec.seq_det he3 ?_
  let Inv (m : ℕ) (rs : RegState (ImmReg M Q) k Bool (CfgSym M) input) : Prop :=
    ∃ (hm : m ≤ d) (cur : ℕ) (hcur : cur < (cfgBase M) ^ (2 * s + 1)),
      rs.1.1.2 = q ∧ rs.1.2 = fl ∧ ImmInv t input s bound rs.2 ∧ PreservesBelow t 11 st rs.2 ∧
      HasVal rs.2 (t 11) (2 * s + 1) cur ∧ HasVal rs.2 (t 13) (2 * s + 1) m ∧
      rs.1.1.1.sim.ok = decide (m = d) ∧
      Relation.ReachesWithin (wordDigraph M input s).Adj m (initCfgIdx M input s) ⟨cur, hcur⟩ ∧
      ∀ wk, wkOpt = some wk → cur = (wk.vertex ⟨m, by omega⟩).val
  have hI0 : Inv 0 ((({ r with sim := { r.sim with ok := decide (0 = d) } }, q), fl), s2) :=
    ⟨Nat.zero_le d, (initCfgIdx M input s).val, (initCfgIdx M input s).isLt, rfl, rfl, hI2, hp2,
      hm2.hasVal_ne (ht.ne (by decide)) hcur1, hk2, rfl, Relation.reachesWithin_refl _ 0 _,
      fun wk _ ↦ by simpa using congrArg Fin.val wk.start_eq.symm⟩
  refine (ExecSpec.whileLoop (limit := d) Inv
      (fun _ _ _ ⟨_, _, _, _, _, hIa, _, _, _, _, _, _⟩ ↦ hIa.usesSpace)
      (fun m hm _ ⟨_, _, _, _, _, _, _, _, _, hok, _, _⟩ ↦ by
        simp only [hok]; apply Bool.eq_iff_iff.mpr; simp; omega)
      (fun m hmlt rs ⟨_, cur, hcur, hq, hfl, hIa, hpa, hcurW, hkW, _, hrch, hwk⟩ ↦ by
        rcases rs with ⟨⟨⟨ra, qa⟩, fla⟩, sa⟩
        dsimp only at hq hfl hIa hpa hcurW hkW hrch
        subst qa; subst fla
        let tgt : ℕ :=
          wkOpt.elim 0 fun wk ↦ (wk.vertex ⟨m + 1, Nat.succ_lt_succ hmlt⟩).val
        have htgt : tgt < (cfgBase M) ^ (2 * s + 1) := by
          dsimp only [tgt]
          cases wkOpt with
          | none => exact pow_pos (by have := two_le_cfgBase M; omega) _
          | some wk => exact (wk.vertex ⟨m + 1, Nat.succ_lt_succ hmlt⟩).isLt
        refine (execSpec_guessVal ht 12 (by decide) htgt hb hIa).seq
          fun rs1 ⟨nxt, hnxt, hfeq, hr1, hI1, hnxtW, hm1⟩ ↦ ?_
        rcases rs1 with ⟨rq1, s1⟩; dsimp only at hr1 hI1 hnxtW hm1; subst hr1
        rcases immCheckStep ht 11 12 (by decide) (by decide) (by decide) hcur hnxt hlog hb hI1
            (hm1.hasVal_ne (ht.ne (by decide)) hcurW) hnxtW (r := ra) with
          ⟨r2, s2, _, he2, hok2, hI2, hp2'⟩
        refine ExecSpec.seq_det he2
          (ExecSpec.seq_assertFlag hI2.usesSpace (fun hf ↦ ?_) fun hok_t ↦ ?_)
        · have hwo : ∃ wk, wkOpt = some wk :=
          ⟨Classical.choice ((nonempty_boundedWalk_iff_reachesWithin _ _ _ _).mpr (hreach hf)),
            by dsimp only [wkOpt]; simp [hf]⟩
          rcases hwo with ⟨wk, hwo⟩
          have h1 : (⟨cur, hcur⟩ : Fin _) = wk.vertex ⟨m, by omega⟩ := Fin.ext (hwk wk hwo)
          have h2 : (⟨nxt, hnxt⟩ : Fin _) = wk.vertex ⟨m + 1, by omega⟩ :=
            Fin.ext ((hfeq hf).trans (by simp [tgt, hwo]))
          rw [hok2, decide_eq_true_iff, h1, h2]; exact wk.step_ok ⟨m, hmlt⟩
        · have hst : (⟨cur, hcur⟩ : Fin _) = ⟨nxt, hnxt⟩ ∨
              (wordDigraph M input s).Adj ⟨cur, hcur⟩ ⟨nxt, hnxt⟩ := by
            rw [hok2, decide_eq_true_iff] at hok_t; exact hok_t
          rcases immCopy ht 12 11 (by decide) (by decide) hb hI2 (hp2'.hasVal (by decide) hnxtW)
              (r := r2) with ⟨s4, _, he4, hI4, hcur4, hm4⟩
          refine ExecSpec.seq_det he4 ?_
          have hk4 : HasVal s4 (t 13) (2 * s + 1) m := hm4.hasVal_ne (ht.ne (by decide))
            (hp2'.hasVal (by decide) (hm1.hasVal_ne (ht.ne (by decide)) hkW))
          rcases immInc ht 13 (by decide) (by omega) hb hI4 hk4 (r := r2) with
            ⟨s5, _, he5, hI5, hk5_raw, hm5⟩
          have hm1lt : m + 1 < (cfgBase M) ^ (2 * s + 1) := by omega
          have hk5 : HasVal s5 (t 13) (2 * s + 1) (m + 1) := by
            simp only [hm1lt, ↓reduceIte] at hk5_raw; exact hk5_raw
          have hp5 : PreservesBelow t 11 st s5 :=
            hpa.trans ((hm1.preservesBelow ht 11 (by decide)).trans ((hp2'.mono (by decide)).trans
              ((hm4.preservesBelow ht 11 (by decide)).trans
                (hm5.preservesBelow ht 11 (by decide)))))
          refine ExecSpec.seq_det he5 ?_
          rcases immEq ht 13 5 (by decide) hm1lt hd hb hI5 hk5 (hp5.hasVal (by decide) hdT)
              (r := { r2 with sim := { r2.sim with
                ok := decide (m + 1 < (cfgBase M) ^ (2 * s + 1)) } })
              with ⟨_, he6⟩
          refine ExecSpec.ofDet he6 ⟨by omega, nxt, hnxt, rfl, rfl, hI5, hp5,
            hm5.hasVal_ne (ht.ne (by decide)) hcur4, hk5, rfl, reachesWithin_step_succ hrch hst,
            fun wk hwo ↦ ?_⟩
          have hf : fwd = true := by
            dsimp only [wkOpt] at hwo; split_ifs at hwo with h; exact h
          exact (hfeq hf).trans (by simp [tgt, hwo])) hI0).seq
    fun rs4 ⟨_, cur, hcur, hq4, hfl4, hI4, hp4, hcur4, _, _, hrch4, hwk4⟩ ↦ ?_
  rcases rs4 with ⟨⟨⟨r4, q4⟩, fl4⟩, s4⟩
  dsimp only at hq4 hfl4 hI4 hp4 hcur4 hrch4
  subst q4; subst fl4
  rcases immEq ht 11 9 (by decide) hcur hu hb hI4 hcur4 (hp4.hasVal (by decide) huT)
      (r := r4) with ⟨_, he5⟩
  refine ExecSpec.seq_det he5 (ExecSpec.assertFlag hI4.usesSpace (fun hf ↦ ?_) fun hok ↦ ?_)
  · have hwo : ∃ wk, wkOpt = some wk :=
          ⟨Classical.choice ((nonempty_boundedWalk_iff_reachesWithin _ _ _ _).mpr (hreach hf)),
            by dsimp only [wkOpt]; simp [hf]⟩
    rcases hwo with ⟨wk, hwo⟩
    have hcu : cur = u := (hwk4 wk hwo).trans (congrArg Fin.val wk.end_eq)
    simp [hcu]
  · obtain rfl : cur = u := by simpa [decide_eq_true_iff] using hok
    exact ⟨rfl, rfl, hrch4, hI4, hp4⟩

/-! ### Section 4: Unified Reachable-Vertex Scan (`scanReachableU`) -/

private lemma card_filter_lt_zero {N : ℕ} (S : Finset (Fin N)) :
    (S.filter fun x : Fin N ↦ x.val < 0) = ∅ := by ext x; simp

private lemma filter_lt_succ {N m : ℕ} (hm : m < N) (S : Finset (Fin N)) :
    (S.filter fun x : Fin N ↦ x.val < m + 1) =
      if ⟨m, hm⟩ ∈ S then insert ⟨m, hm⟩ (S.filter fun x : Fin N ↦ x.val < m)
      else S.filter fun x : Fin N ↦ x.val < m := by
  split_ifs with hmem
  · ext x; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hxS, hxlt⟩ ↦ if h : x.val = m then Or.inl (Fin.ext h) else Or.inr ⟨hxS, by omega⟩,
      fun h ↦ by
        rcases h with rfl | ⟨hxS, hxlt⟩
        · exact ⟨hmem, by dsimp; omega⟩
        · exact ⟨hxS, by omega⟩⟩
  · ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxS, hxlt⟩ ↦ ⟨hxS, by
        by_contra hge
        have hxeq : x = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        exact hmem (hxeq ▸ hxS)⟩,
      fun ⟨hxS, hxlt⟩ ↦ ⟨hxS, by omega⟩⟩

private lemma card_le_of_forall_lt {N m : ℕ} {S : Finset (Fin N)} (h : ∀ x ∈ S, x.val < m) :
    S.card ≤ m := by
  have hsub : S.image Fin.val ⊆ Finset.range m := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; exact Finset.mem_range.mpr (h x hx)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc

private noncomputable def scanReachableU (Q : Type) (t : Fin 14 → Fin k)
    (onReach : NRegProg (ImmReg M Q) k Bool (CfgSym M)) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (liftDet Q (copyCfgWord (t 4) (t 9)))
    (.seq (liftDet Q (copyCfgWord (t 4) (t 10)))
      (.seq (setFlags fun _ fl ↦ { fl with firstSeen := true, uDone := false })
        (.seq (.whileLoop (fun rq _ _ ↦ !rq.2.uDone)
            (.seq (.ndBranch
                (.seq (verifyReachWithin Q t)
                  (.seq onReach
                    (.ite (fun rq _ _ ↦ rq.2.firstSeen)
                      (setFlags fun _ fl ↦ { fl with firstSeen := false })
                      (liftDet Q (incCfgWord (t 10))))))
                .skip)
              (.seq (liftDet Q (incCfgWord (t 9)))
                (setFlags fun r fl ↦ { fl with uDone := !r.sim.ok }))))
          (.seq (assertFlag fun rq ↦ !rq.2.firstSeen)
            (.seq (liftDet Q (eqCfgWord (t 10) (t 6)))
              (assertFlag fun rq ↦ rq.1.1.sim.ok))))))

private lemma execSpec_scanReachableU {fwd : Bool} {t : Fin 14 → Fin k}
    (ht : Function.Injective t) {onReach : NRegProg (ImmReg M Q) k Bool (CfgSym M)}
    {input : List Bool} {s bound d : ℕ} (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) (hd : d < (cfgBase M) ^ (2 * s + 1))
    {r : CfgReg M} {q : Q} {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input}
    (hI : ImmInv t input s bound st) (hdT : HasVal st (t 5) (2 * s + 1) d)
    (hcT : HasVal st (t 6) (2 * s + 1)
      ((reachBall (wordDigraph M input s) (initCfgIdx M input s) d).card - 1))
    (P : Finset (Fin ((cfgBase M) ^ (2 * s + 1))) → ImmFlags → Prop)
    (hP0 : P ∅ { fl with firstSeen := true, uDone := false })
    (hP_flags : ∀ S fl₁ fl₂, fl₂.firstHit = fl₁.firstHit → fl₂.hit = fl₁.hit →
      fl₂.vDone = fl₁.vDone → fl₂.dDone = fl₁.dDone → P S fl₁ → P S fl₂)
    (hOn : ∀ (m : ℕ) (hm : m < (cfgBase M) ^ (2 * s + 1))
      (S : Finset (Fin ((cfgBase M) ^ (2 * s + 1)))) (ra : CfgReg M) (fla : ImmFlags)
      (sa : TapeState k Bool (CfgSym M) input),
      ⟨m, hm⟩ ∈ reachBall (wordDigraph M input s) (initCfgIdx M input s) d →
      P S fla → ImmInv t input s bound sa → PreservesBelow t 9 st sa →
      HasVal sa (t 9) (2 * s + 1) m →
      ExecSpec fwd onReach input bound (((ra, q), fla), sa)
        (fun rs' ↦ rs'.1.1.2 = q ∧ rs'.1.2.firstSeen = fla.firstSeen ∧
          rs'.1.2.uDone = fla.uDone ∧ P (insert ⟨m, hm⟩ S) rs'.1.2 ∧
          ImmInv t input s bound rs'.2 ∧ PreservesBelow t 11 sa rs'.2)) :
    ExecSpec fwd (scanReachableU Q t onReach) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.1.1.2 = q ∧ rs'.1.2.firstSeen = false ∧ rs'.1.2.uDone = true ∧
        P (reachBall (wordDigraph M input s) (initCfgIdx M input s) d) rs'.1.2 ∧
        ImmInv t input s bound rs'.2 ∧ PreservesBelow t 9 st rs'.2) := by
  classical
  let D := wordDigraph M input s; let src := initCfgIdx M input s; let R := reachBall D src d
  have hNpos : 0 < (cfgBase M) ^ (2 * s + 1) := by omega
  rcases immCopy ht 4 9 (by decide) (by decide) hb hI (hasVal_zero hI.zeroW) (r := r) with
    ⟨s1, _, he1, hI1, hu1, hm1⟩
  refine ExecSpec.seq_det he1 ?_
  rcases immCopy ht 4 10 (by decide) (by decide) hb hI1 (hasVal_zero hI1.zeroW) (r := r) with
    ⟨s2, _, he2, hI2, hsn2, hm2⟩
  refine ExecSpec.seq_det he2 (ExecSpec.seq_setFlags _ hI2.usesSpace ?_)
  have hp2 : PreservesBelow t 9 st s2 :=
    (hm1.preservesBelow ht 9 (by decide)).trans (hm2.preservesBelow ht 9 (by decide))
  let Inv (m : ℕ) (rs : RegState (ImmReg M Q) k Bool (CfgSym M) input) : Prop :=
    ∃ S : Finset (Fin ((cfgBase M) ^ (2 * s + 1))),
      rs.1.1.2 = q ∧ ImmInv t input s bound rs.2 ∧ PreservesBelow t 9 st rs.2 ∧
      rs.1.2.uDone = decide (m = (cfgBase M) ^ (2 * s + 1)) ∧
      (m < (cfgBase M) ^ (2 * s + 1) → HasVal rs.2 (t 9) (2 * s + 1) m) ∧
      (if fwd then S = R.filter (fun x ↦ x.val < m) else S ⊆ R ∧ ∀ x ∈ S, x.val < m) ∧
      P S rs.1.2 ∧ rs.1.2.firstSeen = decide (S.card = 0) ∧
      HasVal rs.2 (t 10) (2 * s + 1) (S.card - 1)
  have hI0 : Inv 0 (((r, q), { fl with firstSeen := true, uDone := false }), s2) :=
    ⟨∅, rfl, hI2, hp2, by simp [Nat.ne_of_lt hNpos], fun _ ↦ hm2.hasVal_ne (ht.ne (by decide)) hu1,
      by cases fwd <;> simp, hP0, by simp, by simpa using hsn2⟩
  refine (ExecSpec.whileLoop (limit := (cfgBase M) ^ (2 * s + 1)) Inv
      (fun _ _ _ ⟨_, _, hIa, _, _, _, _, _, _, _⟩ ↦ hIa.usesSpace)
      (fun m hm _ ⟨_, _, _, _, hud, _, _, _, _, _⟩ ↦ by
        simp only [hud]; apply Bool.eq_iff_iff.mpr; simp; omega)
      (fun m hmlt rs ⟨S, hq, hIa, hpa, _, hu_a, hS, hPa, hfs, hsn⟩ ↦ by
        rcases rs with ⟨⟨⟨ra, qa⟩, fla⟩, sa⟩
        dsimp only at hq hIa hpa hu_a hPa hfs hsn; subst qa
        have hua := hu_a hmlt
        have hIncSeen : ∀ (r2 : CfgReg M) (fl2 : ImmFlags) (s2 : TapeState k Bool (CfgSym M) input)
            (hSle : S.card ≤ m) (hnm : (⟨m, hmlt⟩ : Fin _) ∉ S),
            ImmInv t input s bound s2 → PreservesBelow t 9 st s2 →
            HasVal s2 (t 9) (2 * s + 1) m → P (insert ⟨m, hmlt⟩ S) fl2 →
            fl2.firstSeen = decide (S.card = 0) → HasVal s2 (t 10) (2 * s + 1) (S.card - 1) →
            ExecSpec fwd (.ite (fun rq _ _ ↦ rq.2.firstSeen)
                (setFlags fun _ fl ↦ { fl with firstSeen := false })
                (liftDet Q (incCfgWord (t 10))))
              input bound (((r2, q), fl2), s2)
              (fun rs' ↦ rs'.1.1.2 = q ∧ ImmInv t input s bound rs'.2 ∧
                PreservesBelow t 9 st rs'.2 ∧
                HasVal rs'.2 (t 9) (2 * s + 1) m ∧ P (insert ⟨m, hmlt⟩ S) rs'.1.2 ∧
                rs'.1.2.firstSeen = decide ((insert ⟨m, hmlt⟩ S).card = 0) ∧
                HasVal rs'.2 (t 10) (2 * s + 1) ((insert ⟨m, hmlt⟩ S).card - 1)) :=
          fun r2 fl2 s2 hSle hnm hI2 hp2 hu2 hP2 hfs2 hsn2 ↦
            ExecSpec.ite hI2.usesSpace
              (fun hft ↦ ExecSpec.setFlags _ hI2.usesSpace <| by
                have hc0 : S.card = 0 := by
                  have : fl2.firstSeen = true := hft; rwa [hfs2, decide_eq_true_iff] at this
                have hci : (insert ⟨m, hmlt⟩ S).card = 1 := by
                  rw [Finset.card_insert_of_notMem hnm, hc0]
                exact ⟨rfl, hI2, hp2, hu2, hP_flags _ fl2 _ rfl rfl rfl rfl hP2, by rw [hci]; rfl,
                  by rw [hci]; simpa [hc0] using hsn2⟩)
              (fun hff ↦ by
                have hc0 : S.card ≠ 0 := by
                  have : fl2.firstSeen = false := hff; rwa [hfs2, decide_eq_false_iff_not] at this
                have hci : (insert ⟨m, hmlt⟩ S).card = S.card + 1 :=
                  Finset.card_insert_of_notMem hnm
                rcases immInc ht 10 (by decide) (by omega) hb hI2 hsn2 (r := r2) with
                  ⟨s3, _, he3, hI3, hsn3_raw, hm3⟩
                have hlt' : S.card - 1 + 1 < (cfgBase M) ^ (2 * s + 1) := by omega
                simp only [hlt', ↓reduceIte] at hsn3_raw
                have heq : S.card - 1 + 1 = (insert ⟨m, hmlt⟩ S).card - 1 := by omega
                rw [heq] at hsn3_raw
                exact ExecSpec.ofDet he3 ⟨rfl, hI3, hp2.trans (hm3.preservesBelow ht 9 (by decide)),
                  hm3.hasVal_ne (ht.ne (by decide)) hu2, hP2, by rw [hff, hci]; rfl, hsn3_raw⟩)
        have hBranch : ExecSpec fwd (.ndBranch (.seq (verifyReachWithin Q t) (.seq onReach
            (.ite (fun rq _ _ ↦ rq.2.firstSeen) (setFlags fun _ fl ↦ { fl with firstSeen := false })
              (liftDet Q (incCfgWord (t 10)))))) .skip) input bound (((ra, q), fla), sa)
            (fun rs' ↦ ∃ S' : Finset (Fin ((cfgBase M) ^ (2 * s + 1))),
              rs'.1.1.2 = q ∧ ImmInv t input s bound rs'.2 ∧ PreservesBelow t 9 st rs'.2 ∧
              HasVal rs'.2 (t 9) (2 * s + 1) m ∧
              (if fwd then S' = R.filter (fun x ↦ x.val < m + 1)
                else S' ⊆ R ∧ ∀ x ∈ S', x.val < m + 1) ∧
              P S' rs'.1.2 ∧ rs'.1.2.firstSeen = decide (S'.card = 0) ∧
              HasVal rs'.2 (t 10) (2 * s + 1) (S'.card - 1)) := by
          cases fwd
          · intro rs' ha; rcases NRegProg.execAny_ndBranch_iff.mp ha with hL | hR
            · rcases NRegProg.execAny_seq_iff.mp hL with ⟨rx1, hx1, hxr1⟩
              rcases NRegProg.execAny_seq_iff.mp hxr1 with ⟨rx2, hx2, hx3⟩
              rcases execSpec_verifyReachWithin (fwd := false) ht hlog hb hd hmlt
                (fun h ↦ by cases h)
                  hIa (hpa.hasVal (by decide) hdT) hua rx1 hx1 with ⟨hq1, hfl1, hrch1, hIb1, hpb1⟩
              rcases rx1 with ⟨⟨⟨r1, q1⟩, fl1⟩, sb1⟩
              dsimp only at hq1 hfl1 hIb1 hpb1 hx2; subst q1; subst fl1
              have hmR : (⟨m, hmlt⟩ : Fin _) ∈ R := (mem_reachBall_iff D src _ d).mpr hrch1
              rcases hOn m hmlt S r1 fla sb1 hmR hPa hIb1 (hpa.trans (hpb1.mono (by decide)))
                  (hpb1.hasVal (by decide) hua) rx2 hx2 with ⟨hq2, hfs2, _, hP2, hIb2, hpb2⟩
              rcases rx2 with ⟨⟨⟨r2, q2⟩, fl2⟩, sb2⟩
              dsimp only at hq2 hfs2 hP2 hIb2 hpb2 hx3; subst q2
              have hnm : (⟨m, hmlt⟩ : Fin _) ∉ S := fun h ↦ Nat.lt_irrefl m (hS.2 _ h)
              rcases hIncSeen r2 fl2 sb2 (card_le_of_forall_lt hS.2) hnm hIb2
                  (hpa.trans ((hpb1.mono (by decide)).trans (hpb2.mono (by decide))))
                  (hpb2.hasVal (by decide) (hpb1.hasVal (by decide) hua)) hP2 (hfs2.trans hfs)
                  (hpb2.hasVal (by decide) (hpb1.hasVal (by decide) hsn)) rs' hx3 with
                ⟨hq3, hI3, hp3, hu3, hP3, hfs3, hsn3⟩
              exact ⟨insert ⟨m, hmlt⟩ S, hq3, hI3, hp3, hu3,
                ⟨Finset.insert_subset hmR hS.1, fun x hx ↦ by
                  rcases Finset.mem_insert.mp hx with rfl | hx'; · simp
                  · exact Nat.lt_succ_of_lt (hS.2 x hx')⟩, hP3, hfs3, hsn3⟩
            · have hsk := NRegProg.execAny_skip_iff.mp hR; subst hsk
              exact ⟨S, rfl, hIa, hpa, hua, ⟨hS.1, fun x hx ↦ Nat.lt_succ_of_lt (hS.2 x hx)⟩,
                hPa, hfs, hsn⟩
          · subst hS; have hRsucc := filter_lt_succ hmlt R
            by_cases hmR : (⟨m, hmlt⟩ : Fin _) ∈ R
            · have hR_eq : (R.filter fun x ↦ x.val < m + 1) =
                  insert ⟨m, hmlt⟩ (R.filter fun x ↦ x.val < m) := by simp [hRsucc, hmR]
              rcases execSpec_verifyReachWithin (fwd := true) ht hlog hb hd hmlt
                  (fun _ ↦ (mem_reachBall_iff D src ⟨m, hmlt⟩ d).mp hmR) hIa
                  (hpa.hasVal (by decide) hdT) hua with ⟨rx1, heb1, hq1, hfl1, _, hIb1, hpb1⟩
              rcases rx1 with ⟨⟨⟨r1, q1⟩, fl1⟩, sb1⟩
              dsimp only at hq1 hfl1 hIb1 hpb1 heb1; subst q1; subst fl1
              rcases hOn m hmlt (R.filter fun x ↦ x.val < m) r1 fla sb1 hmR hPa hIb1
                  (hpa.trans (hpb1.mono (by decide))) (hpb1.hasVal (by decide) hua) with
                ⟨rx2, heb2, hq2, hfs2, _, hP2, hIb2, hpb2⟩
              rcases rx2 with ⟨⟨⟨r2, q2⟩, fl2⟩, sb2⟩
              dsimp only at hq2 hfs2 hP2 hIb2 hpb2 heb2; subst q2
              rcases hIncSeen r2 fl2 sb2
                (card_le_of_forall_lt fun x hx ↦ (Finset.mem_filter.mp hx).2)
                  (by simp) hIb2 (hpa.trans ((hpb1.mono (by decide)).trans (hpb2.mono (by decide))))
                  (hpb2.hasVal (by decide) (hpb1.hasVal (by decide) hua)) hP2 (hfs2.trans hfs)
                  (hpb2.hasVal (by decide) (hpb1.hasVal (by decide) hsn)) with
                ⟨rs', heb3, hq3, hI3, hp3, hu3, hP3, hfs3, hsn3⟩
              exact ⟨rs', NRegProg.ExecBound.ndBranch_left hIa.usesSpace (heb1.seq (heb2.seq heb3)),
                insert ⟨m, hmlt⟩ (R.filter fun x ↦ x.val < m), hq3, hI3, hp3, hu3,
                by simpa using hR_eq.symm, hP3, hfs3, hsn3⟩
            · have hR_eq : (R.filter fun x ↦ x.val < m + 1) = R.filter (fun x ↦ x.val < m) := by
                simp [hRsucc, hmR]
              exact ⟨_, NRegProg.ExecBound.ndBranch_right hIa.usesSpace NRegProg.ExecBound.skip,
                R.filter (fun x ↦ x.val < m), rfl, hIa, hpa, hua, by simpa using hR_eq.symm,
                hPa, hfs, hsn⟩
        refine hBranch.seq fun rs1 ⟨S', hq1, hIb1, hpb1, hub1, hS', hP1, hfs1, hsn1⟩ ↦ ?_
        rcases rs1 with ⟨⟨⟨r1, q1⟩, fl1⟩, sb1⟩
        dsimp only at hq1 hIb1 hpb1 hub1 hP1 hfs1 hsn1; subst hq1
        rcases immInc ht 9 (by decide) hmlt hb hIb1 hub1 (r := r1) with
          ⟨sb2, _, he_inc, hIb2, hu2_raw, hm2⟩
        refine ExecSpec.seq_det he_inc (ExecSpec.setFlags _ hIb2.usesSpace ?_)
        refine ⟨S', rfl, hIb2, hpb1.trans (hm2.preservesBelow ht 9 (by decide)), ?_,
          fun hlt ↦ by simp only [hlt, ↓reduceIte] at hu2_raw; exact hu2_raw, hS',
          hP_flags S' fl1 _ rfl rfl rfl rfl hP1, hfs1, hm2.hasVal_ne (ht.ne (by decide)) hsn1⟩
        change (!decide (m + 1 < (cfgBase M) ^ (2 * s + 1))) =
          decide (m + 1 = (cfgBase M) ^ (2 * s + 1))
        apply Bool.eq_iff_iff.mpr; simp; omega) hI0).seq
    fun rs4 ⟨S, hq4, hI4, hp4, hud4, _, hS4, hP4, hfs4, hsn4⟩ ↦ ?_
  rcases rs4 with ⟨⟨⟨r4, q4⟩, fl4⟩, s4⟩
  dsimp only at hq4 hI4 hp4 hud4 hP4 hfs4 hsn4; subst hq4
  have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨src, (mem_reachBall_iff D src src d).mpr
    (Relation.reachesWithin_refl _ _ _)⟩
  have hR_lt : R.card - 1 < (cfgBase M) ^ (2 * s + 1) := by
    have : R.card ≤ Fintype.card (Fin ((cfgBase M) ^ (2 * s + 1))) := Finset.card_le_univ R
    rw [Fintype.card_fin] at this; omega
  have hRN : (R.filter fun x : Fin ((cfgBase M) ^ (2 * s + 1)) ↦
      x.val < (cfgBase M) ^ (2 * s + 1)) = R := by ext x; simp
  refine ExecSpec.seq_assertFlag hI4.usesSpace (fun hf ↦ ?_) fun hfs_raw ↦ ?_
  · have hSR : S = R := by simp only [hf, ↓reduceIte] at hS4; exact hS4.trans hRN
    rw [hfs4, hSR, decide_eq_false (by omega)]; rfl
  · have hfs_f : fl4.firstSeen = false := by simpa using hfs_raw
    have hS_pos : 0 < S.card := by rw [hfs4, decide_eq_false_iff_not] at hfs_f; omega
    have hS_lt : S.card - 1 < (cfgBase M) ^ (2 * s + 1) := by
      have : S.card ≤ Fintype.card (Fin ((cfgBase M) ^ (2 * s + 1))) := Finset.card_le_univ S
      rw [Fintype.card_fin] at this; omega
    rcases immEq ht 10 6 (by decide) hS_lt hR_lt hb hI4 hsn4 (hp4.hasVal (by decide) hcT)
        (r := r4) with ⟨_, he6⟩
    refine ExecSpec.seq_det he6 (ExecSpec.assertFlag hI4.usesSpace (fun hf ↦ ?_) fun hok7 ↦ ?_)
    · have hSR : S = R := by simp only [hf, ↓reduceIte] at hS4; exact hS4.trans hRN
      simp [hSR]
    · have heq : S.card - 1 = R.card - 1 := by simpa [decide_eq_true_iff] using hok7
      have hSR : S = R := by
        cases fwd
        · exact Finset.eq_of_subset_of_card_le hS4.1 (by omega)
        · exact hS4.trans hRN
      exact ⟨rfl, hfs_f, by simpa using hud4, by change P R fl4; rw [← hSR]; exact hP4, hI4, hp4⟩

private noncomputable def scanUForV (Q : Type) (t : Fin 14 → Fin k) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (setFlags fun _ fl ↦ { fl with hit := false })
    (scanReachableU Q t (.seq (liftDet Q (checkEqOrStepCfgWord (t 1) (t 2) (t 9) (t 8)))
      (setFlags fun r fl ↦ { fl with hit := fl.hit || r.sim.ok })))

private lemma execSpec_scanUForV {fwd : Bool} {t : Fin 14 → Fin k} (ht : Function.Injective t)
    {input : List Bool} {s bound d v : ℕ} (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) (hd : d < (cfgBase M) ^ (2 * s + 1))
    (hv : v < (cfgBase M) ^ (2 * s + 1)) {r : CfgReg M} {q : Q} {fl : ImmFlags}
    {st : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound st)
    (hdT : HasVal st (t 5) (2 * s + 1) d)
    (hcT : HasVal st (t 6) (2 * s + 1)
      ((reachBall (wordDigraph M input s) (initCfgIdx M input s) d).card - 1))
    (hvT : HasVal st (t 8) (2 * s + 1) v) :
    ExecSpec fwd (scanUForV Q t) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.1.1.2 = q ∧ rs'.1.2.firstHit = fl.firstHit ∧ rs'.1.2.vDone = fl.vDone ∧
        rs'.1.2.dDone = fl.dDone ∧
        rs'.1.2.hit = (by classical exact decide (⟨v, hv⟩ ∈
          reachBall (wordDigraph M input s) (initCfgIdx M input s) (d + 1))) ∧
        ImmInv t input s bound rs'.2 ∧ PreservesBelow t 9 st rs'.2) := by
  classical
  let D := wordDigraph M input s; let src := initCfgIdx M input s
  let P (S : Finset (Fin ((cfgBase M) ^ (2 * s + 1)))) (f : ImmFlags) : Prop :=
    f.firstHit = fl.firstHit ∧ f.vDone = fl.vDone ∧ f.dDone = fl.dDone ∧
    f.hit = decide (∃ x ∈ S, x = ⟨v, hv⟩ ∨ D.Adj x ⟨v, hv⟩)
  refine ExecSpec.seq_setFlags _ hI.usesSpace ?_
  have hsc := execSpec_scanReachableU (fwd := fwd) ht hlog hb hd hI hdT hcT
    (r := r) (q := q) (fl := { fl with hit := false }) P ⟨rfl, rfl, rfl, by simp⟩
    (fun _ _ _ h1 h2 h3 h4 ⟨a1, a2, a3, a4⟩ ↦ ⟨h1.trans a1, h3.trans a2, h4.trans a3, h2.trans a4⟩)
    (fun m hm S ra fla sa _ ⟨h1, h2, h3, h4⟩ hIa hpa hua ↦ by
      rcases immCheckStep ht 9 8 (by decide) (by decide) (by decide) hm hv hlog hb hIa hua
          (hpa.hasVal (by decide) hvT) (r := ra) with ⟨r1, sb1, _, heb1, hok1, hIb1, hp1⟩
      refine ExecSpec.seq_det heb1
        (ExecSpec.setFlags (fun r fl ↦ { fl with hit := fl.hit || r.sim.ok })
          hIb1.usesSpace ⟨rfl, rfl, rfl, ⟨h1, h2, h3, ?_⟩, hIb1, hp1.mono (by decide)⟩)
      rw [h4, hok1]; apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_iff, Finset.mem_insert]
      exact ⟨fun h ↦ by rcases h with ⟨x, hx, hxv⟩ | hmv; · exact ⟨x, Or.inr hx, hxv⟩
                        · exact ⟨_, Or.inl rfl, hmv⟩,
        fun ⟨x, hx, hxv⟩ ↦ by rcases hx with rfl | hx; · exact Or.inr hxv
                              · exact Or.inl ⟨x, hx, hxv⟩⟩)
  cases fwd
  · intro rs' ha; rcases hsc rs' ha with ⟨hq, _, _, ⟨h1, h2, h3, h4⟩, hI', hp'⟩
    exact ⟨hq, h1, h2, h3,
      h4.trans (decide_eq_decide.mpr (mem_reachBall_succ_iff' D src ⟨v, hv⟩ d).symm), hI', hp'⟩
  · rcases hsc with ⟨rs', he, hq, _, _, ⟨h1, h2, h3, h4⟩, hI', hp'⟩
    exact ⟨rs', he, hq, h1, h2, h3,
      h4.trans (decide_eq_decide.mpr (mem_reachBall_succ_iff' D src ⟨v, hv⟩ d).symm), hI', hp'⟩

private noncomputable def finalNonAcceptScan (Q : Type) (t : Fin 14 → Fin k) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  scanReachableU Q t (.seq (liftDet Q (isAcceptCfgWord (t 1) (t 9)))
    (assertFlag fun rq ↦ !rq.1.1.sim.ok))

private lemma execSpec_finalNonAcceptScan {fwd : Bool} {t : Fin 14 → Fin k}
    (ht : Function.Injective t) {input : List Bool} {s bound : ℕ}
    (hlog : Nat.clog 2 (input.length + 2) ≤ s) (hb : 2 * s + 2 ≤ bound)
    (hnoacc : fwd = true → ∀ v ∈ reachBall (wordDigraph M input s) (initCfgIdx M input s)
      ((cfgBase M) ^ (2 * s + 1) - 1), ¬ IsAcceptCfgIdx M input s v)
    {r : CfgReg M} {q : Q} {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input}
    (hI : ImmInv t input s bound st)
    (hdT : HasVal st (t 5) (2 * s + 1) ((cfgBase M) ^ (2 * s + 1) - 1))
    (hcT : HasVal st (t 6) (2 * s + 1)
      ((reachBall (wordDigraph M input s) (initCfgIdx M input s)
        ((cfgBase M) ^ (2 * s + 1) - 1)).card - 1)) :
    ExecSpec fwd (finalNonAcceptScan Q t) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.2.UsesSpace bound ∧
        ∀ v ∈ reachBall (wordDigraph M input s) (initCfgIdx M input s)
          ((cfgBase M) ^ (2 * s + 1) - 1), ¬ IsAcceptCfgIdx M input s v) := by
  classical
  have hNpos : 1 ≤ (cfgBase M) ^ (2 * s + 1) :=
    Nat.one_le_pow _ _ (by have := two_le_cfgBase M; omega)
  have hsc := execSpec_scanReachableU (fwd := fwd) ht
    (onReach := .seq (liftDet Q (isAcceptCfgWord (t 1) (t 9))) (assertFlag fun rq ↦ !rq.1.1.sim.ok))
    hlog hb (by omega) hI hdT hcT
    (r := r) (q := q) (fl := fl) (fun S _ ↦ ∀ x ∈ S, ¬ IsAcceptCfgIdx M input s x)
    (fun _ h ↦ by cases h) (fun _ _ _ _ _ _ _ h ↦ h)
    (fun m hm S ra fla sa hmR hno hIa _ hua ↦ by
      rcases immIsAccept ht 9 (by decide) hm hlog hb hIa hua (r := ra) with
        ⟨r1, sb1, _, heb1, hok1, hIb1, hp1⟩
      refine ExecSpec.seq_det heb1 (ExecSpec.assertFlag hIb1.usesSpace
        (fun hf ↦ by rw [hok1]; simp [hnoacc hf ⟨m, hm⟩ hmR])
        (fun hok_f ↦ ⟨rfl, rfl, rfl, fun x hx ↦ ?_, hIb1, hp1.mono (by decide)⟩))
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · have hf : r1.sim.ok = false := by simpa using hok_f
        rw [hok1, decide_eq_false_iff_not] at hf; exact hf
      · exact hno x hx')
  cases fwd
  · intro rs' ha; rcases hsc rs' ha with ⟨_, _, _, hnoAll, hI', _⟩; exact ⟨hI'.usesSpace, hnoAll⟩
  · rcases hsc with ⟨rs', he, _, _, _, hnoAll, hI', _⟩; exact ⟨rs', he, hI'.usesSpace, hnoAll⟩

/-! ### Section 5: Inductive Phase Counting (`onePhase` and `allPhases`) -/

private noncomputable def onePhase (Q : Type) (t : Fin 14 → Fin k) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (liftDet Q (copyCfgWord (t 4) (t 7)))
    (.seq (liftDet Q (copyCfgWord (t 4) (t 8)))
      (.seq (setFlags fun _ fl ↦ { fl with firstHit := true, vDone := false })
        (.seq (.whileLoop (fun rq _ _ ↦ !rq.2.vDone)
            (.seq (scanUForV Q t)
              (.seq (.ite (fun rq _ _ ↦ rq.2.hit)
                  (.ite (fun rq _ _ ↦ rq.2.firstHit)
                    (setFlags fun _ fl ↦ { fl with firstHit := false })
                    (liftDet Q (incCfgWord (t 7))))
                  .skip)
                (.seq (liftDet Q (incCfgWord (t 8)))
                  (setFlags fun r fl ↦ { fl with vDone := !r.sim.ok })))))
          (.seq (assertFlag fun rq ↦ !rq.2.firstHit)
            (liftDet Q (copyCfgWord (t 7) (t 6)))))))

private lemma execSpec_onePhase {fwd : Bool} {t : Fin 14 → Fin k} (ht : Function.Injective t)
    {input : List Bool} {s bound d : ℕ} (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) (hd : d < (cfgBase M) ^ (2 * s + 1)) {r : CfgReg M} {q : Q}
    {fl : ImmFlags} {st : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound st)
    (hdT : HasVal st (t 5) (2 * s + 1) d)
    (hcT : HasVal st (t 6) (2 * s + 1)
      ((reachBall (wordDigraph M input s) (initCfgIdx M input s) d).card - 1)) :
    ExecSpec fwd (onePhase Q t) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.1.1.2 = q ∧ rs'.1.2.dDone = fl.dDone ∧ ImmInv t input s bound rs'.2 ∧
        PreservesBelow t 6 st rs'.2 ∧
        HasVal rs'.2 (t 6) (2 * s + 1)
          ((reachBall (wordDigraph M input s) (initCfgIdx M input s) (d + 1)).card - 1)) := by
  classical
  let D := wordDigraph M input s; let src := initCfgIdx M input s; let R1 := reachBall D src (d + 1)
  have hNpos : 0 < (cfgBase M) ^ (2 * s + 1) := by omega
  let H (m : ℕ) : Finset (Fin ((cfgBase M) ^ (2 * s + 1))) := R1.filter fun x ↦ x.val < m
  rcases immCopy ht 4 7 (by decide) (by decide) hb hI (hasVal_zero hI.zeroW) (r := r) with
    ⟨s1, _, he1, hI1, hcn1, hm1⟩
  refine ExecSpec.seq_det he1 ?_
  rcases immCopy ht 4 8 (by decide) (by decide) hb hI1 (hasVal_zero hI1.zeroW) (r := r) with
    ⟨s2, _, he2, hI2, hv2, hm2⟩
  refine ExecSpec.seq_det he2 (ExecSpec.seq_setFlags _ hI2.usesSpace ?_)
  have hp2 : PreservesBelow t 7 st s2 :=
    (hm1.preservesBelow ht 7 (by decide)).trans (hm2.preservesBelow ht 7 (by decide))
  let Inv (m : ℕ) (rs : RegState (ImmReg M Q) k Bool (CfgSym M) input) : Prop :=
    rs.1.1.2 = q ∧ ImmInv t input s bound rs.2 ∧ PreservesBelow t 7 st rs.2 ∧
    rs.1.2.dDone = fl.dDone ∧ rs.1.2.vDone = decide (m = (cfgBase M) ^ (2 * s + 1)) ∧
    (m < (cfgBase M) ^ (2 * s + 1) → HasVal rs.2 (t 8) (2 * s + 1) m) ∧
    rs.1.2.firstHit = decide ((H m).card = 0) ∧ HasVal rs.2 (t 7) (2 * s + 1) ((H m).card - 1)
  have hI0 : Inv 0 (((r, q), { fl with firstHit := true, vDone := false }), s2) :=
    ⟨rfl, hI2, hp2, rfl, by simp [Nat.ne_of_lt hNpos], fun _ ↦ hv2,
      by simp [H, card_filter_lt_zero],
      by simpa [H, card_filter_lt_zero] using hm2.hasVal_ne (ht.ne (by decide)) hcn1⟩
  refine (ExecSpec.whileLoop (limit := (cfgBase M) ^ (2 * s + 1)) Inv
      (fun _ _ _ ⟨_, hIa, _, _, _, _, _, _⟩ ↦ hIa.usesSpace)
      (fun m hm _ ⟨_, _, _, _, hvd, _, _, _⟩ ↦ by
        simp only [hvd]; apply Bool.eq_iff_iff.mpr; simp; omega)
      (fun m hmlt rs ⟨hq, hIa, hpa, hdd, _, hva, hfh, hcn⟩ ↦ by
        rcases rs with ⟨⟨⟨ra, qa⟩, fla⟩, sa⟩
        dsimp only at hq hIa hpa hdd hva hfh hcn; subst qa
        have hv_m := hva hmlt
        refine (execSpec_scanUForV ht hlog hb hd hmlt hIa (hpa.hasVal (by decide) hdT)
            (hpa.hasVal (by decide) hcT) hv_m).seq
          fun rs1 ⟨hq1, hfh1, _, hdd1, hhit1, hIb1, hpb1⟩ ↦ ?_
        rcases rs1 with ⟨⟨⟨r1, q1⟩, fl1⟩, sb1⟩
        dsimp only at hq1 hfh1 hdd1 hhit1 hIb1 hpb1; subst q1
        have hp_b1 : PreservesBelow t 7 st sb1 := hpa.trans (hpb1.mono (by decide))
        have hcn_b1 := hpb1.hasVal (by decide) hcn
        have hv_b1 := hpb1.hasVal (by decide) hv_m
        have hHsucc := filter_lt_succ hmlt R1
        have hnm : (⟨m, hmlt⟩ : Fin ((cfgBase M) ^ (2 * s + 1))) ∉ H m := by simp [H]
        have hUpd : ExecSpec fwd (.ite (fun rq _ _ ↦ rq.2.hit)
            (.ite (fun rq _ _ ↦ rq.2.firstHit) (setFlags fun _ fl ↦ { fl with firstHit := false })
              (liftDet Q (incCfgWord (t 7)))) .skip) input bound (((r1, q), fl1), sb1)
            (fun rs2 ↦ rs2.1.1.2 = q ∧ ImmInv t input s bound rs2.2 ∧ PreservesBelow t 7 st rs2.2 ∧
              rs2.1.2.dDone = fl.dDone ∧ rs2.1.2.firstHit = decide ((H (m + 1)).card = 0) ∧
              HasVal rs2.2 (t 7) (2 * s + 1) ((H (m + 1)).card - 1) ∧
              HasVal rs2.2 (t 8) (2 * s + 1) m) :=
          ExecSpec.ite hIb1.usesSpace
            (fun hht ↦ ExecSpec.ite hIb1.usesSpace
              (fun hft ↦ ExecSpec.setFlags _ hIb1.usesSpace <| by
                have hmem : (⟨m, hmlt⟩ : Fin _) ∈ R1 := by
                  have : fl1.hit = true := hht; rwa [hhit1, decide_eq_true_iff] at this
                have hc0 : (H m).card = 0 := by
                  have : fl1.firstHit = true := hft; rwa [hfh1, hfh, decide_eq_true_iff] at this
                have hH_eq : H (m + 1) = insert ⟨m, hmlt⟩ (H m) := by simp [H, hHsucc, hmem]
                have hci : (H (m + 1)).card = 1 := by
                  rw [hH_eq, Finset.card_insert_of_notMem hnm, hc0]
                exact ⟨rfl, hIb1, hp_b1, hdd1.trans hdd, by rw [hci]; rfl,
                  by rw [hci]; simpa [hc0] using hcn_b1, hv_b1⟩)
              (fun hff ↦ by
                have hmem : (⟨m, hmlt⟩ : Fin _) ∈ R1 := by
                  have : fl1.hit = true := hht; rwa [hhit1, decide_eq_true_iff] at this
                have hc0 : (H m).card ≠ 0 := by
                  have : fl1.firstHit = false := hff
                  rwa [hfh1, hfh, decide_eq_false_iff_not] at this
                have hH_eq : H (m + 1) = insert ⟨m, hmlt⟩ (H m) := by simp [H, hHsucc, hmem]
                have hci : (H (m + 1)).card = (H m).card + 1 := by
                  rw [hH_eq, Finset.card_insert_of_notMem hnm]
                have hHm_le : (H m).card ≤ m :=
                  card_le_of_forall_lt fun x hx ↦ (Finset.mem_filter.mp hx).2
                rcases immInc ht 7 (by decide) (by omega) hb hIb1 hcn_b1 (r := r1) with
                  ⟨sb2, _, he_inc, hIb2, hcn2_raw, hm2⟩
                have hlt' : (H m).card - 1 + 1 < (cfgBase M) ^ (2 * s + 1) := by omega
                simp only [hlt', ↓reduceIte] at hcn2_raw
                have heq : (H m).card - 1 + 1 = (H (m + 1)).card - 1 := by omega
                rw [heq] at hcn2_raw
                exact ExecSpec.ofDet he_inc ⟨rfl, hIb2,
                  hp_b1.trans (hm2.preservesBelow ht 7 (by decide)), hdd1.trans hdd,
                  by rw [hff, hci]; rfl, hcn2_raw, hm2.hasVal_ne (ht.ne (by decide)) hv_b1⟩))
            (fun hhf ↦ ExecSpec.skip <| by
              have hmem : (⟨m, hmlt⟩ : Fin _) ∉ R1 := by
                have : fl1.hit = false := hhf; rwa [hhit1, decide_eq_false_iff_not] at this
              have hH_eq : H (m + 1) = H m := by simp [H, hHsucc, hmem]
              exact ⟨rfl, hIb1, hp_b1, hdd1.trans hdd, by rw [hH_eq, hfh1]; exact hfh,
                by rw [hH_eq]; exact hcn_b1, hv_b1⟩)
        refine hUpd.seq fun rs2 ⟨hq2, hIb2, hp2', hdd2, hfh2, hcn2', hv2'⟩ ↦ ?_
        rcases rs2 with ⟨⟨⟨r2, q2⟩, fl2⟩, sb2⟩
        dsimp only at hq2 hIb2 hp2' hdd2 hfh2 hcn2' hv2'; subst hq2
        rcases immInc ht 8 (by decide) hmlt hb hIb2 hv2' (r := r2) with
          ⟨sb3, _, he3, hIb3, hv3_raw, hm3⟩
        refine ExecSpec.seq_det he3 (ExecSpec.setFlags _ hIb3.usesSpace ?_)
        refine ⟨rfl, hIb3, hp2'.trans (hm3.preservesBelow ht 7 (by decide)), hdd2, ?_,
          fun hlt ↦ by simp only [hlt, ↓reduceIte] at hv3_raw; exact hv3_raw, hfh2,
          hm3.hasVal_ne (ht.ne (by decide)) hcn2'⟩
        change (!decide (m + 1 < (cfgBase M) ^ (2 * s + 1))) =
          decide (m + 1 = (cfgBase M) ^ (2 * s + 1))
        apply Bool.eq_iff_iff.mpr; simp; omega) hI0).seq
    fun rs4 ⟨hq4, hI4, hp4, hdd4, _, _, hfh4, hcn4⟩ ↦ ?_
  rcases rs4 with ⟨⟨⟨r4, q4⟩, fl4⟩, s4⟩
  dsimp only at hq4 hI4 hp4 hdd4 hfh4 hcn4; subst hq4
  have hHN : H ((cfgBase M) ^ (2 * s + 1)) = R1 := by ext x; simp [H]
  have hR1_pos : 0 < R1.card := Finset.card_pos.mpr ⟨src, (mem_reachBall_iff D src src (d + 1)).mpr
    (Relation.reachesWithin_refl _ _ _)⟩
  refine ExecSpec.seq_assertFlag hI4.usesSpace
    (fun _ ↦ by rw [hfh4, hHN, decide_eq_false (by omega)]; rfl) fun _ ↦ ?_
  rcases immCopy ht 7 6 (by decide) (by decide) hb hI4 (by rwa [hHN] at hcn4) (r := r4) with
    ⟨s6, _, he6, hI6, hc6, hm6⟩
  exact ExecSpec.ofDet he6 ⟨rfl, hdd4, hI6,
    (hp4.mono (by decide)).trans (hm6.preservesBelow ht 6 (by decide)), hc6⟩

private noncomputable def allPhases (Q : Type) (t : Fin 14 → Fin k) :
    NRegProg (ImmReg M Q) k Bool (CfgSym M) :=
  .seq (liftDet Q (copyCfgWord (t 5) (t 11)))
    (.seq (liftDet Q (incCfgWord (t 11)))
      (.seq (setFlags fun r fl ↦ { fl with dDone := !r.sim.ok })
        (.whileLoop (fun rq _ _ ↦ !rq.2.dDone)
          (.seq (onePhase Q t)
            (.seq (liftDet Q (incCfgWord (t 5)))
              (.seq (liftDet Q (copyCfgWord (t 5) (t 11)))
                (.seq (liftDet Q (incCfgWord (t 11)))
                  (setFlags fun r fl ↦ { fl with dDone := !r.sim.ok }))))))))

private lemma execSpec_allPhases {fwd : Bool} {t : Fin 14 → Fin k} (ht : Function.Injective t)
    {input : List Bool} {s bound : ℕ} (hlog : Nat.clog 2 (input.length + 2) ≤ s)
    (hb : 2 * s + 2 ≤ bound) {r : CfgReg M} {q : Q} {fl : ImmFlags}
    {st : TapeState k Bool (CfgSym M) input} (hI : ImmInv t input s bound st)
    (hd0 : HasVal st (t 5) (2 * s + 1) 0) (hc0 : HasVal st (t 6) (2 * s + 1) 0) :
    ExecSpec fwd (allPhases Q t) input bound (((r, q), fl), st)
      (fun rs' ↦ rs'.1.1.2 = q ∧ ImmInv t input s bound rs'.2 ∧
        HasVal rs'.2 (t 5) (2 * s + 1) ((cfgBase M) ^ (2 * s + 1) - 1) ∧
        HasVal rs'.2 (t 6) (2 * s + 1)
          ((reachBall (wordDigraph M input s) (initCfgIdx M input s)
            ((cfgBase M) ^ (2 * s + 1) - 1)).card - 1)) := by
  let D := wordDigraph M input s; let src := initCfgIdx M input s
  have hNpos : 1 ≤ (cfgBase M) ^ (2 * s + 1) :=
    Nat.one_le_pow _ _ (by have := two_le_cfgBase M; omega)
  rcases immCopy ht 5 11 (by decide) (by decide) hb hI hd0 (r := r) with
    ⟨s1, _, he1, hI1, hcur1, hm1⟩
  refine ExecSpec.seq_det he1 ?_
  rcases immInc ht 11 (by decide) (by omega) hb hI1 hcur1 (r := r) with ⟨s2, _, he2, hI2, _, hm2⟩
  refine ExecSpec.seq_det he2 (ExecSpec.seq_setFlags _ hI2.usesSpace ?_)
  have hp2 : PreservesBelow t 7 st s2 :=
    (hm1.preservesBelow ht 7 (by decide)).trans (hm2.preservesBelow ht 7 (by decide))
  let Inv (d : ℕ) (rs : RegState (ImmReg M Q) k Bool (CfgSym M) input) : Prop :=
    rs.1.1.2 = q ∧ ImmInv t input s bound rs.2 ∧
    rs.1.2.dDone = !decide (d + 1 < (cfgBase M) ^ (2 * s + 1)) ∧
    HasVal rs.2 (t 5) (2 * s + 1) d ∧
    HasVal rs.2 (t 6) (2 * s + 1) ((reachBall D src d).card - 1)
  have hI0 : Inv 0 ((({ r with sim := { r.sim with
      ok := decide (0 + 1 < (cfgBase M) ^ (2 * s + 1)) } },
      q), { fl with dDone := !decide (0 + 1 < (cfgBase M) ^ (2 * s + 1)) }), s2) :=
    ⟨rfl, hI2, rfl, hp2.hasVal (by decide) hd0,
      by rw [card_reachBall_zero]; exact hp2.hasVal (by decide) hc0⟩
  have hLoop : ExecSpec fwd
      (.whileLoop (fun rq _ _ ↦ !rq.2.dDone)
        (.seq (onePhase Q t)
          (.seq (liftDet Q (incCfgWord (t 5)))
            (.seq (liftDet Q (copyCfgWord (t 5) (t 11)))
              (.seq (liftDet Q (incCfgWord (t 11)))
                (setFlags fun r fl ↦ { fl with dDone := !r.sim.ok }))))))
      input bound
      ((({ r with sim := { r.sim with ok := decide (0 + 1 < (cfgBase M) ^ (2 * s + 1)) } },
          q), { fl with dDone := !decide (0 + 1 < (cfgBase M) ^ (2 * s + 1)) }), s2)
      (Inv ((cfgBase M) ^ (2 * s + 1) - 1)) :=
    ExecSpec.whileLoop (fwd := fwd) (limit := (cfgBase M) ^ (2 * s + 1) - 1) Inv
      (fun _ _ _ ⟨_, hIa, _, _, _⟩ ↦ hIa.usesSpace)
      (fun d hd _ ⟨_, _, hdd, _, _⟩ ↦ by simp only [hdd]; apply Bool.eq_iff_iff.mpr; simp; omega)
      (fun d hdlt rs ⟨hq, hIa, _, hda, hca⟩ ↦ by
        rcases rs with ⟨⟨⟨ra, qa⟩, fla⟩, sa⟩; dsimp only at hq hIa hda hca; subst hq
        have hd_lt : d < (cfgBase M) ^ (2 * s + 1) := by omega
        have hd1_lt : d + 1 < (cfgBase M) ^ (2 * s + 1) := by omega
        refine (execSpec_onePhase ht hlog hb hd_lt hIa hda hca).seq
          fun rs1 ⟨hq1, _, hI1, hp1, hc1⟩ ↦ ?_
        rcases rs1 with ⟨⟨⟨r1, q1⟩, fl1⟩, sb1⟩; dsimp only at hq1 hI1 hp1 hc1; subst hq1
        rcases immInc ht 5 (by decide) hd_lt hb hI1 (hp1.hasVal (by decide) hda) (r := r1) with
          ⟨sb2, _, he2', hI2', hd2_raw, hm2'⟩
        have hd2' : HasVal sb2 (t 5) (2 * s + 1) (d + 1) := by
          simp only [hd1_lt, ↓reduceIte] at hd2_raw; exact hd2_raw
        refine ExecSpec.seq_det he2' ?_
        rcases immCopy ht 5 11 (by decide) (by decide) hb hI2' hd2'
            (r := { r1 with sim := { r1.sim with
              ok := decide (d + 1 < (cfgBase M) ^ (2 * s + 1)) } })
            with ⟨sb3, _, he3', hI3', hcur3, hm3'⟩
        refine ExecSpec.seq_det he3' ?_
        rcases immInc ht 11 (by decide) hd1_lt hb hI3' hcur3
            (r := { r1 with sim := { r1.sim with
              ok := decide (d + 1 < (cfgBase M) ^ (2 * s + 1)) } })
            with ⟨sb4, _, he4', hI4', _, hm4'⟩
        have hp34 : PreservesBelow t 7 sb2 sb4 :=
          (hm3'.preservesBelow ht 7 (by decide)).trans (hm4'.preservesBelow ht 7 (by decide))
        exact ExecSpec.seq_det he4' (ExecSpec.setFlags _ hI4'.usesSpace ⟨rfl, hI4', rfl,
          hp34.hasVal (by decide) hd2',
          hp34.hasVal (by decide) (hm2'.hasVal_ne (ht.ne (by decide)) hc1)⟩)) hI0
  cases fwd
  · intro rs' ha; rcases hLoop rs' ha with ⟨hq, hIf, _, hdf, hcf⟩; exact ⟨hq, hIf, hdf, hcf⟩
  · rcases hLoop with ⟨rs', he, hq, hIf, _, hdf, hcf⟩; exact ⟨rs', he, hq, hIf, hdf, hcf⟩

end ImmPrimitives

/-! ### Section 6: Machine Assembly, Main Theorem, and Non-Vacuity Witness -/

private def immTapes (kS : ℕ) (hkS : 1 ≤ kS) : Fin 14 → Fin (kS + 2 + 11) := fun i ↦
  match hi : i.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨kS, by omega⟩
  | j + 2 => ⟨kS + 1 + j, by have := i.isLt; omega⟩

private lemma immTapes_injective (kS : ℕ) (hkS : 1 ≤ kS) :
    Function.Injective (immTapes kS hkS) := by
  intro i j h; have hv := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [immTapes] at hv ⊢ <;> omega

private noncomputable def initZeroList {M : SpaceTM Bool} {k : ℕ} (t : Fin 14 → Fin k) :
    List (Fin 14) → RegProg (CfgReg M) k Bool (CfgSym M)
  | [] => .skip
  | j :: js => .seq (initZeroCfgWord (t 0) (t 2) (t j)) (initZeroList t js)

private noncomputable def initImmTapes {M : SpaceTM Bool} {k : ℕ} (t : Fin 14 → Fin k) :
    RegProg (CfgReg M) k Bool (CfgSym M) :=
  .seq (liftSimProg (initSepBin (t 2)))
    (.seq (initStartCfgWord (t 0) (t 2) (t 3))
      (initZeroList t [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]))

private lemma exec_initImmTapes {M : SpaceTM Bool} {kS : ℕ} (hkS : 1 ≤ kS)
    {input : List Bool} {r : CfgReg M}
    {st : TapeState (kS + 2 + 11) Bool (CfgSym M) input} {s bound : ℕ}
    (hs1 : 1 ≤ s) (hb : 2 * s + 2 ≤ bound) (hsp : st.UsesSpace bound) (hin0 : st.inPos = 0)
    (hsB : HasSimBinAt st (immTapes kS hkS 0) (natToBits s))
    (hnB : HasSimBinAt st (immTapes kS hkS 1) (natToBits input.length))
    (hbl : ∀ j : Fin (kS + 2 + 11), kS + 1 ≤ j.1 → st.workPos j = 0 ∧ st.work j = fun _ ↦ none) :
    ∃ (r' : CfgReg M) (st' : TapeState (kS + 2 + 11) Bool (CfgSym M) input) (steps : ℕ),
      (initImmTapes (M := M) (immTapes kS hkS)).Exec input (r, st) (r', st') steps bound ∧
      ImmInv (immTapes kS hkS) input s bound st' ∧
      HasVal st' (immTapes kS hkS 5) (2 * s + 1) 0 ∧
      HasVal st' (immTapes kS hkS 6) (2 * s + 1) 0 := by
  let t := immTapes kS hkS; have ht := immTapes_injective kS hkS
  have hge : ∀ i : Fin 14, 2 ≤ i.val → kS + 1 ≤ (t i).val := fun i hi ↦ by
    fin_cases i <;> simp [t, immTapes] at hi ⊢
  rcases exec_lift_initSepBin (t 2) (by omega) hsp (hbl (t 2) (hge 2 (by decide))).1
      (hbl (t 2) (hge 2 (by decide))).2 (r := r) with ⟨s2, he2, htmp2, hm2, hsp2⟩
  have h2k : ∀ i : Fin 14, i ≠ 2 →
      s2.work (t i) = st.work (t i) ∧ s2.workPos (t i) = st.workPos (t i) :=
    fun i hi ↦ hm2.2 (t i) (ht.ne hi)
  rcases exec_initStartCfgWord (t 0) (t 2) (t 3) (ht.ne (by decide)) (ht.ne (by decide))
      (ht.ne (by decide)) hs1 hb hsp2
      ⟨(h2k 0 (by decide)).2.trans hsB.1, (h2k 0 (by decide)).1.trans hsB.2⟩ htmp2
      ((h2k 3 (by decide)).2.trans (hbl (t 3) (hge 3 (by decide))).1)
      ((h2k 3 (by decide)).1.trans (hbl (t 3) (hge 3 (by decide))).2) (r := r) with
    ⟨r3, s3, _, he3, hsrc3, hsB3, htmp3, hm3, hsp3⟩
  have hbl3 : ∀ i : Fin 14, 4 ≤ i.val → s3.workPos (t i) = 0 ∧ s3.work (t i) = fun _ ↦ none :=
    fun i hi ↦ by
      have h3i := hm3.2 (t i) (ht.ne (by intro h; subst h; omega))
        (ht.ne (by intro h; subst h; omega))
      have h2i := h2k i (by intro h; subst h; omega)
      exact ⟨h3i.2.trans (h2i.2.trans (hbl (t i) (hge i (by omega))).1),
             h3i.1.trans (h2i.1.trans (hbl (t i) (hge i (by omega))).2)⟩
  have hn3 : HasSimBinAt s3 (t 1) (natToBits input.length) := by
    have h31 := hm3.2 (t 1) (ht.ne (by decide)) (ht.ne (by decide))
    exact ⟨h31.2.trans ((h2k 1 (by decide)).2.trans hnB.1),
           h31.1.trans ((h2k 1 (by decide)).1.trans hnB.2)⟩
  have hlist : ∀ (js : List (Fin 14)) (hnd : js.Nodup) (hge4 : ∀ j ∈ js, 4 ≤ j.val)
      (ra : CfgReg M) (sa : TapeState (kS + 2 + 11) Bool (CfgSym M) input),
      sa.UsesSpace bound → sa.inPos = 0 → HasSimBinAt sa (t 0) (natToBits s) →
      HasSimBinAt sa (t 1) (natToBits input.length) → HasSimBinAt sa (t 2) [] →
      HasCfgWordAt sa (t 3) (cfgEncode M input s (M.initSpaceCfg input s)) →
      (∀ j ∈ js, sa.workPos (t j) = 0 ∧ sa.work (t j) = fun _ ↦ none) →
      ∃ rb sb steps, (initZeroList (M := M) t js).Exec input (ra, sa) (rb, sb) steps bound ∧
        sb.UsesSpace bound ∧ sb.inPos = 0 ∧ HasSimBinAt sb (t 0) (natToBits s) ∧
        HasSimBinAt sb (t 1) (natToBits input.length) ∧ HasSimBinAt sb (t 2) [] ∧
        HasCfgWordAt sb (t 3) (cfgEncode M input s (M.initSpaceCfg input s)) ∧
        (∀ j ∈ js, HasCfgWordAt sb (t j) (List.replicate (2 * s + 1) (cfgZeroCell M))) ∧
        (∀ i : Fin 14, i ≠ 2 → i ∉ js →
          sb.work (t i) = sa.work (t i) ∧ sb.workPos (t i) = sa.workPos (t i)) := by
    intro js; induction js with
    | nil =>
      intro _ _ ra sa hspa hina hsA hnA htmpA hsrcA _
      exact ⟨ra, sa, 0, RegProg.Exec.skip, hspa, hina, hsA, hnA, htmpA, hsrcA,
        (fun _ h ↦ by cases h), fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    | cons j js ih =>
      intro hnd hge4 ra sa hspa hina hsA hnA htmpA hsrcA hrem
      rcases List.nodup_cons.mp hnd with ⟨hj_not, hnd_js⟩
      have hj4 : 4 ≤ j.val := hge4 j List.mem_cons_self
      rcases exec_initZeroCfgWord (t 0) (t 2) (t j) (ht.ne (by decide))
          (ht.ne (by intro h; subst h; omega)) (ht.ne (by intro h; subst h; omega))
          hs1 hb hspa hsA htmpA (hrem j List.mem_cons_self).1 (hrem j List.mem_cons_self).2
          (r := ra) with ⟨r1, s1, _, he1, hzj, hsB1, htmp1, hm1, hsp1⟩
      have h1_1 := hm1.2 (t 1) (ht.ne (by decide)) (ht.ne (by intro h; subst h; omega))
      have h1_3 := hm1.2 (t 3) (ht.ne (by decide)) (ht.ne (by intro h; subst h; omega))
      rcases ih hnd_js (fun x hx ↦ hge4 x (List.mem_cons_of_mem j hx)) r1 s1 hsp1
          (hm1.1.trans hina) hsB1 ⟨h1_1.2.trans hnA.1, h1_1.1.trans hnA.2⟩ htmp1
          ⟨h1_3.2.trans hsrcA.1, h1_3.1.trans hsrcA.2⟩ (fun x hx ↦ by
            have hne : x ≠ j := fun h ↦ hj_not (h ▸ hx)
            have hx4 : 4 ≤ x.val := hge4 x (List.mem_cons_of_mem j hx)
            have h1x := hm1.2 (t x) (ht.ne (by intro h; subst h; omega)) (ht.ne hne)
            exact ⟨h1x.2.trans (hrem x (List.mem_cons_of_mem j hx)).1,
                   h1x.1.trans (hrem x (List.mem_cons_of_mem j hx)).2⟩) with
        ⟨rb, sb, _, heb, hspb, hinb, hsBb, hnBb, htmpb, hsrcb, hdoneb, hothb⟩
      refine ⟨rb, sb, _, he1.seq heb, hspb, hinb, hsBb, hnBb, htmpb, hsrcb, fun x hx ↦ ?_,
        fun i hi2 hi_not ↦ ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · have hj_keep := hothb x (by intro h; subst h; omega) hj_not
          exact ⟨hj_keep.2.trans hzj.1, hj_keep.1.trans hzj.2⟩
        · exact hdoneb x hx'
      · have hij : i ≠ j := fun h ↦ hi_not (h ▸ List.mem_cons_self)
        have hi_js : i ∉ js := fun h ↦ hi_not (List.mem_cons_of_mem j h)
        have h1i := hm1.2 (t i) (ht.ne hi2) (ht.ne hij)
        have hbi := hothb i hi2 hi_js
        exact ⟨hbi.1.trans h1i.1, hbi.2.trans h1i.2⟩
  let allJs : List (Fin 14) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  rcases hlist allJs (by decide) (by decide) r3 s3 hsp3 (hm3.1.trans (hm2.1.trans hin0))
      hsB3 hn3 htmp3 hsrc3 (fun j hj ↦ hbl3 j (by fin_cases j <;> simp [allJs] at hj ⊢)) with
    ⟨rf, sf, _, hef, hspf, hinf, hsBf, hnBf, htmpf, hsrcf, hdonef, _⟩
  exact ⟨rf, sf, _, he2.seq (he3.seq hef),
    ⟨hspf, hinf, hsBf, hnBf, htmpf, hsrcf, hdonef 4 (by decide), fun i hi ↦
      ⟨List.replicate (2 * s + 1) (cfgZeroCell M), List.length_replicate,
        hdonef i (by fin_cases i <;> simp [allJs] at hi ⊢)⟩⟩,
    hasVal_zero (hdonef 5 (by decide)), hasVal_zero (hdonef 6 (by decide))⟩

private noncomputable def immermanProg {M : SpaceTM Bool} {kS : ℕ} (hkS : 1 ≤ kS)
    (M_S : MultiTapeTM kS Bool SimSym) :
    NRegProg (ImmReg M M_S.Q) (kS + 2 + 11) Bool (CfgSym M) :=
  let t := immTapes kS hkS
  .seq (liftRegLeft (σ₂ := ImmFlags) (setupSpaceAndLen (M := M) 11 M_S)).toNRegProg
    (.seq (liftDet M_S.Q (initImmTapes t))
      (.seq (allPhases M_S.Q t) (finalNonAcceptScan M_S.Q t)))

/-- **Turing-Machine-Level Immerman–Szelepcsényi Theorem**: for every space-constructible
function `S : ℕ → ℕ` with `Nat.clog 2 (n + 2) ≤ S n`, nondeterministic space `NSPACE(S)` is
closed under complementation. -/
theorem immermanSzelepcsenyi_nspace_compl {S : ℕ → ℕ} {L : Set (List Bool)}
    (hL : InNSPACE id S L) (hS_const : IsSpaceConstructible S)
    (hlog : ∀ n : ℕ, Nat.clog 2 (n + 2) ≤ S n) :
    InNSPACE id S Lᶜ := by
  classical
  rcases inNSPACE_iff.mp hL with ⟨M, hM⟩
  rcases hS_const with ⟨hSpos, kS, hkS, C_S, M_S, hdetS, hMS⟩
  have ht := immTapes_injective kS hkS
  let prog := immermanProg (M := M) hkS M_S
  let M_imm : MultiTapeTM (kS + 2 + 11) Bool (CfgSym M) :=
    prog.toMultiTapeTM ((CfgReg.init M, M_S.q₀), ImmFlags.init) (fun _ _ _ ↦ true)
  rcases exists_nondet_spaceTM_compress M_imm (C_S + 8) 4 with ⟨M', _, hfwd, hbwd⟩
  refine inNSPACE_iff.mpr ⟨M', fun input ↦ ⟨fun hnotL ↦ ?_, fun haccM' ↦ ?_⟩⟩
  · let s := S input.length; let bound := (C_S + 8) * s + 4
    have hs1 : 1 ≤ s := hSpos input.length
    have hlogx : Nat.clog 2 (input.length + 2) ≤ s := hlog input.length
    have hb : 2 * s + 2 ≤ bound := by dsimp only [bound]; nlinarith
    rcases hMS input with ⟨c_end, hreach, hacc, hp0, hw0⟩
    rcases exec_setupSpaceAndLen (M := M) hkS 11 C_S S M_S hdetS hs1 hlogx hreach hacc hp0 hw0 with
      ⟨r1, s1, _, he1, hin1, hs1B, hn1B, hbl1, hsp1⟩
    rcases exec_initImmTapes (M := M) hkS hs1 hb hsp1 hin1 hs1B hn1B hbl1 (r := r1) with
      ⟨r2, s2, _, he2, hI2, hd2, hc2⟩
    rcases execSpec_allPhases (fwd := true) ht hlogx hb hI2 hd2 hc2 (r := r2) (q := c_end.q)
        (fl := ImmFlags.init) with ⟨rs3, he3, hq3, hI3, hd3, hc3⟩
    rcases rs3 with ⟨⟨⟨r3, q3⟩, fl3⟩, s3⟩; dsimp only at hq3 hI3 hd3 hc3 he3; subst hq3
    have hnoaccM : ¬ M.AcceptsInSpace s input := fun haccIn ↦ by
      rcases SpaceTM.acceptsInSpace_iff.mp haccIn with ⟨c, hr, ha⟩
      exact hnotL ((hM input).2 (SpaceTM.accepts_iff.mpr ⟨c, Relation.ReflTransGen.lift id
        (fun _ _ h ↦ (SpaceTM.stepWithinSpace_iff.mp h).2.2) _ _ hr, ha⟩))
    have hnoaccV : ∀ v ∈ reachBall (wordDigraph M input s) (initCfgIdx M input s)
        ((cfgBase M) ^ (2 * s + 1) - 1), ¬ IsAcceptCfgIdx M input s v := fun v hv haccv ↦
      hnoaccM ((acceptsInSpace_iff_wordDigraph_reaches M input s hlogx).mpr ⟨v, haccv,
        Digraph.reaches_iff.mpr ((mem_reachBall_iff _ _ _ _).mp hv).reflTransGen⟩)
    rcases execSpec_finalNonAcceptScan (fwd := true) ht hlogx hb (fun _ ↦ hnoaccV) hI3 hd3 hc3
        (r := r3) (q := c_end.q) (fl := fl3) with ⟨rs4, he4, hsp4, _⟩
    have hfull : prog.ExecBound input
        (((CfgReg.init M, M_S.q₀), ImmFlags.init), ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
        rs4 bound :=
      (NRegProg.ExecBound.ofDet (exec_liftRegLeft he1)).seq
        ((execBound_liftDet he2).seq (he3.seq he4))
    exact (hfwd s input).1 (hfull.acceptsInSpace hsp4 rfl)
  · intro hinL
    let s := S input.length; let bound := (C_S + 8) * s + 4
    have hs1 : 1 ≤ s := hSpos input.length
    have hlogx : Nat.clog 2 (input.length + 2) ≤ s := hlog input.length
    have hb : 2 * s + 2 ≤ bound := by dsimp only [bound]; nlinarith
    rcases NRegProg.accepts_imp_execAny ((hbwd input).1 haccM') with ⟨rqFin, sFin, hrun, _⟩
    rcases NRegProg.execAny_seq_iff.mp hrun with ⟨rs1, ha1, hrest1⟩
    rcases NRegProg.execAny_seq_iff.mp hrest1 with ⟨rs2, ha2, hrest2⟩
    rcases NRegProg.execAny_seq_iff.mp hrest2 with ⟨rs3, ha3, ha4⟩
    rcases hMS input with ⟨c_end, hreach, hacc, hp0, hw0⟩
    rcases exec_setupSpaceAndLen (M := M) hkS 11 C_S S M_S hdetS hs1 hlogx hreach hacc hp0 hw0 with
      ⟨r1, s1, _, he1, hin1, hs1B, hn1B, hbl1, hsp1⟩
    have hrs1 := NRegProg.execAny_ofDet_unique (exec_liftRegLeft he1) ha1; subst hrs1
    rcases exec_initImmTapes (M := M) hkS hs1 hb hsp1 hin1 hs1B hn1B hbl1 (r := r1) with
      ⟨r2, s2, _, he2, hI2, hd2, hc2⟩
    have hrs2 := execAny_liftDet_unique he2 ha2; subst hrs2
    rcases execSpec_allPhases (fwd := false) ht hlogx hb hI2 hd2 hc2 (r := r2) (q := c_end.q)
        (fl := ImmFlags.init) rs3 ha3 with ⟨hq3, hI3, hd3, hc3⟩
    rcases rs3 with ⟨⟨⟨r3, q3⟩, fl3⟩, s3⟩; dsimp only at hq3 hI3 hd3 hc3 ha4; subst hq3
    rcases execSpec_finalNonAcceptScan (fwd := false) ht hlogx hb (fun h ↦ by cases h) hI3 hd3 hc3
        (r := r3) (q := c_end.q) (fl := fl3) _ ha4 with ⟨_, hnoaccV⟩
    rcases (acceptsInSpace_iff_wordDigraph_reaches M input s hlogx).mp ((hM input).1 hinL) with
      ⟨v, haccv, hrch⟩
    have hv_mem : v ∈ reachBall (wordDigraph M input s) (initCfgIdx M input s)
        ((cfgBase M) ^ (2 * s + 1) - 1) := by
      rw [mem_reachBall_iff]
      have hrew := (Relation.reachesWithin_card_sub_one_iff_reflTransGen
        (V := Fin ((cfgBase M) ^ (2 * s + 1))) (R := (wordDigraph M input s).Adj)
        (initCfgIdx M input s) v).mpr (Digraph.reaches_iff.mp hrch)
      simpa [Fintype.card_fin] using hrew
    exact hnoaccV v hv_mem haccv

private abbrev headTrueSpaceTM : SpaceTM Bool where
  Q := Fin 3; qFin := inferInstance; qDec := inferInstance
  W := Unit; wFin := inferInstance; wDec := inferInstance
  q₀ := 0; accept := {1}; reject := {2}
  disjoint_accept_reject := by rw [Set.disjoint_singleton]; decide
  transSet q a _ :=
    {t | q = 0 ∧ a = some true ∧ t.1 = 1 ∧ t.2.1 = none ∧ t.2.2.1 = .stay ∧ t.2.2.2 = .stay}

private theorem witness_immermanMachine :
    let L : Set (List Bool) := {x | x.head? = some true}
    InNSPACE id (fun n ↦ n + 2) Lᶜ ∧
    ∃ M' : SpaceTM Bool,
      M'.AcceptsInSpace 3 [false] ∧ M'.Accepts [false] ∧ ¬ M'.Accepts [true] := by
  intro L
  have hL : InNSPACE id (fun n ↦ n + 2) L := by
    refine inNSPACE_iff.mpr ⟨headTrueSpaceTM, fun x ↦ ⟨fun hx ↦ ?_, fun hacc ↦ ?_⟩⟩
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
          simpa [headTrueSpaceTM, SpaceTM.initCfg_inPos] using htr.2.1
        simpa [L, List.head?_eq_getElem?] using h0
  have hlog : ∀ n : ℕ, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦ by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    induction n with | zero => decide | succ n ih => rw [pow_succ]; omega
  have hcompl : InNSPACE id (fun n ↦ n + 2) Lᶜ :=
    immermanSzelepcsenyi_nspace_compl hL isSpaceConstructible_succ hlog
  rcases inNSPACE_iff.mp hcompl with ⟨M', hM'⟩
  have haccF_sp : M'.AcceptsInSpace 3 [false] := by simpa [L] using (hM' [false]).1 (by simp [L])
  have haccF : M'.Accepts [false] := by
    rcases SpaceTM.acceptsInSpace_iff.mp haccF_sp with ⟨c, hr, ha⟩
    exact SpaceTM.accepts_iff.mpr ⟨c, Relation.ReflTransGen.lift id
      (fun _ _ h ↦ (SpaceTM.stepWithinSpace_iff.mp h).2.2) _ _ hr, ha⟩
  have hnotT : ¬ M'.Accepts [true] := fun h ↦ by
    have : ([true] : List Bool) ∈ Lᶜ := (hM' [true]).2 h
    simp [L] at this
  exact ⟨inNSPACE_iff.mpr ⟨M', hM'⟩, M', haccF_sp, haccF, hnotT⟩

end PaperLib.Computability.SchaeferHolantKernel
