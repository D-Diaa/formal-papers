module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.SingleTapeReduction
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Single-Tape Binary Normalization of Multi-Tape Turing Machines

Formalization under standard Lean axioms of unary-block alphabet compression from a deterministic
single-work-tape machine into canonical normalized binary `NormTM1` machines with linear space
overhead and quadratic time overhead (`exists_normTM1_sim`).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.NormTM1`: canonical normalized `1`-work-tape
  binary Turing machine with start state `0`, accept state `1`, and reject state `2`.
- `PaperLib.Computability.SchaeferHolantKernel.NormTM1.toTM`: embedding into `MultiTapeTM 1`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exists_normTM1_sim`: linear-space and
  quadratic-time binary normalization of any deterministic `MultiTapeTM`.

## References

- F. C. Hennie and R. E. Stearns, *Two-tape simulation of multitape Turing machines*, J. ACM **13**
  (1966), 533–546, doi:10.1145/321356.321362.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! #### Normalization of Deterministic `MultiTapeTM k Bool Γ` to Single-Tape Binary `NormTM1` -/

/-- Canonical normalized deterministic `1`-work-tape binary Turing machine on `Fin (numStates + 3)`
with start state `0`, unique accept state `1`, and unique reject state `2`. -/
structure NormTM1 : Type where
  /-- Number of auxiliary non-start, non-halting control states. -/
  numStates : ℕ
  /-- Deterministic transition table returning `(nextState, writeBit, inputMove, workMove)`. -/
  δ : Fin (numStates + 3) → Option Bool → Option Bool →
    Fin (numStates + 3) × Option Bool × HeadMove × HeadMove

/-- Embed a normalized single-tape binary machine `N` as a `1`-work-tape `MultiTapeTM`. -/
@[expose] def NormTM1.toTM (N : NormTM1) : MultiTapeTM 1 Bool Bool :=
  MultiTapeTM.ofDet (Fin (N.numStates + 3)) 0 {1} {2}
    (by simp [Fin.ext_iff, Nat.mod_eq_of_lt])
    (fun q a w ↦ let r := N.δ q a (w 0); (r.1, fun _ ↦ r.2.1, r.2.2.1, fun _ ↦ r.2.2.2))

private def detStep {k : ℕ} {αΓ : Type u} {Γ : Type v} {Q : Type} [Fintype Q] [DecidableEq Q]
    (q₀ : Q) (acc rej : Set Q) (hdisj : Disjoint acc rej)
    (δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (input : List αΓ) (c : (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).Cfg input) :
    (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).Cfg input :=
  let r := δ c.q (input[c.inPos]?) (fun i ↦ c.work i (c.workPos i))
  ⟨r.1, r.2.2.1.moveNat c.inPos input.length, HeadMove.moveNat_le c.inPos_le _,
    fun i ↦ Function.update (c.work i) (c.workPos i) (r.2.1 i),
    fun i ↦ c.workPos i + (r.2.2.2 i).toInt⟩

private lemma detStep_reachesExact {k : ℕ} {αΓ : Type u} {Γ : Type v} {Q : Type}
    [Fintype Q] [DecidableEq Q] {q₀ : Q} {acc rej : Set Q} {hdisj : Disjoint acc rej}
    {δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)}
    {input : List αΓ} {S m : ℕ} {c : (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).Cfg input}
    (hnh : ∀ t < m, ((detStep q₀ acc rej hdisj δ input)^[t] c).q ∉ acc ∧
      ((detStep q₀ acc rej hdisj δ input)^[t] c).q ∉ rej)
    (hsp : ∀ t ≤ m, (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).UsesSpaceAtMost S
      ((detStep q₀ acc rej hdisj δ input)^[t] c)) :
    Relation.ReachesExact
      ((MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).StepWithinSpace input S) m c
      ((detStep q₀ acc rej hdisj δ input)^[m] c) := by
  induction m with
  | zero => exact (Relation.reachesExact_zero _ _ _).mpr rfl
  | succ m ih =>
    refine (Relation.reachesExact_succ_right _ _ _ _).mpr
      ⟨_, ih (fun t ht ↦ hnh t (by omega)) (fun t ht ↦ hsp t (by omega)), ?_⟩
    have hn := hnh m (by omega)
    refine ⟨hsp m (by omega), hsp (m + 1) le_rfl, hn.1, hn.2, ?_⟩
    set cm := (detStep q₀ acc rej hdisj δ input)^[m] c
    let r := δ cm.q (input[cm.inPos]?) (fun i ↦ cm.work i (cm.workPos i))
    exact ⟨r.2.1, r.2.2.1, r.2.2.2, by rw [Function.iterate_succ_apply']; rfl,
      by rw [Function.iterate_succ_apply']; rfl, fun _ ↦ by rw [Function.iterate_succ_apply']; rfl,
      fun _ ↦ by rw [Function.iterate_succ_apply']; rfl⟩


private lemma detStep_one {k : ℕ} {αΓ : Type u} {Γ : Type v} {Q : Type}
    [Fintype Q] [DecidableEq Q] {q₀ : Q} {acc rej : Set Q} {hdisj : Disjoint acc rej}
    {δ : Q → Option αΓ → (Fin k → Option Γ) →
      Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)}
    {x : List αΓ} {S : ℕ} {c : (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).Cfg x}
    (hs0 : (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).UsesSpaceAtMost S c)
    (hs1 : (MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).UsesSpaceAtMost S
      (detStep q₀ acc rej hdisj δ x c))
    (ha : c.q ∉ acc) (hr : c.q ∉ rej) :
    Relation.ReachesExact ((MultiTapeTM.ofDet Q q₀ acc rej hdisj δ).StepWithinSpace x S) 1 c
      (detStep q₀ acc rej hdisj δ x c) :=
  (Relation.reachesExact_succ_right _ _ _ _).mpr
    ⟨c, (Relation.reachesExact_zero _ _ _).mpr rfl, hs0, hs1, ha, hr,
      _, _, _, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩


private instance instFintypeHeadMove : Fintype HeadMove :=
  Fintype.ofEquiv (Fin 3) ⟨fun i ↦ match i.val with | 0 => .left | 1 => .stay | _ => .right,
    fun d ↦ match d with
      | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2, by omega⟩,
    fun i ↦ by fin_cases i <;> rfl, fun d ↦ by cases d <;> rfl⟩

private inductive BinQ (Q1 Γ1 : Type) [Fintype Γ1] : Type
  | rd (q : Q1) (idx : Fin (Fintype.card Γ1 + 1)) (acc : Option Γ1)
  | wr (q' : Q1) (w' : Option Γ1) (dW : HeadMove) (idx : Fin (Fintype.card Γ1 + 1))
  | mv (q' : Q1) (dW : HeadMove) (rem : Fin (Fintype.card Γ1 + 1))
  | acc | rej
  deriving DecidableEq

private instance instFintypeBinQ (Q1 Γ1 : Type) [Fintype Q1] [Fintype Γ1] :
    Fintype (BinQ Q1 Γ1) :=
  let B := Fintype.card Γ1 + 1
  Fintype.ofEquiv ((Q1 × Fin B × Option Γ1) ⊕ (Q1 × Option Γ1 × HeadMove × Fin B) ⊕
    (Q1 × HeadMove × Fin B) ⊕ Bool)
    ⟨fun x ↦ match x with
      | Sum.inl (q, i, a) => .rd q i a
      | Sum.inr (Sum.inl (q, w, d, i)) => .wr q w d i
      | Sum.inr (Sum.inr (Sum.inl (q, d, r))) => .mv q d r
      | Sum.inr (Sum.inr (Sum.inr true)) => .acc
      | Sum.inr (Sum.inr (Sum.inr false)) => .rej,
     fun x ↦ match x with
      | .rd q i a => Sum.inl (q, i, a)
      | .wr q w d i => Sum.inr (Sum.inl (q, w, d, i))
      | .mv q d r => Sum.inr (Sum.inr (Sum.inl (q, d, r)))
      | .acc => Sum.inr (Sum.inr (Sum.inr true))
      | .rej => Sum.inr (Sum.inr (Sum.inr false)),
     fun x ↦ by rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | (_ | _) <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

private def blockSym {Γ1 : Type} [Fintype Γ1] (e : Γ1 ≃ Fin (Fintype.card Γ1))
    (s : Option Γ1) (r : Fin (Fintype.card Γ1 + 1)) : Option Bool :=
  match s with
  | none => none
  | some g => if (e g).val = r.val then some true else none

private def binDelta {Q1 Γ1 : Type} [DecidableEq Q1] [Fintype Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove)) :
    BinQ Q1 Γ1 → Option Bool → (Fin 1 → Option Bool) →
      BinQ Q1 Γ1 × (Fin 1 → Option Bool) × HeadMove × (Fin 1 → HeadMove)
  | .rd q idx acc, a, w =>
      let B := Fintype.card Γ1 + 1
      let acc' := match w 0 with
        | some true => if h : idx.val < Fintype.card Γ1 then some (e.symm ⟨idx.val, h⟩) else acc
        | _ => acc
      if h : idx.val + 1 < B then (.rd q ⟨idx.val + 1, h⟩ acc', w, .stay, fun _ ↦ .right)
      else
        let r := δ1 q a (fun _ ↦ acc')
        (.wr r.1 (r.2.1 0) (r.2.2.2 0) ⟨Fintype.card Γ1, by omega⟩, w, r.2.2.1, fun _ ↦ .stay)
  | .wr q' w' dW idx, _, _ =>
      let wc := blockSym e w' idx
      if h : 0 < idx.val then
        (.wr q' w' dW ⟨idx.val - 1, by omega⟩, fun _ ↦ wc, .stay, fun _ ↦ .left)
      else
        let qn :=
          if q' = qAcc then BinQ.acc else if q' = qRej then .rej else .rd q' 0 none
        if dW = .stay then (qn, fun _ ↦ wc, .stay, fun _ ↦ .stay)
        else (.mv q' dW ⟨Fintype.card Γ1, by omega⟩, fun _ ↦ wc, .stay, fun _ ↦ .stay)
  | .mv q' dW rem, _, w =>
      if h : 0 < rem.val then (.mv q' dW ⟨rem.val - 1, by omega⟩, w, .stay, fun _ ↦ dW)
      else
        let qn :=
          if q' = qAcc then BinQ.acc else if q' = qRej then .rej else .rd q' 0 none
        (qn, w, .stay, fun _ ↦ dW)
  | .acc, _, w => (.acc, w, .stay, fun _ ↦ .stay)
  | .rej, _, w => (.rej, w, .stay, fun _ ↦ .stay)

private def binTape {Γ1 : Type} [Fintype Γ1] (e : Γ1 ≃ Fin (Fintype.card Γ1))
    (w : ℤ → Option Γ1) (p : ℤ) : Option Bool :=
  let B : ℤ := (Fintype.card Γ1 + 1 : ℕ)
  blockSym e (w (p / B)) ⟨(p % B).toNat, by
    have hB : (0 : ℤ) < B := by omega
    have h1 := Int.emod_nonneg p (ne_of_gt hB)
    have h2 := Int.emod_lt_of_pos p hB
    omega⟩

private lemma binTape_block {Γ1 : Type} [Fintype Γ1] (e : Γ1 ≃ Fin (Fintype.card Γ1))
    (w : ℤ → Option Γ1) (j : ℤ) (r : Fin (Fintype.card Γ1 + 1)) :
    binTape e w ((Fintype.card Γ1 + 1 : ℕ) * j + r.val) = blockSym e (w j) r := by
  have hB : (0 : ℤ) < ((Fintype.card Γ1 + 1 : ℕ) : ℤ) := by omega
  have hr : (0 : ℤ) ≤ r.val ∧ (r.val : ℤ) < ((Fintype.card Γ1 + 1 : ℕ) : ℤ) :=
    ⟨by omega, Int.ofNat_lt.mpr r.isLt⟩
  have hdiv : (((Fintype.card Γ1 + 1 : ℕ) : ℤ) * j + r.val) /
      ((Fintype.card Γ1 + 1 : ℕ) : ℤ) = j := by
    rw [mul_comm, Int.mul_add_ediv_right _ _ (ne_of_gt hB), Int.ediv_eq_zero_of_lt hr.1 hr.2,
      add_zero]
  have hmod : (((Fintype.card Γ1 + 1 : ℕ) : ℤ) * j + r.val) %
      ((Fintype.card Γ1 + 1 : ℕ) : ℤ) = r.val := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr.1 hr.2]
  simp only [binTape]; congr 1
  · rw [hdiv]
  · exact Fin.ext (by dsimp only; rw [hmod]; omega)

private lemma bin_rd_run {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1] [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} (q : Q1) (inP : ℕ) (w : ℤ → Option Γ1) (j : ℤ)
    (c0 : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hc0 : c0.q = .rd q 0 none ∧ c0.inPos = inP ∧
      c0.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j ∧ c0.work 0 = binTape e w) :
    ∀ (t : ℕ) (ht : t ≤ Fintype.card Γ1),
      let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
        (by simp) (binDelta e qAcc qRej δ1) x
      let ct := step^[t] c0
      ct.q = .rd q ⟨t, by omega⟩
        (match w j with | some g => if (e g).val < t then some g else none | none => none) ∧
      ct.inPos = inP ∧ ct.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + t ∧
      ct.work 0 = binTape e w := by
  intro t ht; induction t with
  | zero =>
    refine ⟨?_, hc0.2.1, ?_, hc0.2.2.2⟩
    · rw [Function.iterate_zero_apply, hc0.1]; cases w j <;> rfl
    · rw [Function.iterate_zero_apply, hc0.2.2.1]; simp
  | succ t ih =>
    rcases ih (by omega) with ⟨hqt, hint, hwpt, hwt⟩
    have hlt : t + 1 < Fintype.card Γ1 + 1 := by omega
    have hcell : ((detStep _ _ _ _ (binDelta e qAcc qRej δ1) x)^[t] c0).work 0
        ((Fintype.card Γ1 + 1 : ℕ) * j + t) = blockSym e (w j) ⟨t, by omega⟩ := by
      rw [hwt]; exact binTape_block e w j ⟨t, by omega⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, hcell, binDelta,
        hlt, ↓reduceDIte]
      congr 1; cases hwj : w j with
      | none => simp [blockSym]
      | some g =>
        simp only [blockSym]
        by_cases heq : (e g).val = t
        · have hlt' : t < Fintype.card Γ1 := by omega
          have h1 : t < t + 1 := Nat.lt_succ_self t
          have hfg : (⟨t, hlt'⟩ : Fin (Fintype.card Γ1)) = e g := Fin.ext heq.symm
          simp only [heq, hlt', ↓reduceDIte, h1, ↓reduceIte, hfg, Equiv.symm_apply_apply]
        · simp [heq, show ((e g).val < t + 1) ↔ ((e g).val < t) by omega]
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, hwpt, binDelta, hlt, ↓reduceDIte, HeadMove.moveNat_stay]; exact hint
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, hwpt, binDelta, hlt, ↓reduceDIte, HeadMove.toInt_right]; omega
    · rw [Function.iterate_succ_apply']; funext p
      simp only [detStep, hqt, hwpt, binDelta, hlt, ↓reduceDIte, Function.update_eq_self]
      exact congrFun hwt p

private lemma bin_wr_run {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1] [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} (q' : Q1) (w' : Option Γ1) (dW : HeadMove) (inP : ℕ)
    (w : ℤ → Option Γ1) (j : ℤ)
    (c0 : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hc0 : c0.q = .wr q' w' dW ⟨Fintype.card Γ1, by omega⟩ ∧ c0.inPos = inP ∧
      c0.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 ∧ c0.work 0 = binTape e w) :
    ∀ (t : ℕ) (ht : t ≤ Fintype.card Γ1),
      let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
        (by simp) (binDelta e qAcc qRej δ1) x
      let ct := step^[t] c0
      ct.q = .wr q' w' dW ⟨Fintype.card Γ1 - t, by omega⟩ ∧ ct.inPos = inP ∧
      ct.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) ∧
      ∀ p : ℤ, ct.work 0 p =
        if (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 then
          binTape e (Function.update w j w') p else binTape e w p := by
  intro t ht; induction t with
  | zero =>
    refine ⟨?_, hc0.2.1, ?_, fun p ↦ ?_⟩
    · rw [Function.iterate_zero_apply, hc0.1]; congr 1
    · rw [Function.iterate_zero_apply, hc0.2.2.1]; simp
    · rw [Function.iterate_zero_apply, hc0.2.2.2]; split_ifs <;> first | omega | rfl
  | succ t ih =>
    rcases ih (by omega) with ⟨hqt, hint, hwpt, hwt⟩
    have hpos : 0 < Fintype.card Γ1 - t := by omega
    have hstep : ((Fintype.card Γ1 - (t + 1) : ℕ) : ℤ) + 1 = (Fintype.card Γ1 - t : ℕ) := by omega
    refine ⟨?_, ?_, ?_, fun p ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, binDelta, hpos,
      ↓reduceDIte]; congr 1
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, binDelta, hpos, ↓reduceDIte, HeadMove.moveNat_stay]; exact hint
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, hwpt, binDelta, hpos, ↓reduceDIte, HeadMove.toInt_left]; omega
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, binDelta, hpos, ↓reduceDIte]
      by_cases hpeq : p = (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ)
      · subst hpeq; simp only [Function.update_self,
          show (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - (t + 1) : ℕ) <
            (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) by omega,
          show (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) ≤
            (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 by omega, and_self, ↓reduceIte]
        rw [binTape_block e (Function.update w j w') j ⟨Fintype.card Γ1 - t, by omega⟩,
          Function.update_self]
      · rw [Function.update_of_ne hpeq, hwt p]
        by_cases h1 : (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1
        · simp only [h1, show (Fintype.card Γ1 + 1 : ℕ) * j +
            (Fintype.card Γ1 - (t + 1) : ℕ) < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 by omega]
        · simp only [h1, show ¬ ((Fintype.card Γ1 + 1 : ℕ) * j +
            (Fintype.card Γ1 - (t + 1) : ℕ) < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1) by omega, ↓reduceIte]

private lemma bin_mv_run {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1] [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} (q' : Q1) (dW : HeadMove) (inP : ℕ) (w : ℤ → Option Γ1) (j : ℤ)
    (c0 : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hc0 : c0.q = .mv q' dW ⟨Fintype.card Γ1, by omega⟩ ∧ c0.inPos = inP ∧
      c0.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j ∧ c0.work 0 = binTape e w) :
    ∀ (t : ℕ) (ht : t ≤ Fintype.card Γ1),
      let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
        (by simp) (binDelta e qAcc qRej δ1) x
      let ct := step^[t] c0
      ct.q = .mv q' dW ⟨Fintype.card Γ1 - t, by omega⟩ ∧ ct.inPos = inP ∧
      ct.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + t * dW.toInt ∧ ct.work 0 = binTape e w := by
  intro t ht; induction t with
  | zero =>
    refine ⟨?_, hc0.2.1, ?_, hc0.2.2.2⟩
    · rw [Function.iterate_zero_apply, hc0.1]; congr 1
    · rw [Function.iterate_zero_apply, hc0.2.2.1]; simp
  | succ t ih =>
    rcases ih (by omega) with ⟨hqt, hint, hwpt, hwt⟩
    have hpos : 0 < Fintype.card Γ1 - t := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, binDelta, hpos,
      ↓reduceDIte]; congr 1
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, binDelta, hpos, ↓reduceDIte, HeadMove.moveNat_stay]; exact hint
    · rw [Function.iterate_succ_apply']
      simp only [detStep, hqt, hwpt, binDelta, hpos, ↓reduceDIte]; push_cast; ring
    · rw [Function.iterate_succ_apply']; funext p
      simp only [detStep, hqt, binDelta, hpos, ↓reduceDIte, Function.update_eq_self]
      exact congrFun hwt p

private lemma bin_usesSpace {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1]
    [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} {S : ℕ} {w : ℤ → Option Γ1} {p : ℤ}
    (hw : ∀ j : ℤ, (S : ℤ) < |j| → w j = none)
    (hp : |p| ≤ (((Fintype.card Γ1 + 1) * (S + 1) : ℕ) : ℤ))
    {c : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x}
    (hwp : c.workPos 0 = p) (hcw : c.work 0 = binTape e w) :
    (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).UsesSpaceAtMost ((Fintype.card Γ1 + 1) * (S + 1)) c := by
  intro i; obtain rfl := Fin.eq_zero i; refine ⟨by rw [hwp]; exact hp, fun q hq ↦ ?_⟩
  rw [hcw]; simp only [binTape]
  have hgt : (S : ℤ) < |q / ((Fintype.card Γ1 + 1 : ℕ) : ℤ)| := by
    let B : ℤ := ((Fintype.card Γ1 + 1 : ℕ) : ℤ)
    have hB : (0 : ℤ) < B := by omega
    have hdiv := Int.mul_ediv_add_emod q B
    have hrem1 := Int.emod_nonneg q (ne_of_gt hB)
    have hrem2 := Int.emod_lt_of_pos q hB
    have hmul : B * ((S : ℤ) + 1) = (((Fintype.card Γ1 + 1) * (S + 1) : ℕ) : ℤ) := by
      dsimp only [B]; push_cast; ring
    rw [lt_abs] at hq ⊢; rcases hq with hq | hq
    · left; nlinarith
    · right; nlinarith
  rw [hw _ hgt]; rfl

private lemma bin_phase_mv {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1]
    [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} {S : ℕ} (q' : Q1) (dW : HeadMove) (inP : ℕ) (w : ℤ → Option Γ1)
    (j j' : ℤ)
    (hj' : j' = j + dW.toInt) (hw : ∀ q : ℤ, (S : ℤ) < |q| → w q = none)
    (hjS : |j| ≤ (S : ℤ)) (hj'S : |j'| ≤ (S : ℤ))
    (bD : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hbD : bD.q = .mv q' dW ⟨Fintype.card Γ1, by omega⟩ ∧ bD.inPos = inP ∧
      bD.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j ∧ bD.work 0 = binTape e w) :
    let B := Fintype.card Γ1 + 1
    let BM := MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)
    ∃ b1 : BM.Cfg x,
      Relation.ReachesExact (BM.StepWithinSpace x (B * (S + 1))) B bD b1 ∧
      b1.q = (if q' = qAcc then BinQ.acc else if q' = qRej then .rej
        else .rd q' 0 none) ∧
      b1.inPos = inP ∧ b1.workPos 0 = (B : ℕ) * j' ∧ b1.work 0 = binTape e w := by
  let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
    (by simp) (binDelta e qAcc qRej δ1) x
  have hmv := bin_mv_run e q01 qAcc qRej δ1 q' dW inP w j bD hbD
  let bE := step^[Fintype.card Γ1] bD
  rcases hmv (Fintype.card Γ1) le_rfl with ⟨hbEq, hbEin, hbEwp, hbEw⟩
  simp only [Nat.sub_self] at hbEq
  let b1 := step bE
  have hd : |(dW).toInt| ≤ 1 := by cases dW <;> simp
  have hcard0 : (0 : ℤ) ≤ Fintype.card Γ1 := Int.natCast_nonneg _
  have hSeg5 : Relation.ReachesExact
      ((MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
        (by simp) (binDelta e qAcc qRej δ1)).StepWithinSpace x ((Fintype.card Γ1 + 1) * (S + 1)))
      (Fintype.card Γ1) bD bE :=
    detStep_reachesExact (S := (Fintype.card Γ1 + 1) * (S + 1)) (m := Fintype.card Γ1) (c := bD)
      (fun t ht ↦ by
        rcases hmv t (by omega) with ⟨hq, _⟩; constructor <;> (rw [hq]; rintro ⟨⟩))
      (fun t ht ↦ by
        rcases hmv t ht with ⟨_, _, hwp, hwt⟩
        have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
        have htLe : (t : ℤ) ≤ Fintype.card Γ1 := Int.ofNat_le.mpr ht
        refine bin_usesSpace e q01 qAcc qRej δ1 hw ?_ hwp hwt
        rw [abs_le] at hjS hd ⊢; push_cast; constructor <;> nlinarith)
  have hb1wp : b1.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j' := by
    dsimp only [b1, step, detStep]; rw [hbEq, hbEwp, hj']
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]; push_cast; ring
  have hb1w : b1.work 0 = binTape e w := by
    funext p; dsimp only [b1, step, detStep]; rw [hbEq]; simp only [binDelta, Nat.not_lt_zero,
      ↓reduceDIte, Function.update_eq_self]; exact congrFun hbEw p
  have hspE := bin_usesSpace e q01 qAcc qRej δ1 hw
    (by rw [abs_le] at hjS hd ⊢; push_cast; constructor <;> nlinarith) hbEwp hbEw
  have hsp1 := bin_usesSpace e q01 qAcc qRej δ1 hw
    (by rw [abs_le] at hj'S ⊢; push_cast; constructor <;> nlinarith) hb1wp hb1w
  have hSeg6 := detStep_one hspE hsp1 (by rw [hbEq]; rintro ⟨⟩) (by rw [hbEq]; rintro ⟨⟩)
  refine ⟨b1, hSeg5.trans hSeg6, ?_, ?_, hb1wp, hb1w⟩
  · dsimp only [b1, step, detStep]; rw [hbEq]
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]; split_ifs <;> rfl
  · dsimp only [b1, step, detStep]; rw [hbEq, hbEin]
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte, HeadMove.moveNat_stay]

private lemma bin_phase_wr {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1]
    [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} {S : ℕ} (q' : Q1) (g' : Option Γ1) (dW : HeadMove) (inP : ℕ)
    (w : ℤ → Option Γ1) (j : ℤ)
    (hwPrev : ∀ q : ℤ, (S : ℤ) < |q| → w q = none)
    (hwCur : ∀ q : ℤ, (S : ℤ) < |q| → Function.update w j g' q = none)
    (hjS : |j| ≤ (S : ℤ))
    (bB : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hbB : bB.q = .wr q' g' dW ⟨Fintype.card Γ1, by omega⟩ ∧ bB.inPos = inP ∧
      bB.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 ∧
      bB.work 0 = binTape e w) :
    let B := Fintype.card Γ1 + 1
    let BM := MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)
    ∃ bD : BM.Cfg x,
      Relation.ReachesExact (BM.StepWithinSpace x (B * (S + 1))) B bB bD ∧
      bD.q = (if dW = .stay then
        (if q' = qAcc then BinQ.acc else if q' = qRej then .rej else .rd q' 0 none)
        else .mv q' dW ⟨Fintype.card Γ1, by omega⟩) ∧
      bD.inPos = inP ∧ bD.workPos 0 = (B : ℕ) * j ∧
      bD.work 0 = binTape e (Function.update w j g') := by
  let BM := MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
    (by simp) (binDelta e qAcc qRej δ1)
  let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
    (by simp) (binDelta e qAcc qRej δ1) x
  have hcard0 : (0 : ℤ) ≤ Fintype.card Γ1 := Int.natCast_nonneg _
  have hwr := bin_wr_run e q01 qAcc qRej δ1 q' g' dW inP w j bB hbB
  let bC := step^[Fintype.card Γ1] bB
  rcases hwr (Fintype.card Γ1) le_rfl with ⟨hbCq, hbCin, hbCwp, hbCw⟩
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hbCq hbCwp hbCw
  let bD := step bC
  have hbDw : bD.work 0 = binTape e (Function.update w j g') := by
    funext p; dsimp only [bD, step, detStep]; rw [hbCq, hbCwp]
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]
    have hupd : Function.update (bC.work 0) ((Fintype.card Γ1 + 1 : ℕ) * j)
        (blockSym e g' ⟨0, by omega⟩) p = binTape e (Function.update w j g') p := by
      by_cases hp0 : p = (Fintype.card Γ1 + 1 : ℕ) * j
      · subst hp0; rw [Function.update_self]
        have := binTape_block e (Function.update w j g') j ⟨0, by omega⟩
        simpa [Function.update_self] using this.symm
      · rw [Function.update_of_ne hp0, hbCw p]
        by_cases hmid : (Fintype.card Γ1 + 1 : ℕ) * j < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1
        · simp only [hmid, and_self, ↓reduceIte]
        · simp only [hmid, ↓reduceIte, binTape]
          have hne : p / ((Fintype.card Γ1 + 1 : ℕ) : ℤ) ≠ j := by
            intro heq; let Bz : ℤ := ((Fintype.card Γ1 + 1 : ℕ) : ℤ)
            have hB : (0 : ℤ) < Bz := by omega
            have h1 := Int.mul_ediv_add_emod p Bz
            have h2 := Int.emod_nonneg p (ne_of_gt hB)
            have h3 := Int.emod_lt_of_pos p hB
            dsimp only [Bz] at h1 h2 h3; push_cast at h1 h2 h3 heq hp0 hmid; rw [heq] at h1; omega
          rw [Function.update_of_ne hne]
    split_ifs <;> exact hupd
  have hspB := bin_usesSpace e q01 qAcc qRej δ1 hwPrev
    (by rw [abs_le] at hjS ⊢; push_cast; constructor <;> nlinarith) hbB.2.2.1 hbB.2.2.2
  have hBinNone : ∀ q : ℤ, (((Fintype.card Γ1 + 1) * (S + 1) : ℕ) : ℤ) < |q| →
      binTape e w q = none := fun q hq ↦ by rw [← hbB.2.2.2]; exact (hspB 0).2 q hq
  have hspMid : ∀ (t : ℕ) (ht : t ≤ Fintype.card Γ1) {c : BM.Cfg x},
      c.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) →
      (∀ p : ℤ, c.work 0 p =
        if (Fintype.card Γ1 + 1 : ℕ) * j + (Fintype.card Γ1 - t : ℕ) < p ∧
            p ≤ (Fintype.card Γ1 + 1 : ℕ) * j + Fintype.card Γ1 then
          binTape e (Function.update w j g') p else binTape e w p) →
      BM.UsesSpaceAtMost ((Fintype.card Γ1 + 1) * (S + 1)) c := fun t ht {c} hwp hw i ↦ by
    obtain rfl := Fin.eq_zero i
    have hsub0 : (0 : ℤ) ≤ (Fintype.card Γ1 - t : ℕ) := Int.natCast_nonneg _
    have hsubLe : ((Fintype.card Γ1 - t : ℕ) : ℤ) ≤ Fintype.card Γ1 := by omega
    refine ⟨by rw [hwp, abs_le]; rw [abs_le] at hjS; push_cast; constructor <;> nlinarith,
      fun q hq ↦ ?_⟩
    rw [hw q]; split_ifs with hm
    · exfalso; rw [abs_le] at hjS; rw [lt_abs] at hq; push_cast at hm hq
      rcases hq with hq | hq <;> nlinarith
    · exact hBinNone q hq
  have hSeg3 : Relation.ReachesExact (BM.StepWithinSpace x ((Fintype.card Γ1 + 1) * (S + 1)))
      (Fintype.card Γ1) bB bC :=
    detStep_reachesExact (S := (Fintype.card Γ1 + 1) * (S + 1)) (m := Fintype.card Γ1) (c := bB)
      (fun t ht ↦ by rcases hwr t (by omega) with ⟨hq, _⟩; constructor <;> (rw [hq]; rintro ⟨⟩))
      (fun t ht ↦ by rcases hwr t ht with ⟨_, _, hwp, hw⟩; exact hspMid t ht hwp hw)
  have hspC : BM.UsesSpaceAtMost ((Fintype.card Γ1 + 1) * (S + 1)) bC :=
    hspMid (Fintype.card Γ1) le_rfl (by simpa using hbCwp) (by simpa using hbCw)
  have hbDwp : bD.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * j := by
    dsimp only [bD, step, detStep]; rw [hbCq, hbCwp]
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]; cases dW <;> simp
  have hbDin : bD.inPos = inP := by
    dsimp only [bD, step, detStep]; rw [hbCq, hbCin]
    simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]; cases dW <;> simp [HeadMove.moveNat_stay]
  have hspD := bin_usesSpace e q01 qAcc qRej δ1 hwCur
    (by rw [abs_le] at hjS ⊢; push_cast; constructor <;> nlinarith) hbDwp hbDw
  have hSeg4 := detStep_one hspC hspD (by rw [hbCq]; rintro ⟨⟩) (by rw [hbCq]; rintro ⟨⟩)
  refine ⟨bD, hSeg3.trans hSeg4, ?_, hbDin, hbDwp, hbDw⟩
  dsimp only [bD, step, detStep]; rw [hbCq]; simp only [binDelta, Nat.not_lt_zero, ↓reduceDIte]
  split_ifs <;> rfl

private lemma bin_sim_step {Q1 Γ1 : Type} [Fintype Q1] [DecidableEq Q1] [Fintype Γ1]
    [DecidableEq Γ1]
    (e : Γ1 ≃ Fin (Fintype.card Γ1)) (q01 qAcc qRej : Q1)
    (hdisj : Disjoint ({qAcc} : Set Q1) {qRej})
    (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
      Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove))
    {x : List Bool} {S : ℕ}
    {cPrev cCur : (MultiTapeTM.ofDet Q1 q01 {qAcc} {qRej} hdisj δ1).Cfg x}
    (hstep : (MultiTapeTM.ofDet Q1 q01 {qAcc} {qRej} hdisj δ1).StepWithinSpace x S cPrev cCur)
    (b0 : (MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)).Cfg x)
    (hb0 : b0.q = .rd cPrev.q 0 none ∧ b0.inPos = cPrev.inPos ∧
      b0.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * cPrev.workPos 0 ∧
      b0.work 0 = binTape e (cPrev.work 0)) :
    let B := Fintype.card Γ1 + 1
    let BM := MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
      (by simp) (binDelta e qAcc qRej δ1)
    ∃ (m : ℕ) (b1 : BM.Cfg x), m ≤ 3 * B ∧
      Relation.ReachesExact (BM.StepWithinSpace x (B * (S + 1))) m b0 b1 ∧
      b1.q = (fun (q' : Q1) ↦ if q' = qAcc then BinQ.acc else if q' = qRej then .rej
        else .rd q' 0 none) cCur.q ∧
      b1.inPos = cCur.inPos ∧ b1.workPos 0 = (B : ℕ) * cCur.workPos 0 ∧
      b1.work 0 = binTape e (cCur.work 0) := by
  rcases hstep with ⟨hPrevS, hCurS, _, _, w', dIn, dW, hδ, hin, hpos, hwork⟩
  change δ1 cPrev.q x[cPrev.inPos]? (fun i ↦ cPrev.work i (cPrev.workPos i)) =
    (cCur.q, w', dIn, dW) at hδ
  let BM := MultiTapeTM.ofDet (BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
    (by simp) (binDelta e qAcc qRej δ1)
  let step := detStep (Q := BinQ Q1 Γ1) (.rd q01 0 none) {.acc} {.rej}
    (by simp) (binDelta e qAcc qRej δ1) x
  have hPrevW : ∀ j : ℤ, (S : ℤ) < |j| → cPrev.work 0 j = none := (hPrevS 0).2
  have hCurW : ∀ j : ℤ, (S : ℤ) < |j| → cCur.work 0 j = none := (hCurS 0).2
  have hPrevP : |cPrev.workPos 0| ≤ (S : ℤ) := (hPrevS 0).1
  have hCurP : |cCur.workPos 0| ≤ (S : ℤ) := (hCurS 0).1
  have hcard0 : (0 : ℤ) ≤ Fintype.card Γ1 := Int.natCast_nonneg _
  have hrd := bin_rd_run e q01 qAcc qRej δ1 cPrev.q cPrev.inPos (cPrev.work 0) (cPrev.workPos 0)
    b0 hb0
  let bA := step^[Fintype.card Γ1] b0
  rcases hrd (Fintype.card Γ1) le_rfl with ⟨hbAq, hbAin, hbAwp, hbAw⟩
  have hAccFull : (match cPrev.work 0 (cPrev.workPos 0) with
      | some g => if (e g).val < Fintype.card Γ1 then some g else none | none => none) =
      cPrev.work 0 (cPrev.workPos 0) := by
    cases cPrev.work 0 (cPrev.workPos 0) with | none => rfl | some g => simp [(e g).isLt]
  rw [hAccFull] at hbAq
  let bB := step bA
  have hFunEq : (fun (_ : Fin 1) ↦ cPrev.work 0 (cPrev.workPos 0)) =
      (fun i ↦ cPrev.work i (cPrev.workPos i)) :=
    funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
  have hbB : bB.q = .wr cCur.q (w' 0) (dW 0) ⟨Fintype.card Γ1, by omega⟩ ∧ bB.inPos = cCur.inPos ∧
      bB.workPos 0 = (Fintype.card Γ1 + 1 : ℕ) * cPrev.workPos 0 + Fintype.card Γ1 ∧
      bB.work 0 = binTape e (cPrev.work 0) := by
    let q0 : Q1 := cPrev.q
    have hbAq' : bA.q = .rd q0 ⟨Fintype.card Γ1, by omega⟩ (cPrev.work 0 (cPrev.workPos 0)) := hbAq
    have hδ' : δ1 q0 x[cPrev.inPos]? (fun i ↦ cPrev.work i (cPrev.workPos i)) =
      (cCur.q, w', dIn, dW) := hδ
    have hcell :
        bA.work 0 ((Fintype.card Γ1 + 1 : ℕ) * cPrev.workPos 0 + Fintype.card Γ1) = none := by
      rw [hbAw, binTape_block e (cPrev.work 0) (cPrev.workPos 0) ⟨Fintype.card Γ1, by omega⟩]
      cases cPrev.work 0 (cPrev.workPos 0) with
      | none => rfl | some g => simp [blockSym, ne_of_lt (e g).isLt]
    have hbAread : (fun i : Fin 1 ↦ bA.work i (bA.workPos i)) = fun _ ↦ none := by
      funext i; obtain rfl := Fin.eq_zero i; rw [hbAwp]; exact hcell
    have hstepA :
        binDelta e qAcc qRej δ1 bA.q x[bA.inPos]? (fun i ↦ bA.work i (bA.workPos i)) =
          (.wr cCur.q (w' 0) (dW 0) ⟨Fintype.card Γ1, by omega⟩,
            fun _ ↦ none, dIn, fun _ ↦ .stay) := by
      rw [hbAq', hbAin, hbAread]; simp [binDelta, hFunEq, hδ']
    refine ⟨?_, ?_, ?_, funext fun p ↦ ?_⟩ <;> dsimp only [bB, step, detStep] <;> simp only [hstepA]
    · rfl
    · rw [hbAin, hin]
    · rw [hbAwp]; simp
    · by_cases hp : p = bA.workPos 0
      · subst hp; rw [Function.update_self]; exact (congrFun hbAread 0).symm.trans (congrFun hbAw _)
      · rw [Function.update_of_ne hp, hbAw]
  have hSeg1 : Relation.ReachesExact (BM.StepWithinSpace x ((Fintype.card Γ1 + 1) * (S + 1)))
      (Fintype.card Γ1) b0 bA :=
    detStep_reachesExact (S := (Fintype.card Γ1 + 1) * (S + 1)) (m := Fintype.card Γ1) (c := b0)
      (fun t ht ↦ by rcases hrd t (by omega) with ⟨hq, _⟩; constructor <;> (rw [hq]; rintro ⟨⟩))
      (fun t ht ↦ by
        rcases hrd t ht with ⟨_, _, hwp, hw⟩
        have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg _
        have htLe : (t : ℤ) ≤ Fintype.card Γ1 := Int.ofNat_le.mpr ht
        exact bin_usesSpace e q01 qAcc qRej δ1 hPrevW
          (by rw [abs_le] at hPrevP ⊢; push_cast; constructor <;> nlinarith) hwp hw)
  have hspA := bin_usesSpace e q01 qAcc qRej δ1 hPrevW
    (by rw [abs_le] at hPrevP ⊢; push_cast; constructor <;> nlinarith) hbAwp hbAw
  have hspB := bin_usesSpace e q01 qAcc qRej δ1 hPrevW
    (by rw [abs_le] at hPrevP ⊢; push_cast; constructor <;> nlinarith) hbB.2.2.1 hbB.2.2.2
  have hSeg2 := detStep_one hspA hspB (by rw [hbAq]; rintro ⟨⟩) (by rw [hbAq]; rintro ⟨⟩)
  have hCurWork0 : cCur.work 0 = Function.update (cPrev.work 0) (cPrev.workPos 0) (w' 0) := hwork 0
  rcases bin_phase_wr e q01 qAcc qRej δ1 cCur.q (w' 0) (dW 0) cCur.inPos (cPrev.work 0)
    (cPrev.workPos 0) hPrevW (by rw [← hCurWork0]; exact hCurW) hPrevP bB hbB with
    ⟨bD, hwrSeg, hbDq, hbDin, hbDwp, hbDw⟩
  rw [← hCurWork0] at hbDw
  by_cases hstay : dW 0 = .stay
  · refine ⟨Fintype.card Γ1 + 1 + Fintype.card Γ1 + 1, bD, by omega,
      (hSeg1.trans hSeg2).trans hwrSeg, ?_, hbDin, ?_, hbDw⟩
    · dsimp only; rw [hbDq, ite_eq_left_iff.mpr (fun h ↦ absurd hstay h)]
    · rw [hbDwp, hpos 0, hstay]; simp
  · have hbDq' : bD.q = .mv cCur.q (dW 0) ⟨Fintype.card Γ1, by omega⟩ := by
      rw [hbDq, ite_eq_right_iff.mpr (fun h ↦ absurd h hstay)]
    rcases bin_phase_mv e q01 qAcc qRej δ1 cCur.q (dW 0) cCur.inPos (cCur.work 0)
      (cPrev.workPos 0) (cCur.workPos 0) (hpos 0) hCurW hPrevP hCurP bD
      ⟨hbDq', hbDin, hbDwp, hbDw⟩ with ⟨b1, hmvSeg, hb1⟩
    exact ⟨(Fintype.card Γ1 + 1 + Fintype.card Γ1 + 1) + (Fintype.card Γ1 + 1), b1, by omega,
      ((hSeg1.trans hSeg2).trans hwrSeg).trans hmvSeg, hb1⟩


/-- Every deterministic `k`-work-tape TM over a finite alphabet `Γ` is simulated by a canonical
normalized `1`-work-tape binary `NormTM1` with linear space overhead `C * (S + 1)` and quadratic
time overhead `C * (T ^ 2 + 1)`. -/
theorem exists_normTM1_sim {k : ℕ} {Γ : Type v} [Finite Γ]
    (M : MultiTapeTM k Bool Γ) (hdet : M.IsDeterministic) :
    ∃ (N : NormTM1) (C : ℕ), 1 ≤ C ∧
      (∀ (S : ℕ) (x : List Bool),
        (M.AcceptsInSpace S x → N.toTM.AcceptsInSpace (C * (S + 1)) x) ∧
        (M.RejectsInSpace S x → N.toTM.RejectsInSpace (C * (S + 1)) x)) ∧
      (∀ (T : ℕ) (x : List Bool),
        (M.AcceptsInTime T x → N.toTM.AcceptsInTime (C * (T * T + 1)) x) ∧
        (M.RejectsInTime T x → N.toTM.RejectsInTime (C * (T * T + 1)) x)) := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  let eΓ0 : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  let M₀ : MultiTapeTM k Bool (Fin (Fintype.card Γ)) :=
    { Q := M.Q, qFin := M.qFin, qDec := M.qDec, q₀ := M.q₀
      accept := M.accept, reject := M.reject, disjoint_accept_reject := M.disjoint_accept_reject
      transSet := fun q a w ↦ {t |
        M.trans q a (fun i ↦ (w i).map eΓ0.symm) t.1 (fun i ↦ (t.2.1 i).map eΓ0.symm)
          t.2.2.1 t.2.2.2} }
  have hdet₀ : M₀.IsDeterministic := by
    intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
    rcases hdet q a (fun i ↦ (w i).map eΓ0.symm) q₁ (fun i ↦ (w₁ i).map eΓ0.symm) dIn₁ dW₁
      q₂ (fun i ↦ (w₂ i).map eΓ0.symm) dIn₂ dW₂ h₁ h₂ with ⟨rfl, hw, rfl, rfl⟩
    refine ⟨rfl, funext fun i ↦ Option.map_injective eΓ0.symm.injective (congrFun hw i), rfl, rfl⟩
  let mapCfg : ∀ {x : List Bool}, M.Cfg x → M₀.Cfg x := fun c ↦
    ⟨c.q, c.inPos, c.inPos_le, fun i j ↦ (c.work i j).map eΓ0, c.workPos⟩
  have hmap_init : ∀ x, mapCfg (M.initCfg x) = M₀.initCfg x := fun x ↦ by
    apply MultiTapeTM.Cfg.ext
    · rfl
    · rfl
    · funext i j; simp [mapCfg]
    · rfl
  have hmap_space : ∀ {x S} {c : M.Cfg x},
      M.UsesSpaceAtMost S c → M₀.UsesSpaceAtMost S (mapCfg c) := fun hc i ↦
    ⟨(hc i).1, fun j hj ↦ by simp [mapCfg, (hc i).2 j hj]⟩
  have hmap_step : ∀ {x} {c₁ c₂ : M.Cfg x},
      M.Step x c₁ c₂ → M₀.Step x (mapCfg c₁) (mapCfg c₂) := by
    rintro x c₁ c₂ ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hw⟩
    refine ⟨hna, hnr, fun i ↦ (w' i).map eΓ0, dIn, dW, ?_, hin, hpos, fun i ↦ ?_⟩
    · change M.trans c₁.q x[c₁.inPos]? (fun i ↦ ((c₁.work i (c₁.workPos i)).map eΓ0).map eΓ0.symm)
        c₂.q (fun i ↦ ((w' i).map eΓ0).map eΓ0.symm) dIn dW
      simpa [Option.map_map, Equiv.symm_comp_self] using htr
    · funext j; simp only [mapCfg, hw i]
      by_cases hj : j = c₁.workPos i <;> simp [Function.update, hj]
  have hmap_stepS : ∀ {x S} {c₁ c₂ : M.Cfg x},
      M.StepWithinSpace x S c₁ c₂ → M₀.StepWithinSpace x S (mapCfg c₁) (mapCfg c₂) :=
    fun ⟨h1, h2, hs⟩ ↦ ⟨hmap_space h1, hmap_space h2, hmap_step hs⟩
  have hM0_space : ∀ S x,
      (M.AcceptsInSpace S x → M₀.AcceptsInSpace S x) ∧
      (M.RejectsInSpace S x → M₀.RejectsInSpace S x) := fun S x ↦
    ⟨fun ⟨c, hr, hacc⟩ ↦ ⟨mapCfg c, hmap_init x ▸ hr.lift mapCfg (fun _ _ ↦ hmap_stepS), hacc⟩,
     fun ⟨c, hr, hrej⟩ ↦ ⟨mapCfg c, hmap_init x ▸ hr.lift mapCfg (fun _ _ ↦ hmap_stepS), hrej⟩⟩
  have hM0_time : ∀ T x,
      (M.AcceptsInTime T x → M₀.AcceptsInTime T x) ∧
      (M.RejectsInTime T x → M₀.RejectsInTime T x) := fun T x ↦
    ⟨fun ⟨c, hr, hacc⟩ ↦
        ⟨mapCfg c, (Relation.reachesWithin_iff.mp hr).elim fun m ⟨hm, hre⟩ ↦
          Relation.reachesWithin_iff.mpr
            ⟨m, hm, hmap_init x ▸ hre.map mapCfg (fun _ _ ↦ hmap_step)⟩,
          hacc⟩,
     fun ⟨c, hr, hrej⟩ ↦
        ⟨mapCfg c, (Relation.reachesWithin_iff.mp hr).elim fun m ⟨hm, hre⟩ ↦
          Relation.reachesWithin_iff.mpr
            ⟨m, hm, hmap_init x ▸ hre.map mapCfg (fun _ _ ↦ hmap_step)⟩,
          hrej⟩⟩
  suffices h0 : ∃ (N : NormTM1) (C : ℕ), 1 ≤ C ∧
      (∀ (S : ℕ) (x : List Bool),
        (M₀.AcceptsInSpace S x → N.toTM.AcceptsInSpace (C * (S + 1)) x) ∧
        (M₀.RejectsInSpace S x → N.toTM.RejectsInSpace (C * (S + 1)) x)) ∧
      (∀ (T : ℕ) (x : List Bool),
        (M₀.AcceptsInTime T x → N.toTM.AcceptsInTime (C * (T * T + 1)) x) ∧
        (M₀.RejectsInTime T x → N.toTM.RejectsInTime (C * (T * T + 1)) x)) by
    rcases h0 with ⟨N, C, hC, hs, ht⟩
    exact ⟨N, C, hC,
      fun S x ↦ ⟨fun h ↦ (hs S x).1 ((hM0_space S x).1 h),
        fun h ↦ (hs S x).2 ((hM0_space S x).2 h)⟩,
      fun T x ↦ ⟨fun h ↦ (ht T x).1 ((hM0_time T x).1 h),
        fun h ↦ (ht T x).2 ((hM0_time T x).2 h)⟩⟩
  rcases exists_singleTapeDet_sim M₀ hdet₀ with
    ⟨Q1, Γ1, hfinQ1, hdecQ1, hfinΓ1, hdecΓ1, q01, qAcc, qRej, hdisj, δ1, h0Acc, h0Rej, hFsim⟩
  let eΓ : Γ1 ≃ Fin (Fintype.card Γ1) := Fintype.equivFin Γ1; let B := Fintype.card Γ1 + 1
  let BQ := BinQ Q1 Γ1; let q0B : BQ := .rd q01 0 none
  let rest := { q : BQ // q ≠ q0B ∧ q ≠ .acc ∧ q ≠ .rej }
  let eRest : rest ≃ Fin (Fintype.card rest) := Fintype.equivFin rest; let nS := Fintype.card rest
  let toFin : BQ → Fin (nS + 3) := fun q ↦
    if h0 : q = q0B then ⟨0, by omega⟩ else if h1 : q = .acc then ⟨1, by omega⟩
    else if h2 : q = .rej then ⟨2, by omega⟩
    else ⟨(eRest ⟨q, h0, h1, h2⟩).val + 3, by have := (eRest ⟨q, h0, h1, h2⟩).isLt; omega⟩
  let ofFin : Fin (nS + 3) → BQ := fun i ↦
    if h0 : i.val = 0 then q0B else if h1 : i.val = 1 then .acc
    else if h2 : i.val = 2 then .rej else (eRest.symm ⟨i.val - 3, by omega⟩).val
  have hL : Function.LeftInverse ofFin toFin := fun q ↦ by
    dsimp only [toFin, ofFin]
    by_cases h0 : q = q0B; · simp [h0]
    · by_cases h1 : q = .acc; · simp [h1]
      · by_cases h2 : q = .rej; · simp [h2]
        · simp [h0, h1, h2, show ¬ (eRest ⟨q, h0, h1, h2⟩).val + 3 = 1 by omega,
            show ¬ (eRest ⟨q, h0, h1, h2⟩).val + 3 = 2 by omega]
  let δB := binDelta eΓ qAcc qRej δ1
  let N : NormTM1 := ⟨nS, fun q a w ↦
    let r := δB (ofFin q) a (fun _ ↦ w); (toFin r.1, r.2.1 0, r.2.2.1, r.2.2.2 0)⟩
  let BM := MultiTapeTM.ofDet BQ q0B {.acc} {.rej} (by simp) δB
  have hlift : ∀ {S' m : ℕ} {x : List Bool} {b : BM.Cfg x},
      Relation.ReachesExact (BM.StepWithinSpace x S') m (BM.initCfg x) b →
      Relation.ReachesExact (N.toTM.StepWithinSpace x S') m (N.toTM.initCfg x)
        ⟨toFin b.q, b.inPos, b.inPos_le, b.work, b.workPos⟩ := by
    intro S' m x b hr
    have hinit : (⟨toFin (BM.initCfg x).q, (BM.initCfg x).inPos, (BM.initCfg x).inPos_le,
        (BM.initCfg x).work, (BM.initCfg x).workPos⟩ : N.toTM.Cfg x) = N.toTM.initCfg x := by
      ext <;> simp [BM, toFin, NormTM1.toTM]; rfl
    rw [← hinit]
    refine hr.map (fun c : BM.Cfg x ↦
      (⟨toFin c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩ : N.toTM.Cfg x)) (fun c₁ c₂ hs ↦ ?_)
    rcases hs with ⟨hs1, hs2, ha, hrej, w', dIn, dW, htr, hin, hpos, hwork⟩
    refine ⟨hs1, hs2, ?_, ?_, w', dIn, dW, ?_, hin, hpos, hwork⟩
    · intro h; change toFin c₁.q ∈ ({1} : Set (Fin (nS + 3))) at h; rw [Set.mem_singleton_iff] at h
      have h1 : 1 % (nS + 3) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      exact ha ((hL c₁.q).symm.trans ((congrArg ofFin h).trans (by simp [ofFin, h1])))
    · intro h; change toFin c₁.q ∈ ({2} : Set (Fin (nS + 3))) at h; rw [Set.mem_singleton_iff] at h
      have h2 : (2 : Fin (nS + 3)).val = 2 :=
        Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
      have hof2 : ofFin 2 = BinQ.rej := by
        dsimp only [ofFin]; split_ifs with h0 h1 <;>
          first | exact absurd h0 (by rw [h2]; decide) | exact absurd h1 (by rw [h2]; decide) | rfl
      exact hrej ((hL c₁.q).symm.trans ((congrArg ofFin h).trans hof2))
    · dsimp only [NormTM1.toTM, N]; simp only [MultiTapeTM.ofDet_trans] at htr ⊢
      have hδ1 :
          δB (ofFin (toFin c₁.q)) x[c₁.inPos]? (fun _ : Fin 1 ↦ c₁.work 0 (c₁.workPos 0)) =
            (c₂.q, w', dIn, dW) := by
        have h1 := congrArg
          (fun q ↦ δB q x[c₁.inPos]? (fun _ : Fin 1 ↦ c₁.work 0 (c₁.workPos 0))) (hL c₁.q)
        have hW : (fun _ : Fin 1 ↦ c₁.work 0 (c₁.workPos 0)) =
            (fun i ↦ c₁.work i (c₁.workPos i)) :=
          funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
        exact h1.trans ((congrArg (δB c₁.q x[c₁.inPos]?) hW).trans htr)
      exact Prod.ext (congrArg (fun p ↦ toFin p.1) hδ1) (Prod.ext
        (funext fun i ↦ by obtain rfl := Fin.eq_zero i; exact congrFun (congrArg (·.2.1) hδ1) 0)
        (Prod.ext (congrArg (·.2.2.1) hδ1) (funext fun i ↦ by
          obtain rfl := Fin.eq_zero i
          exact congrFun (congrArg (·.2.2.2) hδ1) 0)))
  have hboth : ∀ (S n : ℕ) (x : List Bool) (c : M₀.Cfg x),
      Relation.ReachesExact (M₀.StepWithinSpace x S) n (M₀.initCfg x) c →
      (c.q ∈ M₀.accept ∨ c.q ∈ M₀.reject) →
      ∃ (m : ℕ) (b : BM.Cfg x), m ≤ 3 * B * (n * (4 * S + 6) + 1) ∧
        Relation.ReachesExact (BM.StepWithinSpace x (B * (S + 2))) m (BM.initCfg x) b ∧
        (c.q ∈ M₀.accept → b.q = .acc) ∧ (c.q ∈ M₀.reject → b.q = .rej) := by
    intro S n x c hrun hhalt
    let F := MultiTapeTM.ofDet Q1 q01 {qAcc} {qRej} hdisj δ1
    rcases hFsim hrun with ⟨mF, f, hmF, hrF, hfAcc, hfRej⟩
    have hbin : ∀ {m1 : ℕ} {f1 : F.Cfg x},
        Relation.ReachesExact (F.StepWithinSpace x (S + 1)) m1 (F.initCfg x) f1 →
        ∃ (m2 : ℕ) (b : BM.Cfg x), m2 ≤ 3 * B * m1 ∧
          Relation.ReachesExact (BM.StepWithinSpace x (B * (S + 2))) m2 (BM.initCfg x) b ∧
          b.q = (fun (q' : Q1) ↦ if q' = qAcc then BinQ.acc else if q' = qRej then .rej
            else .rd q' 0 none) f1.q ∧
          b.inPos = f1.inPos ∧ b.workPos 0 = (B : ℕ) * f1.workPos 0 ∧
          b.work 0 = binTape eΓ (f1.work 0) := by
      intro m1 f1 hr1; induction m1 generalizing f1 with
      | zero =>
        have hf1 := ((Relation.reachesExact_zero _ _ _).mp hr1).symm; subst hf1
        refine ⟨0, BM.initCfg x, by omega, (Relation.reachesExact_zero _ _ _).mpr rfl,
          by dsimp only; simp [F, BM, q0B, h0Acc, h0Rej]; rfl, rfl, by simp [F, BM],
          funext fun p ↦ by simp [F, BM, binTape, blockSym]⟩
      | succ m1 ih1 =>
        rcases (Relation.reachesExact_succ_right _ _ _ _).mp hr1 with ⟨fp, hrp, hsp⟩
        rcases ih1 hrp with ⟨m2, bp, hm2, hrb, hbq, hbin, hbwp, hbw⟩
        have ha : fp.q ≠ qAcc := fun h ↦ hsp.2.2.1 h
        have hr : fp.q ≠ qRej := fun h ↦ hsp.2.2.2.1 h
        have hbq' : bp.q = .rd fp.q 0 none := by
          dsimp only at hbq; split_ifs at hbq with h1 h2
          · exact absurd h1 ha
          · exact absurd h2 hr
          · exact hbq
        rcases bin_sim_step eΓ q01 qAcc qRej hdisj δ1 hsp bp
          ⟨hbq', hbin, hbwp, hbw⟩ with ⟨ms, b1, hms, hrs, hb1⟩
        exact ⟨m2 + ms, b1, by dsimp only [B] at hm2 ⊢; nlinarith, hrb.trans hrs,
          by dsimp only [B]; exact hb1⟩
    rcases hbin hrF with ⟨m2, b, hm2, hrb, hbq, _⟩
    refine ⟨m2, b, by nlinarith, hrb, ?_, ?_⟩
    · intro ha
      have hfq' : f.q = qAcc := hfAcc ha
      dsimp only at hbq; split_ifs at hbq with h1
      · exact hbq
      all_goals exact absurd hfq' h1
    · intro hr
      have hfq' : f.q = qRej := hfRej hr
      have hne : qRej ≠ qAcc := Set.disjoint_singleton.mp hdisj.symm
      dsimp only at hbq; split_ifs at hbq with h1 h2
      · exact absurd (hfq'.symm.trans h1) hne
      · exact hbq
      · exact absurd hfq' h2
  have htoFin1 : toFin BinQ.acc = 1 := by
    simp only [toFin, show (BinQ.acc : BQ) ≠ q0B by simp [q0B], ↓reduceDIte]
    exact Fin.ext (Nat.mod_eq_of_lt (show 1 < nS + 3 by omega)).symm
  have htoFin2 : toFin BinQ.rej = 2 := by
    simp only [toFin, show (BinQ.rej : BQ) ≠ q0B by simp [q0B], ↓reduceDIte,
      show (BinQ.rej : BQ) ≠ .acc by simp]
    exact Fin.ext (Nat.mod_eq_of_lt (show 2 < nS + 3 by omega)).symm
  have hspaceRun : ∀ {S : ℕ} {x : List Bool} {c : M₀.Cfg x},
      Relation.ReflTransGen (M₀.StepWithinSpace x S) (M₀.initCfg x) c →
      (c.q ∈ M₀.accept ∨ c.q ∈ M₀.reject) →
      ∃ b : BM.Cfg x, Relation.ReflTransGen (N.toTM.StepWithinSpace x (36 * B * (S + 1)))
        (N.toTM.initCfg x) ⟨toFin b.q, b.inPos, b.inPos_le, b.work, b.workPos⟩ ∧
        (c.q ∈ M₀.accept → b.q = .acc) ∧ (c.q ∈ M₀.reject → b.q = .rej) := by
    intro S x c hr hhalt
    rcases MultiTapeTM.lift_spaceCfg M₀ x S hr (M₀.usesSpaceAtMost_initCfg S x) with ⟨hc, hrc⟩
    rcases Relation.reachesWithin_iff.mp ((Relation.reachesWithin_card_sub_one_iff_reflTransGen
        (M₀.initSpaceCfg x S) (⟨c, hc⟩ : M₀.SpaceCfg x S)).mpr hrc) with ⟨n, _, hre⟩
    have hre' : Relation.ReachesExact (M₀.StepWithinSpace x S) n (M₀.initCfg x) c := by
      simpa using hre.map MultiTapeTM.SpaceCfg.cfg
        (fun _ _ h ↦ (MultiTapeTM.configDigraph_adj M₀ x S _ _).mp h)
    rcases hboth S n x c hre' hhalt with ⟨m, b, _, hrb, hbAcc, hbRej⟩
    have hrbN : Relation.ReachesExact (N.toTM.StepWithinSpace x (36 * B * (S + 1))) m
        (N.toTM.initCfg x) ⟨toFin b.q, b.inPos, b.inPos_le, b.work, b.workPos⟩ :=
      (hlift hrb).map id (fun _ _ h ↦ ⟨h.1.mono (by nlinarith),
        h.2.1.mono (by nlinarith), h.2.2⟩)
    exact ⟨b, Relation.ReachesExact.reflTransGen hrbN, hbAcc, hbRej⟩
  have htimeRun : ∀ {T : ℕ} {x : List Bool} {c : M₀.Cfg x},
      Relation.ReachesWithin (M₀.Step x) T (M₀.initCfg x) c →
      (c.q ∈ M₀.accept ∨ c.q ∈ M₀.reject) →
      ∃ b : BM.Cfg x, Relation.ReachesWithin (N.toTM.Step x) (36 * B * (T * T + 1))
        (N.toTM.initCfg x) ⟨toFin b.q, b.inPos, b.inPos_le, b.work, b.workPos⟩ ∧
        (c.q ∈ M₀.accept → b.q = .acc) ∧ (c.q ∈ M₀.reject → b.q = .rej) := by
    intro T x c hr hhalt
    rcases Relation.reachesWithin_iff.mp hr with ⟨n, hn, hre⟩
    have hreS := (reachesExact_step_usesSpace hre hn).1
    rcases hboth T n x c hreS hhalt with ⟨m, b, hm, hrb, hbAcc, hbRej⟩
    have hrbN := (hlift hrb).map id (fun _ _ h ↦ h.2.2)
    have hT : n * (4 * T + 6) + 1 ≤ 12 * (T * T + 1) := by cases T <;> nlinarith
    exact ⟨b, Relation.reachesWithin_iff.mpr ⟨m, by nlinarith, hrbN⟩, hbAcc, hbRej⟩
  refine ⟨N, 36 * B, by omega, ?_, ?_⟩
  · intro S x; constructor
    · rintro ⟨c, hr, ha⟩; rcases hspaceRun hr (Or.inl ha) with ⟨b, hrbN, hbAcc, _⟩
      exact ⟨_, hrbN, by change toFin b.q = 1; rw [hbAcc ha, htoFin1]⟩
    · rintro ⟨c, hr, hrej⟩; rcases hspaceRun hr (Or.inr hrej) with ⟨b, hrbN, _, hbRej⟩
      exact ⟨_, hrbN, by change toFin b.q = 2; rw [hbRej hrej, htoFin2]⟩
  · intro T x; constructor
    · rintro ⟨c, hr, ha⟩; rcases htimeRun hr (Or.inl ha) with ⟨b, hrbN, hbAcc, _⟩
      exact ⟨_, hrbN, by change toFin b.q = 1; rw [hbAcc ha, htoFin1]⟩
    · rintro ⟨c, hr, hrej⟩; rcases htimeRun hr (Or.inr hrej) with ⟨b, hrbN, _, hbRej⟩
      exact ⟨_, hrbN, by change toFin b.q = 2; rw [hbRej hrej, htoFin2]⟩

end PaperLib.Computability.SchaeferHolantKernel
