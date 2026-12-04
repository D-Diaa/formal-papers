module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeTime

import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeSpeedup
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Linear Time Compression for Multi-Tape Turing Machines

Formalization under standard Lean axioms of exact linear time compression
(`exists_multiTapeTM_exact_time_of_linear`), eliminating multiplicative and additive overhead
from `InMultiTapeDTIME id (fun n ↦ c * T n + d)` whenever `T n ≥ n + 1` and `T` eventually
dominates `3 * n + 3 * N₀ + 20`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exists_multiTapeTM_exact_time_of_linear`:
  eliminates constant linear overhead from multi-tape deterministic time bounds.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Exact Time Compression from Linear Time Bounds -/

private inductive ExactTimeQ (Q' : Type) (N : ℕ) : Type
  | scan (m : Fin (N + 1)) (buf : Fin N → Bool)
  | rewind (rem : Fin N)
  | sim (q : Q')
  | halt (acc : Bool)

private instance instFintypeExactTimeQ (Q' : Type) (N : ℕ) [Fintype Q'] :
    Fintype (ExactTimeQ Q' N) :=
  let T₁ := Fin (N + 1) × (Fin N → Bool)
  let T₂ := Fin N
  let T₃ := Q'
  let T₄ := Bool
  Fintype.ofEquiv (T₁ ⊕ T₂ ⊕ T₃ ⊕ T₄)
    ⟨fun x ↦ match x with
       | .inl (m, buf) => .scan m buf
       | .inr (.inl rem) => .rewind rem
       | .inr (.inr (.inl q)) => .sim q
       | .inr (.inr (.inr b)) => .halt b,
     fun x ↦ match x with
       | .scan m buf => .inl (m, buf)
       | .rewind rem => .inr (.inl rem)
       | .sim q => .inr (.inr (.inl q))
       | .halt b => .inr (.inr (.inr b)),
     fun x ↦ by rcases x with ⟨_, _⟩ | (_ | (_ | _)) <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

private lemma exactTime_reachesWithin_of_exact {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {input : List αΓ} {T : ℕ} {c : M.Cfg input}
    (h : Relation.ReachesWithin (M.Step input) T (M.initCfg input) c) :
    ∃ t ≤ T, Relation.ReachesExact (M.Step input) t (M.initCfg input) c :=
  Relation.reachesWithin_iff.mp h

/-- Any language decided in linear time `c * T n + d` where `T n ≥ n + 1` and `T n` eventually
dominates `3 * n + 3 * N₀ + 20` is decided in exact time `T n`. -/
theorem exists_multiTapeTM_exact_time_of_linear {c d : ℕ} {T : ℕ → ℕ} {L : Set (List Bool)}
    (hlin : InMultiTapeDTIME id (fun n ↦ c * T n + d) L)
    (hT_ge : ∀ n : ℕ, n + 1 ≤ T n)
    (hT_big : ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 * n + 3 * N₀ + 20 ≤ T n) :
    InMultiTapeDTIME id T L := by
  classical
  rcases hlin with ⟨k, Γ, hfin, M, hdet, hM⟩
  rcases hT_big with ⟨N₀, hN₀⟩
  let B := 21 * (c + d + 1)
  have hB : 1 ≤ B := by omega
  rcases exists_multiTapeTM_time_compress M hdet B hB with ⟨Γ', hfin', M', hdet', hcomp⟩
  have hdiv_bound : ∀ n : ℕ, 7 * ((c * T n + d) / B) ≤ T n / 3 := by
    intro n
    have hTn : 1 ≤ T n := by have := hT_ge n; omega
    have hmul : c * T n + d ≤ (c + d + 1) * T n := by nlinarith
    have hle : B * ((c * T n + d) / B) ≤ (c + d + 1) * T n :=
      le_trans (Nat.mul_div_le _ _) hmul
    have h21 : 21 * ((c * T n + d) / B) ≤ T n := by
      have hc0 : 0 < c + d + 1 := by omega
      have : (c + d + 1) * (21 * ((c * T n + d) / B)) ≤ (c + d + 1) * T n := by
        simpa [B, mul_assoc, mul_left_comm, mul_comm] using hle
      exact Nat.le_of_mul_le_mul_left this hc0
    omega
  have harith : ∀ n K : ℕ, 3 * (2 * K + 2 * n + 13) ≤ 2 * T n →
      2 * K + 2 * n + 7 * ((c * T n + d) / B) + 13 ≤ T n := by
    intro n K hK
    have h7 := hdiv_bound n
    omega
  by_cases hNzero : N₀ = 0
  · subst hNzero
    refine ⟨k + 1, Γ', hfin', M', hdet', fun x ↦ ?_⟩
    have hbd : 2 * x.length + 7 * ((c * T x.length + d) / B) + 12 ≤ T x.length := by
      have h3 := hN₀ x.length (Nat.zero_le _)
      have := harith x.length 0 (by omega)
      omega
    obtain ⟨hdec, hiff⟩ := hM x
    have hacc_imp : x ∈ L → M'.AcceptsInTime (T x.length) x := by
      intro hx
      rcases hcomp (c * T x.length + d) x with ⟨ha, _⟩
      obtain ⟨c', hr, hq⟩ := ha (hiff.mp hx)
      exact ⟨c', hr.mono hbd (fun _ _ ↦ id), hq⟩
    have hrej_imp : x ∉ L → M'.RejectsInTime (T x.length) x := by
      intro hx
      rcases hcomp (c * T x.length + d) x with ⟨_, hr_imp⟩
      have hrejM : M.RejectsInTime (c * T x.length + d) x :=
        hdec.resolve_left (fun ha ↦ hx (hiff.mpr ha))
      obtain ⟨c', hr, hq⟩ := hr_imp hrejM
      exact ⟨c', hr.mono hbd (fun _ _ ↦ id), hq⟩
    refine ⟨?_, ⟨hacc_imp, fun hacc ↦ ?_⟩⟩
    · by_cases hx : x ∈ L
      · exact Or.inl (hacc_imp hx)
      · exact Or.inr (hrej_imp hx)
    · by_contra hx
      have hrej := hrej_imp hx
      exact hdet'.not_accepts_and_rejects
        ⟨let ⟨c', hr, hc⟩ := hacc; ⟨c', hr.reflTransGen, hc⟩,
         let ⟨c', hr, hc⟩ := hrej; ⟨c', hr.reflTransGen, hc⟩⟩
  · have hNpos : 0 < N₀ := Nat.pos_of_ne_zero hNzero
    let _ := M'.qFin; let _ := M'.qDec
    let δM' : M'.Q → Option Bool → (Fin (k + 1) → Option Γ') →
        M'.Q × (Fin (k + 1) → Option Γ') × HeadMove × (Fin (k + 1) → HeadMove) :=
      fun q a w ↦
        if h : ∃ q' w' dIn dW, M'.trans q a w q' w' dIn dW then
          (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
            h.choose_spec.choose_spec.choose_spec.choose)
        else (q, w, .stay, fun _ ↦ .stay)
    have hδM' : ∀ q a w q' w' dIn dW, M'.trans q a w q' w' dIn dW →
        δM' q a w = (q', w', dIn, dW) := by
      intro q a w q' w' dIn dW ht
      have hex : ∃ q' w' dIn dW, M'.trans q a w q' w' dIn dW := ⟨q', w', dIn, dW, ht⟩
      simp only [δM', hex, ↓reduceDIte]
      have ht' := hex.choose_spec.choose_spec.choose_spec.choose_spec
      rcases hdet' _ _ _ _ _ _ _ _ _ _ _ ht' ht with ⟨rfl, rfl, rfl, rfl⟩; rfl
    let Q'' := ExactTimeQ M'.Q N₀
    let _ := Classical.decEq Q''
    let q₀'' : Q'' := .scan 0 (fun _ ↦ false)
    let acc'' : Set Q'' := {.halt true}
    let rej'' : Set Q'' := {.halt false}
    have hdisj'' : Disjoint acc'' rej'' := by
      simp only [acc'', rej'', Set.disjoint_singleton]
      intro h; cases h
    let δ'' : Q'' → Option Bool → (Fin (k + 1) → Option Γ') →
        Q'' × (Fin (k + 1) → Option Γ') × HeadMove × (Fin (k + 1) → HeadMove) :=
      fun q a w ↦
        match q with
        | .scan m buf =>
          if hm : m.1 < N₀ then
            match a with
            | some b =>
              (.scan ⟨m.1 + 1, by omega⟩ (Function.update buf ⟨m.1, hm⟩ b),
                w, .right, fun _ ↦ .stay)
            | none =>
              let xRec : List Bool := List.ofFn fun j : Fin m.1 ↦ buf ⟨j.1, by omega⟩
              (.halt (decide (xRec ∈ L)), w, .stay, fun _ ↦ .stay)
          else if h2 : 1 < N₀ then
            (.rewind ⟨N₀ - 2, by omega⟩, w, .left, fun _ ↦ .stay)
          else
            (.sim M'.q₀, w, .left, fun _ ↦ .stay)
        | .rewind rem =>
          if hrem : 0 < rem.1 then
            (.rewind ⟨rem.1 - 1, by omega⟩, w, .left, fun _ ↦ .stay)
          else
            (.sim M'.q₀, w, .left, fun _ ↦ .stay)
        | .sim qm =>
          if qm ∈ M'.accept then (.halt true, w, .stay, fun _ ↦ .stay)
          else if qm ∈ M'.reject then (.halt false, w, .stay, fun _ ↦ .stay)
          else
            let r := δM' qm a w
            (.sim r.1, r.2.1, r.2.2.1, r.2.2.2)
        | .halt b => (.halt b, w, .stay, fun _ ↦ .stay)
    let M'' : MultiTapeTM (k + 1) Bool Γ' := MultiTapeTM.ofDet Q'' q₀'' acc'' rej'' hdisj'' δ''
    have hdet'' : M''.IsDeterministic := MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _
    have hscan : ∀ (x : List Bool) (m : ℕ) (hm : m ≤ N₀) (hm_len : m ≤ x.length),
        ∃ buf : Fin N₀ → Bool,
          (∀ j : Fin m, buf ⟨j.1, by omega⟩ = x[j.1]'(by omega)) ∧
          Relation.ReachesExact (M''.Step x) m (M''.initCfg x)
            ⟨.scan ⟨m, by omega⟩ buf, m, hm_len, fun _ _ ↦ none, fun _ ↦ 0⟩ := by
      intro x m hm hm_len
      induction m with
      | zero =>
        refine ⟨fun _ ↦ false, fun j ↦ Fin.elim0 j,
          (Relation.reachesExact_zero _ _ _).mpr ?_⟩
        apply MultiTapeTM.Cfg.ext <;> rfl
      | succ m ih =>
        rcases ih (by omega) (by omega) with ⟨buf, hbuf, hre⟩
        have hlt_x : m < x.length := hm_len
        have hlt_N : m < N₀ := hm
        let buf' := Function.update buf ⟨m, hlt_N⟩ (x[m]'hlt_x)
        refine ⟨buf', fun j ↦ ?_, (Relation.reachesExact_succ_right _ _ _ _).mpr
          ⟨_, hre, ?_⟩⟩
        · by_cases hj : j.1 = m
          · simp [buf', hj]
          · have hfin : (⟨j.1, by omega⟩ : Fin N₀) ≠ ⟨m, hlt_N⟩ := by
              intro h; exact hj (congrArg Fin.val h)
            simp only [buf', Function.update_of_ne hfin]
            exact hbuf ⟨j.1, by omega⟩
        · refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .right,
            fun _ ↦ .stay, ?_, ?_, fun _ ↦ by simp, fun _ ↦ by simp [Function.update_eq_self]⟩
          · dsimp only [M'']; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
            rw [dite_eq_left hlt_N, List.getElem?_eq_getElem hlt_x]
          · simp [HeadMove.moveNat_right, min_eq_right hm_len]
    have hacc_rej : ∀ x : List Bool,
        (x ∈ L → M''.AcceptsInTime (T x.length) x) ∧
        (x ∉ L → M''.RejectsInTime (T x.length) x) := by
      intro x
      by_cases hxlt : x.length < N₀
      · rcases hscan x x.length (by omega) le_rfl with ⟨buf, hbuf, hre⟩
        have hrec : List.ofFn (fun j : Fin x.length ↦ buf ⟨j.1, by omega⟩) = x := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_ofFn]
          exact hbuf ⟨i, by simp only [List.length_ofFn] at hi; exact hi⟩
        have hstep1 : M''.Step x
            ⟨.scan ⟨x.length, by omega⟩ buf, x.length, le_rfl, fun _ _ ↦ none, fun _ ↦ 0⟩
            ⟨.halt (decide (x ∈ L)), x.length, le_rfl, fun _ _ ↦ none, fun _ ↦ 0⟩ := by
          refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .stay, fun _ ↦ .stay,
            ?_, by simp, fun _ ↦ by simp, fun _ ↦ by simp [Function.update_eq_self]⟩
          dsimp only [M'']; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
          rw [dite_eq_left hxlt, List.getElem?_eq_none le_rfl, hrec]
        have hre_tot := hre.tail hstep1
        have hleT : x.length + 1 ≤ T x.length := hT_ge x.length
        constructor
        · intro hx
          refine ⟨_, Relation.reachesWithin_iff.mpr ⟨x.length + 1, hleT, hre_tot⟩, ?_⟩
          change (ExactTimeQ.halt (decide (x ∈ L)) : Q'') ∈ acc''
          simp [acc'', hx]
        · intro hx
          refine ⟨_, Relation.reachesWithin_iff.mpr ⟨x.length + 1, hleT, hre_tot⟩, ?_⟩
          change (ExactTimeQ.halt (decide (x ∈ L)) : Q'') ∈ rej''
          simp [rej'', hx]
      · have hle_N : N₀ ≤ x.length := by omega
        rcases hscan x N₀ le_rfl hle_N with ⟨buf, _, hre_scan⟩
        let cN : M''.Cfg x := ⟨.scan ⟨N₀, Nat.lt_succ_self N₀⟩ buf, N₀, hle_N,
          fun _ _ ↦ none, fun _ ↦ 0⟩
        let cMid : M''.Cfg x := ⟨.sim M'.q₀, 0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
        have hprefix : Relation.ReachesExact (M''.Step x) (2 * N₀) (M''.initCfg x) cMid := by
          by_cases h2 : 1 < N₀
          · let cR0 : M''.Cfg x := ⟨.rewind ⟨N₀ - 2, by omega⟩, N₀ - 1, by omega,
              fun _ _ ↦ none, fun _ ↦ 0⟩
            have hstep_rew0 : M''.Step x cN cR0 := by
              refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .left,
                fun _ ↦ .stay, ?_, by simp [cN, cR0, HeadMove.moveNat_left],
                fun _ ↦ by simp [cN, cR0], fun _ ↦ by simp [cN, cR0, Function.update_eq_self]⟩
              dsimp only [M'', cN, cR0]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
              rw [dite_eq_right (lt_irrefl N₀), dite_eq_left h2]
            have hrew_loop : ∀ (t : ℕ) (ht : t ≤ N₀ - 2),
                Relation.ReachesExact (M''.Step x) t cR0
                  ⟨.rewind ⟨N₀ - 2 - t, by omega⟩, N₀ - 1 - t, by omega,
                    fun _ _ ↦ none, fun _ ↦ 0⟩ := by
              intro t ht
              induction t with
              | zero => exact (Relation.reachesExact_zero _ _ _).mpr rfl
              | succ t ih =>
                refine (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨_, ih (by omega), ?_⟩
                have hrem_pos : 0 < (⟨N₀ - 2 - t, by omega⟩ : Fin N₀).1 := by dsimp only; omega
                refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .left,
                  fun _ ↦ .stay, ?_, ?_, fun _ ↦ by simp, fun _ ↦ by simp [Function.update_eq_self]⟩
                · dsimp only [M'']; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
                  rw [dite_eq_left hrem_pos]
                  simp only [Prod.mk.injEq, and_true]
                  exact congrArg ExactTimeQ.rewind (Fin.ext (by dsimp only; omega))
                · simp [HeadMove.moveNat_left]; omega
            have hrew_end := hrew_loop (N₀ - 2) le_rfl
            have hstep_sim0 : M''.Step x
                ⟨.rewind ⟨N₀ - 2 - (N₀ - 2), by omega⟩, N₀ - 1 - (N₀ - 2), by omega,
                  fun _ _ ↦ none, fun _ ↦ 0⟩ cMid := by
              refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .left,
                fun _ ↦ .stay, ?_, by simp [cMid, HeadMove.moveNat_left]; omega,
                fun _ ↦ by simp [cMid], fun _ ↦ by simp [cMid, Function.update_eq_self]⟩
              dsimp only [M'', cMid]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
              rw [dite_eq_right (by omega)]
            have hcat := ((hre_scan.tail hstep_rew0).trans hrew_end).tail hstep_sim0
            rwa [show N₀ + 1 + (N₀ - 2) + 1 = 2 * N₀ by omega] at hcat
          · have hstep_one : M''.Step x cN cMid := by
              refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ none, .left,
                fun _ ↦ .stay, ?_, by simp [cN, cMid, HeadMove.moveNat_left]; omega,
                fun _ ↦ by simp [cN, cMid], fun _ ↦ by simp [cN, cMid, Function.update_eq_self]⟩
              dsimp only [M'', cN, cMid]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
              rw [dite_eq_right (lt_irrefl N₀), dite_eq_right h2]
            have hcat := hre_scan.tail hstep_one
            rwa [show N₀ + 1 = 2 * N₀ by omega] at hcat
        let liftSim : M'.Cfg x → M''.Cfg x :=
          fun c ↦ ⟨.sim c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩
        have hliftMid : liftSim (M'.initCfg x) = cMid := rfl
        have hsim_exact : ∀ (t : ℕ) (c : M'.Cfg x),
            Relation.ReachesExact (M'.Step x) t (M'.initCfg x) c →
            Relation.ReachesExact (M''.Step x) t cMid (liftSim c) := by
          intro t c hre_t
          rw [← hliftMid]
          refine hre_t.map liftSim fun a b ⟨hna, hnr, w', dIn, dW, htr, hin, hp, hw⟩ ↦ ?_
          refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h), w', dIn, dW, ?_, hin, hp, hw⟩
          dsimp only [M'', liftSim]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
          rw [ite_eq_right hna, ite_eq_right hnr, hδM' _ _ _ _ _ _ _ htr]
        have hbdTot : 2 * N₀ + (2 * x.length + 7 * ((c * T x.length + d) / B) + 12) + 1 ≤
            T x.length := by
          have := harith x.length N₀ (by have := hN₀ x.length hle_N; omega)
          omega
        obtain ⟨hdec, hiff⟩ := hM x
        constructor
        · intro hx
          rcases hcomp (c * T x.length + d) x with ⟨ha, _⟩
          rcases ha (hiff.mp hx) with ⟨c', hr', hc'⟩
          rcases exactTime_reachesWithin_of_exact hr' with ⟨t', ht', hex'⟩
          have hhalt1 : M''.Step x (liftSim c')
              ⟨.halt true, c'.inPos, c'.inPos_le, c'.work, c'.workPos⟩ := by
            refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
              fun i ↦ c'.work i (c'.workPos i), .stay, fun _ ↦ .stay, ?_,
              by simp [liftSim, HeadMove.moveNat_stay], fun _ ↦ by simp [liftSim],
              fun _ ↦ by simp [liftSim, Function.update_eq_self]⟩
            dsimp only [M'', liftSim]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
            rw [ite_eq_left hc']
          have htot := (hprefix.trans (hsim_exact t' c' hex')).tail hhalt1
          exact ⟨_, Relation.reachesWithin_iff.mpr ⟨2 * N₀ + t' + 1, by omega, htot⟩, rfl⟩
        · intro hx
          rcases hcomp (c * T x.length + d) x with ⟨_, hr_imp⟩
          have hrejM : M.RejectsInTime (c * T x.length + d) x :=
            hdec.resolve_left (fun ha ↦ hx (hiff.mpr ha))
          rcases hr_imp hrejM with ⟨c', hr', hc'⟩
          rcases exactTime_reachesWithin_of_exact hr' with ⟨t', ht', hex'⟩
          have hna' : c'.q ∉ M'.accept := Set.disjoint_right.mp M'.disjoint_accept_reject hc'
          have hhalt1 : M''.Step x (liftSim c')
              ⟨.halt false, c'.inPos, c'.inPos_le, c'.work, c'.workPos⟩ := by
            refine ⟨(fun h ↦ by cases h), (fun h ↦ by cases h),
              fun i ↦ c'.work i (c'.workPos i), .stay, fun _ ↦ .stay, ?_,
              by simp [liftSim, HeadMove.moveNat_stay], fun _ ↦ by simp [liftSim],
              fun _ ↦ by simp [liftSim, Function.update_eq_self]⟩
            dsimp only [M'', liftSim]; rw [MultiTapeTM.ofDet_trans]; dsimp only [δ'']
            rw [ite_eq_right hna', ite_eq_left hc']
          have htot := (hprefix.trans (hsim_exact t' c' hex')).tail hhalt1
          exact ⟨_, Relation.reachesWithin_iff.mpr ⟨2 * N₀ + t' + 1, by omega, htot⟩, rfl⟩
    refine ⟨k + 1, Γ', hfin', M'', hdet'', fun x ↦ ?_⟩
    have hacc := (hacc_rej x).1
    have hrej := (hacc_rej x).2
    refine ⟨?_, ⟨hacc, fun ha ↦ ?_⟩⟩
    · by_cases hx : x ∈ L
      · exact Or.inl (hacc hx)
      · exact Or.inr (hrej hx)
    · by_contra hx
      exact hdet''.not_accepts_and_rejects
        ⟨let ⟨c', hr, hc⟩ := ha; ⟨c', hr.reflTransGen, hc⟩,
         let ⟨c', hr, hc⟩ := hrej hx; ⟨c', hr.reflTransGen, hc⟩⟩


end PaperLib.Computability.SchaeferHolantKernel
