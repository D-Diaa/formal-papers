module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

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
# Multi-Tape to Single-Tape Reduction in Quadratic Time and Linear Space

Formalization under standard Lean axioms of the standard quadratic-time, linear-space
multi-tape to single-tape Turing machine simulation (`exists_singleTapeDet_sim`),
compressing any deterministic `k`-work-tape Turing machine over an arbitrary input
alphabet and a finite work alphabet into a deterministic `1`-work-tape machine with `+1`
additive space overhead and `n * (4 * S + 6) + 1` step overhead.

## Main results

- `PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.reachesExact_step_usesSpace`:
  time-`T` computations remain inside space `T`.
- `PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.exists_singleTapeDet_sim`:
  deterministic `k`-work-tape to `1`-work-tape simulation over an arbitrary input alphabet
  in space `S + 1` and time `n * (4 * S + 6) + 1`.

Compatibility aliases in `PaperLib.Computability.SchaeferHolantKernel` are retained for
existing importers.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

universe u v

namespace PaperLib.Computability.SchaeferHolantKernel
end PaperLib.Computability.SchaeferHolantKernel

namespace PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman

open PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Multi-Tape to Single-Tape Compression -/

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

private instance instFintypeHeadMove : Fintype HeadMove :=
  Fintype.ofEquiv (Fin 3) ⟨fun i ↦ match i.val with | 0 => .left | 1 => .stay | _ => .right,
    fun d ↦ match d with
      | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2, by omega⟩,
    fun i ↦ by fin_cases i <;> rfl, fun d ↦ by cases d <;> rfl⟩

private abbrev MultiCell (k : ℕ) (Γ : Type) := (Fin k → Option Γ) × (Fin k → Bool)

private inductive M2OQ (k : ℕ) (Q Γ : Type) : Type
  | init
  | ready (q : Q) (syms : Fin k → Option Γ)
  | swR (q' : Q) (w' : Fin k → Option Γ) (dW : Fin k → HeadMove) (cR : Fin k → Bool)
  | swL (q' : Q) (dW : Fin k → HeadMove) (cL : Fin k → Bool) (nS : Fin k → Option Γ)
  | acc | rej
  deriving DecidableEq

private instance instFintypeM2OQ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    Fintype (M2OQ k Q Γ) :=
  Fintype.ofEquiv (Unit ⊕ (Q × (Fin k → Option Γ)) ⊕
    (Q × (Fin k → Option Γ) × (Fin k → HeadMove) × (Fin k → Bool)) ⊕
    (Q × (Fin k → HeadMove) × (Fin k → Bool) × (Fin k → Option Γ)) ⊕ Bool)
    ⟨fun x ↦ match x with
      | Sum.inl () => .init | Sum.inr (Sum.inl (q, s)) => .ready q s
      | Sum.inr (Sum.inr (Sum.inl (q, w, d, c))) => .swR q w d c
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c, s)))) => .swL q d c s
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr true))) => .acc
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr false))) => .rej,
     fun x ↦ match x with
      | .init => Sum.inl () | .ready q s => Sum.inr (Sum.inl (q, s))
      | .swR q w d c => Sum.inr (Sum.inr (Sum.inl (q, w, d, c)))
      | .swL q d c s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, d, c, s))))
      | .acc => Sum.inr (Sum.inr (Sum.inr (Sum.inr true)))
      | .rej => Sum.inr (Sum.inr (Sum.inr (Sum.inr false))),
     fun x ↦ by rcases x with ⟨⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | (_ | _) <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

private def m2oDelta {k : ℕ} {αΓ : Type u} {Γ : Type} (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)] :
    M2OQ k M.Q Γ → Option αΓ → (Fin 1 → Option (MultiCell k Γ)) →
      M2OQ k M.Q Γ × (Fin 1 → Option (MultiCell k Γ)) × HeadMove × (Fin 1 → HeadMove)
  | .init, _, _ =>
      let qn := if M.q₀ ∈ M.accept then M2OQ.acc
        else if M.q₀ ∈ M.reject then .rej else .ready M.q₀ (fun _ ↦ none)
      (qn, fun _ ↦ some (fun _ ↦ none, fun _ ↦ true), .stay, fun _ ↦ .stay)
  | .ready mq syms, a, w =>
      let r := δM mq a syms
      (.swR r.1 r.2.1 r.2.2.2 (fun _ ↦ false), w, r.2.2.1, fun _ ↦ .stay)
  | .swR q' w' dW cR, _, w => match w 0 with
      | some (sym, hd) =>
          (.swR q' w' dW (fun i ↦ hd i && decide (dW i = .right)),
            fun _ ↦ some (fun i ↦ if hd i then w' i else sym i,
              fun i ↦ (hd i && decide (dW i ≠ .right)) || cR i),
            .stay, fun _ ↦ .right)
      | none =>
          if ∃ i, cR i = true then
            (.swL q' dW (fun _ ↦ false) (fun _ ↦ none),
              fun _ ↦ some (fun _ ↦ none, cR), .stay, fun _ ↦ .stay)
          else (.swL q' dW (fun _ ↦ false) (fun _ ↦ none), fun _ ↦ none, .stay, fun _ ↦ .left)
  | .swL q' dW cL nS, _, w => match w 0 with
      | some (sym, hd) =>
          let hd' := fun i ↦ (hd i && decide (dW i ≠ .left)) || cL i
          let nS' := fun i ↦ if hd' i then sym i else nS i
          (.swL q' dW (fun i ↦ hd i && decide (dW i = .left)) nS',
            fun _ ↦ some (sym, hd'), .stay, fun _ ↦ .left)
      | none =>
          if ∃ i, cL i = true then
            let nS' := fun i ↦ if cL i then none else nS i
            let qn := if q' ∈ M.accept then M2OQ.acc
              else if q' ∈ M.reject then .rej else .ready q' nS'
            (qn, fun _ ↦ some (fun _ ↦ none, cL), .stay, fun _ ↦ .stay)
          else
            let qn := if q' ∈ M.accept then M2OQ.acc
              else if q' ∈ M.reject then .rej else .ready q' nS
            (qn, fun _ ↦ none, .stay, fun _ ↦ .right)
  | .acc, _, w => (.acc, w, .stay, fun _ ↦ .stay)
  | .rej, _, w => (.rej, w, .stay, fun _ ↦ .stay)

private def m2oTape {k : ℕ} {αΓ : Type u} {Γ : Type} {M : MultiTapeTM k αΓ Γ} {x : List αΓ}
    (c : M.Cfg x) (L R : ℤ) (j : ℤ) : Option (MultiCell k Γ) :=
  if L ≤ j ∧ j ≤ R then some (fun i ↦ c.work i j, fun i ↦ decide (c.workPos i = j)) else none

private def m2oMidCell {k : ℕ} {αΓ : Type u} {Γ : Type} {M : MultiTapeTM k αΓ Γ} {x : List αΓ}
    (cPrev cCur : M.Cfg x) (dW : Fin k → HeadMove) (j : ℤ) : MultiCell k Γ :=
  (fun i ↦ cCur.work i j,
   fun i ↦ (decide (cPrev.workPos i = j) && decide (dW i ≠ .right)) ||
     (decide (cPrev.workPos i = j - 1) && decide (dW i = .right)))

private lemma m2o_swR_run {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} (cPrev cCur : M.Cfg x) (w' : Fin k → Option Γ) (dW : Fin k → HeadMove)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    (L R : ℤ) (hLR : L ≤ R) (hL : ∀ i, L ≤ cPrev.workPos i)
    (c0 : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).Cfg x)
    (hc0 : c0.q = .swR cCur.q w' dW (fun _ ↦ false) ∧ c0.inPos = cCur.inPos ∧
      c0.workPos 0 = L ∧ c0.work 0 = m2oTape cPrev L R) :
    ∀ t ≤ (R - L).toNat + 1,
      let step := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x
      let ct := step^[t] c0
      ct.q = .swR cCur.q w' dW
        (fun i ↦ decide (0 < t) && decide (cPrev.workPos i = L + t - 1) && decide (dW i = .right)) ∧
      ct.inPos = cCur.inPos ∧ ct.workPos 0 = L + t ∧
      ∀ j : ℤ, ct.work 0 j =
        if L ≤ j ∧ j ≤ R then
          if j < L + t then some (m2oMidCell cPrev cCur dW j) else m2oTape cPrev L R j
        else none := by
  intro t ht; induction t with
  | zero =>
    refine ⟨by simpa using hc0.1, hc0.2.1, by simpa using hc0.2.2.1, fun j ↦ ?_⟩
    rw [Function.iterate_zero_apply, hc0.2.2.2]; simp only [m2oTape]; split_ifs <;> try rfl
    omega
  | succ t ih =>
    rcases ih (by omega) with ⟨hqt, hint, hwpt, hwt⟩
    have hjB : L ≤ L + t ∧ L + t ≤ R := by omega
    have hcell : ((detStep _ _ _ _ (m2oDelta M δM) x)^[t] c0).work 0 (L + t) =
        m2oTape cPrev L R (L + t) := by rw [hwt]; simp [hjB]
    simp only [m2oTape, hjB, and_self, ↓reduceIte] at hcell
    refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, hcell, m2oDelta]
      congr 1; funext i; simp [show L + ((t : ℤ) + 1) - 1 = L + t by omega]
    · rw [Function.iterate_succ_apply']; simp [detStep, hqt, hwpt, hcell, m2oDelta, hint]
    · rw [Function.iterate_succ_apply']; simp [detStep, hqt, hwpt, hcell, m2oDelta]; omega
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, hcell, m2oDelta]
      by_cases hjeq : j = L + t
      · subst hjeq; simp only [Function.update_self, hjB, and_self, ↓reduceIte,
          show L + t < L + ((t : ℤ) + 1) by omega, Nat.cast_add, Nat.cast_one, m2oMidCell]
        congr 1; apply Prod.ext <;> dsimp only <;> funext i
        · rw [hwork i]; by_cases h : cPrev.workPos i = L + t
          · simp [h]
          · simp [h, Function.update_of_ne (Ne.symm h)]
        · by_cases ht0 : t = 0
          · subst ht0; have := hL i; simp [show cPrev.workPos i ≠ L - 1 by omega]
          · have htpos : 0 < t := Nat.pos_of_ne_zero ht0; simp [htpos]
      · rw [Function.update_of_ne hjeq, hwt]
        by_cases hB : L ≤ j ∧ j ≤ R
        · simp only [hB, Nat.cast_add, Nat.cast_one]; split_ifs <;> first | rfl | omega
        · simp [hB]

private lemma m2o_swL_run {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} (cPrev cCur : M.Cfg x) (dW : Fin k → HeadMove)
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt)
    (L R' : ℤ) (hLR' : L ≤ R') (hPrevR' : ∀ i, cPrev.workPos i ≤ R')
    (hR' : ∀ i, cCur.workPos i ≤ R')
    (c0 : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).Cfg x)
    (hc0 : c0.q = .swL cCur.q dW (fun _ ↦ false) (fun _ ↦ none) ∧ c0.inPos = cCur.inPos ∧
      c0.workPos 0 = R' ∧
      ∀ j : ℤ, c0.work 0 j =
        if L ≤ j ∧ j ≤ R' then some (m2oMidCell cPrev cCur dW j) else none) :
    ∀ t ≤ (R' - L).toNat + 1,
      let step := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x
      let ct := step^[t] c0
      ct.q = .swL cCur.q dW
        (fun i ↦ decide (0 < t) && decide (cPrev.workPos i = R' - t + 1) && decide (dW i = .left))
        (fun i ↦ if R' - t < cCur.workPos i then cCur.work i (cCur.workPos i) else none) ∧
      ct.inPos = cCur.inPos ∧ ct.workPos 0 = R' - t ∧
      ∀ j : ℤ, ct.work 0 j =
        if L ≤ j ∧ j ≤ R' then
          if R' - t < j then m2oTape cCur L R' j else some (m2oMidCell cPrev cCur dW j)
        else none := by
  intro t ht; induction t with
  | zero =>
    refine ⟨?_, hc0.2.1, by simpa using hc0.2.2.1, fun j ↦ ?_⟩
    · rw [Function.iterate_zero_apply, hc0.1]; congr 1; funext i
      have := hR' i; simp [show ¬ R' < cCur.workPos i by omega]
    · rw [Function.iterate_zero_apply, hc0.2.2.2 j]; split_ifs <;> first | rfl | omega
  | succ t ih =>
    rcases ih (by omega) with ⟨hqt, hint, hwpt, hwt⟩
    have hjB : L ≤ R' - t ∧ R' - t ≤ R' := by omega
    have hcell : ((detStep _ _ _ _ (m2oDelta M δM) x)^[t] c0).work 0 (R' - t) =
        some (m2oMidCell cPrev cCur dW (R' - t)) := by rw [hwt]; simp [hjB]
    have hhd : ∀ i, (((decide (cPrev.workPos i = R' - t) && decide (dW i ≠ .right) ||
        decide (cPrev.workPos i = R' - t - 1) && decide (dW i = .right)) &&
        decide (dW i ≠ .left)) ||
        (decide (0 < t) && decide (cPrev.workPos i = R' - t + 1) && decide (dW i = .left))) =
        decide (cCur.workPos i = R' - t) := fun i ↦ by
      have hb := hR' i; have hpb := hPrevR' i; rw [hpos i]; apply Bool.eq_iff_iff.mpr
      cases dW i <;> simp only [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, reduceCtorEq,
        not_true_eq_false, not_false_eq_true, and_false, and_true, false_or, or_false] <;> omega
    refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, hcell, m2oDelta]
      have hsub : R' - ((t : ℤ) + 1) + 1 = R' - t := by omega
      congr 1
      · funext i; simp only [m2oMidCell, Nat.cast_add, Nat.cast_one, hsub]; cases dW i <;> simp
      · funext i; simp only [m2oMidCell, hhd i, Nat.cast_add, Nat.cast_one]
        by_cases h1 : cCur.workPos i = R' - t
        · simp [h1, show R' - ((t : ℤ) + 1) < R' - t by omega]
        · by_cases hgt : R' - t < cCur.workPos i
          · simp [h1, hgt, show R' - ((t : ℤ) + 1) < cCur.workPos i by omega]
          · simp [h1, hgt, show ¬ R' - ((t : ℤ) + 1) < cCur.workPos i by omega]
    · rw [Function.iterate_succ_apply']; simp [detStep, hqt, hwpt, hcell, m2oDelta, hint]
    · rw [Function.iterate_succ_apply']; simp [detStep, hqt, hwpt, hcell, m2oDelta]; omega
    · rw [Function.iterate_succ_apply']; simp only [detStep, hqt, hwpt, hcell, m2oDelta]
      by_cases hjeq : j = R' - t
      · subst hjeq; simp only [Function.update_self, hjB, and_self, ↓reduceIte,
          show R' - ((t : ℤ) + 1) < R' - t by omega, Nat.cast_add, Nat.cast_one, m2oTape,
          m2oMidCell]
        congr 1; exact Prod.ext rfl (funext hhd)
      · rw [Function.update_of_ne hjeq, hwt]
        by_cases hB : L ≤ j ∧ j ≤ R'
        · simp only [hB, Nat.cast_add, Nat.cast_one]; split_ifs <;> first | rfl | omega
        · simp [hB]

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

private lemma m2o_usesSpace {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} {S : ℕ} {c : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej}
      (by simp) (m2oDelta M δM)).Cfg x}
    (hwp : |c.workPos 0| ≤ (S : ℤ)) (hw : ∀ j : ℤ, (S : ℤ) < |j| → c.work 0 j = none) :
    (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).UsesSpaceAtMost
      S c := fun i ↦ by obtain rfl := Fin.eq_zero i; exact ⟨hwp, hw⟩

private lemma m2o_turnR {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} {cPrev cCur : M.Cfg x} {w' : Fin k → Option Γ} {dW : Fin k → HeadMove}
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    {L R : ℤ} (hLR : L ≤ R)
    (hPrevB : ∀ i, cPrev.workPos i ≤ R ∧ ∀ j, R < j → cPrev.work i j = none)
    (fB : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).Cfg x)
    (hfBq : fB.q = .swR cCur.q w' dW
      (fun i ↦ decide (cPrev.workPos i = R) && decide (dW i = .right)))
    (hfBin : fB.inPos = cCur.inPos) (hfBwp : fB.workPos 0 = R + 1)
    (hfBw : ∀ j : ℤ, fB.work 0 j =
      if L ≤ j ∧ j ≤ R then some (m2oMidCell cPrev cCur dW j) else none) :
    let R' : ℤ := if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R
    let fC := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x fB
    fC.q = .swL cCur.q dW (fun _ ↦ false) (fun _ ↦ none) ∧ fC.inPos = cCur.inPos ∧
      fC.workPos 0 = R' ∧ ∀ j : ℤ, fC.work 0 j =
        if L ≤ j ∧ j ≤ R' then some (m2oMidCell cPrev cCur dW j) else none := by
  have hnone : fB.work 0 (R + 1) = none := by rw [hfBw]; simp [show ¬ R + 1 ≤ R by omega]
  have hex : (∃ i, (decide (cPrev.workPos i = R) && decide (dW i = .right)) = true) ↔
      (∃ i, cPrev.workPos i = R ∧ dW i = .right) := by simp
  refine ⟨?_, ?_, ?_, fun j ↦ ?_⟩
  · simp only [detStep, hfBq, hfBwp, hnone, m2oDelta]; split_ifs <;> rfl
  · simp only [detStep, hfBq, hfBwp, hnone, m2oDelta, hfBin]; split_ifs <;> simp
  · simp only [detStep, hfBq, hfBwp, hnone, m2oDelta]
    by_cases h : ∃ i, cPrev.workPos i = R ∧ dW i = .right <;> simp [h]
  · simp only [detStep, hfBq, hfBwp, hnone, m2oDelta]
    by_cases h : ∃ i, cPrev.workPos i = R ∧ dW i = .right
    · simp only [hex.mpr h, h, ↓reduceIte]
      by_cases hjeq : j = R + 1
      · subst hjeq; simp only [Function.update_self, show L ≤ R + 1 ∧ R + 1 ≤ R + 1 by omega,
          and_self, ↓reduceIte, m2oMidCell]
        congr 1; apply Prod.ext <;> dsimp only <;> funext i
        · rw [hwork i, Function.update_of_ne (by have := (hPrevB i).1; omega)]
          exact ((hPrevB i).2 (R + 1) (by omega)).symm
        · have := (hPrevB i).1; simp [show cPrev.workPos i ≠ R + 1 by omega]
      · rw [Function.update_of_ne hjeq, hfBw]
        by_cases hB : L ≤ j ∧ j ≤ R
        · simp [hB, show L ≤ j ∧ j ≤ R + 1 by omega]
        · simp [hB, show ¬ (L ≤ j ∧ j ≤ R + 1) by omega]
    · simp only [mt hex.mp h, h, ↓reduceIte]
      by_cases hjeq : j = R + 1
      · subst hjeq; simp
      · rw [Function.update_of_ne hjeq, hfBw]

private lemma m2o_turnL {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} {cPrev cCur : M.Cfg x} {w' : Fin k → Option Γ} {dW : Fin k → HeadMove}
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    {L R' : ℤ} (hLR' : L ≤ R')
    (hPrevB : ∀ i, L ≤ cPrev.workPos i ∧ ∀ j, j < L → cPrev.work i j = none)
    (fD : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).Cfg x)
    (hfDq : fD.q = .swL cCur.q dW
      (fun i ↦ decide (cPrev.workPos i = L) && decide (dW i = .left))
      (fun i ↦ if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none))
    (hfDin : fD.inPos = cCur.inPos) (hfDwp : fD.workPos 0 = L - 1)
    (hfDw : ∀ j : ℤ, fD.work 0 j = if L ≤ j ∧ j ≤ R' then m2oTape cCur L R' j else none) :
    let L' : ℤ := if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L
    let f1 := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x fD
    f1.q = (if cCur.q ∈ M.accept then M2OQ.acc else if cCur.q ∈ M.reject then .rej
      else .ready cCur.q (fun i ↦ cCur.work i (cCur.workPos i))) ∧
      f1.inPos = cCur.inPos ∧ f1.workPos 0 = L' ∧ f1.work 0 = m2oTape cCur L' R' := by
  have hnone : fD.work 0 (L - 1) = none := by rw [hfDw]; simp [show ¬ L ≤ L - 1 by omega]
  have hex : (∃ i, (decide (cPrev.workPos i = L) && decide (dW i = .left)) = true) ↔
      (∃ i, cPrev.workPos i = L ∧ dW i = .left) := by simp
  have hnS : ∀ i, (if (decide (cPrev.workPos i = L) && decide (dW i = .left)) = true then none
      else if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none) =
      cCur.work i (cCur.workPos i) := by
    intro i; have hb := (hPrevB i).1; have hp := hpos i
    by_cases h : cPrev.workPos i = L ∧ dW i = .left
    · have hc : cCur.workPos i = L - 1 := by rw [hp, h.1, h.2, HeadMove.toInt_left]; omega
      simp only [h.1, h.2, hc, decide_true, Bool.and_self, ↓reduceIte]
      rw [hwork i, Function.update_of_ne (by rw [h.1]; omega)]
      exact ((hPrevB i).2 (L - 1) (by omega)).symm
    · have hgt : L - 1 < cCur.workPos i := by
        rw [hp]; cases hd : dW i
        · have hne : cPrev.workPos i ≠ L := fun heq ↦ h ⟨heq, hd⟩
          simp only [HeadMove.toInt_left]; omega
        · simp only [HeadMove.toInt_stay]; omega
        · simp only [HeadMove.toInt_right]; omega
      simp [h, hgt]
  refine ⟨?_, ?_, ?_, funext fun j ↦ ?_⟩
  · simp only [detStep, hfDq, hfDwp, hnone, m2oDelta]
    by_cases h : ∃ i, cPrev.workPos i = L ∧ dW i = .left
    · simp only [hex.mpr h, ↓reduceIte]; congr 2; congr 1; funext i; exact hnS i
    · simp only [mt hex.mp h, ↓reduceIte]; congr 2; congr 1; funext i
      have hi := hnS i; have hnot : ¬ (cPrev.workPos i = L ∧ dW i = .left) := fun hc ↦ h ⟨i, hc⟩
      simpa [hnot] using hi
  · simp only [detStep, hfDq, hfDwp, hnone, m2oDelta, hfDin]; split_ifs <;> simp
  · simp only [detStep, hfDq, hfDwp, hnone, m2oDelta]
    by_cases h : ∃ i, cPrev.workPos i = L ∧ dW i = .left <;> simp [h]
  · simp only [detStep, hfDq, hfDwp, hnone, m2oDelta, m2oTape]
    by_cases h : ∃ i, cPrev.workPos i = L ∧ dW i = .left
    · simp only [hex.mpr h, h, ↓reduceIte]
      by_cases hjeq : j = L - 1
      · subst hjeq; simp only [Function.update_self, show L - 1 ≤ L - 1 ∧ L - 1 ≤ R' by omega,
          and_self, ↓reduceIte]
        congr 1; apply Prod.ext <;> dsimp only <;> funext i
        · rw [hwork i, Function.update_of_ne (by have := (hPrevB i).1; omega)]
          exact ((hPrevB i).2 (L - 1) (by omega)).symm
        · have hb := (hPrevB i).1; rw [hpos i]; cases dW i <;> simp <;> omega
      · rw [Function.update_of_ne hjeq, hfDw]
        by_cases hB : L ≤ j ∧ j ≤ R'
        · simp [m2oTape, hB.1, hB.2, show L - 1 ≤ j ∧ j ≤ R' by omega]
        · simp only [hB, show ¬ (L - 1 ≤ j ∧ j ≤ R') by omega, ↓reduceIte]
    · simp only [mt hex.mp h, h, ↓reduceIte]
      by_cases hjeq : j = L - 1
      · subst hjeq; simp only [Function.update_self, show ¬ (L ≤ L - 1 ∧ L - 1 ≤ R') by omega,
          ↓reduceIte]
      · rw [Function.update_of_ne hjeq, hfDw]; split_ifs with hB
        · simp [m2oTape, hB]
        · rfl

private lemma m2o_sim_step {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} {cPrev cCur : M.Cfg x} {S : ℕ} {L R : ℤ}
    (hstep : M.Step x cPrev cCur)
    (hδ : ∀ w' dIn dW, M.trans cPrev.q (x[cPrev.inPos]?) (fun i ↦ cPrev.work i (cPrev.workPos i))
      cCur.q w' dIn dW → δM cPrev.q (x[cPrev.inPos]?) (fun i ↦ cPrev.work i (cPrev.workPos i)) =
        (cCur.q, w', dIn, dW))
    (hLR : -(S : ℤ) ≤ L ∧ L ≤ R ∧ R ≤ (S : ℤ))
    (hPrevB : ∀ i, L ≤ cPrev.workPos i ∧ cPrev.workPos i ≤ R ∧
      ∀ j, (j < L ∨ R < j) → cPrev.work i j = none)
    (hCurS : M.UsesSpaceAtMost S cCur)
    (f0 : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)).Cfg x)
    (hf0 : f0.q = .ready cPrev.q (fun i ↦ cPrev.work i (cPrev.workPos i)) ∧
      f0.inPos = cPrev.inPos ∧ f0.workPos 0 = L ∧ f0.work 0 = m2oTape cPrev L R) :
    ∃ (L' R' : ℤ) (m : ℕ) (f1 : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej}
        (by simp) (m2oDelta M δM)).Cfg x),
      -(S : ℤ) ≤ L' ∧ L' ≤ R' ∧ R' ≤ (S : ℤ) ∧ m ≤ 4 * S + 6 ∧
      (∀ i, L' ≤ cCur.workPos i ∧ cCur.workPos i ≤ R' ∧
        ∀ j, (j < L' ∨ R' < j) → cCur.work i j = none) ∧
      Relation.ReachesExact ((MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej}
        (by simp) (m2oDelta M δM)).StepWithinSpace x (S + 1)) m f0 f1 ∧
      f1.q = (if cCur.q ∈ M.accept then M2OQ.acc else if cCur.q ∈ M.reject then .rej
        else .ready cCur.q (fun i ↦ cCur.work i (cCur.workPos i))) ∧
      f1.inPos = cCur.inPos ∧ f1.workPos 0 = L' ∧ f1.work 0 = m2oTape cCur L' R' := by
  rcases hstep with ⟨_, _, w', dIn, dW, htr, hin, hpos, hwork⟩
  have hδeq := hδ w' dIn dW htr
  let step := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x
  let fA := step f0
  have hfA : fA.q = .swR cCur.q w' dW (fun _ ↦ false) ∧ fA.inPos = cCur.inPos ∧
      fA.workPos 0 = L ∧ fA.work 0 = m2oTape cPrev L R := by
    refine ⟨?_, ?_, ?_, funext fun j ↦ ?_⟩ <;> dsimp only [fA, step, detStep] <;> rw [hf0.1]
    · rw [hf0.2.1]; simp [m2oDelta, hδeq]; rfl
    · rw [hf0.2.1]; simp [m2oDelta, hδeq, hin]
    · simp [m2oDelta, hf0.2.2.1]
    · simp [m2oDelta, hf0.2.2.2]
  let nR := (R - L).toNat + 1
  have hswR := m2o_swR_run M δM cPrev cCur w' dW hwork L R hLR.2.1 (fun i ↦ (hPrevB i).1) fA hfA
  let fB := step^[nR] fA
  rcases hswR nR le_rfl with ⟨hfBq, hfBin, hfBwp, hfBw⟩
  have hfBq' : fB.q = .swR cCur.q w' dW
      (fun i ↦ decide (cPrev.workPos i = R) && decide (dW i = .right)) := by
    simpa [show L + (nR : ℤ) - 1 = R by omega, show 0 < nR by omega] using hfBq
  have hfBwp' : fB.workPos 0 = R + 1 := by simpa [show L + (nR : ℤ) = R + 1 by omega] using hfBwp
  have hfBw' : ∀ j, fB.work 0 j =
      if L ≤ j ∧ j ≤ R then some (m2oMidCell cPrev cCur dW j) else none := fun j ↦ by
    rw [hfBw j]; split_ifs <;> first | rfl | omega
  have hfC := m2o_turnR M δM hwork hLR.2.1 (fun i ↦ ⟨(hPrevB i).2.1, fun j hj ↦
    (hPrevB i).2.2 j (Or.inr hj)⟩) fB hfBq' hfBin hfBwp' hfBw'
  let R' : ℤ := if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R
  have hR'le : R' ≤ (S : ℤ) := by
    dsimp only [R']; split_ifs with h
    · rcases h with ⟨i, hi, hd⟩; have := le_of_abs_le (hCurS i).1; have hp := hpos i
      rw [hi, hd, HeadMove.toInt_right] at hp; omega
    · exact hLR.2.2
  have hCurR' : ∀ i, cCur.workPos i ≤ R' := fun i ↦ by
    have hb := (hPrevB i).2.1; rw [hpos i]; dsimp only [R']
    cases hd : dW i <;>
      simp only [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right] <;>
      split_ifs with h <;> first | omega | (by_contra hlt; exact h ⟨i, by omega, hd⟩)
  have hLR' : L ≤ R' := by dsimp only [R']; split_ifs <;> omega
  have hPrevR' : ∀ i, cPrev.workPos i ≤ R' := fun i ↦
    (hPrevB i).2.1.trans (by dsimp only [R']; split_ifs <;> omega)
  let fC := step fB; let nL := (R' - L).toNat + 1
  have hswL := m2o_swL_run M δM cPrev cCur dW hpos L R' hLR' hPrevR' hCurR' fC hfC
  let fD := step^[nL] fC
  rcases hswL nL le_rfl with ⟨hfDq, hfDin, hfDwp, hfDw⟩
  have hfDq' : fD.q = .swL cCur.q dW
      (fun i ↦ decide (cPrev.workPos i = L) && decide (dW i = .left))
      (fun i ↦ if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none) := by
    simpa [show R' - (nL : ℤ) + 1 = L by omega, show R' - (nL : ℤ) = L - 1 by omega,
      show 0 < nL by omega] using hfDq
  have hfDwp' : fD.workPos 0 = L - 1 := by simpa [show R' - (nL : ℤ) = L - 1 by omega] using hfDwp
  have hfDw' : ∀ j, fD.work 0 j = if L ≤ j ∧ j ≤ R' then m2oTape cCur L R' j else none := fun j ↦ by
    rw [hfDw j]; split_ifs <;> first | rfl | omega
  have hf1 := m2o_turnL M δM hpos hwork hLR' (fun i ↦ ⟨(hPrevB i).1, fun j hj ↦
    (hPrevB i).2.2 j (Or.inl hj)⟩) fD hfDq' hfDin hfDwp' hfDw'
  let L' : ℤ := if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L
  have hL'ge : -(S : ℤ) ≤ L' := by
    dsimp only [L']; split_ifs with h
    · rcases h with ⟨i, hi, hd⟩; have := neg_le_of_abs_le (hCurS i).1; have hp := hpos i
      rw [hi, hd, HeadMove.toInt_left] at hp; omega
    · exact hLR.1
  have hL'leR' : L' ≤ R' := by dsimp only [L', R']; split_ifs <;> omega
  have hCurL' : ∀ i, L' ≤ cCur.workPos i := fun i ↦ by
    have hb := (hPrevB i).1; rw [hpos i]; dsimp only [L']
    cases hd : dW i <;>
      simp only [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right] <;>
      split_ifs with h <;> first | omega | (by_contra hlt; exact h ⟨i, by omega, hd⟩)
  have hsp : ∀ {c : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej}
      (by simp) (m2oDelta M δM)).Cfg x}, |c.workPos 0| ≤ ((S + 1 : ℕ) : ℤ) →
      (∀ j : ℤ, ((S + 1 : ℕ) : ℤ) < |j| → c.work 0 j = none) →
      (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp)
        (m2oDelta M δM)).UsesSpaceAtMost (S + 1) c := fun h1 h2 ↦ m2o_usesSpace M δM h1 h2
  have hspBnd : ∀ (c : (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej}
      (by simp) (m2oDelta M δM)).Cfg x) (A B : ℤ),
      -(S : ℤ) - 1 ≤ c.workPos 0 → c.workPos 0 ≤ (S : ℤ) + 1 → -(S : ℤ) ≤ A → B ≤ (S : ℤ) →
      (∀ j : ℤ, ¬ (A ≤ j ∧ j ≤ B) → c.work 0 j = none) →
      (MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp)
        (m2oDelta M δM)).UsesSpaceAtMost (S + 1) c := fun c A B h1 h2 hA hB hw ↦
    hsp (c := c) (abs_le.mpr ⟨by omega, by omega⟩) (fun j hj ↦ hw j (by rw [lt_abs] at hj; omega))
  have hsp0 := hspBnd f0 L R (by linarith [hf0.2.2.1, hLR.1])
    (by linarith [hf0.2.2.1, hLR.2.1, hLR.2.2]) hLR.1 hLR.2.2
    (fun j hj ↦ by rw [hf0.2.2.2]; dsimp only [m2oTape]; simp only [hj, ↓reduceIte])
  have hspA := hspBnd fA L R (by linarith [hfA.2.2.1, hLR.1])
    (by linarith [hfA.2.2.1, hLR.2.1, hLR.2.2]) hLR.1 hLR.2.2
    (fun j hj ↦ by rw [hfA.2.2.2]; dsimp only [m2oTape]; simp only [hj, ↓reduceIte])
  have hspB := hspBnd fB L R (by linarith [hfBwp', hLR.1, hLR.2.1]) (by linarith [hfBwp', hLR.2.2])
    hLR.1 hLR.2.2 (fun j hj ↦ by rw [hfBw']; simp only [hj, ↓reduceIte])
  have hspC := hspBnd fC L R' (by dsimp only at hfC; linarith [hfC.2.2.1, hLR.1, hLR'])
    (by dsimp only at hfC; linarith [hfC.2.2.1, hR'le]) hLR.1 hR'le
    (fun j hj ↦ by
      dsimp only at hfC; rw [hfC.2.2.2]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj))
  have hspD := hspBnd fD L R' (by linarith [hfDwp', hLR.1]) (by linarith [hfDwp', hLR', hR'le])
    hLR.1 hR'le (fun j hj ↦ by rw [hfDw']; simp only [hj, ↓reduceIte])
  have hsp1 := hspBnd (step fD) L' R' (by dsimp only at hf1; linarith [hf1.2.2.1, hL'ge])
    (by dsimp only at hf1; linarith [hf1.2.2.1, hL'leR', hR'le]) hL'ge hR'le
    (fun j hj ↦ by
      dsimp only at hf1; rw [hf1.2.2.2]; dsimp only [m2oTape]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hj))
  have h1 := detStep_one hsp0 hspA (by rw [hf0.1]; rintro ⟨⟩) (by rw [hf0.1]; rintro ⟨⟩)
  have hnR_eq : (nR : ℤ) = R - L + 1 := by
    dsimp only [nR]; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (sub_nonneg.mpr hLR.2.1)]
  have hnL_eq : (nL : ℤ) = R' - L + 1 := by
    dsimp only [nL]; rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (sub_nonneg.mpr hLR')]
  have h2 := detStep_reachesExact (S := S + 1) (m := nR) (c := fA)
    (fun t ht ↦ by rcases hswR t (Nat.le_of_lt ht) with ⟨hq, _⟩; rw [hq]; constructor <;> rintro ⟨⟩)
    (fun t ht ↦ by
      rcases hswR t ht with ⟨_, _, hwp, hw⟩
      exact hspBnd (step^[t] fA) L R (by linarith [hwp, hLR.1, Int.natCast_nonneg t])
        (by linarith [hwp, hLR.2.2, Int.ofNat_le.mpr ht, hnR_eq])
        hLR.1 hLR.2.2 (fun j hj ↦ by rw [hw]; simp only [hj, ↓reduceIte]))
  have h3 := detStep_one hspB hspC (by rw [hfBq']; rintro ⟨⟩) (by rw [hfBq']; rintro ⟨⟩)
  have h4 := detStep_reachesExact (S := S + 1) (m := nL) (c := fC)
    (fun t ht ↦ by rcases hswL t (Nat.le_of_lt ht) with ⟨hq, _⟩; rw [hq]; constructor <;> rintro ⟨⟩)
    (fun t ht ↦ by
      rcases hswL t ht with ⟨_, _, hwp, hw⟩
      exact hspBnd (step^[t] fC) L R'
        (by linarith [hwp, hLR.1, Int.ofNat_le.mpr ht, hnL_eq])
        (by linarith [hwp, hR'le, Int.natCast_nonneg t])
        hLR.1 hR'le (fun j hj ↦ by rw [hw]; simp only [hj, ↓reduceIte]))
  have h5 := detStep_one hspD hsp1 (by rw [hfDq']; rintro ⟨⟩) (by rw [hfDq']; rintro ⟨⟩)
  have hnR_le : nR ≤ 2 * S + 1 :=
    Nat.add_le_add_right (Int.toNat_le.mpr (by push_cast; linarith [hLR.1, hLR.2.2])) 1
  have hnL_le : nL ≤ 2 * S + 1 :=
    Nat.add_le_add_right (Int.toNat_le.mpr (by push_cast; linarith [hLR.1, hR'le])) 1
  refine ⟨L', R', 1 + nR + 1 + nL + 1, step fD, hL'ge, hL'leR',
    hR'le, by linarith [hnR_le, hnL_le], fun i ↦ ⟨hCurL' i, hCurR' i, fun j hj ↦ ?_⟩,
    (((h1.trans h2).trans h3).trans h4).trans h5, hf1⟩
  rw [hwork i, Function.update_of_ne (by
    have := hPrevB i; dsimp only [L', R'] at hj; split_ifs at hj <;> omega)]
  exact (hPrevB i).2.2 j (by dsimp only [L', R'] at hj; split_ifs at hj <;> omega)

private lemma m2o_sim_run {k : ℕ} {αΓ : Type u} {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    (M : MultiTapeTM k αΓ Γ)
    (δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove))
    (hδ : ∀ q a w q' w' dIn dW, M.trans q a w q' w' dIn dW → δM q a w = (q', w', dIn, dW))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    {x : List αΓ} {S n : ℕ} {c : M.Cfg x}
    (hrun : Relation.ReachesExact (M.StepWithinSpace x S) n (M.initCfg x) c) :
    let F := MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)
    ∃ (L R : ℤ) (m : ℕ) (f : F.Cfg x),
      -(S : ℤ) ≤ L ∧ L ≤ R ∧ R ≤ (S : ℤ) ∧ m ≤ n * (4 * S + 6) + 1 ∧
      (∀ i, L ≤ c.workPos i ∧ c.workPos i ≤ R ∧ ∀ j, (j < L ∨ R < j) → c.work i j = none) ∧
      Relation.ReachesExact (F.StepWithinSpace x (S + 1)) m (F.initCfg x) f ∧
      f.q = (if c.q ∈ M.accept then M2OQ.acc else if c.q ∈ M.reject then .rej
        else .ready c.q (fun i ↦ c.work i (c.workPos i))) ∧
      f.inPos = c.inPos ∧ f.workPos 0 = L ∧ f.work 0 = m2oTape c L R := by
  induction n generalizing c with
  | zero =>
    have hc : c = M.initCfg x := ((Relation.reachesExact_zero _ _ _).mp hrun).symm
    subst hc
    let F := MultiTapeTM.ofDet (M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM)
    let f1 := detStep (Q := M2OQ k M.Q Γ) .init {.acc} {.rej} (by simp) (m2oDelta M δM) x
      (F.initCfg x)
    have hsp1 : F.UsesSpaceAtMost (S + 1) f1 := m2o_usesSpace M δM (by
      dsimp only [f1, F, detStep]; simp [m2oDelta]; omega)
      (fun j hj ↦ by
        dsimp only [f1, F, detStep]; simp only [MultiTapeTM.initCfg_work,
          MultiTapeTM.initCfg_workPos]
        rw [Function.update_of_ne (by intro h; rw [h] at hj; simp at hj; omega)])
    refine ⟨0, 0, 1, f1, by omega, le_rfl, by omega, by omega,
      fun _ ↦ ⟨by simp, by simp, fun _ _ ↦ rfl⟩,
      detStep_one (F.usesSpaceAtMost_initCfg _ _) hsp1 (by rintro ⟨⟩) (by rintro ⟨⟩),
      ?_, ?_, ?_, ?_⟩
    · dsimp only [f1, F, detStep]
      by_cases h1 : M.q₀ ∈ M.accept <;> by_cases h2 : M.q₀ ∈ M.reject <;>
        simp [m2oDelta, h1, h2] <;> rfl
    · dsimp only [f1, F, detStep]; simp [m2oDelta]
    · dsimp only [f1, F, detStep]; simp [m2oDelta]
    · funext j; dsimp only [f1, F, detStep, m2oTape]
      by_cases h0 : j = 0
      · subst h0; simp [m2oDelta]
      · simp only [MultiTapeTM.initCfg_work, MultiTapeTM.initCfg_workPos]
        rw [Function.update_of_ne h0]; simp [show ¬ (0 ≤ j ∧ j ≤ 0) by omega]
  | succ n ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp hrun with ⟨cPrev, hprev, ⟨_, hCurS, hstep⟩⟩
    rcases ih hprev with ⟨L, R, m0, f0, hL, hLR, hR, hm0, hPrevB, hr0, hfq, hfin, hfwp, hfw⟩
    have hf0q : f0.q = .ready cPrev.q (fun i ↦ cPrev.work i (cPrev.workPos i)) := by
      simp only [hfq, hstep.1, ↓reduceIte, hstep.2.1]; rfl
    rcases m2o_sim_step M δM hstep (fun w' dIn dW htr ↦ hδ _ _ _ _ _ _ _ htr)
      ⟨hL, hLR, hR⟩ hPrevB hCurS f0 ⟨hf0q, hfin, hfwp, hfw⟩ with
      ⟨L', R', ms, f1, hL', hLR', hR', hms, hCurB, hrs, hf1⟩
    refine ⟨L', R', m0 + ms, f1, hL', hLR', hR', ?_, hCurB, hr0.trans hrs, hf1⟩
    nlinarith

private lemma reachesExact_step_usesSpace_self {k : ℕ} {αΓ : Type u} {Γ : Type v}
    {M : MultiTapeTM k αΓ Γ} {x : List αΓ} {t : ℕ} {c : M.Cfg x}
    (h : Relation.ReachesExact (M.Step x) t (M.initCfg x) c) : M.UsesSpaceAtMost t c := by
  induction t generalizing c with
  | zero =>
    have hc := ((Relation.reachesExact_zero _ _ _).mp h).symm; subst hc
    exact M.usesSpaceAtMost_initCfg 0 x
  | succ t ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp h with ⟨c0, hp0, hs0⟩
    exact hs0.usesSpaceAtMost_succ (ih hp0)

/-- Any `t ≤ T`-step computation of a multi-tape machine stays within work space `T`. -/
theorem reachesExact_step_usesSpace {k : ℕ} {αΓ : Type u} {Γ : Type v}
    {M : MultiTapeTM k αΓ Γ} {x : List αΓ} {t T : ℕ} {c : M.Cfg x}
    (h : Relation.ReachesExact (M.Step x) t (M.initCfg x) c) (ht : t ≤ T) :
    Relation.ReachesExact (M.StepWithinSpace x T) t (M.initCfg x) c ∧ M.UsesSpaceAtMost T c := by
  induction t generalizing c with
  | zero =>
    have hc := ((Relation.reachesExact_zero _ _ _).mp h).symm; subst hc
    exact ⟨(Relation.reachesExact_zero _ _ _).mpr rfl, M.usesSpaceAtMost_initCfg T x⟩
  | succ t ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp h with ⟨cPrev, hp, hs⟩
    rcases ih hp (by omega) with ⟨hpS, hspPrev⟩
    have hspCur : M.UsesSpaceAtMost T c :=
      (hs.usesSpaceAtMost_succ (reachesExact_step_usesSpace_self hp)).mono ht
    exact ⟨(Relation.reachesExact_succ_right _ _ _ _).mpr ⟨cPrev, hpS, hspPrev, hspCur, hs⟩, hspCur⟩


/-- Every deterministic `k`-work-tape Turing machine over an arbitrary input alphabet `αΓ` and
finite work alphabet `Γ` is simulated by a deterministic `1`-work-tape machine
`MultiTapeTM.ofDet` in space `S + 1` and at most `n * (4 * S + 6) + 1` steps. -/
theorem exists_singleTapeDet_sim {k : ℕ} {αΓ : Type u} {Γ : Type} [Finite Γ]
    (M : MultiTapeTM k αΓ Γ) (hdet : M.IsDeterministic) :
    ∃ (Q1 Γ1 : Type) (_ : Fintype Q1) (_ : DecidableEq Q1)
      (_ : Fintype Γ1) (_ : DecidableEq Γ1) (q01 qAcc qRej : Q1)
      (hdisj : Disjoint ({qAcc} : Set Q1) {qRej})
      (δ1 : Q1 → Option αΓ → (Fin 1 → Option Γ1) →
        Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove)),
      q01 ≠ qAcc ∧ q01 ≠ qRej ∧
      ∀ {x : List αΓ} {S n : ℕ} {c : M.Cfg x},
        Relation.ReachesExact (M.StepWithinSpace x S) n (M.initCfg x) c →
        let F := MultiTapeTM.ofDet Q1 q01 {qAcc} {qRej} hdisj δ1
        ∃ (m : ℕ) (f : F.Cfg x),
          m ≤ n * (4 * S + 6) + 1 ∧
          Relation.ReachesExact (F.StepWithinSpace x (S + 1)) m (F.initCfg x) f ∧
          (c.q ∈ M.accept → f.q = qAcc) ∧ (c.q ∈ M.reject → f.q = qRej) := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  let δM : M.Q → Option αΓ → (Fin k → Option Γ) →
      M.Q × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove) := fun q a w ↦
    if h : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW then
      let q' := h.choose; let h1 := h.choose_spec
      let w' := h1.choose; let h2 := h1.choose_spec
      (q', w', h2.choose, h2.choose_spec.choose)
    else (q, w, .stay, fun _ ↦ .stay)
  have hδM : ∀ q a w q' w' dIn dW, M.trans q a w q' w' dIn dW → δM q a w = (q', w', dIn, dW) := by
    intro q a w q' w' dIn dW htr
    have hex : ∃ q' w' dIn dW, M.trans q a w q' w' dIn dW := ⟨q', w', dIn, dW, htr⟩
    simp only [δM, hex, ↓reduceDIte]
    have htr' := hex.choose_spec.choose_spec.choose_spec.choose_spec
    rcases hdet _ _ _ _ _ _ _ _ _ _ _ htr' htr with ⟨rfl, rfl, rfl, rfl⟩; rfl
  refine ⟨M2OQ k M.Q Γ, MultiCell k Γ, inferInstance, inferInstance, inferInstance, inferInstance,
    .init, .acc, .rej, by simp, m2oDelta M δM, by simp, by simp, ?_⟩
  intro x S n c hrun
  rcases m2o_sim_run M δM hδM hrun with ⟨_, _, m, f, _, _, _, hm, _, hr, hfq, _, _, _⟩
  refine ⟨m, f, hm, hr, fun ha ↦ ?_, fun hrj ↦ ?_⟩
  · rw [hfq, ite_eq_left ha]
  · have hna : c.q ∉ M.accept := Set.disjoint_right.mp M.disjoint_accept_reject hrj
    rw [hfq, ite_eq_right hna, ite_eq_left hrj]

end PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman

namespace PaperLib.Computability.SchaeferHolantKernel

/-- Compatibility alias for
`PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.reachesExact_step_usesSpace`. -/
theorem reachesExact_step_usesSpace {k : ℕ} {αΓ : Type u} {Γ : Type v}
    {M : MultiTapeTM k αΓ Γ} {x : List αΓ} {t T : ℕ} {c : M.Cfg x}
    (h : Relation.ReachesExact (M.Step x) t (M.initCfg x) c) (ht : t ≤ T) :
    Relation.ReachesExact (M.StepWithinSpace x T) t (M.initCfg x) c ∧ M.UsesSpaceAtMost T c :=
  TuringMachine.TimeSpaceSavitchImmerman.reachesExact_step_usesSpace h ht

/-- Compatibility Boolean-input specialization of
`PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.exists_singleTapeDet_sim`. -/
theorem exists_singleTapeDet_sim {k : ℕ} {Γ : Type} [Finite Γ]
    (M : MultiTapeTM k Bool Γ) (hdet : M.IsDeterministic) :
    ∃ (Q1 Γ1 : Type) (_ : Fintype Q1) (_ : DecidableEq Q1)
      (_ : Fintype Γ1) (_ : DecidableEq Γ1) (q01 qAcc qRej : Q1)
      (hdisj : Disjoint ({qAcc} : Set Q1) {qRej})
      (δ1 : Q1 → Option Bool → (Fin 1 → Option Γ1) →
        Q1 × (Fin 1 → Option Γ1) × HeadMove × (Fin 1 → HeadMove)),
      q01 ≠ qAcc ∧ q01 ≠ qRej ∧
      ∀ {x : List Bool} {S n : ℕ} {c : M.Cfg x},
        Relation.ReachesExact (M.StepWithinSpace x S) n (M.initCfg x) c →
        let F := MultiTapeTM.ofDet Q1 q01 {qAcc} {qRej} hdisj δ1
        ∃ (m : ℕ) (f : F.Cfg x),
          m ≤ n * (4 * S + 6) + 1 ∧
          Relation.ReachesExact (F.StepWithinSpace x (S + 1)) m (F.initCfg x) f ∧
          (c.q ∈ M.accept → f.q = qAcc) ∧ (c.q ∈ M.reject → f.q = qRej) :=
  TuringMachine.TimeSpaceSavitchImmerman.exists_singleTapeDet_sim M hdet

end PaperLib.Computability.SchaeferHolantKernel
