module

public import PaperLib.Computability.Complexity.SpaceComplexity
public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Linear Space Compression

Formalization under standard Lean axioms of nondeterministic linear space compression
(`exists_nondet_spaceTM_compress`), compressing any `k`-work-tape `MultiTapeTM k αΓ Γ` over finite
`Γ` running in space `c * S + d` into a single-work-tape `SpaceTM αΓ` running in exact space `S`,
preserving determinism and unbounded acceptance/rejection soundness.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.exists_nondet_spaceTM_compress`: two-stage
  multi-tape-to-single-tape and block-packing linear space compression.

## References

- R. E. Stearns, J. Hartmanis, and P. M. Lewis, *Hierarchies of memory limited computations*,
  IEEE Conf. Record Switching Circuit Theory and Logical Design (1965), 179–190,
  doi:10.1109/FOCS.1965.11.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: Nondeterministic Linear Space Compression -/

section Stage1

variable {k n : ℕ} {αΓ : Type}

private instance instFintypeHeadMoveNondet : Fintype HeadMove :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i ↦ match i.val with | 0 => .left | 1 => .stay | _ => .right,
     fun d ↦ match d with | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2,
       by omega⟩,
     fun i ↦ by fin_cases i <;> rfl, fun d ↦ by cases d <;> rfl⟩

private def reindexMultiTapeTM {Γ : Type v} (e : Γ ≃ Fin n)
    (M : MultiTapeTM k αΓ Γ) : MultiTapeTM k αΓ (Fin n) where
  Q := M.Q; qFin := M.qFin; qDec := M.qDec; q₀ := M.q₀
  accept := M.accept; reject := M.reject; disjoint_accept_reject := M.disjoint_accept_reject
  transSet q a w := { t | M.trans q a (fun i ↦ (w i).map e.symm) t.1
    (fun i ↦ (t.2.1 i).map e.symm) t.2.2.1 t.2.2.2 }

private lemma reindexMultiTapeTM_isDeterministic {Γ : Type v} (e : Γ ≃ Fin n)
    {M : MultiTapeTM k αΓ Γ} (hdet : M.IsDeterministic) :
    (reindexMultiTapeTM e M).IsDeterministic := by
  intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  rcases hdet q a (fun i ↦ (w i).map e.symm) q₁ (fun i ↦ (w₁ i).map e.symm) dIn₁ dW₁
      q₂ (fun i ↦ (w₂ i).map e.symm) dIn₂ dW₂ h₁ h₂ with ⟨hq, hw, hdin, hdw⟩
  exact ⟨hq, funext fun i ↦ by simpa using congrArg (Option.map e) (congrFun hw i), hdin, hdw⟩

private def reindexCfg {Γ : Type v} (e : Γ ≃ Fin n)
    (M : MultiTapeTM k αΓ Γ) {x : List αΓ} (c : M.Cfg x) : (reindexMultiTapeTM e M).Cfg x :=
  ⟨c.q, c.inPos, c.inPos_le, fun i j ↦ (c.work i j).map e, c.workPos⟩

private def unreindexCfg {Γ : Type v} (e : Γ ≃ Fin n)
    (M : MultiTapeTM k αΓ Γ) {x : List αΓ} (c : (reindexMultiTapeTM e M).Cfg x) : M.Cfg x :=
  ⟨c.q, c.inPos, c.inPos_le, fun i j ↦ (c.work i j).map e.symm, c.workPos⟩

private lemma reindexMultiTapeTM_bridges {Γ : Type v} (e : Γ ≃ Fin n)
    (M : MultiTapeTM k αΓ Γ) :
    (∀ S x, (M.AcceptsInSpace S x → (reindexMultiTapeTM e M).AcceptsInSpace S x) ∧
      (M.RejectsInSpace S x → (reindexMultiTapeTM e M).RejectsInSpace S x)) ∧
    (∀ x, ((reindexMultiTapeTM e M).Accepts x → M.Accepts x) ∧
      ((reindexMultiTapeTM e M).Rejects x → M.Rejects x)) := by
  have hi₁ : ∀ x, reindexCfg e M (M.initCfg x) = (reindexMultiTapeTM e M).initCfg x :=
    fun _ ↦ MultiTapeTM.Cfg.ext rfl rfl (by funext _ _; rfl) rfl
  have hi₂ : ∀ x, unreindexCfg e M ((reindexMultiTapeTM e M).initCfg x) = M.initCfg x :=
    fun _ ↦ MultiTapeTM.Cfg.ext rfl rfl (by funext _ _; rfl) rfl
  have hs₁ : ∀ {S x} {c₁ c₂ : M.Cfg x}, M.StepWithinSpace x S c₁ c₂ →
      (reindexMultiTapeTM e M).StepWithinSpace x S (reindexCfg e M c₁) (reindexCfg e M c₂) := by
    rintro S x c₁ c₂ ⟨hS1, hS2, hna, hnr, w', dIn, dW, htr, hin, hpos, hw⟩
    refine ⟨fun i ↦ ⟨(hS1 i).1, fun j hj ↦ by simp [reindexCfg, (hS1 i).2 j hj]⟩,
      fun i ↦ ⟨(hS2 i).1, fun j hj ↦ by simp [reindexCfg, (hS2 i).2 j hj]⟩,
      hna, hnr, fun i ↦ (w' i).map e, dIn, dW, ?_, hin, hpos, fun i ↦ funext fun j ↦ ?_⟩
    · change M.trans c₁.q (x[c₁.inPos]?) (fun i ↦ ((c₁.work i (c₁.workPos i)).map e).map e.symm)
        c₂.q (fun i ↦ ((w' i).map e).map e.symm) dIn dW
      simpa [Option.map_map] using htr
    · simp only [reindexCfg, hw i]; by_cases hj : j = c₁.workPos i <;> simp [Function.update, hj]
  have hs₂ : ∀ {x} {c₁ c₂ : (reindexMultiTapeTM e M).Cfg x}, (reindexMultiTapeTM e M).Step x c₁ c₂ →
      M.Step x (unreindexCfg e M c₁) (unreindexCfg e M c₂) := by
    rintro x c₁ c₂ ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hw⟩
    refine ⟨hna, hnr, fun i ↦ (w' i).map e.symm, dIn, dW, htr, hin, hpos, fun i ↦ funext fun j ↦ ?_⟩
    simp only [unreindexCfg, hw i]; by_cases hj : j = c₁.workPos i <;> simp [Function.update, hj]
  exact ⟨fun S x ↦ ⟨fun ⟨c, hr, ha⟩ ↦ ⟨reindexCfg e M c,
      hi₁ x ▸ Relation.ReflTransGen.lift (reindexCfg e M) (fun _ _ ↦ hs₁) _ _ hr, ha⟩,
    fun ⟨c, hr, hrj⟩ ↦ ⟨reindexCfg e M c,
      hi₁ x ▸ Relation.ReflTransGen.lift (reindexCfg e M) (fun _ _ ↦ hs₁) _ _ hr, hrj⟩⟩,
    fun x ↦ ⟨fun ⟨c, hr, ha⟩ ↦ ⟨unreindexCfg e M c,
      hi₂ x ▸ Relation.ReflTransGen.lift (unreindexCfg e M) (fun _ _ ↦ hs₂) _ _ hr, ha⟩,
    fun ⟨c, hr, hrj⟩ ↦ ⟨unreindexCfg e M c,
      hi₂ x ▸ Relation.ReflTransGen.lift (unreindexCfg e M) (fun _ _ ↦ hs₂) _ _ hr, hrj⟩⟩⟩

private abbrev S1Cell (k n : ℕ) : Type := (Fin k → Option (Fin n)) × (Fin k → Bool)

private inductive S1Q (k n : ℕ) (Q : Type) : Type
  | init | ready (q : Q) (syms : Fin k → Option (Fin n))
  | swR (q' : Q) (w' : Fin k → Option (Fin n)) (dW : Fin k → HeadMove) (cR : Fin k → Bool)
  | swL (q' : Q) (dW : Fin k → HeadMove) (cL : Fin k → Bool) (nS : Fin k → Option (Fin n))
  | acc | rej deriving DecidableEq

private instance instFintypeS1Q (Q : Type) [Fintype Q] : Fintype (S1Q k n Q) :=
  Fintype.ofEquiv (Unit ⊕ (Q × (Fin k → Option (Fin n))) ⊕
      (Q × (Fin k → Option (Fin n)) × (Fin k → HeadMove) × (Fin k → Bool)) ⊕
      (Q × (Fin k → HeadMove) × (Fin k → Bool) × (Fin k → Option (Fin n))) ⊕ Bool)
    ⟨fun x ↦ match x with
      | .inl () => .init | .inr (.inl (q, s)) => .ready q s
      | .inr (.inr (.inl (q, w, d, c))) => .swR q w d c
      | .inr (.inr (.inr (.inl (q, d, c, s)))) => .swL q d c s
      | .inr (.inr (.inr (.inr true))) => .acc | .inr (.inr (.inr (.inr false))) => .rej,
     fun x ↦ match x with
      | .init => .inl () | .ready q s => .inr (.inl (q, s))
      | .swR q w d c => .inr (.inr (.inl (q, w, d, c)))
      | .swL q d c s => .inr (.inr (.inr (.inl (q, d, c, s))))
      | .acc => .inr (.inr (.inr (.inr true))) | .rej => .inr (.inr (.inr (.inr false))),
     fun x ↦ by rcases x with ⟨⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | (_ | _) <;> rfl,
     fun x ↦ by cases x <;> rfl⟩

private def s1Trans (M : MultiTapeTM k αΓ (Fin n))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    (q : S1Q k n M.Q) (a : Option αΓ) (w : Option (S1Cell k n))
    (q₂ : S1Q k n M.Q) (w₂ : Option (S1Cell k n)) (dIn dW₁ : HeadMove) : Prop :=
  match q, w with
  | .init, none => q₂ = (if M.q₀ ∈ M.accept then S1Q.acc else if M.q₀ ∈ M.reject then .rej
      else .ready M.q₀ (fun _ ↦ none)) ∧
    w₂ = some (fun _ ↦ none, fun _ ↦ true) ∧ dIn = .stay ∧ dW₁ = .stay
  | .ready mq syms, some cell => ∃ (q' : M.Q) (w' : Fin k → Option (Fin n)) (dW : Fin k → HeadMove),
      M.trans mq a syms q' w' dIn dW ∧ q₂ = .swR q' w' dW (fun _ ↦ false) ∧
      w₂ = some cell ∧ dW₁ = .stay
  | .swR q' w' dW cR, some (sym, hd) =>
    q₂ = .swR q' w' dW (fun i ↦ hd i && decide (dW i = .right)) ∧
      w₂ = some (fun i ↦ if hd i then w' i else sym i,
        fun i ↦ (hd i && decide (dW i ≠ .right)) || cR i) ∧ dIn = .stay ∧ dW₁ = .right
  | .swR q' _ dW cR, none =>
    if ∃ i, cR i = true then q₂ = .swL q' dW (fun _ ↦ false) (fun _ ↦ none) ∧
      w₂ = some (fun _ ↦ none, cR) ∧ dIn = .stay ∧ dW₁ = .stay
    else q₂ = .swL q' dW (fun _ ↦ false) (fun _ ↦ none) ∧ w₂ = none ∧ dIn = .stay ∧ dW₁ = .left
  | .swL q' dW cL nS, some (sym, hd) =>
    let hd' := fun i ↦ (hd i && decide (dW i ≠ .left)) || cL i
    q₂ = .swL q' dW (fun i ↦ hd i && decide (dW i = .left))
      (fun i ↦ if hd' i then sym i else nS i) ∧ w₂ = some (sym, hd') ∧ dIn = .stay ∧ dW₁ = .left
  | .swL q' _ cL nS, none =>
    if ∃ i, cL i = true then q₂ = (if q' ∈ M.accept then S1Q.acc else if q' ∈ M.reject then .rej
        else .ready q' (fun i ↦ if cL i then none else nS i)) ∧
      w₂ = some (fun _ ↦ none, cL) ∧ dIn = .stay ∧ dW₁ = .stay
    else q₂ = (if q' ∈ M.accept then S1Q.acc else if q' ∈ M.reject then .rej else .ready q' nS) ∧
      w₂ = none ∧ dIn = .stay ∧ dW₁ = .right
  | _, _ => False

@[reducible] private def s1Machine (M : MultiTapeTM k αΓ (Fin n))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)] : SpaceTM αΓ where
  Q := S1Q k n M.Q; qFin := inferInstance; qDec := inferInstance
  W := S1Cell k n; wFin := inferInstance; wDec := inferInstance
  q₀ := .init; accept := {.acc}; reject := {.rej}; disjoint_accept_reject := by simp
  transSet q a w := {t | s1Trans M q a w t.1 t.2.1 t.2.2.1 t.2.2.2}

private lemma s1Machine_isDeterministic (M : MultiTapeTM k αΓ (Fin n))
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ M.reject)]
    (hdet : M.IsDeterministic) : (s1Machine M).IsDeterministic := by
  rw [SpaceTM.isDeterministic_iff]; intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  change s1Trans M q a w q₁ w₁ dIn₁ dW₁ at h₁
  change s1Trans M q a w q₂ w₂ dIn₂ dW₂ at h₂
  cases q <;> cases w <;>
    first | exact False.elim h₁ |
      (rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl,
        rfl, rfl⟩) |
      (dsimp only [s1Trans] at h₁ h₂; split_ifs at h₁ h₂ <;>
        · rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl,
          rfl, rfl⟩) |
      (rcases h₁ with ⟨_, _, _, ht₁, rfl, rfl, rfl⟩; rcases h₂ with ⟨_, _, _, ht₂, rfl, rfl, rfl⟩
       rcases hdet _ _ _ _ _ _ _ _ _ _ _ ht₁ ht₂ with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl,
         rfl⟩)

private def s1Cell {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    (c : M.Cfg x) (j : ℤ) : S1Cell k n := (fun i ↦ c.work i j, fun i ↦ decide (c.workPos i = j))

private def s1Tape {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    (c : M.Cfg x) (L R j : ℤ) : Option (S1Cell k n) :=
  if L ≤ j ∧ j ≤ R then some (s1Cell c j) else none

private def s1MidCell {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    (cPrev cCur : M.Cfg x) (dW : Fin k → HeadMove) (j : ℤ) : S1Cell k n :=
  (fun i ↦ cCur.work i j, fun i ↦ (decide (cPrev.workPos i = j) && decide (dW i ≠ .right)) ||
    (decide (cPrev.workPos i = j - 1) && decide (dW i = .right)))

private def InInterval {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    (c : M.Cfg x) (L R : ℤ) : Prop :=
  L ≤ R ∧ ∀ i, L ≤ c.workPos i ∧ c.workPos i ≤ R ∧ ∀ j, (j < L ∨ R < j) → c.work i j = none

private lemma inInterval_step (M : MultiTapeTM k αΓ (Fin n)) {x : List αΓ}
    {cPrev cCur : M.Cfg x} {w' : Fin k → Option (Fin n)} {dW : Fin k → HeadMove} {L R : ℤ}
    (hI : InInterval cPrev L R)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt) :
    InInterval cCur (if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L)
      (if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R) := by
  have hLR := hI.1; refine ⟨by split_ifs <;> omega, fun i ↦ ⟨?_, ?_, fun j hj ↦ ?_⟩⟩
  · have := (hI.2 i).1; rw [hpos i]; cases hd : dW i <;> simp only [HeadMove.toInt_left,
      HeadMove.toInt_stay, HeadMove.toInt_right] <;> split_ifs with h <;> first | omega |
      (by_contra; exact h ⟨i, by omega, hd⟩)
  · have := (hI.2 i).2.1; rw [hpos i]; cases hd : dW i <;> simp only [HeadMove.toInt_left,
      HeadMove.toInt_stay, HeadMove.toInt_right] <;> split_ifs with h <;> first | omega |
      (by_contra; exact h ⟨i, by omega, hd⟩)
  · rw [hwork i, Function.update_of_ne (by have := hI.2 i; split_ifs at hj <;> omega)]
    exact (hI.2 i).2.2 j (by split_ifs at hj <;> omega)

private lemma s1MidCell_hd_swL {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    {cPrev cCur : M.Cfg x} {dW : Fin k → HeadMove} {R' j : ℤ}
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt)
    (hPrevR' : ∀ i, cPrev.workPos i ≤ R') (hR' : ∀ i, cCur.workPos i ≤ R') (_ : j ≤ R') :
    (fun i ↦ ((s1MidCell cPrev cCur dW j).2 i && decide (dW i ≠ .left)) ||
      (decide (cPrev.workPos i = j + 1) && decide (dW i = .left))) =
      fun i ↦ decide (cCur.workPos i = j) := by
  funext i; have := hR' i; have := hPrevR' i; rw [hpos i]; dsimp only [s1MidCell]
  apply Bool.eq_iff_iff.mpr; cases dW i <;> simp only [HeadMove.toInt_left, HeadMove.toInt_stay,
    HeadMove.toInt_right, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, reduceCtorEq,
    not_true_eq_false, not_false_eq_true, and_false, and_true, false_or, or_false] <;> omega

private lemma s1_swR_none_work {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    {cPrev cCur : M.Cfg x} {w' : Fin k → Option (Fin n)} {dW : Fin k → HeadMove} {L R : ℤ}
    (hI : InInterval cPrev L R)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    (work : ℤ → Option (S1Cell k n))
    (hw : ∀ j : ℤ, work j = if L ≤ j ∧ j ≤ R then some (s1MidCell cPrev cCur dW j) else none) :
    let R' := if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R
    let cR := fun i ↦ decide (cPrev.workPos i = R) && decide (dW i = .right)
    ∀ j : ℤ, Function.update work (R + 1)
        (if ∃ i, cR i = true then some (fun _ ↦ none, cR) else none) j =
      if L ≤ j ∧ j ≤ R' then some (s1MidCell cPrev cCur dW j) else none := by
  intro R' cR j; have hLR := hI.1; by_cases h : ∃ i, cPrev.workPos i = R ∧ dW i = .right
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [cR] using h)),
      show R' = R + 1 from ite_eq_left_of_eq_true _ _ (eq_true h)]
    by_cases hjeq : j = R + 1
    · subst hjeq; simp only [Function.update_self, show L ≤ R + 1 ∧ R + 1 ≤ R + 1 by omega,
        and_self, ↓reduceIte, s1MidCell]
      refine congrArg some (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · dsimp only; rw [hwork i, Function.update_of_ne (by have := (hI.2 i).2.1; omega)]
        exact ((hI.2 i).2.2 (R + 1) (Or.inr (by omega))).symm
      · have := (hI.2 i).2.1; simp [cR, show cPrev.workPos i ≠ R + 1 by omega]
    · rw [Function.update_of_ne hjeq, hw j]; by_cases hBj : L ≤ j ∧ j ≤ R
      · simp [hBj, show L ≤ j ∧ j ≤ R + 1 by omega]
      · simp [hBj, show ¬ (L ≤ j ∧ j ≤ R + 1) by omega]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [cR] using h)),
      show R' = R from ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases hjeq : j = R + 1
    · subst hjeq; simp [show ¬ R + 1 ≤ R by omega]
    · rw [Function.update_of_ne hjeq, hw j]

private lemma s1_swL_none_res {M : MultiTapeTM k αΓ (Fin n)} {x : List αΓ}
    {cPrev cCur : M.Cfg x} {w' : Fin k → Option (Fin n)} {dW : Fin k → HeadMove} {L R' : ℤ}
    (hLR' : L ≤ R') (hPrevL : ∀ i, L ≤ cPrev.workPos i ∧ ∀ j, j < L → cPrev.work i j = none)
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    (work : ℤ → Option (S1Cell k n))
    (hw : ∀ j : ℤ, work j = if L ≤ j ∧ j ≤ R' then s1Tape cCur L R' j else none) :
    let L' := if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L
    let cL := fun i ↦ decide (cPrev.workPos i = L) && decide (dW i = .left)
    let nS := fun i ↦ if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none
    (if ∃ i, cL i = true then (fun i ↦ if cL i then none else nS i) else nS) =
      (fun i ↦ cCur.work i (cCur.workPos i)) ∧
    Function.update work (L - 1)
      (if ∃ i, cL i = true then some (fun _ ↦ none, cL) else none) = s1Tape cCur L' R' := by
  intro L' cL nS
  have hnS : ∀ i, (if cL i = true then none else nS i) = cCur.work i (cCur.workPos i) := fun i ↦ by
    have hb := (hPrevL i).1; have hp := hpos i
    by_cases h : cPrev.workPos i = L ∧ dW i = .left
    · have hc : cCur.workPos i = L - 1 := by rw [hp, h.1, h.2, HeadMove.toInt_left]; omega
      simp only [cL, h.1, h.2, hc, decide_true, Bool.and_self, ↓reduceIte]
      rw [hwork i, Function.update_of_ne (by rw [h.1]; omega)]
      exact ((hPrevL i).2 (L - 1) (by omega)).symm
    · have hgt : L - 1 < cCur.workPos i := by
        rw [hp]; cases hd : dW i <;>
          simp only [HeadMove.toInt_left, HeadMove.toInt_stay, HeadMove.toInt_right] <;>
          first | omega | (have : cPrev.workPos i ≠ L := fun heq ↦ h ⟨heq, hd⟩; omega)
      simp only [show cL i = false from Bool.eq_false_iff.mpr fun hc ↦ by
        simp only [cL, Bool.and_eq_true, decide_eq_true_eq] at hc; exact h hc,
        Bool.false_eq_true, ↓reduceIte, nS, hgt]
  refine ⟨?_, funext fun j ↦ ?_⟩
  · split_ifs with h
    · exact funext hnS
    · exact funext fun i ↦ by
        simpa [show cL i = false from Bool.eq_false_iff.mpr fun hc ↦ h ⟨i, hc⟩] using hnS i
  by_cases h : ∃ i, cPrev.workPos i = L ∧ dW i = .left
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [cL] using h)),
      show L' = L - 1 from ite_eq_left_of_eq_true _ _ (eq_true h)]
    by_cases hjeq : j = L - 1
    · subst hjeq; simp only [Function.update_self, s1Tape, show L - 1 ≤ L - 1 ∧ L - 1 ≤ R' by omega,
        and_self, ↓reduceIte, s1Cell]
      refine congrArg some (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · dsimp only; rw [hwork i, Function.update_of_ne (by have := (hPrevL i).1; omega)]
        exact ((hPrevL i).2 (L - 1) (by omega)).symm
      · dsimp only; have := (hPrevL i).1; rw [hpos i]; simp only [cL]; cases dW i <;> simp <;> omega
    · rw [Function.update_of_ne hjeq, hw j]; by_cases hBj : L ≤ j ∧ j ≤ R'
      · simp [hBj, s1Tape, show L - 1 ≤ j ∧ j ≤ R' by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hBj)]
        dsimp only [s1Tape]; exact (ite_eq_right_of_eq_false _ _ (eq_false (by omega))).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [cL] using h)),
      show L' = L from ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases hjeq : j = L - 1
    · subst hjeq; simp [s1Tape, show ¬ L ≤ L - 1 by omega]
    · rw [Function.update_of_ne hjeq, hw j]; by_cases hBj : L ≤ j ∧ j ≤ R' <;> simp [hBj, s1Tape]

private def s1CfgStep {M : MultiTapeTM k αΓ (Fin n)} [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} (c : (s1Machine M).Cfg x)
    (q' : S1Q k n M.Q) (w' : Option (S1Cell k n)) (dIn dW : HeadMove) : (s1Machine M).Cfg x :=
  ⟨q', dIn.moveNat c.inPos x.length, HeadMove.moveNat_le c.inPos_le _,
    Function.update c.work c.workPos w', c.workPos + dW.toInt⟩

private lemma s1_stepWithin_mk (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {S : ℕ} {c : (s1Machine M).Cfg x} {A B : ℤ}
    {q' : S1Q k n M.Q} {w' : Option (S1Cell k n)} {dIn dW : HeadMove}
    (hSA : -(S : ℤ) ≤ A) (hSB : B ≤ (S : ℤ))
    (hc1 : -(S : ℤ) - 1 ≤ c.workPos ∧ c.workPos ≤ (S : ℤ) + 1)
    (hc2 : -(S : ℤ) - 1 ≤ c.workPos + dW.toInt ∧ c.workPos + dW.toInt ≤ (S : ℤ) + 1)
    (hw1 : ∀ j, ¬ (A ≤ j ∧ j ≤ B) → c.work j = none) (hna : c.q ≠ .acc) (hnr : c.q ≠ .rej)
    (htr : s1Trans M c.q (x[c.inPos]?) (c.work c.workPos) q' w' dIn dW) :
    (s1Machine M).StepWithinSpace x (S + 1) c (s1CfgStep c q' w' dIn dW) :=
  SpaceTM.stepWithinSpace_iff.mpr
    ⟨SpaceTM.usesSpaceAtMost_iff.mpr ⟨abs_le.mpr ⟨by omega, by omega⟩,
       fun j hj ↦ hw1 j (by rw [lt_abs] at hj; omega)⟩,
     SpaceTM.usesSpaceAtMost_iff.mpr ⟨abs_le.mpr ⟨by dsimp [s1CfgStep]; omega,
       by dsimp [s1CfgStep]; omega⟩, fun j hj ↦ by
         have hne : j ≠ c.workPos := fun h ↦ by subst h; rw [lt_abs] at hj; omega
         dsimp only [s1CfgStep]
         rw [Function.update_of_ne hne, hw1 j (by rw [lt_abs] at hj; omega)]⟩,
     SpaceTM.step_iff.mpr ⟨by simpa [s1Machine] using hna, by simpa [s1Machine] using hnr,
       w', dIn, dW, htr, rfl, rfl, rfl⟩⟩

private lemma s1_swR_run (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {S : ℕ} (cPrev cCur : M.Cfg x)
    (w' : Fin k → Option (Fin n)) (dW : Fin k → HeadMove) (L R : ℤ) (hSA : -(S : ℤ) ≤ L)
    (hSB : R ≤ (S : ℤ)) (hI : InInterval cPrev L R)
    (hwork : ∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i))
    (f0 : (s1Machine M).Cfg x) (hf0 : f0.q = .swR cCur.q w' dW (fun _ ↦ false) ∧
      f0.inPos = cCur.inPos ∧ f0.workPos = L ∧ f0.work = s1Tape cPrev L R) :
    ∀ t ≤ (R - L).toNat + 1, ∃ ft : (s1Machine M).Cfg x,
      Relation.ReflTransGen ((s1Machine M).StepWithinSpace x (S + 1)) f0 ft ∧
      ft.q = .swR cCur.q w' dW
        (fun i ↦ decide (cPrev.workPos i = L + t - 1) && decide (dW i = .right)) ∧
      ft.inPos = cCur.inPos ∧ ft.workPos = L + t ∧
      ∀ j : ℤ, ft.work j = if L ≤ j ∧ j ≤ R then
        if j < L + t then some (s1MidCell cPrev cCur dW j) else s1Tape cPrev L R j else none := by
  intro t ht; have hLR := hI.1; induction t with
  | zero =>
    refine ⟨f0, .refl, ?_, hf0.2.1, by simpa using hf0.2.2.1, fun j ↦ by
      rw [hf0.2.2.2]; simp only [s1Tape]; split_ifs <;> first | rfl | omega⟩
    rw [hf0.1]; congr 1; funext i; have := (hI.2 i).1; simp [show cPrev.workPos i ≠ L - 1 by omega]
  | succ t ih =>
    rcases ih (by omega) with ⟨ft, hrt, hqt, hint, hwpt, hwt⟩
    have hB : L ≤ L + t ∧ L + t ≤ R := ⟨by omega, by omega⟩
    have hcell : ft.work ft.workPos = some (s1Cell cPrev (L + t)) := by
      rw [hwt, hwpt]; simp [hB, s1Tape]
    let cR' := fun i ↦ decide (cPrev.workPos i = L + t) && decide (dW i = .right)
    let hd' := fun i ↦ (decide (cPrev.workPos i = L + t) && decide (dW i ≠ .right)) ||
      (decide (cPrev.workPos i = L + t - 1) && decide (dW i = .right))
    let ft1 := s1CfgStep ft (.swR cCur.q w' dW cR')
      (some (fun i ↦ cCur.work i (L + t), hd')) .stay .right
    have hstep : (s1Machine M).StepWithinSpace x (S + 1) ft ft1 := by
      refine s1_stepWithin_mk M hSA hSB ⟨by omega, by omega⟩
        ⟨by rw [hwpt]; simp; omega, by rw [hwpt]; simp; omega⟩
        (fun j hjb ↦ by rw [hwt]; simp [hjb]) (by rw [hqt]; rintro ⟨⟩) (by rw [hqt]; rintro ⟨⟩) ?_
      rw [hqt, hcell]; refine ⟨rfl, ?_, rfl, rfl⟩
      congr 1; refine Prod.ext (funext fun i ↦ ?_) rfl; dsimp only [s1Cell]; rw [hwork i]
      by_cases h : cPrev.workPos i = L + t
      · simp [h]
      · simp [h, Function.update_of_ne (Ne.symm h)]
    refine ⟨ft1, hrt.tail hstep, ?_, by simp [ft1, s1CfgStep, HeadMove.moveNat_stay, hint],
      by simp [ft1, s1CfgStep, hwpt]; omega, fun j ↦ ?_⟩
    · dsimp only [ft1, s1CfgStep]; congr 1; funext i
      simp [cR', show L + ((t : ℤ) + 1) - 1 = L + t by omega]
    · dsimp only [ft1, s1CfgStep]; rw [hwpt]; by_cases hjeq : j = L + t
      · subst hjeq; simp [hB, show L + t < L + ((t : ℤ) + 1) by omega, s1MidCell, hd']
      · rw [Function.update_of_ne hjeq, hwt j]; by_cases hBj : L ≤ j ∧ j ≤ R
        · simp only [hBj, and_self, ↓reduceIte]; split_ifs <;> first | rfl | omega
        · simp [hBj]

private lemma s1_swL_run (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {S : ℕ} (cPrev cCur : M.Cfg x)
    (dW : Fin k → HeadMove) (L R' : ℤ) (hSA : -(S : ℤ) ≤ L) (hSB : R' ≤ (S : ℤ))
    (hpos : ∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt)
    (hPrevR' : ∀ i, cPrev.workPos i ≤ R') (hR' : ∀ i, cCur.workPos i ≤ R') (hLR' : L ≤ R')
    (f0 : (s1Machine M).Cfg x) (hf0 : f0.q = .swL cCur.q dW (fun _ ↦ false) (fun _ ↦ none) ∧
      f0.inPos = cCur.inPos ∧ f0.workPos = R' ∧
      ∀ j : ℤ, f0.work j = if L ≤ j ∧ j ≤ R' then some (s1MidCell cPrev cCur dW j) else none) :
    ∀ t ≤ (R' - L).toNat + 1, ∃ ft : (s1Machine M).Cfg x,
      Relation.ReflTransGen ((s1Machine M).StepWithinSpace x (S + 1)) f0 ft ∧
      ft.q = .swL cCur.q dW
        (fun i ↦ decide (cPrev.workPos i = R' - t + 1) && decide (dW i = .left))
        (fun i ↦ if R' - t < cCur.workPos i then cCur.work i (cCur.workPos i) else none) ∧
      ft.inPos = cCur.inPos ∧ ft.workPos = R' - t ∧
      ∀ j : ℤ, ft.work j = if L ≤ j ∧ j ≤ R' then
        if R' - t < j then s1Tape cCur L R' j else some (s1MidCell cPrev cCur dW j) else none := by
  intro t ht; induction t with
  | zero =>
    refine ⟨f0, .refl, ?_, hf0.2.1, by simpa using hf0.2.2.1, fun j ↦ by
      rw [hf0.2.2.2 j]; split_ifs <;> first | rfl | omega⟩
    rw [hf0.1]; congr 1 <;> funext i
    · have := hPrevR' i; simp [show cPrev.workPos i ≠ R' + 1 by omega]
    · have := hR' i; simp [show ¬ R' < cCur.workPos i by omega]
  | succ t ih =>
    rcases ih (by omega) with ⟨ft, hrt, hqt, hint, hwpt, hwt⟩
    have hB : L ≤ R' - t ∧ R' - t ≤ R' := ⟨by omega, by omega⟩
    have hcell : ft.work ft.workPos = some (s1MidCell cPrev cCur dW (R' - t)) := by
      rw [hwt, hwpt]; simp [hB]
    have hhd := s1MidCell_hd_swL hpos hPrevR' hR' hB.2
    let cL' := fun i ↦ decide (cPrev.workPos i = R' - t) && decide (dW i = .left)
    let nS' := fun i ↦ if R' - ((t : ℤ) +
      1) < cCur.workPos i then cCur.work i (cCur.workPos i) else none
    let ft1 := s1CfgStep ft (.swL cCur.q dW cL' nS') (some (s1Cell cCur (R' - t))) .stay .left
    have hstep : (s1Machine M).StepWithinSpace x (S + 1) ft ft1 := by
      refine s1_stepWithin_mk M hSA hSB ⟨by omega, by omega⟩
        ⟨by rw [hwpt]; simp; omega, by rw [hwpt]; simp; omega⟩
        (fun j hjb ↦ by rw [hwt]; simp [hjb]) (by rw [hqt]; rintro ⟨⟩) (by rw [hqt]; rintro ⟨⟩) ?_
      rw [hqt, hcell]; dsimp only [s1Trans]; refine ⟨?_, congrArg some (Prod.ext rfl hhd.symm), rfl,
        rfl⟩
      congr 1
      · funext i; dsimp only [s1MidCell, cL']; cases dW i <;> simp
      · funext i; have hhi :=
        congrFun hhd i; dsimp only [nS']; by_cases h1 : cCur.workPos i = R' - t
        · simp only [show ((s1MidCell cPrev cCur dW (R' - t)).2 i && decide (dW i ≠ .left) ||
              decide (cPrev.workPos i = R' - t + 1) && decide (dW i = .left)) = true by
              rw [hhi, h1, decide_eq_true rfl], ↓reduceIte, h1,
            show R' - ((t : ℤ) + 1) < R' - t by omega]; rfl
        · simp only [show ((s1MidCell cPrev cCur dW (R' - t)).2 i && decide (dW i ≠ .left) ||
              decide (cPrev.workPos i = R' - t + 1) && decide (dW i = .left)) = false by
              rw [hhi, decide_eq_false_iff_not]; exact h1, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : R' - t < cCur.workPos i <;> simp [hgt,
            show (R' - ((t : ℤ) + 1) < cCur.workPos i) ↔ (R' - t < cCur.workPos i) by omega]
    refine ⟨ft1, hrt.tail hstep, ?_, by simp [ft1, s1CfgStep, HeadMove.moveNat_stay, hint],
      by simp [ft1, s1CfgStep, hwpt]; omega, fun j ↦ ?_⟩
    · dsimp only [ft1, s1CfgStep]; congr 1; funext i
      simp [cL', show R' - ((t : ℤ) + 1) + 1 = R' - t by omega]
    · dsimp only [ft1, s1CfgStep]; rw [hwpt]; by_cases hjeq : j = R' - t
      · subst hjeq; simp [hB, show R' - ((t : ℤ) + 1) < R' - t by omega, s1Tape]
      · rw [Function.update_of_ne hjeq, hwt j]; by_cases hBj : L ≤ j ∧ j ≤ R'
        · simp only [hBj, and_self, ↓reduceIte]; split_ifs <;> first | rfl | omega
        · simp [hBj]

private lemma s1_sim_step (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {S : ℕ} {cPrev cCur : M.Cfg x} {L R : ℤ}
    (hstep : M.Step x cPrev cCur) (hS : M.UsesSpaceAtMost S cCur) (hSA : -(S : ℤ) ≤ L)
    (hSB : R ≤ (S : ℤ)) (hI : InInterval cPrev L R) (f0 : (s1Machine M).Cfg x)
    (hf0 : f0.q = .ready cPrev.q (fun i ↦ cPrev.work i (cPrev.workPos i)) ∧
      f0.inPos = cPrev.inPos ∧ f0.workPos = L ∧ f0.work = s1Tape cPrev L R) :
    ∃ (L' R' : ℤ) (f1 : (s1Machine M).Cfg x), -(S : ℤ) ≤ L' ∧ R' ≤ (S : ℤ) ∧
      InInterval cCur L' R' ∧
      Relation.ReflTransGen ((s1Machine M).StepWithinSpace x (S + 1)) f0 f1 ∧
      f1.q = (if cCur.q ∈ M.accept then S1Q.acc else if cCur.q ∈ M.reject then .rej
        else .ready cCur.q (fun i ↦ cCur.work i (cCur.workPos i))) ∧
      f1.inPos = cCur.inPos ∧ f1.workPos = L' ∧ f1.work = s1Tape cCur L' R' := by
  have hLR := hI.1; rcases hstep with ⟨_, _, w', dIn, dW, htr, hin, hpos, hwork⟩
  have hcell0 : f0.work f0.workPos = some (s1Cell cPrev L) := by
    rw [hf0.2.2.2, hf0.2.2.1]; simp [s1Tape, hLR]
  let fA := s1CfgStep f0 (.swR cCur.q w' dW (fun _ ↦ false)) (some (s1Cell cPrev L)) dIn .stay
  have hstep0 : (s1Machine M).StepWithinSpace x (S + 1) f0 fA := by
    refine s1_stepWithin_mk M hSA hSB ⟨by omega, by omega⟩
      ⟨by rw [hf0.2.2.1]; simp; omega, by rw [hf0.2.2.1]; simp; omega⟩
      (fun j hj ↦ by rw [hf0.2.2.2]; simp [s1Tape, hj])
      (by rw [hf0.1]; rintro ⟨⟩) (by rw [hf0.1]; rintro ⟨⟩) ?_
    rw [hf0.1, hcell0]; exact ⟨cCur.q, w', dW, by rw [hf0.2.1]; exact htr, rfl, rfl, rfl⟩
  rcases s1_swR_run M cPrev cCur w' dW L R hSA hSB hI hwork fA
      ⟨rfl, by simp [fA, s1CfgStep, hf0.2.1, ← hin], by simp [fA, s1CfgStep, hf0.2.2.1],
        by dsimp only [fA, s1CfgStep]; rw [← hcell0, Function.update_eq_self, hf0.2.2.2]⟩
      ((R - L).toNat + 1) le_rfl with ⟨fB, hrR, hfBq, hfBin, hfBwp, hfBw⟩
  have hBwp : fB.workPos = R + 1 := by rw [hfBwp]; omega
  let L' := if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L
  let R' := if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R
  have hSAL' : -(S : ℤ) ≤ L' := by
    dsimp only [L']; split_ifs with h
    · rcases h with ⟨i, hi, hd⟩; have := neg_le_of_abs_le (hS i).1; have hp := hpos i
      rw [hi, hd, HeadMove.toInt_left] at hp; omega
    · exact hSA
  have hSBR' : R' ≤ (S : ℤ) := by
    dsimp only [R']; split_ifs with h
    · rcases h with ⟨i, hi, hd⟩; have := le_of_abs_le (hS i).1; have hp := hpos i
      rw [hi, hd, HeadMove.toInt_right] at hp; omega
    · exact hSB
  have hICur := inInterval_step M hI hwork hpos
  let cR := fun i ↦ decide (cPrev.workPos i = R) && decide (dW i = .right)
  let fC := s1CfgStep fB (.swL cCur.q dW (fun _ ↦ false) (fun _ ↦ none))
    (if ∃ i, cR i = true then some (fun _ ↦ none, cR) else none) .stay
    (if ∃ i, cR i = true then .stay else .left)
  have hstepR : (s1Machine M).StepWithinSpace x (S + 1) fB fC := by
    refine s1_stepWithin_mk M hSA hSBR' ⟨by omega, by omega⟩
      ⟨by split_ifs <;> rw [hBwp] <;> simp <;> omega, by split_ifs <;> rw [hBwp] <;> simp <;> omega⟩
      (fun j hj ↦ by rw [hfBw]; simp [show ¬ (L ≤ j ∧ j ≤ R) by
        dsimp [R'] at hj; split_ifs at hj <;> omega])
      (by rw [hfBq]; rintro ⟨⟩) (by rw [hfBq]; rintro ⟨⟩) ?_
    rw [hfBq, show (fun i ↦ decide (cPrev.workPos i = L + ↑((R - L).toNat + 1) - 1) &&
        decide (dW i = .right)) = cR from funext fun _ ↦ by
        rw [show L + ↑((R - L).toNat + 1) - 1 = R by omega],
      show fB.work fB.workPos = none by rw [hfBw, hBwp]; simp [show ¬ R + 1 ≤ R by omega]]
    dsimp only [s1Trans]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hfC_wp : fC.workPos = R' := by
    dsimp only [fC, s1CfgStep, R']; rw [hBwp]; by_cases h : ∃ i, cPrev.workPos i = R ∧
      dW i = .right <;>
      simp [h, show (∃ i, cR i = true) ↔ (∃ i, cPrev.workPos i = R ∧ dW i = .right) by simp [cR]]
  have hRleR' : R ≤ R' := by dsimp only [R']; split_ifs <;> omega
  rcases s1_swL_run M cPrev cCur dW L R' hSA hSBR' hpos (fun i ↦ (hI.2 i).2.1.trans hRleR')
      (fun i ↦ (hICur.2 i).2.1) (by omega) fC
      ⟨rfl, by simp [fC, s1CfgStep, HeadMove.moveNat_stay, hfBin], hfC_wp, fun j ↦ by
        dsimp only [fC, s1CfgStep]; rw [hBwp]; exact s1_swR_none_work hI hwork fB.work
          (fun j ↦ by rw [hfBw j]; split_ifs <;> first | rfl | omega) j⟩
      ((R' - L).toNat + 1) le_rfl with ⟨fD, hrL, hfDq, hfDin, hfDwp, hfDw⟩
  have hDwp : fD.workPos = L - 1 := by rw [hfDwp]; omega
  let cL := fun i ↦ decide (cPrev.workPos i = L) && decide (dW i = .left)
  have hfDw' : ∀ j, fD.work j = if L ≤ j ∧ j ≤ R' then s1Tape cCur L R' j else none :=
    fun j ↦ by rw [hfDw j]; split_ifs <;> first | rfl | omega
  have hres := s1_swL_none_res (by omega : L ≤ R') (fun i ↦ ⟨(hI.2 i).1, fun j hj ↦
    (hI.2 i).2.2 j (Or.inl hj)⟩) hpos hwork fD.work hfDw'
  let qEnd := if cCur.q ∈ M.accept then S1Q.acc else if cCur.q ∈ M.reject then .rej
    else .ready cCur.q (fun i ↦ cCur.work i (cCur.workPos i))
  let f1 := s1CfgStep fD qEnd (if ∃ i, cL i = true then some (fun _ ↦ none, cL) else none) .stay
    (if ∃ i, cL i = true then .stay else .right)
  have hstepL : (s1Machine M).StepWithinSpace x (S + 1) fD f1 := by
    refine s1_stepWithin_mk M hSAL' hSBR' ⟨by omega, by omega⟩
      ⟨by split_ifs <;> rw [hDwp] <;> simp <;> omega, by split_ifs <;> rw [hDwp] <;> simp <;> omega⟩
      (fun j hj ↦ by rw [hfDw']; simp [show ¬ (L ≤ j ∧ j ≤ R') by
        dsimp [L'] at hj; split_ifs at hj <;> omega])
      (by rw [hfDq]; rintro ⟨⟩) (by rw [hfDq]; rintro ⟨⟩) ?_
    rw [hfDq, show (fun i ↦ decide (cPrev.workPos i = R' - ↑((R' - L).toNat + 1) + 1) &&
        decide (dW i = .left)) = cL from funext fun _ ↦ by
        rw [show R' - ↑((R' - L).toNat + 1) + 1 = L by omega],
      show (fun i ↦ if R' - ↑((R' - L).toNat + 1) < cCur.workPos i then
        cCur.work i (cCur.workPos i) else none) = fun i ↦ if L - 1 < cCur.workPos i then
        cCur.work i (cCur.workPos i) else none from funext fun _ ↦ by
        rw [show R' - ↑((R' - L).toNat + 1) = L - 1 by omega],
      show fD.work fD.workPos = none by rw [hfDw, hDwp]; simp [show ¬ L ≤ L - 1 by omega]]
    dsimp only [s1Trans, qEnd]
    have hns : (if ∃ i, cL i = true then (fun i ↦ if cL i = true then none else
        if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none)
      else fun i ↦ if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i) else none) =
      fun i ↦ cCur.work i (cCur.workPos i) := hres.1
    by_cases h : ∃ i, cL i = true <;> simp only [h, ↓reduceIte] at hns ⊢ <;> simp [hns]
  refine ⟨L', R', f1, hSAL', hSBR', hICur,
    ((((Relation.ReflTransGen.single hstep0).trans hrR).tail hstepR).trans hrL).tail hstepL, rfl,
    by simp [f1, s1CfgStep, HeadMove.moveNat_stay, hfDin], ?_,
    by dsimp only [f1, s1CfgStep]; rw [hDwp]; exact hres.2⟩
  dsimp only [f1, s1CfgStep, L']; rw [hDwp]; by_cases h : ∃ i, cPrev.workPos i = L ∧
    dW i = .left <;>
    simp [h, show (∃ i, cL i = true) ↔ (∃ i, cPrev.workPos i = L ∧ dW i = .left) by simp [cL]]

private lemma s1_sim_forward (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {S : ℕ} {c : M.Cfg x}
    (hr : Relation.ReflTransGen (M.StepWithinSpace x S) (M.initCfg x) c) :
    ∃ (L R : ℤ) (f : (s1Machine M).Cfg x), -(S : ℤ) ≤ L ∧ R ≤ (S : ℤ) ∧ InInterval c L R ∧
      Relation.ReflTransGen ((s1Machine M).StepWithinSpace x (S + 1)) ((s1Machine M).initCfg x) f ∧
      f.q = (if c.q ∈ M.accept then S1Q.acc else if c.q ∈ M.reject then .rej
        else .ready c.q (fun i ↦ c.work i (c.workPos i))) ∧
      f.inPos = c.inPos ∧ f.workPos = L ∧ f.work = s1Tape c L R := by
  induction hr with
  | refl =>
    let f1 := s1CfgStep ((s1Machine M).initCfg x) (if M.q₀ ∈ M.accept then S1Q.acc else
      if M.q₀ ∈ M.reject then .rej else .ready M.q₀ (fun _ ↦ none))
      (some (fun _ ↦ none, fun _ ↦ true)) .stay .stay
    have hstep0 : (s1Machine M).StepWithinSpace x (S + 1) ((s1Machine M).initCfg x) f1 := by
      refine s1_stepWithin_mk M (A := 0) (B := 0) (by omega) (by omega)
        (by rw [SpaceTM.initCfg_workPos]; exact ⟨by omega, by omega⟩)
        (by rw [SpaceTM.initCfg_workPos]; simp only [HeadMove.toInt_stay, add_zero]; omega)
        (fun _ _ ↦ by rw [SpaceTM.initCfg_work]) (by rw [SpaceTM.initCfg_q]; rintro ⟨⟩)
        (by rw [SpaceTM.initCfg_q]; rintro ⟨⟩) ?_
      rw [SpaceTM.initCfg_q, SpaceTM.initCfg_work]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨0, 0, f1, by omega, by omega, ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, fun _ _ ↦ rfl⟩⟩,
      .single hstep0, rfl, by simp [f1, s1CfgStep, HeadMove.moveNat_stay, SpaceTM.initCfg_inPos],
      by simp [f1, s1CfgStep, SpaceTM.initCfg_workPos], funext fun j ↦ by
        dsimp only [f1, s1CfgStep, s1Tape, s1Cell]; rw [SpaceTM.initCfg_workPos,
          SpaceTM.initCfg_work]
        by_cases h0 : j = 0 <;> simp [h0, Function.update]; omega⟩
  | @tail b d _ hbd ih =>
    rcases ih with ⟨L, R, f0, hSA, hSB, hI, hr0, hf0q, hf0in, hf0wp, hf0w⟩
    rcases hbd with ⟨_, hSd, hna, hnr, hstep⟩
    rcases s1_sim_step M ⟨hna, hnr, hstep⟩ hSd hSA hSB hI f0
      ⟨by simp only [hf0q, hna, hnr, ↓reduceIte], hf0in, hf0wp, hf0w⟩ with
      ⟨L', R', f1, hSA', hSB', hI', hr1, hf1⟩
    exact ⟨L', R', f1, hSA', hSB', hI', hr0.trans hr1, hf1⟩

private def S1Trans (M : MultiTapeTM k αΓ (Fin n)) {x : List αΓ} (cPrev cCur : M.Cfg x)
    (w' : Fin k → Option (Fin n)) (dW : Fin k → HeadMove) (L R L' R' : ℤ) : Prop :=
  Relation.ReflTransGen (M.Step x) (M.initCfg x) cCur ∧
  (∀ i, cCur.work i = Function.update (cPrev.work i) (cPrev.workPos i) (w' i)) ∧
  (∀ i, cCur.workPos i = cPrev.workPos i + (dW i).toInt) ∧
  InInterval cPrev L R ∧ InInterval cCur L' R' ∧
  L' = (if ∃ i, cPrev.workPos i = L ∧ dW i = .left then L - 1 else L) ∧
  R' = (if ∃ i, cPrev.workPos i = R ∧ dW i = .right then R + 1 else R)

private def S1Inv (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] (x : List αΓ) (f : (s1Machine M).Cfg x) : Prop :=
  match f.q with
  | .init => f = (s1Machine M).initCfg x
  | .acc => ∃ c : M.Cfg x, Relation.ReflTransGen (M.Step x) (M.initCfg x) c ∧ c.q ∈ M.accept
  | .rej => ∃ c : M.Cfg x, Relation.ReflTransGen (M.Step x) (M.initCfg x) c ∧ c.q ∈ M.reject
  | .ready q syms =>
    ∃ (c : M.Cfg x) (L R : ℤ), Relation.ReflTransGen (M.Step x) (M.initCfg x) c ∧ c.q = q ∧
      q ∉ M.accept ∧ q ∉ M.reject ∧ f.inPos = c.inPos ∧ f.workPos = L ∧
      InInterval c L R ∧ f.work = s1Tape c L R ∧ syms = fun i ↦ c.work i (c.workPos i)
  | .swR q' w' dW cR =>
    ∃ (cPrev cCur : M.Cfg x) (L R L' R' : ℤ), S1Trans M cPrev cCur w' dW L R L' R' ∧
      cCur.q = q' ∧ f.inPos = cCur.inPos ∧ L ≤ f.workPos ∧ f.workPos ≤ R + 1 ∧
      (∀ i, cR i = (decide (cPrev.workPos i = f.workPos - 1) && decide (dW i = .right))) ∧
      ∀ j : ℤ, f.work j = if L ≤ j ∧ j ≤ R then
        if j < f.workPos then some (s1MidCell cPrev cCur dW j) else s1Tape cPrev L R j else none
  | .swL q' dW cL nS =>
    ∃ (cPrev cCur : M.Cfg x) (w' : Fin k → Option (Fin n)) (L R L' R' : ℤ),
      S1Trans M cPrev cCur w' dW L R L' R' ∧ cCur.q = q' ∧ f.inPos = cCur.inPos ∧
      L - 1 ≤ f.workPos ∧ f.workPos ≤ R' ∧
      (∀ i, cL i = (decide (cPrev.workPos i = f.workPos + 1) && decide (dW i = .left))) ∧
      nS = (fun i ↦ if f.workPos < cCur.workPos i then cCur.work i (cCur.workPos i) else none) ∧
      ∀ j : ℤ, f.work j = if L ≤ j ∧ j ≤ R' then
        if f.workPos < j then s1Tape cCur L R' j else some (s1MidCell cPrev cCur dW j) else none

private lemma s1_inv_step (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} {f₁ f₂ : (s1Machine M).Cfg x}
    (hinv : S1Inv M x f₁) (hstep : (s1Machine M).Step x f₁ f₂) : S1Inv M x f₂ := by
  rcases SpaceTM.step_iff.mp hstep with ⟨hna, hnr, w', dIn, dW₁, htr, hin, hwp, hw⟩
  change s1Trans M f₁.q (x[f₁.inPos]?) (f₁.work f₁.workPos) f₂.q w' dIn dW₁ at htr
  cases hq : f₁.q with
  | acc => exact absurd (by simp [s1Machine, hq]) hna
  | rej => exact absurd (by simp [s1Machine, hq]) hnr
  | init =>
    dsimp only [S1Inv] at hinv; rw [hq] at hinv; subst hinv
    rw [SpaceTM.initCfg_work] at htr hw; rw [SpaceTM.initCfg_workPos] at htr hwp hw
    rw [SpaceTM.initCfg_q] at htr; rcases htr with ⟨hq₂, rfl, rfl, rfl⟩
    have hw₂ : f₂.work = s1Tape (M.initCfg x) 0 0 := funext fun j ↦ by
      rw [hw]; by_cases h0 : j = 0 <;> simp [h0, s1Tape, s1Cell, Function.update]; omega
    dsimp only [S1Inv]; rw [hq₂]; split_ifs with h1 h2
    · exact ⟨M.initCfg x, .refl, h1⟩
    · exact ⟨M.initCfg x, .refl, h2⟩
    · exact ⟨M.initCfg x, 0, 0, .refl, rfl, h1, h2,
        by rw [hin, HeadMove.moveNat_stay, SpaceTM.initCfg_inPos]; rfl,
        by simp [hwp], ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, fun _ _ ↦ rfl⟩⟩, hw₂, rfl⟩
  | ready mq syms =>
    dsimp only [S1Inv] at hinv; rw [hq] at hinv
    rcases hinv with ⟨c, L, R, hrc, hcq, hnaM, hnrM, hin1, hwp1, hI, hw1, hsyms⟩
    have hcell : f₁.work f₁.workPos = some (s1Cell c L) := by rw [hw1, hwp1]; simp [s1Tape, hI.1]
    rw [hq, hcell] at htr; rcases htr with ⟨q', wM', dWM, htrM, hq₂, rfl, rfl⟩
    let cCur : M.Cfg x := ⟨q', dIn.moveNat c.inPos x.length, HeadMove.moveNat_le c.inPos_le _,
      fun i ↦ Function.update (c.work i) (c.workPos i) (wM' i), fun i ↦ c.workPos i + (dWM i).toInt⟩
    have hstepM : M.Step x c cCur := ⟨hcq ▸ hnaM, hcq ▸ hnrM, wM', dIn, dWM,
      by rw [hcq, ← hin1, ← hsyms]; exact htrM, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    dsimp only [S1Inv]; rw [hq₂]
    refine ⟨c, cCur, L, R, _, _, ⟨hrc.tail hstepM, fun _ ↦ rfl, fun _ ↦ rfl, hI,
        inInterval_step M hI (fun _ ↦ rfl) (fun _ ↦ rfl), rfl, rfl⟩,
      rfl, by rw [hin, hin1], by simp [hwp, hwp1, HeadMove.toInt_stay],
      by have := hI.1; simp [hwp, hwp1, HeadMove.toInt_stay]; omega,
      fun i ↦ by have := (hI.2 i).1; simp [hwp, hwp1, show c.workPos i ≠ L - 1 by omega],
      fun j ↦ by rw [hw, ← hcell, Function.update_eq_self, hw1, hwp, hwp1]
                 simp only [HeadMove.toInt_stay, add_zero,
                   s1Tape]; split_ifs <;> first | rfl | omega⟩
  | swR q' wM' dWM cR =>
    dsimp only [S1Inv] at hinv; rw [hq] at hinv
    rcases hinv with ⟨cPrev, cCur, L, R, L', R', ⟨hrc, hwork, hpos, hI, hICur, hL', hR'⟩,
      hcq', hin2, hL2, hR2, hcR, hw2⟩
    rw [hq] at htr; have hLR := hI.1
    cases hc : f₁.work f₁.workPos with
    | some cell =>
      have hB : L ≤ f₁.workPos ∧ f₁.workPos ≤ R := by rw [hw2] at hc; by_contra h; simp [h] at hc
      have hcell : cell = s1Cell cPrev f₁.workPos := by
        rw [hw2] at hc; simp [hB, s1Tape] at hc; exact hc.symm
      rw [hc] at htr; rcases htr with ⟨hq₂, rfl, rfl, rfl⟩; dsimp only [S1Inv]; rw [hq₂]
      refine ⟨cPrev, cCur, L, R, L', R', ⟨hrc, hwork, hpos, hI, hICur, hL', hR'⟩, hcq',
        by rw [hin, hin2, HeadMove.moveNat_stay], by simp [hwp]; omega, by simp [hwp]; omega,
        fun i ↦ by rw [hcell]; simp [s1Cell, hwp], fun j ↦ ?_⟩
      rw [hw]; by_cases hjeq : j = f₁.workPos
      · subst hjeq; simp only [Function.update_self, hB, and_self, ↓reduceIte, hwp,
          show f₁.workPos < f₁.workPos + HeadMove.right.toInt by simp, s1MidCell]
        refine congrArg some (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ by
          rw [hcell]; dsimp only [s1Cell]; rw [hcR i]))
        rw [hcell]; dsimp [s1Cell]; rw [hwork i]; by_cases h : cPrev.workPos i = f₁.workPos
        · simp [h]
        · simp [h, Function.update_of_ne (Ne.symm h)]
      · rw [Function.update_of_ne hjeq, hw2 j]; by_cases hBj : L ≤ j ∧ j ≤ R
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hBj), ite_eq_left_of_eq_true _ _ (eq_true hBj)]
          simp only [hwp, HeadMove.toInt_right]; split_ifs <;> first | rfl | omega
        · simp [hBj]
    | none =>
      have hwpR1 : f₁.workPos = R + 1 := by
        rw [hw2] at hc; by_cases h : L ≤ f₁.workPos ∧ f₁.workPos ≤ R; · simp [h, s1Tape] at hc
        · omega
      have hcR_eq : cR = fun i ↦ decide (cPrev.workPos i = R) && decide (dWM i = .right) :=
        funext fun i ↦ by rw [hcR i, hwpR1]; simp
      have hw2' : ∀ j, f₁.work j = if L ≤ j ∧ j ≤ R then
          some (s1MidCell cPrev cCur dWM j) else none := fun j ↦ by
        rw [hw2 j, hwpR1]; by_cases hBj : L ≤ j ∧ j ≤ R
        · simp [hBj, show j < R + 1 by omega]
        · simp [hBj]
      have hRleR' : R ≤ R' := by rw [hR']; split_ifs <;> omega
      rw [hc] at htr; dsimp only [s1Trans] at htr
      have hcR_ex : (∃ i, (decide (cPrev.workPos i = R) && decide (dWM i = .right)) = true) ↔
        ∃ i, cR i = true := by rw [hcR_eq]
      have hswL : f₂.q = .swL q' dWM (fun _ ↦ false) (fun _ ↦ none) → dIn = .stay →
          f₂.workPos = R' → (∀ j, f₂.work j = if L ≤ j ∧ j ≤ R' then
            some (s1MidCell cPrev cCur dWM j) else none) → S1Inv M x f₂ := fun hq₂ hdIn hwp₂ hw₂ ↦
        by dsimp only [S1Inv]; rw [hq₂]; refine ⟨cPrev, cCur, wM', L, R, L', R', ⟨hrc, hwork, hpos,
            hI, hICur, hL', hR'⟩, hcq', by rw [hin, hin2, hdIn, HeadMove.moveNat_stay], by omega,
            hwp₂.le, fun i ↦ by have := (hI.2 i).2.1; rw [hwp₂]; simp; omega,
            funext fun i ↦ by have := (hICur.2 i).2.1; rw [hwp₂]; simp; omega, fun j ↦ ?_⟩
           rw [hw₂ j]; by_cases hBj : L ≤ j ∧ j ≤ R'
           · simp [hBj, hwp₂, show ¬ R' < j by omega]
           · simp [hBj]
      by_cases hex : ∃ i, cR i = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)] at htr; rcases htr with ⟨hq₂, rfl, rfl, rfl⟩
        have hR'eq : R' = R + 1 := by
          rw [hR', ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hcR_eq] using hex))]
        exact hswL hq₂ rfl (by simp [hwp, hwpR1, hR'eq]) fun j ↦ by
          rw [hw, hwpR1]; have hnw := s1_swR_none_work hI hwork f₁.work hw2' j
          simp only [← hR', hcR_ex.mpr hex, ↓reduceIte] at hnw; rw [← hcR_eq] at hnw; exact hnw
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)] at htr
        rcases htr with ⟨hq₂, rfl, rfl, rfl⟩
        have hR'eq : R' = R := by
          rw [hR', ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hcR_eq] using hex))]
        exact hswL hq₂ rfl (by simp [hwp, hwpR1, hR'eq]) fun j ↦ by
          rw [hw, hwpR1]; have hnw := s1_swR_none_work hI hwork f₁.work hw2' j
          simp only [← hR', mt hcR_ex.mp hex, ↓reduceIte] at hnw; exact hnw
  | swL q' dWM cL nS =>
    dsimp only [S1Inv] at hinv; rw [hq] at hinv
    rcases hinv with ⟨cPrev, cCur, wM', L, R, L', R', ⟨hrc, hwork, hpos, hI, hICur, hL', hR'⟩,
      hcq', hin2, hL2, hR'2, hcL, hnS, hw2⟩
    rw [hq] at htr; have hLR := hI.1; have hRleR' : R ≤ R' := by rw [hR']; split_ifs <;> omega
    have hPrevR' : ∀ i, cPrev.workPos i ≤ R' := fun i ↦ (hI.2 i).2.1.trans hRleR'
    cases hc : f₁.work f₁.workPos with
    | some cell =>
      have hB : L ≤ f₁.workPos ∧ f₁.workPos ≤ R' := by rw [hw2] at hc; by_contra h; simp [h] at hc
      have hcell : cell = s1MidCell cPrev cCur dWM f₁.workPos := by
        rw [hw2] at hc; simp [hB] at hc; exact hc.symm
      have hhd := s1MidCell_hd_swL hpos hPrevR' (fun i ↦ (hICur.2 i).2.1) hB.2
      rw [hc] at htr; rcases htr with ⟨hq₂, rfl, rfl, rfl⟩; dsimp only [S1Inv]; rw [hq₂]
      refine ⟨cPrev, cCur, wM', L, R, L', R', ⟨hrc, hwork, hpos, hI, hICur, hL', hR'⟩, hcq',
        by rw [hin, hin2, HeadMove.moveNat_stay], by simp [hwp]; omega, by simp [hwp]; omega,
        fun i ↦ by rw [hcell]; dsimp [s1MidCell]; cases dWM i <;> simp [hwp],
        funext fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [hcell, hnS, show cL = fun i ↦ decide (cPrev.workPos i = f₁.workPos + 1) &&
          decide (dWM i = .left) from funext hcL]
        have := congrFun hhd i; dsimp only [s1MidCell] at this ⊢
        simp only [this, hwp, HeadMove.toInt_left]
        by_cases h1 : cCur.workPos i = f₁.workPos
        · simp [h1, show f₁.workPos + -1 < f₁.workPos by omega]
        · by_cases hgt : f₁.workPos < cCur.workPos i <;> simp [h1, hgt,
            show (f₁.workPos + -1 < cCur.workPos i) ↔ (f₁.workPos < cCur.workPos i) by omega]
      · rw [hw]; by_cases hjeq : j = f₁.workPos
        · subst hjeq; simp only [Function.update_self, hB, and_self, ↓reduceIte, hwp,
            show f₁.workPos + HeadMove.left.toInt < f₁.workPos by simp, s1Tape, s1Cell]
          refine congrArg some (Prod.ext (by rw [hcell]; rfl) ?_)
          rw [hcell, show cL = fun i ↦ decide (cPrev.workPos i = f₁.workPos + 1) &&
            decide (dWM i = .left) from funext hcL]
          exact hhd
        · rw [Function.update_of_ne hjeq, hw2 j]; by_cases hBj : L ≤ j ∧ j ≤ R'
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hBj), ite_eq_left_of_eq_true _ _ (eq_true hBj)]
            simp only [hwp, HeadMove.toInt_left]; split_ifs <;> first | rfl | omega
          · simp [hBj]
    | none =>
      have hwpL1 : f₁.workPos = L - 1 := by
        rw [hw2] at hc; by_cases h : L ≤ f₁.workPos ∧ f₁.workPos ≤ R'; · simp [h] at hc
        · omega
      have hcL_eq : cL = fun i ↦ decide (cPrev.workPos i = L) && decide (dWM i = .left) :=
        funext fun i ↦ by rw [hcL i, hwpL1]; simp
      have hres := s1_swL_none_res (by omega : L ≤ R') (fun i ↦ ⟨(hI.2 i).1, fun j hj ↦
        (hI.2 i).2.2 j (Or.inl hj)⟩) hpos hwork f₁.work fun j ↦ by
        rw [hw2 j, hwpL1]; by_cases hBj : L ≤ j ∧ j ≤ R'
        · simp [hBj, show L - 1 < j by omega]
        · simp [hBj]
      rw [hc] at htr; dsimp only [s1Trans] at htr
      have hnS' : nS = fun i ↦ if L - 1 < cCur.workPos i then cCur.work i (cCur.workPos i)
        else none := by rw [hnS, hwpL1]
      have hclose : ∀ (nS₂ : Fin k → Option (Fin n)), dIn = .stay →
          f₂.q = (if q' ∈ M.accept then S1Q.acc else if q' ∈ M.reject then .rej else
            .ready q' nS₂) → nS₂ = (fun i ↦ cCur.work i (cCur.workPos i)) →
          f₂.workPos = L' → f₂.work = s1Tape cCur L' R' → S1Inv M x f₂ :=
        fun nS₂ hdIn hq₂ hns₂ hwp₂ hw₂ ↦ by
          dsimp only [S1Inv]; rw [hq₂]; split_ifs with h1 h2
          · exact ⟨cCur, hrc, hcq'.symm ▸ h1⟩
          · exact ⟨cCur, hrc, hcq'.symm ▸ h2⟩
          · exact ⟨cCur, L', R', hrc, hcq', h1, h2, by rw [hin, hin2, hdIn, HeadMove.moveNat_stay],
              hwp₂, hICur, hw₂, hns₂⟩
      by_cases hex : ∃ i, cL i = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)] at htr; rcases htr with ⟨hq₂, rfl, rfl, rfl⟩
        have hex' := hex; rw [hcL_eq] at hex'
        have hL'eq : L' = L - 1 := by
          rw [hL', ite_eq_left_of_eq_true _ _ (eq_true (by simpa [hcL_eq] using hex))]
        exact hclose _ rfl hq₂ (by
            have := hres.1; simp only [hex', ↓reduceIte] at this; rw [hnS', hcL_eq]; exact this)
          (by simp [hwp, hwpL1, hL'eq]) (by rw [hw, hwpL1, hL', ← hres.2]; simp only [hcL_eq,
            hex', ↓reduceIte])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)] at htr
        rcases htr with ⟨hq₂, rfl, rfl, rfl⟩; have hex' := hex; rw [hcL_eq] at hex'
        have hL'eq : L' = L := by
          rw [hL', ite_eq_right_of_eq_false _ _ (eq_false (by simpa [hcL_eq] using hex))]
        exact hclose _ rfl hq₂ (by
            have := hres.1; simp only [hex', ↓reduceIte] at this; rw [hnS']; exact this)
          (by simp [hwp, hwpL1, hL'eq]) (by rw [hw, hwpL1, hL', ← hres.2]; simp only [hex',
            ↓reduceIte])

private lemma s1_sim_backward (M : MultiTapeTM k αΓ (Fin n)) [DecidablePred (· ∈ M.accept)]
    [DecidablePred (· ∈ M.reject)] {x : List αΓ} :
    ((s1Machine M).Accepts x → M.Accepts x) ∧ ((s1Machine M).Rejects x → M.Rejects x) := by
  have hinv : ∀ f, Relation.ReflTransGen ((s1Machine M).Step x) ((s1Machine M).initCfg x) f →
      S1Inv M x f := fun f hr ↦ by
    induction hr with
    | refl => dsimp only [S1Inv]; rw [SpaceTM.initCfg_q]
    | tail _ h ih => exact s1_inv_step M ih h
  exact ⟨fun h ↦ by
      rcases SpaceTM.accepts_iff.mp h with ⟨f, hr, ha⟩
      have hf := hinv f hr; dsimp only [S1Inv] at hf; rw [show f.q = .acc from ha] at hf; exact hf,
    fun h ↦ by
      rcases SpaceTM.rejects_iff.mp h with ⟨f, hr, hrj⟩
      have hf := hinv f hr; dsimp only [S1Inv] at hf; rw [show f.q = .rej from hrj] at hf; exact hf⟩

end Stage1

/-! #### Stage 2: General 1-Tape Block Compression (`SpaceTM αΓ → SpaceTM αΓ`) -/

private def compBlock (K H₀ : ℕ) (p : ℤ) : ℤ := (p + (H₀ : ℤ)) / (K : ℤ)

private def compOff (K H₀ : ℕ) (hK : 0 < K) (p : ℤ) : Fin K :=
  ⟨((p + (H₀ : ℤ)) % (K : ℤ)).toNat, by
    have := Int.emod_nonneg (p + (H₀ : ℤ)) (by omega : (K : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (p + (H₀ : ℤ)) (by omega : (0 : ℤ) < K); omega⟩

private lemma compCoord_eq (K H₀ : ℕ) (hK : 0 < K) (p : ℤ) :
    (K : ℤ) * compBlock K H₀ p + ((compOff K H₀ hK p).1 : ℤ) - (H₀ : ℤ) = p := by
  dsimp only [compBlock, compOff]; have := Int.emod_nonneg (p + (H₀ : ℤ)) (by omega : (K : ℤ) ≠ 0)
  have := Int.mul_ediv_add_emod (p + (H₀ : ℤ)) (K : ℤ); omega

private lemma comp_div_mod_unique {K H₀ : ℕ} (hK : 0 < K) (q : ℤ) (r : Fin K) :
    compBlock K H₀ ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) = q ∧
    compOff K H₀ hK ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) = r := by
  have hKz : (0 : ℤ) < K := by omega
  have hr0 : (0 : ℤ) ≤ r.1 := Int.natCast_nonneg r.1
  have hrlt : (r.1 : ℤ) < K := Int.ofNat_lt.mpr r.isLt
  have hsum : ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) + (H₀ : ℤ) = (r.1 : ℤ) + (K : ℤ) * q := by ring
  refine ⟨by dsimp only [compBlock]; rw [hsum, Int.add_mul_ediv_left _ _ hKz.ne',
      Int.ediv_eq_zero_of_lt hr0 hrlt, zero_add], Fin.ext (by dsimp only [compOff]; rw [hsum,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast])⟩

private lemma abs_compBlock_le {c d S : ℕ} {p : ℤ} (hp : |p| ≤ (c * S + d : ℕ)) :
    let H₀ := c + d; let K := 2 * H₀ + 1; |compBlock K H₀ p| ≤ (S : ℤ) := by
  intro H₀ K
  have hK : (0 : ℤ) < K := by omega
  dsimp only [compBlock]; rw [abs_le] at hp ⊢
  refine ⟨Int.le_ediv_of_mul_le hK ?_, Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hK ?_)⟩
  · cases S with | zero => simp at *; omega | succ s =>
      dsimp only [K, H₀] at *; push_cast at hp ⊢; nlinarith
  · dsimp only [K, H₀] at *; push_cast at hp ⊢; nlinarith

private def stepOff (K : ℕ) (hK : 0 < K) (off : Fin K) : HeadMove → Fin K
  | .stay => off | .right => if h : off.1 + 1 < K then ⟨off.1 + 1, h⟩ else ⟨0, hK⟩
  | .left => if _ : 0 < off.1 then ⟨off.1 - 1, by omega⟩ else ⟨K - 1, by omega⟩

private def stepBlock (K : ℕ) (off : Fin K) : HeadMove → HeadMove
  | .stay => .stay | .right => if off.1 + 1 < K then .stay else .right
  | .left => if 0 < off.1 then .stay else .left

private lemma compOff_step {K H₀ : ℕ} (hK : 0 < K) (p : ℤ) (d : HeadMove) :
    compBlock K H₀ (p + d.toInt) = compBlock K H₀ p + (stepBlock K (compOff K H₀ hK p) d).toInt ∧
    compOff K H₀ hK (p + d.toInt) = stepOff K hK (compOff K H₀ hK p) d := by
  have hdiv : ∀ (q : ℤ) (r : ℕ), r < K → ((K : ℤ) * q + (r : ℤ)) / (K : ℤ) = q ∧
      ((K : ℤ) * q + (r : ℤ)) % (K : ℤ) = (r : ℤ) := fun q r hr ↦ by
    have hKz : (0 : ℤ) < K := by omega
    rw [add_comm, Int.add_mul_ediv_left _ _ hKz.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r)
      (by omega), zero_add, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg r) (by omega)]; exact ⟨rfl, rfl⟩
  have hmain := compCoord_eq K H₀ hK p
  set q := compBlock K H₀ p; set off := compOff K H₀ hK p; cases d
  · simp only [HeadMove.toInt_left, stepBlock, stepOff]; by_cases h0 : 0 < off.1
    · have hd := hdiv q (off.1 - 1) (by omega)
      have hp : p + -1 + ↑H₀ = ↑K * q + ↑(off.1 - 1) := by omega
      exact ⟨by dsimp [compBlock]; rw [hp, hd.1]; simp [h0],
        Fin.ext (by dsimp [compOff]; rw [hp, hd.2]; simp [h0])⟩
    · have hoff0 : (off.1 : ℤ) = 0 := by exact_mod_cast (by omega : off.1 = 0)
      have hd := hdiv (q - 1) (K - 1) (by omega)
      have hp : p + -1 + ↑H₀ = ↑K * (q - 1) + ↑(K - 1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), ← hmain, hoff0]; push_cast; ring
      exact ⟨by dsimp [compBlock]; rw [hp, hd.1]; simp [h0]; omega,
        Fin.ext (by dsimp [compOff]; rw [hp, hd.2, Int.toNat_natCast]; simp [h0])⟩
  · simp only [HeadMove.toInt_stay, add_zero, stepBlock, stepOff]; exact ⟨rfl, rfl⟩
  · simp only [HeadMove.toInt_right, stepBlock, stepOff]; by_cases hlt : off.1 + 1 < K
    · have hd := hdiv q (off.1 + 1) hlt
      have hp : p + 1 + ↑H₀ = ↑K * q + ↑(off.1 + 1) := by omega
      exact ⟨by dsimp [compBlock]; rw [hp, hd.1]; simp [hlt],
        Fin.ext (by dsimp [compOff]; rw [hp, hd.2]; simp [hlt])⟩
    · have hoffK : (off.1 : ℤ) + 1 = K := by
        exact_mod_cast (by have := off.isLt; omega : off.1 + 1 = K)
      have hd := hdiv (q + 1) 0 hK
      have hp : p + 1 + ↑H₀ = ↑K * (q + 1) + ↑(0 : ℕ) := by
        simp only [Nat.cast_zero, add_zero]; linarith
      exact ⟨by dsimp [compBlock]; rw [hp, hd.1]; simp [hlt],
        Fin.ext (by dsimp [compOff]; rw [hp, hd.2, Int.toNat_natCast]; simp [hlt])⟩

private abbrev s2K (c d : ℕ) : ℕ := 2 * (c + d) + 1

private lemma s2K_pos (c d : ℕ) : 0 < s2K c d := by dsimp [s2K]; omega

@[reducible] private def s2Machine {αΓ : Type} (M₁ : SpaceTM αΓ) (c d : ℕ) : SpaceTM αΓ where
  Q := M₁.Q × Fin (s2K c d); qFin := inferInstance; qDec := inferInstance
  W := Fin (s2K c d) → Option M₁.W; wFin := inferInstance; wDec := inferInstance
  q₀ := (M₁.q₀, ⟨c + d, by dsimp [s2K]; omega⟩)
  accept := {p | p.1 ∈ M₁.accept}; reject := {p | p.1 ∈ M₁.reject}
  disjoint_accept_reject := Set.disjoint_left.mpr fun _ h1 h2 ↦
    Set.disjoint_left.mp M₁.disjoint_accept_reject h1 h2
  transSet := fun ⟨q, off⟩ a wBlock ↦
    {t | ∃ (q₁' : M₁.Q) (w₁' : Option M₁.W) (dW₁ : HeadMove),
      M₁.trans q a (wBlock.bind fun tbl ↦ tbl off) q₁' w₁' t.2.2.1 dW₁ ∧
      t.1 = (q₁', stepOff (s2K c d) (s2K_pos c d) off dW₁) ∧
      t.2.1 = some (Function.update (wBlock.getD fun _ ↦ none) off w₁') ∧
      t.2.2.2 = stepBlock (s2K c d) off dW₁}

private lemma s2Machine_isDeterministic {αΓ : Type} (M₁ : SpaceTM αΓ) (c d : ℕ)
    (hdet : M₁.IsDeterministic) : (s2Machine M₁ c d).IsDeterministic := by
  rw [SpaceTM.isDeterministic_iff] at hdet ⊢
  rintro ⟨q, off⟩ a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  change ∃ q₁' w₁' dW₁', M₁.trans q a (w.bind fun tbl ↦ tbl off) q₁' w₁' dIn₁ dW₁' ∧
    q₁ = (q₁', stepOff (s2K c d) (s2K_pos c d) off dW₁') ∧
    w₁ = some (Function.update (w.getD fun _ ↦ none) off w₁') ∧
    dW₁ = stepBlock (s2K c d) off dW₁' at h₁
  change ∃ q₂' w₂' dW₂', M₁.trans q a (w.bind fun tbl ↦ tbl off) q₂' w₂' dIn₂ dW₂' ∧
    q₂ = (q₂', stepOff (s2K c d) (s2K_pos c d) off dW₂') ∧
    w₂ = some (Function.update (w.getD fun _ ↦ none) off w₂') ∧
    dW₂ = stepBlock (s2K c d) off dW₂' at h₂
  rcases h₁ with ⟨q₁', w₁', dW₁, ht₁, rfl, rfl, rfl⟩
  rcases h₂ with ⟨q₂', w₂', dW₂, ht₂, rfl, rfl, rfl⟩
  rcases hdet q a (w.bind fun tbl ↦ tbl off) q₁' w₁' _ dW₁ q₂' w₂' _ dW₂ ht₁ ht₂ with
    ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private def s2DecodeCfg {αΓ : Type} (M₁ : SpaceTM αΓ) (c d : ℕ) {x : List αΓ}
    (c' : (s2Machine M₁ c d).Cfg x) : M₁.Cfg x :=
  ⟨c'.q.1, c'.inPos, c'.inPos_le, fun p ↦ (c'.work (compBlock (s2K c d) (c + d) p)).bind
      fun tbl ↦ tbl (compOff (s2K c d) (c + d) (s2K_pos c d) p),
    ((s2K c d : ℤ)) * c'.workPos + (c'.q.2.1 : ℤ) - ((c + d : ℕ) : ℤ)⟩

private lemma s2Decode_work_update {W : Type} {c d : ℕ}
    (work : ℤ → Option (Fin (s2K c d) → Option W)) (wp : ℤ) (off : Fin (s2K c d))
    (w₁' : Option W) (p : ℤ) :
    let H₀ := c + d; let K := s2K c d; let hK := s2K_pos c d
    let tbl' := Function.update ((work wp).getD fun _ ↦ none) off w₁'
    (Function.update work wp (some tbl') (compBlock K H₀ p)).bind
      (fun tbl ↦ tbl (compOff K H₀ hK p)) =
      Function.update (fun q ↦ (work (compBlock K H₀ q)).bind
        fun tbl ↦ tbl (compOff K H₀ hK q)) ((K : ℤ) * wp + (off.1 : ℤ) - (H₀ : ℤ)) w₁' p := by
  intro H₀ K hK tbl'; have ⟨hcb, hco⟩ := comp_div_mod_unique hK (H₀ := H₀) wp off
  by_cases hq' : compBlock K H₀ p = wp
  · rw [hq', Function.update_self, Option.bind_some]; by_cases ho : compOff K H₀ hK p = off
    · have hp : p = (K : ℤ) * wp + (off.1 : ℤ) - (H₀ : ℤ) := by
        rw [← compCoord_eq K H₀ hK p, hq', ho]
      subst hp; simp [tbl', ho]
    · have hne : p ≠ (K : ℤ) * wp + (off.1 : ℤ) - (H₀ : ℤ) := fun h ↦ by subst h; exact ho hco
      simp only [tbl', Function.update_of_ne ho, Function.update_of_ne hne, hq']
      cases work wp <;> rfl
  · have hne : p ≠ (K : ℤ) * wp + (off.1 : ℤ) - (H₀ : ℤ) := fun h ↦ by subst h; exact hq' hcb
    rw [Function.update_of_ne hq', Function.update_of_ne hne]

private lemma s2_sim_forward {αΓ : Type} (M₁ : SpaceTM αΓ) (c d S : ℕ) (x : List αΓ)
    (c₁ : M₁.Cfg x) (hr : Relation.ReflTransGen (M₁.StepWithinSpace x (c * S + d))
      (M₁.initCfg x) c₁) :
    ∃ c' : (s2Machine M₁ c d).Cfg x, Relation.ReflTransGen ((s2Machine M₁ c d).StepWithinSpace x S)
      ((s2Machine M₁ c d).initCfg x) c' ∧ s2DecodeCfg M₁ c d c' = c₁ ∧
      (s2Machine M₁ c d).UsesSpaceAtMost S c' := by
  let H₀ := c + d; let K := s2K c d; have hK := s2K_pos c d; let M₂ := s2Machine M₁ c d
  induction hr with
  | refl =>
    refine ⟨M₂.initCfg x, .refl, SpaceTM.Cfg.ext ?_ ?_ (funext fun _ ↦ ?_) ?_,
      M₂.usesSpaceAtMost_initCfg S x⟩ <;> simp [s2DecodeCfg, M₂, SpaceTM.initCfg_q,
        SpaceTM.initCfg_inPos, SpaceTM.initCfg_work, SpaceTM.initCfg_workPos]
  | @tail b d₁ _ hbd ih =>
    rcases ih with ⟨c', hrc', hdec, hsp'⟩
    rcases SpaceTM.stepWithinSpace_iff.mp hbd with ⟨_, hdS, hstep⟩
    rcases SpaceTM.step_iff.mp hstep with ⟨hna, hnr, w₁', dIn, dW₁, htr, hdin, hpos, hw⟩
    have hq₁ : c'.q.1 = b.q := by simpa [s2DecodeCfg] using congrArg SpaceTM.Cfg.q hdec
    have hin₁ : c'.inPos = b.inPos := by simpa [s2DecodeCfg] using congrArg SpaceTM.Cfg.inPos hdec
    have hwp₁ : (K : ℤ) * c'.workPos + (c'.q.2.1 : ℤ) - (H₀ : ℤ) = b.workPos := by
      simpa [s2DecodeCfg, K, H₀] using congrArg SpaceTM.Cfg.workPos hdec
    have htap₁ : ∀ p, (c'.work (compBlock K H₀ p)).bind (fun tbl ↦ tbl (compOff K H₀ hK p)) =
        b.work p := fun p ↦ by simpa [s2DecodeCfg] using congrFun (congrArg SpaceTM.Cfg.work hdec) p
    have ⟨hcb, hco⟩ := comp_div_mod_unique hK (H₀ := H₀) c'.workPos c'.q.2; rw [hwp₁] at hcb hco
    let tbl' : M₂.W := Function.update ((c'.work c'.workPos).getD fun _ ↦ none) c'.q.2 w₁'
    let c'' : M₂.Cfg x := ⟨(d₁.q, stepOff K hK c'.q.2 dW₁), dIn.moveNat c'.inPos x.length,
      HeadMove.moveNat_le c'.inPos_le _, Function.update c'.work c'.workPos (some tbl'),
      c'.workPos + (stepBlock K c'.q.2 dW₁).toInt⟩
    have hst_off := compOff_step (K := K) (H₀ := H₀) hK b.workPos dW₁
    have hc''_wp : c''.workPos = compBlock K H₀ d₁.workPos := by
      dsimp only [c'']; rw [hpos, hst_off.1, hcb, hco]
    have hc''_off : c''.q.2 = compOff K H₀ hK d₁.workPos := by
      dsimp only [c'']; rw [hpos, hst_off.2, hco]
    have hsp'' : M₂.UsesSpaceAtMost S c'' := SpaceTM.usesSpaceAtMost_iff.mpr
      ⟨by rw [hc''_wp]; exact abs_compBlock_le (SpaceTM.usesSpaceAtMost_iff.mp hdS).1,
        fun q' hq' ↦ by
        have hne : q' ≠ c'.workPos := fun h ↦ by
          rw [h] at hq'; exact absurd (SpaceTM.usesSpaceAtMost_iff.mp hsp').1 (not_le_of_gt hq')
        change Function.update c'.work c'.workPos (some tbl') q' = none
        rw [Function.update_of_ne hne]; exact (SpaceTM.usesSpaceAtMost_iff.mp hsp').2 q' hq'⟩
    have hdec'' : s2DecodeCfg M₁ c d c'' = d₁ := by
      refine SpaceTM.Cfg.ext rfl
        (by change HeadMove.moveNat c'.inPos x.length dIn = d₁.inPos; rw [hin₁, ← hdin])
        (funext fun p ↦ ?_) (by dsimp only [s2DecodeCfg]; rw [hc''_wp, hc''_off, compCoord_eq])
      dsimp only [s2DecodeCfg]; rw [hw, s2Decode_work_update, hwp₁]
      exact congrFun (congrArg (fun f ↦ Function.update f b.workPos w₁') (funext htap₁)) p
    refine ⟨c'', hrc'.tail (SpaceTM.stepWithinSpace_iff.mpr ⟨hsp', hsp'', SpaceTM.step_iff.mpr ?_⟩),
      hdec'', hsp''⟩
    refine ⟨by change c'.q.1 ∉ M₁.accept; rw [hq₁]; exact hna,
      by change c'.q.1 ∉ M₁.reject; rw [hq₁]; exact hnr, some tbl', dIn, stepBlock K c'.q.2 dW₁,
      ?_, rfl, rfl, rfl⟩
    rcases hcq : c'.q with ⟨q0, off0⟩
    refine show ∃ (q₁' : M₁.Q) (w₁' : Option M₁.W) (dW₁' : HeadMove),
        M₁.trans q0 x[c'.inPos]?
          ((c'.work c'.workPos).bind fun tbl ↦ tbl off0) q₁' w₁' dIn dW₁' ∧
        c''.q = (q₁', stepOff K hK off0 dW₁') ∧
        some tbl' = some (Function.update ((c'.work c'.workPos).getD fun _ ↦ none) off0 w₁') ∧
        stepBlock K (q0, off0).2 dW₁ = stepBlock K off0 dW₁' from
      ⟨d₁.q, w₁', dW₁, ?_, by dsimp only [c'']; rw [hcq],
        by dsimp only [tbl']; rw [hcq], rfl⟩
    rw [show q0 = b.q by rw [← hq₁, hcq], hin₁, show (c'.work c'.workPos).bind (fun tbl ↦ tbl off0)
      = b.work b.workPos by rw [← htap₁ b.workPos, hcb, hco, hcq]]; exact htr

private lemma s2_sim_backward {αΓ : Type} (M₁ : SpaceTM αΓ) (c d : ℕ) (x : List αΓ) :
    ((s2Machine M₁ c d).Accepts x → M₁.Accepts x) ∧
    ((s2Machine M₁ c d).Rejects x → M₁.Rejects x) := by
  let H₀ := c + d; let K := s2K c d; have hK := s2K_pos c d; let M₂ := s2Machine M₁ c d
  have hinit : s2DecodeCfg M₁ c d (M₂.initCfg x) = M₁.initCfg x := by
    apply SpaceTM.Cfg.ext <;> simp [s2DecodeCfg, M₂, SpaceTM.initCfg_q, SpaceTM.initCfg_inPos,
      SpaceTM.initCfg_work, SpaceTM.initCfg_workPos]
  have hstep : ∀ {c'₁ c'₂ : M₂.Cfg x}, M₂.Step x c'₁ c'₂ →
      M₁.Step x (s2DecodeCfg M₁ c d c'₁) (s2DecodeCfg M₁ c d c'₂) := fun {c'₁ c'₂} h ↦ by
    rcases SpaceTM.step_iff.mp h with ⟨hna, hnr, w'₂, dIn, dB, htr, hdin, hpos, hw⟩
    rcases hcq : c'₁.q with ⟨q0, off0⟩; rw [hcq] at htr
    change ∃ q₁' w₁' dW₁,
      M₁.trans q0 x[c'₁.inPos]?
        ((c'₁.work c'₁.workPos).bind fun tbl ↦ tbl off0) q₁' w₁' dIn dW₁ ∧
      c'₂.q = (q₁', stepOff K hK off0 dW₁) ∧
      w'₂ = some (Function.update ((c'₁.work c'₁.workPos).getD fun _ ↦ none) off0 w₁') ∧
      dB = stepBlock K off0 dW₁ at htr
    rcases htr with ⟨q₁', w₁', dW₁, htrM, hq₂, rfl, rfl⟩
    have ⟨hcb, hco⟩ := comp_div_mod_unique hK (H₀ := H₀) c'₁.workPos off0
    have hst_off := compOff_step (K := K) (H₀ := H₀) hK
      ((K : ℤ) * c'₁.workPos + (off0.1 : ℤ) - (H₀ : ℤ)) dW₁
    refine SpaceTM.step_iff.mpr ⟨by change c'₁.q.1 ∉ M₁.accept; exact hna,
      by change c'₁.q.1 ∉ M₁.reject; exact hnr, w₁', dIn, dW₁,
      by dsimp only [s2DecodeCfg]; rw [hcq, hcb, hco, congrArg Prod.fst hq₂]; exact htrM,
      by simpa [s2DecodeCfg] using hdin, ?_, funext fun p ↦ by
        dsimp only [s2DecodeCfg]; rw [hw, s2Decode_work_update, hcq]⟩
    dsimp only [s2DecodeCfg]; rw [hq₂, hpos]; dsimp only
    have h1 := hst_off.1; have h2 := hst_off.2; rw [hcb] at h1; rw [hco] at h1 h2
    dsimp only [K, H₀] at h1 h2; rw [← h1, ← h2, compCoord_eq, hcq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases SpaceTM.accepts_iff.mp h with ⟨c', hr, ha⟩
    exact SpaceTM.accepts_iff.mpr ⟨s2DecodeCfg M₁ c d c',
      hinit ▸ Relation.ReflTransGen.lift (s2DecodeCfg M₁ c d) (fun _ _ ↦ hstep) _ _ hr, ha⟩
  · rcases SpaceTM.rejects_iff.mp h with ⟨c', hr, hrj⟩
    exact SpaceTM.rejects_iff.mpr ⟨s2DecodeCfg M₁ c d c',
      hinit ▸ Relation.ReflTransGen.lift (s2DecodeCfg M₁ c d) (fun _ _ ↦ hstep) _ _ hr, hrj⟩

/-- Compress any nondeterministic `k`-work-tape `MultiTapeTM k αΓ Γ` over a finite alphabet `Γ`
running in space `c * S + d` into a single-work-tape `SpaceTM αΓ` running in exact space `S`,
preserving determinism as well as unbounded acceptance and rejection soundness. -/
theorem exists_nondet_spaceTM_compress {k : ℕ} {αΓ : Type} {Γ : Type v} [Finite Γ]
    (M : MultiTapeTM k αΓ Γ) (c d : ℕ) :
    ∃ M' : SpaceTM αΓ, (M.IsDeterministic → M'.IsDeterministic) ∧
      (∀ (S : ℕ) (x : List αΓ),
        (M.AcceptsInSpace (c * S + d) x → M'.AcceptsInSpace S x) ∧
        (M.RejectsInSpace (c * S + d) x → M'.RejectsInSpace S x)) ∧
      (∀ x : List αΓ, (M'.Accepts x → M.Accepts x) ∧ (M'.Rejects x → M.Rejects x)) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Γ
  let M_re := reindexMultiTapeTM e M; let M₁ := s1Machine M_re; let M₂ := s2Machine M₁ c (d + 1)
  have hfwd : ∀ (S : ℕ) (x : List αΓ) {c₁ : M_re.Cfg x} (q₂ : S1Q k n M_re.Q),
      Relation.ReflTransGen (M_re.StepWithinSpace x (c * S + d)) (M_re.initCfg x) c₁ →
      ((if c₁.q ∈ M_re.accept then S1Q.acc else if c₁.q ∈ M_re.reject then .rej
        else .ready c₁.q (fun i ↦ c₁.work i (c₁.workPos i))) = q₂) →
      ∃ c' : M₂.Cfg x, Relation.ReflTransGen (M₂.StepWithinSpace x S) (M₂.initCfg x) c' ∧
        c'.q.1 = q₂ := fun S x _ _ hr₁ hq ↦ by
    rcases s1_sim_forward M_re hr₁ with ⟨_, _, f, _, _, _, hrf, hfq, _, _, _⟩
    rcases s2_sim_forward M₁ c (d + 1) S x f
        (by simpa [show c * S + d + 1 = c * S + (d + 1) by omega] using hrf) with
      ⟨c', hrc', hdec, _⟩
    exact ⟨c', hrc', (congrArg SpaceTM.Cfg.q hdec).trans (hfq.trans hq)⟩
  refine ⟨M₂, fun hdet ↦ s2Machine_isDeterministic M₁ c (d + 1)
      (s1Machine_isDeterministic M_re (reindexMultiTapeTM_isDeterministic e hdet)),
    fun S x ↦ ⟨fun hacc ↦ ?_, fun hrej ↦ ?_⟩,
    fun x ↦ ⟨fun h ↦ (reindexMultiTapeTM_bridges e M).2 x |>.1
        ((s1_sim_backward M_re).1 ((s2_sim_backward M₁ c (d + 1) x).1 h)),
      fun h ↦ (reindexMultiTapeTM_bridges e M).2 x |>.2
        ((s1_sim_backward M_re).2 ((s2_sim_backward M₁ c (d + 1) x).2 h))⟩⟩
  · rcases (reindexMultiTapeTM_bridges e M).1 (c * S + d) x |>.1 hacc with ⟨c₁, hr₁, ha₁⟩
    rcases hfwd S x .acc hr₁ (ite_eq_left_of_eq_true _ _ (eq_true ha₁)) with ⟨c', hrc', hcq⟩
    exact SpaceTM.acceptsInSpace_iff.mpr ⟨c', hrc', hcq⟩
  · rcases (reindexMultiTapeTM_bridges e M).1 (c * S + d) x |>.2 hrej with ⟨c₁, hr₁, hrj₁⟩
    have hna : c₁.q ∉ M_re.accept := Set.disjoint_right.mp M_re.disjoint_accept_reject hrj₁
    rcases hfwd S x .rej hr₁ (by rw [ite_eq_right_of_eq_false _ _ (eq_false hna),
      ite_eq_left_of_eq_true _ _ (eq_true hrj₁)]) with ⟨c', hrc', hcq⟩
    exact SpaceTM.rejectsInSpace_iff.mpr ⟨c', hrc', hcq⟩


end PaperLib.Computability.SchaeferHolantKernel
