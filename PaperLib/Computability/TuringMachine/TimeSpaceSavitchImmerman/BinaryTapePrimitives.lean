module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.ClockedDiagonalSim

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Register Programs, Tape Lifting, and Fenced Binary Codings

Foundational building blocks over `RegProg` and `SimSym` (`bit b | sep`) under standard Lean
axioms: simulation register `SimReg`, cross-tape frame predicates `OnlyModifies`/`OnlyModifies₂`,
fresh-tape lifting `RegProg.liftFresh`, open/fenced binary tape codings, ripple-carry addition,
and verified clear/scan primitives.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.SimReg`,
  `PaperLib.Computability.SchaeferHolantKernel.OnlyModifies`,
  `PaperLib.Computability.SchaeferHolantKernel.OnlyModifies₂`: simulation register and frame
  predicates.
- `PaperLib.Computability.SchaeferHolantKernel.RegProg.actOne`,
  `PaperLib.Computability.SchaeferHolantKernel.RegProg.liftFresh`: single-tape updates and fresh
  upper-tape lifting.
- `PaperLib.Computability.SchaeferHolantKernel.HasBinAt`,
  `PaperLib.Computability.SchaeferHolantKernel.HasFencedBinAt`,
  `PaperLib.Computability.SchaeferHolantKernel.initSepBin`,
  `PaperLib.Computability.SchaeferHolantKernel.walkBackSep`,
  `PaperLib.Computability.SchaeferHolantKernel.clearBin`: binary tape encodings and primitives.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec.actOne`,
  `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec.liftFresh`: soundness of single-tape
  actions and fresh-tape lifting.
- `PaperLib.Computability.SchaeferHolantKernel.bitsVal_addBitsAux`,
  `PaperLib.Computability.SchaeferHolantKernel.bitsVal_incFencedBits`: ripple-carry addition and
  fenced increment arithmetic.
- `PaperLib.Computability.SchaeferHolantKernel.exec_initSepBin`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_walkBackSep`,
  `PaperLib.Computability.SchaeferHolantKernel.exec_clearBin`: step-bounded tape primitives.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 4, ISBN 978-0-521-42426-4.
- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: Finite Simulation Register `SimReg`, `actOne`, and Fresh-Tape Lifting -/

/-- Finite control register shared across binary tape and `NormTM1` simulation programs. -/
@[ext] structure SimReg : Type where
  /-- General validity, non-zero, non-overflow, or loop continuation flag. -/
  ok : Bool
  /-- Arithmetic carry flag for ripple addition. -/
  carry : Bool
  /-- Simulation halting flag. -/
  halted : Bool
  /-- Simulation acceptance outcome flag. -/
  acc : Bool
  /-- Buffered read-only input symbol `input[inPos]?`. -/
  symA : Option Bool
  /-- Buffered simulated work-tape symbol. -/
  symW : Option Bool
  /-- Simulated work-tape write symbol returned by lookup. -/
  wOut : Option Bool
  /-- Simulated input-head move returned by lookup. -/
  dIn : HeadMove
  /-- Simulated work-head move returned by lookup. -/
  dW : HeadMove
  deriving DecidableEq

/-- Default initial register state (`ok := true`, all flags false/none/stay). -/
@[expose] def SimReg.init : SimReg :=
  ⟨true, false, false, false, none, none, none, .stay, .stay⟩

instance instFintypeSimReg : Fintype SimReg :=
  let toHM : Fin 3 → HeadMove := fun i ↦ match i.val with
    | 0 => .left
    | 1 => .stay
    | _ => .right
  let ofHM : HeadMove → Fin 3 := fun d ↦ match d with
    | .left => ⟨0, by omega⟩
    | .stay => ⟨1, by omega⟩
    | .right => ⟨2, by omega⟩
  Fintype.ofEquiv
    (Bool × Bool × Bool × Bool × Option Bool × Option Bool × Option Bool × Fin 3 × Fin 3)
    ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
       t.2.2.2.2.2.2.1, toHM t.2.2.2.2.2.2.2.1, toHM t.2.2.2.2.2.2.2.2⟩,
     fun r ↦ (r.ok, r.carry, r.halted, r.acc, r.symA, r.symW, r.wOut, ofHM r.dIn, ofHM r.dW),
     fun t ↦ by
       rcases t with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
       dsimp only
       have ha8 : ofHM (toHM a8) = a8 := by fin_cases a8 <;> rfl
       have ha9 : ofHM (toHM a9) = a9 := by fin_cases a9 <;> rfl
       rw [ha8, ha9],
     fun r ↦ by
       rcases r with ⟨ok, carry, halted, acc, symA, symW, wOut, dIn, dW⟩
       dsimp only
       cases dIn <;> cases dW <;> rfl⟩

/-- Predicate asserting `s₂` agrees with `s₁` on input head and all work tapes except `i`. -/
@[expose] def OnlyModifies {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (i : Fin k) (s₁ s₂ : TapeState k αΓ Γ input) : Prop :=
  s₂.inPos = s₁.inPos ∧ ∀ j : Fin k, j ≠ i → s₂.work j = s₁.work j ∧ s₂.workPos j = s₁.workPos j

/-- Predicate asserting `s₂` agrees with `s₁` on input head and all work tapes except `i₁, i₂`. -/
@[expose] def OnlyModifies₂ {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (i₁ i₂ : Fin k) (s₁ s₂ : TapeState k αΓ Γ input) : Prop :=
  s₂.inPos = s₁.inPos ∧
    ∀ j : Fin k, j ≠ i₁ → j ≠ i₂ → s₂.work j = s₁.work j ∧ s₂.workPos j = s₁.workPos j

lemma OnlyModifies.refl {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (i : Fin k) (s : TapeState k αΓ Γ input) : OnlyModifies i s s :=
  ⟨rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

lemma OnlyModifies.trans {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    {i : Fin k} {s₁ s₂ s₃ : TapeState k αΓ Γ input}
    (h₁ : OnlyModifies i s₁ s₂) (h₂ : OnlyModifies i s₂ s₃) : OnlyModifies i s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, fun j hj ↦
    ⟨(h₂.2 j hj).1.trans (h₁.2 j hj).1, (h₂.2 j hj).2.trans (h₁.2 j hj).2⟩⟩

lemma OnlyModifies.onlyModifies₂_left {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    {i₁ i₂ : Fin k} {s₁ s₂ : TapeState k αΓ Γ input} (h : OnlyModifies i₁ s₁ s₂) :
    OnlyModifies₂ i₁ i₂ s₁ s₂ :=
  ⟨h.1, fun j hj₁ _ ↦ h.2 j hj₁⟩

lemma OnlyModifies.onlyModifies₂_right {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    {i₁ i₂ : Fin k} {s₁ s₂ : TapeState k αΓ Γ input} (h : OnlyModifies i₂ s₁ s₂) :
    OnlyModifies₂ i₁ i₂ s₁ s₂ :=
  ⟨h.1, fun j _ hj₂ ↦ h.2 j hj₂⟩

lemma OnlyModifies₂.refl {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    (i₁ i₂ : Fin k) (s : TapeState k αΓ Γ input) : OnlyModifies₂ i₁ i₂ s s :=
  ⟨rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

lemma OnlyModifies₂.trans {k : ℕ} {αΓ : Type u} {Γ : Type v} {input : List αΓ}
    {i₁ i₂ : Fin k} {s₁ s₂ s₃ : TapeState k αΓ Γ input}
    (h₁ : OnlyModifies₂ i₁ i₂ s₁ s₂) (h₂ : OnlyModifies₂ i₁ i₂ s₂ s₃) :
    OnlyModifies₂ i₁ i₂ s₁ s₃ :=
  ⟨h₂.1.trans h₁.1, fun j hj₁ hj₂ ↦
    ⟨(h₂.2 j hj₁ hj₂).1.trans (h₁.2 j hj₁ hj₂).1,
     (h₂.2 j hj₁ hj₂).2.trans (h₁.2 j hj₁ hj₂).2⟩⟩

/-- Atomic `RegProg` updating only work tape `i` and register `r`, leaving `inPos` and all other
work tapes unchanged. -/
@[expose] def RegProg.actOne {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v} (i : Fin k)
    (g : σ → Option Γ → σ × Option Γ × HeadMove) : RegProg σ k αΓ Γ :=
  .act fun r _ w ↦
    let res := g r (w i)
    (res.1, Function.update w i res.2.1, .stay, Function.update (fun _ ↦ .stay) i res.2.2)

/-- Operational step rule for `RegProg.actOne`. -/
theorem RegProg.Exec.actOne {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (i : Fin k) (g : σ → Option Γ → σ × Option Γ × HeadMove)
    {input : List αΓ} {r : σ} {s : TapeState k αΓ Γ input} {bound : ℕ}
    (hs : s.UsesSpace bound)
    (hpos : |s.workPos i + (g r (s.work i (s.workPos i))).2.2.toInt| ≤ (bound : ℤ))
    (hs_w : (g r (s.work i (s.workPos i))).2.1 = none ∨ |s.workPos i| ≤ (bound : ℤ)) :
    let res := g r (s.work i (s.workPos i))
    let s' : TapeState k αΓ Γ input :=
      ⟨s.inPos, s.inPos_le,
       Function.update s.work i (Function.update (s.work i) (s.workPos i) res.2.1),
       Function.update s.workPos i (s.workPos i + res.2.2.toInt)⟩
    (RegProg.actOne i g).Exec input (r, s) (res.1, s') 1 bound ∧
      s'.UsesSpace bound ∧ OnlyModifies i s s' := by
  intro res s'
  let f : RegTapeAction σ k αΓ Γ := fun r _ w ↦
    let q := g r (w i)
    (q.1, Function.update w i q.2.1, .stay, Function.update (fun _ ↦ .stay) i q.2.2)
  have hs_apply : s.apply (f.toTapeAction r) = s' := by
    apply TapeState.ext
    · simp [s', TapeState.apply_inPos, f, HeadMove.moveNat_stay]
    · funext j p
      simp only [s', res, TapeState.apply_work, f, RegTapeAction.toTapeAction_apply]
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_eq_self]
    · funext j
      simp only [s', res, TapeState.apply_workPos, f, RegTapeAction.toTapeAction_apply]
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj]
  have hs' : s'.UsesSpace bound := by
    intro j
    by_cases hj : j = i
    · subst hj
      refine ⟨by simpa [s', Function.update_self] using hpos, fun p hp ↦ ?_⟩
      simp only [s', Function.update_self]
      by_cases hp' : p = s.workPos j
      · subst hp'
        rcases hs_w with hnone | hle
        · simp [Function.update_self, hnone, res]
        · exact absurd hle (not_le_of_gt hp)
      · rw [Function.update_of_ne hp']
        exact (hs j).2 p hp
    · refine ⟨by simpa [s', Function.update_of_ne hj] using (hs j).1, fun p hp ↦ ?_⟩
      simpa [s', Function.update_of_ne hj] using (hs j).2 p hp
  refine ⟨?_, hs', ⟨rfl, fun j hj ↦ ⟨by simp [s', Function.update_of_ne hj],
    by simp [s', Function.update_of_ne hj]⟩⟩⟩
  have he := RegProg.Exec.act (f := f) hs (hs_apply ▸ hs')
  rw [hs_apply] at he
  exact he

/-- Lift a `k`-tape `RegProg` over `SimSym` to operate on upper tapes `[k₁ .. k₁ + k - 1]` of
a `(k₁ + k)`-tape machine over `SimSym ⊕ SimSym`, leaving lower tapes `[0 .. k₁ - 1]` fixed. -/
@[expose] def RegProg.liftFresh {σ : Type} {k : ℕ} (k₁ : ℕ) :
    RegProg σ k Bool SimSym → RegProg σ (k₁ + k) Bool (SimSym ⊕ SimSym)
  | .skip => .skip
  | .act f => .act fun r a w ↦
      let wSub : Fin k → Option SimSym := fun i ↦
        (w ⟨k₁ + i.1, by omega⟩).bind (Sum.elim (fun _ ↦ none) some)
      let res := f r a wSub
      (res.1,
       fun j ↦ if hj : k₁ ≤ j.1 then (res.2.1 ⟨j.1 - k₁, by omega⟩).map Sum.inr else w j,
       res.2.2.1,
       fun j ↦ if hj : k₁ ≤ j.1 then res.2.2.2 ⟨j.1 - k₁, by omega⟩ else .stay)
  | .seq p₁ p₂ => .seq (p₁.liftFresh k₁) (p₂.liftFresh k₁)
  | .ite c p₁ p₂ => .ite
      (fun r a w ↦ c r a fun i ↦ (w ⟨k₁ + i.1, by omega⟩).bind (Sum.elim (fun _ ↦ none) some))
      (p₁.liftFresh k₁) (p₂.liftFresh k₁)
  | .whileLoop c b => .whileLoop
      (fun r a w ↦ c r a fun i ↦ (w ⟨k₁ + i.1, by omega⟩).bind (Sum.elim (fun _ ↦ none) some))
      (b.liftFresh k₁)

private def liftFreshLoc {σ : Type} {k : ℕ} (k₁ : ℕ) :
    ∀ p : RegProg σ k Bool SimSym, p.Loc → (p.liftFresh k₁).Loc
  | .skip, q => Empty.elim q
  | .act _, () => ()
  | .seq p₁ _p₂, .inl q => .inl (liftFreshLoc k₁ p₁ q)
  | .seq _p₁ p₂, .inr q => .inr (liftFreshLoc k₁ p₂ q)
  | .ite _ _ _, .inl () => .inl ()
  | .ite _ p₁ _p₂, .inr (.inl q) => .inr (.inl (liftFreshLoc k₁ p₁ q))
  | .ite _ _p₁ p₂, .inr (.inr q) => .inr (.inr (liftFreshLoc k₁ p₂ q))
  | .whileLoop _ _, .inl () => .inl ()
  | .whileLoop _ b, .inr q => .inr (liftFreshLoc k₁ b q)

private lemma liftFresh_entry {σ : Type} {k : ℕ} (k₁ : ℕ) (p : RegProg σ k Bool SimSym) :
    (p.liftFresh k₁).entry = p.entry.map (liftFreshLoc k₁ p) := by
  induction p with
  | skip => rfl
  | act _ => rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [RegProg.liftFresh, RegProg.entry_seq, ih₁, ih₂]
    cases p₁.entry <;> cases p₂.entry <;> rfl
  | ite _ _ _ => rfl
  | whileLoop _ _ => rfl

private lemma liftFresh_stepLoc {σ : Type} {k : ℕ} (k₁ : ℕ) (p : RegProg σ k Bool SimSym)
    (loc : p.Loc) (r : σ) (a : Option Bool) (w : Fin (k₁ + k) → Option (SimSym ⊕ SimSym))
    (hw : ∀ i : Fin k, ∃ o : Option SimSym, w ⟨k₁ + i.1, by omega⟩ = o.map Sum.inr) :
    let wSub : Fin k → Option SimSym := fun i ↦
      (w ⟨k₁ + i.1, by omega⟩).bind (Sum.elim (fun _ ↦ none) some)
    let res := p.stepLoc loc r a wSub
    (p.liftFresh k₁).stepLoc (liftFreshLoc k₁ p loc) r a w =
      (res.1.map (liftFreshLoc k₁ p), res.2.1,
       fun j ↦ if hj : k₁ ≤ j.1 then (res.2.2.1 ⟨j.1 - k₁, by omega⟩).map Sum.inr else w j,
       res.2.2.2.1,
       fun j ↦ if hj : k₁ ≤ j.1 then res.2.2.2.2 ⟨j.1 - k₁, by omega⟩ else .stay) := by
  induction p with
  | skip => exact Empty.elim loc
  | act f => cases loc; rfl
  | seq p₁ p₂ ih₁ ih₂ =>
    cases loc with
    | inl q₁ =>
      dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_seq_inl, RegProg.stepLoc_seq_inl, ih₁ q₁, liftFresh_entry]
      dsimp only; generalize p₁.stepLoc q₁ r a _ = res
      cases res.1 <;> cases p₂.entry <;> rfl
    | inr q₂ =>
      dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_seq_inr, RegProg.stepLoc_seq_inr, ih₂ q₂]
      dsimp only; generalize p₂.stepLoc q₂ r a _ = res
      cases res.1 <;> rfl
  | ite c p₁ p₂ ih₁ ih₂ =>
    rcases loc with ⟨⟩ | (q₁ | q₂)
    · dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_ite_inl, RegProg.stepLoc_ite_inl, liftFresh_entry, liftFresh_entry]
      split_ifs with hc
      · simp only [Option.map_map, TapeAction.noop_apply]
        refine Prod.ext (by cases p₁.entry <;> rfl) (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
        · funext j; by_cases hj : k₁ ≤ j.1
          · simp only [hj, ↓reduceDIte]
            have hj_lt : j.1 < k₁ + k := j.isLt
            rcases hw ⟨j.1 - k₁, by omega⟩ with ⟨o, ho⟩
            have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at ho
            have hbind : (w ⟨k₁ + (j.1 - k₁), by omega⟩).bind
                (Sum.elim (fun _ ↦ none) some) = o := by
              rw [heq, ho]; cases o <;> rfl
            rw [hbind, ho]
          · simp [hj]
        · funext j; by_cases hj : k₁ ≤ j.1 <;> simp [hj]
      · simp only [Option.map_map, TapeAction.noop_apply]
        refine Prod.ext (by cases p₂.entry <;> rfl) (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
        · funext j; by_cases hj : k₁ ≤ j.1
          · simp only [hj, ↓reduceDIte]
            have hj_lt : j.1 < k₁ + k := j.isLt
            rcases hw ⟨j.1 - k₁, by omega⟩ with ⟨o, ho⟩
            have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at ho
            have hbind : (w ⟨k₁ + (j.1 - k₁), by omega⟩).bind
                (Sum.elim (fun _ ↦ none) some) = o := by
              rw [heq, ho]; cases o <;> rfl
            rw [hbind, ho]
          · simp [hj]
        · funext j; by_cases hj : k₁ ≤ j.1 <;> simp [hj]
    · dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_ite_inr_inl, RegProg.stepLoc_ite_inr_inl, ih₁ q₁]
      dsimp only; generalize p₁.stepLoc q₁ r a _ = res
      cases res.1 <;> rfl
    · dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_ite_inr_inr, RegProg.stepLoc_ite_inr_inr, ih₂ q₂]
      dsimp only; generalize p₂.stepLoc q₂ r a _ = res
      cases res.1 <;> rfl
  | whileLoop c b ih =>
    rcases loc with ⟨⟩ | q
    · dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_whileLoop_inl, RegProg.stepLoc_whileLoop_inl, liftFresh_entry]
      split_ifs with hc
      · simp only [TapeAction.noop_apply]
        refine Prod.ext (by cases b.entry <;> rfl) (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
        · funext j; by_cases hj : k₁ ≤ j.1
          · simp only [hj, ↓reduceDIte]
            have hj_lt : j.1 < k₁ + k := j.isLt
            rcases hw ⟨j.1 - k₁, by omega⟩ with ⟨o, ho⟩
            have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at ho
            have hbind : (w ⟨k₁ + (j.1 - k₁), by omega⟩).bind
                (Sum.elim (fun _ ↦ none) some) = o := by
              rw [heq, ho]; cases o <;> rfl
            rw [hbind, ho]
          · simp [hj]
        · funext j; by_cases hj : k₁ ≤ j.1 <;> simp [hj]
      · simp only [TapeAction.noop_apply]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
        · funext j; by_cases hj : k₁ ≤ j.1
          · simp only [hj, ↓reduceDIte]
            have hj_lt : j.1 < k₁ + k := j.isLt
            rcases hw ⟨j.1 - k₁, by omega⟩ with ⟨o, ho⟩
            have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at ho
            have hbind : (w ⟨k₁ + (j.1 - k₁), by omega⟩).bind
                (Sum.elim (fun _ ↦ none) some) = o := by
              rw [heq, ho]; cases o <;> rfl
            rw [hbind, ho]
          · simp [hj]
        · funext j; by_cases hj : k₁ ≤ j.1 <;> simp [hj]
    · dsimp only [RegProg.liftFresh, liftFreshLoc]
      rw [RegProg.stepLoc_whileLoop_inr, RegProg.stepLoc_whileLoop_inr, ih q]
      dsimp only
      generalize b.stepLoc q r a _ = res
      cases res.1 <;> rfl

/-- Lifted execution theorem: running `p` on tapes `[0 .. k - 1]` lifts cleanly to running
`p.liftFresh k₁` on upper tapes `[k₁ .. k₁ + k - 1]`, preserving lower tapes `[0 .. k₁ - 1]`
verbatim within space `max S₀ bound`. -/
theorem RegProg.Exec.liftFresh {σ : Type} {k : ℕ} (k₁ : ℕ) {p : RegProg σ k Bool SimSym}
    {input : List Bool} {r₁ r₂ : σ} {s₁ s₂ : TapeState k Bool SimSym input}
    {steps bound S₀ : ℕ} (he : p.Exec input (r₁, s₁) (r₂, s₂) steps bound)
    {s₁' : TapeState (k₁ + k) Bool (SimSym ⊕ SimSym) input}
    (hS₀ : ∀ j : Fin (k₁ + k), j.1 < k₁ →
      |s₁'.workPos j| ≤ (S₀ : ℤ) ∧ ∀ p : ℤ, (S₀ : ℤ) < |p| → s₁'.work j p = none)
    (hin : s₁'.inPos = s₁.inPos)
    (hw : ∀ i : Fin k, ∀ p : ℤ, s₁'.work ⟨k₁ + i.1, by omega⟩ p = (s₁.work i p).map Sum.inr)
    (hpos : ∀ i : Fin k, s₁'.workPos ⟨k₁ + i.1, by omega⟩ = s₁.workPos i) :
    let s₂' : TapeState (k₁ + k) Bool (SimSym ⊕ SimSym) input :=
      ⟨s₂.inPos, s₂.inPos_le,
       fun j p ↦ if hj : k₁ ≤ j.1 then
         (s₂.work ⟨j.1 - k₁, by omega⟩ p).map Sum.inr else s₁'.work j p,
       fun j ↦ if hj : k₁ ≤ j.1 then s₂.workPos ⟨j.1 - k₁, by omega⟩ else s₁'.workPos j⟩
    (p.liftFresh k₁).Exec input (r₁, s₁') (r₂, s₂') steps (max S₀ bound) := by
  intro s₂'
  let liftState : Option p.Loc × RegState σ k Bool SimSym input →
      Option (p.liftFresh k₁).Loc × RegState σ (k₁ + k) Bool (SimSym ⊕ SimSym) input :=
    fun st ↦
      (st.1.map (liftFreshLoc k₁ p), st.2.1,
       ⟨st.2.2.inPos, st.2.2.inPos_le,
        fun j p ↦ if hj : k₁ ≤ j.1 then (st.2.2.work ⟨j.1 - k₁, by omega⟩ p).map Sum.inr
          else s₁'.work j p,
        fun j ↦ if hj : k₁ ≤ j.1 then st.2.2.workPos ⟨j.1 - k₁, by omega⟩ else s₁'.workPos j⟩)
  have hs₁'_eq : liftState (p.entry, r₁, s₁) = ((p.liftFresh k₁).entry, r₁, s₁') := by
    refine Prod.ext (liftFresh_entry k₁ p).symm (Prod.ext rfl ?_)
    apply TapeState.ext hin.symm
    · funext j x; by_cases hj : k₁ ≤ j.1
      · simp only [liftState, hj, ↓reduceDIte]
        have hj_lt : j.1 < k₁ + k := j.isLt
        have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
          Fin.ext (by dsimp only; omega)
        rw [← hw ⟨j.1 - k₁, by omega⟩ x, heq]
      · simp [liftState, hj]
    · funext j; by_cases hj : k₁ ≤ j.1
      · simp only [liftState, hj, ↓reduceDIte]
        have hj_lt : j.1 < k₁ + k := j.isLt
        have heq : (⟨k₁ + (j.1 - k₁), by omega⟩ : Fin (k₁ + k)) = j :=
          Fin.ext (by dsimp only; omega)
        rw [← hpos ⟨j.1 - k₁, by omega⟩, heq]
      · simp [liftState, hj]
  have hs₂'_eq : liftState (none, r₂, s₂) = (none, r₂, s₂') := rfl
  rw [RegProg.exec_def, ← hs₁'_eq, ← hs₂'_eq]
  refine he.map liftState fun a b ⟨ha, hb, loc, hloc, hst⟩ ↦ ?_
  have huse : ∀ st : Option p.Loc × RegState σ k Bool SimSym input,
      st.2.2.UsesSpace bound → (liftState st).2.2.UsesSpace (max S₀ bound) := fun st hst j ↦ by
    by_cases hj : k₁ ≤ j.1
    · refine ⟨by
        simp only [liftState, hj, ↓reduceDIte]
        exact (hst ⟨j.1 - k₁, by omega⟩).1.trans (Int.ofNat_le.mpr (le_max_right _ _)),
        fun x hx ↦ ?_⟩
      simp only [liftState, hj, ↓reduceDIte]
      rw [(hst ⟨j.1 - k₁, by omega⟩).2 x (lt_of_le_of_lt (by omega) hx), Option.map_none]
    · have hjlt : j.1 < k₁ := by omega
      refine ⟨by
        simp only [liftState, hj, ↓reduceDIte]
        exact (hS₀ j hjlt).1.trans (Int.ofNat_le.mpr (le_max_left _ _)),
        fun x hx ↦ ?_⟩
      simp only [liftState, hj, ↓reduceDIte]
      exact (hS₀ j hjlt).2 x (lt_of_le_of_lt (by omega) hx)
  refine ⟨huse a ha, huse b hb, liftFreshLoc k₁ p loc, by simp [liftState, hloc], ?_⟩
  subst hst
  have hw_a : ∀ i : Fin k, ∃ o : Option SimSym,
      ((liftState a).2.2.work ⟨k₁ + i.1, by omega⟩
        ((liftState a).2.2.workPos ⟨k₁ + i.1, by omega⟩)) = o.map Sum.inr := fun i ↦ by
    refine ⟨a.2.2.work i (a.2.2.workPos i), ?_⟩
    simp only [liftState, show k₁ ≤ k₁ + i.1 by omega, ↓reduceDIte]
    have hi : (⟨k₁ + i.1 - k₁, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    rw [hi]
  have hstep := liftFresh_stepLoc k₁ p loc a.2.1 (input[a.2.2.inPos]?)
    (fun j ↦ (liftState a).2.2.work j ((liftState a).2.2.workPos j)) hw_a
  have hwSub : (fun i : Fin k ↦
      (((liftState a).2.2.work ⟨k₁ + i.1, by omega⟩
        ((liftState a).2.2.workPos ⟨k₁ + i.1, by omega⟩))).bind (Sum.elim (fun _ ↦ none) some)) =
      fun i ↦ a.2.2.work i (a.2.2.workPos i) := by
    funext i
    simp only [liftState, show k₁ ≤ k₁ + i.1 by omega, ↓reduceDIte]
    have hi : (⟨k₁ + i.1 - k₁, by omega⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
    rw [hi]; cases a.2.2.work i (a.2.2.workPos i) <;> rfl
  dsimp only [liftState] at hstep ⊢
  rw [hwSub] at hstep
  simp only [hstep]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  apply TapeState.ext
  · rfl
  · funext j x
    by_cases hj : k₁ ≤ j.1
    · simp only [hj, ↓reduceDIte, Function.update]
      by_cases hx : x = a.2.2.workPos ⟨j.1 - k₁, by omega⟩
      · subst hx; simp
      · simp [hx]
    · simp only [hj, ↓reduceDIte]
      have hupd : Function.update (s₁'.work j) (s₁'.workPos j) (s₁'.work j (s₁'.workPos j)) =
          s₁'.work j := Function.update_eq_self _ _
      rw [hupd]
  · funext j; by_cases hj : k₁ ≤ j.1
    · simp [hj]
    · simp [hj]

/-! ### Section 2: Binary Tape Coding, Fenced Counters, and Bitlist Lemmas -/

/-- Bounded binary encoding on `[0, v.length)` with `.sep` fences at both `-1` and `v.length`. -/
@[expose] def encodeFencedBits (v : List Bool) (j : ℤ) : Option SimSym :=
  if j = -1 ∨ j = (v.length : ℤ) then some .sep
  else if 0 ≤ j ∧ j < (v.length : ℤ) then some (.bit (v.getD j.toNat false))
  else none

lemma encodeFencedBits_def (v : List Bool) (j : ℤ) :
    encodeFencedBits v j =
      if j = -1 ∨ j = (v.length : ℤ) then some .sep
      else if 0 ≤ j ∧ j < (v.length : ℤ) then some (.bit (v.getD j.toNat false))
      else none := rfl

/-- Tape `i` holds binary bitlist `v` via `encodeBits v` with head parked at sentinel `-1`. -/
@[expose] def HasBinAt {k : ℕ} {αΓ : Type u} {input : List αΓ}
    (s : TapeState k αΓ SimSym input) (i : Fin k) (v : List Bool) : Prop :=
  s.workPos i = -1 ∧ s.work i = encodeBits v

/-- Tape `i` holds fenced binary bitlist `v` via `encodeFencedBits v` with head at `-1`. -/
@[expose] def HasFencedBinAt {k : ℕ} {αΓ : Type u} {input : List αΓ}
    (s : TapeState k αΓ SimSym input) (i : Fin k) (v : List Bool) : Prop :=
  s.workPos i = -1 ∧ s.work i = encodeFencedBits v

lemma hasBinAt_space {k : ℕ} {αΓ : Type u} {input : List αΓ}
    {s : TapeState k αΓ SimSym input} {i : Fin k} {v : List Bool} (h : HasBinAt s i v) :
    |s.workPos i| ≤ (max 1 v.length : ℤ) ∧
    ∀ j : ℤ, (max 1 v.length : ℤ) < |j| → s.work i j = none := by
  have hmax1 : (1 : ℤ) ≤ max 1 v.length := by exact_mod_cast le_max_left 1 v.length
  have hmax2 : (v.length : ℤ) ≤ max 1 v.length := by exact_mod_cast le_max_right 1 v.length
  refine ⟨by rw [h.1]; simp, fun j hj ↦ ?_⟩
  rw [h.2, encodeBits_def]
  rcases le_or_gt 0 j with hj0 | hj0
  · rw [abs_of_nonneg hj0] at hj
    have h1 : j ≠ -1 := by omega
    have h2 : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
    simp [h1, h2]
  · rw [abs_of_neg hj0] at hj
    have h1 : j ≠ -1 := by omega
    have h2 : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
    simp [h1, h2]

lemma hasFencedBinAt_space {k : ℕ} {αΓ : Type u} {input : List αΓ}
    {s : TapeState k αΓ SimSym input} {i : Fin k} {v : List Bool} (h : HasFencedBinAt s i v) :
    |s.workPos i| ≤ (v.length + 1 : ℤ) ∧
    ∀ j : ℤ, (v.length + 1 : ℤ) < |j| → s.work i j = none := by
  refine ⟨by rw [h.1]; simp, fun j hj ↦ ?_⟩
  rw [h.2]; dsimp only [encodeFencedBits]
  rcases le_or_gt 0 j with hj0 | hj0
  · rw [abs_of_nonneg hj0] at hj
    by_cases h1 : j = -1 ∨ j = (v.length : ℤ)
    · exfalso; rcases h1 with h1 | h1 <;> omega
    · have h2 : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
      simp [h1, h2]
  · rw [abs_of_neg hj0] at hj
    by_cases h1 : j = -1 ∨ j = (v.length : ℤ)
    · exfalso; rcases h1 with h1 | h1 <;> omega
    · have h2 : ¬ (0 ≤ j ∧ j < (v.length : ℤ)) := by omega
      simp [h1, h2]

lemma encodeBits_sep {v : List Bool} : encodeBits v (-1) = some .sep := rfl

lemma encodeBits_lt_neg_one {v : List Bool} {j : ℤ} (hj : j < -1) : encodeBits v j = none := by
  rw [encodeBits_def]; split_ifs <;> first | omega | rfl

lemma encodeBits_ge_len {v : List Bool} {j : ℤ} (hj : (v.length : ℤ) ≤ j) :
    encodeBits v j = none := by
  rw [encodeBits_def]; split_ifs <;> first | omega | rfl

lemma encodeBits_nat {v : List Bool} {d : ℕ} (hd : d < v.length) :
    encodeBits v (d : ℤ) = some (.bit (v.getD d false)) := by
  rw [encodeBits_def]
  by_cases h1 : (d : ℤ) = -1
  · omega
  · have h2 : 0 ≤ (d : ℤ) ∧ (d : ℤ) < (v.length : ℤ) := by omega
    simp [h1, h2, Int.toNat_natCast]

lemma encodeBits_ne_sep (v : List Bool) (n : ℕ) : encodeBits v (n : ℤ) ≠ some .sep := by
  by_cases hn : n < v.length
  · rw [encodeBits_nat hn]; simp
  · rw [encodeBits_ge_len (by omega)]; simp

lemma encodeFencedBits_sep_left {v : List Bool} : encodeFencedBits v (-1) = some .sep := by
  simp [encodeFencedBits]

lemma encodeFencedBits_sep_right {v : List Bool} :
    encodeFencedBits v (v.length : ℤ) = some .sep := by
  simp [encodeFencedBits]

lemma encodeFencedBits_nat {v : List Bool} {d : ℕ} (hd : d < v.length) :
    encodeFencedBits v (d : ℤ) = some (.bit (v.getD d false)) := by
  dsimp only [encodeFencedBits]
  have h11 : (d : ℤ) ≠ -1 := by omega
  have h12 : d ≠ v.length := by omega
  have h2 : 0 ≤ (d : ℤ) ∧ (d : ℤ) < (v.length : ℤ) := by omega
  simp [h11, h12, h2, Int.toNat_natCast]

lemma encodeFencedBits_ne_sep (v : List Bool) {n : ℕ} (hn : n < v.length) :
    encodeFencedBits v (n : ℤ) ≠ some .sep := by
  rw [encodeFencedBits_nat hn]; simp

/-- Pure LSB-first ripple addition with carry bit. -/
@[expose] def addBitsAux (c : Bool) : List Bool → List Bool → List Bool
  | [], [] => if c then [true] else []
  | a :: as, [] => xor a c :: addBitsAux (a && c) as []
  | [], b :: bs => xor b c :: addBitsAux (b && c) [] bs
  | a :: as, b :: bs =>
      xor a (xor b c) :: addBitsAux ((a && b) || (a && c) || (b && c)) as bs

/-- Exact natural-number value of `addBitsAux c u v`. -/
theorem bitsVal_addBitsAux (c : Bool) (u v : List Bool) :
    bitsVal (addBitsAux c u v) = bitsVal u + bitsVal v + (if c then 1 else 0) := by
  induction u generalizing c v with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [addBitsAux]
    | cons b bs ih =>
      cases b <;> cases c <;> simp [addBitsAux, ih] <;> omega
  | cons a as iha =>
    cases v with
    | nil =>
      cases a <;> cases c <;> simp [addBitsAux, iha] <;> omega
    | cons b bs =>
      cases a <;> cases b <;> cases c <;> simp [addBitsAux, iha] <;> omega

/-- Length upper bound for `addBitsAux c u v`. -/
theorem length_addBitsAux_le (c : Bool) (u v : List Bool) :
    (addBitsAux c u v).length ≤ max u.length v.length + 1 := by
  induction u generalizing c v with
  | nil =>
    induction v generalizing c with
    | nil => cases c <;> simp [addBitsAux]
    | cons b bs ih =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.zero_max]
      have := ih (b && c); simp only [List.length_nil, Nat.zero_max] at this; omega
  | cons a as iha =>
    cases v with
    | nil =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.max_zero]
      have := iha (a && c) []; simp only [List.length_nil, Nat.max_zero] at this; omega
    | cons b bs =>
      simp only [addBitsAux, List.length_cons]
      have := iha ((a && b) || (a && c) || (b && c)) bs; omega

/-- Strict upper bound `bitsVal v < 2 ^ v.length`. -/
theorem bitsVal_lt_two_pow_length (v : List Bool) : bitsVal v < 2 ^ v.length := by
  induction v with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp [pow_succ'] <;> omega

/-- Canonical bitlength bound `n + 1 ≤ 2 ^ (natToBits n).length`. -/
theorem succ_le_two_pow_length_natToBits (n : ℕ) : n + 1 ≤ 2 ^ (natToBits n).length := by
  have h := bitsVal_lt_two_pow_length (natToBits n)
  simp only [bitsVal_natToBits] at h
  omega

lemma getD_lt_trailingOnes {v : List Bool} {m : ℕ} (hm : m < trailingOnes v) :
    v.getD m false = true := by
  induction v generalizing m with
  | nil => simp at hm
  | cons b bs ih =>
    cases b with
    | false => simp at hm
    | true =>
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [trailingOnes_cons_true] at hm
        exact ih (by omega)

lemma getD_trailingOnes_false {v : List Bool} (h : trailingOnes v < v.length) :
    v.getD (trailingOnes v) false = false := by
  induction v with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [trailingOnes_cons_true, List.length_cons] at h ⊢
      exact ih (by omega)

lemma incBits_length_eq (v : List Bool) :
    (incBits v).length = if trailingOnes v = v.length then v.length + 1 else v.length := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp
    | true =>
      simp only [incBits_cons_true, trailingOnes_cons_true, List.length_cons, ih]
      by_cases h : trailingOnes bs = bs.length <;> simp [h]

lemma incBits_getD (v : List Bool) {j : ℕ} (hj : j < (incBits v).length) :
    (incBits v).getD j false =
      if j < trailingOnes v then false
      else if j = trailingOnes v then true
      else v.getD j false := by
  induction v generalizing j with
  | nil =>
    simp only [incBits_nil, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | cons b bs ih =>
    cases b with
    | false =>
      cases j <;> simp [List.getD_eq_getElem?_getD]
    | true =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [incBits_cons_true, List.length_cons] at hj
        simp only [incBits_cons_true, trailingOnes_cons_true, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ]
        have hrec := @ih j' (by omega)
        simp only [List.getD_eq_getElem?_getD] at hrec
        rw [hrec]
        split_ifs <;> first | omega | rfl

lemma getD_lt_trailingZeros {v : List Bool} {m : ℕ} (hm : m < trailingZeros v) :
    v.getD m false = false := by
  induction v generalizing m with
  | nil => simp at hm
  | cons b bs ih =>
    cases b with
    | true => simp at hm
    | false =>
      cases m with
      | zero => rfl
      | succ m' =>
        simp only [trailingZeros_cons_false] at hm
        exact ih (by omega)

lemma trailingZeros_eq_len_iff (v : List Bool) :
    trailingZeros v = v.length ↔ bitsVal v = 0 := by
  induction v with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | false => simp [ih]
    | true => simp

lemma getD_trailingZeros_true {v : List Bool} (hv : 0 < bitsVal v) :
    v.getD (trailingZeros v) false = true := by
  induction v with
  | nil => simp at hv
  | cons b bs ih =>
    cases b with
    | true => rfl
    | false =>
      have hbs : 0 < bitsVal bs := by simp at hv; omega
      simp only [trailingZeros_cons_false, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      exact ih hbs

lemma decBits_getD {v : List Bool} (hv : 0 < bitsVal v) {j : ℕ} (hj : j < v.length) :
    (decBits v).getD j false =
      if j < trailingZeros v then true
      else if j = trailingZeros v then false
      else v.getD j false := by
  induction v generalizing j with
  | nil => simp at hv
  | cons b bs ih =>
    cases b with
    | true =>
      cases j <;> simp [List.getD_eq_getElem?_getD]
    | false =>
      have hbs : 0 < bitsVal bs := by simp at hv; omega
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.length_cons] at hj
        simp only [decBits_cons_false, trailingZeros_cons_false, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ]
        have hrec := @ih hbs j' (by omega)
        simp only [List.getD_eq_getElem?_getD] at hrec
        rw [hrec]
        split_ifs <;> first | omega | rfl

/-- Equivalent characterization `trailingOnes v < v.length ↔ bitsVal v + 1 < 2 ^ v.length`. -/
theorem trailingOnes_lt_iff_succ_lt (v : List Bool) :
    trailingOnes v < v.length ↔ bitsVal v + 1 < 2 ^ v.length := by
  induction v with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | false =>
      have hlt := bitsVal_lt_two_pow_length bs
      simp only [trailingOnes_cons_false, List.length_cons, bitsVal_cons, Bool.false_eq_true,
        ↓reduceIte, zero_add, pow_succ']
      constructor <;> intro _ <;> omega
    | true =>
      simp only [trailingOnes_cons_true, List.length_cons, bitsVal_cons, ↓reduceIte, pow_succ']
      omega

/-- Fixed-width increment on bitlist `v`, resetting to all zeros on overflow. -/
@[expose] def incFencedBits (v : List Bool) : List Bool :=
  if bitsVal v + 1 < 2 ^ v.length then incBits v else List.replicate v.length false

lemma incFencedBits_def (v : List Bool) :
    incFencedBits v =
      if bitsVal v + 1 < 2 ^ v.length then incBits v else List.replicate v.length false := rfl

/-- Fenced binary increment preserves bitlist length. -/
@[simp, grind =] theorem length_incFencedBits (v : List Bool) :
    (incFencedBits v).length = v.length := by
  dsimp only [incFencedBits]
  split_ifs with h
  · have hlt : trailingOnes v < v.length := (trailingOnes_lt_iff_succ_lt v).mpr h
    have hne : trailingOnes v ≠ v.length := by omega
    simp [incBits_length_eq, hne]
  · simp

/-- Numerical value of fenced binary increment (wraps to `0` on overflow). -/
theorem bitsVal_incFencedBits (v : List Bool) :
    bitsVal (incFencedBits v) = if bitsVal v + 1 < 2 ^ v.length then bitsVal v + 1 else 0 := by
  dsimp only [incFencedBits]
  split_ifs with h
  · exact bitsVal_incBits v
  · have hrep : ∀ n : ℕ, bitsVal (List.replicate n false) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    exact hrep v.length

/-! ### Section 3: Core Verified Tape Primitives -/

/-- Initialize sentinel `.sep` at coordinate `-1` on blank tape `i`. -/
@[expose] def initSepBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r _ ↦ (r, none, .left))
       (.actOne i fun r _ ↦ (r, some .sep, .stay))

/-- Correctness of `initSepBin`. -/
theorem exec_initSepBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} (hb : 1 ≤ bound)
    (hs : s.UsesSpace bound) (hi0 : s.workPos i = 0) (hw0 : s.work i = fun _ ↦ none) :
    ∃ s' : TapeState k Bool SimSym input,
      (initSepBin i).Exec input (r, s) (r, s') 2 bound ∧
      HasBinAt s' i [] ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have h1 := RegProg.Exec.actOne i
    (fun (r : SimReg) (_ : Option SimSym) ↦ (r, none, HeadMove.left))
    (r := r) hs (by rw [hi0]; simp; omega) (Or.inl rfl)
  dsimp only at h1
  have h1w_eq : Function.update (fun _ : ℤ ↦ (none : Option SimSym)) 0 none =
      fun _ ↦ none := by funext j; by_cases hj : j = 0 <;> simp [Function.update, hj]
  have h1w : Function.update s.work i (Function.update (s.work i) (s.workPos i) none) =
      s.work := by
    rw [hi0, hw0, h1w_eq, ← hw0, Function.update_eq_self]
  rw [h1w] at h1
  simp only [hi0, HeadMove.toInt_left, zero_add] at h1
  set s₁ : TapeState k Bool SimSym input :=
    ⟨s.inPos, s.inPos_le, s.work, Function.update s.workPos i (-1)⟩
  have h1p : s₁.workPos i = -1 := by simp [s₁]
  have h2 := RegProg.Exec.actOne i
    (fun (r : SimReg) (_ : Option SimSym) ↦ (r, some .sep, HeadMove.stay))
    (r := r) h1.2.1 (by rw [h1p]; simp; omega) (Or.inr (by rw [h1p]; simp; omega))
  dsimp only at h2
  simp only [h1p, HeadMove.toInt_stay, add_zero] at h2
  refine ⟨_, h1.1.seq h2.1, ⟨by simp [s₁], ?_⟩, h1.2.2.trans h2.2.2, h2.2.1⟩
  funext j
  rw [encodeBits_def]
  simp only [s₁, Function.update_self, hw0, List.length_nil]
  by_cases hj : j = -1
  · simp [Function.update, hj]
  · simp [Function.update, hj]

/-- Step one cell right from the left sentinel `-1` onto coordinate `0` on tape `i`. -/
lemma stepRightFromSep {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {f : ℤ → Option SimSym}
    (hb : 1 ≤ bound) (hs : s.UsesSpace bound) (hp : s.workPos i = -1) (hw : s.work i = f) :
    ∃ s₀ : TapeState k Bool SimSym input,
      (RegProg.actOne i (fun r sym ↦ (r, sym, HeadMove.right))).Exec input (r, s) (r, s₀) 1
        bound ∧
      s₀.workPos i = 0 ∧ s₀.work i = f ∧ OnlyModifies i s s₀ ∧ s₀.UsesSpace bound := by
  have hact0 := RegProg.Exec.actOne i
    (fun (r : SimReg) (sym : Option SimSym) ↦ (r, sym, HeadMove.right))
    (r := r) hs (by rw [hp]; simp) (Or.inr (by rw [hp]; simp; omega))
  dsimp only at hact0
  simp only [hp, HeadMove.toInt_right, Function.update_eq_self] at hact0
  exact ⟨_, hact0.1, by simp, by simp [hw], hact0.2.2, hact0.2.1⟩

/-- Walk left on tape `i` until hitting the left sentinel `.sep`, leaving tape unchanged. -/
@[expose] def walkBackSep {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .whileLoop (fun _ _ w ↦ decide (w i ≠ some .sep)) (.actOne i fun r sym ↦ (r, sym, .left))

/-- Correctness of `walkBackSep`. -/
theorem exec_walkBackSep {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} (hb1 : 1 ≤ bound) (hs : s.UsesSpace bound)
    (f : ℤ → Option SimSym) (hf : s.work i = f) (hsep : f (-1) = some .sep)
    {d : ℕ} (hd : s.workPos i = (d : ℤ) - 1)
    (hnsep : ∀ m : ℕ, m < d → f (m : ℤ) ≠ some .sep) (hbd : d - 1 ≤ bound) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (walkBackSep i).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 2 * d + 1 ∧ s'.workPos i = -1 ∧ s'.work i = f ∧ OnlyModifies i s s' ∧
      s'.UsesSpace bound := by
  let cond : RegTapeTest SimReg k Bool SimSym := fun _ _ w ↦ decide (w i ≠ some .sep)
  let body : RegProg SimReg k Bool SimSym := .actOne i fun r sym ↦ (r, sym, .left)
  let Inv : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ d ∧ rs.2.workPos i = (m : ℤ) - 1 ∧ rs.2.work i = f ∧
      OnlyModifies i s rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState SimReg k Bool SimSym input → ℕ := fun rs ↦ 2 * (rs.2.workPos i + 1).toNat
  have hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps, body.Exec input rs rs' steps bound ∧ Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hmpos, hmw, hmod, hreq, hsp⟩ hcond
    dsimp only at hmpos hmw hmod hreq hsp
    cases m with
    | zero =>
      have hc : s'.work i (s'.workPos i) ≠ some .sep := by simpa [cond] using hcond
      simp only [Nat.cast_zero, zero_sub] at hmpos
      rw [hmpos, hmw, hsep] at hc; exact absurd rfl hc
    | succ m' =>
      have hm' : m' ≤ d - 1 := by omega
      have hpos : |s'.workPos i + HeadMove.left.toInt| ≤ (bound : ℤ) := by
        have h1 : (m' : ℤ) ≤ bound := by exact_mod_cast le_trans hm' hbd
        have hb1' : (1 : ℤ) ≤ bound := by exact_mod_cast hb1
        rw [hmpos, HeadMove.toInt_left, abs_le]
        constructor <;> omega
      have hact := RegProg.Exec.actOne i
        (fun (r : SimReg) (sym : Option SimSym) ↦ (r, sym, HeadMove.left))
        (r := r') hsp hpos (Or.inr (hsp i).1)
      dsimp only at hact
      refine ⟨_, 1, hact.1, ⟨m', by omega, ?_, ?_, hmod.trans hact.2.2, hreq, hact.2.1⟩, ?_⟩
      · simp only [Function.update_self, HeadMove.toInt_left, hmpos]; omega
      · dsimp only; rw [Function.update_self, Function.update_eq_self, hmw]
      · simp only [Φ, Function.update_self, HeadMove.toInt_left, hmpos]; omega
  rcases RegProg.Exec.while_potential Inv Φ (fun _ ⟨_, _, _, _, _, _, hsp⟩ ↦ hsp) hstep
      (2 * d) (r, s) (by simp only [Φ, hd]; ring_nf; omega)
      ⟨d, le_rfl, hd, hf, OnlyModifies.refl i s, rfl, hs⟩ with
    ⟨⟨r_end, s_end⟩, steps, he, ⟨m, hm, hmpos, hmw, hmod, hr_eq, hsp_end⟩, hfalse, hsteps⟩
  dsimp only at hmpos hmw hmod hr_eq hsp_end
  have hm0 : m = 0 := by
    by_contra hne
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hne' : s_end.work i (s_end.workPos i) ≠ some .sep := by
      rw [hmpos, hmw]; convert hnsep m' (by omega); omega
    dsimp only [cond] at hfalse
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse
    exact hne' hfalse
  subst hm0; subst hr_eq
  refine ⟨s_end, steps, he, ?_, by rw [hmpos]; rfl, hmw, hmod, hsp_end⟩
  simp only [Φ, hd] at hsteps; omega

private def scanRightTape (w : Option SimSym → Option SimSym) (f₀ : ℤ → Option SimSym)
    (m : ℕ) (j : ℤ) : Option SimSym :=
  if 0 ≤ j ∧ j < (m : ℤ) then w (f₀ j) else f₀ j

private lemma update_scanRightTape {w : Option SimSym → Option SimSym} {f₀ : ℤ → Option SimSym}
    {m : ℕ} :
    Function.update (scanRightTape w f₀ m) (m : ℤ) (w (scanRightTape w f₀ m (m : ℤ))) =
      scanRightTape w f₀ (m + 1) := by
  funext j
  have hm_self : scanRightTape w f₀ m (m : ℤ) = f₀ (m : ℤ) := by
    dsimp only [scanRightTape]; simp
  rw [hm_self]
  by_cases hjm : j = (m : ℤ)
  · subst hjm
    rw [Function.update_self]
    dsimp only [scanRightTape]
    simp [show 0 ≤ (m : ℤ) ∧ (m : ℤ) < (m : ℤ) + 1 by omega]
  · rw [Function.update_of_ne hjm]
    dsimp only [scanRightTape]
    by_cases hlt : 0 ≤ j ∧ j < (m : ℤ)
    · have hlt' : 0 ≤ j ∧ j < (m : ℤ) + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ (0 ≤ j ∧ j < (m : ℤ) + 1) := by omega
      simp [hlt, hlt']

private lemma exec_scanRight_while {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound N : ℕ} (p : Option SimSym → Bool)
    (w : Option SimSym → Option SimSym) (f₀ : ℤ → Option SimSym)
    (hs : s.UsesSpace bound) (hpos0 : s.workPos i = 0) (hw0 : s.work i = f₀)
    (hf_true : ∀ d : ℕ, d < N → p (f₀ (d : ℤ)) = true)
    (hf_false : p (f₀ (N : ℤ)) = false) (hN : N ≤ bound) :
    ∃ s₁ : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (RegProg.whileLoop (fun _ _ w_arr ↦ p (w_arr i))
        (.actOne i fun r sym ↦ (r, w sym, .right))).Exec input (r, s) (r, s₁) steps bound ∧
      steps ≤ 2 * N + 1 ∧ s₁.workPos i = (N : ℤ) ∧
      s₁.work i = (fun j ↦ if 0 ≤ j ∧ j < (N : ℤ) then w (f₀ j) else f₀ j) ∧
      OnlyModifies i s s₁ ∧ s₁.UsesSpace bound := by
  let cond : RegTapeTest SimReg k Bool SimSym := fun _ _ w_arr ↦ p (w_arr i)
  let body : RegProg SimReg k Bool SimSym := .actOne i fun r sym ↦ (r, w sym, .right)
  let Inv : RegState SimReg k Bool SimSym input → Prop := fun rs ↦
    ∃ m : ℕ, m ≤ N ∧ rs.2.workPos i = (m : ℤ) ∧ rs.2.work i = scanRightTape w f₀ m ∧
      OnlyModifies i s rs.2 ∧ rs.1 = r ∧ rs.2.UsesSpace bound
  let Φ : RegState SimReg k Bool SimSym input → ℕ :=
    fun rs ↦ 2 * (N - (rs.2.workPos i).toNat)
  have hstep : ∀ rs, Inv rs →
      cond rs.1 (input[rs.2.inPos]?) (fun j ↦ rs.2.work j (rs.2.workPos j)) = true →
      ∃ rs' steps, body.Exec input rs rs' steps bound ∧ Inv rs' ∧ steps + 1 + Φ rs' ≤ Φ rs := by
    rintro ⟨r', s'⟩ ⟨m, hm, hmpos, hmw, hmod, hreq, hsp⟩ hcond
    dsimp only at hmpos hmw hmod hreq hsp
    have hmlt : m < N := by
      by_contra hge
      have hmeq : m = N := by omega
      subst hmeq
      have hc : p (s'.work i (s'.workPos i)) = true := hcond
      rw [hmpos, hmw] at hc; dsimp only [scanRightTape] at hc
      simp only [lt_self_iff_false, and_false, ↓reduceIte, hf_false] at hc
      cases hc
    have hpos : |s'.workPos i + HeadMove.right.toInt| ≤ (bound : ℤ) := by
      have h1 : (m : ℤ) < N := by exact_mod_cast hmlt
      have h2 : (N : ℤ) ≤ bound := by exact_mod_cast hN
      rw [hmpos, HeadMove.toInt_right, abs_le]; constructor <;> omega
    have hact := RegProg.Exec.actOne i
      (fun (r : SimReg) (sym : Option SimSym) ↦ (r, w sym, HeadMove.right))
      (r := r') hsp hpos (Or.inr (hsp i).1)
    dsimp only at hact
    refine ⟨_, 1, hact.1, ⟨m + 1, by omega, ?_, ?_, hmod.trans hact.2.2, hreq, hact.2.1⟩, ?_⟩
    · simp only [Function.update_self, HeadMove.toInt_right, hmpos]; omega
    · dsimp only; rw [Function.update_self, hmw, hmpos, update_scanRightTape]
    · simp only [Φ, Function.update_self, HeadMove.toInt_right, hmpos]; omega
  have hw_init : s.work i = scanRightTape w f₀ 0 := by
    rw [hw0]; funext j; dsimp only [scanRightTape]; simp
  have hΦ0 : Φ (r, s) ≤ 2 * N := by simp [Φ, hpos0]
  rcases RegProg.Exec.while_potential Inv Φ (fun _ ⟨_, _, _, _, _, _, hsp⟩ ↦ hsp) hstep
      (2 * N) (r, s) hΦ0 ⟨0, Nat.zero_le _, hpos0, hw_init, OnlyModifies.refl i s, rfl, hs⟩ with
    ⟨⟨r₁, s₁⟩, st₁, he₁, ⟨m, hm, hmpos, hmw, hmod₁, hr₁, hsp₁⟩, hfalse, hst₁⟩
  dsimp only at hmpos hmw hmod₁ hr₁ hsp₁
  have hmeq : m = N := by
    by_contra hne
    have hmlt : m < N := by omega
    have hsome : cond r₁ (input[s₁.inPos]?) (fun j ↦ s₁.work j (s₁.workPos j)) = true := by
      dsimp only [cond]; rw [hmpos, hmw]; dsimp only [scanRightTape]
      simp [hf_true m hmlt]
    rw [hsome] at hfalse; cases hfalse
  rw [hmeq] at hmpos hmw
  subst hr₁
  have hst₁' : st₁ ≤ 2 * N + 1 := by simpa [Φ, hpos0] using hst₁
  exact ⟨s₁, st₁, he₁, hst₁', hmpos, hmw, hmod₁, hsp₁⟩

/-- Erase binary bitlist on tape `i` back to `encodeBits []` (`HasBinAt s' i []`). -/
@[expose] def clearBin {k : ℕ} (i : Fin k) : RegProg SimReg k Bool SimSym :=
  .seq (.actOne i fun r sym ↦ (r, sym, .right))
    (.seq (.whileLoop (fun _ _ w ↦ (w i).isSome) (.actOne i fun r _ ↦ (r, none, .right)))
      (walkBackSep i))

/-- Correctness of `clearBin`. -/
theorem exec_clearBin {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} {v : List Bool}
    (hb : max 1 v.length ≤ bound) (hs : s.UsesSpace bound) (hv : HasBinAt s i v) :
    ∃ s' : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (clearBin i).Exec input (r, s) (r, s') steps bound ∧
      steps ≤ 4 * v.length + 5 ∧
      HasBinAt s' i [] ∧ OnlyModifies i s s' ∧ s'.UsesSpace bound := by
  have hb1 : 1 ≤ bound := le_trans (le_max_left _ _) hb
  have hbv : v.length ≤ bound := le_trans (le_max_right _ _) hb
  rcases stepRightFromSep i hb1 hs hv.1 hv.2 with ⟨s₀, hact0, hs₀_p, hs₀_w, hmod₀, hsp₀⟩
  rcases exec_scanRight_while i Option.isSome (fun _ ↦ none) (encodeBits v)
      hsp₀ hs₀_p hs₀_w
      (fun d hd ↦ by rw [encodeBits_nat hd]; rfl)
      (by rw [encodeBits_ge_len le_rfl]; rfl) hbv with
    ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  have hsw : s₁.work i = encodeBits [] := by
    rw [hs₁w]; funext j; rw [encodeBits_def, encodeBits_def]
    by_cases h1 : j = -1
    · simp [h1]
    · by_cases h2 : 0 ≤ j ∧ j < (v.length : ℤ)
      · simp [h1, h2]
      · simp [h1, h2]
  rcases exec_walkBackSep i hb1 hsp₁ (encodeBits []) hsw encodeBits_sep (d := v.length + 1)
      (by rw [hs₁p]; omega) (fun n _ ↦ encodeBits_ne_sep [] n)
      (by omega) with ⟨s₂, st₂, he₂, hst₂, hs₂p, hs₂w, hmod₂, hsp₂⟩
  refine ⟨s₂, 1 + (st₁ + st₂), hact0.seq (he₁.seq he₂), by omega, ⟨hs₂p, hs₂w⟩,
    hmod₀.trans (hmod₁.trans hmod₂), hsp₂⟩

/-- Overwrite a contiguous prefix of `true` bits with `false` bits starting from `0` on tape `i`. -/
theorem exec_flipTruePrefix {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} (v : List Bool) (f₀ : ℤ → Option SimSym)
    (hs : s.UsesSpace bound) (hpos0 : s.workPos i = 0) (hw0 : s.work i = f₀)
    (hf_bit : ∀ d : ℕ, d < trailingOnes v → f₀ (d : ℤ) = some (.bit true))
    (hf_end : f₀ (trailingOnes v : ℤ) ≠ some (.bit true))
    (htbd : trailingOnes v ≤ bound) :
    ∃ s₁ : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (RegProg.whileLoop (fun _ _ w ↦ decide (w i = some (.bit true)))
        (.actOne i fun r _ ↦ (r, some (.bit false), .right))).Exec input (r, s) (r, s₁) steps
        bound ∧
      steps ≤ 2 * trailingOnes v + 1 ∧ s₁.workPos i = (trailingOnes v : ℤ) ∧
      s₁.work i =
        (fun j ↦ if 0 ≤ j ∧ j < (trailingOnes v : ℤ) then some (.bit false) else f₀ j) ∧
      OnlyModifies i s s₁ ∧ s₁.UsesSpace bound :=
  exec_scanRight_while i (fun o ↦ decide (o = some (.bit true))) (fun _ ↦ some (.bit false)) f₀
    hs hpos0 hw0 (fun d hd ↦ by simp [hf_bit d hd]) (by simp [hf_end]) htbd

/-- Walk right on tape `i` across leading `false` bits starting from `0`,
preserving `encodeBits v`. -/
theorem exec_walkRightFalse {k : ℕ} (i : Fin k) {input : List Bool} {r : SimReg}
    {s : TapeState k Bool SimSym input} {bound : ℕ} (v : List Bool)
    (hs : s.UsesSpace bound) (hpos0 : s.workPos i = 0) (hw : s.work i = encodeBits v)
    (hbv : v.length ≤ bound) :
    ∃ s₁ : TapeState k Bool SimSym input, ∃ steps : ℕ,
      (RegProg.whileLoop (fun _ _ w ↦ decide (w i = some (.bit false)))
        (.actOne i fun r sym ↦ (r, sym, .right))).Exec input (r, s) (r, s₁) steps bound ∧
      steps ≤ 2 * trailingZeros v + 1 ∧ s₁.workPos i = (trailingZeros v : ℤ) ∧
      s₁.work i = encodeBits v ∧ OnlyModifies i s s₁ ∧ s₁.UsesSpace bound := by
  have htz_le : trailingZeros v ≤ v.length := trailingZeros_le_length v
  rcases exec_scanRight_while i (fun o ↦ decide (o = some (.bit false))) id (encodeBits v)
      hs hpos0 hw
      (fun d hd ↦ by
        rw [encodeBits_nat (lt_of_lt_of_le hd htz_le), getD_lt_trailingZeros hd]
        simp)
      (by
        by_cases hlt : trailingZeros v < v.length
        · have h0 : 0 < bitsVal v := by
            by_contra hz
            have := (trailingZeros_eq_len_iff v).mpr (by omega)
            omega
          rw [encodeBits_nat hlt, getD_trailingZeros_true h0]; simp
        · rw [encodeBits_ge_len (by omega)]; simp)
      (le_trans htz_le hbv) with
    ⟨s₁, st₁, he₁, hst₁, hs₁p, hs₁w, hmod₁, hsp₁⟩
  refine ⟨s₁, st₁, he₁, hst₁, hs₁p, ?_, hmod₁, hsp₁⟩
  rw [hs₁w]; funext j; simp only [id_eq, ite_self]

/-- Non-vacuity witness exercising `initSepBin`, `clearBin`, and `RegProg.liftFresh`. -/
private theorem witness_binaryTapePrimitives :
    let input : List Bool := [true]
    let s₀ : TapeState 1 Bool SimSym input := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
    (∃ s₁ : TapeState 1 Bool SimSym input, ∃ st : ℕ,
      (RegProg.seq (initSepBin 0) (clearBin 0)).Exec input (SimReg.init, s₀)
        (SimReg.init, s₁) st 1 ∧ HasBinAt s₁ 0 []) ∧
    (∃ s' : TapeState 2 Bool (SimSym ⊕ SimSym) input, ∃ st : ℕ,
      ((initSepBin (k := 1) 0).liftFresh 1).Exec input
        (SimReg.init, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩)
        (SimReg.init, s') st 1) := by
  intro input s₀
  have hs₀ : s₀.UsesSpace 1 := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  rcases exec_initSepBin (k := 1) 0 (r := SimReg.init) le_rfl hs₀ rfl rfl with
    ⟨s1, he1, h1, _, hs1⟩
  rcases exec_clearBin (k := 1) 0 (r := SimReg.init) (by decide) hs1 h1 with
    ⟨s2, st2, he2, _, h2, _, _⟩
  refine ⟨⟨s2, 2 + st2, he1.seq he2, h2⟩, ?_⟩
  let s₀' : TapeState 2 Bool (SimSym ⊕ SimSym) input :=
    ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hlift := RegProg.Exec.liftFresh (S₀ := 1) 1 he1
    (s₁' := s₀') (fun j _ ↦ ⟨by simp [s₀'], fun _ _ ↦ rfl⟩) rfl
    (fun i p ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; rfl)
  exact ⟨_, 2, hlift⟩

end PaperLib.Computability.SchaeferHolantKernel
