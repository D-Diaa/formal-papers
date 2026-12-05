module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.Complexity.SpaceComplexity
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Tape Codings and Register-Equipped Structured Programs (`RegProg`)

Formalization under standard Lean axioms of LSB-first binary tape codings (`SimSym`, `bitsVal`,
`natToBits`, `incBits`, `decBits`, `encodeBits`) with amortized carry/borrow telescoping bounds,
and the register-equipped structured program calculus (`RegProg`) with big-step `Exec` semantics
and potential-bounded while-loop termination (`RegProg.Exec.while_potential`).

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.SimSym`: three-symbol simulation alphabet
  (`bit b` and `sep`).
- `PaperLib.Computability.SchaeferHolantKernel.bitsVal`,
  `PaperLib.Computability.SchaeferHolantKernel.natToBits`,
  `PaperLib.Computability.SchaeferHolantKernel.encodeBits`: LSB-first binary codings and counts.
- `PaperLib.Computability.SchaeferHolantKernel.RegProg`,
  `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec`: register-equipped structured
  programs and verified space/time operational semantics.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.onesCount_incBits_add_trailingOnes`,
  `PaperLib.Computability.SchaeferHolantKernel.zerosCount_decBits_add_trailingZeros`: exact
  carry/borrow telescoping identities.
- `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec.while_potential`: potential-bounded
  while-loop termination.
- `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec.acceptsInSpace`,
  `PaperLib.Computability.SchaeferHolantKernel.RegProg.Exec.acceptsInTime`: soundness for
  compiled register programs.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1 & Ch. 4, ISBN 978-0-521-42426-4.
- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage Learning (2012),
  Ch. 9, ISBN 978-1-133-18779-0.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 2: Binary Coding and Amortized Counter Telescoping -/

/-- Three-symbol work-tape alphabet supporting binary counters, delimited arrays, and fences. -/
inductive SimSym : Type
  | bit (b : Bool)
  | sep
  deriving DecidableEq, Fintype

/-- Natural number encoded by an LSB-first Boolean list. -/
@[expose] def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- Definitional unfolding of `bitsVal`. -/
lemma bitsVal_def (v : List Bool) :
    bitsVal v = match v with
      | [] => 0
      | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs := by cases v <;> rfl

@[simp, grind =] lemma bitsVal_nil : bitsVal [] = 0 := rfl

@[simp, grind =] lemma bitsVal_cons (b : Bool) (bs : List Bool) :
    bitsVal (b :: bs) = (if b then 1 else 0) + 2 * bitsVal bs := rfl

/-- Increment an LSB-first bitlist by `1`. -/
@[expose] def incBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

@[simp, grind =] lemma incBits_nil : incBits [] = [true] := rfl

@[simp, grind =] lemma incBits_cons_false (bs : List Bool) :
    incBits (false :: bs) = true :: bs := rfl

@[simp, grind =] lemma incBits_cons_true (bs : List Bool) :
    incBits (true :: bs) = false :: incBits bs := rfl

/-- Decrement an LSB-first bitlist by `1` (preserving length). -/
@[expose] def decBits : List Bool → List Bool
  | [] => []
  | false :: bs => true :: decBits bs
  | true :: bs => false :: bs

@[simp, grind =] lemma decBits_nil : decBits [] = [] := rfl

@[simp, grind =] lemma decBits_cons_false (bs : List Bool) :
    decBits (false :: bs) = true :: decBits bs := rfl

@[simp, grind =] lemma decBits_cons_true (bs : List Bool) :
    decBits (true :: bs) = false :: bs := rfl

/-- Canonical LSB-first binary coding of `n : ℕ` without trailing zeros. -/
def natToBits (n : ℕ) : List Bool :=
  if h : n = 0 then []
  else decide (n % 2 = 1) :: natToBits (n / 2)
termination_by n
decreasing_by omega

/-- Definitional unfolding of `natToBits`. -/
lemma natToBits_def (n : ℕ) :
    natToBits n = if n = 0 then [] else decide (n % 2 = 1) :: natToBits (n / 2) := by
  conv_lhs => unfold natToBits
  rfl

@[simp, grind =] lemma natToBits_zero : natToBits 0 = [] := by
  rw [natToBits_def]; rfl

/-- Exact value recovery `bitsVal (natToBits n) = n`. -/
@[simp, grind =] theorem bitsVal_natToBits (n : ℕ) : bitsVal (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold natToBits; split_ifs with h
    · subst h; rfl
    · rw [bitsVal_cons, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Length of canonical `natToBits n` equals `Nat.clog 2 (n + 1)`. -/
theorem length_natToBits (n : ℕ) : (natToBits n).length = Nat.clog 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold natToBits; split_ifs with h
    · subst h; simp
    · simp only [List.length_cons, ih (n / 2) (by omega)]
      have hpos : 0 < n := Nat.pos_of_ne_zero h
      have hlt : 1 < n + 1 := by omega
      have hdiv : (n + 1 + 2 - 1) / 2 = n / 2 + 1 := by omega
      rw [Nat.clog_of_one_lt (by decide) hlt, hdiv, add_comm]

theorem bitsVal_incBits (v : List Bool) : bitsVal (incBits v) = bitsVal v + 1 := by
  induction v with
  | nil => simp [incBits]
  | cons b bs ih =>
    cases b
    · simp [incBits]; omega
    · simp [incBits, ih]; omega

theorem bitsVal_decBits {v : List Bool} (hv : 0 < bitsVal v) :
    bitsVal (decBits v) = bitsVal v - 1 := by
  induction v with
  | nil => simp at hv
  | cons b bs ih =>
    cases b with
    | false =>
      have hbs : 0 < bitsVal bs := by simp at hv; omega
      have ihb := ih hbs
      simp only [decBits, bitsVal_cons, Bool.false_eq_true, ↓reduceIte, zero_add] at ihb ⊢
      omega
    | true => simp [decBits]

theorem length_decBits (v : List Bool) : (decBits v).length = v.length := by
  induction v with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decBits, ih]

theorem length_incBits_le (v : List Bool) : (incBits v).length ≤ v.length + 1 := by
  induction v with
  | nil => simp [incBits]
  | cons b bs ih => cases b <;> simp [incBits]; omega

/-- Number of `true` bits in `v`. -/
@[expose] def onesCount : List Bool → ℕ
  | [] => 0
  | true :: bs => onesCount bs + 1
  | false :: bs => onesCount bs

/-- Number of leading `true` bits in `v`. -/
@[expose] def trailingOnes : List Bool → ℕ
  | true :: bs => trailingOnes bs + 1
  | _ => 0

@[simp, grind =] lemma trailingOnes_nil : trailingOnes [] = 0 := rfl

@[simp, grind =] lemma trailingOnes_cons_true (bs : List Bool) :
    trailingOnes (true :: bs) = trailingOnes bs + 1 := rfl

@[simp, grind =] lemma trailingOnes_cons_false (bs : List Bool) :
    trailingOnes (false :: bs) = 0 := rfl

/-- Number of `false` bits in `v`. -/
@[expose] def zerosCount : List Bool → ℕ
  | [] => 0
  | false :: bs => zerosCount bs + 1
  | true :: bs => zerosCount bs

/-- Number of leading `false` bits in `v`. -/
@[expose] def trailingZeros : List Bool → ℕ
  | false :: bs => trailingZeros bs + 1
  | _ => 0

@[simp, grind =] lemma trailingZeros_nil : trailingZeros [] = 0 := rfl

@[simp, grind =] lemma trailingZeros_cons_false (bs : List Bool) :
    trailingZeros (false :: bs) = trailingZeros bs + 1 := rfl

@[simp, grind =] lemma trailingZeros_cons_true (bs : List Bool) :
    trailingZeros (true :: bs) = 0 := rfl

theorem onesCount_le_length (v : List Bool) : onesCount v ≤ v.length := by
  induction v with
  | nil => simp only [onesCount, List.length_nil, le_refl]
  | cons b bs ih =>
    cases b
    · simp only [onesCount, List.length_cons]; omega
    · simp only [onesCount, List.length_cons]; omega

theorem zerosCount_le_length (v : List Bool) : zerosCount v ≤ v.length := by
  induction v with
  | nil => simp only [zerosCount, List.length_nil, le_refl]
  | cons b bs ih =>
    cases b
    · simp only [zerosCount, List.length_cons]; omega
    · simp only [zerosCount, List.length_cons]; omega

theorem trailingOnes_le_length (v : List Bool) : trailingOnes v ≤ v.length := by
  induction v with
  | nil => simp [trailingOnes]
  | cons b bs ih => cases b <;> simp [trailingOnes]; omega

theorem trailingZeros_le_length (v : List Bool) : trailingZeros v ≤ v.length := by
  induction v with
  | nil => simp [trailingZeros]
  | cons b bs ih => cases b <;> simp [trailingZeros]; omega

theorem onesCount_incBits_add_trailingOnes (v : List Bool) :
    onesCount (incBits v) + trailingOnes v = onesCount v + 1 := by
  induction v with
  | nil => simp [incBits, onesCount, trailingOnes]
  | cons b bs ih =>
    cases b
    · simp [incBits, onesCount, trailingOnes]
    · simp [incBits, onesCount, trailingOnes]; omega

theorem zerosCount_decBits_add_trailingZeros {v : List Bool} (hv : 0 < bitsVal v) :
    zerosCount (decBits v) + trailingZeros v = zerosCount v + 1 := by
  induction v with
  | nil => simp at hv
  | cons b bs ih =>
    cases b with
    | false =>
      have hbs : 0 < bitsVal bs := by simp at hv; omega
      have ihb := ih hbs
      simp only [decBits, zerosCount, trailingZeros] at ihb ⊢
      omega
    | true => simp [decBits, zerosCount, trailingZeros]

theorem incBits_natToBits (n : ℕ) : incBits (natToBits n) = natToBits (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnz : n + 1 ≠ 0 := Nat.succ_ne_zero n
    conv_rhs => unfold natToBits
    simp only [hnz, ↓reduceDIte]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · conv_lhs => unfold natToBits
      simp only [hn0, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have hm : (n + 1) % 2 = 1 := by omega
        have hd : (n + 1) / 2 = n / 2 := by omega
        simp [h0, hm, hd]
      · have hm : (n + 1) % 2 = 0 := by omega
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [h1, hm, hd, ih (n / 2) (by omega)]

/-- Encode bitlist `v` on tape coordinates `[0, v.length)` with a left `sep` sentinel at `-1`. -/
@[expose] def encodeBits (v : List Bool) (j : ℤ) : Option SimSym :=
  if j = -1 then some .sep
  else if 0 ≤ j ∧ j < v.length then some (.bit (v.getD j.toNat false))
  else none

lemma encodeBits_def (v : List Bool) (j : ℤ) :
    encodeBits v j =
      if j = -1 then some .sep
      else if 0 ≤ j ∧ j < v.length then some (.bit (v.getD j.toNat false))
      else none := rfl

/-! ### Section 3: Register-Equipped Structured Programs `RegProg` -/

/-- Deterministic local tape-and-register action reading scanned symbols and register `σ`. -/
abbrev RegTapeAction (σ : Type) (k : ℕ) (αΓ : Type u) (Γ : Type v) :=
  σ → Option αΓ → (Fin k → Option Γ) →
    σ × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)

/-- Project a register-tape action at register value `r` to a pure `TapeAction`. -/
@[expose] def RegTapeAction.toTapeAction {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}
    (f : RegTapeAction σ k αΓ Γ) (r : σ) : TapeAction k αΓ Γ :=
  fun a w ↦ (f r a w).2

@[simp, grind =] lemma RegTapeAction.toTapeAction_apply {σ : Type} {k : ℕ} {αΓ : Type u}
    {Γ : Type v} (f : RegTapeAction σ k αΓ Γ) (r : σ) (a : Option αΓ) (w : Fin k → Option Γ) :
    f.toTapeAction r a w = (f r a w).2 := rfl

/-- Boolean guard reading register `σ` and scanned input/work-tape symbols. -/
abbrev RegTapeTest (σ : Type) (k : ℕ) (αΓ : Type u) (Γ : Type v) :=
  σ → Option αΓ → (Fin k → Option Γ) → Bool

/-- Joint configuration of register `σ` and `TapeState k αΓ Γ input`. -/
abbrev RegState (σ : Type) (k : ℕ) (αΓ : Type u) (Γ : Type v) (input : List αΓ) :=
  σ × TapeState k αΓ Γ input

/-- Structured control-flow DSL with finite register `σ`, compiling directly to deterministic
`MultiTapeTM k αΓ Γ`. -/
inductive RegProg (σ : Type) (k : ℕ) (αΓ : Type u) (Γ : Type v) : Type (max u v) where
  | skip : RegProg σ k αΓ Γ
  | act (f : RegTapeAction σ k αΓ Γ) : RegProg σ k αΓ Γ
  | seq (p₁ p₂ : RegProg σ k αΓ Γ) : RegProg σ k αΓ Γ
  | ite (cond : RegTapeTest σ k αΓ Γ) (p₁ p₂ : RegProg σ k αΓ Γ) : RegProg σ k αΓ Γ
  | whileLoop (cond : RegTapeTest σ k αΓ Γ) (body : RegProg σ k αΓ Γ) : RegProg σ k αΓ Γ

namespace RegProg

variable {σ : Type} {k : ℕ} {αΓ : Type u} {Γ : Type v}

/-- Finite control-location type induced recursively by `RegProg` syntax. -/
@[expose] def Loc : RegProg σ k αΓ Γ → Type
  | .skip => Empty
  | .act _ => Unit
  | .seq p₁ p₂ => p₁.Loc ⊕ p₂.Loc
  | .ite _ p₁ p₂ => Unit ⊕ (p₁.Loc ⊕ p₂.Loc)
  | .whileLoop _ b => Unit ⊕ b.Loc

instance instFintypeLoc : (p : RegProg σ k αΓ Γ) → Fintype p.Loc
  | .skip => inferInstanceAs (Fintype Empty)
  | .act _ => inferInstanceAs (Fintype Unit)
  | .seq p₁ p₂ => let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
      inferInstanceAs (Fintype (p₁.Loc ⊕ p₂.Loc))
  | .ite _ p₁ p₂ => let _ := p₁.instFintypeLoc; let _ := p₂.instFintypeLoc
      inferInstanceAs (Fintype (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .whileLoop _ b => let _ := b.instFintypeLoc; inferInstanceAs (Fintype (Unit ⊕ b.Loc))

instance instDecidableEqLoc : (p : RegProg σ k αΓ Γ) → DecidableEq p.Loc
  | .skip => inferInstanceAs (DecidableEq Empty)
  | .act _ => inferInstanceAs (DecidableEq Unit)
  | .seq p₁ p₂ => let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
      inferInstanceAs (DecidableEq (p₁.Loc ⊕ p₂.Loc))
  | .ite _ p₁ p₂ => let _ := p₁.instDecidableEqLoc; let _ := p₂.instDecidableEqLoc
      inferInstanceAs (DecidableEq (Unit ⊕ (p₁.Loc ⊕ p₂.Loc)))
  | .whileLoop _ b => let _ := b.instDecidableEqLoc; inferInstanceAs (DecidableEq (Unit ⊕ b.Loc))

/-- Optional entry control location of `p`. -/
@[expose] def entry : (p : RegProg σ k αΓ Γ) → Option p.Loc
  | .skip => none
  | .act _ => some ()
  | .seq p₁ p₂ => match p₁.entry with | some q => some (Sum.inl q) | none => p₂.entry.map Sum.inr
  | .ite _ _ _ => some (Sum.inl ())
  | .whileLoop _ _ => some (Sum.inl ())

@[simp] lemma entry_skip : (skip (σ := σ) (k := k) (αΓ := αΓ) (Γ := Γ)).entry = none := rfl

@[simp] lemma entry_act (f : RegTapeAction σ k αΓ Γ) : (act f).entry = some () := rfl

@[simp] lemma entry_seq (p₁ p₂ : RegProg σ k αΓ Γ) :
    (p₁.seq p₂).entry =
      match p₁.entry with | some q => some (Sum.inl q) | none => p₂.entry.map Sum.inr := rfl

@[simp] lemma entry_ite (c : RegTapeTest σ k αΓ Γ) (p₁ p₂ : RegProg σ k αΓ Γ) :
    (ite c p₁ p₂).entry = some (Sum.inl ()) := rfl

@[simp] lemma entry_whileLoop (c : RegTapeTest σ k αΓ Γ) (b : RegProg σ k αΓ Γ) :
    (whileLoop c b).entry = some (Sum.inl ()) := rfl

/-- Local deterministic transition at `(loc, r)` of `p` on scanned symbols. -/
@[expose] def stepLoc : (p : RegProg σ k αΓ Γ) → p.Loc → σ → Option αΓ → (Fin k → Option Γ) →
    Option p.Loc × σ × (Fin k → Option Γ) × HeadMove × (Fin k → HeadMove)
  | .skip, q, _, _, _ => Empty.elim q
  | .act f, (), r, a, w =>
      let res := f r a w; (none, res.1, res.2)
  | .seq p₁ p₂, .inl q₁, r, a, w =>
      let res := p₁.stepLoc q₁ r a w
      (match res.1 with | some q₁' => some (.inl q₁') | none => p₂.entry.map .inr, res.2)
  | .seq _ p₂, .inr q₂, r, a, w =>
      let res := p₂.stepLoc q₂ r a w; (res.1.map .inr, res.2)
  | .ite cond p₁ p₂, .inl (), r, a, w =>
      (if cond r a w then p₁.entry.map (.inr ∘ .inl) else p₂.entry.map (.inr ∘ .inr),
        r, TapeAction.noop a w)
  | .ite _ p₁ _, .inr (.inl q₁), r, a, w =>
      let res := p₁.stepLoc q₁ r a w; (res.1.map (.inr ∘ .inl), res.2)
  | .ite _ _ p₂, .inr (.inr q₂), r, a, w =>
      let res := p₂.stepLoc q₂ r a w; (res.1.map (.inr ∘ .inr), res.2)
  | .whileLoop cond b, .inl (), r, a, w =>
      (if cond r a w then match b.entry with | some q => some (.inr q) | none => some (.inl ())
        else none, r, TapeAction.noop a w)
  | .whileLoop _ b, .inr q, r, a, w =>
      let res := b.stepLoc q r a w
      (match res.1 with | some q' => some (.inr q') | none => some (.inl ()), res.2)

@[simp] lemma stepLoc_seq_inl (p₁ p₂ : RegProg σ k αΓ Γ) (q₁ : p₁.Loc) (r : σ) (a : Option αΓ)
    (w : Fin k → Option Γ) :
    (p₁.seq p₂).stepLoc (.inl q₁) r a w =
      let res := p₁.stepLoc q₁ r a w
      (match res.1 with | some q₁' => some (.inl q₁') | none => p₂.entry.map .inr, res.2) := rfl

@[simp] lemma stepLoc_seq_inr (p₁ p₂ : RegProg σ k αΓ Γ) (q₂ : p₂.Loc) (r : σ) (a : Option αΓ)
    (w : Fin k → Option Γ) :
    (p₁.seq p₂).stepLoc (.inr q₂) r a w =
      let res := p₂.stepLoc q₂ r a w; (res.1.map .inr, res.2) := rfl

@[simp] lemma stepLoc_ite_inl (c : RegTapeTest σ k αΓ Γ) (p₁ p₂ : RegProg σ k αΓ Γ) (r : σ)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite c p₁ p₂).stepLoc (.inl ()) r a w =
      (if c r a w then p₁.entry.map (.inr ∘ .inl) else p₂.entry.map (.inr ∘ .inr),
        r, TapeAction.noop a w) := rfl

@[simp] lemma stepLoc_ite_inr_inl (c : RegTapeTest σ k αΓ Γ) (p₁ p₂ : RegProg σ k αΓ Γ)
    (q₁ : p₁.Loc) (r : σ) (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite c p₁ p₂).stepLoc (.inr (.inl q₁)) r a w =
      let res := p₁.stepLoc q₁ r a w; (res.1.map (.inr ∘ .inl), res.2) := rfl

@[simp] lemma stepLoc_ite_inr_inr (c : RegTapeTest σ k αΓ Γ) (p₁ p₂ : RegProg σ k αΓ Γ)
    (q₂ : p₂.Loc) (r : σ) (a : Option αΓ) (w : Fin k → Option Γ) :
    (ite c p₁ p₂).stepLoc (.inr (.inr q₂)) r a w =
      let res := p₂.stepLoc q₂ r a w; (res.1.map (.inr ∘ .inr), res.2) := rfl

@[simp] lemma stepLoc_whileLoop_inl (c : RegTapeTest σ k αΓ Γ) (b : RegProg σ k αΓ Γ) (r : σ)
    (a : Option αΓ) (w : Fin k → Option Γ) :
    (whileLoop c b).stepLoc (.inl ()) r a w =
      (if c r a w then match b.entry with | some q => some (.inr q) | none => some (.inl ())
        else none, r, TapeAction.noop a w) := rfl

@[simp] lemma stepLoc_whileLoop_inr (c : RegTapeTest σ k αΓ Γ) (b : RegProg σ k αΓ Γ)
    (q : b.Loc) (r : σ) (a : Option αΓ) (w : Fin k → Option Γ) :
    (whileLoop c b).stepLoc (.inr q) r a w =
      let res := b.stepLoc q r a w
      (match res.1 with | some q' => some (.inr q') | none => some (.inl ()), res.2) := rfl

/-- Compile a `RegProg` with initial register `r₀` and accepting test `acceptCond` into a
deterministic `MultiTapeTM k αΓ Γ`. -/
@[expose] def toMultiTapeTM [Fintype σ] [DecidableEq σ] (p : RegProg σ k αΓ Γ) (r₀ : σ)
    (acceptCond : RegTapeTest σ k αΓ Γ) : MultiTapeTM k αΓ Γ :=
  MultiTapeTM.ofDet ((Option p.Loc × σ) ⊕ Bool) (.inl (p.entry, r₀)) {.inr true} {.inr false}
    (by simp) fun q a w ↦ match q with
      | .inl (some loc, r) =>
          let res := p.stepLoc loc r a w
          (.inl (res.1, res.2.1), res.2.2)
      | .inl (none, r) => (.inr (acceptCond r a w), TapeAction.noop a w)
      | .inr b => (.inr b, TapeAction.noop a w)

/-- Compiled `MultiTapeTM` is always deterministic. -/
theorem isDeterministic_toMultiTapeTM [Fintype σ] [DecidableEq σ] (p : RegProg σ k αΓ Γ)
    (r₀ : σ) (acceptCond : RegTapeTest σ k αΓ Γ) :
    (p.toMultiTapeTM r₀ acceptCond).IsDeterministic :=
  MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _

/-- Single space-bounded operational step of `RegProg`. -/
@[expose] def StepWithin (p : RegProg σ k αΓ Γ) (input : List αΓ) (bound : ℕ)
    (st₁ st₂ : Option p.Loc × RegState σ k αΓ Γ input) : Prop :=
  st₁.2.2.UsesSpace bound ∧ st₂.2.2.UsesSpace bound ∧
    ∃ loc, st₁.1 = some loc ∧
      let res := p.stepLoc loc st₁.2.1 (input[st₁.2.2.inPos]?)
        (fun i ↦ st₁.2.2.work i (st₁.2.2.workPos i))
      st₂ = (res.1, res.2.1,
        ⟨res.2.2.2.1.moveNat st₁.2.2.inPos input.length, HeadMove.moveNat_le st₁.2.2.inPos_le _,
          fun i ↦ Function.update (st₁.2.2.work i) (st₁.2.2.workPos i) (res.2.2.1 i),
          fun i ↦ st₁.2.2.workPos i + (res.2.2.2.2 i).toInt⟩)

/-- Verified execution relation for `RegProg` via `Relation.ReachesExact`. -/
@[expose] def Exec (p : RegProg σ k αΓ Γ) (input : List αΓ)
    (rs₁ rs₂ : RegState σ k αΓ Γ input) (steps bound : ℕ) : Prop :=
  Relation.ReachesExact (p.StepWithin input bound) steps (p.entry, rs₁) (none, rs₂)

lemma exec_def (p : RegProg σ k αΓ Γ) (input : List αΓ)
    (rs₁ rs₂ : RegState σ k αΓ Γ input) (steps bound : ℕ) :
    p.Exec input rs₁ rs₂ steps bound =
      Relation.ReachesExact (p.StepWithin input bound) steps (p.entry, rs₁) (none, rs₂) := rfl

private lemma exec_map {p q : RegProg σ k αΓ Γ} {input : List αΓ} {steps bound : ℕ}
    (emb : p.Loc → q.Loc) (exitLoc : Option q.Loc)
    (hstep : ∀ loc r a w, q.stepLoc (emb loc) r a w =
      let res := p.stepLoc loc r a w
      (match res.1 with | some l' => some (emb l') | none => exitLoc, res.2))
    {rs₁ rs₂ : RegState σ k αΓ Γ input} (he : p.Exec input rs₁ rs₂ steps bound) :
    Relation.ReachesExact (q.StepWithin input bound) steps
      (match p.entry with | some l => some (emb l) | none => exitLoc, rs₁) (exitLoc, rs₂) :=
  he.map (fun st ↦ (match st.1 with | some l => some (emb l) | none => exitLoc, st.2))
    (fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦
      ⟨h1, h2, emb loc, by rw [hloc], by subst hst; simp only [hstep]⟩)

/-- Space-bound monotonicity of `RegProg.Exec`. -/
theorem Exec.mono {p : RegProg σ k αΓ Γ} {input : List αΓ} {rs₁ rs₂ : RegState σ k αΓ Γ input}
    {steps b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (he : p.Exec input rs₁ rs₂ steps b₁) :
    p.Exec input rs₁ rs₂ steps b₂ :=
  he.map id fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦
    ⟨fun i ↦ ⟨(h1 i).1.trans (Int.ofNat_le.mpr hb), fun j hj ↦ (h1 i).2 j (by omega)⟩,
     fun i ↦ ⟨(h2 i).1.trans (Int.ofNat_le.mpr hb), fun j hj ↦ (h2 i).2 j (by omega)⟩,
     loc, hloc, hst⟩

/-- Zero-step execution rule for `RegProg.skip`. -/
theorem Exec.skip {input : List αΓ} {rs : RegState σ k αΓ Γ input} {bound : ℕ} :
    (RegProg.skip (σ := σ) (k := k)).Exec input rs rs 0 bound :=
  (Relation.reachesExact_zero _ _ _).mpr rfl

/-- Single-step execution rule for an atomic register/tape action `RegProg.act f`. -/
theorem Exec.act {f : RegTapeAction σ k αΓ Γ} {input : List αΓ} {r : σ}
    {s : TapeState k αΓ Γ input} {bound : ℕ}
    (hs : s.UsesSpace bound)
    (hs' : (s.apply (f.toTapeAction r)).UsesSpace bound) :
    (RegProg.act f).Exec input (r, s) ((f r (input[s.inPos]?)
      (fun i ↦ s.work i (s.workPos i))).1, s.apply (f.toTapeAction r)) 1 bound :=
  (Relation.reachesExact_one _ _ _).mpr ⟨hs, hs', (), rfl, rfl⟩

/-- Sequential composition execution rule for `RegProg.seq`. -/
theorem Exec.seq {p₁ p₂ : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ rs₃ : RegState σ k αΓ Γ input} {t₁ t₂ bound : ℕ}
    (h₁ : p₁.Exec input rs₁ rs₂ t₁ bound) (h₂ : p₂.Exec input rs₂ rs₃ t₂ bound) :
    (p₁.seq p₂).Exec input rs₁ rs₃ (t₁ + t₂) bound := by
  have he₁ := exec_map (q := p₁.seq p₂) (fun l : p₁.Loc ↦ (.inl l : (p₁.seq p₂).Loc))
    (match p₂.entry with | some l => some (.inr l) | none => none)
    (fun loc r a w ↦ by
      simp only [stepLoc]; cases (p₁.stepLoc loc r a w).1 <;> cases p₂.entry <;> rfl) h₁
  have he₂ := exec_map (q := p₁.seq p₂) (fun l : p₂.Loc ↦ (.inr l : (p₁.seq p₂).Loc)) none
    (fun loc r a w ↦ by simp only [stepLoc]; cases (p₂.stepLoc loc r a w).1 <;> rfl) h₂
  have hentry : (p₁.seq p₂).entry = match p₁.entry with
      | some l => some (.inl l)
      | none => match p₂.entry with | some l => some (.inr l) | none => none := by
    simp only [entry]; cases p₁.entry <;> cases p₂.entry <;> rfl
  rw [Exec, hentry]; exact he₁.trans he₂

/-- True-branch execution rule for `RegProg.ite`. -/
theorem Exec.ite_true {cond : RegTapeTest σ k αΓ Γ} {p₁ p₂ : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {steps bound : ℕ} (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true)
    (h₁ : p₁.Exec input rs₁ rs₂ steps bound) :
    (RegProg.ite cond p₁ p₂).Exec input rs₁ rs₂ (steps + 1) bound :=
  Relation.ReachesExact.head
    ⟨hs, hs, .inl (), rfl, by
      simp only [stepLoc, hc, ↓reduceIte]
      exact Prod.ext (by dsimp only; cases p₁.entry <;> rfl)
        (Prod.ext rfl (TapeState.apply_noop rs₁.2).symm)⟩
    (exec_map (q := RegProg.ite cond p₁ p₂)
      (fun l : p₁.Loc ↦ (.inr (.inl l) : (RegProg.ite cond p₁ p₂).Loc)) none
      (fun loc r a w ↦ by simp only [stepLoc]; cases (p₁.stepLoc loc r a w).1 <;> rfl) h₁)

/-- False-branch execution rule for `RegProg.ite`. -/
theorem Exec.ite_false {cond : RegTapeTest σ k αΓ Γ} {p₁ p₂ : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ : RegState σ k αΓ Γ input} {steps bound : ℕ} (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = false)
    (h₂ : p₂.Exec input rs₁ rs₂ steps bound) :
    (RegProg.ite cond p₁ p₂).Exec input rs₁ rs₂ (steps + 1) bound :=
  Relation.ReachesExact.head
    ⟨hs, hs, .inl (), rfl, by
      simp only [stepLoc, hc, Bool.false_eq_true, ↓reduceIte]
      exact Prod.ext (by dsimp only; cases p₂.entry <;> rfl)
        (Prod.ext rfl (TapeState.apply_noop rs₁.2).symm)⟩
    (exec_map (q := RegProg.ite cond p₁ p₂)
      (fun l : p₂.Loc ↦ (.inr (.inr l) : (RegProg.ite cond p₁ p₂).Loc)) none
      (fun loc r a w ↦ by simp only [stepLoc]; cases (p₂.stepLoc loc r a w).1 <;> rfl) h₂)

/-- Exit execution rule for `RegProg.whileLoop` when the guard evaluates to `false`. -/
theorem Exec.while_false {cond : RegTapeTest σ k αΓ Γ} {body : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs : RegState σ k αΓ Γ input} {bound : ℕ} (hs : rs.2.UsesSpace bound)
    (hc : cond rs.1 (input[rs.2.inPos]?) (fun i ↦ rs.2.work i (rs.2.workPos i)) = false) :
    (RegProg.whileLoop cond body).Exec input rs rs 1 bound :=
  (Relation.reachesExact_one _ _ _).mpr ⟨hs, hs, .inl (), rfl, by
    simp only [stepLoc, hc, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (TapeState.apply_noop rs.2).symm)⟩

/-- Unrolling execution rule for `RegProg.whileLoop` when the guard evaluates to `true`. -/
theorem Exec.while_true {cond : RegTapeTest σ k αΓ Γ} {body : RegProg σ k αΓ Γ} {input : List αΓ}
    {rs₁ rs₂ rs₃ : RegState σ k αΓ Γ input} {t₁ t₂ bound : ℕ} (hs : rs₁.2.UsesSpace bound)
    (hc : cond rs₁.1 (input[rs₁.2.inPos]?) (fun i ↦ rs₁.2.work i (rs₁.2.workPos i)) = true)
    (hb : body.Exec input rs₁ rs₂ t₁ bound)
    (hl : (RegProg.whileLoop cond body).Exec input rs₂ rs₃ t₂ bound) :
    (RegProg.whileLoop cond body).Exec input rs₁ rs₃ (t₁ + t₂ + 1) bound := by
  have h1 : (RegProg.whileLoop cond body).StepWithin input bound
      ((RegProg.whileLoop cond body).entry, rs₁)
      (match body.entry with | some l => some (.inr l) | none => some (.inl ()), rs₁) :=
    ⟨hs, hs, .inl (), rfl, by
      simp only [stepLoc, hc, ↓reduceIte]
      exact Prod.ext rfl (Prod.ext rfl (TapeState.apply_noop rs₁.2).symm)⟩
  have h2 := exec_map (q := RegProg.whileLoop cond body)
    (fun l : body.Loc ↦ (.inr l : (RegProg.whileLoop cond body).Loc))
    (some (.inl ())) (fun _ _ _ _ ↦ rfl) hb
  exact Relation.ReachesExact.head h1 (h2.trans hl)

/-- Generic potential-bounded termination and space/time verification for `RegProg.whileLoop`. -/
theorem Exec.while_potential {cond : RegTapeTest σ k αΓ Γ} {body : RegProg σ k αΓ Γ}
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
        steps ≤ Φ rs₀ + 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro rs₀ hm hInv
    cases hcond : cond rs₀.1 (input[rs₀.2.inPos]?)
        (fun i ↦ rs₀.2.work i (rs₀.2.workPos i)) with
    | false => exact ⟨rs₀, 1, Exec.while_false (hInv_space rs₀ hInv) hcond, hInv, hcond, by omega⟩
    | true =>
      rcases hstep rs₀ hInv hcond with ⟨rs₁, s₁, hb, hInv₁, hpot⟩
      have hΦlt : Φ rs₁ < m := by omega
      rcases ih (Φ rs₁) hΦlt rs₁ le_rfl hInv₁ with ⟨rs_end, s₂, hl, hInv_end, hcond_end, hs₂⟩
      refine ⟨rs_end, s₁ + s₂ + 1, Exec.while_true (hInv_space rs₀ hInv) hcond hb hl,
        hInv_end, hcond_end, by omega⟩

/-- Soundness of `RegProg.toMultiTapeTM` starting from arbitrary initial tape state `s₀`. -/
theorem Exec.toMultiTapeTM_from [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s₀ s : TapeState k αΓ Γ input} {r : σ} {steps bound : ℕ}
    (hs : s.UsesSpace bound) (he : p.Exec input (r₀, s₀) (r, s) steps bound) :
    let M := p.toMultiTapeTM r₀ acceptCond
    let b := acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
    let c₀ : M.Cfg input := ⟨M.q₀, s₀.inPos, s₀.inPos_le, s₀.work, s₀.workPos⟩
    ∃ c : M.Cfg input, c.q = .inr b ∧
      Relation.ReachesExact (M.StepWithinSpace input bound) (steps + 1) c₀ c := by
  let M := p.toMultiTapeTM r₀ acceptCond
  let toCfg : Option p.Loc × RegState σ k αΓ Γ input → M.Cfg input :=
    fun st ↦ ⟨.inl (st.1, st.2.1), st.2.2.inPos, st.2.2.inPos_le, st.2.2.work, st.2.2.workPos⟩
  have hrun : Relation.ReachesExact (M.StepWithinSpace input bound) steps
      ⟨M.q₀, s₀.inPos, s₀.inPos_le, s₀.work, s₀.workPos⟩ (toCfg (none, r, s)) :=
    he.map toCfg (fun _ _ ⟨h1, h2, loc, hloc, hst⟩ ↦ by
      subst hst; refine ⟨h1, h2, by rintro ⟨⟩, by rintro ⟨⟩, _, _, _, ?_, rfl, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
      simp only [toCfg, hloc]; rfl)
  let b := acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
  refine ⟨⟨.inr b, s.inPos, s.inPos_le, s.work, s.workPos⟩, rfl, hrun.tail ?_⟩
  exact ⟨hs, hs, by rintro ⟨⟩, by rintro ⟨⟩, fun i ↦ s.work i (s.workPos i), .stay,
    fun _ ↦ .stay, rfl, by simp [toCfg], fun _ ↦ by simp [toCfg], fun _ ↦ by simp [toCfg]⟩

/-- Soundness of `RegProg.toMultiTapeTM` from `M.initCfg input`. -/
theorem Exec.toMultiTapeTM [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {steps bound : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound) :
    let M := p.toMultiTapeTM r₀ acceptCond
    let b := acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i))
    ∃ c : M.Cfg input, c.q = .inr b ∧
      Relation.ReachesExact (M.StepWithinSpace input bound) (steps + 1) (M.initCfg input) c :=
  he.toMultiTapeTM_from hs

/-- Transfer an accepting `RegProg.Exec` trace to
`(p.toMultiTapeTM r₀ acceptCond).AcceptsInSpace`. -/
theorem Exec.acceptsInSpace [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {steps bound : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound)
    (hacc : acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = true) :
    (p.toMultiTapeTM r₀ acceptCond).AcceptsInSpace bound input := by
  rcases he.toMultiTapeTM hs with ⟨c, hc, hr⟩
  exact ⟨c, hr.reflTransGen, by rw [hc, hacc]; exact rfl⟩

/-- Transfer a rejecting `RegProg.Exec` trace to
`(p.toMultiTapeTM r₀ acceptCond).RejectsInSpace`. -/
theorem Exec.rejectsInSpace [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {steps bound : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound)
    (hrej : acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = false) :
    (p.toMultiTapeTM r₀ acceptCond).RejectsInSpace bound input := by
  rcases he.toMultiTapeTM hs with ⟨c, hc, hr⟩
  exact ⟨c, hr.reflTransGen, by rw [hc, hrej]; exact rfl⟩

/-- Transfer an accepting `RegProg.Exec` trace to
`(p.toMultiTapeTM r₀ acceptCond).AcceptsInTime`. -/
theorem Exec.acceptsInTime [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {steps bound T : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound)
    (hacc : acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = true)
    (ht : steps + 1 ≤ T) :
    (p.toMultiTapeTM r₀ acceptCond).AcceptsInTime T input := by
  rcases he.toMultiTapeTM hs with ⟨c, hc, hr⟩
  exact ⟨c, (hr.mono_rel fun _ _ h ↦ h.2.2).reachesWithin ht, by rw [hc, hacc]; exact rfl⟩

/-- Transfer a rejecting `RegProg.Exec` trace to
`(p.toMultiTapeTM r₀ acceptCond).RejectsInTime`. -/
theorem Exec.rejectsInTime [Fintype σ] [DecidableEq σ] {p : RegProg σ k αΓ Γ} {r₀ : σ}
    {acceptCond : RegTapeTest σ k αΓ Γ} {input : List αΓ}
    {s : TapeState k αΓ Γ input} {r : σ} {steps bound T : ℕ}
    (hs : s.UsesSpace bound)
    (he : p.Exec input (r₀, ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩) (r, s) steps bound)
    (hrej : acceptCond r (input[s.inPos]?) (fun i ↦ s.work i (s.workPos i)) = false)
    (ht : steps + 1 ≤ T) :
    (p.toMultiTapeTM r₀ acceptCond).RejectsInTime T input := by
  rcases he.toMultiTapeTM hs with ⟨c, hc, hr⟩
  exact ⟨c, (hr.mono_rel fun _ _ h ↦ h.2.2).reachesWithin ht, by rw [hc, hrej]; exact rfl⟩

end RegProg

/-- Non-vacuity witness exercising binary coding, `RegProg` execution, and space/time
acceptance/rejection. -/
private theorem witness_clockedDiagonalSim :
    let f : RegTapeAction Bool 1 Bool SimSym := fun _ a w ↦
      (match a with | some true => true | _ => false, w, .stay, fun _ ↦ .stay)
    let p : RegProg Bool 1 Bool SimSym := .act f
    let M := p.toMultiTapeTM false fun r _ _ ↦ r
    bitsVal (natToBits 5) = 5 ∧ onesCount (incBits [true, true]) = 1 ∧
      M.AcceptsInSpace 0 [true] ∧ M.RejectsInSpace 0 [false] ∧
      M.AcceptsInTime 2 [true] ∧ M.RejectsInTime 2 [false] := by
  intro f p M
  let s₀ : TapeState 1 Bool SimSym [true] := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  let s₁ : TapeState 1 Bool SimSym [false] := ⟨0, Nat.zero_le _, fun _ _ ↦ none, fun _ ↦ 0⟩
  have hs₀ : s₀.UsesSpace 0 := fun _ ↦ ⟨by simp [s₀], fun _ _ ↦ rfl⟩
  have hs₁ : s₁.UsesSpace 0 := fun _ ↦ ⟨by simp [s₁], fun _ _ ↦ rfl⟩
  have hactT : p.Exec [true] (false, s₀) (true, s₀.apply (f.toTapeAction false)) 1 0 :=
    RegProg.Exec.act hs₀ (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f, RegTapeAction.toTapeAction,
      s₀], fun j hj ↦ by simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₀]⟩)
  have hactF : p.Exec [false] (false, s₁) (false, s₁.apply (f.toTapeAction false)) 1 0 :=
    RegProg.Exec.act hs₁ (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f, RegTapeAction.toTapeAction,
      s₁], fun j hj ↦ by simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₁]⟩)
  refine ⟨bitsVal_natToBits 5, by decide, ?_, ?_, ?_, ?_⟩
  · exact hactT.acceptsInSpace (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f,
      RegTapeAction.toTapeAction, s₀], fun _ _ ↦ by
      simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₀]⟩) rfl
  · exact hactF.rejectsInSpace (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f,
      RegTapeAction.toTapeAction, s₁], fun _ _ ↦ by
      simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₁]⟩) rfl
  · exact hactT.acceptsInTime (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f,
      RegTapeAction.toTapeAction, s₀], fun _ _ ↦ by
      simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₀]⟩) rfl le_rfl
  · exact hactF.rejectsInTime (fun _ ↦ ⟨by simp [TapeState.apply_workPos, f,
      RegTapeAction.toTapeAction, s₁], fun _ _ ↦ by
      simp [TapeState.apply_work, f, RegTapeAction.toTapeAction, s₁]⟩) rfl le_rfl

end PaperLib.Computability.SchaeferHolantKernel
