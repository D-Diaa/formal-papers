module

public import PaperLib.Computability.Automata.StateElimination
public import PaperLib.Computability.Automata.Recognisable
public import Mathlib.Computability.NFA

import Mathlib.Basic.Finite.Sum

/-!
# Two-Way Alphabets, Language Inversion, Finite NFAs, and Sublanguage Closure

This module develops foundational machinery for two-way nondeterministic finite automata and
sublanguage-closed language families over finite alphabets:

1. **Two-way alphabets (`TwoWayLetter`)**: formal forward (`fwd a`) and backward (`bwd a`) copies
   of an alphabet `α`, involution `TwoWayLetter.flip`, direction predicates, and finiteness
   transfer via `TwoWayLetter.equivSum`.
2. **Word and language inversion (`Language.invWord`, `Language.inv`, `RegularExpression.inv`)**:
   reversal paired with symbol inversion, regularity preservation (`Language.IsRegular.inv`), and
   one-way languages (`Language.IsOneWay`) closed under Kleene operations.
3. **Concrete finite NFAs (`FinNFA`)**: `Fin stateCount`-indexed NFAs embedded into Mathlib's
   `NFA` (`FinNFA.toNFA`, `FinNFA.isRegular_accepts`), point-to-point subautomata and sublanguages
   (`FinNFA.subNFA`, `FinNFA.sublanguage`) with path-splitting identities, embedding from `FinDFA`
   (`FinNFA.ofFinDFA`) and completeness for regular languages (`Language.IsRegular.exists_finNFA`),
   automaton inversion (`FinNFA.inv`), and one-way transition predicates (`FinNFA.IsOneWay`).
4. **Simple regular expressions and sublanguage closure (`SimpleRegularExpression`,
   `Language.IsClosedUnderSublanguages`)**: finite-alternation and single-letter Kleene-star
   expressions, closure of forward simple regular expressions under sublanguages, and concrete
   negative and positive parity closure witnesses over `Unit`.

## Main declarations

* `TwoWayLetter`, `TwoWayLetter.equivSum`, `TwoWayLetter.flip`, `TwoWayLetter.isFwd`,
  `TwoWayLetter.letter`: two-way alphabet copies and operations.
* `Language.invWord`, `Language.inv`, `RegularExpression.inv`, `RegularExpression.matches'_inv`,
  `Language.IsRegular.inv`, `Language.IsOneWay`: word/language inversion and one-way languages.
* `FinNFA`, `FinNFA.toNFA`, `FinNFA.accepts`, `FinNFA.subNFA`, `FinNFA.sublanguage`,
  `FinNFA.size`, `FinNFA.ofFinDFA`, `Language.IsRegular.exists_finNFA`, `FinNFA.inv`,
  `FinNFA.IsOneWay`: concrete finite NFAs and sublanguage calculus.
* `SimpleRegularExpression`, `Language.IsSRE`, `Language.IsClosedUnderSublanguages`,
  `Language.IsClosedUnderConcat`, `Language.IsClosedUnderInv`,
  `Language.sre_isClosedUnderSublanguages`, `Language.evenLengthLang`,
  `Language.oddLengthLang`, `Language.not_isClosedUnderSublanguages_singleton_evenLength`,
  `Language.isClosedUnderSublanguages_parityWitness`: simple regular expressions and sublanguage
  closure theorems.
-/

public section

open scoped Computability

universe u

section TwoWayAlphabet

/-- Two-way copy of an alphabet `α`, distinguishing forward moves `fwd a` from backward moves
`bwd a`. -/
inductive TwoWayLetter (α : Type u) : Type u
  | fwd (a : α)
  | bwd (a : α)
  deriving DecidableEq, Repr

namespace TwoWayLetter

variable {α : Type u}

/-- Canonical equivalence between `TwoWayLetter α` and `α ⊕ α`. -/
def equivSum : TwoWayLetter α ≃ α ⊕ α where
  toFun
    | fwd a => Sum.inl a
    | bwd a => Sum.inr a
  invFun
    | Sum.inl a => fwd a
    | Sum.inr a => bwd a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Definitional unfolding of `TwoWayLetter.equivSum`. -/
theorem equivSum_def :
    (equivSum : TwoWayLetter α ≃ α ⊕ α) =
      ⟨fun x ↦ match x with | fwd a => Sum.inl a | bwd a => Sum.inr a,
       fun x ↦ match x with | Sum.inl a => fwd a | Sum.inr a => bwd a,
       fun x ↦ by cases x <;> rfl, fun x ↦ by cases x <;> rfl⟩ := by rfl

@[simp]
theorem equivSum_fwd (a : α) : equivSum (fwd a) = Sum.inl a := by rfl

@[simp]
theorem equivSum_bwd (a : α) : equivSum (bwd a) = Sum.inr a := by rfl

@[simp]
theorem equivSum_symm_inl (a : α) : equivSum.symm (Sum.inl a) = fwd a := by rfl

@[simp]
theorem equivSum_symm_inr (a : α) : equivSum.symm (Sum.inr a) = bwd a := by rfl

/-- Finiteness witness `Fintype (TwoWayLetter α)` induced by `TwoWayLetter.equivSum`. -/
instance instFintype [Fintype α] : Fintype (TwoWayLetter α) :=
  Fintype.ofEquiv (α ⊕ α) equivSum.symm

@[simp]
theorem card [Fintype α] :
    Fintype.card (TwoWayLetter α) = Fintype.card α + Fintype.card α := by
  rw [Fintype.card_congr equivSum, Fintype.card_sum]

/-- `Finite` instance on `TwoWayLetter α` when `α` is `Finite`. -/
instance instFinite [Finite α] : Finite (TwoWayLetter α) :=
  Finite.of_equiv (α ⊕ α) equivSum.symm

/-- Reverses the traversal direction of a two-way symbol (`fwd a ↦ bwd a`, `bwd a ↦ fwd a`). -/
def flip : TwoWayLetter α → TwoWayLetter α
  | fwd a => bwd a
  | bwd a => fwd a

/-- Definitional unfolding of `TwoWayLetter.flip`. -/
theorem flip_def (x : TwoWayLetter α) :
    x.flip = match x with | fwd a => bwd a | bwd a => fwd a := by rfl

@[simp]
theorem flip_fwd (a : α) : (fwd a).flip = bwd a := by rfl

@[simp]
theorem flip_bwd (a : α) : (bwd a).flip = fwd a := by rfl

@[simp]
theorem flip_flip (x : TwoWayLetter α) : x.flip.flip = x := by
  cases x <;> rfl

/-- `TwoWayLetter.flip` is an involution. -/
theorem flip_involutive : Function.Involutive (flip (α := α)) :=
  flip_flip

/-- `TwoWayLetter.flip` is injective. -/
theorem flip_injective : Function.Injective (flip (α := α)) :=
  flip_involutive.injective

/-- `TwoWayLetter.flip` is surjective. -/
theorem flip_surjective : Function.Surjective (flip (α := α)) :=
  flip_involutive.surjective

/-- `TwoWayLetter.flip` is bijective. -/
theorem flip_bijective : Function.Bijective (flip (α := α)) :=
  flip_involutive.bijective

/-- Boolean predicate testing whether a two-way symbol is forward-directed (`fwd`). -/
def isFwd : TwoWayLetter α → Bool
  | fwd _ => true
  | bwd _ => false

/-- Definitional unfolding of `TwoWayLetter.isFwd`. -/
theorem isFwd_def (x : TwoWayLetter α) :
    x.isFwd = match x with | fwd _ => true | bwd _ => false := by rfl

@[simp]
theorem isFwd_fwd (a : α) : (fwd a).isFwd = true := by rfl

@[simp]
theorem isFwd_bwd (a : α) : (bwd a).isFwd = false := by rfl

/-- Underlying alphabet symbol of a two-way letter, forgetting direction. -/
def letter : TwoWayLetter α → α
  | fwd a => a
  | bwd a => a

/-- Definitional unfolding of `TwoWayLetter.letter`. -/
theorem letter_def (x : TwoWayLetter α) :
    x.letter = match x with | fwd a => a | bwd a => a := by rfl

@[simp]
theorem letter_fwd (a : α) : (fwd a).letter = a := by rfl

@[simp]
theorem letter_bwd (a : α) : (bwd a).letter = a := by rfl

@[simp]
theorem letter_flip (x : TwoWayLetter α) : x.flip.letter = x.letter := by
  cases x <;> rfl

end TwoWayLetter

end TwoWayAlphabet

section InversionAndOneWay

namespace Language

variable {α : Type u}

/-- Word inversion on `List (TwoWayLetter α)`: reverses the word and flips every symbol's
direction. -/
def invWord (w : List (TwoWayLetter α)) : List (TwoWayLetter α) :=
  w.reverse.map TwoWayLetter.flip

/-- Definitional unfolding of `Language.invWord`. -/
theorem invWord_def (w : List (TwoWayLetter α)) :
    invWord w = w.reverse.map TwoWayLetter.flip := by rfl

@[simp]
theorem invWord_nil : invWord (α := α) [] = [] := by rfl

@[simp]
theorem invWord_singleton (x : TwoWayLetter α) : invWord [x] = [x.flip] := by rfl

/-- Unfolding `Language.invWord` on a nonempty cons list `x :: w`. -/
theorem invWord_cons (x : TwoWayLetter α) (w : List (TwoWayLetter α)) :
    invWord (x :: w) = invWord w ++ [x.flip] := by
  simp [invWord]

@[simp]
theorem invWord_append (u v : List (TwoWayLetter α)) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord]

@[simp]
theorem invWord_invWord (w : List (TwoWayLetter α)) : invWord (invWord w) = w := by
  simp [invWord, List.map_reverse, Function.comp_def]

/-- `Language.invWord` is an involution on `List (TwoWayLetter α)`. -/
theorem invWord_involutive : Function.Involutive (invWord (α := α)) :=
  invWord_invWord

/-- `Language.invWord` is injective. -/
theorem invWord_injective : Function.Injective (invWord (α := α)) :=
  invWord_involutive.injective

/-- `Language.invWord` is surjective. -/
theorem invWord_surjective : Function.Surjective (invWord (α := α)) :=
  invWord_involutive.surjective

/-- `Language.invWord` is bijective. -/
theorem invWord_bijective : Function.Bijective (invWord (α := α)) :=
  invWord_involutive.bijective

@[simp]
theorem length_invWord (w : List (TwoWayLetter α)) : (invWord w).length = w.length := by
  simp [invWord]

@[simp]
theorem invWord_eq_nil_iff (w : List (TwoWayLetter α)) : invWord w = [] ↔ w = [] := by
  simp [invWord]

/-- Language inversion `L.inv` consisting of all two-way words whose inverse word belongs to
`L`. -/
def inv (L : Language (TwoWayLetter α)) : Language (TwoWayLetter α) :=
  {w | invWord w ∈ L}

/-- Definitional unfolding of `Language.inv`. -/
theorem inv_def (L : Language (TwoWayLetter α)) : L.inv = {w | invWord w ∈ L} := by rfl

@[simp]
theorem mem_inv_iff (L : Language (TwoWayLetter α)) (w : List (TwoWayLetter α)) :
    w ∈ L.inv ↔ invWord w ∈ L := by rfl

/-- Expresses `L.inv` via `Language.map TwoWayLetter.flip` and `Language.reverse`. -/
theorem inv_eq_map_reverse (L : Language (TwoWayLetter α)) :
    L.inv = Language.map TwoWayLetter.flip L.reverse := by
  ext w
  change invWord w ∈ L ↔ ∃ u, u ∈ L.reverse ∧ u.map TwoWayLetter.flip = w
  simp only [Language.mem_reverse]
  constructor
  · intro hw
    refine ⟨w.map TwoWayLetter.flip, ?_, ?_⟩
    · simpa [invWord, List.map_reverse] using hw
    · simp [List.map_map, Function.comp_def]
  · rintro ⟨u, hu, rfl⟩
    simpa [invWord, List.map_reverse, List.map_map, Function.comp_def] using hu

@[simp]
theorem inv_zero : (0 : Language (TwoWayLetter α)).inv = 0 := by
  ext w; simp

@[simp]
theorem inv_one : (1 : Language (TwoWayLetter α)).inv = 1 := by
  ext w; simp

@[simp]
theorem inv_mul (L M : Language (TwoWayLetter α)) : (L * M).inv = M.inv * L.inv := by
  simp [inv_eq_map_reverse]

@[simp]
theorem inv_sup (L M : Language (TwoWayLetter α)) : (L ⊔ M).inv = L.inv ⊔ M.inv := by
  ext w; rfl

/-- Distributivity of `Language.inv` over language union `+`. -/
theorem inv_add (L M : Language (TwoWayLetter α)) : (L + M).inv = L.inv + M.inv :=
  inv_sup L M

/-- Distributivity of `Language.inv` over finite powers. -/
theorem inv_pow (L : Language (TwoWayLetter α)) (n : ℕ) : (L ^ n).inv = L.inv ^ n := by
  simp [inv_eq_map_reverse, map_pow]

@[simp]
theorem inv_kstar (L : Language (TwoWayLetter α)) : (L∗).inv = L.inv∗ := by
  simp [inv_eq_map_reverse]

@[simp]
theorem inv_inv (L : Language (TwoWayLetter α)) : L.inv.inv = L := by
  ext w; simp

@[simp]
theorem inv_singleton_char (x : TwoWayLetter α) :
    ({[x]} : Language (TwoWayLetter α)).inv = {[x.flip]} := by
  ext w
  have hmem (y : TwoWayLetter α) (u : List (TwoWayLetter α)) :
      u ∈ ({[y]} : Language (TwoWayLetter α)) ↔ u = [y] := Iff.rfl
  simp only [mem_inv_iff, hmem]
  exact ⟨fun hw ↦ by simpa using congrArg invWord hw, fun hw ↦ by rw [hw]; simp⟩

end Language

namespace RegularExpression

variable {α : Type u}

/-- Syntactic inversion of a regular expression over `TwoWayLetter α`, flipping characters and
reversing concatenation order. -/
def inv : RegularExpression (TwoWayLetter α) → RegularExpression (TwoWayLetter α)
  | 0 => 0
  | 1 => 1
  | char x => char x.flip
  | P + Q => P.inv + Q.inv
  | P * Q => Q.inv * P.inv
  | star P => star P.inv

/-- Definitional unfolding of `RegularExpression.inv`. -/
theorem inv_def (r : RegularExpression (TwoWayLetter α)) :
    r.inv =
      match r with
      | 0 => 0
      | 1 => 1
      | char x => char x.flip
      | P + Q => P.inv + Q.inv
      | P * Q => Q.inv * P.inv
      | star P => star P.inv := by
  cases r <;> rfl

@[simp]
theorem inv_zero : (0 : RegularExpression (TwoWayLetter α)).inv = 0 := by rfl

@[simp]
theorem inv_one : (1 : RegularExpression (TwoWayLetter α)).inv = 1 := by rfl

@[simp]
theorem inv_char (x : TwoWayLetter α) : (char x).inv = char x.flip := by rfl

@[simp]
theorem inv_add (P Q : RegularExpression (TwoWayLetter α)) : (P + Q).inv = P.inv + Q.inv := by
  rfl

@[simp]
theorem inv_mul (P Q : RegularExpression (TwoWayLetter α)) : (P * Q).inv = Q.inv * P.inv := by
  rfl

@[simp]
theorem inv_star (P : RegularExpression (TwoWayLetter α)) : P.star.inv = P.inv.star := by rfl

@[simp]
theorem inv_inv (r : RegularExpression (TwoWayLetter α)) : r.inv.inv = r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char x => simp
  | plus P Q ihP ihQ => simp [ihP, ihQ]
  | comp P Q ihP ihQ => simp [ihP, ihQ]
  | star P ihP => simp [ihP]

/-- `RegularExpression.inv` matches the inverted language `Language.inv r.matches'`. -/
theorem matches'_inv (r : RegularExpression (TwoWayLetter α)) :
    r.inv.matches' = Language.inv r.matches' := by
  induction r with
  | zero => simp [RegularExpression.matches'_zero]
  | epsilon => simp [RegularExpression.matches'_epsilon]
  | char x => rw [inv_char, RegularExpression.matches'_char, RegularExpression.matches'_char,
      Language.inv_singleton_char]
  | plus P Q ihP ihQ =>
    change (P + Q).inv.matches' = (P + Q).matches'.inv
    rw [inv_add, RegularExpression.matches'_add, RegularExpression.matches'_add, ihP, ihQ,
      Language.inv_add]
  | comp P Q ihP ihQ =>
    change (P * Q).inv.matches' = (P * Q).matches'.inv
    rw [inv_mul, RegularExpression.matches'_mul, RegularExpression.matches'_mul, ihP, ihQ,
      Language.inv_mul]
  | star P ihP =>
    rw [inv_star, RegularExpression.matches'_star, RegularExpression.matches'_star, ihP,
      Language.inv_kstar]

end RegularExpression

namespace Language

variable {α : Type u}

/-- Regularity over `TwoWayLetter α` is preserved by language inversion `Language.inv`. -/
theorem IsRegular.inv [Finite α] {L : Language (TwoWayLetter α)} (hL : L.IsRegular) :
    L.inv.IsRegular := by
  obtain ⟨r, rfl⟩ := Language.isRegular_iff_exists_regularExpression.mp hL
  rw [← RegularExpression.matches'_inv]
  exact r.inv.matches'_isRegular

/-- Predicate asserting that every symbol occurring in every word of `L : Language (TwoWayLetter α)`
is forward-directed (`TwoWayLetter.fwd`). -/
def IsOneWay (L : Language (TwoWayLetter α)) : Prop :=
  ∀ w ∈ L, ∀ x ∈ w, ∃ a, x = TwoWayLetter.fwd a

/-- Definitional unfolding of `Language.IsOneWay`. -/
theorem isOneWay_def (L : Language (TwoWayLetter α)) :
    L.IsOneWay = ∀ w ∈ L, ∀ x ∈ w, ∃ a, x = TwoWayLetter.fwd a := by rfl

@[simp]
theorem isOneWay_iff (L : Language (TwoWayLetter α)) :
    L.IsOneWay ↔ ∀ w ∈ L, ∀ x ∈ w, ∃ a, x = TwoWayLetter.fwd a := by rfl

/-- The empty language `0` is one-way. -/
theorem isOneWay_zero : (0 : Language (TwoWayLetter α)).IsOneWay := by
  intro w hw; simp at hw

/-- The unit language `1` is one-way. -/
theorem isOneWay_one : (1 : Language (TwoWayLetter α)).IsOneWay := by
  intro w hw x hx
  rw [Language.mem_one] at hw
  subst hw
  simp at hx

/-- Every single forward-letter language `{[TwoWayLetter.fwd a]}` is one-way. -/
theorem isOneWay_singleton_fwd (a : α) :
    ({[TwoWayLetter.fwd a]} : Language (TwoWayLetter α)).IsOneWay := by
  intro w hw x hx
  change w = [TwoWayLetter.fwd a] at hw
  subst hw
  simp only [List.mem_singleton] at hx
  exact ⟨a, hx⟩

/-- Monotonicity of `Language.IsOneWay` under language inclusion. -/
theorem IsOneWay.mono {L₁ L₂ : Language (TwoWayLetter α)} (h : L₁ ≤ L₂)
    (h₂ : L₂.IsOneWay) : L₁.IsOneWay :=
  fun w hw x hx ↦ h₂ w (h hw) x hx

/-- One-way languages are closed under union. -/
theorem IsOneWay.add {L₁ L₂ : Language (TwoWayLetter α)} (h₁ : L₁.IsOneWay)
    (h₂ : L₂.IsOneWay) : (L₁ + L₂).IsOneWay := by
  intro w hw x hx
  rcases (Language.mem_add L₁ L₂ w).mp hw with hw₁ | hw₂
  · exact h₁ w hw₁ x hx
  · exact h₂ w hw₂ x hx

/-- `L₁ + L₂` is one-way iff both `L₁` and `L₂` are one-way. -/
theorem isOneWay_add_iff (L₁ L₂ : Language (TwoWayLetter α)) :
    (L₁ + L₂).IsOneWay ↔ L₁.IsOneWay ∧ L₂.IsOneWay :=
  ⟨fun h ↦ ⟨h.mono le_sup_left, h.mono le_sup_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.add h₂⟩

/-- One-way languages are closed under concatenation. -/
theorem IsOneWay.mul {L₁ L₂ : Language (TwoWayLetter α)} (h₁ : L₁.IsOneWay)
    (h₂ : L₂.IsOneWay) : (L₁ * L₂).IsOneWay := by
  intro w hw x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
  rcases List.mem_append.mp hx with hxu | hxv
  · exact h₁ u hu x hxu
  · exact h₂ v hv x hxv

/-- One-way languages are closed under finite powers. -/
theorem IsOneWay.pow {L : Language (TwoWayLetter α)} (h : L.IsOneWay) (n : ℕ) :
    (L ^ n).IsOneWay := by
  induction n with
  | zero => rw [pow_zero]; exact isOneWay_one
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- One-way languages are closed under Kleene star. -/
theorem IsOneWay.kstar {L : Language (TwoWayLetter α)} (h : L.IsOneWay) : L∗.IsOneWay := by
  intro w hw x hx
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
  obtain ⟨y, hyS, hxy⟩ := List.mem_flatten.mp hx
  exact h y (hS y hyS) x hxy

end Language

end InversionAndOneWay

section FiniteNFA

/-- Concrete nondeterministic finite automaton over alphabet `α` with `stateCount` states indexed
by `Fin stateCount` and explicit `Finset` transition tables, initial states, and accepting states.
Note that `stateCount = 0` is permitted and recognizes `0 : Language α`. -/
structure FinNFA (α : Type u) where
  /-- Number of states of the automaton. -/
  stateCount : ℕ
  /-- Nondeterministic transition table mapping `(q, a)` to a `Finset` of successor states. -/
  step : Fin stateCount → α → Finset (Fin stateCount)
  /-- Set of initial states. -/
  start : Finset (Fin stateCount)
  /-- Set of accepting states. -/
  accept : Finset (Fin stateCount)

namespace FinNFA

variable {α : Type u}

/-- Embeds a `FinNFA α` into Mathlib's `NFA α (Fin M.stateCount)`. -/
def toNFA (M : FinNFA α) : NFA α (Fin M.stateCount) where
  step q a := (M.step q a : Set (Fin M.stateCount))
  start := (M.start : Set (Fin M.stateCount))
  accept := (M.accept : Set (Fin M.stateCount))

/-- Definitional unfolding of `FinNFA.toNFA`. -/
theorem toNFA_def (M : FinNFA α) :
    M.toNFA =
      { step := fun q a ↦ (M.step q a : Set (Fin M.stateCount))
        start := (M.start : Set (Fin M.stateCount))
        accept := (M.accept : Set (Fin M.stateCount)) } := by rfl

@[simp]
theorem toNFA_step (M : FinNFA α) (q : Fin M.stateCount) (a : α) :
    M.toNFA.step q a = (M.step q a : Set (Fin M.stateCount)) := by rfl

@[simp]
theorem toNFA_start (M : FinNFA α) :
    M.toNFA.start = (M.start : Set (Fin M.stateCount)) := by rfl

@[simp]
theorem toNFA_accept (M : FinNFA α) :
    M.toNFA.accept = (M.accept : Set (Fin M.stateCount)) := by rfl

/-- The formal language accepted by `M : FinNFA α`. -/
def accepts (M : FinNFA α) : Language α :=
  M.toNFA.accepts

/-- Definitional unfolding of `FinNFA.accepts`. -/
theorem accepts_def (M : FinNFA α) : M.accepts = M.toNFA.accepts := by rfl

/-- Every `FinNFA` accepts a regular language. -/
theorem isRegular_accepts (M : FinNFA α) : M.accepts.IsRegular :=
  ⟨Set (Fin M.stateCount), inferInstance, M.toNFA.toDFA,
    by rw [NFA.toDFA_correct, ← M.accepts_def]⟩

/-- Point-to-point subautomaton `M.subNFA q q'` obtained by setting initial states to `{q}` and
accepting states to `{q'}` while keeping `M.step`. -/
@[expose, reducible]
def subNFA (M : FinNFA α) (q q' : Fin M.stateCount) : FinNFA α where
  stateCount := M.stateCount
  step := M.step
  start := {q}
  accept := {q'}

/-- Definitional unfolding of `FinNFA.subNFA`. -/
theorem subNFA_def (M : FinNFA α) (q q' : Fin M.stateCount) :
    M.subNFA q q' = ⟨M.stateCount, M.step, {q}, {q'}⟩ := rfl

/-- State count of `M.subNFA q q'` equals `M.stateCount`. -/
theorem subNFA_stateCount (M : FinNFA α) (q q' : Fin M.stateCount) :
    (M.subNFA q q').stateCount = M.stateCount := rfl

@[simp]
theorem subNFA_step (M : FinNFA α) (q q' : Fin M.stateCount) :
    (M.subNFA q q').step = M.step := rfl

@[simp]
theorem subNFA_start (M : FinNFA α) (q q' : Fin M.stateCount) :
    (M.subNFA q q').start = {q} := rfl

@[simp]
theorem subNFA_accept (M : FinNFA α) (q q' : Fin M.stateCount) :
    (M.subNFA q q').accept = {q'} := rfl

private lemma evalFrom_subNFA (M : FinNFA α) (q q' : Fin M.stateCount)
    (S : Set (Fin M.stateCount)) (w : List α) :
    (M.subNFA q q').toNFA.evalFrom S w = M.toNFA.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    have hstep : (M.subNFA q q').toNFA.stepSet S a = M.toNFA.stepSet S a := by
      ext s
      simp only [NFA.mem_stepSet, toNFA_step]
    rw [NFA.evalFrom_cons, hstep, NFA.evalFrom_cons, ih]

/-- Point-to-point sublanguage `M[q, q']` recognized from state `q` to state `q'`. -/
def sublanguage (M : FinNFA α) (q q' : Fin M.stateCount) : Language α :=
  (M.subNFA q q').accepts

/-- Definitional unfolding of `FinNFA.sublanguage`. -/
theorem sublanguage_def (M : FinNFA α) (q q' : Fin M.stateCount) :
    M.sublanguage q q' = (M.subNFA q q').accepts := by rfl

/-- Membership characterization of `M.sublanguage q q'` via `M.toNFA.evalFrom {q} w`. -/
theorem mem_sublanguage_iff (M : FinNFA α) (q q' : Fin M.stateCount) (w : List α) :
    w ∈ M.sublanguage q q' ↔ q' ∈ M.toNFA.evalFrom {q} w := by
  rw [sublanguage_def, accepts_def, NFA.mem_accepts]
  simp only [toNFA_accept, toNFA_start, Finset.coe_singleton, Set.mem_singleton_iff]
  rw [evalFrom_subNFA]
  constructor
  · rintro ⟨s, rfl, hse⟩
    exact hse
  · intro h
    exact ⟨q', rfl, h⟩

/-- Characterization of `M.accepts` as the union of point-to-point sublanguages `M.sublanguage q q'`
over start states `q ∈ M.start` and accepting states `q' ∈ M.accept`. -/
theorem mem_accepts_iff_exists_sublanguage (M : FinNFA α) (w : List α) :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ q' ∈ M.accept, w ∈ M.sublanguage q q' := by
  rw [accepts_def, NFA.mem_accepts]
  simp only [toNFA_accept, toNFA_start, Finset.mem_coe, mem_sublanguage_iff]
  constructor
  · rintro ⟨q', hq', h⟩
    rw [NFA.mem_evalFrom_iff_exists] at h
    rcases h with ⟨q, hq, hqq'⟩
    exact ⟨q, hq, q', hq', hqq'⟩
  · rintro ⟨q, hq, q', hq', hqq'⟩
    refine ⟨q', hq', ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨q, hq, hqq'⟩

/-- `M.accepts` equals the indexed supremum of `M.sublanguage q q'` over `q ∈ M.start` and
`q' ∈ M.accept`. -/
theorem accepts_eq_iSup_sublanguage (M : FinNFA α) :
    M.accepts = ⨆ q ∈ M.start, ⨆ q' ∈ M.accept, M.sublanguage q q' := by
  ext w
  simp only [mem_accepts_iff_exists_sublanguage, Language.mem_iSup, exists_prop]

/-- Sublanguage concatenation property: `M[q₀, q₁] * M[q₁, q₂] ≤ M[q₀, q₂]`. -/
theorem sublanguage_mul_le (M : FinNFA α) (q₀ q₁ q₂ : Fin M.stateCount) :
    M.sublanguage q₀ q₁ * M.sublanguage q₁ q₂ ≤ M.sublanguage q₀ q₂ := by
  intro w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
  change u ++ v ∈ M.sublanguage q₀ q₂
  rw [mem_sublanguage_iff] at hu hv ⊢
  rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  exact ⟨q₁, hu, hv⟩

@[simp]
theorem nil_mem_sublanguage_iff (M : FinNFA α) (q q' : Fin M.stateCount) :
    [] ∈ M.sublanguage q q' ↔ q = q' := by
  rw [mem_sublanguage_iff, NFA.evalFrom_nil, Set.mem_singleton_iff, eq_comm]

/-- The empty word belongs to `M.sublanguage q q` for every state `q`. -/
theorem nil_mem_sublanguage_self (M : FinNFA α) (q : Fin M.stateCount) :
    [] ∈ M.sublanguage q q :=
  (nil_mem_sublanguage_iff M q q).mpr rfl

@[simp]
theorem singleton_mem_sublanguage_iff (M : FinNFA α) (q q' : Fin M.stateCount) (a : α) :
    [a] ∈ M.sublanguage q q' ↔ q' ∈ M.step q a := by
  rw [mem_sublanguage_iff, NFA.evalFrom_singleton, NFA.stepSet_singleton, toNFA_step,
    Finset.mem_coe]

/-- Single-step unfolding of `M.sublanguage` on a nonempty word `a :: w`. -/
theorem cons_mem_sublanguage_iff (M : FinNFA α) (q q' : Fin M.stateCount) (a : α) (w : List α) :
    a :: w ∈ M.sublanguage q q' ↔ ∃ r ∈ M.step q a, w ∈ M.sublanguage r q' := by
  rw [mem_sublanguage_iff, NFA.evalFrom_cons, NFA.stepSet_singleton, toNFA_step,
    NFA.mem_evalFrom_iff_exists]
  simp only [Finset.mem_coe, mem_sublanguage_iff]

/-- Exact concatenation splitting of `M.sublanguage q₀ q₂` across any word split `u ++ v`. -/
theorem append_mem_sublanguage_iff (M : FinNFA α) (q₀ q₂ : Fin M.stateCount) (u v : List α) :
    u ++ v ∈ M.sublanguage q₀ q₂ ↔
      ∃ q₁ : Fin M.stateCount, u ∈ M.sublanguage q₀ q₁ ∧ v ∈ M.sublanguage q₁ q₂ := by
  rw [mem_sublanguage_iff, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  simp only [mem_sublanguage_iff]

/-- Splitting a path in `M.sublanguage q q'` at any decomposition `u ++ v` via an intermediate
state `q₁`. -/
theorem sublanguage_split_path (M : FinNFA α) {q q' : Fin M.stateCount} {u v : List α}
    (h : u ++ v ∈ M.sublanguage q q') :
    ∃ q₁ : Fin M.stateCount, u ∈ M.sublanguage q q₁ ∧ v ∈ M.sublanguage q₁ q' :=
  (append_mem_sublanguage_iff M q q' u v).mp h

/-- Run-function characterization of `w ∈ M.sublanguage q q'` as a sequence of intermediate states
`Fin (w.length + 1) → Fin M.stateCount`. -/
theorem mem_sublanguage_iff_exists_run (M : FinNFA α) (q q' : Fin M.stateCount) (w : List α) :
    w ∈ M.sublanguage q q' ↔
      ∃ f : Fin (w.length + 1) → Fin M.stateCount,
        f 0 = q ∧ f (Fin.last w.length) = q' ∧
          ∀ i : Fin w.length, f i.succ ∈ M.step (f i.castSucc) w[i] := by
  induction w generalizing q with
  | nil =>
    rw [nil_mem_sublanguage_iff]
    constructor
    · rintro rfl
      refine ⟨fun _ ↦ q, rfl, rfl, fun i ↦ i.elim0⟩
    · rintro ⟨f, h0, hlast, _⟩
      exact h0.symm.trans (by simpa [Fin.last] using hlast)
  | cons a w ih =>
    rw [cons_mem_sublanguage_iff]
    constructor
    · rintro ⟨r, hr, hw⟩
      obtain ⟨g, hg0, hglast, hgstep⟩ := (ih r).mp hw
      let f : Fin ((a :: w).length + 1) → Fin M.stateCount := Fin.cons q g
      refine ⟨f, rfl, ?_, fun i ↦ ?_⟩
      · have hlast : (Fin.last (a :: w).length : Fin ((a :: w).length + 1)) =
            (Fin.last w.length).succ := by
          ext; simp [Fin.last]
        rw [hlast]
        simpa [f, Fin.cons_succ] using hglast
      · refine Fin.cases ?_ ?_ i
        · simpa [f, Fin.cons_succ, hg0] using hr
        · intro j
          simpa [f, Fin.cons_succ] using hgstep j
    · rintro ⟨f, h0, hlast, hstep⟩
      refine ⟨f 1, ?_, (ih (f 1)).mpr ⟨fun j ↦ f j.succ, rfl, ?_, fun j ↦ ?_⟩⟩
      · have h0' := hstep 0
        simpa [h0] using h0'
      · have hlast' : (Fin.last w.length).succ = Fin.last (a :: w).length := by
          ext; simp [Fin.last]
        dsimp only
        rw [hlast']
        exact hlast
      · simpa using hstep j.succ

/-- Description size of a `FinNFA α` over a finite alphabet `α`: state count plus total
transition-table out-degree. -/
def size [Fintype α] (M : FinNFA α) : ℕ :=
  M.stateCount + ∑ q : Fin M.stateCount, ∑ a : α, (M.step q a).card

/-- Definitional unfolding of `FinNFA.size`. -/
theorem size_def [Fintype α] (M : FinNFA α) :
    M.size = M.stateCount + ∑ q : Fin M.stateCount, ∑ a : α, (M.step q a).card := by rfl

/-- The number of states is bounded by `M.size`. -/
theorem stateCount_le_size [Fintype α] (M : FinNFA α) : M.stateCount ≤ M.size := by
  rw [size_def]
  exact Nat.le_add_right _ _

/-- Converts a `FinDFA α` into an equivalent `FinNFA α`. -/
@[expose, reducible]
def ofFinDFA (D : FinDFA α) : FinNFA α where
  stateCount := D.stateCount
  step q a := {D.step q a}
  start := {D.start}
  accept := Finset.univ.filter fun q ↦ D.accept q

/-- Definitional unfolding of `FinNFA.ofFinDFA`. -/
theorem ofFinDFA_def (D : FinDFA α) :
    ofFinDFA D =
      { stateCount := D.stateCount
        step := fun q a ↦ {D.step q a}
        start := {D.start}
        accept := Finset.univ.filter fun q ↦ D.accept q } := rfl

/-- State count of `FinNFA.ofFinDFA D` equals `D.stateCount`. -/
theorem ofFinDFA_stateCount (D : FinDFA α) : (ofFinDFA D).stateCount = D.stateCount := rfl

@[simp]
theorem ofFinDFA_step (D : FinDFA α) (q : Fin D.stateCount) (a : α) :
    (ofFinDFA D).step q a = {D.step q a} := rfl

@[simp]
theorem ofFinDFA_start (D : FinDFA α) : (ofFinDFA D).start = {D.start} := rfl

@[simp]
theorem ofFinDFA_accept (D : FinDFA α) :
    (ofFinDFA D).accept = Finset.univ.filter fun q ↦ D.accept q := rfl

private lemma evalFrom_ofFinDFA (D : FinDFA α) (q : Fin D.stateCount) (w : List α) :
    (ofFinDFA D).toNFA.evalFrom {q} w = {D.evalFrom q w} := by
  induction w generalizing q with
  | nil => rw [NFA.evalFrom_nil, FinDFA.evalFrom_nil]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, toNFA_step, ofFinDFA_step, Finset.coe_singleton,
      FinDFA.evalFrom_cons]
    exact ih (D.step q a)

@[simp]
theorem accepts_ofFinDFA (D : FinDFA α) : (ofFinDFA D).accepts = D.accepts := by
  ext w
  rw [accepts_def, NFA.mem_accepts, toNFA_start, ofFinDFA_start, Finset.coe_singleton,
    evalFrom_ofFinDFA, FinDFA.mem_accepts_iff, FinDFA.evalBool_def, FinDFA.eval_def]
  simp only [Set.mem_singleton_iff, toNFA_accept, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs, hsq⟩ ↦ hsq ▸ hs, fun h ↦ ⟨D.evalFrom D.start w, h, rfl⟩⟩

/-- Reverses and symbol-flips a `FinNFA (TwoWayLetter α)`, swapping `start` and `accept` and
inverting every transition `(q', x.flip) ↦ q` to `(q, x) ↦ q'`. -/
@[expose, reducible]
def inv (M : FinNFA (TwoWayLetter α)) : FinNFA (TwoWayLetter α) where
  stateCount := M.stateCount
  step q x := Finset.univ.filter fun q' ↦ q ∈ M.step q' x.flip
  start := M.accept
  accept := M.start

/-- Definitional unfolding of `FinNFA.inv`. -/
theorem inv_def (M : FinNFA (TwoWayLetter α)) :
    M.inv =
      { stateCount := M.stateCount
        step := fun q x ↦ Finset.univ.filter fun q' ↦ q ∈ M.step q' x.flip
        start := M.accept
        accept := M.start } := rfl

/-- State count of `M.inv` equals `M.stateCount`. -/
theorem inv_stateCount (M : FinNFA (TwoWayLetter α)) : M.inv.stateCount = M.stateCount := rfl

@[simp]
theorem inv_start (M : FinNFA (TwoWayLetter α)) : M.inv.start = M.accept := rfl

@[simp]
theorem inv_accept (M : FinNFA (TwoWayLetter α)) : M.inv.accept = M.start := rfl

@[simp]
theorem inv_step (M : FinNFA (TwoWayLetter α)) (q : Fin M.stateCount)
    (x : TwoWayLetter α) :
    M.inv.step q x = Finset.univ.filter fun q' ↦ q ∈ M.step q' x.flip := rfl

/-- Characterization of transition membership in `M.inv`. -/
theorem mem_inv_step_iff (M : FinNFA (TwoWayLetter α)) (q q' : Fin M.stateCount)
    (x : TwoWayLetter α) :
    q' ∈ M.inv.step q x ↔ q ∈ M.step q' x.flip := by
  simp

@[simp]
theorem inv_inv (M : FinNFA (TwoWayLetter α)) : M.inv.inv = M := by
  cases M with
  | mk n step s a =>
    simp [inv_def]

@[simp]
theorem mem_sublanguage_inv_iff (M : FinNFA (TwoWayLetter α)) (q q' : Fin M.stateCount)
    (w : List (TwoWayLetter α)) :
    w ∈ M.inv.sublanguage q q' ↔ Language.invWord w ∈ M.sublanguage q' q := by
  induction w generalizing q with
  | nil =>
    rw [Language.invWord_nil, nil_mem_sublanguage_iff, nil_mem_sublanguage_iff, eq_comm]
  | cons x w ih =>
    rw [cons_mem_sublanguage_iff, Language.invWord_cons, append_mem_sublanguage_iff]
    constructor
    · rintro ⟨r, hr, hw⟩
      rw [mem_inv_step_iff] at hr
      exact ⟨r, (ih r).mp hw, (singleton_mem_sublanguage_iff M r q x.flip).mpr hr⟩
    · rintro ⟨r, hw, hr⟩
      rw [singleton_mem_sublanguage_iff] at hr
      exact ⟨r, (mem_inv_step_iff M q r x).mpr hr, (ih r).mpr hw⟩

@[simp]
theorem accepts_inv (M : FinNFA (TwoWayLetter α)) : M.inv.accepts = M.accepts.inv := by
  ext w
  rw [Language.mem_inv_iff, mem_accepts_iff_exists_sublanguage, mem_accepts_iff_exists_sublanguage]
  constructor
  · rintro ⟨q, hq, q', hq', hw⟩
    exact ⟨q', hq', q, hq, (mem_sublanguage_inv_iff M q q' w).mp hw⟩
  · rintro ⟨q', hq', q, hq, hw⟩
    exact ⟨q, hq, q', hq', (mem_sublanguage_inv_iff M q q' w).mpr hw⟩

/-- Predicate asserting that `M : FinNFA (TwoWayLetter α)` has no backward transitions. -/
def IsOneWay (M : FinNFA (TwoWayLetter α)) : Prop :=
  ∀ q a, M.step q (.bwd a) = ∅

/-- Definitional unfolding of `FinNFA.IsOneWay`. -/
theorem isOneWay_def (M : FinNFA (TwoWayLetter α)) :
    M.IsOneWay = ∀ q a, M.step q (.bwd a) = ∅ := by rfl

@[simp]
theorem isOneWay_iff (M : FinNFA (TwoWayLetter α)) :
    M.IsOneWay ↔ ∀ q a, M.step q (.bwd a) = ∅ := by rfl

/-- Every point-to-point sublanguage of a one-way `FinNFA` is one-way. -/
theorem sublanguage_isOneWay {M : FinNFA (TwoWayLetter α)} (hM : M.IsOneWay)
    (q q' : Fin M.stateCount) : (M.sublanguage q q').IsOneWay := by
  intro w hw x hx
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hx
  obtain ⟨q₁, -, hxv⟩ := sublanguage_split_path M hw
  obtain ⟨q₂, hxstep, -⟩ := sublanguage_split_path M (by simpa [List.cons_append] using hxv :
    ([x] ++ v) ∈ M.sublanguage q₁ q')
  rw [singleton_mem_sublanguage_iff] at hxstep
  cases x with
  | fwd a => exact ⟨a, rfl⟩
  | bwd a =>
    rw [hM q₁ a] at hxstep
    simp at hxstep

/-- The language accepted by a one-way `FinNFA` is one-way. -/
theorem accepts_isOneWay {M : FinNFA (TwoWayLetter α)} (hM : M.IsOneWay) :
    M.accepts.IsOneWay := by
  intro w hw
  obtain ⟨q, -, q', -, hsub⟩ := (mem_accepts_iff_exists_sublanguage M w).mp hw
  exact sublanguage_isOneWay hM q q' w hsub

end FinNFA

namespace Language

/-- Every regular language `L : Language α` is recognized by some concrete `FinNFA α`. -/
theorem IsRegular.exists_finNFA {α : Type u}
    {L : Language α} (hL : L.IsRegular) : ∃ M : FinNFA α, M.accepts = L := by
  classical
  obtain ⟨σ, _, D, rfl⟩ := hL
  let e := Fintype.equivFin σ
  let Dfin : FinDFA α :=
    { stateCount := Fintype.card σ
      step := fun q a ↦ e (D.step (e.symm q) a)
      start := e D.start
      accept := fun q ↦ decide (e.symm q ∈ D.accept) }
  have hD : Dfin.accepts = D.accepts := by
    have heval : ∀ (q : Fin (Fintype.card σ)) (w : List α),
        Dfin.evalFrom q w = e (D.evalFrom (e.symm q) w) := by
      intro q w
      induction w generalizing q with
      | nil => simp [FinDFA.evalFrom_nil]
      | cons a w ih =>
        rw [FinDFA.evalFrom_cons, DFA.evalFrom_cons]
        have hstep : Dfin.step q a = e (D.step (e.symm q) a) := rfl
        rw [hstep, ih, Equiv.symm_apply_apply]
    ext w
    rw [FinDFA.mem_accepts_iff, FinDFA.evalBool_def, FinDFA.eval_def, DFA.mem_accepts, DFA.eval]
    have hD_eval : Dfin.evalFrom Dfin.start w = e (D.evalFrom D.start w) := by
      simpa [Dfin] using heval Dfin.start w
    rw [hD_eval]
    change decide (e.symm (e (D.evalFrom D.start w)) ∈ D.accept) = true ↔
      D.evalFrom D.start w ∈ D.accept
    rw [Equiv.symm_apply_apply, decide_eq_true_eq]
  refine ⟨FinNFA.ofFinDFA Dfin, ?_⟩
  rw [FinNFA.accepts_ofFinDFA, hD]

end Language

end FiniteNFA

section SimpleRegularExpressionsAndClosure

/-- Simple regular expressions: finite alternations `alt as` of single letters or single-letter
Kleene stars `star a`. -/
inductive SimpleRegularExpression (α : Type u) : Type u
  | alt (as : List α)
  | star (a : α)
  deriving DecidableEq, Repr

namespace SimpleRegularExpression

variable {α : Type u}

/-- Translates a `SimpleRegularExpression α` into a standard `RegularExpression α`. -/
def toRegularExpression : SimpleRegularExpression α → RegularExpression α
  | alt as => as.foldr (fun a acc ↦ RegularExpression.char a + acc) 0
  | star a => (RegularExpression.char a).star

/-- Definitional unfolding of `SimpleRegularExpression.toRegularExpression`. -/
theorem toRegularExpression_def (r : SimpleRegularExpression α) :
    r.toRegularExpression =
      match r with
      | alt as => as.foldr (fun a acc ↦ RegularExpression.char a + acc) 0
      | star a => (RegularExpression.char a).star := by
  cases r <;> rfl

@[simp]
theorem toRegularExpression_alt (as : List α) :
    (alt as).toRegularExpression =
      as.foldr (fun a acc ↦ RegularExpression.char a + acc) 0 := by rfl

@[simp]
theorem toRegularExpression_star (a : α) :
    (star a).toRegularExpression = (RegularExpression.char a).star := by rfl

/-- The formal language matched by a `SimpleRegularExpression α`. -/
def matches' (r : SimpleRegularExpression α) : Language α :=
  r.toRegularExpression.matches'

/-- Definitional unfolding of `SimpleRegularExpression.matches'`. -/
theorem matches'_def (r : SimpleRegularExpression α) :
    r.matches' = r.toRegularExpression.matches' := by rfl

private lemma mem_matches'_foldr_char_add (as : List α) (w : List α) :
    w ∈ (as.foldr (fun a acc ↦ RegularExpression.char a + acc) 0).matches' ↔
      ∃ a ∈ as, w = [a] := by
  induction as with
  | nil => simp [RegularExpression.matches'_zero]
  | cons a as ih =>
    rw [List.foldr_cons, RegularExpression.matches'_add, Language.mem_add,
      RegularExpression.matches'_char, ih]
    have hmem : w ∈ ({[a]} : Language α) ↔ w = [a] := Iff.rfl
    rw [hmem]
    simp

@[simp]
theorem matches'_alt (as : List α) : (alt as).matches' = {w | ∃ a ∈ as, w = [a]} := by
  ext w
  rw [matches'_def, toRegularExpression_alt, mem_matches'_foldr_char_add]
  exact Iff.rfl

/-- Membership characterization for `(SimpleRegularExpression.alt as).matches'`. -/
theorem mem_matches'_alt_iff (as : List α) (w : List α) :
    w ∈ (alt as).matches' ↔ ∃ a ∈ as, w = [a] := by
  rw [matches'_alt]
  exact Iff.rfl

@[simp]
theorem matches'_star (a : α) : (star a).matches' = ({[a]} : Language α)∗ := by
  rw [matches'_def, toRegularExpression_star, RegularExpression.matches'_star,
    RegularExpression.matches'_char]

/-- Membership characterization for `(SimpleRegularExpression.star a).matches'` as powers of `[a]`.
-/
theorem mem_matches'_star_iff (a : α) (w : List α) :
    w ∈ (star a).matches' ↔ ∃ k : ℕ, w = List.replicate k a := by
  rw [matches'_star, Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.length, ?_⟩
    induction S with
    | nil => rfl
    | cons y S ih =>
      have hy : y = [a] := hS y List.mem_cons_self
      rw [List.flatten_cons, hy, ih fun z hz ↦ hS z (List.mem_cons_of_mem y hz)]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [a], ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ← ih]
      rfl

/-- Every `SimpleRegularExpression` recognizes a regular language. -/
theorem isRegular_matches' (r : SimpleRegularExpression α) : r.matches'.IsRegular := by
  rw [matches'_def]
  exact r.toRegularExpression.matches'_isRegular

/-- Predicate asserting that `L : Language α` is matched by a `SimpleRegularExpression α`. -/
def IsSRE (L : Language α) : Prop :=
  (∃ as : List α, L = (alt as).matches') ∨ (∃ a : α, L = (star a).matches')

/-- Definitional unfolding of `SimpleRegularExpression.IsSRE`. -/
theorem isSRE_def (L : Language α) :
    IsSRE L =
      ((∃ as : List α, L = (alt as).matches') ∨ (∃ a : α, L = (star a).matches')) := by rfl

@[simp]
theorem isSRE_iff (L : Language α) :
    IsSRE L ↔ (∃ as : List α, L = (alt as).matches') ∨ (∃ a : α, L = (star a).matches') := by
  rfl

/-- `SimpleRegularExpression.IsSRE L` holds iff `L = r.matches'` for some
`r : SimpleRegularExpression α`. -/
theorem isSRE_iff_exists (L : Language α) :
    IsSRE L ↔ ∃ r : SimpleRegularExpression α, L = r.matches' := by
  rw [isSRE_iff]
  constructor
  · rintro (⟨as, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨alt as, rfl⟩
    · exact ⟨star a, rfl⟩
  · rintro ⟨r, rfl⟩
    cases r with
    | alt as => exact Or.inl ⟨as, rfl⟩
    | star a => exact Or.inr ⟨a, rfl⟩

/-- Every language matched by a `SimpleRegularExpression` is regular. -/
theorem IsSRE.isRegular {L : Language α} (hL : IsSRE L) : L.IsRegular := by
  obtain ⟨r, rfl⟩ := (isSRE_iff_exists L).mp hL
  exact r.isRegular_matches'

end SimpleRegularExpression

namespace Language

variable {α : Type u}

/-- Predicate asserting that `L : Language (TwoWayLetter α)` is a forward simple regular language,
either an alternation of forward letters or the Kleene star of a single forward letter. -/
def IsSRE (L : Language (TwoWayLetter α)) : Prop :=
  (∃ as : List α, L = (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches') ∨
    (∃ a : α, L = (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches')

/-- Definitional unfolding of `Language.IsSRE`. -/
theorem isSRE_def (L : Language (TwoWayLetter α)) :
    L.IsSRE =
      ((∃ as : List α, L = (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches') ∨
        (∃ a : α, L = (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches')) := by rfl

@[simp]
theorem isSRE_iff (L : Language (TwoWayLetter α)) :
    L.IsSRE ↔
      (∃ as : List α, L = (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches') ∨
        (∃ a : α, L = (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches') := by rfl

/-- Every `Language.IsSRE` language is a `SimpleRegularExpression.IsSRE` over `TwoWayLetter α`. -/
theorem IsSRE.toSimpleRegularExpression {L : Language (TwoWayLetter α)} (hL : L.IsSRE) :
    SimpleRegularExpression.IsSRE L := by
  rcases (isSRE_iff L).mp hL with ⟨as, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨as.map TwoWayLetter.fwd, rfl⟩
  · exact Or.inr ⟨TwoWayLetter.fwd a, rfl⟩

/-- Every `Language.IsSRE` language is regular. -/
theorem IsSRE.isRegular {L : Language (TwoWayLetter α)} (hL : L.IsSRE) : L.IsRegular :=
  hL.toSimpleRegularExpression.isRegular

/-- Every `Language.IsSRE` language is one-way (`Language.IsOneWay`). -/
theorem IsSRE.isOneWay {L : Language (TwoWayLetter α)} (hL : L.IsSRE) : L.IsOneWay := by
  rcases (isSRE_iff L).mp hL with ⟨as, rfl⟩ | ⟨a, rfl⟩
  · intro w hw x hx
    rw [SimpleRegularExpression.mem_matches'_alt_iff] at hw
    rcases hw with ⟨y, hy, rfl⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨a, _, rfl⟩
    simp only [List.mem_singleton] at hx
    exact ⟨a, hx⟩
  · intro w hw x hx
    rw [SimpleRegularExpression.mem_matches'_star_iff] at hw
    rcases hw with ⟨k, rfl⟩
    exact ⟨a, List.eq_of_mem_replicate hx⟩

/-- Closure of a language class `𝒞 : Set (Language (TwoWayLetter α))` under point-to-point
sublanguages of recognizing `FinNFA`s together with forward singletons for symbols occurring in
words of `𝒞`. -/
def IsClosedUnderSublanguages (𝒞 : Set (Language (TwoWayLetter α))) : Prop :=
  (∀ a : α, ∀ L ∈ 𝒞, ∀ w ∈ L,
    (TwoWayLetter.fwd a ∈ w ∨ TwoWayLetter.bwd a ∈ w) → {[TwoWayLetter.fwd a]} ∈ 𝒞) ∧
  (∀ L ∈ 𝒞, ∃ M : FinNFA (TwoWayLetter α), M.accepts = L ∧
    ∀ q q' : Fin M.stateCount,
      M.sublanguage q q' ≠ 0 → M.sublanguage q q' ≠ 1 → M.sublanguage q q' ∈ 𝒞)

/-- Definitional unfolding of `Language.IsClosedUnderSublanguages`. -/
theorem isClosedUnderSublanguages_def (𝒞 : Set (Language (TwoWayLetter α))) :
    IsClosedUnderSublanguages 𝒞 =
      ((∀ a : α, ∀ L ∈ 𝒞, ∀ w ∈ L,
        (TwoWayLetter.fwd a ∈ w ∨ TwoWayLetter.bwd a ∈ w) → {[TwoWayLetter.fwd a]} ∈ 𝒞) ∧
      (∀ L ∈ 𝒞, ∃ M : FinNFA (TwoWayLetter α), M.accepts = L ∧
        ∀ q q' : Fin M.stateCount,
          M.sublanguage q q' ≠ 0 → M.sublanguage q q' ≠ 1 → M.sublanguage q q' ∈ 𝒞)) := by rfl

@[simp]
theorem isClosedUnderSublanguages_iff (𝒞 : Set (Language (TwoWayLetter α))) :
    IsClosedUnderSublanguages 𝒞 ↔
      (∀ a : α, ∀ L ∈ 𝒞, ∀ w ∈ L,
        (TwoWayLetter.fwd a ∈ w ∨ TwoWayLetter.bwd a ∈ w) → {[TwoWayLetter.fwd a]} ∈ 𝒞) ∧
      (∀ L ∈ 𝒞, ∃ M : FinNFA (TwoWayLetter α), M.accepts = L ∧
        ∀ q q' : Fin M.stateCount,
          M.sublanguage q q' ≠ 0 → M.sublanguage q q' ≠ 1 → M.sublanguage q q' ∈ 𝒞) := by rfl

/-- Closure of a language class `𝒞 : Set (Language α)` under language concatenation. -/
def IsClosedUnderConcat (𝒞 : Set (Language α)) : Prop :=
  ∀ K ∈ 𝒞, ∀ L ∈ 𝒞, K * L ∈ 𝒞

/-- Definitional unfolding of `Language.IsClosedUnderConcat`. -/
theorem isClosedUnderConcat_def (𝒞 : Set (Language α)) :
    IsClosedUnderConcat 𝒞 = ∀ K ∈ 𝒞, ∀ L ∈ 𝒞, K * L ∈ 𝒞 := by rfl

@[simp]
theorem isClosedUnderConcat_iff (𝒞 : Set (Language α)) :
    IsClosedUnderConcat 𝒞 ↔ ∀ K ∈ 𝒞, ∀ L ∈ 𝒞, K * L ∈ 𝒞 := by rfl

/-- Closure of a language class `𝒞 : Set (Language (TwoWayLetter α))` under language inversion
`Language.inv`. -/
def IsClosedUnderInv (𝒞 : Set (Language (TwoWayLetter α))) : Prop :=
  ∀ L ∈ 𝒞, L.inv ∈ 𝒞

/-- Definitional unfolding of `Language.IsClosedUnderInv`. -/
theorem isClosedUnderInv_def (𝒞 : Set (Language (TwoWayLetter α))) :
    IsClosedUnderInv 𝒞 = ∀ L ∈ 𝒞, L.inv ∈ 𝒞 := by rfl

@[simp]
theorem isClosedUnderInv_iff (𝒞 : Set (Language (TwoWayLetter α))) :
    IsClosedUnderInv 𝒞 ↔ ∀ L ∈ 𝒞, L.inv ∈ 𝒞 := by rfl

private lemma fin2_eq_zero_or_one (q : Fin 2) : q = 0 ∨ q = 1 := by
  revert q; decide

private lemma fin2_add_one_ne (q : Fin 2) : q + 1 ≠ q := by
  revert q; decide

private lemma fin2_add_one_eq_of_ne {q q' : Fin 2} (h : q ≠ q') : q + 1 = q' := by
  revert q q' h; decide

private lemma fin2_eq_of_add_one_ne {q q' : Fin 2} (h : q + 1 ≠ q') : q = q' := by
  revert q q' h; decide

private lemma fin2_ne_of_add_one_eq {q q' : Fin 2} (h : q + 1 = q') : q ≠ q' := by
  revert q q' h; decide

private abbrev emptyFinNFA (α : Type u) : FinNFA (TwoWayLetter α) where
  stateCount := 0
  step q := q.elim0
  start := ∅
  accept := ∅

private lemma accepts_emptyFinNFA (α : Type u) : (emptyFinNFA α).accepts = 0 := by
  ext w
  rw [FinNFA.mem_accepts_iff_exists_sublanguage]
  simp only [Language.notMem_zero, iff_false, not_exists, not_and]
  exact fun q ↦ q.elim0

private noncomputable abbrev altFwdFinNFA {α : Type u} (as : List α) :
    FinNFA (TwoWayLetter α) where
  stateCount := 2
  step q x :=
    @ite _ (q = 0 ∧ x ∈ as.map TwoWayLetter.fwd) (Classical.propDecidable _) {1} ∅
  start := {0}
  accept := {1}

private lemma mem_step_altFwdFinNFA {α : Type u} (as : List α) (q r : Fin 2)
    (x : TwoWayLetter α) :
    r ∈ (altFwdFinNFA as).step q x ↔ q = 0 ∧ r = 1 ∧ x ∈ as.map TwoWayLetter.fwd := by
  classical
  change r ∈ (@ite _ (q = 0 ∧ x ∈ as.map TwoWayLetter.fwd)
    (Classical.propDecidable _) {1} ∅ : Finset (Fin 2)) ↔ _
  split_ifs with h
  · simp [h]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    exact fun hq _ hx ↦ h ⟨hq, hx⟩

private lemma mem_sublanguage_altFwdFinNFA {α : Type u} (as : List α) (q q' : Fin 2)
    (w : List (TwoWayLetter α)) :
    w ∈ (altFwdFinNFA as).sublanguage q q' ↔
      (w = [] ∧ q = q') ∨ (q = 0 ∧ q' = 1 ∧ ∃ y ∈ as.map TwoWayLetter.fwd, w = [y]) := by
  cases w with
  | nil => rw [FinNFA.nil_mem_sublanguage_iff]; simp
  | cons x w =>
    cases w with
    | nil => rw [FinNFA.singleton_mem_sublanguage_iff, mem_step_altFwdFinNFA]; simp [eq_comm]
    | cons y w =>
      simp only [FinNFA.cons_mem_sublanguage_iff, List.cons.injEq, reduceCtorEq, false_and,
        and_false, exists_false, or_self, iff_false, not_exists, not_and]
      intro r hr s hs _
      rw [mem_step_altFwdFinNFA] at hr hs
      rcases hr with ⟨-, rfl, -⟩
      exact Fin.zero_ne_one hs.1.symm

private lemma sublanguage_altFwdFinNFA_01 {α : Type u} (as : List α) :
    (altFwdFinNFA as).sublanguage 0 1 =
      (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches' := by
  ext w; rw [mem_sublanguage_altFwdFinNFA, SimpleRegularExpression.mem_matches'_alt_iff]; simp

private lemma accepts_altFwdFinNFA {α : Type u} (as : List α) :
    (altFwdFinNFA as).accepts =
      (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches' := by
  ext w
  rw [FinNFA.mem_accepts_iff_exists_sublanguage]
  simp only [Finset.mem_singleton, exists_eq_left]
  rw [sublanguage_altFwdFinNFA_01]

private lemma altFwdFinNFA_sublanguage_eq {α : Type u} (as : List α) (q q' : Fin 2)
    (h0 : (altFwdFinNFA as).sublanguage q q' ≠ 0)
    (h1 : (altFwdFinNFA as).sublanguage q q' ≠ 1) :
    (altFwdFinNFA as).sublanguage q q' =
      (SimpleRegularExpression.alt (as.map TwoWayLetter.fwd)).matches' := by
  obtain rfl | rfl := fin2_eq_zero_or_one q <;> obtain rfl | rfl := fin2_eq_zero_or_one q'
  · exact False.elim (h1 (by ext w; rw [mem_sublanguage_altFwdFinNFA, Language.mem_one]; simp))
  · exact sublanguage_altFwdFinNFA_01 as
  · exact False.elim (h0 (by ext w; rw [mem_sublanguage_altFwdFinNFA]; simp))
  · exact False.elim (h1 (by ext w; rw [mem_sublanguage_altFwdFinNFA, Language.mem_one]; simp))

private noncomputable abbrev starFwdFinNFA {α : Type u} (a : α) : FinNFA (TwoWayLetter α) where
  stateCount := 1
  step _ x := @ite _ (x = TwoWayLetter.fwd a) (Classical.propDecidable _) {0} ∅
  start := {0}
  accept := {0}

private lemma mem_sublanguage_starFwdFinNFA {α : Type u} (a : α) (w : List (TwoWayLetter α)) :
    w ∈ (starFwdFinNFA a).sublanguage 0 0 ↔
      w ∈ (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches' := by
  classical
  rw [SimpleRegularExpression.mem_matches'_star_iff]
  have hlen : ∀ u, u ∈ (starFwdFinNFA a).sublanguage 0 0 ↔
      ∀ x ∈ u, x = TwoWayLetter.fwd a := by
    intro u
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [FinNFA.cons_mem_sublanguage_iff]
      constructor
      · rintro ⟨r, hr, hu⟩
        have hr0 : r = 0 := Subsingleton.elim r 0
        subst hr0
        change (0 : Fin 1) ∈ @ite _ (x = TwoWayLetter.fwd a)
          (Classical.propDecidable _) {0} ∅ at hr
        have hx : x = TwoWayLetter.fwd a := by by_contra hne; simp [hne] at hr
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyu
        · exact hx
        · exact (ih.mp hu) y hyu
      · intro h
        have hx : x = TwoWayLetter.fwd a := h x List.mem_cons_self
        refine ⟨0, ?_, ih.mpr fun y hy ↦ h y (List.mem_cons_of_mem x hy)⟩
        change (0 : Fin 1) ∈ @ite _ (x = TwoWayLetter.fwd a) (Classical.propDecidable _) {0} ∅
        simp [hx]
  rw [hlen w]
  constructor
  · intro h; exact ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, h⟩⟩
  · rintro ⟨k, rfl⟩ x hx; exact List.eq_of_mem_replicate hx

private lemma accepts_starFwdFinNFA {α : Type u} (a : α) :
    (starFwdFinNFA a).accepts = (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches' := by
  ext w
  rw [FinNFA.mem_accepts_iff_exists_sublanguage]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact mem_sublanguage_starFwdFinNFA a w

private lemma matches'_alt_singleton_fwd {α : Type u} (a : α) :
    (SimpleRegularExpression.alt ([a].map TwoWayLetter.fwd)).matches' =
      {[TwoWayLetter.fwd a]} := by
  ext u
  rw [SimpleRegularExpression.mem_matches'_alt_iff]
  change (∃ x ∈ [a].map TwoWayLetter.fwd, u = [x]) ↔
    u ∈ ({[TwoWayLetter.fwd a]} : Language (TwoWayLetter α))
  simp only [List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left]
  rfl

/-- The class `{L : Language (TwoWayLetter α) | L.IsSRE}` of forward simple regular languages is
closed under sublanguages (`Language.IsClosedUnderSublanguages`). -/
theorem sre_isClosedUnderSublanguages :
    IsClosedUnderSublanguages {L : Language (TwoWayLetter α) | L.IsSRE} := by
  rw [isClosedUnderSublanguages_iff]
  constructor
  · intro a _ _ _ _ _
    exact Or.inl ⟨[a], (matches'_alt_singleton_fwd a).symm⟩
  · rintro L hL
    rcases (isSRE_iff L).mp hL with ⟨as, rfl⟩ | ⟨a, rfl⟩
    · cases as with
      | nil =>
        refine ⟨emptyFinNFA α, ?_, fun q ↦ q.elim0⟩
        rw [accepts_emptyFinNFA]
        ext w; rw [SimpleRegularExpression.mem_matches'_alt_iff]; simp
      | cons a as =>
        refine ⟨altFwdFinNFA (a :: as), accepts_altFwdFinNFA (a :: as), fun q q' h0 h1 ↦ ?_⟩
        rw [altFwdFinNFA_sublanguage_eq (a :: as) q q' h0 h1]
        exact Or.inl ⟨a :: as, rfl⟩
    · refine ⟨starFwdFinNFA a, accepts_starFwdFinNFA a, fun q q' _ _ ↦ ?_⟩
      obtain rfl : q = 0 := Subsingleton.elim q 0
      obtain rfl : q' = 0 := Subsingleton.elim q' 0
      have hsub : (starFwdFinNFA a).sublanguage 0 0 =
          (SimpleRegularExpression.star (TwoWayLetter.fwd a)).matches' := by
        ext w; exact mem_sublanguage_starFwdFinNFA a w
      rw [hsub]
      exact Or.inr ⟨a, rfl⟩

/-- Language of even-length words over forward letter `TwoWayLetter.fwd a`. -/
def evenLengthLang (a : α) : Language (TwoWayLetter α) :=
  {w | ∃ k : ℕ, w = List.replicate (2 * k) (.fwd a)}

/-- Definitional unfolding of `Language.evenLengthLang`. -/
theorem evenLengthLang_def (a : α) :
    evenLengthLang a = {w | ∃ k : ℕ, w = List.replicate (2 * k) (.fwd a)} := by rfl

@[simp]
theorem mem_evenLengthLang_iff (a : α) (w : List (TwoWayLetter α)) :
    w ∈ evenLengthLang a ↔ ∃ k : ℕ, w = List.replicate (2 * k) (.fwd a) := by rfl

/-- Language of odd-length words over forward letter `TwoWayLetter.fwd a`. -/
def oddLengthLang (a : α) : Language (TwoWayLetter α) :=
  {w | ∃ k : ℕ, w = List.replicate (2 * k + 1) (.fwd a)}

/-- Definitional unfolding of `Language.oddLengthLang`. -/
theorem oddLengthLang_def (a : α) :
    oddLengthLang a = {w | ∃ k : ℕ, w = List.replicate (2 * k + 1) (.fwd a)} := by rfl

@[simp]
theorem mem_oddLengthLang_iff (a : α) (w : List (TwoWayLetter α)) :
    w ∈ oddLengthLang a ↔ ∃ k : ℕ, w = List.replicate (2 * k + 1) (.fwd a) := by rfl

/-- Negative witness: the singleton language family `{Language.evenLengthLang ()}` over `Unit` is
not closed under sublanguages. -/
theorem not_isClosedUnderSublanguages_singleton_evenLength :
    ¬ IsClosedUnderSublanguages ({evenLengthLang (α := Unit) ()} : Set _) := by
  intro h
  have h1 := (isClosedUnderSublanguages_iff ({evenLengthLang (α := Unit) ()} : Set _)).mp h
  have hmem_w : [TwoWayLetter.fwd (), TwoWayLetter.fwd ()] ∈ evenLengthLang (α := Unit) () :=
    (mem_evenLengthLang_iff () _).mpr ⟨1, rfl⟩
  have hsing : ({[TwoWayLetter.fwd ()]} : Language (TwoWayLetter Unit)) ∈
      ({evenLengthLang (α := Unit) ()} : Set _) :=
    h1.1 () (evenLengthLang ()) (Set.mem_singleton _) _ hmem_w (Or.inl List.mem_cons_self)
  rw [Set.mem_singleton_iff] at hsing
  have hnil_even : ([] : List (TwoWayLetter Unit)) ∈ evenLengthLang () :=
    (mem_evenLengthLang_iff () []).mpr ⟨0, rfl⟩
  rw [← hsing] at hnil_even
  have hnil_sing : ([] : List (TwoWayLetter Unit)) = [TwoWayLetter.fwd ()] := hnil_even
  cases hnil_sing

private noncomputable abbrev parityFinNFA (acc : Finset (Fin 2)) :
    FinNFA (TwoWayLetter Unit) where
  stateCount := 2
  step q x := @ite _ (x = TwoWayLetter.fwd ()) (Classical.propDecidable _) {q + 1} ∅
  start := {0}
  accept := acc

private lemma mem_step_parityFinNFA (acc : Finset (Fin 2)) (q r : Fin 2)
    (x : TwoWayLetter Unit) :
    r ∈ (parityFinNFA acc).step q x ↔ x = TwoWayLetter.fwd () ∧ r = q + 1 := by
  classical
  change r ∈ (@ite _ (x = TwoWayLetter.fwd ()) (Classical.propDecidable _)
    {q + 1} ∅ : Finset (Fin 2)) ↔ _
  split_ifs with hx <;> simp [hx]

private lemma mem_sublanguage_parityFinNFA (acc : Finset (Fin 2)) (q q' : Fin 2)
    (w : List (TwoWayLetter Unit)) :
    w ∈ (parityFinNFA acc).sublanguage q q' ↔
      (∀ x ∈ w, x = TwoWayLetter.fwd ()) ∧
        ((q = q' ∧ Even w.length) ∨ (q ≠ q' ∧ Odd w.length)) := by
  induction w generalizing q with
  | nil => rw [FinNFA.nil_mem_sublanguage_iff]; simp
  | cons x w ih =>
    rw [FinNFA.cons_mem_sublanguage_iff]
    constructor
    · rintro ⟨r, hr, hw⟩
      rw [mem_step_parityFinNFA] at hr
      rcases hr with ⟨rfl, rfl⟩
      obtain ⟨hw_all, hpar⟩ := (ih (q + 1)).mp hw
      refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim id (hw_all y), ?_⟩
      rcases hpar with ⟨hq, hev⟩ | ⟨hq, hod⟩
      · right; exact ⟨fin2_ne_of_add_one_eq hq,
          by simpa [List.length_cons, Nat.odd_add_one] using hev⟩
      · left; exact ⟨fin2_eq_of_add_one_ne hq,
          by simpa [List.length_cons, Nat.even_add_one] using hod⟩
    · rintro ⟨hx_all, hpar⟩
      have hx : x = TwoWayLetter.fwd () := hx_all x List.mem_cons_self
      subst hx
      refine ⟨q + 1, (mem_step_parityFinNFA acc q (q + 1) _).mpr ⟨rfl, rfl⟩,
        (ih (q + 1)).mpr ⟨fun y hy ↦ hx_all y (List.mem_cons_of_mem _ hy), ?_⟩⟩
      rcases hpar with ⟨rfl, hev⟩ | ⟨hq, hod⟩
      · right; exact ⟨fin2_add_one_ne q,
          by simpa [List.length_cons, Nat.even_add_one] using hev⟩
      · left; exact ⟨fin2_add_one_eq_of_ne hq,
          by simpa [List.length_cons, Nat.odd_add_one] using hod⟩

private lemma sublanguage_parityFinNFA_eq (acc : Finset (Fin 2)) (q q' : Fin 2) :
    (parityFinNFA acc).sublanguage q q' =
      if q = q' then evenLengthLang () else oddLengthLang () := by
  ext w
  rw [mem_sublanguage_parityFinNFA]
  split_ifs with hq
  · rw [mem_evenLengthLang_iff]
    constructor
    · rintro ⟨hw_all, ⟨-, k, hk⟩ | ⟨hne, -⟩⟩
      · exact ⟨k, List.eq_replicate_iff.mpr ⟨by omega, hw_all⟩⟩
      · exact (hne hq).elim
    · rintro ⟨k, rfl⟩
      exact ⟨fun y hy ↦ List.eq_of_mem_replicate hy, Or.inl ⟨hq, ⟨k, by simp [two_mul]⟩⟩⟩
  · rw [mem_oddLengthLang_iff]
    constructor
    · rintro ⟨hw_all, ⟨heq, -⟩ | ⟨-, k, hk⟩⟩
      · exact (hq heq).elim
      · exact ⟨k, List.eq_replicate_iff.mpr ⟨by omega, hw_all⟩⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun y hy ↦ List.eq_of_mem_replicate hy, Or.inr ⟨hq, ⟨k, by simp⟩⟩⟩

/-- Positive closure witness: the three-element language family
`{ {[.fwd ()]}, oddLengthLang (), evenLengthLang () }` over `Unit` is closed under
sublanguages (`Language.IsClosedUnderSublanguages`). -/
theorem isClosedUnderSublanguages_parityWitness :
    IsClosedUnderSublanguages
      ({({[TwoWayLetter.fwd ()]} : Language (TwoWayLetter Unit)),
        oddLengthLang (), evenLengthLang ()} : Set _) := by
  rw [isClosedUnderSublanguages_iff]
  constructor
  · intro a _ _ _ _ _; cases a; exact Or.inl rfl
  · rintro L (rfl | rfl | rfl)
    · refine ⟨altFwdFinNFA [()], ?_, fun q q' h0 h1 ↦ ?_⟩
      · rw [accepts_altFwdFinNFA, matches'_alt_singleton_fwd]
      · rw [altFwdFinNFA_sublanguage_eq [()] q q' h0 h1, matches'_alt_singleton_fwd]
        exact Or.inl rfl
    · refine ⟨parityFinNFA {1}, ?_, fun q q' _ _ ↦ ?_⟩
      · ext w
        rw [FinNFA.mem_accepts_iff_exists_sublanguage]
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [sublanguage_parityFinNFA_eq, ite_eq_right (by decide)]
      · rw [sublanguage_parityFinNFA_eq]
        split_ifs <;> simp [Set.mem_insert_iff]
    · refine ⟨parityFinNFA {0}, ?_, fun q q' _ _ ↦ ?_⟩
      · ext w
        rw [FinNFA.mem_accepts_iff_exists_sublanguage]
        simp only [Finset.mem_singleton, exists_eq_left]
        rw [sublanguage_parityFinNFA_eq, ite_eq_left rfl]
      · rw [sublanguage_parityFinNFA_eq]
        split_ifs <;> simp [Set.mem_insert_iff]

end Language

end SimpleRegularExpressionsAndClosure
