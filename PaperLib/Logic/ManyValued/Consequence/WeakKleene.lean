module

public import Mathlib.Data.Fintype.Option

/-!
# Infectious One-Point Extensions and Bochvar–Kleene Three-Valued Algebra

In paraconsistent and nonsense-tolerant consequence theory (Bochvar 1938; Kleene 1952; Bonzio and
Pra Baldi 2024), an *infectious* (or *contaminating*) truth value $\omega$ represents semantic
nonsense or off-topic failure: any connective applied to $\omega$ yields $\omega$. Given any
underlying algebra of classical or intuitionistic truth values $H$, adjoining a single absorbing
element $\omega$ produces its infectious one-point extension, whose lifted operations inherit
commutativity, associativity, idempotence, involutivity, and De Morgan dualities while
systematically violating lattice absorption.

This module constructs the universe-polymorphic infectious one-point extension
`PaperLib.WithInfectious α`, its equivalence with `Option α`, generic unary and binary infectious
liftings (`PaperLib.WithInfectious.liftUnary`, `PaperLib.WithInfectious.liftBinary`) together with
their algebraic preservation laws, infectious Heyting connectives
(`PaperLib.WithInfectious.hAnd`, `PaperLib.WithInfectious.hOr`, `PaperLib.WithInfectious.hImp`,
`PaperLib.WithInfectious.hNeg`), and the three-valued Bochvar–Kleene Weak Kleene algebra
`PaperLib.WeakKleene := PaperLib.WithInfectious Bool` with full truth-table simplification lemmas,
algebraic identities, absorption failure, and bridge theorems to `PaperLib.WithInfectious Bool`.

## Main definitions

- `PaperLib.WithInfectious`: one-point infectious extension adjoining
  `PaperLib.WithInfectious.infectious` to embedded values `PaperLib.WithInfectious.val a`.
- `PaperLib.WithInfectious.equivOption`, `PaperLib.WithInfectious.instFintype`: canonical
  bijection `PaperLib.WithInfectious α ≃ Option α` and induced `Fintype` instance.
- `PaperLib.WithInfectious.liftUnary`, `PaperLib.WithInfectious.liftBinary`: canonical infectious
  liftings of unary and binary operations on `α`.
- `PaperLib.WithInfectious.hAnd`, `PaperLib.WithInfectious.hOr`,
  `PaperLib.WithInfectious.hImp`, `PaperLib.WithInfectious.hNeg`: infectious conjunction,
  disjunction, implication, and pseudo-complement negation on `PaperLib.WithInfectious H`.
- `PaperLib.WeakKleene`, `PaperLib.WeakKleene.zero`, `PaperLib.WeakKleene.one`,
  `PaperLib.WeakKleene.omega`: the Bochvar–Kleene three-valued algebra
  `PaperLib.WithInfectious Bool` and its three truth values.
- `PaperLib.WeakKleene.wkAnd`, `PaperLib.WeakKleene.wkOr`, `PaperLib.WeakKleene.wkNeg`,
  `PaperLib.WeakKleene.wkImp`: Weak Kleene conjunction, disjunction, negation, and material
  implication.

## Main results

- `PaperLib.WithInfectious.card_withInfectious`, `PaperLib.WeakKleene.card_weakKleene`:
  finite cardinality `Fintype.card α + 1` and `Fintype.card PaperLib.WeakKleene = 3`.
- `PaperLib.WithInfectious.liftBinary_comm`, `PaperLib.WithInfectious.liftBinary_assoc`,
  `PaperLib.WithInfectious.liftBinary_idem`, `PaperLib.WithInfectious.liftUnary_involutive`,
  `PaperLib.WithInfectious.liftBinary_deMorgan`,
  `PaperLib.WithInfectious.exists_not_absorption_liftBinary`: preservation of commutativity,
  associativity, idempotence, involutivity, and De Morgan duality, and universal absorption failure.
- `PaperLib.WithInfectious.hImp_bot_right`,
  `PaperLib.WithInfectious.hImp_bot_left_eq_top_or_infectious`,
  `PaperLib.WithInfectious.hNeg_hOr`, `PaperLib.WithInfectious.not_absorption_hAnd_hOr`:
  infectious Heyting identities over a `HeytingAlgebra` and absorption failure over a `Lattice`.
- `PaperLib.WeakKleene.not_absorption_weakKleene`,
  `PaperLib.WeakKleene.not_or_absorption_weakKleene`, `PaperLib.WeakKleene.hAnd_eq_wkAnd`,
  `PaperLib.WeakKleene.hOr_eq_wkOr`, `PaperLib.WeakKleene.hNeg_eq_wkNeg`,
  `PaperLib.WeakKleene.hImp_eq_wkImp`: complete truth tables, semilattice/De Morgan laws,
  absorption failure, and bridge theorems to `PaperLib.WithInfectious Bool`.

## References

- D. A. Bochvar, *On a three-valued logical calculus and its application to the analysis of the
  paradoxes of the classical extended functional calculus*, History and Philosophy of Logic (1981;
  original 1938), DOI: `10.1080/01445348108837023`.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, Amsterdam (1952).
- S. Bonzio and M. Pra Baldi, *On the Structure of Bochvar Algebras*, The Review of Symbolic Logic
  (2024), DOI: `10.1017/s175502032400008x`.
- R. Wójcicki, *Theory of Logical Calculi*, Kluwer Academic Publishers, Dordrecht (1988),
  DOI: `10.1007/978-94-015-6942-2`.
-/

public section

universe u

namespace PaperLib

/-- Infectious one-point extension of a truth-value carrier `α`, adjoining an absorbing
nonsense/infectious truth value `infectious` (`ω`) to embedded non-infectious values `val a`. -/
inductive WithInfectious (α : Type u) : Type u where
  /-- Embedded non-infectious truth value `a : α`. -/
  | val (a : α) : WithInfectious α
  /-- Absorbing infectious truth value `ω`. -/
  | infectious : WithInfectious α
  deriving DecidableEq

namespace WithInfectious

section Basic

variable {α : Type u}

/-- `WithInfectious α` is canonically inhabited by the infectious value `infectious`. -/
instance instInhabited : Inhabited (WithInfectious α) :=
  ⟨infectious⟩

/-- Every embedded value `val a` is distinct from `infectious`. -/
theorem val_ne_infectious (a : α) : val a ≠ infectious :=
  nofun

/-- The infectious value `infectious` is distinct from every embedded value `val a`. -/
theorem infectious_ne_val (a : α) : infectious ≠ val a :=
  nofun

/-- An element of `WithInfectious α` is non-infectious if and only if it is of the form `val a`. -/
theorem ne_infectious_iff_exists_val {x : WithInfectious α} :
    x ≠ infectious ↔ ∃ a : α, x = val a := by
  cases x <;> simp

/-- Whenever `α` is nonempty, `WithInfectious α` is nontrivial via an embedded value and
`infectious`. -/
@[expose]
instance instNontrivial [Nonempty α] : Nontrivial (WithInfectious α) :=
  let ⟨a⟩ := ‹Nonempty α›
  ⟨⟨val a, infectious, val_ne_infectious a⟩⟩

/-- The canonical embedding `val : α → WithInfectious α` is injective. -/
theorem val_injective : Function.Injective (val : α → WithInfectious α) :=
  fun _ _ h ↦ by injection h

/-- Two embedded values `val a` and `val b` are equal if and only if `a = b`. -/
@[grind =]
theorem val_inj {a b : α} : val a = val b ↔ a = b :=
  val_injective.eq_iff

end Basic

section OptionEquiv

/-- Canonical equivalence between `WithInfectious α` and `Option α`, mapping `val a` to `some a`
and `infectious` to `none`. -/
@[expose]
def equivOption (α : Type u) : WithInfectious α ≃ Option α where
  toFun
    | val a => some a
    | infectious => none
  invFun
    | some a => val a
    | none => infectious
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Explicit pattern-matching characterization of `equivOption`. -/
theorem equivOption_def (α : Type u) (x : WithInfectious α) :
    equivOption α x = match x with | val a => some a | infectious => none :=
  rfl

/-- `equivOption` sends `val a` to `some a`. -/
@[simp, grind =]
theorem equivOption_val {α : Type u} (a : α) : equivOption α (val a) = some a :=
  rfl

/-- `equivOption` sends `infectious` to `none`. -/
@[simp, grind =]
theorem equivOption_infectious {α : Type u} : equivOption α infectious = none :=
  rfl

/-- The inverse of `equivOption` sends `some a` to `val a`. -/
@[simp, grind =]
theorem equivOption_symm_some {α : Type u} (a : α) :
    (equivOption α).symm (some a) = val a :=
  rfl

/-- The inverse of `equivOption` sends `none` to `infectious`. -/
@[simp, grind =]
theorem equivOption_symm_none {α : Type u} :
    (equivOption α).symm none = infectious :=
  rfl

/-- When `α` is finite, `WithInfectious α` is finite via `equivOption`. -/
instance instFintype {α : Type u} [Fintype α] : Fintype (WithInfectious α) :=
  Fintype.ofEquiv (Option α) (equivOption α).symm

/-- Adjoining `infectious` increases finite cardinality by `1`. -/
@[simp]
theorem card_withInfectious {α : Type u} [Fintype α] :
    Fintype.card (WithInfectious α) = Fintype.card α + 1 := by
  rw [Fintype.card_congr (equivOption α), Fintype.card_option]

end OptionEquiv

section Lifting

variable {α : Type u}

/-- Lift a unary operation `f : α → α` infectiously to `WithInfectious α`, acting by `f` on
embedded values and fixing `infectious`. -/
@[expose]
def liftUnary (f : α → α) : WithInfectious α → WithInfectious α
  | val a => val (f a)
  | infectious => infectious

/-- Explicit pattern-matching characterization of `liftUnary`. -/
theorem liftUnary_def (f : α → α) (x : WithInfectious α) :
    liftUnary f x = match x with | val a => val (f a) | infectious => infectious :=
  rfl

/-- `liftUnary f` acts on `val a` as `val (f a)`. -/
@[simp, grind =]
theorem liftUnary_val (f : α → α) (a : α) : liftUnary f (val a) = val (f a) :=
  rfl

/-- `liftUnary f` fixes `infectious`. -/
@[simp, grind =]
theorem liftUnary_infectious (f : α → α) : liftUnary f infectious = infectious :=
  rfl

/-- `liftUnary f x` equals `infectious` if and only if `x = infectious`. -/
@[simp, grind =]
theorem liftUnary_eq_infectious_iff {f : α → α} {x : WithInfectious α} :
    liftUnary f x = infectious ↔ x = infectious := by
  cases x <;> simp

/-- `liftUnary f x` equals `val b` if and only if `x = val a` for some `a` with `f a = b`. -/
theorem liftUnary_eq_val_iff {f : α → α} {x : WithInfectious α} {b : α} :
    liftUnary f x = val b ↔ ∃ a : α, x = val a ∧ f a = b := by
  cases x <;> simp [eq_comm]

/-- Lifting the identity map on `α` yields the identity on `WithInfectious α`. -/
@[simp, grind =]
theorem liftUnary_id (x : WithInfectious α) : liftUnary id x = x := by
  cases x <;> rfl

/-- Infectious unary lifting respects function composition. -/
theorem liftUnary_comp (f₁ f₂ : α → α) (x : WithInfectious α) :
    liftUnary (f₁ ∘ f₂) x = liftUnary f₁ (liftUnary f₂ x) := by
  cases x <;> rfl

/-- Infectious unary lifting preserves involutivity. -/
theorem liftUnary_involutive {f : α → α} (hinv : Function.Involutive f) :
    Function.Involutive (liftUnary f)
  | val a => by simp [hinv a]
  | infectious => rfl

/-- Lift a binary operation `g : α → α → α` infectiously to `WithInfectious α`, acting by `g` on
pairs of embedded values and returning `infectious` whenever either argument is `infectious`. -/
@[expose]
def liftBinary (g : α → α → α) : WithInfectious α → WithInfectious α → WithInfectious α
  | val a, val b => val (g a b)
  | _, _ => infectious

/-- Explicit pattern-matching characterization of `liftBinary`. -/
theorem liftBinary_def (g : α → α → α) (x y : WithInfectious α) :
    liftBinary g x y = match x, y with | val a, val b => val (g a b) | _, _ => infectious :=
  rfl

/-- `liftBinary g` acts on `val a` and `val b` as `val (g a b)`. -/
@[simp, grind =]
theorem liftBinary_val (g : α → α → α) (a b : α) :
    liftBinary g (val a) (val b) = val (g a b) :=
  rfl

/-- `infectious` is a left absorbing element for `liftBinary g`. -/
@[simp, grind =]
theorem liftBinary_infectious_left (g : α → α → α) (y : WithInfectious α) :
    liftBinary g infectious y = infectious := by
  cases y <;> rfl

/-- `infectious` is a right absorbing element for `liftBinary g`. -/
@[simp, grind =]
theorem liftBinary_infectious_right (g : α → α → α) (x : WithInfectious α) :
    liftBinary g x infectious = infectious := by
  cases x <;> rfl

/-- `liftBinary g x y` equals `infectious` if and only if `x = infectious` or `y = infectious`. -/
@[simp, grind =]
theorem liftBinary_eq_infectious_iff {g : α → α → α} {x y : WithInfectious α} :
    liftBinary g x y = infectious ↔ x = infectious ∨ y = infectious := by
  cases x <;> cases y <;> simp

/-- `liftBinary g x y` equals `val c` if and only if `x = val a` and `y = val b` with
`g a b = c`. -/
theorem liftBinary_eq_val_iff {g : α → α → α} {x y : WithInfectious α} {c : α} :
    liftBinary g x y = val c ↔ ∃ a b : α, x = val a ∧ y = val b ∧ g a b = c := by
  cases x <;> cases y <;> simp [eq_comm]

/-- Infectious binary lifting preserves commutativity. -/
theorem liftBinary_comm {g : α → α → α} (hcomm : ∀ a b, g a b = g b a)
    (x y : WithInfectious α) :
    liftBinary g x y = liftBinary g y x := by
  cases x <;> cases y <;> simp [hcomm]

/-- `Std.Commutative` instance for `liftBinary g` when `g` is commutative. -/
@[expose]
instance instCommutativeLiftBinary (g : α → α → α) [Std.Commutative g] :
    Std.Commutative (liftBinary g) :=
  ⟨liftBinary_comm Std.Commutative.comm⟩

/-- Infectious binary lifting preserves associativity. -/
theorem liftBinary_assoc {g : α → α → α} (hassoc : ∀ a b c, g (g a b) c = g a (g b c))
    (x y z : WithInfectious α) :
    liftBinary g (liftBinary g x y) z = liftBinary g x (liftBinary g y z) := by
  cases x <;> cases y <;> cases z <;> simp [hassoc]

/-- `Std.Associative` instance for `liftBinary g` when `g` is associative. -/
@[expose]
instance instAssociativeLiftBinary (g : α → α → α) [Std.Associative g] :
    Std.Associative (liftBinary g) :=
  ⟨liftBinary_assoc Std.Associative.assoc⟩

/-- Infectious binary lifting preserves idempotence. -/
theorem liftBinary_idem {g : α → α → α} (hidem : ∀ a, g a a = a) (x : WithInfectious α) :
    liftBinary g x x = x := by
  cases x <;> simp [hidem]

/-- `Std.IdempotentOp` instance for `liftBinary g` when `g` is idempotent. -/
@[expose]
instance instIdempotentOpLiftBinary (g : α → α → α) [Std.IdempotentOp g] :
    Std.IdempotentOp (liftBinary g) :=
  ⟨liftBinary_idem Std.IdempotentOp.idempotent⟩

/-- Infectious lifting preserves De Morgan-type identities `f (g₁ a b) = g₂ (f a) (f b)`. -/
theorem liftBinary_deMorgan {f : α → α} {g₁ g₂ : α → α → α}
    (hdm : ∀ a b, f (g₁ a b) = g₂ (f a) (f b)) (x y : WithInfectious α) :
    liftUnary f (liftBinary g₁ x y) = liftBinary g₂ (liftUnary f x) (liftUnary f y) := by
  cases x <;> cases y <;> simp [hdm]

/-- Any infectious inner argument contaminates an absorption-shaped term
`liftBinary g₁ x (liftBinary g₂ x infectious)`, violating absorption whenever `x = val a`. -/
theorem exists_not_absorption_liftBinary [Nonempty α] (g₁ g₂ : α → α → α) :
    ∃ x y : WithInfectious α, liftBinary g₁ x (liftBinary g₂ x y) ≠ x := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨val a, infectious, by simp [infectious_ne_val]⟩

end Lifting

section HeytingConnectives

/-- Infectious conjunction on `WithInfectious H`, lifting the binary meet `(· ⊓ ·)`. -/
@[expose]
def hAnd {H : Type u} [Min H] : WithInfectious H → WithInfectious H → WithInfectious H :=
  liftBinary (· ⊓ ·)

/-- Infectious disjunction on `WithInfectious H`, lifting the binary join `(· ⊔ ·)`. -/
@[expose]
def hOr {H : Type u} [Max H] : WithInfectious H → WithInfectious H → WithInfectious H :=
  liftBinary (· ⊔ ·)

/-- Infectious implication on `WithInfectious H`, lifting Heyting implication `(· ⇨ ·)`. -/
@[expose]
def hImp {H : Type u} [HImp H] : WithInfectious H → WithInfectious H → WithInfectious H :=
  liftBinary (· ⇨ ·)

/-- Infectious negation on `WithInfectious H`, lifting complementation `compl`. -/
@[expose]
def hNeg {H : Type u} [Compl H] : WithInfectious H → WithInfectious H :=
  liftUnary compl

section Min

variable {H : Type u} [Min H]

/-- Unfolding characterization of `hAnd` as `liftBinary (· ⊓ ·)`. -/
theorem hAnd_def : hAnd (H := H) = liftBinary (· ⊓ ·) :=
  rfl

/-- `hAnd` evaluates on embedded elements as embedded meet. -/
@[simp, grind =]
theorem hAnd_val (a b : H) : hAnd (val a) (val b) = val (a ⊓ b) :=
  rfl

/-- `infectious` is left-absorbing for `hAnd`. -/
@[simp, grind =]
theorem hAnd_infectious_left (y : WithInfectious H) : hAnd infectious y = infectious :=
  liftBinary_infectious_left _ y

/-- `infectious` is right-absorbing for `hAnd`. -/
@[simp, grind =]
theorem hAnd_infectious_right (x : WithInfectious H) : hAnd x infectious = infectious :=
  liftBinary_infectious_right _ x

/-- `hAnd x y` is `infectious` if and only if at least one operand is `infectious`. -/
@[simp, grind =]
theorem hAnd_eq_infectious_iff {x y : WithInfectious H} :
    hAnd x y = infectious ↔ x = infectious ∨ y = infectious :=
  liftBinary_eq_infectious_iff

end Min

section Max

variable {H : Type u} [Max H]

/-- Unfolding characterization of `hOr` as `liftBinary (· ⊔ ·)`. -/
theorem hOr_def : hOr (H := H) = liftBinary (· ⊔ ·) :=
  rfl

/-- `hOr` evaluates on embedded elements as embedded join. -/
@[simp, grind =]
theorem hOr_val (a b : H) : hOr (val a) (val b) = val (a ⊔ b) :=
  rfl

/-- `infectious` is left-absorbing for `hOr`. -/
@[simp, grind =]
theorem hOr_infectious_left (y : WithInfectious H) : hOr infectious y = infectious :=
  liftBinary_infectious_left _ y

/-- `infectious` is right-absorbing for `hOr`. -/
@[simp, grind =]
theorem hOr_infectious_right (x : WithInfectious H) : hOr x infectious = infectious :=
  liftBinary_infectious_right _ x

/-- `hOr x y` is `infectious` if and only if at least one operand is `infectious`. -/
@[simp, grind =]
theorem hOr_eq_infectious_iff {x y : WithInfectious H} :
    hOr x y = infectious ↔ x = infectious ∨ y = infectious :=
  liftBinary_eq_infectious_iff

end Max

section HImp

variable {H : Type u} [HImp H]

/-- Unfolding characterization of `hImp` as `liftBinary (· ⇨ ·)`. -/
theorem hImp_def : hImp (H := H) = liftBinary (· ⇨ ·) :=
  rfl

/-- `hImp` evaluates on embedded elements as embedded Heyting implication. -/
@[simp, grind =]
theorem hImp_val (a b : H) : hImp (val a) (val b) = val (a ⇨ b) :=
  rfl

/-- `infectious` is left-absorbing for `hImp`. -/
@[simp, grind =]
theorem hImp_infectious_left (y : WithInfectious H) : hImp infectious y = infectious :=
  liftBinary_infectious_left _ y

/-- `infectious` is right-absorbing for `hImp`. -/
@[simp, grind =]
theorem hImp_infectious_right (x : WithInfectious H) : hImp x infectious = infectious :=
  liftBinary_infectious_right _ x

/-- `hImp x y` is `infectious` if and only if at least one operand is `infectious`. -/
@[simp, grind =]
theorem hImp_eq_infectious_iff {x y : WithInfectious H} :
    hImp x y = infectious ↔ x = infectious ∨ y = infectious :=
  liftBinary_eq_infectious_iff

end HImp

section Compl

variable {H : Type u} [Compl H]

/-- Unfolding characterization of `hNeg` as `liftUnary compl`. -/
theorem hNeg_def : hNeg (H := H) = liftUnary compl :=
  rfl

/-- `hNeg` evaluates on embedded elements as embedded complementation. -/
@[simp, grind =]
theorem hNeg_val (a : H) : hNeg (val a) = val aᶜ :=
  rfl

/-- `hNeg` fixes `infectious`. -/
@[simp, grind =]
theorem hNeg_infectious : hNeg (infectious : WithInfectious H) = infectious :=
  rfl

/-- `hNeg x` is `infectious` if and only if `x = infectious`. -/
@[simp, grind =]
theorem hNeg_eq_infectious_iff {x : WithInfectious H} :
    hNeg x = infectious ↔ x = infectious :=
  liftUnary_eq_infectious_iff

end Compl

section SemilatticeInf

variable {H : Type u} [SemilatticeInf H]

/-- Infectious conjunction `hAnd` is commutative over any meet-semilattice. -/
theorem hAnd_comm (x y : WithInfectious H) : hAnd x y = hAnd y x :=
  liftBinary_comm inf_comm x y

/-- `Std.Commutative` instance for `hAnd` over a meet-semilattice. -/
@[expose]
instance instCommutativeHAnd : Std.Commutative (hAnd (H := H)) :=
  ⟨hAnd_comm⟩

/-- Infectious conjunction `hAnd` is associative over any meet-semilattice. -/
theorem hAnd_assoc (x y z : WithInfectious H) :
    hAnd (hAnd x y) z = hAnd x (hAnd y z) :=
  liftBinary_assoc inf_assoc x y z

/-- `Std.Associative` instance for `hAnd` over a meet-semilattice. -/
@[expose]
instance instAssociativeHAnd : Std.Associative (hAnd (H := H)) :=
  ⟨hAnd_assoc⟩

/-- Infectious conjunction `hAnd` is idempotent over any meet-semilattice. -/
@[simp, grind =]
theorem hAnd_idem (x : WithInfectious H) : hAnd x x = x :=
  liftBinary_idem inf_idem x

/-- `Std.IdempotentOp` instance for `hAnd` over a meet-semilattice. -/
@[expose]
instance instIdempotentOpHAnd : Std.IdempotentOp (hAnd (H := H)) :=
  ⟨hAnd_idem⟩

end SemilatticeInf

section SemilatticeSup

variable {H : Type u} [SemilatticeSup H]

/-- Infectious disjunction `hOr` is commutative over any join-semilattice. -/
theorem hOr_comm (x y : WithInfectious H) : hOr x y = hOr y x :=
  liftBinary_comm sup_comm x y

/-- `Std.Commutative` instance for `hOr` over a join-semilattice. -/
@[expose]
instance instCommutativeHOr : Std.Commutative (hOr (H := H)) :=
  ⟨hOr_comm⟩

/-- Infectious disjunction `hOr` is associative over any join-semilattice. -/
theorem hOr_assoc (x y z : WithInfectious H) :
    hOr (hOr x y) z = hOr x (hOr y z) :=
  liftBinary_assoc sup_assoc x y z

/-- `Std.Associative` instance for `hOr` over a join-semilattice. -/
@[expose]
instance instAssociativeHOr : Std.Associative (hOr (H := H)) :=
  ⟨hOr_assoc⟩

/-- Infectious disjunction `hOr` is idempotent over any join-semilattice. -/
@[simp, grind =]
theorem hOr_idem (x : WithInfectious H) : hOr x x = x :=
  liftBinary_idem sup_idem x

/-- `Std.IdempotentOp` instance for `hOr` over a join-semilattice. -/
@[expose]
instance instIdempotentOpHOr : Std.IdempotentOp (hOr (H := H)) :=
  ⟨hOr_idem⟩

end SemilatticeSup

section Lattice

variable {H : Type u} [Lattice H]

/-- Lattice absorption fails for `hAnd` and `hOr` on `WithInfectious H` whenever `H` is
nonempty, witnessed by any embedded element and `infectious`. -/
theorem not_absorption_hAnd_hOr [Nonempty H] :
    ∃ x y : WithInfectious H, hAnd x (hOr x y) ≠ x :=
  exists_not_absorption_liftBinary (· ⊓ ·) (· ⊔ ·)

end Lattice

section HeytingAlgebra

variable {H : Type u} [HeytingAlgebra H]

/-- Over a Heyting algebra `H`, infectious implication into `val ⊥` coincides with infectious
negation `hNeg`. -/
@[simp, grind =]
theorem hImp_bot_right (x : WithInfectious H) : hImp x (.val ⊥) = hNeg x := by
  cases x with
  | val a => simp [himp_bot]
  | infectious => rfl

/-- Over a Heyting algebra `H`, `hImp (val ⊥) x` is `val ⊤` on embedded elements and `infectious`
at `infectious` (contaminating *ex falso* at `ω`). -/
theorem hImp_bot_left_eq_top_or_infectious (x : WithInfectious H) :
    hImp (.val ⊥) x = .val ⊤ ∨ hImp (.val ⊥) x = .infectious := by
  cases x with
  | val a => left; simp
  | infectious => right; rfl

/-- Over a Heyting algebra `H`, infectious negation satisfies the join De Morgan law
`hNeg (hOr x y) = hAnd (hNeg x) (hNeg y)`. -/
theorem hNeg_hOr (x y : WithInfectious H) :
    hNeg (hOr x y) = hAnd (hNeg x) (hNeg y) :=
  liftBinary_deMorgan (fun _ _ ↦ compl_sup) x y

end HeytingAlgebra

end HeytingConnectives

end WithInfectious

/-- Bochvar–Kleene three-valued Weak Kleene truth-value algebra, realized as the infectious
one-point extension `WithInfectious Bool` of classical two-valued truth values. -/
abbrev WeakKleene : Type := WithInfectious Bool

namespace WeakKleene

/-- Classical falsity `0` in `WeakKleene`, realized as `.val false`. -/
@[expose]
def zero : WeakKleene := .val false

/-- Classical truth `1` in `WeakKleene`, realized as `.val true`. -/
@[expose]
def one : WeakKleene := .val true

/-- Infectious nonsense truth value `ω` in `WeakKleene`, realized as `.infectious`. -/
@[expose]
def omega : WeakKleene := .infectious

/-- Unfolding equation `zero = .val false`. -/
theorem zero_def : zero = .val false := rfl

/-- Unfolding equation `one = .val true`. -/
theorem one_def : one = .val true := rfl

/-- Unfolding equation `omega = .infectious`. -/
theorem omega_def : omega = .infectious := rfl

/-- `zero` and `one` are distinct elements of `WeakKleene`. -/
theorem zero_ne_one : zero ≠ one := by decide

/-- `zero` and `omega` are distinct elements of `WeakKleene`. -/
theorem zero_ne_omega : zero ≠ omega := by decide

/-- `one` and `omega` are distinct elements of `WeakKleene`. -/
theorem one_ne_omega : one ≠ omega := by decide

/-- Every Weak Kleene truth value is `zero`, `omega`, or `one`. -/
theorem cases_weakKleene (x : WeakKleene) : x = zero ∨ x = omega ∨ x = one := by
  rcases x with (_ | _) | _
  · exact .inl rfl
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

/-- `WeakKleene` has exactly three elements. -/
theorem card_weakKleene : Fintype.card WeakKleene = 3 := by
  simp

/-- Weak Kleene (Bochvar internal) conjunction, lifting `Bool.and` infectiously. -/
@[expose]
def wkAnd : WeakKleene → WeakKleene → WeakKleene :=
  WithInfectious.liftBinary Bool.and

/-- Weak Kleene (Bochvar internal) disjunction, lifting `Bool.or` infectiously. -/
@[expose]
def wkOr : WeakKleene → WeakKleene → WeakKleene :=
  WithInfectious.liftBinary Bool.or

/-- Weak Kleene (Bochvar internal) negation, lifting `Bool.not` infectiously. -/
@[expose]
def wkNeg : WeakKleene → WeakKleene :=
  WithInfectious.liftUnary Bool.not

/-- Weak Kleene material implication `¬x ∨ y`, defined as `wkOr (wkNeg x) y`. -/
@[expose]
def wkImp (x y : WeakKleene) : WeakKleene :=
  wkOr (wkNeg x) y

/-- Unfolding characterization of `wkAnd`. -/
theorem wkAnd_def : wkAnd = WithInfectious.liftBinary Bool.and := rfl

/-- Unfolding characterization of `wkOr`. -/
theorem wkOr_def : wkOr = WithInfectious.liftBinary Bool.or := rfl

/-- Unfolding characterization of `wkNeg`. -/
theorem wkNeg_def : wkNeg = WithInfectious.liftUnary Bool.not := rfl

/-- Unfolding characterization of `wkImp`. -/
theorem wkImp_def (x y : WeakKleene) : wkImp x y = wkOr (wkNeg x) y := rfl

/-! ### Truth tables for `wkAnd` -/

/-- `0 ∧ 0 = 0` in `WeakKleene`. -/
@[simp, grind =]
theorem wkAnd_zero_zero : wkAnd zero zero = zero := rfl

/-- `0 ∧ 1 = 0` in `WeakKleene`. -/
@[simp, grind =]
theorem wkAnd_zero_one : wkAnd zero one = zero := rfl

/-- `1 ∧ 0 = 0` in `WeakKleene`. -/
@[simp, grind =]
theorem wkAnd_one_zero : wkAnd one zero = zero := rfl

/-- `1 ∧ 1 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkAnd_one_one : wkAnd one one = one := rfl

/-- `omega` is left-absorbing for `wkAnd`. -/
@[simp, grind =]
theorem wkAnd_omega_left (x : WeakKleene) : wkAnd omega x = omega :=
  WithInfectious.liftBinary_infectious_left Bool.and x

/-- `omega` is right-absorbing for `wkAnd`. -/
@[simp, grind =]
theorem wkAnd_omega_right (x : WeakKleene) : wkAnd x omega = omega :=
  WithInfectious.liftBinary_infectious_right Bool.and x

/-- `wkAnd x y` equals `omega` if and only if `x = omega` or `y = omega`. -/
@[simp, grind =]
theorem wkAnd_eq_omega_iff {x y : WeakKleene} :
    wkAnd x y = omega ↔ x = omega ∨ y = omega :=
  WithInfectious.liftBinary_eq_infectious_iff

/-- `wkAnd x y` equals `one` if and only if both `x = one` and `y = one`. -/
@[simp, grind =]
theorem wkAnd_eq_one_iff {x y : WeakKleene} :
    wkAnd x y = one ↔ x = one ∧ y = one := by
  rcases cases_weakKleene x with rfl | rfl | rfl <;>
    rcases cases_weakKleene y with rfl | rfl | rfl <;> decide

/-! ### Truth tables for `wkOr` -/

/-- `0 ∨ 0 = 0` in `WeakKleene`. -/
@[simp, grind =]
theorem wkOr_zero_zero : wkOr zero zero = zero := rfl

/-- `0 ∨ 1 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkOr_zero_one : wkOr zero one = one := rfl

/-- `1 ∨ 0 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkOr_one_zero : wkOr one zero = one := rfl

/-- `1 ∨ 1 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkOr_one_one : wkOr one one = one := rfl

/-- `omega` is left-absorbing for `wkOr`. -/
@[simp, grind =]
theorem wkOr_omega_left (x : WeakKleene) : wkOr omega x = omega :=
  WithInfectious.liftBinary_infectious_left Bool.or x

/-- `omega` is right-absorbing for `wkOr`. -/
@[simp, grind =]
theorem wkOr_omega_right (x : WeakKleene) : wkOr x omega = omega :=
  WithInfectious.liftBinary_infectious_right Bool.or x

/-- `wkOr x y` equals `omega` if and only if `x = omega` or `y = omega`. -/
@[simp, grind =]
theorem wkOr_eq_omega_iff {x y : WeakKleene} :
    wkOr x y = omega ↔ x = omega ∨ y = omega :=
  WithInfectious.liftBinary_eq_infectious_iff

/-- `wkOr x y` equals `zero` if and only if both `x = zero` and `y = zero`. -/
@[simp, grind =]
theorem wkOr_eq_zero_iff {x y : WeakKleene} :
    wkOr x y = zero ↔ x = zero ∧ y = zero := by
  rcases cases_weakKleene x with rfl | rfl | rfl <;>
    rcases cases_weakKleene y with rfl | rfl | rfl <;> decide

/-! ### Truth tables for `wkNeg` -/

/-- `¬0 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkNeg_zero : wkNeg zero = one := rfl

/-- `¬1 = 0` in `WeakKleene`. -/
@[simp, grind =]
theorem wkNeg_one : wkNeg one = zero := rfl

/-- `¬ω = ω` in `WeakKleene`. -/
@[simp, grind =]
theorem wkNeg_omega : wkNeg omega = omega := rfl

/-- Weak Kleene negation is involutive (`wkNeg (wkNeg x) = x`). -/
@[simp, grind =]
theorem wkNeg_wkNeg (x : WeakKleene) : wkNeg (wkNeg x) = x :=
  WithInfectious.liftUnary_involutive Bool.not_not x

/-- `Function.Involutive` form of `wkNeg_wkNeg`. -/
theorem wkNeg_involutive : Function.Involutive wkNeg :=
  wkNeg_wkNeg

/-- `wkNeg x` equals `omega` if and only if `x = omega`. -/
@[simp, grind =]
theorem wkNeg_eq_omega_iff {x : WeakKleene} : wkNeg x = omega ↔ x = omega :=
  WithInfectious.liftUnary_eq_infectious_iff

/-! ### Truth tables for `wkImp` -/

/-- `0 → 0 = 1` in `WeakKleene`. -/
@[grind =]
theorem wkImp_zero_zero : wkImp zero zero = one := rfl

/-- `0 → 1 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkImp_zero_one : wkImp zero one = one := rfl

/-- `1 → 0 = 0` in `WeakKleene`. -/
@[grind =]
theorem wkImp_one_zero : wkImp one zero = zero := rfl

/-- `1 → 1 = 1` in `WeakKleene`. -/
@[simp, grind =]
theorem wkImp_one_one : wkImp one one = one := rfl

/-- `omega` is left-absorbing for `wkImp`. -/
@[simp, grind =]
theorem wkImp_omega_left (x : WeakKleene) : wkImp omega x = omega := by
  simp [wkImp]

/-- `omega` is right-absorbing for `wkImp`. -/
@[simp, grind =]
theorem wkImp_omega_right (x : WeakKleene) : wkImp x omega = omega := by
  simp [wkImp]

/-- `wkImp x y` equals `omega` if and only if `x = omega` or `y = omega`. -/
@[simp, grind =]
theorem wkImp_eq_omega_iff {x y : WeakKleene} :
    wkImp x y = omega ↔ x = omega ∨ y = omega := by
  simp [wkImp]

/-- Weak Kleene implication into `zero` coincides with Weak Kleene negation `wkNeg`. -/
@[simp, grind =]
theorem wkImp_zero_right (x : WeakKleene) : wkImp x zero = wkNeg x := by
  rcases cases_weakKleene x with rfl | rfl | rfl <;> rfl

/-- In `WeakKleene`, `wkImp zero x` evaluates to `one` on classical values and to `omega` at
`omega`. -/
theorem wkImp_zero_left_eq_one_or_omega (x : WeakKleene) :
    wkImp zero x = one ∨ wkImp zero x = omega := by
  rcases cases_weakKleene x with rfl | rfl | rfl <;> simp

/-! ### Algebraic laws and failure of lattice absorption -/

/-- Weak Kleene conjunction is commutative. -/
theorem wkAnd_comm (x y : WeakKleene) : wkAnd x y = wkAnd y x :=
  WithInfectious.liftBinary_comm Bool.and_comm x y

/-- `Std.Commutative` instance for `wkAnd`. -/
@[expose]
instance instCommutativeWkAnd : Std.Commutative wkAnd :=
  ⟨wkAnd_comm⟩

/-- Weak Kleene conjunction is associative. -/
theorem wkAnd_assoc (x y z : WeakKleene) :
    wkAnd (wkAnd x y) z = wkAnd x (wkAnd y z) :=
  WithInfectious.liftBinary_assoc Bool.and_assoc x y z

/-- `Std.Associative` instance for `wkAnd`. -/
@[expose]
instance instAssociativeWkAnd : Std.Associative wkAnd :=
  ⟨wkAnd_assoc⟩

/-- Weak Kleene conjunction is idempotent. -/
@[simp, grind =]
theorem wkAnd_idem (x : WeakKleene) : wkAnd x x = x :=
  WithInfectious.liftBinary_idem Bool.and_self x

/-- `Std.IdempotentOp` instance for `wkAnd`. -/
@[expose]
instance instIdempotentOpWkAnd : Std.IdempotentOp wkAnd :=
  ⟨wkAnd_idem⟩

/-- Weak Kleene disjunction is commutative. -/
theorem wkOr_comm (x y : WeakKleene) : wkOr x y = wkOr y x :=
  WithInfectious.liftBinary_comm Bool.or_comm x y

/-- `Std.Commutative` instance for `wkOr`. -/
@[expose]
instance instCommutativeWkOr : Std.Commutative wkOr :=
  ⟨wkOr_comm⟩

/-- Weak Kleene disjunction is associative. -/
theorem wkOr_assoc (x y z : WeakKleene) :
    wkOr (wkOr x y) z = wkOr x (wkOr y z) :=
  WithInfectious.liftBinary_assoc Bool.or_assoc x y z

/-- `Std.Associative` instance for `wkOr`. -/
@[expose]
instance instAssociativeWkOr : Std.Associative wkOr :=
  ⟨wkOr_assoc⟩

/-- Weak Kleene disjunction is idempotent. -/
@[simp, grind =]
theorem wkOr_idem (x : WeakKleene) : wkOr x x = x :=
  WithInfectious.liftBinary_idem Bool.or_self x

/-- `Std.IdempotentOp` instance for `wkOr`. -/
@[expose]
instance instIdempotentOpWkOr : Std.IdempotentOp wkOr :=
  ⟨wkOr_idem⟩

/-- De Morgan law for Weak Kleene conjunction:
`wkNeg (wkAnd x y) = wkOr (wkNeg x) (wkNeg y)`. -/
theorem wkNeg_wkAnd (x y : WeakKleene) :
    wkNeg (wkAnd x y) = wkOr (wkNeg x) (wkNeg y) :=
  WithInfectious.liftBinary_deMorgan Bool.not_and x y

/-- De Morgan law for Weak Kleene disjunction:
`wkNeg (wkOr x y) = wkAnd (wkNeg x) (wkNeg y)`. -/
theorem wkNeg_wkOr (x y : WeakKleene) :
    wkNeg (wkOr x y) = wkAnd (wkNeg x) (wkNeg y) :=
  WithInfectious.liftBinary_deMorgan Bool.not_or x y

/-- Explicit witness `0 ∧ (0 ∨ ω) = ω` showing contamination of `0 ∨ ω` under `wkAnd`. -/
theorem wkAnd_zero_wkOr_zero_omega : wkAnd zero (wkOr zero omega) = omega :=
  rfl

/-- Lattice absorption `x ∧ (x ∨ y) = x` fails in `WeakKleene` (witnessed by `zero` and `omega`). -/
theorem not_absorption_weakKleene : ∃ x y : WeakKleene, wkAnd x (wkOr x y) ≠ x :=
  ⟨zero, omega, by decide⟩

/-- Dual lattice absorption `x ∨ (x ∧ y) = x` also fails in `WeakKleene` (witnessed by `one` and
`omega`). -/
theorem not_or_absorption_weakKleene : ∃ x y : WeakKleene, wkOr x (wkAnd x y) ≠ x :=
  ⟨one, omega, by decide⟩

/-! ### Bridge to `WithInfectious` Heyting operations at `H = Bool` -/

/-- At `H = Bool`, `WithInfectious.hAnd` coincides with `WeakKleene.wkAnd`. -/
theorem hAnd_eq_wkAnd : WithInfectious.hAnd (H := Bool) = wkAnd := by
  rw [WithInfectious.hAnd_def, Bool.inf_eq_band, wkAnd_def]

/-- At `H = Bool`, `WithInfectious.hOr` coincides with `WeakKleene.wkOr`. -/
theorem hOr_eq_wkOr : WithInfectious.hOr (H := Bool) = wkOr := by
  rw [WithInfectious.hOr_def, Bool.sup_eq_bor, wkOr_def]

/-- At `H = Bool`, `WithInfectious.hNeg` coincides with `WeakKleene.wkNeg`. -/
theorem hNeg_eq_wkNeg : WithInfectious.hNeg (H := Bool) = wkNeg := by
  rw [WithInfectious.hNeg_def, Bool.compl_eq_bnot, wkNeg_def]

/-- At `H = Bool`, `WithInfectious.hImp` coincides with `WeakKleene.wkImp`. -/
theorem hImp_eq_wkImp : WithInfectious.hImp (H := Bool) = wkImp := by
  ext x y
  rcases cases_weakKleene x with rfl | rfl | rfl <;>
    rcases cases_weakKleene y with rfl | rfl | rfl <;> decide

end WeakKleene

end PaperLib
