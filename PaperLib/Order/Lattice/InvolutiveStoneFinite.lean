module

public import PaperLib.Order.Lattice.InvolutiveStone
public import PaperLib.Order.Heyting.DeMorganHeyting.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Canonical Finite Involutive Stone and Perfect Paradefinite Algebras

This module defines the five canonical finite subdirectly irreducible involutive Stone and perfect
paradefinite algebras (`Order.ParadefiniteSix`, `Order.ParadefiniteFive`, `Order.ParadefiniteFour`,
`Order.ParadefiniteThree`, and `Order.ParadefiniteTwo`), equips each with its lattice, De Morgan,
involutive Stone, perfect paradefinite, Heyting, and De Morgan–Heyting structures, establishes
canonical embeddings into `Order.ParadefiniteSix`, and constructs the surjective quotient
homomorphism `Order.ParadefiniteSix.toThree` together with the endomorphisms `swapBN`, `toThreeB`,
and `toThreeN` realizing all four prime filters of `Order.ParadefiniteSix` as preimages of
`Order.ParadefiniteSix.upsetB`.

## Main definitions and results

* `Order.ParadefiniteSix`: the 6-element generator with Hasse diagram
  `ef < f < {n, b} < t < et`, complete ground evaluation API, and principal filter
  `Order.ParadefiniteSix.upsetB`.
* `Order.ParadefiniteFive`, `Order.ParadefiniteFour`, `Order.ParadefiniteThree`,
  `Order.ParadefiniteTwo`: the canonical linear finite subalgebras and their injective embeddings
  `toSix` into `Order.ParadefiniteSix`.
* `Order.ParadefiniteSix.toThree`: surjective quotient homomorphism onto `Order.ParadefiniteThree`
  with top-fiber characterization `Order.ParadefiniteSix.toThree_eq_et_iff`.
* `Order.ParadefiniteSix.swapBN`, `Order.ParadefiniteSix.toThreeB`, and
  `Order.ParadefiniteSix.toThreeN`: perfect paradefinite endomorphisms of `Order.ParadefiniteSix`
  with preimage characterizations of `Order.ParadefiniteSix.upsetB`.

## Axioms

All results in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Order

open InvolutionLattice
open PaperLib (DeMorganHeytingAlgebra)

/-- The canonical 6-element perfect paradefinite / involutive Stone algebra `ParadefiniteSix`
with Hasse diagram `ef < f < {n, b} < t < et` (`n` and `b` incomparable). -/
inductive ParadefiniteSix : Type
  /-- Extremal falsity (bottom element `⊥`). -/
  | ef : ParadefiniteSix
  /-- Non-extremal falsity. -/
  | f : ParadefiniteSix
  /-- Neither true nor false. -/
  | n : ParadefiniteSix
  /-- Both true and false. -/
  | b : ParadefiniteSix
  /-- Non-extremal truth. -/
  | t : ParadefiniteSix
  /-- Extremal truth (top element `⊤`). -/
  | et : ParadefiniteSix
  deriving DecidableEq, Repr

namespace ParadefiniteSix

instance instFintype : Fintype ParadefiniteSix where
  elems := {.ef, .f, .n, .b, .t, .et}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial ParadefiniteSix :=
  ⟨⟨.ef, .et, by decide⟩⟩

instance instDistribLattice : DistribLattice ParadefiniteSix where
  le x y :=
    (match x, y with
      | .ef, _ => true
      | .f, .ef => false
      | .f, _ => true
      | .n, .n | .n, .t | .n, .et => true
      | .n, _ => false
      | .b, .b | .b, .t | .b, .et => true
      | .b, _ => false
      | .t, .t | .t, .et => true
      | .t, _ => false
      | .et, .et => true
      | .et, _ => false) = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup
    | .ef, y => y
    | x, .ef => x
    | .et, _ => .et
    | _, .et => .et
    | .t, _ => .t
    | _, .t => .t
    | .f, y => y
    | x, .f => x
    | .n, .n => .n
    | .b, .b => .b
    | .n, .b => .t
    | .b, .n => .t
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf
    | .et, y => y
    | x, .et => x
    | .ef, _ => .ef
    | _, .ef => .ef
    | .f, _ => .f
    | _, .f => .f
    | .t, y => y
    | x, .t => x
    | .n, .n => .n
    | .b, .b => .b
    | .n, .b => .f
    | .b, .n => .f
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instDecidableLE : DecidableRel (· ≤ · : ParadefiniteSix → ParadefiniteSix → Prop) :=
  fun x y ↦ by
    change Decidable (_ = true)
    infer_instance

instance instBoundedOrder : BoundedOrder ParadefiniteSix where
  top := .et
  le_top x := by cases x <;> decide
  bot := .ef
  bot_le x := by cases x <;> decide

instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra ParadefiniteSix where
  inv
    | .ef => .et
    | .f => .t
    | .n => .n
    | .b => .b
    | .t => .f
    | .et => .ef
  inv_antitone x y := by cases x <;> cases y <;> decide
  inv_inv x := by cases x <;> rfl

instance instInvolutiveStoneAlgebra : InvolutiveStoneAlgebra ParadefiniteSix where
  nabla
    | .ef => .ef
    | _ => .et
  nabla_bot := rfl
  inf_nabla_self x := by cases x <;> rfl
  nabla_inf x y := by cases x <;> cases y <;> rfl
  inv_nabla_inf_nabla x := by cases x <;> rfl

instance instPerfectParadefiniteAlgebra : PerfectParadefiniteAlgebra ParadefiniteSix where
  cons
    | .ef => .et
    | .et => .et
    | _ => .ef
  cons_cons x := by cases x <;> rfl
  cons_inv x := by cases x <;> rfl
  cons_top := rfl
  inf_inv_inf_cons x := by cases x <;> rfl
  cons_inf x y := by cases x <;> cases y <;> rfl

instance instHeytingAlgebra : HeytingAlgebra ParadefiniteSix where
  himp
    | .ef, _ => .et
    | .f, .ef => .ef
    | .f, _ => .et
    | .n, .ef => .ef
    | .n, .f => .b
    | .n, .n => .et
    | .n, .b => .b
    | .n, .t => .et
    | .n, .et => .et
    | .b, .ef => .ef
    | .b, .f => .n
    | .b, .n => .n
    | .b, .b => .et
    | .b, .t => .et
    | .b, .et => .et
    | .t, .ef => .ef
    | .t, .f => .f
    | .t, .n => .n
    | .t, .b => .b
    | .t, .t => .et
    | .t, .et => .et
    | .et, y => y
  compl
    | .ef => .et
    | _ => .ef
  le_himp_iff x y z := by cases x <;> cases y <;> cases z <;> decide
  himp_bot x := by cases x <;> rfl

instance instDeMorganHeytingAlgebra : DeMorganHeytingAlgebra ParadefiniteSix where
  __ := instHeytingAlgebra
  __ := instDeMorganAlgebra

/-- Bottom element of `ParadefiniteSix` is `.ef`. -/
@[simp] theorem bot_eq : (⊥ : ParadefiniteSix) = .ef := by rfl

/-- Top element of `ParadefiniteSix` is `.et`. -/
@[simp] theorem top_eq : (⊤ : ParadefiniteSix) = .et := by rfl

/-- Ground evaluations of De Morgan involution on `ParadefiniteSix`. -/
@[simp] theorem inv_ef : InvolutionLattice.inv ParadefiniteSix.ef = .et := by rfl

/-- Ground evaluation of `inv` at `.f`. -/
@[simp] theorem inv_f : InvolutionLattice.inv ParadefiniteSix.f = .t := by rfl

/-- Ground evaluation of `inv` at `.n`. -/
@[simp] theorem inv_n : InvolutionLattice.inv ParadefiniteSix.n = .n := by rfl

/-- Ground evaluation of `inv` at `.b`. -/
@[simp] theorem inv_b : InvolutionLattice.inv ParadefiniteSix.b = .b := by rfl

/-- Ground evaluation of `inv` at `.t`. -/
@[simp] theorem inv_t : InvolutionLattice.inv ParadefiniteSix.t = .f := by rfl

/-- Ground evaluation of `inv` at `.et`. -/
@[simp] theorem inv_et : InvolutionLattice.inv ParadefiniteSix.et = .ef := by rfl

/-- Ground evaluation of `nabla` at `.ef`. -/
@[simp] theorem nabla_ef : InvolutiveStoneAlgebra.nabla ParadefiniteSix.ef = .ef := by rfl

/-- Ground evaluation of `nabla` at `.f`. -/
@[simp] theorem nabla_f : InvolutiveStoneAlgebra.nabla ParadefiniteSix.f = .et := by rfl

/-- Ground evaluation of `nabla` at `.n`. -/
@[simp] theorem nabla_n : InvolutiveStoneAlgebra.nabla ParadefiniteSix.n = .et := by rfl

/-- Ground evaluation of `nabla` at `.b`. -/
@[simp] theorem nabla_b : InvolutiveStoneAlgebra.nabla ParadefiniteSix.b = .et := by rfl

/-- Ground evaluation of `nabla` at `.t`. -/
@[simp] theorem nabla_t : InvolutiveStoneAlgebra.nabla ParadefiniteSix.t = .et := by rfl

/-- Ground evaluation of `nabla` at `.et`. -/
@[simp] theorem nabla_et : InvolutiveStoneAlgebra.nabla ParadefiniteSix.et = .et := by rfl

/-- Ground evaluation of `cons` at `.ef`. -/
@[simp] theorem cons_ef : PerfectParadefiniteAlgebra.cons ParadefiniteSix.ef = .et := by rfl

/-- Ground evaluation of `cons` at `.f`. -/
@[simp] theorem cons_f : PerfectParadefiniteAlgebra.cons ParadefiniteSix.f = .ef := by rfl

/-- Ground evaluation of `cons` at `.n`. -/
@[simp] theorem cons_n : PerfectParadefiniteAlgebra.cons ParadefiniteSix.n = .ef := by rfl

/-- Ground evaluation of `cons` at `.b`. -/
@[simp] theorem cons_b : PerfectParadefiniteAlgebra.cons ParadefiniteSix.b = .ef := by rfl

/-- Ground evaluation of `cons` at `.t`. -/
@[simp] theorem cons_t : PerfectParadefiniteAlgebra.cons ParadefiniteSix.t = .ef := by rfl

/-- Ground evaluation of `cons` at `.et`. -/
@[simp] theorem cons_et : PerfectParadefiniteAlgebra.cons ParadefiniteSix.et = .et := by rfl

/-- Ground evaluations of Heyting implication `⇨` on `ParadefiniteSix`. -/
@[simp] theorem himp_ef (x : ParadefiniteSix) : ParadefiniteSix.ef ⇨ x = .et := by
  cases x <;> rfl

/-- Ground evaluation of `f ⇨ ef`. -/
@[simp] theorem himp_f_ef : ParadefiniteSix.f ⇨ .ef = .ef := by rfl

/-- Ground evaluation of `f ⇨ f`. -/
theorem himp_f_f : ParadefiniteSix.f ⇨ .f = .et := by rfl

/-- Ground evaluation of `f ⇨ n`. -/
@[simp] theorem himp_f_n : ParadefiniteSix.f ⇨ .n = .et := by rfl

/-- Ground evaluation of `f ⇨ b`. -/
@[simp] theorem himp_f_b : ParadefiniteSix.f ⇨ .b = .et := by rfl

/-- Ground evaluation of `f ⇨ t`. -/
@[simp] theorem himp_f_t : ParadefiniteSix.f ⇨ .t = .et := by rfl

/-- Ground evaluation of `f ⇨ et`. -/
@[simp] theorem himp_f_et : ParadefiniteSix.f ⇨ .et = .et := by rfl

/-- Ground evaluation of `n ⇨ ef`. -/
@[simp] theorem himp_n_ef : ParadefiniteSix.n ⇨ .ef = .ef := by rfl

/-- Ground evaluation of `n ⇨ f`. -/
@[simp] theorem himp_n_f : ParadefiniteSix.n ⇨ .f = .b := by rfl

/-- Ground evaluation of `n ⇨ n`. -/
theorem himp_n_n : ParadefiniteSix.n ⇨ .n = .et := by rfl

/-- Ground evaluation of `n ⇨ b`. -/
@[simp] theorem himp_n_b : ParadefiniteSix.n ⇨ .b = .b := by rfl

/-- Ground evaluation of `n ⇨ t`. -/
@[simp] theorem himp_n_t : ParadefiniteSix.n ⇨ .t = .et := by rfl

/-- Ground evaluation of `n ⇨ et`. -/
@[simp] theorem himp_n_et : ParadefiniteSix.n ⇨ .et = .et := by rfl

/-- Ground evaluation of `b ⇨ ef`. -/
@[simp] theorem himp_b_ef : ParadefiniteSix.b ⇨ .ef = .ef := by rfl

/-- Ground evaluation of `b ⇨ f`. -/
@[simp] theorem himp_b_f : ParadefiniteSix.b ⇨ .f = .n := by rfl

/-- Ground evaluation of `b ⇨ n`. -/
@[simp] theorem himp_b_n : ParadefiniteSix.b ⇨ .n = .n := by rfl

/-- Ground evaluation of `b ⇨ b`. -/
theorem himp_b_b : ParadefiniteSix.b ⇨ .b = .et := by rfl

/-- Ground evaluation of `b ⇨ t`. -/
@[simp] theorem himp_b_t : ParadefiniteSix.b ⇨ .t = .et := by rfl

/-- Ground evaluation of `b ⇨ et`. -/
@[simp] theorem himp_b_et : ParadefiniteSix.b ⇨ .et = .et := by rfl

/-- Ground evaluation of `t ⇨ ef`. -/
@[simp] theorem himp_t_ef : ParadefiniteSix.t ⇨ .ef = .ef := by rfl

/-- Ground evaluation of `t ⇨ f`. -/
@[simp] theorem himp_t_f : ParadefiniteSix.t ⇨ .f = .f := by rfl

/-- Ground evaluation of `t ⇨ n`. -/
@[simp] theorem himp_t_n : ParadefiniteSix.t ⇨ .n = .n := by rfl

/-- Ground evaluation of `t ⇨ b`. -/
@[simp] theorem himp_t_b : ParadefiniteSix.t ⇨ .b = .b := by rfl

/-- Ground evaluation of `t ⇨ t`. -/
theorem himp_t_t : ParadefiniteSix.t ⇨ .t = .et := by rfl

/-- Ground evaluation of `t ⇨ et`. -/
@[simp] theorem himp_t_et : ParadefiniteSix.t ⇨ .et = .et := by rfl

/-- Ground evaluation of `et ⇨ x`. -/
@[simp] theorem himp_et (x : ParadefiniteSix) : ParadefiniteSix.et ⇨ x = x := by rfl

/-- Ground evaluation of `ef ⊔ x = x`. -/
@[simp] theorem sup_ef_left (x : ParadefiniteSix) : ParadefiniteSix.ef ⊔ x = x := by
  cases x <;> rfl

/-- Ground evaluation of `x ⊔ ef = x`. -/
@[simp] theorem sup_ef_right (x : ParadefiniteSix) : x ⊔ ParadefiniteSix.ef = x := by
  cases x <;> rfl

/-- Ground evaluation of `et ⊔ x = et`. -/
@[simp] theorem sup_et_left (x : ParadefiniteSix) : ParadefiniteSix.et ⊔ x = .et := by
  cases x <;> rfl

/-- Ground evaluation of `x ⊔ et = et`. -/
@[simp] theorem sup_et_right (x : ParadefiniteSix) : x ⊔ ParadefiniteSix.et = .et := by
  cases x <;> rfl

/-- Ground evaluation of `f ⊔ n = n`. -/
@[simp] theorem sup_f_n : ParadefiniteSix.f ⊔ .n = .n := by rfl

/-- Ground evaluation of `n ⊔ f = n`. -/
@[simp] theorem sup_n_f : ParadefiniteSix.n ⊔ .f = .n := by rfl

/-- Ground evaluation of `f ⊔ b = b`. -/
@[simp] theorem sup_f_b : ParadefiniteSix.f ⊔ .b = .b := by rfl

/-- Ground evaluation of `b ⊔ f = b`. -/
@[simp] theorem sup_b_f : ParadefiniteSix.b ⊔ .f = .b := by rfl

/-- Ground evaluation of `f ⊔ t = t`. -/
@[simp] theorem sup_f_t : ParadefiniteSix.f ⊔ .t = .t := by rfl

/-- Ground evaluation of `t ⊔ f = t`. -/
@[simp] theorem sup_t_f : ParadefiniteSix.t ⊔ .f = .t := by rfl

/-- Ground evaluation of `n ⊔ t = t`. -/
@[simp] theorem sup_n_t : ParadefiniteSix.n ⊔ .t = .t := by rfl

/-- Ground evaluation of `t ⊔ n = t`. -/
@[simp] theorem sup_t_n : ParadefiniteSix.t ⊔ .n = .t := by rfl

/-- Ground evaluation of `b ⊔ t = t`. -/
@[simp] theorem sup_b_t : ParadefiniteSix.b ⊔ .t = .t := by rfl

/-- Ground evaluation of `t ⊔ b = t`. -/
@[simp] theorem sup_t_b : ParadefiniteSix.t ⊔ .b = .t := by rfl

/-- Ground evaluation of `n ⊔ b = t`. -/
@[simp] theorem sup_n_b : ParadefiniteSix.n ⊔ .b = .t := by rfl

/-- Ground evaluation of `b ⊔ n = t`. -/
@[simp] theorem sup_b_n : ParadefiniteSix.b ⊔ .n = .t := by rfl

/-- Ground evaluation of `et ⊓ x = x`. -/
@[simp] theorem inf_et_left (x : ParadefiniteSix) : ParadefiniteSix.et ⊓ x = x := by
  cases x <;> rfl

/-- Ground evaluation of `x ⊓ et = x`. -/
@[simp] theorem inf_et_right (x : ParadefiniteSix) : x ⊓ ParadefiniteSix.et = x := by
  cases x <;> rfl

/-- Ground evaluation of `ef ⊓ x = ef`. -/
@[simp] theorem inf_ef_left (x : ParadefiniteSix) : ParadefiniteSix.ef ⊓ x = .ef := by
  cases x <;> rfl

/-- Ground evaluation of `x ⊓ ef = ef`. -/
@[simp] theorem inf_ef_right (x : ParadefiniteSix) : x ⊓ ParadefiniteSix.ef = .ef := by
  cases x <;> rfl

/-- Ground evaluation of `f ⊓ n = f`. -/
@[simp] theorem inf_f_n : ParadefiniteSix.f ⊓ .n = .f := by rfl

/-- Ground evaluation of `n ⊓ f = f`. -/
@[simp] theorem inf_n_f : ParadefiniteSix.n ⊓ .f = .f := by rfl

/-- Ground evaluation of `f ⊓ b = f`. -/
@[simp] theorem inf_f_b : ParadefiniteSix.f ⊓ .b = .f := by rfl

/-- Ground evaluation of `b ⊓ f = f`. -/
@[simp] theorem inf_b_f : ParadefiniteSix.b ⊓ .f = .f := by rfl

/-- Ground evaluation of `f ⊓ t = f`. -/
@[simp] theorem inf_f_t : ParadefiniteSix.f ⊓ .t = .f := by rfl

/-- Ground evaluation of `t ⊓ f = f`. -/
@[simp] theorem inf_t_f : ParadefiniteSix.t ⊓ .f = .f := by rfl

/-- Ground evaluation of `n ⊓ t = n`. -/
@[simp] theorem inf_n_t : ParadefiniteSix.n ⊓ .t = .n := by rfl

/-- Ground evaluation of `t ⊓ n = n`. -/
@[simp] theorem inf_t_n : ParadefiniteSix.t ⊓ .n = .n := by rfl

/-- Ground evaluation of `b ⊓ t = b`. -/
@[simp] theorem inf_b_t : ParadefiniteSix.b ⊓ .t = .b := by rfl

/-- Ground evaluation of `t ⊓ b = b`. -/
@[simp] theorem inf_t_b : ParadefiniteSix.t ⊓ .b = .b := by rfl

/-- Ground evaluation of `n ⊓ b = f`. -/
@[simp] theorem inf_n_b : ParadefiniteSix.n ⊓ .b = .f := by rfl

/-- Ground evaluation of `b ⊓ n = f`. -/
@[simp] theorem inf_b_n : ParadefiniteSix.b ⊓ .n = .f := by rfl

/-- The principal filter `{x | .b ≤ x} = {.b, .t, .et}` in `ParadefiniteSix`. -/
def upsetB : Set ParadefiniteSix :=
  {x | ParadefiniteSix.b ≤ x}

/-- Defining formula for `ParadefiniteSix.upsetB`. -/
theorem upsetB_def : upsetB = {x | ParadefiniteSix.b ≤ x} := by
  rfl

/-- Membership in `ParadefiniteSix.upsetB` as an order inequality `b ≤ x`. -/
theorem mem_upsetB_iff_le (x : ParadefiniteSix) :
    x ∈ upsetB ↔ ParadefiniteSix.b ≤ x := by
  rfl

/-- Membership characterization for `ParadefiniteSix.upsetB`. -/
@[simp]
theorem mem_upsetB_iff (x : ParadefiniteSix) :
    x ∈ upsetB ↔ x = .b ∨ x = .t ∨ x = .et := by
  rw [mem_upsetB_iff_le]
  cases x <;> decide

end ParadefiniteSix

/-- The canonical 5-element linear perfect paradefinite algebra `ef < f < n < t < et`. -/
inductive ParadefiniteFive : Type
  /-- Extremal falsity (`⊥`). -/
  | ef : ParadefiniteFive
  /-- Non-extremal falsity. -/
  | f : ParadefiniteFive
  /-- Neutral fixed point. -/
  | n : ParadefiniteFive
  /-- Non-extremal truth. -/
  | t : ParadefiniteFive
  /-- Extremal truth (`⊤`). -/
  | et : ParadefiniteFive
  deriving DecidableEq, Repr

namespace ParadefiniteFive

instance instFintype : Fintype ParadefiniteFive where
  elems := {.ef, .f, .n, .t, .et}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial ParadefiniteFive :=
  ⟨⟨.ef, .et, by decide⟩⟩

instance instLinearOrder : LinearOrder ParadefiniteFive where
  le a b :=
    (match a with | .ef => 0 | .f => 1 | .n => 2 | .t => 3 | .et => 4) ≤
      (match b with | .ef => 0 | .f => 1 | .n => 2 | .t => 3 | .et => 4)
  lt a b :=
    (match a with | .ef => 0 | .f => 1 | .n => 2 | .t => 3 | .et => 4) <
      (match b with | .ef => 0 | .f => 1 | .n => 2 | .t => 3 | .et => 4)
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  le_total a b := by cases a <;> cases b <;> decide
  toDecidableLE a b := Nat.decLe _ _
  toDecidableEq := inferInstance
  toDecidableLT a b := Nat.decLt _ _

instance instBoundedOrder : BoundedOrder ParadefiniteFive where
  top := .et
  le_top a := by cases a <;> decide
  bot := .ef
  bot_le a := by cases a <;> decide

instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra ParadefiniteFive where
  inv
    | .ef => .et
    | .f => .t
    | .n => .n
    | .t => .f
    | .et => .ef
  inv_antitone a b := by cases a <;> cases b <;> decide
  inv_inv a := by cases a <;> rfl

instance instInvolutiveStoneAlgebra : InvolutiveStoneAlgebra ParadefiniteFive where
  nabla
    | .ef => .ef
    | _ => .et
  nabla_bot := rfl
  inf_nabla_self a := by cases a <;> decide
  nabla_inf a b := by cases a <;> cases b <;> decide
  inv_nabla_inf_nabla a := by cases a <;> decide

instance instPerfectParadefiniteAlgebra : PerfectParadefiniteAlgebra ParadefiniteFive where
  cons
    | .ef => .et
    | .et => .et
    | _ => .ef
  cons_cons a := by cases a <;> rfl
  cons_inv a := by cases a <;> rfl
  cons_top := rfl
  inf_inv_inf_cons a := by cases a <;> decide
  cons_inf a b := by cases a <;> cases b <;> decide

instance instHeytingAlgebra : HeytingAlgebra ParadefiniteFive where
  himp a b := if a ≤ b then ⊤ else b
  compl a := if a = ⊥ then ⊤ else ⊥
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  himp_bot a := by cases a <;> decide

instance instDeMorganHeytingAlgebra : DeMorganHeytingAlgebra ParadefiniteFive where
  __ := instHeytingAlgebra
  __ := instDeMorganAlgebra

/-- Bottom element of `ParadefiniteFive`. -/
@[simp] theorem bot_eq : (⊥ : ParadefiniteFive) = .ef := by rfl

/-- Top element of `ParadefiniteFive`. -/
@[simp] theorem top_eq : (⊤ : ParadefiniteFive) = .et := by rfl

/-- Canonical embedding `ParadefiniteFive ↪ ParadefiniteSix`. -/
def toSix : PerfectParadefiniteHom ParadefiniteFive ParadefiniteSix where
  toFun
    | .ef => .ef
    | .f => .f
    | .n => .n
    | .t => .t
    | .et => .et
  map_sup' a b := by cases a <;> cases b <;> decide
  map_inf' a b := by cases a <;> cases b <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' a := by cases a <;> rfl
  map_cons' a := by cases a <;> rfl

/-- Ground evaluations of `ParadefiniteFive.toSix`. -/
@[simp] theorem toSix_ef : toSix .ef = .ef := by rfl

/-- Ground evaluation of `toSix` at `.f`. -/
@[simp] theorem toSix_f : toSix .f = .f := by rfl

/-- Ground evaluation of `toSix` at `.n`. -/
@[simp] theorem toSix_n : toSix .n = .n := by rfl

/-- Ground evaluation of `toSix` at `.t`. -/
@[simp] theorem toSix_t : toSix .t = .t := by rfl

/-- Ground evaluation of `toSix` at `.et`. -/
@[simp] theorem toSix_et : toSix .et = .et := by rfl

/-- `ParadefiniteFive.toSix` is injective. -/
theorem toSix_injective : Function.Injective toSix := by
  intro a b h
  cases a <;> cases b <;> simp_all

end ParadefiniteFive

/-- The canonical 4-element linear perfect paradefinite algebra `ef < f < t < et`. -/
inductive ParadefiniteFour : Type
  /-- Extremal falsity (`⊥`). -/
  | ef : ParadefiniteFour
  /-- Non-extremal falsity. -/
  | f : ParadefiniteFour
  /-- Non-extremal truth. -/
  | t : ParadefiniteFour
  /-- Extremal truth (`⊤`). -/
  | et : ParadefiniteFour
  deriving DecidableEq, Repr

namespace ParadefiniteFour

instance instFintype : Fintype ParadefiniteFour where
  elems := {.ef, .f, .t, .et}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial ParadefiniteFour :=
  ⟨⟨.ef, .et, by decide⟩⟩

instance instLinearOrder : LinearOrder ParadefiniteFour where
  le a b :=
    (match a with | .ef => 0 | .f => 1 | .t => 2 | .et => 3) ≤
      (match b with | .ef => 0 | .f => 1 | .t => 2 | .et => 3)
  lt a b :=
    (match a with | .ef => 0 | .f => 1 | .t => 2 | .et => 3) <
      (match b with | .ef => 0 | .f => 1 | .t => 2 | .et => 3)
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  le_total a b := by cases a <;> cases b <;> decide
  toDecidableLE a b := Nat.decLe _ _
  toDecidableEq := inferInstance
  toDecidableLT a b := Nat.decLt _ _

instance instBoundedOrder : BoundedOrder ParadefiniteFour where
  top := .et
  le_top a := by cases a <;> decide
  bot := .ef
  bot_le a := by cases a <;> decide

instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra ParadefiniteFour where
  inv
    | .ef => .et
    | .f => .t
    | .t => .f
    | .et => .ef
  inv_antitone a b := by cases a <;> cases b <;> decide
  inv_inv a := by cases a <;> rfl

instance instInvolutiveStoneAlgebra : InvolutiveStoneAlgebra ParadefiniteFour where
  nabla
    | .ef => .ef
    | _ => .et
  nabla_bot := rfl
  inf_nabla_self a := by cases a <;> decide
  nabla_inf a b := by cases a <;> cases b <;> decide
  inv_nabla_inf_nabla a := by cases a <;> decide

instance instPerfectParadefiniteAlgebra : PerfectParadefiniteAlgebra ParadefiniteFour where
  cons
    | .ef => .et
    | .et => .et
    | _ => .ef
  cons_cons a := by cases a <;> rfl
  cons_inv a := by cases a <;> rfl
  cons_top := rfl
  inf_inv_inf_cons a := by cases a <;> decide
  cons_inf a b := by cases a <;> cases b <;> decide

instance instHeytingAlgebra : HeytingAlgebra ParadefiniteFour where
  himp a b := if a ≤ b then ⊤ else b
  compl a := if a = ⊥ then ⊤ else ⊥
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  himp_bot a := by cases a <;> decide

instance instDeMorganHeytingAlgebra : DeMorganHeytingAlgebra ParadefiniteFour where
  __ := instHeytingAlgebra
  __ := instDeMorganAlgebra

/-- Bottom element of `ParadefiniteFour`. -/
@[simp] theorem bot_eq : (⊥ : ParadefiniteFour) = .ef := by rfl

/-- Top element of `ParadefiniteFour`. -/
@[simp] theorem top_eq : (⊤ : ParadefiniteFour) = .et := by rfl

/-- Canonical embedding `ParadefiniteFour ↪ ParadefiniteSix`. -/
def toSix : PerfectParadefiniteHom ParadefiniteFour ParadefiniteSix where
  toFun
    | .ef => .ef
    | .f => .f
    | .t => .t
    | .et => .et
  map_sup' a b := by cases a <;> cases b <;> decide
  map_inf' a b := by cases a <;> cases b <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' a := by cases a <;> rfl
  map_cons' a := by cases a <;> rfl

/-- Ground evaluations of `ParadefiniteFour.toSix`. -/
@[simp] theorem toSix_ef : toSix .ef = .ef := by rfl

/-- Ground evaluation of `toSix` at `.f`. -/
@[simp] theorem toSix_f : toSix .f = .f := by rfl

/-- Ground evaluation of `toSix` at `.t`. -/
@[simp] theorem toSix_t : toSix .t = .t := by rfl

/-- Ground evaluation of `toSix` at `.et`. -/
@[simp] theorem toSix_et : toSix .et = .et := by rfl

/-- `ParadefiniteFour.toSix` is injective. -/
theorem toSix_injective : Function.Injective toSix := by
  intro a b h
  cases a <;> cases b <;> simp_all

end ParadefiniteFour

/-- The canonical 3-element linear perfect paradefinite algebra `ef < n < et` (Łukasiewicz /
three-valued Stone chain). -/
inductive ParadefiniteThree : Type
  /-- Extremal falsity (`⊥`). -/
  | ef : ParadefiniteThree
  /-- Neutral fixed point. -/
  | n : ParadefiniteThree
  /-- Extremal truth (`⊤`). -/
  | et : ParadefiniteThree
  deriving DecidableEq, Repr

namespace ParadefiniteThree

instance instFintype : Fintype ParadefiniteThree where
  elems := {.ef, .n, .et}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial ParadefiniteThree :=
  ⟨⟨.ef, .et, by decide⟩⟩

instance instLinearOrder : LinearOrder ParadefiniteThree where
  le a b :=
    (match a with | .ef => 0 | .n => 1 | .et => 2) ≤
      (match b with | .ef => 0 | .n => 1 | .et => 2)
  lt a b :=
    (match a with | .ef => 0 | .n => 1 | .et => 2) <
      (match b with | .ef => 0 | .n => 1 | .et => 2)
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  le_total a b := by cases a <;> cases b <;> decide
  toDecidableLE a b := Nat.decLe _ _
  toDecidableEq := inferInstance
  toDecidableLT a b := Nat.decLt _ _

instance instBoundedOrder : BoundedOrder ParadefiniteThree where
  top := .et
  le_top a := by cases a <;> decide
  bot := .ef
  bot_le a := by cases a <;> decide

instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra ParadefiniteThree where
  inv
    | .ef => .et
    | .n => .n
    | .et => .ef
  inv_antitone a b := by cases a <;> cases b <;> decide
  inv_inv a := by cases a <;> rfl

instance instInvolutiveStoneAlgebra : InvolutiveStoneAlgebra ParadefiniteThree where
  nabla
    | .ef => .ef
    | _ => .et
  nabla_bot := rfl
  inf_nabla_self a := by cases a <;> decide
  nabla_inf a b := by cases a <;> cases b <;> decide
  inv_nabla_inf_nabla a := by cases a <;> decide

instance instPerfectParadefiniteAlgebra : PerfectParadefiniteAlgebra ParadefiniteThree where
  cons
    | .ef => .et
    | .n => .ef
    | .et => .et
  cons_cons a := by cases a <;> rfl
  cons_inv a := by cases a <;> rfl
  cons_top := rfl
  inf_inv_inf_cons a := by cases a <;> decide
  cons_inf a b := by cases a <;> cases b <;> decide

instance instHeytingAlgebra : HeytingAlgebra ParadefiniteThree where
  himp a b := if a ≤ b then ⊤ else b
  compl a := if a = ⊥ then ⊤ else ⊥
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  himp_bot a := by cases a <;> decide

instance instDeMorganHeytingAlgebra : DeMorganHeytingAlgebra ParadefiniteThree where
  __ := instHeytingAlgebra
  __ := instDeMorganAlgebra

/-- Bottom element of `ParadefiniteThree`. -/
@[simp] theorem bot_eq : (⊥ : ParadefiniteThree) = .ef := by rfl

/-- Top element of `ParadefiniteThree`. -/
@[simp] theorem top_eq : (⊤ : ParadefiniteThree) = .et := by rfl

/-- Ground evaluation of `inv` at `.ef`. -/
@[simp] theorem inv_ef : InvolutionLattice.inv ParadefiniteThree.ef = .et := by rfl

/-- Ground evaluation of `inv` at `.n`. -/
@[simp] theorem inv_n : InvolutionLattice.inv ParadefiniteThree.n = .n := by rfl

/-- Ground evaluation of `inv` at `.et`. -/
@[simp] theorem inv_et : InvolutionLattice.inv ParadefiniteThree.et = .ef := by rfl

/-- Ground evaluation of `cons` at `.ef`. -/
@[simp] theorem cons_ef : PerfectParadefiniteAlgebra.cons ParadefiniteThree.ef = .et := by rfl

/-- Ground evaluation of `cons` at `.n`. -/
@[simp] theorem cons_n : PerfectParadefiniteAlgebra.cons ParadefiniteThree.n = .ef := by rfl

/-- Ground evaluation of `cons` at `.et`. -/
@[simp] theorem cons_et : PerfectParadefiniteAlgebra.cons ParadefiniteThree.et = .et := by rfl

/-- Canonical embedding `ParadefiniteThree ↪ ParadefiniteSix`. -/
def toSix : PerfectParadefiniteHom ParadefiniteThree ParadefiniteSix where
  toFun
    | .ef => .ef
    | .n => .n
    | .et => .et
  map_sup' a b := by cases a <;> cases b <;> decide
  map_inf' a b := by cases a <;> cases b <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' a := by cases a <;> rfl
  map_cons' a := by cases a <;> rfl

/-- Ground evaluations of `ParadefiniteThree.toSix`. -/
@[simp] theorem toSix_ef : toSix .ef = .ef := by rfl

/-- Ground evaluation of `toSix` at `.n`. -/
@[simp] theorem toSix_n : toSix .n = .n := by rfl

/-- Ground evaluation of `toSix` at `.et`. -/
@[simp] theorem toSix_et : toSix .et = .et := by rfl

/-- `ParadefiniteThree.toSix` is injective. -/
theorem toSix_injective : Function.Injective toSix := by
  intro a b h
  cases a <;> cases b <;> simp_all

end ParadefiniteThree

/-- The canonical 2-element Boolean perfect paradefinite algebra `ef < et`. -/
inductive ParadefiniteTwo : Type
  /-- Extremal falsity (`⊥`). -/
  | ef : ParadefiniteTwo
  /-- Extremal truth (`⊤`). -/
  | et : ParadefiniteTwo
  deriving DecidableEq, Repr

namespace ParadefiniteTwo

instance instFintype : Fintype ParadefiniteTwo where
  elems := {.ef, .et}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial ParadefiniteTwo :=
  ⟨⟨.ef, .et, by decide⟩⟩

instance instLinearOrder : LinearOrder ParadefiniteTwo where
  le a b :=
    (match a with | .ef => 0 | .et => 1) ≤ (match b with | .ef => 0 | .et => 1)
  lt a b :=
    (match a with | .ef => 0 | .et => 1) < (match b with | .ef => 0 | .et => 1)
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  lt_iff_le_not_ge a b := by cases a <;> cases b <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  le_total a b := by cases a <;> cases b <;> decide
  toDecidableLE a b := Nat.decLe _ _
  toDecidableEq := inferInstance
  toDecidableLT a b := Nat.decLt _ _

instance instBoundedOrder : BoundedOrder ParadefiniteTwo where
  top := .et
  le_top a := by cases a <;> decide
  bot := .ef
  bot_le a := by cases a <;> decide

instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra ParadefiniteTwo where
  inv
    | .ef => .et
    | .et => .ef
  inv_antitone a b := by cases a <;> cases b <;> decide
  inv_inv a := by cases a <;> rfl

instance instInvolutiveStoneAlgebra : InvolutiveStoneAlgebra ParadefiniteTwo where
  nabla
    | .ef => .ef
    | .et => .et
  nabla_bot := rfl
  inf_nabla_self a := by cases a <;> decide
  nabla_inf a b := by cases a <;> cases b <;> decide
  inv_nabla_inf_nabla a := by cases a <;> decide

instance instPerfectParadefiniteAlgebra : PerfectParadefiniteAlgebra ParadefiniteTwo where
  cons
    | .ef => .et
    | .et => .et
  cons_cons a := by cases a <;> rfl
  cons_inv a := by cases a <;> rfl
  cons_top := rfl
  inf_inv_inf_cons a := by cases a <;> decide
  cons_inf a b := by cases a <;> cases b <;> decide

instance instHeytingAlgebra : HeytingAlgebra ParadefiniteTwo where
  himp a b := if a ≤ b then ⊤ else b
  compl a := if a = ⊥ then ⊤ else ⊥
  le_himp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  himp_bot a := by cases a <;> decide

instance instDeMorganHeytingAlgebra : DeMorganHeytingAlgebra ParadefiniteTwo where
  __ := instHeytingAlgebra
  __ := instDeMorganAlgebra

/-- Bottom element of `ParadefiniteTwo`. -/
@[simp] theorem bot_eq : (⊥ : ParadefiniteTwo) = .ef := by rfl

/-- Top element of `ParadefiniteTwo`. -/
@[simp] theorem top_eq : (⊤ : ParadefiniteTwo) = .et := by rfl

/-- Canonical embedding `ParadefiniteTwo ↪ ParadefiniteSix`. -/
def toSix : PerfectParadefiniteHom ParadefiniteTwo ParadefiniteSix where
  toFun
    | .ef => .ef
    | .et => .et
  map_sup' a b := by cases a <;> cases b <;> decide
  map_inf' a b := by cases a <;> cases b <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' a := by cases a <;> rfl
  map_cons' a := by cases a <;> rfl

/-- Ground evaluations of `ParadefiniteTwo.toSix`. -/
@[simp] theorem toSix_ef : toSix .ef = .ef := by rfl

/-- Ground evaluation of `toSix` at `.et`. -/
@[simp] theorem toSix_et : toSix .et = .et := by rfl

/-- `ParadefiniteTwo.toSix` is injective. -/
theorem toSix_injective : Function.Injective toSix := by
  intro a b h
  cases a <;> cases b <;> simp_all

end ParadefiniteTwo

namespace ParadefiniteSix

/-- Surjective quotient homomorphism `ParadefiniteSix ↠ ParadefiniteThree` collapsing the four
inconsistent/indeterminate interior values `{f, n, b, t}` to `.n`. -/
def toThree : PerfectParadefiniteHom ParadefiniteSix ParadefiniteThree where
  toFun
    | .ef => .ef
    | .et => .et
    | _ => .n
  map_sup' x y := by cases x <;> cases y <;> decide
  map_inf' x y := by cases x <;> cases y <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' x := by cases x <;> rfl
  map_cons' x := by cases x <;> rfl

/-- Ground evaluations of `ParadefiniteSix.toThree`. -/
@[simp] theorem toThree_ef : toThree .ef = .ef := by rfl

/-- Ground evaluation of `toThree` at `.f`. -/
@[simp] theorem toThree_f : toThree .f = .n := by rfl

/-- Ground evaluation of `toThree` at `.n`. -/
@[simp] theorem toThree_n : toThree .n = .n := by rfl

/-- Ground evaluation of `toThree` at `.b`. -/
@[simp] theorem toThree_b : toThree .b = .n := by rfl

/-- Ground evaluation of `toThree` at `.t`. -/
@[simp] theorem toThree_t : toThree .t = .n := by rfl

/-- Ground evaluation of `toThree` at `.et`. -/
@[simp] theorem toThree_et : toThree .et = .et := by rfl

/-- `ParadefiniteSix.toThree` is surjective. -/
theorem toThree_surjective : Function.Surjective toThree := by
  intro y
  cases y with
  | ef => exact ⟨.ef, rfl⟩
  | n => exact ⟨.n, rfl⟩
  | et => exact ⟨.et, rfl⟩

/-- `toThree x = .et` if and only if `x = .et`. -/
@[simp]
theorem toThree_eq_et_iff (x : ParadefiniteSix) : toThree x = .et ↔ x = .et := by
  cases x <;> decide

/-- Automorphism of `ParadefiniteSix` swapping `.b` and `.n` and fixing all other elements. -/
def swapBN : PerfectParadefiniteHom ParadefiniteSix ParadefiniteSix where
  toFun
    | .ef => .ef
    | .f => .f
    | .n => .b
    | .b => .n
    | .t => .t
    | .et => .et
  map_sup' x y := by cases x <;> cases y <;> decide
  map_inf' x y := by cases x <;> cases y <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' x := by cases x <;> rfl
  map_cons' x := by cases x <;> rfl

/-- Ground evaluation of `swapBN` at `.ef`. -/
@[simp] theorem swapBN_ef : swapBN .ef = .ef := by rfl

/-- Ground evaluation of `swapBN` at `.f`. -/
@[simp] theorem swapBN_f : swapBN .f = .f := by rfl

/-- Ground evaluation of `swapBN` at `.n`. -/
@[simp] theorem swapBN_n : swapBN .n = .b := by rfl

/-- Ground evaluation of `swapBN` at `.b`. -/
@[simp] theorem swapBN_b : swapBN .b = .n := by rfl

/-- Ground evaluation of `swapBN` at `.t`. -/
@[simp] theorem swapBN_t : swapBN .t = .t := by rfl

/-- Ground evaluation of `swapBN` at `.et`. -/
@[simp] theorem swapBN_et : swapBN .et = .et := by rfl

/-- `swapBN` is an involution. -/
@[simp]
theorem swapBN_swapBN (x : ParadefiniteSix) : swapBN (swapBN x) = x := by
  cases x <;> rfl

/-- Endomorphism of `ParadefiniteSix` collapsing `{f, n, b, t}` to `.b` while fixing `.ef` and
`.et`. -/
def toThreeB : PerfectParadefiniteHom ParadefiniteSix ParadefiniteSix where
  toFun
    | .ef => .ef
    | .et => .et
    | _ => .b
  map_sup' x y := by cases x <;> cases y <;> decide
  map_inf' x y := by cases x <;> cases y <;> decide
  map_top' := rfl
  map_bot' := rfl
  map_inv' x := by cases x <;> rfl
  map_cons' x := by cases x <;> rfl

/-- Ground evaluation of `toThreeB` at `.ef`. -/
@[simp] theorem toThreeB_ef : toThreeB .ef = .ef := by rfl

/-- Ground evaluation of `toThreeB` at `.f`. -/
@[simp] theorem toThreeB_f : toThreeB .f = .b := by rfl

/-- Ground evaluation of `toThreeB` at `.n`. -/
@[simp] theorem toThreeB_n : toThreeB .n = .b := by rfl

/-- Ground evaluation of `toThreeB` at `.b`. -/
@[simp] theorem toThreeB_b : toThreeB .b = .b := by rfl

/-- Ground evaluation of `toThreeB` at `.t`. -/
@[simp] theorem toThreeB_t : toThreeB .t = .b := by rfl

/-- Ground evaluation of `toThreeB` at `.et`. -/
@[simp] theorem toThreeB_et : toThreeB .et = .et := by rfl

/-- Endomorphism of `ParadefiniteSix` collapsing `{f, n, b, t}` to `.n` while fixing `.ef` and
`.et`, defined as `ParadefiniteThree.toSix.comp ParadefiniteSix.toThree`. -/
def toThreeN : PerfectParadefiniteHom ParadefiniteSix ParadefiniteSix :=
  ParadefiniteThree.toSix.comp ParadefiniteSix.toThree

/-- Defining formula for `ParadefiniteSix.toThreeN`. -/
theorem toThreeN_def : toThreeN = ParadefiniteThree.toSix.comp ParadefiniteSix.toThree := by
  rfl

/-- Ground evaluation of `toThreeN` at `.ef`. -/
@[simp] theorem toThreeN_ef : toThreeN .ef = .ef := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_ef, ParadefiniteThree.toSix_ef]

/-- Ground evaluation of `toThreeN` at `.f`. -/
@[simp] theorem toThreeN_f : toThreeN .f = .n := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_f, ParadefiniteThree.toSix_n]

/-- Ground evaluation of `toThreeN` at `.n`. -/
@[simp] theorem toThreeN_n : toThreeN .n = .n := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_n, ParadefiniteThree.toSix_n]

/-- Ground evaluation of `toThreeN` at `.b`. -/
@[simp] theorem toThreeN_b : toThreeN .b = .n := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_b, ParadefiniteThree.toSix_n]

/-- Ground evaluation of `toThreeN` at `.t`. -/
@[simp] theorem toThreeN_t : toThreeN .t = .n := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_t, ParadefiniteThree.toSix_n]

/-- Ground evaluation of `toThreeN` at `.et`. -/
@[simp] theorem toThreeN_et : toThreeN .et = .et := by
  rw [toThreeN_def, PerfectParadefiniteHom.comp_apply, toThree_et, ParadefiniteThree.toSix_et]

/-- Preimage membership of `upsetB` under `swapBN` characterizes the principal filter `↑n`. -/
theorem swapBN_mem_upsetB_iff (x : ParadefiniteSix) :
    swapBN x ∈ upsetB ↔ ParadefiniteSix.n ≤ x := by
  rw [mem_upsetB_iff_le]
  cases x <;> decide

/-- Preimage of `upsetB` under `swapBN` equals `{x | n ≤ x}`. -/
theorem preimage_swapBN_upsetB :
    (swapBN : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB = {x | ParadefiniteSix.n ≤ x} := by
  ext x
  exact swapBN_mem_upsetB_iff x

/-- Preimage membership of `upsetB` under `toThreeB` characterizes the principal filter `↑f`. -/
theorem toThreeB_mem_upsetB_iff (x : ParadefiniteSix) :
    toThreeB x ∈ upsetB ↔ ParadefiniteSix.f ≤ x := by
  rw [mem_upsetB_iff_le]
  cases x <;> decide

/-- Preimage of `upsetB` under `toThreeB` equals `{x | f ≤ x}`. -/
theorem preimage_toThreeB_upsetB :
    (toThreeB : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB = {x | ParadefiniteSix.f ≤ x} := by
  ext x
  exact toThreeB_mem_upsetB_iff x

/-- Preimage membership of `upsetB` under `toThreeN` characterizes the principal filter `↑et`. -/
theorem toThreeN_mem_upsetB_iff (x : ParadefiniteSix) :
    toThreeN x ∈ upsetB ↔ ParadefiniteSix.et ≤ x := by
  rw [mem_upsetB_iff_le]
  cases x <;> simp only [toThreeN_ef, toThreeN_f, toThreeN_n, toThreeN_b, toThreeN_t,
    toThreeN_et] <;> decide

/-- Preimage of `upsetB` under `toThreeN` equals `{x | et ≤ x}`. -/
theorem preimage_toThreeN_upsetB :
    (toThreeN : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB = {x | ParadefiniteSix.et ≤ x} := by
  ext x
  exact toThreeN_mem_upsetB_iff x

/-- Preimage of `upsetB` under `PerfectParadefiniteHom.id ParadefiniteSix` equals `{x | b ≤ x}`. -/
theorem preimage_id_upsetB :
    (PerfectParadefiniteHom.id ParadefiniteSix : ParadefiniteSix → ParadefiniteSix) ⁻¹' upsetB =
      {x | ParadefiniteSix.b ≤ x} := by
  ext x
  simp only [Set.mem_preimage, PerfectParadefiniteHom.id_apply, mem_upsetB_iff_le,
    Set.mem_ofPred_eq]

end ParadefiniteSix

end Order
