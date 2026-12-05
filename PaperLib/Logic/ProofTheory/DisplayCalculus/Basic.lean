module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic

/-!
# Proper Display Calculi for Basic Normal LE-Logics: Syntax and Display Equivalence

Core syntax, polarized variable sets, structural connectives, display steps, and display
equivalence for basic normal lattice-expansion logics ($\mathbf{L}_{\mathrm{LE}}$) and their
proper display calculi ($\mathbf{D.LE}$).

All constructions are universe-polymorphic over arbitrary LE-signatures `LESig.{u}` supporting
optional primitive residuation pairs (covering non-residuated, partially residuated, and fully
residuated signatures uniformly, including self-dual Galois connectives) and arbitrary atomic
proposition carriers `α : Type w`. All theorems are proved under standard Lean axioms.

## Main declarations

- `DisplayCalculus.OrderType`, `DisplayCalculus.SortTag`, `DisplayCalculus.OrderType.resSort`,
  `DisplayCalculus.OrderType.resOT`, `DisplayCalculus.OrderType.resOT_resOT`.
- `DisplayCalculus.LESig`, `DisplayCalculus.LESig.IsFullyResiduated`, `DisplayCalculus.StructOp`,
  `DisplayCalculus.LESig.resStructOp`, `DisplayCalculus.LESig.star`.
- `DisplayCalculus.Formula`, `DisplayCalculus.Formula.size`, `DisplayCalculus.Formula.subst`,
  `DisplayCalculus.Formula.toStar`, `DisplayCalculus.Formula.vars`, `DisplayCalculus.Struct`,
  `DisplayCalculus.Struct.subst`, `DisplayCalculus.Struct.toStar`, `DisplayCalculus.Struct.vars`,
  `DisplayCalculus.Sequent`, `DisplayCalculus.mkOrientedSeq`, `DisplayCalculus.mkFormulaSeq`.
- `DisplayCalculus.resArgs`, `DisplayCalculus.DisplayStep`, `DisplayCalculus.DisplayEquiv`,
  `DisplayCalculus.DisplayStep.subst`, `DisplayCalculus.DisplayEquiv.subst`,
  `DisplayCalculus.DisplayStep.vars_eq`, `DisplayCalculus.DisplayEquiv.vars_eq`.
-/

public section

universe u v w

namespace DisplayCalculus

/-! ### Order Types and Sorts -/

/-- Polarity (order-type) of a coordinate: order-preserving (`pos`, $1$) or
order-reversing (`dual`, $\partial$). -/
inductive OrderType : Type
  /-- Order-preserving coordinate ($1$). -/
  | pos
  /-- Order-reversing coordinate ($\partial$). -/
  | dual
  deriving DecidableEq, Repr

/-- Syntactic sort of a connective or structure: $\mathcal{F}$-sort (antecedent / join-like) or
$\mathcal{G}$-sort (succedent / meet-like). -/
inductive SortTag : Type
  /-- $\mathcal{F}$-sort (antecedent / join-like). -/
  | fSort
  /-- $\mathcal{G}$-sort (succedent / meet-like). -/
  | gSort
  deriving DecidableEq, Repr

namespace OrderType

/-- Opposite order-type $\varepsilon^\partial$. -/
@[expose] def opp : OrderType → OrderType
  | .pos => .dual
  | .dual => .pos

/-- Composition (multiplication) of order-types, with `pos` as identity and `dual * dual = pos`. -/
@[expose] def mul : OrderType → OrderType → OrderType
  | .pos, ε => ε
  | .dual, ε => ε.opp

/-- Boolean encoding of an order-type (`pos ↦ true`, `dual ↦ false`). -/
@[expose] def toBool : OrderType → Bool
  | .pos => true
  | .dual => false

@[simp] theorem opp_pos : opp .pos = .dual := rfl

@[simp] theorem opp_dual : opp .dual = .pos := rfl

@[simp] theorem opp_opp (ε : OrderType) : ε.opp.opp = ε := by cases ε <;> rfl

@[simp] theorem pos_mul (ε : OrderType) : mul .pos ε = ε := rfl

@[simp] theorem dual_mul (ε : OrderType) : mul .dual ε = ε.opp := rfl

@[simp] theorem mul_pos (ε : OrderType) : mul ε .pos = ε := by cases ε <;> rfl

@[simp] theorem mul_dual (ε : OrderType) : mul ε .dual = ε.opp := by cases ε <;> rfl

@[simp] theorem mul_self (ε : OrderType) : mul ε ε = .pos := by cases ε <;> rfl

@[simp] theorem mul_opp (ε₁ ε₂ : OrderType) : mul ε₁ ε₂.opp = (mul ε₁ ε₂).opp := by
  cases ε₁ <;> cases ε₂ <;> rfl

@[simp] theorem opp_mul (ε₁ ε₂ : OrderType) : mul ε₁.opp ε₂ = (mul ε₁ ε₂).opp := by
  cases ε₁ <;> cases ε₂ <;> rfl

/-- Order-type multiplication is commutative. -/
theorem mul_comm (ε₁ ε₂ : OrderType) : mul ε₁ ε₂ = mul ε₂ ε₁ := by
  cases ε₁ <;> cases ε₂ <;> rfl

/-- Order-type multiplication is associative. -/
theorem mul_assoc (ε₁ ε₂ ε₃ : OrderType) : mul (mul ε₁ ε₂) ε₃ = mul ε₁ (mul ε₂ ε₃) := by
  cases ε₁ <;> cases ε₂ <;> cases ε₃ <;> rfl

@[simp] theorem toBool_pos : toBool .pos = true := rfl

@[simp] theorem toBool_dual : toBool .dual = false := rfl

@[simp] theorem toBool_opp (ε : OrderType) : toBool ε.opp = !(toBool ε) := by cases ε <;> rfl

end OrderType

namespace SortTag

/-- Swap $\mathcal{F}$-sort and $\mathcal{G}$-sort. -/
@[expose] def flip : SortTag → SortTag
  | .fSort => .gSort
  | .gSort => .fSort

/-- Action of an order-type on a sort (`pos` fixes, `dual` flips). -/
@[expose] def act (s : SortTag) : OrderType → SortTag
  | .pos => s
  | .dual => s.flip

/-- Relative polarity between two sorts: `pos` if equal, `dual` if opposite. -/
@[expose] def diff (s₁ s₂ : SortTag) : OrderType :=
  if s₁ = s₂ then .pos else .dual

@[simp] theorem flip_fSort : flip .fSort = .gSort := rfl

@[simp] theorem flip_gSort : flip .gSort = .fSort := rfl

@[simp] theorem flip_flip (s : SortTag) : s.flip.flip = s := by cases s <;> rfl

@[simp] theorem act_pos (s : SortTag) : s.act .pos = s := rfl

@[simp] theorem act_dual (s : SortTag) : s.act .dual = s.flip := rfl

@[simp] theorem act_act (s : SortTag) (ε₁ ε₂ : OrderType) :
    (s.act ε₁).act ε₂ = s.act (ε₁.mul ε₂) := by
  cases s <;> cases ε₁ <;> cases ε₂ <;> rfl

@[simp] theorem flip_act (s : SortTag) (ε : OrderType) : s.flip.act ε = s.act ε.opp := by
  cases s <;> cases ε <;> rfl

@[simp] theorem act_flip (s : SortTag) (ε : OrderType) : (s.act ε).flip = s.act ε.opp := by
  cases s <;> cases ε <;> rfl

@[simp] theorem diff_self (s : SortTag) : diff s s = .pos := by cases s <;> rfl

@[simp] theorem diff_fSort_gSort : diff .fSort .gSort = .dual := rfl

@[simp] theorem diff_gSort_fSort : diff .gSort .fSort = .dual := rfl

@[simp] theorem diff_flip_left (s₁ s₂ : SortTag) : diff s₁.flip s₂ = (diff s₁ s₂).opp := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp] theorem diff_flip_right (s₁ s₂ : SortTag) : diff s₁ s₂.flip = (diff s₁ s₂).opp := by
  cases s₁ <;> cases s₂ <;> rfl

@[simp] theorem diff_act_right (s₁ s₂ : SortTag) (ε : OrderType) :
    diff s₁ (s₂.act ε) = (diff s₁ s₂).mul ε := by
  cases s₁ <;> cases s₂ <;> cases ε <;> rfl

@[simp] theorem diff_act_left (s₁ s₂ : SortTag) (ε : OrderType) :
    diff (s₁.act ε) s₂ = (diff s₁ s₂).mul ε := by
  cases s₁ <;> cases s₂ <;> cases ε <;> rfl

end SortTag

namespace OrderType

/-- Sort of the residual connective of a sort-`s` connective at a coordinate of order-type `ε`.
Defined as `(s.act ε).flip` (equal to `s.act ε.opp`). -/
@[expose] def resSort (s : SortTag) (ε : OrderType) : SortTag := (s.act ε).flip

/-- Order-type of the residual at coordinate `k`: preserves coordinate `k` and twists every
other coordinate `j ≠ k` by `(ot k).opp`. -/
@[expose] def resOT {n : ℕ} (ot : Fin n → OrderType) (k j : Fin n) : OrderType :=
  if j = k then ot k else (ot j).mul (ot k).opp

/-- `resSort s ε` coincides with `s.act ε.opp`. -/
theorem resSort_eq_act_opp (s : SortTag) (ε : OrderType) : resSort s ε = s.act ε.opp := by
  cases s <;> cases ε <;> rfl

@[simp] theorem resSort_resSort (s : SortTag) (ε : OrderType) :
    resSort (resSort s ε) ε = s := by
  cases s <;> cases ε <;> rfl

@[simp] theorem resSort_flip (s : SortTag) (ε : OrderType) :
    (resSort s ε).flip = s.act ε := by
  cases s <;> cases ε <;> rfl

@[simp] theorem resOT_self {n : ℕ} (ot : Fin n → OrderType) (k : Fin n) :
    resOT ot k k = ot k := by
  simp [resOT]

/-- At coordinates `j ≠ k`, `resOT ot k j = (ot j).mul (ot k).opp`. -/
theorem resOT_ne {n : ℕ} (ot : Fin n → OrderType) {k j : Fin n} (h : j ≠ k) :
    resOT ot k j = (ot j).mul (ot k).opp := by
  simp [resOT, h]

/-- Taking the residual order-type twice at the same coordinate `k` is involutive. -/
@[simp] theorem resOT_resOT {n : ℕ} (ot : Fin n → OrderType) (k : Fin n) :
    resOT (resOT ot k) k = ot := by
  funext j
  by_cases h : j = k
  · subst h; simp [resOT]
  · simp [resOT, h, mul_assoc]

/-- Acting by `resOT ot k k` on `resSort s (ot k)` yields `s.flip`. -/
theorem act_resOT_self {n : ℕ} (s : SortTag) (ot : Fin n → OrderType) (k : Fin n) :
    (resSort s (ot k)).act (resOT ot k k) = s.flip := by
  rw [resOT_self, resSort_eq_act_opp, SortTag.act_act]
  cases ot k <;> cases s <;> rfl

/-- Acting by `resOT ot k j` (`j ≠ k`) on `resSort s (ot k)` yields `s.act (ot j)`. -/
theorem act_resOT_ne {n : ℕ} (s : SortTag) (ot : Fin n → OrderType) {k j : Fin n} (h : j ≠ k) :
    (resSort s (ot k)).act (resOT ot k j) = s.act (ot j) := by
  rw [resOT_ne ot h, resSort_eq_act_opp, SortTag.act_act, ← mul_assoc, mul_comm (ot k).opp,
    mul_assoc, mul_self, mul_pos]

end OrderType

/-! ### LE-Signatures and Structural Connectives -/

/-- A lattice-expansion signature with sorted connectives `Op s`, arities, coordinate order-types,
and optional primitive residuation pairs `primRes`. -/
structure LESig : Type (u + 1) where
  /-- Primitive connectives of each sort (`fSort` for $\mathcal{F}$, `gSort` for $\mathcal{G}$). -/
  Op : SortTag → Type u
  /-- Arity of each primitive connective. -/
  arity : {s : SortTag} → Op s → ℕ
  /-- Coordinate order-type of each primitive connective. -/
  ot : {s : SortTag} → (o : Op s) → Fin (arity o) → OrderType
  /-- Optional primitive residual of `o` in coordinate `k`. -/
  primRes : {s : SortTag} → (o : Op s) → (k : Fin (arity o)) →
    Option (Op (OrderType.resSort s (ot o k))) := fun _ _ => none
  /-- Primitive residuals preserve arity. -/
  primRes_arity : ∀ {s : SortTag} (o : Op s) (k : Fin (arity o))
    (o' : Op (OrderType.resSort s (ot o k))),
    primRes o k = some o' → arity o' = arity o := by
    intro _ _ _ _ h; cases h
  /-- Primitive residuals have the residual order-type `OrderType.resOT`. -/
  primRes_ot : ∀ {s : SortTag} (o : Op s) (k : Fin (arity o))
    (o' : Op (OrderType.resSort s (ot o k))) (h : primRes o k = some o') (j : Fin (arity o)),
    ot o' (j.cast (primRes_arity o k o' h).symm) = OrderType.resOT (ot o) k j := by
    intro _ _ _ _ h; cases h
  /-- Primitive residuation is symmetric at coordinate `k`. -/
  primRes_symm : ∀ {s : SortTag} (o : Op s) (k : Fin (arity o))
    (o' : Op (OrderType.resSort s (ot o k))) (h : primRes o k = some o'),
    primRes o' (k.cast (primRes_arity o k o' h).symm) =
      some (cast (congrArg Op (Eq.symm (show
        OrderType.resSort (OrderType.resSort s (ot o k))
          (ot o' (k.cast (primRes_arity o k o' h).symm)) = s by
        rw [primRes_ot o k o' h k, OrderType.resOT_self, OrderType.resSort_resSort]))) o) := by
    intro _ _ _ _ h; cases h

/-- A signature `sig` is *fully residuated* if every primitive connective has a primitive residual
in every coordinate. -/
def LESig.IsFullyResiduated (sig : LESig.{u}) : Prop :=
  ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o)), (sig.primRes o k).isSome

/-- Definitional characterization of `LESig.IsFullyResiduated`. -/
theorem LESig.isFullyResiduated_def (sig : LESig.{u}) :
    sig.IsFullyResiduated ↔
      ∀ {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o)), (sig.primRes o k).isSome := by
  rfl

/-- Structural connectives for `sig`: either a primitive proxy `prim o` or a formal structural
residual `res o k hnone` when `o` has no primitive residual at coordinate `k`. -/
inductive StructOp (sig : LESig.{u}) : SortTag → Type u
  /-- Structural proxy for a primitive connective `o`. -/
  | prim {s : SortTag} (o : sig.Op s) : StructOp sig s
  /-- Formal structural residual of `o` in coordinate `k` when `primRes o k = none`. -/
  | res {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      (hnone : sig.primRes o k = none) :
      StructOp sig (OrderType.resSort s (sig.ot o k))

namespace StructOp

variable {sig : LESig.{u}}

/-- Arity of a structural connective. -/
@[expose] def arity : {s : SortTag} → StructOp sig s → ℕ
  | _, .prim o => sig.arity o
  | _, .res o _ _ => sig.arity o

/-- Order-type of a structural connective. -/
@[expose] def ot : {s : SortTag} → (so : StructOp sig s) → Fin so.arity → OrderType
  | _, .prim o => sig.ot o
  | _, .res o k _ => OrderType.resOT (sig.ot o) k

/-- Predicate holding when a structural connective is the proxy of a primitive connective. -/
def isPrim : {s : SortTag} → StructOp sig s → Prop
  | _, .prim _ => True
  | _, .res _ _ _ => False

@[simp] theorem arity_prim {s : SortTag} (o : sig.Op s) : (prim o).arity = sig.arity o := rfl

@[simp] theorem arity_res {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (h : sig.primRes o k = none) : (res o k h).arity = sig.arity o := rfl

@[simp] theorem ot_prim {s : SortTag} (o : sig.Op s) (i : Fin (sig.arity o)) :
    (prim o).ot i = sig.ot o i := rfl

@[simp] theorem ot_res {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (h : sig.primRes o k = none) (i : Fin (sig.arity o)) :
    (res o k h).ot i = OrderType.resOT (sig.ot o) k i := rfl

@[simp] theorem isPrim_prim {s : SortTag} (o : sig.Op s) : (prim o).isPrim := by trivial

@[simp] theorem isPrim_res {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (h : sig.primRes o k = none) : ¬ (res o k h).isPrim := by intro h'; exact h'

/-- In a fully residuated signature, every structural connective is primitive. -/
theorem isPrim_of_isFullyResiduated (hfull : sig.IsFullyResiduated) {s : SortTag}
    (so : StructOp sig s) : so.isPrim := by
  cases so with
  | prim _ => exact isPrim_prim _
  | res o k hnone =>
    have h := hfull o k
    rw [hnone] at h
    exact Bool.noConfusion h

end StructOp

namespace LESig

/-- The structural residual of a primitive connective `o` at coordinate `k`: uses the primitive
residual when present and the formal structural residual otherwise. -/
def resStructOp (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) : StructOp sig (OrderType.resSort s (sig.ot o k)) :=
  match h : sig.primRes o k with
  | some o' => .prim o'
  | none => .res o k h

/-- When `sig.primRes o k = some o'`, `sig.resStructOp o k = .prim o'`. -/
theorem resStructOp_of_some (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
    (h : sig.primRes o k = some o') :
    sig.resStructOp o k = .prim o' := by
  unfold resStructOp
  split
  · rename_i o'' h''
    rw [h] at h''
    injection h'' with h'
    rw [h']
  · rename_i h''
    rw [h] at h''
    cases h''

/-- When `sig.primRes o k = none`, `sig.resStructOp o k = .res o k h`. -/
theorem resStructOp_of_none (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (h : sig.primRes o k = none) :
    sig.resStructOp o k = .res o k h := by
  unfold resStructOp
  split
  · rename_i o'' h''
    rw [h] at h''
    cases h''
  · rfl

/-- `resStructOp o k` has the same arity as `o`. -/
theorem resStructOp_arity (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) :
    (sig.resStructOp o k).arity = sig.arity o := by
  cases h : sig.primRes o k with
  | some o' => rw [resStructOp_of_some sig o k h]; exact sig.primRes_arity o k o' h
  | none => rw [resStructOp_of_none sig o k h]; rfl

/-- `resStructOp o k` has order-type `OrderType.resOT (sig.ot o) k`. -/
theorem resStructOp_ot (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (j : Fin (sig.arity o)) :
    (sig.resStructOp o k).ot (j.cast (sig.resStructOp_arity o k).symm) =
      OrderType.resOT (sig.ot o) k j := by
  have aux : ∀ (so : StructOp sig (OrderType.resSort s (sig.ot o k)))
      (har : so.arity = sig.arity o),
      so = sig.resStructOp o k →
      so.ot (j.cast har.symm) = OrderType.resOT (sig.ot o) k j := by
    intro so har hso
    cases h : sig.primRes o k with
    | some o' =>
      have hres : so = .prim o' := hso.trans (resStructOp_of_some sig o k h)
      subst hres
      exact sig.primRes_ot o k o' h j
    | none =>
      have hres : so = .res o k h := hso.trans (resStructOp_of_none sig o k h)
      subst hres
      rfl
  exact aux (sig.resStructOp o k) (sig.resStructOp_arity o k) rfl

private theorem prim_cast_eq (sig : LESig.{u}) {s₁ s₂ : SortTag} {hs : s₁ = s₂}
    (o : sig.Op s₁) :
    StructOp.prim (cast (congrArg sig.Op hs) o) = cast (congrArg (StructOp sig) hs) (.prim o) := by
  subst hs; rfl

private theorem resStructOp_symm_aux (sig : LESig.{u}) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) {o' : sig.Op (OrderType.resSort s (sig.ot o k))}
    (h : sig.primRes o k = some o') :
    sig.resStructOp o' (k.cast (sig.primRes_arity o k o' h).symm) =
      cast (congrArg (StructOp sig) (Eq.symm (show
        OrderType.resSort (OrderType.resSort s (sig.ot o k))
          (sig.ot o' (k.cast (sig.primRes_arity o k o' h).symm)) = s by
        rw [sig.primRes_ot o k o' h k, OrderType.resOT_self, OrderType.resSort_resSort])))
        (.prim o) := by
  rw [resStructOp_of_some sig o' _ (sig.primRes_symm o k o' h)]
  exact prim_cast_eq sig (hs := Eq.symm (by
    rw [sig.primRes_ot o k o' h k, OrderType.resOT_self, OrderType.resSort_resSort])) o

/-- Primitive residual function of the residuated expansion `sig.star`. -/
@[expose] def starPrimRes (sig : LESig.{u}) :
    {s : SortTag} → (so : StructOp sig s) → (k : Fin so.arity) →
      Option (StructOp sig (OrderType.resSort s (so.ot k)))
  | _, .prim o, k => some (sig.resStructOp o k)
  | _, .res (s := s₀) o k₀ hnone, k =>
    let k' : Fin (sig.arity o) := k
    if hk : k' = k₀ then
      some (cast (congrArg (StructOp sig) (Eq.symm (show
        OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
          ((StructOp.res o k₀ hnone).ot k') = s₀ by
        rw [StructOp.ot_res, hk, OrderType.resOT_self, OrderType.resSort_resSort])))
        (.prim o))
    else none

private theorem structOp_cast_arity (sig : LESig.{u}) {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    (x : StructOp sig s₁) : (cast (congrArg (StructOp sig) hs) x).arity = x.arity := by
  subst hs; rfl

private theorem structOp_cast_ot (sig : LESig.{u}) {s₁ s₂ : SortTag} (hs : s₁ = s₂)
    (x : StructOp sig s₁) (har : (cast (congrArg (StructOp sig) hs) x).arity = x.arity)
    (j : Fin x.arity) : (cast (congrArg (StructOp sig) hs) x).ot (j.cast har.symm) = x.ot j := by
  subst hs; rfl

private theorem starPrimRes_cast_prim (sig : LESig.{u}) {s₁ s₂ : SortTag} {hs : s₁ = s₂}
    (o : sig.Op s₁) (k₀ k : Fin (sig.arity o)) (hk : k = k₀)
    (har : (cast (congrArg (StructOp sig) hs) (.prim o)).arity = sig.arity o)
    (hs₂ : OrderType.resSort s₂
      ((cast (congrArg (StructOp sig) hs) (.prim o)).ot (k.cast har.symm)) =
        OrderType.resSort s₁ (sig.ot o k₀))
    (hnone : sig.primRes o k₀ = none) :
    starPrimRes sig (cast (congrArg (StructOp sig) hs) (.prim o)) (k.cast har.symm) =
      some (cast (congrArg (StructOp sig) hs₂.symm) (.res o k₀ hnone)) := by
  subst hs; subst hk
  simp [starPrimRes, sig.resStructOp_of_none _ _ hnone]
  rfl

/-- The residuated expansion `sig.star` ($\mathcal{L}_{\mathrm{LE}}^*$) promoting every structural
connective of `sig` to a primitive operational connective. -/
@[expose] def star (sig : LESig.{u}) : LESig.{u} where
  Op := StructOp sig
  arity := StructOp.arity
  ot := StructOp.ot
  primRes := fun so k => starPrimRes sig so k
  primRes_arity := by
    intro s so k so' h
    cases so with
    | prim o =>
      dsimp only [starPrimRes] at h; injection h with h'; subst h'
      exact sig.resStructOp_arity o k
    | res o k₀ hnone =>
      rename_i s₀
      dsimp only [starPrimRes] at h
      split_ifs at h with hk
      injection h with h'; subst h'
      exact structOp_cast_arity sig (Eq.symm (by
        have h' : OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
            (OrderType.resOT (sig.ot o) k₀ k) = s₀ := by
          rw [hk, OrderType.resOT_self, OrderType.resSort_resSort]
        exact h')) (.prim o)
  primRes_ot := by
    intro s so k so' h j
    cases so with
    | prim o =>
      dsimp only [starPrimRes] at h; injection h with h'; subst h'
      exact sig.resStructOp_ot o k j
    | res o k₀ hnone =>
      rename_i s₀
      dsimp only [starPrimRes] at h
      split_ifs at h with hk
      injection h with h'; subst h'
      have hs : s₀ = OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
          ((StructOp.res o k₀ hnone).ot k) := Eq.symm (by
        have h' : OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
            (OrderType.resOT (sig.ot o) k₀ k) = s₀ := by
          rw [hk, OrderType.resOT_self, OrderType.resSort_resSort]
        exact h')
      have h1 := structOp_cast_ot sig hs (.prim o) (structOp_cast_arity sig hs (.prim o)) j
      refine h1.trans ?_
      have hk' : (k : Fin (sig.arity o)) = k₀ := hk
      change sig.ot o j = OrderType.resOT (OrderType.resOT (sig.ot o) k₀) (k : Fin (sig.arity o)) j
      rw [hk', OrderType.resOT_resOT]
  primRes_symm := by
    intro s so k so' h
    cases so with
    | prim o =>
      dsimp only [starPrimRes] at h; injection h with h'; subst h'
      cases hp : sig.primRes o k with
      | some o' =>
        have aux : ∀ (r : StructOp sig (OrderType.resSort s (sig.ot o k)))
            (har : r.arity = sig.arity o)
            (hs : OrderType.resSort (OrderType.resSort s (sig.ot o k))
              (r.ot (k.cast har.symm)) = s),
            r = .prim o' →
            starPrimRes sig r (k.cast har.symm) =
              some (cast (congrArg (StructOp sig) hs.symm) (.prim o)) := by
          intro r har hs hr; subst hr; exact congrArg some (sig.resStructOp_symm_aux o k hp)
        exact aux (sig.resStructOp o k) (sig.resStructOp_arity o k)
          (by
            rw [sig.resStructOp_ot o k k, OrderType.resOT_self (sig.ot o) k,
              OrderType.resSort_resSort])
          (sig.resStructOp_of_some o k hp)
      | none =>
        have aux : ∀ (r : StructOp sig (OrderType.resSort s (sig.ot o k)))
            (har : r.arity = sig.arity o)
            (hs : OrderType.resSort (OrderType.resSort s (sig.ot o k))
              (r.ot (k.cast har.symm)) = s),
            r = .res o k hp →
            starPrimRes sig r (k.cast har.symm) =
              some (cast (congrArg (StructOp sig) hs.symm) (.prim o)) := by
          intro r har hs hr; subst hr
          simp only [starPrimRes]
          split_ifs with h'
          · rfl
          · exact absurd (Fin.ext rfl) h'
        exact aux (sig.resStructOp o k) (sig.resStructOp_arity o k)
          (by
            rw [sig.resStructOp_ot o k k, OrderType.resOT_self (sig.ot o) k,
              OrderType.resSort_resSort])
          (sig.resStructOp_of_none o k hp)
    | res o k₀ hnone =>
      rename_i s₀
      dsimp only [starPrimRes] at h
      split_ifs at h with hk
      injection h with h'; subst h'
      have hs : s₀ = OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
          ((StructOp.res o k₀ hnone).ot k) := Eq.symm (by
        have h' : OrderType.resSort (OrderType.resSort s₀ (sig.ot o k₀))
            (OrderType.resOT (sig.ot o) k₀ k) = s₀ := by
          rw [hk, OrderType.resOT_self, OrderType.resSort_resSort]
        exact h')
      have har : (cast (congrArg (StructOp sig) hs) (.prim o)).arity = sig.arity o :=
        structOp_cast_arity sig hs (.prim o)
      have hot : (cast (congrArg (StructOp sig) hs) (.prim o)).ot (k.cast har.symm) =
          sig.ot o k :=
        structOp_cast_ot sig hs (.prim o) har k
      exact starPrimRes_cast_prim sig (hs := hs) o k₀ k hk har
        (congrArg₂ OrderType.resSort hs.symm (hot.trans (congrArg (sig.ot o) hk)))
        hnone

@[simp] theorem star_Op (sig : LESig.{u}) (s : SortTag) : sig.star.Op s = StructOp sig s := rfl

@[simp] theorem star_arity (sig : LESig.{u}) {s : SortTag} (so : StructOp sig s) :
    sig.star.arity so = so.arity := rfl

@[simp] theorem star_ot (sig : LESig.{u}) {s : SortTag} (so : StructOp sig s) (i : Fin so.arity) :
    sig.star.ot so i = so.ot i := rfl

end LESig

/-! ### Formulas, Structures, and Sequents -/

/-- Formulas of the lattice-expansion language $\mathcal{L}_{\mathrm{LE}}(\mathcal{F}, \mathcal{G})$
over an atomic proposition type `α`. -/
inductive Formula (sig : LESig.{u}) (α : Type w) : Type (max u w)
  /-- Propositional variable. -/
  | atom (a : α) : Formula sig α
  /-- Bottom constant $\bot$. -/
  | bot : Formula sig α
  /-- Top constant $\top$. -/
  | top : Formula sig α
  /-- Lattice meet $\varphi \wedge \psi$. -/
  | and (φ ψ : Formula sig α) : Formula sig α
  /-- Lattice join $\varphi \vee \psi$. -/
  | or (φ ψ : Formula sig α) : Formula sig α
  /-- Application of a primitive connective $f \in \mathcal{F}$ or $g \in \mathcal{G}$. -/
  | app {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) : Formula sig α

namespace Formula

variable {sig : LESig.{u}} {α β : Type w}

/-- Polarity-indexed bottom constant: $\bot^1 = \bot$, $\bot^\partial = \top$. -/
@[expose] def botOT : OrderType → Formula sig α
  | .pos => .bot
  | .dual => .top

/-- Polarity-indexed top constant: $\top^1 = \top$, $\top^\partial = \bot$. -/
@[expose] def topOT : OrderType → Formula sig α
  | .pos => .top
  | .dual => .bot

/-- Polarity-indexed disjunction: $\vee^1 = \vee$, $\vee^\partial = \wedge$. -/
@[expose] def orOT : OrderType → Formula sig α → Formula sig α → Formula sig α
  | .pos, φ, ψ => .or φ ψ
  | .dual, φ, ψ => .and φ ψ

/-- Polarity-indexed conjunction: $\wedge^1 = \wedge$, $\wedge^\partial = \vee$. -/
@[expose] def andOT : OrderType → Formula sig α → Formula sig α → Formula sig α
  | .pos, φ, ψ => .and φ ψ
  | .dual, φ, ψ => .or φ ψ

/-- Syntactic size of a formula (positive integer, strictly larger than each proper subformula). -/
def size : Formula sig α → ℕ
  | .atom _ => 1
  | .bot => 1
  | .top => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .app _ args => 1 + ∑ i, (args i).size

@[simp] theorem size_atom (a : α) : (Formula.atom (sig := sig) a).size = 1 := by rfl

@[simp] theorem size_bot : (Formula.bot (sig := sig) (α := α)).size = 1 := by rfl

@[simp] theorem size_top : (Formula.top (sig := sig) (α := α)).size = 1 := by rfl

@[simp] theorem size_and (φ ψ : Formula sig α) : (φ.and ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp] theorem size_or (φ ψ : Formula sig α) : (φ.or ψ).size = φ.size + ψ.size + 1 := by rfl

@[simp] theorem size_app {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
    (Formula.app o args).size = 1 + ∑ i, (args i).size := by rfl

/-- Every formula has strictly positive size. -/
theorem size_pos (φ : Formula sig α) : 0 < φ.size := by
  cases φ <;> simp

/-- Every argument of `Formula.app o args` has strictly smaller size than `Formula.app o args`. -/
theorem size_arg_lt {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α)
    (i : Fin (sig.arity o)) : (args i).size < (Formula.app o args).size := by
  rw [size_app]
  have hle : (args i).size ≤ ∑ j, (args j).size :=
    Finset.single_le_sum (f := fun j => (args j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Uniform substitution on formulas. -/
def subst (σ : α → Formula sig β) : Formula sig α → Formula sig β
  | .atom a => σ a
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .app o args => .app o (fun i => (args i).subst σ)

@[simp] theorem subst_atom (σ : α → Formula sig β) (a : α) :
    (Formula.atom a).subst σ = σ a := by rfl

@[simp] theorem subst_bot (σ : α → Formula sig β) :
    (Formula.bot : Formula sig α).subst σ = .bot := by rfl

@[simp] theorem subst_top (σ : α → Formula sig β) :
    (Formula.top : Formula sig α).subst σ = .top := by rfl

@[simp] theorem subst_and (σ : α → Formula sig β) (φ ψ : Formula sig α) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl

@[simp] theorem subst_or (σ : α → Formula sig β) (φ ψ : Formula sig α) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl

@[simp] theorem subst_app (σ : α → Formula sig β) {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α) :
    (Formula.app o args).subst σ = .app o (fun i => (args i).subst σ) := by rfl

/-- Embedding of `sig`-formulas into `sig.star`-formulas. -/
def toStar : Formula sig α → Formula sig.star α
  | .atom a => .atom a
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and φ.toStar ψ.toStar
  | .or φ ψ => .or φ.toStar ψ.toStar
  | .app o args => .app (.prim o) (fun i => (args i).toStar)

@[simp] theorem toStar_atom (a : α) : (Formula.atom (sig := sig) a).toStar = .atom a := by rfl

@[simp] theorem toStar_bot : (Formula.bot (sig := sig) (α := α)).toStar = .bot := by rfl

@[simp] theorem toStar_top : (Formula.top (sig := sig) (α := α)).toStar = .top := by rfl

@[simp] theorem toStar_and (φ ψ : Formula sig α) :
    (φ.and ψ).toStar = φ.toStar.and ψ.toStar := by rfl

@[simp] theorem toStar_or (φ ψ : Formula sig α) :
    (φ.or ψ).toStar = φ.toStar.or ψ.toStar := by rfl

@[simp] theorem toStar_app {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α) :
    (Formula.app o args).toStar = .app (.prim o) (fun i => (args i).toStar) := by rfl

/-- Set of atomic variables occurring in a formula with polarity `pol`. -/
def vars (pol : OrderType) : Formula sig α → Set α
  | .atom a => if pol = .pos then {a} else ∅
  | .bot => ∅
  | .top => ∅
  | .and φ ψ => φ.vars pol ∪ ψ.vars pol
  | .or φ ψ => φ.vars pol ∪ ψ.vars pol
  | .app o args => ⋃ i, (args i).vars (pol.mul (sig.ot o i))

/-- Positive variables $\mathrm{Var}^+(\varphi)$ of a formula. -/
abbrev posVars (φ : Formula sig α) : Set α := φ.vars .pos

/-- Negative variables $\mathrm{Var}^-(\varphi)$ of a formula. -/
abbrev negVars (φ : Formula sig α) : Set α := φ.vars .dual

@[simp] theorem vars_atom (pol : OrderType) (a : α) :
    (Formula.atom (sig := sig) a).vars pol = if pol = .pos then {a} else ∅ := by rfl

@[simp] theorem vars_bot (pol : OrderType) :
    (Formula.bot (sig := sig) (α := α)).vars pol = ∅ := by rfl

@[simp] theorem vars_top (pol : OrderType) :
    (Formula.top (sig := sig) (α := α)).vars pol = ∅ := by rfl

@[simp] theorem vars_and (pol : OrderType) (φ ψ : Formula sig α) :
    (φ.and ψ).vars pol = φ.vars pol ∪ ψ.vars pol := by rfl

@[simp] theorem vars_or (pol : OrderType) (φ ψ : Formula sig α) :
    (φ.or ψ).vars pol = φ.vars pol ∪ ψ.vars pol := by rfl

@[simp] theorem vars_app (pol : OrderType) {s : SortTag} (o : sig.Op s)
    (args : Fin (sig.arity o) → Formula sig α) :
    (Formula.app o args).vars pol = ⋃ i, (args i).vars (pol.mul (sig.ot o i)) := by rfl

end Formula

/-- Sorted structures of the display calculus $\mathbf{D.LE}$ over `sig` and atoms `α`. -/
inductive Struct (sig : LESig.{u}) (α : Type w) : SortTag → Type (max u w)
  /-- Formula embedded as a structure of sort `s`. -/
  | form (s : SortTag) (A : Formula sig α) : Struct sig α s
  /-- Structural unit $\hat{\top}$ of $\mathcal{F}$-sort. -/
  | topHat : Struct sig α .fSort
  /-- Structural unit $\check{\bot}$ of $\mathcal{G}$-sort. -/
  | botCheck : Struct sig α .gSort
  /-- Application of a structural connective `o : StructOp sig s`. -/
  | op {s : SortTag} (o : StructOp sig s)
      (args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))) : Struct sig α s

namespace Struct

variable {sig : LESig.{u}} {α β : Type w}

/-- Congruence for `Struct.op` along an equality of structural connectives and heterogeneous
equality of argument vectors. -/
theorem op_congr {s : SortTag} {o₁ o₂ : StructOp sig s} (ho : o₁ = o₂)
    {a₁ : (i : Fin o₁.arity) → Struct sig α (s.act (o₁.ot i))}
    {a₂ : (i : Fin o₂.arity) → Struct sig α (s.act (o₂.ot i))}
    (ha : ∀ (i : Fin o₁.arity) (j : Fin o₂.arity), i.val = j.val → HEq (a₁ i) (a₂ j)) :
    Struct.op o₁ a₁ = Struct.op o₂ a₂ := by
  subst ho
  congr 1
  funext i
  exact eq_of_heq (ha i i rfl)

/-- Two `Struct.form` structures with equal sorts and equal formulas are heterogeneously equal. -/
theorem form_heq {s₁ s₂ : SortTag} (hs : s₁ = s₂) {A₁ A₂ : Formula sig α} (hA : A₁ = A₂) :
    HEq (Struct.form s₁ A₁) (Struct.form s₂ A₂) := by
  subst hs; subst hA; rfl

/-- Uniform formula substitution lifted to structures. -/
def subst (σ : α → Formula sig β) : {s : SortTag} → Struct sig α s → Struct sig β s
  | s, .form _ A => .form s (A.subst σ)
  | _, .topHat => .topHat
  | _, .botCheck => .botCheck
  | _, .op o args => .op o (fun i => (args i).subst σ)

@[simp] theorem subst_form (σ : α → Formula sig β) (s : SortTag) (A : Formula sig α) :
    (Struct.form s A).subst σ = .form s (A.subst σ) := by rfl

@[simp] theorem subst_topHat (σ : α → Formula sig β) :
    (Struct.topHat (sig := sig)).subst σ = .topHat := by rfl

@[simp] theorem subst_botCheck (σ : α → Formula sig β) :
    (Struct.botCheck (sig := sig)).subst σ = .botCheck := by rfl

@[simp] theorem subst_op (σ : α → Formula sig β) {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))) :
    (Struct.op o args).subst σ = .op o (fun i => (args i).subst σ) := by rfl

/-- `Struct.subst` commutes with `cast` along a sort equality. -/
theorem subst_cast (σ : α → Formula sig β) {s₁ s₂ : SortTag} (h : s₁ = s₂)
    (X : Struct sig α s₁) :
    (cast (congrArg (Struct sig α) h) X).subst σ =
      cast (congrArg (Struct sig β) h) (X.subst σ) := by
  subst h; rfl

/-- Embedding of `sig`-structures into `sig.star`-structures. -/
def toStar : {s : SortTag} → Struct sig α s → Struct sig.star α s
  | s, .form _ A => .form s A.toStar
  | _, .topHat => .topHat
  | _, .botCheck => .botCheck
  | _, .op o args => .op (.prim o) (fun i => (args i).toStar)

@[simp] theorem toStar_form (s : SortTag) (A : Formula sig α) :
    (Struct.form s A).toStar = .form s A.toStar := by rfl

@[simp] theorem toStar_topHat :
    (Struct.topHat (sig := sig) (α := α)).toStar = .topHat := by rfl

@[simp] theorem toStar_botCheck :
    (Struct.botCheck (sig := sig) (α := α)).toStar = .botCheck := by rfl

@[simp] theorem toStar_op {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))) :
    (Struct.op o args).toStar = .op (.prim o) (fun i => (args i).toStar) := by rfl

/-- Set of atomic variables occurring in a structure with polarity `pol`. -/
def vars (pol : OrderType) : {s : SortTag} → Struct sig α s → Set α
  | _, .form _ A => A.vars pol
  | _, .topHat => ∅
  | _, .botCheck => ∅
  | _, .op o args => ⋃ i, (args i).vars (pol.mul (o.ot i))

/-- Positive variables $\mathrm{Var}^+(X)$ of a structure. -/
abbrev posVars {s : SortTag} (X : Struct sig α s) : Set α := X.vars .pos

/-- Negative variables $\mathrm{Var}^-(X)$ of a structure. -/
abbrev negVars {s : SortTag} (X : Struct sig α s) : Set α := X.vars .dual

@[simp] theorem vars_form (pol : OrderType) (s : SortTag) (A : Formula sig α) :
    (Struct.form s A).vars pol = A.vars pol := by rfl

@[simp] theorem vars_topHat (pol : OrderType) :
    (Struct.topHat (sig := sig) (α := α)).vars pol = ∅ := by rfl

@[simp] theorem vars_botCheck (pol : OrderType) :
    (Struct.botCheck (sig := sig) (α := α)).vars pol = ∅ := by rfl

@[simp] theorem vars_op (pol : OrderType) {s : SortTag} (o : StructOp sig s)
    (args : (i : Fin o.arity) → Struct sig α (s.act (o.ot i))) :
    (Struct.op o args).vars pol = ⋃ i, (args i).vars (pol.mul (o.ot i)) := by rfl

/-- `Struct.vars` is invariant under `cast` along a sort equality. -/
@[simp] theorem vars_cast (pol : OrderType) {s₁ s₂ : SortTag} (h : s₁ = s₂)
    (X : Struct sig α s₁) :
    (cast (congrArg (Struct sig α) h) X).vars pol = X.vars pol := by
  subst h; rfl

end Struct

/-- A $\mathbf{D.LE}$-sequent $\Gamma \vdash \Delta$ consists of an $\mathcal{F}$-structure
$\Gamma$ and a $\mathcal{G}$-structure $\Delta$. -/
abbrev Sequent (sig : LESig.{u}) (α : Type w) : Type (max u w) :=
  Struct sig α .fSort × Struct sig α .gSort

/-- Build a sequent from a structure `X` of sort `h` and a partner `Y` of sort `h.flip`:
`(X, Y)` when `h = fSort` and `(Y, X)` when `h = gSort`. -/
@[expose] def mkOrientedSeq {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (X : Struct sig α h) (Y : Struct sig α h.flip) : Sequent sig α :=
  match h with
  | .fSort => (X, Y)
  | .gSort => (Y, X)

/-- Oriented formula sequent $X \vdash^{\varepsilon_X} A$: `(X, A)` when `X` has $\mathcal{F}$-sort
and `(A, X)` when `X` has $\mathcal{G}$-sort. -/
@[expose] def mkFormulaSeq {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (X : Struct sig α h) (A : Formula sig α) : Sequent sig α :=
  mkOrientedSeq X (.form h.flip A)

@[simp] theorem mkOrientedSeq_fSort {sig : LESig.{u}} {α : Type w}
    (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort) :
    mkOrientedSeq (h := .fSort) Γ Δ = (Γ, Δ) := rfl

@[simp] theorem mkOrientedSeq_gSort {sig : LESig.{u}} {α : Type w}
    (Δ : Struct sig α .gSort) (Γ : Struct sig α .fSort) :
    mkOrientedSeq (h := .gSort) Δ Γ = (Γ, Δ) := rfl

/-- Swapping the two arguments of `mkOrientedSeq` yields the same sequent. -/
theorem mkOrientedSeq_symm {sig : LESig.{u}} {α : Type w} {h : SortTag}
    (X : Struct sig α h) (Y : Struct sig α h.flip) :
    mkOrientedSeq (h := h.flip) Y (cast (congrArg (Struct sig α) (SortTag.flip_flip h).symm) X) =
      mkOrientedSeq X Y := by
  cases h <;> rfl

/-- Uniform formula substitution on sequents. -/
def Sequent.subst {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    (S : Sequent sig α) : Sequent sig β :=
  (S.1.subst σ, S.2.subst σ)

@[simp] theorem Sequent.subst_mk {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort) :
    Sequent.subst σ (Γ, Δ) = (Γ.subst σ, Δ.subst σ) := by rfl

@[simp] theorem Sequent.subst_mkOrientedSeq {sig : LESig.{u}} {α β : Type w}
    (σ : α → Formula sig β) {h : SortTag} (X : Struct sig α h) (Y : Struct sig α h.flip) :
    Sequent.subst σ (mkOrientedSeq X Y) = mkOrientedSeq (X.subst σ) (Y.subst σ) := by
  cases h <;> rfl

/-- Polarized variables of a sequent `Γ ⊢ Δ`: variables of `Γ` with reversed polarity union
variables of `Δ` with polarity `pol`. -/
def Sequent.vars {sig : LESig.{u}} {α : Type w} (pol : OrderType) (S : Sequent sig α) : Set α :=
  S.1.vars pol.opp ∪ S.2.vars pol

/-- Definitional expansion of `Sequent.vars` on any sequent pair. -/
theorem Sequent.vars_apply {sig : LESig.{u}} {α : Type w} (pol : OrderType) (S : Sequent sig α) :
    Sequent.vars pol S = S.1.vars pol.opp ∪ S.2.vars pol := by rfl

@[simp] theorem Sequent.vars_mk {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    (Γ : Struct sig α .fSort) (Δ : Struct sig α .gSort) :
    Sequent.vars pol (Γ, Δ) = Γ.vars pol.opp ∪ Δ.vars pol := by rfl

/-- Polarized variables of an oriented sequent `mkOrientedSeq X Y`. -/
theorem Sequent.vars_mkOrientedSeq {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    {h : SortTag} (X : Struct sig α h) (Y : Struct sig α h.flip) :
    Sequent.vars pol (mkOrientedSeq X Y) =
      X.vars (pol.mul (SortTag.diff h .gSort)) ∪
        Y.vars (pol.mul (SortTag.diff h.flip .gSort)) := by
  cases h
  · rw [Sequent.vars_apply]
    simp [mkOrientedSeq, SortTag.diff]
  · rw [Sequent.vars_apply]
    simp [mkOrientedSeq, SortTag.diff, Set.union_comm]

/-! ### Display Steps and Display Equivalence -/

/-- Argument vector for the residual structural connective `sig.resStructOp o k` obtained by
replacing coordinate `k` of `args` with the opposite-side structure `Y`. -/
def resArgs {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) :
    (i : Fin (sig.resStructOp o k).arity) →
      Struct sig α ((OrderType.resSort s (sig.ot o k)).act ((sig.resStructOp o k).ot i)) :=
  fun i =>
    let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
    if h : j = k then
      cast (congrArg (Struct sig α) (by
        have hot := sig.resStructOp_ot o k j
        dsimp only [j] at hot
        rw [Fin.cast_cast, Fin.cast_eq_self] at hot
        have hj : i.cast (sig.resStructOp_arity o k) = k := h
        rw [hot, hj, OrderType.act_resOT_self])) Y
    else
      cast (congrArg (Struct sig α) (by
        have hot := sig.resStructOp_ot o k j
        dsimp only [j] at hot
        rw [Fin.cast_cast, Fin.cast_eq_self] at hot
        rw [hot, OrderType.act_resOT_ne s (sig.ot o) h])) (args j)

/-- `resArgs o k args Y` does not depend on coordinate `k` of `args`. -/
theorem resArgs_congr {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o))
    {args₁ args₂ : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i))}
    (hargs : ∀ i, i ≠ k → args₁ i = args₂ i)
    (Y : Struct sig α s.flip) :
    resArgs o k args₁ Y = resArgs o k args₂ Y := by
  funext i
  unfold resArgs
  dsimp only
  split_ifs with h
  · rfl
  · rw [hargs _ h]

/-- At coordinate `i` with `i.val = k.val`, `resArgs o k args Y i` is heterogeneously equal to
`Y`. -/
theorem resArgs_heq_self {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (i : Fin (sig.resStructOp o k).arity) (hi : i.val = k.val) :
    HEq (resArgs o k args Y i) Y := by
  unfold resArgs
  dsimp only
  have h : i.cast (sig.resStructOp_arity o k) = k := Fin.ext hi
  split_ifs
  exact cast_heq _ Y

/-- At coordinate `i` with `i.val ≠ k.val`, `resArgs o k args Y i` is heterogeneously equal to
`args (i.cast _)`. -/
theorem resArgs_heq_ne {sig : LESig.{u}} {α : Type w} {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (i : Fin (sig.resStructOp o k).arity) (hi : i.val ≠ k.val) :
    HEq (resArgs o k args Y i) (args (i.cast (sig.resStructOp_arity o k))) := by
  unfold resArgs
  dsimp only
  have h : i.cast (sig.resStructOp_arity o k) ≠ k := fun heq => hi (congrArg Fin.val heq)
  split_ifs with h'
  · exact absurd h' h
  · exact cast_heq _ _

/-- A single bidirectional display rule step of $\mathbf{D.LE}$. -/
inductive DisplayStep (sig : LESig.{u}) (α : Type w) : Sequent sig α → Sequent sig α → Prop
  /-- Forward display step moving `o` at coordinate `k` across the turnstile to
  `resStructOp o k`. -/
  | fwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
      (Y : Struct sig α s.flip) :
      DisplayStep sig α
        (mkOrientedSeq (.op (.prim o) args) Y)
        (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)))
  /-- Backward display step moving `resStructOp o k` back across the turnstile to `o`. -/
  | bwd {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
      (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
      (Y : Struct sig α s.flip) :
      DisplayStep sig α
        (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y)))
        (mkOrientedSeq (.op (.prim o) args) Y)

/-- `DisplayStep` is symmetric. -/
theorem DisplayStep.symm {sig : LESig.{u}} {α : Type w} {S₁ S₂ : Sequent sig α}
    (h : DisplayStep sig α S₁ S₂) : DisplayStep sig α S₂ S₁ := by
  cases h with
  | fwd o k args Y => exact .bwd o k args Y
  | bwd o k args Y => exact .fwd o k args Y

/-- Display equivalence $\equiv_D$: the reflexive-transitive closure of `DisplayStep`. -/
def DisplayEquiv (sig : LESig.{u}) (α : Type w) : Sequent sig α → Sequent sig α → Prop :=
  Relation.ReflTransGen (DisplayStep sig α)

/-- Definitional characterization of `DisplayEquiv`. -/
theorem displayEquiv_def (sig : LESig.{u}) (α : Type w) :
    DisplayEquiv sig α = Relation.ReflTransGen (DisplayStep sig α) := by rfl

namespace DisplayEquiv

variable {sig : LESig.{u}} {α β : Type w}

/-- Reflexivity of display equivalence. -/
theorem refl (S : Sequent sig α) : DisplayEquiv sig α S S :=
  Relation.ReflTransGen.refl

/-- Single display step implies display equivalence. -/
theorem single {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
    DisplayEquiv sig α S₁ S₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of display equivalence. -/
theorem trans {S₁ S₂ S₃ : Sequent sig α}
    (h₁ : DisplayEquiv sig α S₁ S₂) (h₂ : DisplayEquiv sig α S₂ S₃) :
    DisplayEquiv sig α S₁ S₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Symmetry of display equivalence. -/
theorem symm {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    DisplayEquiv sig α S₂ S₁ := by
  induction h with
  | refl => exact refl _
  | tail _ hstep ih => exact trans (single hstep.symm) ih

end DisplayEquiv

private theorem resArgs_subst {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) (i : Fin (sig.resStructOp o k).arity) :
    (resArgs o k args Y i).subst σ =
      resArgs o k (fun j => (args j).subst σ) (Y.subst σ) i := by
  unfold resArgs
  dsimp only
  split_ifs with h
  · exact Struct.subst_cast σ (by
      have hot := sig.resStructOp_ot o k (i.cast (sig.resStructOp_arity o k))
      rw [Fin.cast_cast, Fin.cast_eq_self] at hot
      rw [hot, h, OrderType.act_resOT_self]) Y
  · exact Struct.subst_cast σ (by
      have hot := sig.resStructOp_ot o k (i.cast (sig.resStructOp_arity o k))
      rw [Fin.cast_cast, Fin.cast_eq_self] at hot
      rw [hot, OrderType.act_resOT_ne s (sig.ot o) h]) (args _)

/-- `DisplayStep` is preserved by uniform formula substitution. -/
theorem DisplayStep.subst {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
    DisplayStep sig β (Sequent.subst σ S₁) (Sequent.subst σ S₂) := by
  cases h with
  | fwd o k args Y =>
    have hstep := DisplayStep.fwd o k (fun j => (args j).subst σ) (Y.subst σ)
    have h1 := congrArg (fun X => mkOrientedSeq X (Y.subst σ)) (Struct.subst_op σ (.prim o) args)
    have h2 : (Struct.op (sig.resStructOp o k) (resArgs o k args Y)).subst σ =
        .op (sig.resStructOp o k) (resArgs o k (fun j => (args j).subst σ) (Y.subst σ)) := by
      rw [Struct.subst_op, funext (resArgs_subst σ o k args Y)]
    rw [Sequent.subst_mkOrientedSeq, Sequent.subst_mkOrientedSeq]
    exact h1.symm ▸ (congrArg (mkOrientedSeq ((args k).subst σ)) h2).symm ▸ hstep
  | bwd o k args Y =>
    have hstep := DisplayStep.bwd o k (fun j => (args j).subst σ) (Y.subst σ)
    have h1 := congrArg (fun X => mkOrientedSeq X (Y.subst σ)) (Struct.subst_op σ (.prim o) args)
    have h2 : (Struct.op (sig.resStructOp o k) (resArgs o k args Y)).subst σ =
        .op (sig.resStructOp o k) (resArgs o k (fun j => (args j).subst σ) (Y.subst σ)) := by
      rw [Struct.subst_op, funext (resArgs_subst σ o k args Y)]
    rw [Sequent.subst_mkOrientedSeq, Sequent.subst_mkOrientedSeq]
    exact h1.symm ▸ (congrArg (mkOrientedSeq ((args k).subst σ)) h2).symm ▸ hstep

private theorem ot_mul_cancel_wrap (a b : OrderType) :
    a.mul (b.mul a) = b := by
  cases a <;> cases b <;> rfl

private theorem ot_mul_cancel_mid (a b c : OrderType) :
    a.mul (c.mul (b.mul c)) = a.mul b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem displayStep_fwd_vars {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (args : (i : Fin (sig.arity o)) → Struct sig α (s.act (sig.ot o i)))
    (Y : Struct sig α s.flip) :
    Sequent.vars pol (mkOrientedSeq (.op (.prim o) args) Y) =
      Sequent.vars pol
        (mkOrientedSeq (args k) (.op (sig.resStructOp o k) (resArgs o k args Y))) := by
  have hv₁ : ∀ p, (Struct.op (.prim o) args).vars p = ⋃ i, (args i).vars (p.mul (sig.ot o i)) :=
    fun p => Struct.vars_op p (.prim o) args
  have hv₂ : ∀ p, (Struct.op (sig.resStructOp o k) (resArgs o k args Y) :
      Struct sig α (s.act (sig.ot o k)).flip).vars p =
      ⋃ i, (resArgs o k args Y i).vars (p.mul ((sig.resStructOp o k).ot i)) :=
    fun p => Struct.vars_op p (sig.resStructOp o k) (resArgs o k args Y)
  rw [Sequent.vars_mkOrientedSeq, Sequent.vars_mkOrientedSeq, hv₁, hv₂]
  have hcast_vars : ∀ (j : Fin (sig.arity o)) (p : OrderType),
      (resArgs o k args Y (j.cast (sig.resStructOp_arity o k).symm)).vars p =
        if j = k then Y.vars p else (args j).vars p := by
    intro j p
    unfold resArgs
    dsimp only
    split_ifs with h1 h2 h2
    · exact Struct.vars_cast p (by
        rw [sig.resStructOp_ot, h2, OrderType.act_resOT_self]) Y
    · exact absurd (by simpa using h1) h2
    · exact absurd (by simpa using h2) h1
    · exact (Struct.vars_cast p (by
        rw [sig.resStructOp_ot, OrderType.act_resOT_ne s (sig.ot o) h2]; simp)
        (args _)).trans (by simp)
  ext a
  simp only [Set.mem_union, Set.mem_iUnion, SortTag.diff_act_left, SortTag.diff_flip_left,
    OrderType.mul_assoc]
  constructor
  · rintro (⟨j, hj⟩ | hY)
    · by_cases hjk : j = k
      · subst hjk; exact Or.inl hj
      · right
        refine ⟨j.cast (sig.resStructOp_arity o k).symm, ?_⟩
        rw [hcast_vars, ite_eq_right_iff.mpr (fun h => absurd h hjk),
          sig.resStructOp_ot o k j, OrderType.resOT_ne _ hjk]
        simpa [OrderType.mul_assoc, OrderType.mul_opp, OrderType.opp_mul, ot_mul_cancel_wrap]
          using hj
    · right
      refine ⟨k.cast (sig.resStructOp_arity o k).symm, ?_⟩
      rw [hcast_vars, ite_eq_left_iff.mpr (fun h => absurd rfl h),
        sig.resStructOp_ot o k k, OrderType.resOT_self]
      simpa [OrderType.mul_assoc, OrderType.mul_opp, OrderType.opp_mul, ot_mul_cancel_mid]
        using hY
  · rintro (hk | ⟨i, hi⟩)
    · exact Or.inl ⟨k, hk⟩
    · set j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
      have hij : i = j.cast (sig.resStructOp_arity o k).symm := by simp [j]
      rw [hij, hcast_vars, sig.resStructOp_ot o k j] at hi
      by_cases hjk : j = k
      · rw [ite_eq_left_iff.mpr (fun h => absurd hjk h), hjk, OrderType.resOT_self] at hi
        right
        simpa [OrderType.mul_assoc, OrderType.mul_opp, OrderType.opp_mul, ot_mul_cancel_mid]
          using hi
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hjk), OrderType.resOT_ne _ hjk] at hi
        left
        refine ⟨j, ?_⟩
        simpa [OrderType.mul_assoc, OrderType.mul_opp, OrderType.opp_mul, ot_mul_cancel_wrap]
          using hi

/-- Display equivalence is preserved by uniform formula substitution. -/
theorem DisplayEquiv.subst {sig : LESig.{u}} {α β : Type w} (σ : α → Formula sig β)
    {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    DisplayEquiv sig β (Sequent.subst σ S₁) (Sequent.subst σ S₂) := by
  induction h with
  | refl => exact DisplayEquiv.refl _
  | tail _ hstep ih => exact ih.trans (DisplayEquiv.single (hstep.subst σ))

/-- Every display step preserves polarized sequent variables. -/
theorem DisplayStep.vars_eq {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    {S₁ S₂ : Sequent sig α} (h : DisplayStep sig α S₁ S₂) :
    Sequent.vars pol S₁ = Sequent.vars pol S₂ := by
  cases h with
  | fwd o k args Y => exact displayStep_fwd_vars pol o k args Y
  | bwd o k args Y => exact (displayStep_fwd_vars pol o k args Y).symm

/-- Display-equivalent sequents have identical polarized variable sets. -/
theorem DisplayEquiv.vars_eq {sig : LESig.{u}} {α : Type w} (pol : OrderType)
    {S₁ S₂ : Sequent sig α} (h : DisplayEquiv sig α S₁ S₂) :
    Sequent.vars pol S₁ = Sequent.vars pol S₂ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hstep.vars_eq pol)

end DisplayCalculus

end
