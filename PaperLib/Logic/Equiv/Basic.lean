module

public import TauCeti.Logic.Equiv.Basic

/-!
# Commuting Subtype Restrictions and Order-Normalized Transpositions

This module complements `TauCeti.Logic.Equiv.Basic` with algebraic, functorial, and order-theoretic
laws for `Equiv.subtypeSubtypeComm` and `Equiv.swap`, proved under standard Lean axioms.

## Main results

* `PaperLib.Equiv.coe_subtypeSubtypeComm_apply`,
  `PaperLib.Equiv.coe_subtypeSubtypeComm_symm_apply`: evaluation of `Equiv.subtypeSubtypeComm` and
  its inverse in the intermediate subtype.
* `PaperLib.Equiv.subtypeSubtypeComm_symm`, `PaperLib.Equiv.subtypeSubtypeComm_refl`,
  `PaperLib.Equiv.subtypeSubtypeComm_trans_subtypeSubtypeComm`,
  `PaperLib.Equiv.subtypeSubtypeComm_apply_subtypeSubtypeComm`: involution and reflexivity laws for
  `Equiv.subtypeSubtypeComm`.
* `PaperLib.Equiv.subtypeSubtypeComm_naturality`: naturality of `Equiv.subtypeSubtypeComm` along an
  equivalence `f : E ≃ F` intertwining predicates and their subtype restrictions.
* `PaperLib.Equiv.swap_max_min`, `PaperLib.Equiv.swap_apply_min`,
  `PaperLib.Equiv.swap_apply_max`, `PaperLib.Equiv.swap_apply_of_ne_min_of_ne_max`,
  `PaperLib.Equiv.min_lt_swap_apply_min_of_ne`, `PaperLib.Equiv.swap_apply_max_lt_max_of_ne`:
  evaluation and strict order-reversal laws of `Equiv.swap` on a linear order.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions), ISBN 978-0-12-238440-0.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, Ch. 1 (Ordered Sets), doi:10.1017/CBO9780511809088, ISBN
  0-521-78451-4, MR1902334.

## Tags

equiv, bijection, subtype, transposition, swap, linear order
-/

public section

namespace PaperLib.Equiv

section SubtypeSubtypeComm

variable {E : Type*} {p q : E → Prop} {p' : Subtype q → Prop} {q' : Subtype p → Prop}

/-- Evaluating `Equiv.subtypeSubtypeComm hp hq` at `e` yields the element of `Subtype q` with the
same underlying point in `E` and `q`-witness obtained from `e.2` via `hq`. -/
theorem coe_subtypeSubtypeComm_apply (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) (e : {e : Subtype p // q' e}) :
    (_root_.Equiv.subtypeSubtypeComm hp hq e : Subtype q) = ⟨e.1.1, (hq e.1.1 e.1.2).mp e.2⟩ :=
  Subtype.ext (_root_.Equiv.coe_coe_subtypeSubtypeComm_apply hp hq e)

/-- Evaluating `(Equiv.subtypeSubtypeComm hp hq).symm` at `e` yields the element of `Subtype p`
with the same underlying point in `E` and `p`-witness obtained from `e.2` via `hp`. -/
theorem coe_subtypeSubtypeComm_symm_apply (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) (e : {e : Subtype q // p' e}) :
    ((_root_.Equiv.subtypeSubtypeComm hp hq).symm e : Subtype p) =
      ⟨e.1.1, (hp e.1.1 e.1.2).mp e.2⟩ :=
  Subtype.ext (_root_.Equiv.coe_coe_subtypeSubtypeComm_symm_apply hp hq e)

/-- The inverse of `Equiv.subtypeSubtypeComm hp hq` is `Equiv.subtypeSubtypeComm hq hp`. -/
@[scoped simp, scoped grind =]
theorem subtypeSubtypeComm_symm (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) :
    (_root_.Equiv.subtypeSubtypeComm hp hq).symm = _root_.Equiv.subtypeSubtypeComm hq hp :=
  _root_.Equiv.ext fun e ↦ Subtype.ext <| Subtype.ext <|
    (_root_.Equiv.coe_coe_subtypeSubtypeComm_symm_apply hp hq e).trans
      (_root_.Equiv.coe_coe_subtypeSubtypeComm_apply hq hp e).symm

/-- When both restriction predicates and equivalence witnesses coincide, `Equiv.subtypeSubtypeComm`
is the identity equivalence. -/
@[scoped simp, scoped grind =]
theorem subtypeSubtypeComm_refl {r : E → Prop} {r' : Subtype r → Prop}
    (hr : ∀ e he, r' ⟨e, he⟩ ↔ r e) :
    _root_.Equiv.subtypeSubtypeComm hr hr = _root_.Equiv.refl {e : Subtype r // r' e} :=
  _root_.Equiv.ext fun e ↦ Subtype.ext <| Subtype.ext
    (_root_.Equiv.coe_coe_subtypeSubtypeComm_apply hr hr e)

/-- Composing `Equiv.subtypeSubtypeComm hp hq` with `Equiv.subtypeSubtypeComm hq hp` yields the
identity equivalence. -/
@[scoped simp, scoped grind =]
theorem subtypeSubtypeComm_trans_subtypeSubtypeComm (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) :
    (_root_.Equiv.subtypeSubtypeComm hp hq).trans (_root_.Equiv.subtypeSubtypeComm hq hp) =
      _root_.Equiv.refl {e : Subtype p // q' e} := by
  rw [← subtypeSubtypeComm_symm hp hq, _root_.Equiv.self_trans_symm]

/-- Applying `Equiv.subtypeSubtypeComm hq hp` after `Equiv.subtypeSubtypeComm hp hq` recovers the
input element. -/
@[scoped simp, scoped grind =]
theorem subtypeSubtypeComm_apply_subtypeSubtypeComm (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e)
    (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e) (e : {e : Subtype p // q' e}) :
    _root_.Equiv.subtypeSubtypeComm hq hp (_root_.Equiv.subtypeSubtypeComm hp hq e) = e := by
  rw [← subtypeSubtypeComm_symm hp hq, _root_.Equiv.symm_apply_apply]

/-- Naturality of `Equiv.subtypeSubtypeComm` along an equivalence `f : E ≃ F` intertwining
predicates `(p, q)` on `E` and `(r, s)` on `F` together with their restricted predicates:
transporting nested subtypes along `f` before applying `subtypeSubtypeComm hr hs` equals applying
`subtypeSubtypeComm hp hq` before transporting along `f`. -/
theorem subtypeSubtypeComm_naturality {F : Type*} {r s : F → Prop}
    {r' : Subtype s → Prop} {s' : Subtype r → Prop} (f : E ≃ F)
    (hp : ∀ e he, p' ⟨e, he⟩ ↔ p e) (hq : ∀ e he, q' ⟨e, he⟩ ↔ q e)
    (hr : ∀ y hy, r' ⟨y, hy⟩ ↔ r y) (hs : ∀ y hy, s' ⟨y, hy⟩ ↔ s y)
    (hpr : ∀ e, p e ↔ r (f e)) (hqs : ∀ e, q e ↔ s (f e)) :
    ((f.subtypeEquiv hpr).subtypeEquiv
        (fun x ↦ (hq x.1 x.2).trans ((hqs x.1).trans (hs (f x.1) ((hpr x.1).mp x.2)).symm))).trans
      (_root_.Equiv.subtypeSubtypeComm hr hs) =
    (_root_.Equiv.subtypeSubtypeComm hp hq).trans
      ((f.subtypeEquiv hqs).subtypeEquiv
        (fun x ↦ (hp x.1 x.2).trans ((hpr x.1).trans (hr (f x.1) ((hqs x.1).mp x.2)).symm))) :=
  _root_.Equiv.ext fun x ↦ Subtype.ext <| Subtype.ext <|
    (_root_.Equiv.coe_coe_subtypeSubtypeComm_apply hr hs _).trans
      (congrArg f (_root_.Equiv.coe_coe_subtypeSubtypeComm_apply hp hq x).symm)

end SubtypeSubtypeComm

section SwapLinearOrder

variable {α : Type*} [LinearOrder α]

/-- On a linear order, the transposition of `max a b` and `min a b` equals `Equiv.swap a b`. -/
theorem swap_max_min (a b : α) :
    _root_.Equiv.swap (max a b) (min a b) = _root_.Equiv.swap a b := by
  rw [_root_.Equiv.swap_comm, _root_.Equiv.swap_min_max]

/-- On a linear order, `Equiv.swap a b` sends `min a b` to `max a b`. -/
@[scoped simp, scoped grind =]
theorem swap_apply_min (a b : α) : _root_.Equiv.swap a b (min a b) = max a b := by
  rw [← _root_.Equiv.swap_min_max, _root_.Equiv.swap_apply_left]

/-- On a linear order, `Equiv.swap a b` sends `max a b` to `min a b`. -/
@[scoped simp, scoped grind =]
theorem swap_apply_max (a b : α) : _root_.Equiv.swap a b (max a b) = min a b := by
  rw [← _root_.Equiv.swap_min_max, _root_.Equiv.swap_apply_right]

/-- On a linear order, `Equiv.swap a b` fixes every element distinct from both `min a b` and
`max a b`. -/
theorem swap_apply_of_ne_min_of_ne_max {a b x : α} (hmin : x ≠ min a b) (hmax : x ≠ max a b) :
    _root_.Equiv.swap a b x = x := by
  rw [← _root_.Equiv.swap_min_max, _root_.Equiv.swap_apply_of_ne_of_ne hmin hmax]

/-- On a linear order, whenever `a ≠ b`, `Equiv.swap a b` strictly increases `min a b`. -/
theorem min_lt_swap_apply_min_of_ne {a b : α} (hab : a ≠ b) :
    min a b < _root_.Equiv.swap a b (min a b) := by
  rw [swap_apply_min]
  rcases lt_or_gt_of_ne hab with h | h
  · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
  · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]

/-- On a linear order, whenever `a ≠ b`, `Equiv.swap a b` strictly decreases `max a b`. -/
theorem swap_apply_max_lt_max_of_ne {a b : α} (hab : a ≠ b) :
    _root_.Equiv.swap a b (max a b) < max a b := by
  rw [swap_apply_max, ← swap_apply_min]
  exact min_lt_swap_apply_min_of_ne hab

end SwapLinearOrder

end PaperLib.Equiv
