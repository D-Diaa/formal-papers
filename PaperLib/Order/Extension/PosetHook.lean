/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Sigma
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Upper and Lower Poset Hook Sizes

This module develops upper and lower poset hook sizes (principal filter and principal ideal
cardinalities / subtree sizes) on types equipped with `≤`, preorders, and partial orders under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), formalized in 1-to-1
correspondence:

1. **Upper and lower hook sizes**: `Order.posetHookLength` ($h^+_P(u) = |\{v \in P \mid u \le v\}|$)
   and `Order.posetLowerHookLength` ($h^-_P(u) = |\{v \in P \mid v \le u\}|$), with bridges to
   `Fintype.card`, `Finset.filter`, `Set.Ici` / `Set.Iic`, `Finset.Ici` / `Finset.Iic`, and
   principal `UpperSet.Ici` / `LowerSet.Iic`.
2. **Duality, bounds, extremal elements, and double counting**: `OrderDual` symmetry
   (`Order.posetHookLength_orderDual`, `Order.posetLowerHookLength_orderDual`), positivity and
   cardinality bounds (`1 ≤ posetHookLength u ≤ Nat.card P`) on finite preorders, unit hook-size
   characterizations of maximal and minimal elements (`Order.posetHookLength_eq_one_iff_isMax`,
   `Order.posetLowerHookLength_eq_one_iff_isMin`), global extremum values (`⊥`, `⊤`), and the
   double-counting sum identity `Order.sum_posetLowerHookLength_eq_sum_posetHookLength`.
3. **Invariance, structural decompositions, and concrete witnesses**: invariance under `OrderIso`,
   binary and indexed disjoint unions (`⊕`, `Σ`), principal cones, and unique-extremum removal
   (`Order.posetHookLength_subtype_ne_of_forall_le`,
   `Order.prod_posetHookLength_eq_natCard_mul_prod_subtype_ne`, and duals), together with concrete
   `[Nontrivial]` evaluations.

## Main definitions

- `Order.posetHookLength`, `Order.posetLowerHookLength`: upper hook size `Nat.card {v : P // u ≤ v}`
  and lower hook size `Nat.card {v : P // v ≤ u}`.

## Main results

- `Order.posetHookLength_eq_natCard_upperSet_Ici`,
  `Order.posetLowerHookLength_eq_natCard_lowerSet_Iic`, `Order.posetHookLength_eq_card_Ici`,
  `Order.posetLowerHookLength_eq_card_Iic`: bridges to principal `UpperSet.Ici`, `LowerSet.Iic`,
  and locally finite `Finset.Ici` / `Finset.Iic`.
- `Order.posetHookLength_orderDual`, `Order.posetLowerHookLength_orderDual`,
  `Order.posetHookLength_pos`, `Order.posetLowerHookLength_pos`: order-duality and finite-preorder
  positivity bounds.
- `Order.posetHookLength_eq_one_iff_isMax`, `Order.posetLowerHookLength_eq_one_iff_isMin`: unit
  hook-size characterizations of maximal and minimal elements in partial orders.
- `Order.sum_posetLowerHookLength_eq_sum_posetHookLength`: double-counting identity equating total
  lower and upper hook sums on a finite carrier.
- `OrderIso.posetHookLength_apply`, `Order.posetHookLength_sum_inl`, `Order.posetHookLength_sigma`,
  `Order.posetHookLength_subtype_ge`, `Order.prod_posetHookLength_eq_natCard_mul_prod_subtype_ne`,
  `Order.prod_posetLowerHookLength_eq_natCard_mul_prod_subtype_ne`: invariance and product
  factorizations upon deleting a least or greatest element.
- `Order.posetHookLength_bool_prod_false_true`,
  `Order.exists_one_lt_posetHookLength_lt_natCard_nontrivial`,
  `Order.exists_one_lt_posetLowerHookLength_lt_natCard_nontrivial`: concrete `[Nontrivial]`
  interior-bound separation witnesses on `Bool × Bool`.

## References

- Anders Björner and Michelle L. Wachs, *q-Hook length formulas for forests*, Journal of
  Combinatorial Theory, Series A (1989), `doi:10.1016/0097-3165(89)90028-9`
- Donald E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed.,
  Addison-Wesley, 1998, ISBN `978-0-201-89685-5`, `Zbl 0883.68015`
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, ISBN `978-1-107-60262-5`
-/

public section

namespace Order

section LE

variable {P : Type*} [LE P]

/-- For `u : P` in a type equipped with `≤`, `Order.posetHookLength u` is the `Nat.card`
cardinality of `{v : P // u ≤ v}` (the upper hook or subtree size at `u`; `0` if infinite). -/
@[expose]
noncomputable def posetHookLength (u : P) : ℕ :=
  Nat.card {v : P // u ≤ v}

/-- `Order.posetHookLength u` unfolds to `Nat.card {v : P // u ≤ v}`. -/
@[grind =]
theorem posetHookLength_def (u : P) : posetHookLength u = Nat.card {v : P // u ≤ v} := rfl

/-- `Order.posetHookLength u` agrees with `Fintype.card {v : P // u ≤ v}`. -/
theorem posetHookLength_eq_card_subtype (u : P) [Fintype {v : P // u ≤ v}] :
    posetHookLength u = Fintype.card {v : P // u ≤ v} :=
  Nat.card_eq_fintype_card

/-- For `u : P` in a type equipped with `≤`, `Order.posetLowerHookLength u` is the `Nat.card`
cardinality of `{v : P // v ≤ u}` (the lower hook size at `u`; `0` if infinite). -/
@[expose]
noncomputable def posetLowerHookLength (u : P) : ℕ :=
  Nat.card {v : P // v ≤ u}

/-- `Order.posetLowerHookLength u` unfolds to `Nat.card {v : P // v ≤ u}`. -/
@[grind =]
theorem posetLowerHookLength_def (u : P) :
    posetLowerHookLength u = Nat.card {v : P // v ≤ u} := rfl

/-- `Order.posetLowerHookLength u` agrees with `Fintype.card {v : P // v ≤ u}`. -/
theorem posetLowerHookLength_eq_card_subtype (u : P) [Fintype {v : P // v ≤ u}] :
    posetLowerHookLength u = Fintype.card {v : P // v ≤ u} :=
  Nat.card_eq_fintype_card

/-- The upper hook size of `OrderDual.toDual u` in `Pᵒᵈ` equals `posetLowerHookLength u`. -/
@[simp]
theorem posetHookLength_orderDual (u : P) :
    posetHookLength (OrderDual.toDual u) = posetLowerHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨OrderDual.ofDual v.1, v.2⟩
      invFun := fun v ↦ ⟨OrderDual.toDual v.1, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The lower hook size of `OrderDual.toDual u` in `Pᵒᵈ` equals `posetHookLength u`. -/
@[simp]
theorem posetLowerHookLength_orderDual (u : P) :
    posetLowerHookLength (OrderDual.toDual u) = posetHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨OrderDual.ofDual v.1, v.2⟩
      invFun := fun v ↦ ⟨OrderDual.toDual v.1, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The upper hook size of `OrderDual.ofDual u` in `P` equals `posetLowerHookLength u`. -/
@[simp]
theorem posetHookLength_ofDual (u : Pᵒᵈ) :
    posetHookLength (OrderDual.ofDual u) = posetLowerHookLength u :=
  (posetLowerHookLength_orderDual (OrderDual.ofDual u)).symm

/-- The lower hook size of `OrderDual.ofDual u` in `P` equals `posetHookLength u`. -/
@[simp]
theorem posetLowerHookLength_ofDual (u : Pᵒᵈ) :
    posetLowerHookLength (OrderDual.ofDual u) = posetHookLength u :=
  (posetHookLength_orderDual (OrderDual.ofDual u)).symm

/-- If `r : P` satisfies `r ≤ x` for all `x : P`, then `posetHookLength r = Nat.card P`. -/
theorem posetHookLength_eq_natCard_of_forall_le {r : P} (hr : ∀ x : P, r ≤ x) :
    posetHookLength r = Nat.card P :=
  Nat.card_congr (Equiv.subtypeUnivEquiv hr)

/-- If `t : P` satisfies `x ≤ t` for all `x : P`, then `posetLowerHookLength t = Nat.card P`. -/
theorem posetLowerHookLength_eq_natCard_of_forall_ge {t : P} (ht : ∀ x : P, x ≤ t) :
    posetLowerHookLength t = Nat.card P :=
  Nat.card_congr (Equiv.subtypeUnivEquiv ht)

end LE

end Order

namespace OrderIso

section LE

variable {P Q : Type*} [LE P] [LE Q]

/-- Order isomorphisms preserve upper hook sizes. -/
@[simp, grind =]
theorem posetHookLength_apply (e : P ≃o Q) (u : P) :
    Order.posetHookLength (e u) = Order.posetHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨e.symm v.1, e.le_iff_le.mp (by simpa using v.2)⟩
      invFun := fun v ↦ ⟨e v.1, e.le_iff_le.mpr v.2⟩
      left_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      right_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1) }

/-- Order isomorphisms preserve lower hook sizes. -/
@[simp, grind =]
theorem posetLowerHookLength_apply (e : P ≃o Q) (u : P) :
    Order.posetLowerHookLength (e u) = Order.posetLowerHookLength u := by
  rw [← Order.posetHookLength_orderDual, ← Order.posetHookLength_orderDual]
  exact e.dual.posetHookLength_apply (OrderDual.toDual u)

end LE

end OrderIso

namespace Order

open Finset

section LE

variable {P Q : Type*} [LE P] [LE Q]

/-- In a disjoint sum `P ⊕ Q`, `posetHookLength (Sum.inl u)` equals `posetHookLength u`. -/
@[simp, grind =]
theorem posetHookLength_sum_inl (u : P) :
    posetHookLength (Sum.inl u : P ⊕ Q) = posetHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ by
        rcases v with ⟨x | _, h⟩
        · exact ⟨x, Sum.inl_le_inl_iff.mp h⟩
        · exact (Sum.not_inl_le_inr h).elim
      invFun := fun v ↦ ⟨Sum.inl v.1, Sum.inl_le_inl_iff.mpr v.2⟩
      left_inv := fun v ↦ by
        rcases v with ⟨_ | _, h⟩
        · rfl
        · exact (Sum.not_inl_le_inr h).elim
      right_inv := fun _ ↦ rfl }

/-- In a disjoint sum `P ⊕ Q`, `posetHookLength (Sum.inr u)` equals `posetHookLength u`. -/
@[simp, grind =]
theorem posetHookLength_sum_inr (u : Q) :
    posetHookLength (Sum.inr u : P ⊕ Q) = posetHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ by
        rcases v with ⟨_ | x, h⟩
        · exact (Sum.not_inr_le_inl h).elim
        · exact ⟨x, Sum.inr_le_inr_iff.mp h⟩
      invFun := fun v ↦ ⟨Sum.inr v.1, Sum.inr_le_inr_iff.mpr v.2⟩
      left_inv := fun v ↦ by
        rcases v with ⟨_ | _, h⟩
        · exact (Sum.not_inr_le_inl h).elim
        · rfl
      right_inv := fun _ ↦ rfl }

/-- In a disjoint sum `P ⊕ Q`, `posetLowerHookLength (Sum.inl u)` equals
`posetLowerHookLength u`. -/
@[simp, grind =]
theorem posetLowerHookLength_sum_inl (u : P) :
    posetLowerHookLength (Sum.inl u : P ⊕ Q) = posetLowerHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ by
        rcases v with ⟨x | _, h⟩
        · exact ⟨x, Sum.inl_le_inl_iff.mp h⟩
        · exact (Sum.not_inr_le_inl h).elim
      invFun := fun v ↦ ⟨Sum.inl v.1, Sum.inl_le_inl_iff.mpr v.2⟩
      left_inv := fun v ↦ by
        rcases v with ⟨_ | _, h⟩
        · rfl
        · exact (Sum.not_inr_le_inl h).elim
      right_inv := fun _ ↦ rfl }

/-- In a disjoint sum `P ⊕ Q`, `posetLowerHookLength (Sum.inr u)` equals
`posetLowerHookLength u`. -/
@[simp, grind =]
theorem posetLowerHookLength_sum_inr (u : Q) :
    posetLowerHookLength (Sum.inr u : P ⊕ Q) = posetLowerHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦ by
        rcases v with ⟨_ | x, h⟩
        · exact (Sum.not_inl_le_inr h).elim
        · exact ⟨x, Sum.inr_le_inr_iff.mp h⟩
      invFun := fun v ↦ ⟨Sum.inr v.1, Sum.inr_le_inr_iff.mpr v.2⟩
      left_inv := fun v ↦ by
        rcases v with ⟨_ | _, h⟩
        · exact (Sum.not_inl_le_inr h).elim
        · rfl
      right_inv := fun _ ↦ rfl }

end LE

section OrderBotTop

/-- The upper hook size of `⊥` in a type with `≤` and bottom element is `Nat.card P`. -/
@[simp, grind =]
theorem posetHookLength_bot (P : Type*) [LE P] [OrderBot P] :
    posetHookLength (⊥ : P) = Nat.card P :=
  posetHookLength_eq_natCard_of_forall_le fun _ ↦ bot_le

/-- The lower hook size of `⊤` in a type with `≤` and top element is `Nat.card P`. -/
@[simp, grind =]
theorem posetLowerHookLength_top (P : Type*) [LE P] [OrderTop P] :
    posetLowerHookLength (⊤ : P) = Nat.card P :=
  posetLowerHookLength_eq_natCard_of_forall_ge fun _ ↦ le_top

end OrderBotTop

section Sigma

variable {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)]

/-- In an indexed disjoint union `Σ j, P j`, the upper hook size of `⟨i, u⟩` equals
`posetHookLength u` in the fiber `P i`. -/
@[simp]
theorem posetHookLength_sigma (i : ι) (u : P i) :
    posetHookLength (⟨i, u⟩ : Σ j, P j) = posetHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦
        have heq : i = v.1.1 := (Sigma.le_def.mp v.2).1
        ⟨heq ▸ v.1.2, by rcases v with ⟨⟨_, _⟩, _, _, _, hle⟩; exact hle⟩
      invFun := fun v ↦ ⟨⟨i, v.1⟩, Sigma.mk_le_mk_iff.mpr v.2⟩
      left_inv := fun v ↦ by rcases v with ⟨⟨_, _⟩, _, _, _, _⟩; rfl
      right_inv := fun _ ↦ rfl }

/-- In an indexed disjoint union `Σ j, P j`, the lower hook size of `⟨i, u⟩` equals
`posetLowerHookLength u` in the fiber `P i`. -/
@[simp]
theorem posetLowerHookLength_sigma (i : ι) (u : P i) :
    posetLowerHookLength (⟨i, u⟩ : Σ j, P j) = posetLowerHookLength u :=
  Nat.card_congr
    { toFun := fun v ↦
        have heq : v.1.1 = i := (Sigma.le_def.mp v.2).1
        ⟨heq ▸ v.1.2, by rcases v with ⟨⟨_, _⟩, _, _, _, hle⟩; exact hle⟩
      invFun := fun v ↦ ⟨⟨i, v.1⟩, Sigma.mk_le_mk_iff.mpr v.2⟩
      left_inv := fun v ↦ by rcases v with ⟨⟨_, _⟩, _, _, _, _⟩; rfl
      right_inv := fun _ ↦ rfl }

end Sigma

section FiniteLE

/-- On a finite type `P` equipped with `≤`, `posetHookLength u ≤ Nat.card P`. -/
theorem posetHookLength_le_natCard {P : Type*} [LE P] [Finite P] (u : P) :
    posetHookLength u ≤ Nat.card P :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- On a `Fintype` `P` equipped with `≤`, `posetHookLength u ≤ Fintype.card P`. -/
theorem posetHookLength_le_card {P : Type*} [LE P] [Fintype P] (u : P) :
    posetHookLength u ≤ Fintype.card P := by
  rw [← Nat.card_eq_fintype_card]
  exact posetHookLength_le_natCard u

/-- On a finite type `P` equipped with `≤`, `posetLowerHookLength u ≤ Nat.card P`. -/
theorem posetLowerHookLength_le_natCard {P : Type*} [LE P] [Finite P] (u : P) :
    posetLowerHookLength u ≤ Nat.card P :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- On a `Fintype` `P` equipped with `≤`, `posetLowerHookLength u ≤ Fintype.card P`. -/
theorem posetLowerHookLength_le_card {P : Type*} [LE P] [Fintype P] (u : P) :
    posetLowerHookLength u ≤ Fintype.card P := by
  rw [← Nat.card_eq_fintype_card]
  exact posetLowerHookLength_le_natCard u

/-- On a `Fintype` `P` with decidable `≤`, `posetHookLength u` equals
`#(univ.filter (fun v ↦ u ≤ v))`. -/
theorem posetHookLength_eq_card_filter {P : Type*} [LE P] [Fintype P]
    [DecidableRel (α := P) (· ≤ ·)] (u : P) :
    posetHookLength u = #(univ.filter (fun v : P ↦ u ≤ v)) := by
  rw [posetHookLength_eq_card_subtype, Fintype.card_subtype]

/-- On a `Fintype` `P` with decidable `≤`, `posetLowerHookLength u` equals
`#(univ.filter (fun v ↦ v ≤ u))`. -/
theorem posetLowerHookLength_eq_card_filter {P : Type*} [LE P] [Fintype P]
    [DecidableRel (α := P) (· ≤ ·)] (u : P) :
    posetLowerHookLength u = #(univ.filter (fun v : P ↦ v ≤ u)) := by
  rw [posetLowerHookLength_eq_card_subtype, Fintype.card_subtype]

/-- Double counting comparable pairs `{(x, y) ∈ P × P | x ≤ y}` equates the sum of lower hook sizes
and the sum of upper hook sizes across any `Fintype` `P` equipped with `≤`. -/
theorem sum_posetLowerHookLength_eq_sum_posetHookLength (P : Type*) [LE P] [Fintype P] :
    (∑ u : P, posetLowerHookLength u) = ∑ u : P, posetHookLength u := by
  classical
  simp only [posetLowerHookLength_eq_card_filter, posetHookLength_eq_card_filter, card_filter]
  exact Finset.sum_comm

end FiniteLE

section Preorder

variable {P : Type*} [Preorder P]

/-- `Order.posetHookLength u` equals `Nat.card (Set.Ici u)`. -/
theorem posetHookLength_eq_natCard_Ici (u : P) : posetHookLength u = Nat.card (Set.Ici u) := rfl

/-- `Order.posetHookLength u` equals `Nat.card (UpperSet.Ici u)` for the principal upper set
generated by `u`. -/
theorem posetHookLength_eq_natCard_upperSet_Ici (u : P) :
    posetHookLength u = Nat.card (UpperSet.Ici u) := rfl

/-- `Order.posetHookLength u` equals `#(Finset.Ici u)` when `P` is locally finite above. -/
theorem posetHookLength_eq_card_Ici [LocallyFiniteOrderTop P] (u : P) :
    posetHookLength u = #(Finset.Ici u) := by
  rw [posetHookLength_eq_natCard_Ici, Nat.card_eq_fintype_card, Fintype.card_Ici]

/-- `Order.posetLowerHookLength u` equals `Nat.card (Set.Iic u)`. -/
theorem posetLowerHookLength_eq_natCard_Iic (u : P) :
    posetLowerHookLength u = Nat.card (Set.Iic u) := rfl

/-- `Order.posetLowerHookLength u` equals `Nat.card (LowerSet.Iic u)` for the principal lower set
generated by `u`. -/
theorem posetLowerHookLength_eq_natCard_lowerSet_Iic (u : P) :
    posetLowerHookLength u = Nat.card (LowerSet.Iic u) := rfl

/-- `Order.posetLowerHookLength u` equals `#(Finset.Iic u)` when `P` is locally finite below. -/
theorem posetLowerHookLength_eq_card_Iic [LocallyFiniteOrderBot P] (u : P) :
    posetLowerHookLength u = #(Finset.Iic u) := by
  rw [posetLowerHookLength_eq_natCard_Iic, Nat.card_eq_fintype_card, Fintype.card_Iic]

/-- For `u : {x : P // r ≤ x}` in a principal upper cone of a preorder `P`, the upper hook size of
`u` in `{x : P // r ≤ x}` equals `posetHookLength (u : P)` in `P`. -/
@[simp, grind =]
theorem posetHookLength_subtype_ge {r : P} (u : {x : P // r ≤ x}) :
    posetHookLength u = posetHookLength (u : P) :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun v ↦ ⟨⟨v.1, u.2.trans v.2⟩, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- For `u : {x : P // x ≤ t}` in a principal lower cone of a preorder `P`, the lower hook size of
`u` in `{x : P // x ≤ t}` equals `posetLowerHookLength (u : P)` in `P`. -/
@[simp, grind =]
theorem posetLowerHookLength_subtype_le {t : P} (u : {x : P // x ≤ t}) :
    posetLowerHookLength u = posetLowerHookLength (u : P) :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.trans u.2⟩, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end Preorder

section FinitePreorder

variable {P : Type*} [Preorder P] [Finite P]

/-- Every element of a finite preorder has positive upper hook size. -/
theorem posetHookLength_pos (u : P) :
    0 < posetHookLength u := by
  rw [posetHookLength_def]
  have : Nonempty {v : P // u ≤ v} := ⟨⟨u, le_rfl⟩⟩
  exact Nat.card_pos

/-- Every element of a finite preorder has upper hook size at least `1`. -/
theorem one_le_posetHookLength (u : P) : 1 ≤ posetHookLength u := posetHookLength_pos u

/-- Every element of a finite preorder has nonzero upper hook size. -/
theorem posetHookLength_ne_zero (u : P) : posetHookLength u ≠ 0 := (posetHookLength_pos u).ne'

/-- Every element of a finite preorder has positive lower hook size. -/
theorem posetLowerHookLength_pos (u : P) :
    0 < posetLowerHookLength u := by
  rw [← posetHookLength_orderDual]
  exact posetHookLength_pos (OrderDual.toDual u)

/-- Every element of a finite preorder has lower hook size at least `1`. -/
theorem one_le_posetLowerHookLength (u : P) : 1 ≤ posetLowerHookLength u :=
  posetLowerHookLength_pos u

/-- Every element of a finite preorder has nonzero lower hook size. -/
theorem posetLowerHookLength_ne_zero (u : P) : posetLowerHookLength u ≠ 0 :=
  (posetLowerHookLength_pos u).ne'

end FinitePreorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- In a partial order `P`, `posetHookLength u = 1` if and only if `u` is maximal in `P`. -/
@[simp, grind =]
theorem posetHookLength_eq_one_iff_isMax {u : P} :
    posetHookLength u = 1 ↔ IsMax u := by
  rw [posetHookLength_def, Nat.card_eq_one_iff_exists]
  refine ⟨fun ⟨a, ha⟩ v huv ↦ ?_,
    fun hu ↦ ⟨⟨u, le_rfl⟩, fun v ↦ Subtype.ext (le_antisymm (hu v.2) v.2)⟩⟩
  have h₁ : (⟨u, le_rfl⟩ : {v : P // u ≤ v}) = a := ha _
  have h₂ : (⟨v, huv⟩ : {v : P // u ≤ v}) = a := ha _
  exact (congrArg Subtype.val (h₂.trans h₁.symm)).le

/-- In a partial order `P`, `posetLowerHookLength r = 1` if and only if `r` is minimal in `P`. -/
@[simp, grind =]
theorem posetLowerHookLength_eq_one_iff_isMin {r : P} :
    posetLowerHookLength r = 1 ↔ IsMin r := by
  rw [← posetHookLength_orderDual, posetHookLength_eq_one_iff_isMax, isMax_toDual_iff]

/-- If `r : P` satisfies `r ≤ x` for all `x : P` in a partial order `P`, then for every `u ≠ r`
the upper hook size of `u` in `{x : P // x ≠ r}` equals `posetHookLength (u : P)` in `P`. -/
theorem posetHookLength_subtype_ne_of_forall_le {r : P} (hr : ∀ x : P, r ≤ x)
    (u : {x : P // x ≠ r}) :
    posetHookLength u = posetHookLength (u : P) :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun v ↦ ⟨⟨v.1, fun hvr ↦ u.2 (le_antisymm (v.2.trans_eq hvr) (hr u.1))⟩, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- If `t : P` satisfies `x ≤ t` for all `x : P` in a partial order `P`, then for every `u ≠ t`
the lower hook size of `u` in `{x : P // x ≠ t}` equals `posetLowerHookLength (u : P)` in `P`. -/
theorem posetLowerHookLength_subtype_ne_of_forall_ge {t : P} (ht : ∀ x : P, x ≤ t)
    (u : {x : P // x ≠ t}) :
    posetLowerHookLength u = posetLowerHookLength (u : P) :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun v ↦
        ⟨⟨v.1, fun hvt ↦ u.2 (le_antisymm (ht u.1) (hvt.symm.le.trans v.2))⟩, v.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end PartialOrder

section FintypePartialOrder

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- In a `Fintype` partial order `P` with a least element `r`, the product of upper hook sizes on
`P` equals `Nat.card P` times the product of upper hook sizes on `{x : P // x ≠ r}`. -/
theorem prod_posetHookLength_eq_natCard_mul_prod_subtype_ne {r : P} (hr : ∀ x : P, r ≤ x)
    [inst : Fintype {x : P // x ≠ r}] :
    (∏ u : P, posetHookLength u) =
      Nat.card P * ∏ u : {x : P // x ≠ r}, posetHookLength u := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype fun x ↦ x ≠ r),
    Fintype.prod_eq_mul_prod_subtype_ne posetHookLength r,
    posetHookLength_eq_natCard_of_forall_le hr]
  congr 1
  exact Finset.prod_congr rfl fun u _ ↦ (posetHookLength_subtype_ne_of_forall_le hr u).symm

/-- In a `Fintype` partial order `P` with a greatest element `t`, the product of lower hook sizes
on `P` equals `Nat.card P` times the product of lower hook sizes on `{x : P // x ≠ t}`. -/
theorem prod_posetLowerHookLength_eq_natCard_mul_prod_subtype_ne {t : P} (ht : ∀ x : P, x ≤ t)
    [inst : Fintype {x : P // x ≠ t}] :
    (∏ u : P, posetLowerHookLength u) =
      Nat.card P * ∏ u : {x : P // x ≠ t}, posetLowerHookLength u := by
  classical
  rw [Subsingleton.elim inst (Subtype.fintype fun x ↦ x ≠ t),
    Fintype.prod_eq_mul_prod_subtype_ne posetLowerHookLength t,
    posetLowerHookLength_eq_natCard_of_forall_ge ht]
  congr 1
  exact Finset.prod_congr rfl fun u _ ↦ (posetLowerHookLength_subtype_ne_of_forall_ge ht u).symm

end FintypePartialOrder

section SeparationWitnesses

/-- In the 4-element product poset `Bool × Bool`, the element `(false, true)` has upper cone
`{(false, true), (true, true)}` of cardinality `2`. -/
theorem posetHookLength_bool_prod_false_true :
    posetHookLength ((false, true) : Bool × Bool) = 2 := by
  rw [posetHookLength_eq_card_filter]
  decide

/-- Non-vacuity and strict interior-bound witness: there exists a nontrivial finite partial order
containing an element with `1 < posetHookLength u < Nat.card P`. -/
theorem exists_one_lt_posetHookLength_lt_natCard_nontrivial :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nontrivial P) (u : P),
      1 < posetHookLength u ∧ posetHookLength u < Nat.card P := by
  refine ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, (false, true), ?_, ?_⟩
  · rw [posetHookLength_bool_prod_false_true]
    omega
  · rw [posetHookLength_bool_prod_false_true, Nat.card_eq_fintype_card]
    have hcard : Fintype.card (Bool × Bool) = 4 := by decide
    omega

/-- Non-vacuity and strict interior-bound witness for lower hook sizes: there exists a nontrivial
finite partial order containing an element with `1 < posetLowerHookLength u < Nat.card P`. -/
theorem exists_one_lt_posetLowerHookLength_lt_natCard_nontrivial :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (_ : Nontrivial P) (u : P),
      1 < posetLowerHookLength u ∧ posetLowerHookLength u < Nat.card P := by
  obtain ⟨P, _, _, _, u, hgt, hlt⟩ := exists_one_lt_posetHookLength_lt_natCard_nontrivial
  refine ⟨Pᵒᵈ, inferInstance, inferInstance, inferInstance, OrderDual.toDual u, ?_, ?_⟩
  · rwa [posetLowerHookLength_orderDual]
  · rwa [posetLowerHookLength_orderDual, Nat.card_congr OrderDual.ofDual]

end SeparationWitnesses

end Order
