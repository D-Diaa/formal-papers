/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Circular.BasepointCut
public import PaperLib.Order.Circular.Defs

import Mathlib.Basic.Finite.Sum

/-!
# Pancake Merging and Open-Interval Cutting of Circular Orders

Puncturing two circularly ordered sets $C_1$ and $C_2$ at chosen basepoints $x \in C_1$ and
$y \in C_2$ and concatenating their basepoint-cut linear orders defines the *pancake merge*
`PaperLib.Order.Circular.PancakeMerge C₁ C₂ x y`. This module establishes that pancake merging
equips the punctured disjoint union $(C_1 \setminus \{x\}) \sqcup (C_2 \setminus \{y\})$ with a
canonical total cyclic order and `CircularOrder`, proves symmetry and four-block associativity of
pancake merging up to `CircleOrderEquiv`, constructs the mutually inverse circular order
equivalences between open-interval cutting of $C \setminus \{u, v\}$ along distinct points
$u \neq v$ and pancake merging of the pointed half-open arcs $\{u\} \cup (u, v)_{\mathrm{cyc}}$
and $\{v\} \cup (v, u)_{\mathrm{cyc}}$, and exhibits concrete `Fin 3` nontriviality and betweenness
witnesses.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Circular.PancakeMerge`, `PaperLib.Order.Circular.PancakeMerge.ofSum`,
  `PaperLib.Order.Circular.PancakeMerge.inl`, `PaperLib.Order.Circular.PancakeMerge.inr`,
  `PaperLib.Order.Circular.PancakeMerge.equivSum`: carrier, summand inclusions, and disjoint-sum
  equivalence for the punctured disjoint union $(C_1 \setminus \{x\}) \sqcup (C_2 \setminus \{y\})$.
* `PaperLib.Order.Circular.pancakeMergeCutLE`, `PaperLib.Order.Circular.PancakeMerge.instBtw`,
  `PaperLib.Order.Circular.PancakeMerge.instSBtw`,
  `PaperLib.Order.Circular.PancakeMerge.instCircularOrder`: concatenated cut relation, cyclic
  betweenness, and induced `CircularOrder` on `PancakeMerge`.
* `PaperLib.Order.Circular.pancakeMergeSymmEquiv`: symmetry circular order equivalence swapping the
  two punctured summands.
* `PaperLib.Order.Circular.pancakeMergeAssocUnderlyingEquiv`,
  `PaperLib.Order.Circular.pancakeMergeAssocEquiv`: associativity circular order equivalence for
  distinct merging basepoints $y \neq c$ in the middle circle $C_2$.
* `PaperLib.Order.Circular.pancakeCutEquiv`, `PaperLib.Order.Circular.pointedOpenArcEquiv`,
  `PaperLib.Order.Circular.pancakeMergeCutUnderlyingEquiv`,
  `PaperLib.Order.Circular.pancakeMergeCutEquiv`,
  `PaperLib.Order.Circular.pancakeCutMergeEquiv`: open-interval cutting bijections and mutually
  inverse circular order equivalences between pancake merging of pointed arcs and
  $C \setminus \{u, v\}$.

## Main results

* `PaperLib.Order.Circular.PancakeMerge.isTotalCyclicOrder_btw`: `Btw.btw` on `PancakeMerge`
  satisfies `IsTotalCyclicOrder`.
* `PaperLib.Order.Circular.preservesCyclicOrder_pancakeMergeAssocUnderlyingEquiv`: the
  four-block reassociation bijection preserves cyclic betweenness.
* `PaperLib.Order.Circular.disjoint_cIoo_cIoo`,
  `PaperLib.Order.Circular.cIoo_union_cIoo_eq_compl_pair`,
  `PaperLib.Order.Circular.sbtw_or_sbtw_of_ne`: disjointness and coverage of complementary open
  circular intervals for distinct points $u \neq v$.
* `PaperLib.Order.Circular.preservesCyclicOrder_pancakeMergeCutUnderlyingEquiv`: open-interval
  cutting and merging of pointed arcs preserves cyclic betweenness.
* `PaperLib.Order.Circular.pancakeMerge_finThree_nontrivial`,
  `PaperLib.Order.Circular.pancakeMergeCutLE_finThree_inl_two_inr_one`,
  `PaperLib.Order.Circular.not_pancakeMergeCutLE_finThree_inr_one_inl_two`,
  `PaperLib.Order.Circular.btw_pancakeMerge_finThree`,
  `PaperLib.Order.Circular.not_btw_pancakeMerge_finThree`,
  `PaperLib.Order.Circular.sbtw_pancakeMerge_finThree`,
  `PaperLib.Order.Circular.not_sbtw_pancakeMerge_finThree`: concrete `Nontrivial`, cut-order,
  and cyclic-betweenness witnesses on `PancakeMerge (Fin 3) (Fin 3) 0 0`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 2, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, Ch. I,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

cyclic order, circular order, pancake merge, open interval, circular surgery
-/

namespace PaperLib.Order.Circular

public section

open _root_.Order.Circular

section PancakeMergeOrder

/-- Carrier of the *pancake merging* $(C_1 \setminus \{x\}) \sqcup (C_2 \setminus \{y\})$ of two
circularly ordered sets $C_1$ and $C_2$ along distinguished basepoints $x \in C_1$ and
$y \in C_2$. -/
@[ext]
structure PancakeMerge (C₁ C₂ : Type*) (x : C₁) (y : C₂) where
  /-- Underlying element of the punctured disjoint union
  $\{a \in C_1 \mid a \neq x\} \oplus \{b \in C_2 \mid b \neq y\}$. -/
  toSum : {a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}

namespace PancakeMerge

/-- Projecting `toSum` from a `PancakeMerge.mk` recovers the underlying sum element. -/
@[simp]
lemma mk_toSum {C₁ C₂ : Type*} {x : C₁} {y : C₂}
    (s : {a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}) :
    (PancakeMerge.mk s).toSum = s := rfl

/-- Wraps an element of $\{a \in C_1 \mid a \neq x\} \oplus \{b \in C_2 \mid b \neq y\}$ into
`PancakeMerge`. -/
@[expose]
def ofSum {C₁ C₂ : Type*} (x : C₁) (y : C₂) (s : {a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}) :
    PancakeMerge C₁ C₂ x y := ⟨s⟩

/-- Definitional unfolding of `PancakeMerge.ofSum`. -/
lemma ofSum_def {C₁ C₂ : Type*} (x : C₁) (y : C₂) : ofSum x y = PancakeMerge.mk := rfl

/-- Projecting `toSum` after `ofSum` recovers the underlying sum element. -/
@[simp, grind =]
lemma toSum_ofSum {C₁ C₂ : Type*} (x : C₁) (y : C₂)
    (s : {a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}) :
    (ofSum x y s).toSum = s := rfl

/-- Wrapping `z.toSum` via `ofSum` recovers `z`. -/
@[simp, grind =]
lemma ofSum_toSum {C₁ C₂ : Type*} {x : C₁} {y : C₂} (z : PancakeMerge C₁ C₂ x y) :
    ofSum x y z.toSum = z := rfl

/-- Left inclusion $\{a \in C_1 \mid a \neq x\} \to \mathrm{PancakeMerge}\,C_1\,C_2\,x\,y$. -/
@[expose]
def inl {C₁ C₂ : Type*} (x : C₁) (y : C₂) (a : {a : C₁ // a ≠ x}) :
    PancakeMerge C₁ C₂ x y := ⟨.inl a⟩

/-- Right inclusion $\{b \in C_2 \mid b \neq y\} \to \mathrm{PancakeMerge}\,C_1\,C_2\,x\,y$. -/
@[expose]
def inr {C₁ C₂ : Type*} (x : C₁) (y : C₂) (b : {b : C₂ // b ≠ y}) :
    PancakeMerge C₁ C₂ x y := ⟨.inr b⟩

/-- Definitional unfolding of `PancakeMerge.inl`. -/
lemma inl_def {C₁ C₂ : Type*} (x : C₁) (y : C₂) : inl x y = fun a ↦ ⟨.inl a⟩ := rfl

/-- Definitional unfolding of `PancakeMerge.inr`. -/
lemma inr_def {C₁ C₂ : Type*} (x : C₁) (y : C₂) : inr x y = fun b ↦ ⟨.inr b⟩ := rfl

/-- The underlying sum element of `PancakeMerge.inl x y a` is `Sum.inl a`. -/
@[simp, grind =]
lemma toSum_inl {C₁ C₂ : Type*} (x : C₁) (y : C₂) (a : {a : C₁ // a ≠ x}) :
    (inl x y a).toSum = .inl a := rfl

/-- The underlying sum element of `PancakeMerge.inr x y b` is `Sum.inr b`. -/
@[simp, grind =]
lemma toSum_inr {C₁ C₂ : Type*} (x : C₁) (y : C₂) (b : {b : C₂ // b ≠ y}) :
    (inr x y b).toSum = .inr b := rfl

/-- Canonical bijection between `PancakeMerge` and the punctured disjoint union
$\{a \in C_1 \mid a \neq x\} \oplus \{b \in C_2 \mid b \neq y\}$. -/
@[expose]
def equivSum (C₁ C₂ : Type*) (x : C₁) (y : C₂) :
    PancakeMerge C₁ C₂ x y ≃ ({a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}) where
  toFun := toSum
  invFun := ofSum x y
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `PancakeMerge.equivSum`. -/
lemma equivSum_def (C₁ C₂ : Type*) (x : C₁) (y : C₂) :
    equivSum C₁ C₂ x y = ⟨toSum, ofSum x y, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluating `PancakeMerge.equivSum` returns the underlying sum element `z.toSum`. -/
@[simp, grind =]
lemma equivSum_apply {C₁ C₂ : Type*} {x : C₁} {y : C₂} (z : PancakeMerge C₁ C₂ x y) :
    equivSum C₁ C₂ x y z = z.toSum := rfl

/-- Evaluating the inverse of `PancakeMerge.equivSum` wraps `s` via `ofSum`. -/
@[simp, grind =]
lemma equivSum_symm_apply {C₁ C₂ : Type*} {x : C₁} {y : C₂}
    (s : {a : C₁ // a ≠ x} ⊕ {b : C₂ // b ≠ y}) :
    (equivSum C₁ C₂ x y).symm s = ofSum x y s := rfl

/-- `Finite` instance on `PancakeMerge` when both summand carriers are finite. -/
instance instFinite {C₁ C₂ : Type*} [Finite C₁] [Finite C₂] (x : C₁) (y : C₂) :
    Finite (PancakeMerge C₁ C₂ x y) :=
  Finite.of_equiv _ (equivSum C₁ C₂ x y).symm

/-- `Nontrivial` instance on `PancakeMerge C₁ C₂ x y` whenever both $C_1$ and $C_2$ are
nontrivial, since each punctured summand contains at least one element and left and right
summand inclusions are disjoint. -/
instance instNontrivial {C₁ C₂ : Type*} [Nontrivial C₁] [Nontrivial C₂] {x : C₁} {y : C₂} :
    Nontrivial (PancakeMerge C₁ C₂ x y) := by
  obtain ⟨a, ha⟩ := exists_ne x
  obtain ⟨b, hb⟩ := exists_ne y
  exact ⟨inl x y ⟨a, ha⟩, inr x y ⟨b, hb⟩, fun h ↦ Sum.inl_ne_inr (congrArg toSum h)⟩

end PancakeMerge

/-- Concatenated cut linear order relation on `PancakeMerge`, ordering $C_1 \setminus \{x\}$ by
`cutLE x`, ordering $C_2 \setminus \{y\}$ by `cutLE y`, and placing every element of
$C_1 \setminus \{x\}$ strictly below every element of $C_2 \setminus \{y\}$. -/
@[expose]
def pancakeMergeCutLE {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) (u v : PancakeMerge C₁ C₂ x y) : Prop :=
  match u.toSum, v.toSum with
  | .inl a, .inl a' => cutLE x a.1 a'.1
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr b, .inr b' => cutLE y b.1 b'.1

/-- Definitional unfolding of `pancakeMergeCutLE`. -/
lemma pancakeMergeCutLE_def {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) :
    pancakeMergeCutLE x y = fun u v ↦ match u.toSum, v.toSum with
      | .inl a, .inl a' => cutLE x a.1 a'.1
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False
      | .inr b, .inr b' => cutLE y b.1 b'.1 := rfl

/-- On two left-summand elements, `pancakeMergeCutLE x y` reduces to `cutLE x`. -/
@[simp, grind =]
lemma pancakeMergeCutLE_inl_inl {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    {x : C₁} {y : C₂} {a a' : {a : C₁ // a ≠ x}} :
    pancakeMergeCutLE x y (.inl x y a) (.inl x y a') ↔ cutLE x a.1 a'.1 := Iff.rfl

/-- Every left-summand element precedes every right-summand element in `pancakeMergeCutLE`. -/
@[simp, grind =]
lemma pancakeMergeCutLE_inl_inr {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    {x : C₁} {y : C₂} {a : {a : C₁ // a ≠ x}} {b : {b : C₂ // b ≠ y}} :
    pancakeMergeCutLE x y (.inl x y a) (.inr x y b) ↔ True := Iff.rfl

/-- No right-summand element precedes a left-summand element in `pancakeMergeCutLE`. -/
@[simp, grind =]
lemma pancakeMergeCutLE_inr_inl {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    {x : C₁} {y : C₂} {b : {b : C₂ // b ≠ y}} {a : {a : C₁ // a ≠ x}} :
    pancakeMergeCutLE x y (.inr x y b) (.inl x y a) ↔ False := Iff.rfl

/-- On two right-summand elements, `pancakeMergeCutLE x y` reduces to `cutLE y`. -/
@[simp, grind =]
lemma pancakeMergeCutLE_inr_inr {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    {x : C₁} {y : C₂} {b b' : {b : C₂ // b ≠ y}} :
    pancakeMergeCutLE x y (.inr x y b) (.inr x y b') ↔ cutLE y b.1 b'.1 := Iff.rfl

private def pancakeMergeCutEmbed {C₁ C₂ : Type*} (x : C₁) (y : C₂)
    (z : PancakeMerge C₁ C₂ x y) : BasepointCut x ⊕ₗ BasepointCut y :=
  toLex (Sum.map (fun a : {a : C₁ // a ≠ x} ↦ BasepointCut.ofCut x a.1)
    (fun b : {b : C₂ // b ≠ y} ↦ BasepointCut.ofCut y b.1) z.toSum)

private lemma pancakeMergeCutEmbed_injective {C₁ C₂ : Type*} (x : C₁) (y : C₂) :
    Function.Injective (pancakeMergeCutEmbed x y) := by
  rintro ⟨a | b⟩ ⟨a' | b'⟩ h
  · have h' := congrArg BasepointCut.toVal (Sum.inl.inj (toLex.injective h))
    exact PancakeMerge.ext (congrArg Sum.inl (Subtype.ext h'))
  · exact absurd (toLex.injective h) Sum.inl_ne_inr
  · exact absurd (toLex.injective h) Sum.inr_ne_inl
  · have h' := congrArg BasepointCut.toVal (Sum.inr.inj (toLex.injective h))
    exact PancakeMerge.ext (congrArg Sum.inr (Subtype.ext h'))

private lemma pancakeMergeCutLE_iff_embed {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) (u v : PancakeMerge C₁ C₂ x y) :
    pancakeMergeCutLE x y u v ↔ pancakeMergeCutEmbed x y u ≤ pancakeMergeCutEmbed x y v := by
  rcases u with ⟨a | b⟩ <;> rcases v with ⟨a' | b'⟩ <;>
    simp [pancakeMergeCutLE, pancakeMergeCutEmbed]

namespace PancakeMerge

/-- Non-strict cyclic betweenness `Btw` on `PancakeMerge`, defined by the cyclic chain condition
of `pancakeMergeCutLE`. -/
instance instBtw {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) : Btw (PancakeMerge C₁ C₂ x y) where
  btw u v w :=
    (pancakeMergeCutLE x y u v ∧ pancakeMergeCutLE x y v w) ∨
    (pancakeMergeCutLE x y v w ∧ pancakeMergeCutLE x y w u) ∨
    (pancakeMergeCutLE x y w u ∧ pancakeMergeCutLE x y u v)

/-- Strict cyclic betweenness `SBtw` on `PancakeMerge`. -/
instance instSBtw {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) : SBtw (PancakeMerge C₁ C₂ x y) where
  sbtw u v w := btw u v w ∧ ¬ btw w v u

/-- Explicit characterization of `Btw.btw` on `PancakeMerge` in terms of `pancakeMergeCutLE`. -/
@[grind =]
lemma btw_iff {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    {x : C₁} {y : C₂} {u v w : PancakeMerge C₁ C₂ x y} :
    btw u v w ↔
      (pancakeMergeCutLE x y u v ∧ pancakeMergeCutLE x y v w) ∨
      (pancakeMergeCutLE x y v w ∧ pancakeMergeCutLE x y w u) ∨
      (pancakeMergeCutLE x y w u ∧ pancakeMergeCutLE x y u v) := Iff.rfl

/-- `Btw.btw` on `PancakeMerge` satisfies `IsTotalCyclicOrder`. -/
theorem isTotalCyclicOrder_btw {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) : IsTotalCyclicOrder (Btw.btw (α := PancakeMerge C₁ C₂ x y)) := by
  have heq : Btw.btw (α := PancakeMerge C₁ C₂ x y) =
      comapRel (pancakeMergeCutEmbed x y) linearToCyclicRel := by
    ext u v w
    simp only [btw_iff, comapRel_iff, linearToCyclicRel_iff, pancakeMergeCutLE_iff_embed]
  rw [heq]
  exact (linearToCyclicRel_isTotalCyclicOrder
    (BasepointCut x ⊕ₗ BasepointCut y)).comap (pancakeMergeCutEmbed_injective x y)

/-- Canonical `CircularOrder` on `PancakeMerge` induced by cutting $C_1$ at $x$ and $C_2$ at $y$
and concatenating the resulting punctured linear orders. -/
instance instCircularOrder {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) : CircularOrder (PancakeMerge C₁ C₂ x y) where
  btw_refl := (isTotalCyclicOrder_btw x y).toCircularOrder.btw_refl
  btw_cyclic_left := (isTotalCyclicOrder_btw x y).toCircularOrder.btw_cyclic_left
  sbtw_iff_btw_not_btw := Iff.rfl
  sbtw_trans_left := (isTotalCyclicOrder_btw x y).toCircularOrder.sbtw_trans_left
  btw_antisymm := (isTotalCyclicOrder_btw x y).toCircularOrder.btw_antisymm
  btw_total := (isTotalCyclicOrder_btw x y).toCircularOrder.btw_total

end PancakeMerge

/-- Symmetry `CircleOrderEquiv` of pancake merging: swapping the two punctured summands defines a
canonical circular order equivalence between `PancakeMerge C₁ C₂ x y` and
`PancakeMerge C₂ C₁ y x`. -/
@[expose]
def pancakeMergeSymmEquiv {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) : CircleOrderEquiv (PancakeMerge C₁ C₂ x y) (PancakeMerge C₂ C₁ y x) where
  toEquiv :=
    { toFun := fun z ↦ ⟨z.toSum.swap⟩
      invFun := fun z ↦ ⟨z.toSum.swap⟩
      left_inv := fun ⟨z⟩ ↦ PancakeMerge.ext (Sum.swap_swap z)
      right_inv := fun ⟨z⟩ ↦ PancakeMerge.ext (Sum.swap_swap z) }
  map_btw' {u v w} h := by
    rcases u with ⟨a₁ | b₁⟩ <;> rcases v with ⟨a₂ | b₂⟩ <;> rcases w with ⟨a₃ | b₃⟩ <;>
      simpa [PancakeMerge.btw_iff, pancakeMergeCutLE] using h

/-- Definitional unfolding of the underlying `Equiv` of `pancakeMergeSymmEquiv`. -/
lemma pancakeMergeSymmEquiv_def {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) :
    (pancakeMergeSymmEquiv x y).toEquiv =
      ⟨fun z ↦ ⟨z.toSum.swap⟩, fun z ↦ ⟨z.toSum.swap⟩,
        fun ⟨z⟩ ↦ PancakeMerge.ext (Sum.swap_swap z),
        fun ⟨z⟩ ↦ PancakeMerge.ext (Sum.swap_swap z)⟩ := rfl

/-- Applying `pancakeMergeSymmEquiv x y` swaps the two summands of `z.toSum`. -/
@[simp, grind =]
lemma pancakeMergeSymmEquiv_apply {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) (z : PancakeMerge C₁ C₂ x y) :
    pancakeMergeSymmEquiv x y z = ⟨z.toSum.swap⟩ := rfl

/-- Applying the inverse of `pancakeMergeSymmEquiv x y` swaps the two summands of `z.toSum`. -/
@[simp, grind =]
lemma pancakeMergeSymmEquiv_symm_apply {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) (z : PancakeMerge C₂ C₁ y x) :
    (pancakeMergeSymmEquiv x y).symm z = ⟨z.toSum.swap⟩ := rfl

/-- Applying the inverse of `(pancakeMergeSymmEquiv x y).toEquiv` swaps the two summands of
`z.toSum`. -/
@[grind =]
lemma pancakeMergeSymmEquiv_toEquiv_symm_apply {C₁ C₂ : Type*} [CircularOrder C₁] [CircularOrder C₂]
    (x : C₁) (y : C₂) (z : PancakeMerge C₂ C₁ y x) :
    (pancakeMergeSymmEquiv x y).toEquiv.symm z = ⟨z.toSum.swap⟩ := rfl

end PancakeMergeOrder

section OpenIntervalPartition

/-- Complementary open circular intervals `Set.cIoo u v` and `Set.cIoo v u` between any two points
$u, v \in C$ are disjoint. -/
theorem disjoint_cIoo_cIoo {C : Type*} [CircularOrder C] (u v : C) :
    Disjoint (Set.cIoo u v) (Set.cIoo v u) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.not_sbtw h₂

/-- For distinct points $u \neq v$ in a `CircularOrder` $C$, the union of the complementary open
circular intervals `Set.cIoo u v` and `Set.cIoo v u` equals $C \setminus \{u, v\}$. -/
theorem cIoo_union_cIoo_eq_compl_pair {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    Set.cIoo u v ∪ Set.cIoo v u = {z : C | z ≠ u ∧ z ≠ v} := by
  ext z
  simp only [Set.mem_union, Set.mem_cIoo, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hzu, hzv⟩ ↦ ?_⟩
  · rintro (h | h)
    · exact ⟨(ne_left_of_sbtw h).symm, ne_right_of_sbtw h⟩
    · exact ⟨ne_right_of_sbtw h, (ne_left_of_sbtw h).symm⟩
  · rcases btw_total u z v with h | h
    · exact Or.inl (sbtw_iff_btw_and_ne.mpr ⟨h, hzu.symm, hzv, huv.symm⟩)
    · exact Or.inr (sbtw_iff_btw_and_ne.mpr ⟨h, hzv.symm, hzu, huv⟩)

/-- For distinct points $u \neq v$ in a `CircularOrder` $C$ and any $z \in C \setminus \{u, v\}$,
either `sbtw u z v` or `sbtw v z u` holds. -/
theorem sbtw_or_sbtw_of_ne {C : Type*} [CircularOrder C] {u v z : C}
    (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) : sbtw u z v ∨ sbtw v z u := by
  have hm : z ∈ Set.cIoo u v ∪ Set.cIoo v u := by
    rw [cIoo_union_cIoo_eq_compl_pair huv]
    exact ⟨hzu, hzv⟩
  exact hm

private lemma cutLE_same_arc_swap {C : Type*} [CircularOrder C] {u v : C}
    {a b : {z : C // z ≠ u ∧ z ≠ v}} (ha : sbtw v a.1 u) (hb : sbtw v b.1 u) :
    cutLE u a.1 b.1 ↔ cutLE v a.1 b.1 := by
  rw [cutLE_iff, cutLT_iff, cutLE_iff, cutLT_iff]
  simp only [a.2.1, a.2.2, false_and, false_or]
  refine or_congr_right ?_
  rw [sbtw_iff_cutLT u v a.1 b.1, sbtw_iff_cutLT u u a.1 b.1]
  have hva : cutLT u v a.1 := Or.inr ha.cyclic_right
  have hvb : cutLT u v b.1 := Or.inr hb.cyclic_right
  have hua : cutLT u u a.1 := cutLT_basepoint_iff.mpr a.2.1
  have hnbu : ¬ cutLT u b.1 u := not_cutLT_basepoint u b.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_, hab⟩ | ⟨_, hbu⟩ | ⟨hbu, _⟩
    · exact Or.inl ⟨hva, hab⟩
    · exact absurd hbu hnbu
    · exact absurd hbu hnbu
  · rcases h with ⟨_, hab⟩ | ⟨_, hbv⟩ | ⟨hbv, _⟩
    · exact Or.inl ⟨hua, hab⟩
    · exact absurd hbv (cutLT_asymm hvb)
    · exact absurd hbv (cutLT_asymm hvb)

private lemma cutLE_swap_of_sbtw_iff {C : Type*} [CircularOrder C] {y c b₁ b₂ : C}
    (hyc : y ≠ c) (hb₁y : b₁ ≠ y) (hb₁c : b₁ ≠ c) (hb₂y : b₂ ≠ y) (hb₂c : b₂ ≠ c)
    (hiff : sbtw c b₁ y ↔ sbtw c b₂ y) : cutLE c b₁ b₂ ↔ cutLE y b₁ b₂ := by
  rcases sbtw_or_sbtw_of_ne hyc hb₁y hb₁c with h1 | h1 <;>
    rcases sbtw_or_sbtw_of_ne hyc hb₂y hb₂c with h2 | h2
  · exact cutLE_same_arc_swap (a := ⟨b₁, hb₁c, hb₁y⟩) (b := ⟨b₂, hb₂c, hb₂y⟩) h1 h2
  · exact absurd (hiff.mpr h2) h1.not_sbtw
  · exact absurd (hiff.mp h1) h2.not_sbtw
  · exact (cutLE_same_arc_swap (a := ⟨b₁, hb₁y, hb₁c⟩) (b := ⟨b₂, hb₂y, hb₂c⟩) h1 h2).symm

private lemma cutLE_iff_sbtw_of_ne {C : Type*} [CircularOrder C] {u v b : C}
    (huv : u ≠ v) (hbv : b ≠ v) : cutLE u v b ↔ sbtw v b u := by
  rw [cutLE_iff, cutLT_iff]
  simp only [hbv.symm, huv.symm, false_and, false_or]
  exact ⟨fun h ↦ h.cyclic_left, fun h ↦ h.cyclic_right⟩

end OpenIntervalPartition

section PancakeMergeAssociativity

private lemma ne_of_inr_ne {C₁ C₂ : Type*} {x : C₁} {y b c : C₂} {hb : b ≠ y} {hc : c ≠ y}
    (h : PancakeMerge.inr x y ⟨b, hb⟩ ≠ PancakeMerge.inr x y ⟨c, hc⟩) : b ≠ c :=
  fun hbc ↦ h (PancakeMerge.ext (congrArg Sum.inr (Subtype.ext hbc)))

private lemma inl_ne_inl {C₁ C₂ : Type*} {x a b : C₁} {y : C₂} {ha : a ≠ x} {hb : b ≠ x}
    (hab : a ≠ b) : PancakeMerge.inl x y ⟨a, ha⟩ ≠ PancakeMerge.inl x y ⟨b, hb⟩ :=
  fun h ↦ hab (congrArg Subtype.val (Sum.inl.inj (congrArg PancakeMerge.toSum h)))

private lemma inr_ne_inl {C₁ C₂ : Type*} {x a : C₁} {y b : C₂} {ha : a ≠ x} {hb : b ≠ y} :
    PancakeMerge.inr x y ⟨b, hb⟩ ≠ PancakeMerge.inl x y ⟨a, ha⟩ :=
  fun h ↦ Sum.inr_ne_inl (congrArg PancakeMerge.toSum h)

/-- Underlying bijection for associativity of pancake merging along distinct basepoints
$y \neq c$ in the middle circle $C_2$. -/
@[expose]
def pancakeMergeAssocUnderlyingEquiv {C₁ C₂ C₃ : Type*} (x : C₁) {y c : C₂} (hyc : y ≠ c)
    (d : C₃) :
    PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d ≃
      PancakeMerge C₁ (PancakeMerge C₂ C₃ c d) x (PancakeMerge.inl c d ⟨y, hyc⟩) where
  toFun z := match z.toSum with
    | .inl ⟨⟨.inl a⟩, _⟩ => PancakeMerge.inl x _ a
    | .inl ⟨⟨.inr ⟨b, hby⟩⟩, hbc⟩ =>
        PancakeMerge.inr x _ ⟨PancakeMerge.inl c d
          ⟨b, fun h ↦ hbc (PancakeMerge.ext (congrArg Sum.inr (Subtype.ext h)))⟩,
          fun h ↦ hby (congrArg Subtype.val (Sum.inl.inj (congrArg PancakeMerge.toSum h)))⟩
    | .inr e => PancakeMerge.inr x _
        ⟨PancakeMerge.inr c d e, fun h ↦ Sum.inr_ne_inl (congrArg PancakeMerge.toSum h)⟩
  invFun z := match z.toSum with
    | .inl a => PancakeMerge.inl _ d
        ⟨PancakeMerge.inl x y a, fun h ↦ Sum.inl_ne_inr (congrArg PancakeMerge.toSum h)⟩
    | .inr ⟨⟨.inl ⟨b, hbc⟩⟩, hby⟩ =>
        PancakeMerge.inl _ d ⟨PancakeMerge.inr x y
          ⟨b, fun h ↦ hby (PancakeMerge.ext (congrArg Sum.inl (Subtype.ext h)))⟩,
          fun h ↦ hbc (congrArg Subtype.val (Sum.inr.inj (congrArg PancakeMerge.toSum h)))⟩
    | .inr ⟨⟨.inr e⟩, _⟩ => PancakeMerge.inr _ d e
  left_inv := by rintro ⟨⟨⟨a | ⟨b, hby⟩⟩, hne⟩ | e⟩ <;> rfl
  right_inv := by rintro ⟨a | ⟨⟨⟨b, hbc⟩ | e⟩, hne⟩⟩ <;> rfl

/-- Definitional unfolding of `pancakeMergeAssocUnderlyingEquiv`. -/
lemma pancakeMergeAssocUnderlyingEquiv_def {C₁ C₂ C₃ : Type*} (x : C₁) {y c : C₂}
    (hyc : y ≠ c) (d : C₃)
    (z : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    pancakeMergeAssocUnderlyingEquiv x hyc d z =
      match z.toSum with
      | .inl ⟨⟨.inl a⟩, _⟩ => PancakeMerge.inl x _ a
      | .inl ⟨⟨.inr ⟨b, hby⟩⟩, hbc⟩ =>
          PancakeMerge.inr x _ ⟨PancakeMerge.inl c d
            ⟨b, fun h ↦ hbc (PancakeMerge.ext (congrArg Sum.inr (Subtype.ext h)))⟩,
            fun h ↦ hby (congrArg Subtype.val (Sum.inl.inj (congrArg PancakeMerge.toSum h)))⟩
      | .inr e => PancakeMerge.inr x _
          ⟨PancakeMerge.inr c d e, fun h ↦ Sum.inr_ne_inl (congrArg PancakeMerge.toSum h)⟩ := rfl

/-- Evaluating `pancakeMergeAssocUnderlyingEquiv` on an element coming from $C_1 \setminus \{x\}$.
-/
@[simp, grind =]
lemma pancakeMergeAssocUnderlyingEquiv_inl_inl {C₁ C₂ C₃ : Type*} (x : C₁) {y c : C₂}
    (hyc : y ≠ c) (d : C₃) (a : {a : C₁ // a ≠ x})
    (hne : PancakeMerge.inl x y a ≠ PancakeMerge.inr x y ⟨c, hyc.symm⟩) :
    pancakeMergeAssocUnderlyingEquiv x hyc d ⟨.inl ⟨⟨.inl a⟩, hne⟩⟩ = PancakeMerge.inl x _ a := rfl

/-- Evaluating `pancakeMergeAssocUnderlyingEquiv` on an element coming from
$C_2 \setminus \{y, c\}$. -/
@[simp, grind =]
lemma pancakeMergeAssocUnderlyingEquiv_inl_inr {C₁ C₂ C₃ : Type*} (x : C₁) {y c : C₂}
    (hyc : y ≠ c) (d : C₃) (b : C₂) (hby : b ≠ y)
    (hbc : PancakeMerge.inr x y ⟨b, hby⟩ ≠ PancakeMerge.inr x y ⟨c, hyc.symm⟩) :
    pancakeMergeAssocUnderlyingEquiv x hyc d ⟨.inl ⟨⟨.inr ⟨b, hby⟩⟩, hbc⟩⟩ =
      PancakeMerge.inr x _ ⟨PancakeMerge.inl c d
        ⟨b, fun h ↦ hbc (PancakeMerge.ext (congrArg Sum.inr (Subtype.ext h)))⟩,
        fun h ↦ hby (congrArg Subtype.val (Sum.inl.inj (congrArg PancakeMerge.toSum h)))⟩ := rfl

/-- Evaluating `pancakeMergeAssocUnderlyingEquiv` on an element coming from $C_3 \setminus \{d\}$.
-/
@[simp, grind =]
lemma pancakeMergeAssocUnderlyingEquiv_inr {C₁ C₂ C₃ : Type*} (x : C₁) {y c : C₂}
    (hyc : y ≠ c) (d : C₃) (e : {e : C₃ // e ≠ d}) :
    pancakeMergeAssocUnderlyingEquiv x hyc d ⟨.inr e⟩ =
      PancakeMerge.inr x _ ⟨PancakeMerge.inr c d e,
        fun h ↦ Sum.inr_ne_inl (congrArg PancakeMerge.toSum h)⟩ := rfl

private lemma cutLE_pancakeMerge_iff {A B : Type*} [CircularOrder A] [CircularOrder B]
    {x₀ : A} {y₀ : B} {m u v : PancakeMerge A B x₀ y₀} (hv : v ≠ m) :
    cutLE m u v ↔
      (pancakeMergeCutLE x₀ y₀ m u ∧ ¬ pancakeMergeCutLE x₀ y₀ m v) ∨
        ((pancakeMergeCutLE x₀ y₀ m u ↔ pancakeMergeCutLE x₀ y₀ m v) ∧
          pancakeMergeCutLE x₀ y₀ u v) := by
  have hv_le : pancakeMergeCutLE x₀ y₀ v m ↔ ¬ pancakeMergeCutLE x₀ y₀ m v := by
    rw [pancakeMergeCutLE_iff_embed, pancakeMergeCutLE_iff_embed]
    exact ⟨fun hvm hmv ↦ hv (pancakeMergeCutEmbed_injective x₀ y₀ (le_antisymm hvm hmv)),
      fun h ↦ le_of_not_ge h⟩
  rw [cutLE_iff_btw hv, PancakeMerge.btw_iff, hv_le]
  tauto

private lemma four_block_cyclic {α : Type*} (t : α → Fin 4) (r : α → α → Prop) :
    let le₁ (a b : α) : Prop := t a < t b ∨ (t a = t b ∧ r a b)
    let le₂ (a b : α) : Prop := t a + 1 < t b + 1 ∨ (t a = t b ∧ r a b)
    ∀ a b c : α,
      ((le₁ a b ∧ le₁ b c) ∨ (le₁ b c ∧ le₁ c a) ∨ (le₁ c a ∧ le₁ a b)) ↔
      ((le₂ a b ∧ le₂ b c) ∨ (le₂ b c ∧ le₂ c a) ∨ (le₂ c a ∧ le₂ a b)) := by
  intro le₁ le₂ a b c
  simp only [le₁, le₂, Fin.lt_def, Fin.ext_iff, Fin.val_add, Fin.val_one]
  have ha := (t a).2; have hb := (t b).2; have hc := (t c).2
  rcases Classical.em (r a b) with hp | hp <;>
    rcases Classical.em (r b c) with hq | hq <;>
    rcases Classical.em (r c a) with hs | hs <;>
    simp only [hp, hq, hs, and_true, and_false, or_false] <;> omega

private noncomputable def assocBlockTag {C₁ C₂ C₃ : Type*} [CircularOrder C₂]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (z : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    Fin 4 := by
  classical
  exact match z.toSum with
    | .inl ⟨⟨.inr ⟨b, _⟩⟩, _⟩ => if sbtw c b y then 0 else 2
    | .inl ⟨⟨.inl _⟩, _⟩ => 1
    | .inr _ => 3

private def assocBlockRel {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (z₁ z₂ : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    Prop :=
  match z₁.toSum, z₂.toSum with
  | .inl ⟨⟨.inl a₁⟩, _⟩, .inl ⟨⟨.inl a₂⟩, _⟩ => cutLE x a₁.1 a₂.1
  | .inl ⟨⟨.inr ⟨b₁, _⟩⟩, _⟩, .inl ⟨⟨.inr ⟨b₂, _⟩⟩, _⟩ => cutLE y b₁ b₂
  | .inr e₁, .inr e₂ => cutLE d e₁.1 e₂.1
  | _, _ => False

private lemma pancakeMergeAssoc_cutLE_lhs_iff {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (p q : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    pancakeMergeCutLE (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d p q ↔
      assocBlockTag x hyc d p < assocBlockTag x hyc d q ∨
        (assocBlockTag x hyc d p = assocBlockTag x hyc d q ∧ assocBlockRel x hyc d p q) := by
  classical
  rcases p with ⟨⟨u, hp⟩ | e₁⟩ <;> rcases q with ⟨⟨v, hq⟩ | e₂⟩
  · dsimp only [pancakeMergeCutLE]
    rw [cutLE_pancakeMerge_iff hq]
    rcases u with ⟨a₁ | ⟨b₁, hb₁y⟩⟩ <;> rcases v with ⟨a₂ | ⟨b₂, hb₂y⟩⟩
    · dsimp only [PancakeMerge.inr, pancakeMergeCutLE, assocBlockTag, assocBlockRel]
      simp
    · have hb₂c : b₂ ≠ c := ne_of_inr_ne hq
      dsimp only [PancakeMerge.inr, pancakeMergeCutLE, assocBlockTag, assocBlockRel]
      rw [cutLE_iff_sbtw_of_ne hyc hb₂c]
      by_cases h2 : sbtw c b₂ y <;>
        simp [h2, (by decide : ¬ ((1 : Fin 4) < 0)), (by decide : (1 : Fin 4) < 2)]
    · have hb₁c : b₁ ≠ c := ne_of_inr_ne hp
      dsimp only [PancakeMerge.inr, pancakeMergeCutLE, assocBlockTag, assocBlockRel]
      rw [cutLE_iff_sbtw_of_ne hyc hb₁c]
      by_cases h1 : sbtw c b₁ y <;>
        simp [h1, (by decide : (0 : Fin 4) < 1), (by decide : ¬ ((2 : Fin 4) < 1))]
    · have hb₁c : b₁ ≠ c := ne_of_inr_ne hp
      have hb₂c : b₂ ≠ c := ne_of_inr_ne hq
      dsimp only [PancakeMerge.inr, pancakeMergeCutLE, assocBlockTag, assocBlockRel]
      rw [cutLE_iff_sbtw_of_ne hyc hb₁c, cutLE_iff_sbtw_of_ne hyc hb₂c]
      by_cases h1 : sbtw c b₁ y <;> by_cases h2 : sbtw c b₂ y <;>
        simp [h1, h2, (by decide : (0 : Fin 4) < 2), (by decide : ¬ ((2 : Fin 4) < 0)),
          (by decide : (2 : Fin 4) ≠ 0)]
  · rcases u with ⟨a₁ | ⟨b₁, hb₁y⟩⟩ <;> dsimp only [pancakeMergeCutLE, assocBlockTag, assocBlockRel]
    · simp [(by decide : (1 : Fin 4) < 3)]
    · by_cases h1 : sbtw c b₁ y <;>
        simp [h1, (by decide : (0 : Fin 4) < 3), (by decide : (2 : Fin 4) < 3)]
  · rcases v with ⟨a₂ | ⟨b₂, hb₂y⟩⟩ <;> dsimp only [pancakeMergeCutLE, assocBlockTag, assocBlockRel]
    · simp [(by decide : ¬ ((3 : Fin 4) < 1))]
    · by_cases h2 : sbtw c b₂ y <;>
        simp [h2, (by decide : ¬ ((3 : Fin 4) < 0)), (by decide : ¬ ((3 : Fin 4) < 2))]
  · dsimp only [pancakeMergeCutLE, assocBlockTag, assocBlockRel]
    simp

private lemma pancakeMergeAssoc_cutLE_rhs_iff {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (p q : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    pancakeMergeCutLE x (PancakeMerge.inl c d ⟨y, hyc⟩)
      (pancakeMergeAssocUnderlyingEquiv x hyc d p)
      (pancakeMergeAssocUnderlyingEquiv x hyc d q) ↔
      assocBlockTag x hyc d p - 1 < assocBlockTag x hyc d q - 1 ∨
        (assocBlockTag x hyc d p = assocBlockTag x hyc d q ∧ assocBlockRel x hyc d p q) := by
  classical
  have hsub : ∀ {b : C₂}, b ≠ y → b ≠ c → (cutLE c y b ↔ ¬ sbtw c b y) := fun hby hbc ↦ by
    rw [cutLE_iff_sbtw_of_ne hyc.symm hby]
    exact ⟨fun h hcby ↦ h.not_sbtw hcby,
      fun hn ↦ (sbtw_or_sbtw_of_ne hyc hby hbc).resolve_right hn⟩
  rcases p with ⟨⟨⟨a₁ | ⟨b₁, hb₁y⟩⟩, hp⟩ | e₁⟩ <;>
    rcases q with ⟨⟨⟨a₂ | ⟨b₂, hb₂y⟩⟩, hq⟩ | e₂⟩
  · change pancakeMergeCutLE x _ (PancakeMerge.inl x _ a₁) (PancakeMerge.inl x _ a₂) ↔ _
    simp [assocBlockTag, assocBlockRel]
  · change pancakeMergeCutLE x _ (PancakeMerge.inl x _ a₁) (PancakeMerge.inr x _ _) ↔ _
    by_cases h2 : sbtw c b₂ y <;>
      simp only [pancakeMergeCutLE_inl_inr, assocBlockTag, assocBlockRel, h2, ↓reduceIte,
        and_false, or_false] <;> decide
  · change pancakeMergeCutLE x _ (PancakeMerge.inl x _ a₁) (PancakeMerge.inr x _ _) ↔ _
    simp only [pancakeMergeCutLE_inl_inr, assocBlockTag, assocBlockRel, and_false, or_false]
    decide
  · change pancakeMergeCutLE x _ (PancakeMerge.inr x _ _) (PancakeMerge.inl x _ a₂) ↔ _
    by_cases h1 : sbtw c b₁ y <;>
      simp only [pancakeMergeCutLE_inr_inl, assocBlockTag, assocBlockRel, h1] <;> decide
  · have hb₁c : b₁ ≠ c := ne_of_inr_ne hp
    have hb₂c : b₂ ≠ c := ne_of_inr_ne hq
    change cutLE (PancakeMerge.inl c d ⟨y, hyc⟩)
      (PancakeMerge.inl c d ⟨b₁, hb₁c⟩) (PancakeMerge.inl c d ⟨b₂, hb₂c⟩) ↔ _
    rw [cutLE_pancakeMerge_iff (inl_ne_inl hb₂y)]
    simp only [pancakeMergeCutLE_inl_inl, assocBlockTag, assocBlockRel]
    rw [hsub hb₁y hb₁c, hsub hb₂y hb₂c]
    by_cases h1 : sbtw c b₁ y <;> by_cases h2 : sbtw c b₂ y
    · rw [cutLE_swap_of_sbtw_iff hyc hb₁y hb₁c hb₂y hb₂c (iff_of_true h1 h2)]
      simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, not_true_eq_false, not_false_eq_true, iff_true,
        false_and, false_or, (by decide : (0 : Fin 4) ≠ 2)]
      decide
    · simp only [h1, h2, ↓reduceIte, not_true_eq_false, not_false_eq_true, iff_false,
        and_true, false_and, or_false, (by decide : (2 : Fin 4) ≠ 0)]
      decide
    · rw [cutLE_swap_of_sbtw_iff hyc hb₁y hb₁c hb₂y hb₂c (iff_of_false h1 h2)]
      simp [h1, h2]
  · have hb₁c : b₁ ≠ c := ne_of_inr_ne hp
    change cutLE (PancakeMerge.inl c d ⟨y, hyc⟩)
      (PancakeMerge.inl c d ⟨b₁, hb₁c⟩) (PancakeMerge.inr c d e₂) ↔ _
    rw [cutLE_pancakeMerge_iff inr_ne_inl]
    simp only [pancakeMergeCutLE_inl_inl, pancakeMergeCutLE_inl_inr, assocBlockTag, assocBlockRel]
    rw [hsub hb₁y hb₁c]
    by_cases h1 : sbtw c b₁ y <;> simp only [h1, ↓reduceIte, and_false, or_false] <;> decide
  · change pancakeMergeCutLE x _ (PancakeMerge.inr x _ _) (PancakeMerge.inl x _ a₂) ↔ _
    simp only [pancakeMergeCutLE_inr_inl, assocBlockTag, assocBlockRel]
    decide
  · have hb₂c : b₂ ≠ c := ne_of_inr_ne hq
    change cutLE (PancakeMerge.inl c d ⟨y, hyc⟩)
      (PancakeMerge.inr c d e₁) (PancakeMerge.inl c d ⟨b₂, hb₂c⟩) ↔ _
    rw [cutLE_pancakeMerge_iff (inl_ne_inl hb₂y)]
    simp only [pancakeMergeCutLE_inl_inr, pancakeMergeCutLE_inl_inl, pancakeMergeCutLE_inr_inl,
      assocBlockTag, assocBlockRel]
    rw [hsub hb₂y hb₂c]
    by_cases h2 : sbtw c b₂ y <;> simp only [h2, ↓reduceIte, and_false, or_false] <;> decide
  · change cutLE (PancakeMerge.inl c d ⟨y, hyc⟩)
      (PancakeMerge.inr c d e₁) (PancakeMerge.inr c d e₂) ↔ _
    rw [cutLE_pancakeMerge_iff inr_ne_inl]
    simp [assocBlockTag, assocBlockRel]

/-- `pancakeMergeAssocUnderlyingEquiv` preserves non-strict cyclic betweenness. -/
theorem preservesCyclicOrder_pancakeMergeAssocUnderlyingEquiv {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃) :
    PreservesCyclicOrder (pancakeMergeAssocUnderlyingEquiv x hyc d) := by
  intro u v w h
  -- Step 1: Express both `btw` triples via the four-block cut decomposition.
  rw [PancakeMerge.btw_iff] at h ⊢
  simp only [pancakeMergeAssoc_cutLE_lhs_iff x hyc d] at h
  simp only [pancakeMergeAssoc_cutLE_rhs_iff x hyc d]
  -- Step 2: Apply cyclic rotation invariance across the four blocks (`assocBlockTag - 1` + 1).
  have htag : ∀ z, assocBlockTag x hyc d z - 1 + 1 = assocBlockTag x hyc d z :=
    fun z ↦ sub_add_cancel _ 1
  have hcyc := four_block_cyclic (fun z ↦ assocBlockTag x hyc d z - 1)
    (assocBlockRel x hyc d) u v w
  have htag_inj : ∀ z₁ z₂,
      assocBlockTag x hyc d z₁ - 1 = assocBlockTag x hyc d z₂ - 1 ↔
        assocBlockTag x hyc d z₁ = assocBlockTag x hyc d z₂ :=
    fun _ _ ↦ sub_left_inj
  simp only [htag, htag_inj] at hcyc
  exact hcyc.mpr h

/-- Associativity `CircleOrderEquiv` of pancake merging for distinct basepoints $y \neq c$ in the
middle circle $C_2$: merging $(C_1, x)$ with $(C_2, y)$ and then merging at $\mathrm{inr}(c)$ with
$(C_3, d)$ is canonically circular-order equivalent to merging $(C_1, x)$ with the merge of
$(C_2, c)$ and $(C_3, d)$ at $\mathrm{inl}(y)$. -/
@[expose]
def pancakeMergeAssocEquiv {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃) :
    CircleOrderEquiv
      (PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d)
      (PancakeMerge C₁ (PancakeMerge C₂ C₃ c d) x (PancakeMerge.inl c d ⟨y, hyc⟩)) where
  toEquiv := pancakeMergeAssocUnderlyingEquiv x hyc d
  map_btw' h := preservesCyclicOrder_pancakeMergeAssocUnderlyingEquiv x hyc d h

/-- Definitional unfolding of the underlying `Equiv` of `pancakeMergeAssocEquiv`. -/
lemma pancakeMergeAssocEquiv_def {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃) :
    (pancakeMergeAssocEquiv x hyc d).toEquiv = pancakeMergeAssocUnderlyingEquiv x hyc d := rfl

/-- Applying `pancakeMergeAssocEquiv x hyc d` evaluates `pancakeMergeAssocUnderlyingEquiv`. -/
@[simp, grind =]
lemma pancakeMergeAssocEquiv_apply {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (z : PancakeMerge (PancakeMerge C₁ C₂ x y) C₃ (PancakeMerge.inr x y ⟨c, hyc.symm⟩) d) :
    pancakeMergeAssocEquiv x hyc d z = pancakeMergeAssocUnderlyingEquiv x hyc d z := rfl

/-- Applying the inverse of `pancakeMergeAssocEquiv x hyc d` evaluates the inverse of
`pancakeMergeAssocUnderlyingEquiv`. -/
@[simp, grind =]
lemma pancakeMergeAssocEquiv_symm_apply {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (z : PancakeMerge C₁ (PancakeMerge C₂ C₃ c d) x (PancakeMerge.inl c d ⟨y, hyc⟩)) :
    (pancakeMergeAssocEquiv x hyc d).symm z =
      (pancakeMergeAssocUnderlyingEquiv x hyc d).symm z := rfl

/-- Applying the inverse of `(pancakeMergeAssocEquiv x hyc d).toEquiv` evaluates the inverse of
`pancakeMergeAssocUnderlyingEquiv`. -/
@[grind =]
lemma pancakeMergeAssocEquiv_toEquiv_symm_apply {C₁ C₂ C₃ : Type*}
    [CircularOrder C₁] [CircularOrder C₂] [CircularOrder C₃]
    (x : C₁) {y c : C₂} (hyc : y ≠ c) (d : C₃)
    (z : PancakeMerge C₁ (PancakeMerge C₂ C₃ c d) x (PancakeMerge.inl c d ⟨y, hyc⟩)) :
    (pancakeMergeAssocEquiv x hyc d).toEquiv.symm z =
      (pancakeMergeAssocUnderlyingEquiv x hyc d).symm z := rfl

end PancakeMergeAssociativity

section PancakeCuttingAndInversion

/-- Canonical *pancake-cutting* bijection decomposing $C \setminus \{u, v\}$ (for $u \neq v$) into
the disjoint union of its two complementary open circular intervals
`Set.cIoo u v ⊕ Set.cIoo v u`. -/
@[expose]
noncomputable def pancakeCutEquiv {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    (Set.cIoo u v ⊕ Set.cIoo v u) ≃ {z : C // z ≠ u ∧ z ≠ v} where
  toFun
    | .inl a => ⟨a.1, (ne_left_of_sbtw a.2).symm, ne_right_of_sbtw a.2⟩
    | .inr b => ⟨b.1, ne_right_of_sbtw b.2, (ne_left_of_sbtw b.2).symm⟩
  invFun z := by
    classical
    exact if hz : sbtw u z.1 v then .inl ⟨z.1, hz⟩
      else .inr ⟨z.1, (sbtw_or_sbtw_of_ne huv z.2.1 z.2.2).resolve_left hz⟩
  left_inv := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> dsimp only <;> split_ifs with hz
    · rfl
    · exact absurd ha hz
    · exact absurd hb hz.not_sbtw
    · rfl
  right_inv z := by dsimp only; split_ifs <;> rfl

/-- Definitional unfolding of the forward map of `pancakeCutEquiv`. -/
lemma pancakeCutEquiv_def {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    (pancakeCutEquiv huv).toFun = fun
      | .inl a => ⟨a.1, (ne_left_of_sbtw a.2).symm, ne_right_of_sbtw a.2⟩
      | .inr b => ⟨b.1, ne_right_of_sbtw b.2, (ne_left_of_sbtw b.2).symm⟩ := rfl

/-- The underlying element of `pancakeCutEquiv huv (.inl a)` is `a.1`. -/
@[simp, grind =]
lemma pancakeCutEquiv_inl {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (a : Set.cIoo u v) : (pancakeCutEquiv huv (.inl a)).1 = a.1 := rfl

/-- The underlying element of `pancakeCutEquiv huv (.inr b)` is `b.1`. -/
@[simp, grind =]
lemma pancakeCutEquiv_inr {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (b : Set.cIoo v u) : (pancakeCutEquiv huv (.inr b)).1 = b.1 := rfl

/-- When `sbtw u z.1 v` holds, `(pancakeCutEquiv huv).symm z` lies in the left summand
`Set.cIoo u v`. -/
theorem pancakeCutEquiv_symm_of_sbtw_left {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : {z : C // z ≠ u ∧ z ≠ v}) (hz : sbtw u z.1 v) :
    (pancakeCutEquiv huv).symm z = .inl ⟨z.1, hz⟩ :=
  (pancakeCutEquiv huv).injective ((pancakeCutEquiv huv).apply_symm_apply z)

/-- When `sbtw v z.1 u` holds, `(pancakeCutEquiv huv).symm z` lies in the right summand
`Set.cIoo v u`. -/
theorem pancakeCutEquiv_symm_of_sbtw_right {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : {z : C // z ≠ u ∧ z ≠ v}) (hz : sbtw v z.1 u) :
    (pancakeCutEquiv huv).symm z = .inr ⟨z.1, hz⟩ :=
  (pancakeCutEquiv huv).injective ((pancakeCutEquiv huv).apply_symm_apply z)

/-- Bijection identifying the punctured pointed open arc
$(\{u\} \cup (u, v)_{\mathrm{cyc}}) \setminus \{u\}$ with the open circular interval
`Set.cIoo u v`. -/
@[expose]
def pointedOpenArcEquiv {C : Type*} [CircularOrder C] (u v : C) :
    {x : {z : C // z = u ∨ sbtw u z v} // x ≠ ⟨u, Or.inl rfl⟩} ≃ Set.cIoo u v where
  toFun x := ⟨x.1.1, x.1.2.resolve_left fun h ↦ x.2 (Subtype.ext h)⟩
  invFun z := ⟨⟨z.1, Or.inr z.2⟩, fun h ↦ (ne_left_of_sbtw z.2).symm (congrArg Subtype.val h)⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Definitional unfolding of the forward map of `pointedOpenArcEquiv`. -/
lemma pointedOpenArcEquiv_def {C : Type*} [CircularOrder C] (u v : C) :
    (pointedOpenArcEquiv u v).toFun =
      fun x ↦ ⟨x.1.1, x.1.2.resolve_left fun h ↦ x.2 (Subtype.ext h)⟩ := rfl

/-- The underlying element of `pointedOpenArcEquiv u v x` is `x.1.1`. -/
@[simp, grind =]
lemma pointedOpenArcEquiv_apply_val {C : Type*} [CircularOrder C] (u v : C)
    (x : {x : {z : C // z = u ∨ sbtw u z v} // x ≠ ⟨u, Or.inl rfl⟩}) :
    (pointedOpenArcEquiv u v x).1 = x.1.1 := rfl

/-- The underlying element of `(pointedOpenArcEquiv u v).symm z` is `z.1`. -/
@[simp, grind =]
lemma pointedOpenArcEquiv_symm_apply_val {C : Type*} [CircularOrder C] (u v : C)
    (z : Set.cIoo u v) : ((pointedOpenArcEquiv u v).symm z).1.1 = z.1 := rfl

/-- Underlying bijection between the pancake merge of the two pointed open arcs at $(u, v)$ and
the doubly punctured circle $C \setminus \{u, v\}$. -/
@[expose]
noncomputable def pancakeMergeCutUnderlyingEquiv {C : Type*} [CircularOrder C]
    {u v : C} (huv : u ≠ v) :
    PancakeMerge {z : C // z = u ∨ sbtw u z v} {z : C // z = v ∨ sbtw v z u}
      ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩ ≃ {z : C // z ≠ u ∧ z ≠ v} :=
  (PancakeMerge.equivSum _ _ _ _).trans
    ((Equiv.sumCongr (pointedOpenArcEquiv u v) (pointedOpenArcEquiv v u)).trans
      (pancakeCutEquiv huv))

/-- Definitional unfolding of `pancakeMergeCutUnderlyingEquiv`. -/
lemma pancakeMergeCutUnderlyingEquiv_def {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    pancakeMergeCutUnderlyingEquiv huv =
      (PancakeMerge.equivSum _ _ _ _).trans
        ((Equiv.sumCongr (pointedOpenArcEquiv u v) (pointedOpenArcEquiv v u)).trans
          (pancakeCutEquiv huv)) := rfl

/-- On a left-summand element `PancakeMerge.inl _ _ a`, `pancakeMergeCutUnderlyingEquiv huv`
preserves the underlying element `a.1.1`. -/
@[simp, grind =]
lemma pancakeMergeCutUnderlyingEquiv_inl_val {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (a : {x : {z : C // z = u ∨ sbtw u z v} // x ≠ ⟨u, Or.inl rfl⟩}) :
    (pancakeMergeCutUnderlyingEquiv huv (PancakeMerge.inl _ _ a)).1 = a.1.1 := rfl

/-- On a right-summand element `PancakeMerge.inr _ _ b`, `pancakeMergeCutUnderlyingEquiv huv`
preserves the underlying element `b.1.1`. -/
@[simp, grind =]
lemma pancakeMergeCutUnderlyingEquiv_inr_val {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (b : {y : {z : C // z = v ∨ sbtw v z u} // y ≠ ⟨v, Or.inl rfl⟩}) :
    (pancakeMergeCutUnderlyingEquiv huv (PancakeMerge.inr _ _ b)).1 = b.1.1 := rfl

private lemma subtype_cutLE_iff {C : Type*} [CircularOrder C] {p : C → Prop}
    {o a b : {z : C // p z}} : cutLE o a b ↔ cutLE o.1 a.1 b.1 := by
  simp only [cutLE_iff, cutLT_iff, ne_eq, Subtype.ext_iff, ← Subtype.coe_sbtw_coe]

/-- `pancakeMergeCutUnderlyingEquiv` preserves non-strict cyclic betweenness. -/
theorem preservesCyclicOrder_pancakeMergeCutUnderlyingEquiv {C : Type*} [CircularOrder C]
    {u v : C} (huv : u ≠ v) : PreservesCyclicOrder (pancakeMergeCutUnderlyingEquiv huv) := by
  intro p q r h
  -- Step 1: Identify `pancakeMergeCutLE` on the pointed arcs with `cutLE u` in `C`.
  have hle_iff : ∀ x₁ x₂ : PancakeMerge {z : C // z = u ∨ sbtw u z v}
        {z : C // z = v ∨ sbtw v z u} ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩,
      pancakeMergeCutLE (⟨u, Or.inl rfl⟩ : {z : C // z = u ∨ sbtw u z v})
        (⟨v, Or.inl rfl⟩ : {z : C // z = v ∨ sbtw v z u}) x₁ x₂ ↔
        cutLE u (pancakeMergeCutUnderlyingEquiv huv x₁).1
          (pancakeMergeCutUnderlyingEquiv huv x₂).1 := by
    rintro ⟨⟨⟨z₁, hz₁⟩, hne₁⟩ | ⟨⟨z₁, hz₁⟩, hne₁⟩⟩ ⟨⟨⟨z₂, hz₂⟩, hne₂⟩ | ⟨⟨z₂, hz₂⟩, hne₂⟩⟩
    · exact subtype_cutLE_iff
    · have hs₁ : sbtw u z₁ v := hz₁.resolve_left fun h ↦ hne₁ (Subtype.ext h)
      have hs₂ : sbtw v z₂ u := hz₂.resolve_left fun h ↦ hne₂ (Subtype.ext h)
      exact iff_of_true trivial (Or.inr (Or.inr (hs₁.trans_right hs₂.cyclic_right)))
    · have hs₁ : sbtw v z₁ u := hz₁.resolve_left fun h ↦ hne₁ (Subtype.ext h)
      have hs₂ : sbtw u z₂ v := hz₂.resolve_left fun h ↦ hne₂ (Subtype.ext h)
      have hlt : cutLT u z₂ z₁ := Or.inr (hs₂.trans_right hs₁.cyclic_right)
      exact iff_of_false id (cutLT_iff_cutLE_and_not_cutLE.mp hlt).2
    · have hs₁ : sbtw v z₁ u := hz₁.resolve_left fun h ↦ hne₁ (Subtype.ext h)
      have hs₂ : sbtw v z₂ u := hz₂.resolve_left fun h ↦ hne₂ (Subtype.ext h)
      have hswap := cutLE_same_arc_swap
        (a := ⟨z₁, ne_right_of_sbtw hs₁, (ne_left_of_sbtw hs₁).symm⟩)
        (b := ⟨z₂, ne_right_of_sbtw hs₂, (ne_left_of_sbtw hs₂).symm⟩) hs₁ hs₂
      exact subtype_cutLE_iff.trans hswap.symm
  -- Step 2: Reconstruct `btw` in `C \ {u, v}` from `cutLE u`.
  rw [PancakeMerge.btw_iff] at h
  rw [← Subtype.coe_btw_coe, btw_iff_cutLE u]
  simpa only [hle_iff] using h

/-- Cutting $C$ along distinct points $u \neq v$ into open intervals $I_1 = (u, v)_{\mathrm{cyc}}$
and $I_2 = (v, u)_{\mathrm{cyc}}$, adjoining each starting endpoint to its open interval, and
pancake-merging $(\{u\} \cup I_1, u)$ with $(\{v\} \cup I_2, v)$ recovers the induced circular
order on $C \setminus \{u, v\}$. -/
@[expose]
noncomputable def pancakeMergeCutEquiv {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    CircleOrderEquiv
      (PancakeMerge {z : C // z = u ∨ sbtw u z v} {z : C // z = v ∨ sbtw v z u}
        ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩)
      {z : C // z ≠ u ∧ z ≠ v} where
  toEquiv := pancakeMergeCutUnderlyingEquiv huv
  map_btw' h := preservesCyclicOrder_pancakeMergeCutUnderlyingEquiv huv h

/-- Definitional unfolding of the underlying `Equiv` of `pancakeMergeCutEquiv`. -/
lemma pancakeMergeCutEquiv_def {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    (pancakeMergeCutEquiv huv).toEquiv = pancakeMergeCutUnderlyingEquiv huv := rfl

/-- Applying `pancakeMergeCutEquiv huv` evaluates `pancakeMergeCutUnderlyingEquiv huv`. -/
@[simp, grind =]
lemma pancakeMergeCutEquiv_apply {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : PancakeMerge {w : C // w = u ∨ sbtw u w v} {w : C // w = v ∨ sbtw v w u}
      ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩) :
    pancakeMergeCutEquiv huv z = pancakeMergeCutUnderlyingEquiv huv z := rfl

/-- Applying the inverse of `pancakeMergeCutEquiv huv` evaluates the inverse of
`pancakeMergeCutUnderlyingEquiv huv`. -/
@[simp, grind =]
lemma pancakeMergeCutEquiv_symm_apply {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : {w : C // w ≠ u ∧ w ≠ v}) :
    (pancakeMergeCutEquiv huv).symm z = (pancakeMergeCutUnderlyingEquiv huv).symm z := rfl

/-- Applying the inverse of `(pancakeMergeCutEquiv huv).toEquiv` evaluates the inverse of
`pancakeMergeCutUnderlyingEquiv huv`. -/
@[grind =]
lemma pancakeMergeCutEquiv_toEquiv_symm_apply {C : Type*} [CircularOrder C] {u v : C}
    (huv : u ≠ v) (z : {w : C // w ≠ u ∧ w ≠ v}) :
    (pancakeMergeCutEquiv huv).toEquiv.symm z = (pancakeMergeCutUnderlyingEquiv huv).symm z := rfl

/-- On a left-summand element `PancakeMerge.inl _ _ a`, `pancakeMergeCutEquiv huv` preserves the
underlying element `a.1.1`. -/
lemma pancakeMergeCutEquiv_inl_val {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (a : {x : {z : C // z = u ∨ sbtw u z v} // x ≠ ⟨u, Or.inl rfl⟩}) :
    (pancakeMergeCutEquiv huv (PancakeMerge.inl _ _ a)).1 = a.1.1 := rfl

/-- On a right-summand element `PancakeMerge.inr _ _ b`, `pancakeMergeCutEquiv huv` preserves the
underlying element `b.1.1`. -/
lemma pancakeMergeCutEquiv_inr_val {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (b : {y : {z : C // z = v ∨ sbtw v z u} // y ≠ ⟨v, Or.inl rfl⟩}) :
    (pancakeMergeCutEquiv huv (PancakeMerge.inr _ _ b)).1 = b.1.1 := rfl

/-- Inverse `CircleOrderEquiv` to `pancakeMergeCutEquiv`: cutting $C \setminus \{u, v\}$ along
$u \neq v$ into its complementary open circular intervals gives a circular order equivalence onto
the pancake merge of $(\{u\} \cup (u, v)_{\mathrm{cyc}}, u)$ and
$(\{v\} \cup (v, u)_{\mathrm{cyc}}, v)$. -/
@[expose]
noncomputable def pancakeCutMergeEquiv {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    CircleOrderEquiv
      {z : C // z ≠ u ∧ z ≠ v}
      (PancakeMerge {z : C // z = u ∨ sbtw u z v} {z : C // z = v ∨ sbtw v z u}
        ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩) :=
  (pancakeMergeCutEquiv huv).symm

/-- Definitional unfolding of `pancakeCutMergeEquiv` as `(pancakeMergeCutEquiv huv).symm`. -/
lemma pancakeCutMergeEquiv_def {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    pancakeCutMergeEquiv huv = (pancakeMergeCutEquiv huv).symm := rfl

/-- Applying `pancakeCutMergeEquiv huv` evaluates `(pancakeMergeCutUnderlyingEquiv huv).symm`. -/
@[simp, grind =]
lemma pancakeCutMergeEquiv_apply {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : {w : C // w ≠ u ∧ w ≠ v}) :
    pancakeCutMergeEquiv huv z = (pancakeMergeCutUnderlyingEquiv huv).symm z := rfl

/-- Applying the inverse of `(pancakeCutMergeEquiv huv).toEquiv` evaluates
`pancakeMergeCutUnderlyingEquiv huv`. -/
@[grind =]
lemma pancakeCutMergeEquiv_toEquiv_symm_apply {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : PancakeMerge {w : C // w = u ∨ sbtw u w v} {w : C // w = v ∨ sbtw v w u}
      ⟨u, Or.inl rfl⟩ ⟨v, Or.inl rfl⟩) :
    (pancakeCutMergeEquiv huv).toEquiv.symm z = pancakeMergeCutUnderlyingEquiv huv z := rfl

/-- The inverse of `pancakeCutMergeEquiv huv` is `pancakeMergeCutEquiv huv`. -/
@[simp, grind =]
lemma pancakeCutMergeEquiv_symm_eq {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v) :
    (pancakeCutMergeEquiv huv).symm = pancakeMergeCutEquiv huv := rfl

/-- Merging after cutting recovers every element of $C \setminus \{u, v\}$. -/
lemma pancakeCutMergeEquiv_apply_symm {C : Type*} [CircularOrder C] {u v : C} (huv : u ≠ v)
    (z : {z : C // z ≠ u ∧ z ≠ v}) :
    pancakeMergeCutEquiv huv (pancakeCutMergeEquiv huv z) = z :=
  (pancakeMergeCutEquiv huv).apply_symm_apply z

end PancakeCuttingAndInversion

section NonVacuityWitnesses

/-- Concrete `Nontrivial` witness for `PancakeMerge` on two copies of `Fin 3` punctured at `0`,
exhibiting distinct elements from the two summand circles. -/
theorem pancakeMerge_finThree_nontrivial : Nontrivial (PancakeMerge (Fin 3) (Fin 3) 0 0) :=
  ⟨PancakeMerge.inl 0 0 ⟨1, by decide⟩, PancakeMerge.inr 0 0 ⟨1, by decide⟩,
    fun h ↦ Sum.inl_ne_inr (congrArg PancakeMerge.toSum h)⟩

/-- Positive `[Nontrivial]` witness for `pancakeMergeCutLE` across summands on
`PancakeMerge (Fin 3) (Fin 3) 0 0`: $\mathrm{inl}(2) \le_{0, 0} \mathrm{inr}(1)$. -/
theorem pancakeMergeCutLE_finThree_inl_two_inr_one :
    pancakeMergeCutLE (0 : Fin 3) (0 : Fin 3)
      (PancakeMerge.inl 0 0 ⟨2, by decide⟩) (PancakeMerge.inr 0 0 ⟨1, by decide⟩) := trivial

/-- Negative `[Nontrivial]` witness for `pancakeMergeCutLE` on `PancakeMerge (Fin 3) (Fin 3) 0 0`:
$\neg (\mathrm{inr}(1) \le_{0, 0} \mathrm{inl}(2))$. -/
theorem not_pancakeMergeCutLE_finThree_inr_one_inl_two :
    ¬ pancakeMergeCutLE (0 : Fin 3) (0 : Fin 3)
      (PancakeMerge.inr 0 0 ⟨1, by decide⟩) (PancakeMerge.inl 0 0 ⟨2, by decide⟩) := id

/-- Positive `[Nontrivial]` witness for clockwise cyclic betweenness `btw` on
`PancakeMerge (Fin 3) (Fin 3) 0 0`: `btw (inl ⟨1, _⟩) (inl ⟨2, _⟩) (inr ⟨1, _⟩)`. -/
theorem btw_pancakeMerge_finThree :
    btw (PancakeMerge.inl (0 : Fin 3) (0 : Fin 3) ⟨1, by decide⟩)
      (PancakeMerge.inl 0 0 ⟨2, by decide⟩) (PancakeMerge.inr 0 0 ⟨1, by decide⟩) := by
  rw [PancakeMerge.btw_iff]
  refine Or.inl ⟨?_, trivial⟩
  rw [pancakeMergeCutLE_inl_inl, cutLE_zero_fin_iff]
  decide

/-- Negative `[Nontrivial]` witness for cyclic betweenness `btw` on
`PancakeMerge (Fin 3) (Fin 3) 0 0`: reversing `(inl ⟨1, _⟩, inl ⟨2, _⟩, inr ⟨1, _⟩)` fails `btw`. -/
theorem not_btw_pancakeMerge_finThree :
    ¬ btw (PancakeMerge.inr (0 : Fin 3) (0 : Fin 3) ⟨1, by decide⟩)
      (PancakeMerge.inl 0 0 ⟨2, by decide⟩) (PancakeMerge.inl 0 0 ⟨1, by decide⟩) := by
  rw [PancakeMerge.btw_iff]
  simp only [pancakeMergeCutLE_inr_inl, pancakeMergeCutLE_inl_inr, pancakeMergeCutLE_inl_inl,
    cutLE_zero_fin_iff, false_and, and_true, and_false, false_or, or_false]
  decide

/-- Positive `[Nontrivial]` witness for strict cyclic betweenness `sbtw` on
`PancakeMerge (Fin 3) (Fin 3) 0 0`: `sbtw (inl ⟨1, _⟩) (inl ⟨2, _⟩) (inr ⟨1, _⟩)`. -/
theorem sbtw_pancakeMerge_finThree :
    sbtw (PancakeMerge.inl (0 : Fin 3) (0 : Fin 3) ⟨1, by decide⟩)
      (PancakeMerge.inl 0 0 ⟨2, by decide⟩) (PancakeMerge.inr 0 0 ⟨1, by decide⟩) :=
  sbtw_iff_btw_not_btw.mpr ⟨btw_pancakeMerge_finThree, not_btw_pancakeMerge_finThree⟩

/-- Negative `[Nontrivial]` witness for strict cyclic betweenness `sbtw` on
`PancakeMerge (Fin 3) (Fin 3) 0 0`: `¬ sbtw (inr ⟨1, _⟩) (inl ⟨2, _⟩) (inl ⟨1, _⟩)`. -/
theorem not_sbtw_pancakeMerge_finThree :
    ¬ sbtw (PancakeMerge.inr (0 : Fin 3) (0 : Fin 3) ⟨1, by decide⟩)
      (PancakeMerge.inl 0 0 ⟨2, by decide⟩) (PancakeMerge.inl 0 0 ⟨1, by decide⟩) :=
  fun h ↦ not_btw_pancakeMerge_finThree h.btw

end NonVacuityWitnesses

end

end PaperLib.Order.Circular
