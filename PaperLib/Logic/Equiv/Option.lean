/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Logic.Equiv.Option

/-!
# Pointed Extensions of Punctured Bijections and Multi-Point Pinning Counts

This module complements `Mathlib.Logic.Equiv.Option` and `TauCeti.Logic.Equiv.Option` with the
explicit pointed extension `PaperLib.Equiv.extendSubtypeNe` of an equivalence between punctured
complements `{x : α // x ≠ a}` and `{y : β // y ≠ b}`, the pointed-bijection restriction
equivalence `PaperLib.Equiv.subtypeEquivSubtypeNe`, their functoriality and relational lifting
characterizations, and exact `Nat.card` counting formulas (together with degenerate zero-count
cases) for bijections between finite types pinned at two points, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Equiv.extendSubtypeNe`: extends `e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}` to `α ≃ β`
  sending `a` to `b`.
* `PaperLib.Equiv.subtypeEquivSubtypeNe`: canonical equivalence
  `{g : α ≃ β // g a = b} ≃ ({x : α // x ≠ a} ≃ {y : β // y ≠ b})`.

## Main results

* `PaperLib.Equiv.extendSubtypeNe_def`, `PaperLib.Equiv.extendSubtypeNe_apply`,
  `PaperLib.Equiv.extendSubtypeNe_self`, `PaperLib.Equiv.extendSubtypeNe_of_ne`,
  `PaperLib.Equiv.extendSubtypeNe_ne_of_ne`: defining formula and pointwise evaluation laws for
  `PaperLib.Equiv.extendSubtypeNe`.
* `PaperLib.Equiv.subtypeEquivSubtypeNe_def`, `PaperLib.Equiv.coe_subtypeEquivSubtypeNe_apply`,
  `PaperLib.Equiv.coe_subtypeEquivSubtypeNe_apply_symm_apply`,
  `PaperLib.Equiv.coe_subtypeEquivSubtypeNe_symm_apply`,
  `PaperLib.Equiv.subtypeEquivSubtypeNe_extendSubtypeNe`,
  `PaperLib.Equiv.extendSubtypeNe_subtypeEquivSubtypeNe`: evaluation and mutual-inverse laws for
  `PaperLib.Equiv.subtypeEquivSubtypeNe` and `PaperLib.Equiv.extendSubtypeNe`.
* `PaperLib.Equiv.extendSubtypeNe_refl`, `PaperLib.Equiv.extendSubtypeNe_symm`,
  `PaperLib.Equiv.extendSubtypeNe_trans`: identity, inverse, and composition laws for
  `PaperLib.Equiv.extendSubtypeNe`.
* `PaperLib.Equiv.forall_extendSubtypeNe_iff`,
  `PaperLib.Equiv.exists_equiv_apply_eq_and_forall_iff`: relational lifting equivalences across
  `PaperLib.Equiv.extendSubtypeNe` and pointed bijections.
* `PaperLib.Equiv.isEmpty_subtype_equiv_apply_eq_of_ne_left`,
  `PaperLib.Equiv.isEmpty_subtype_equiv_apply_eq_of_ne_right`, `PaperLib.Nat.two_le_card_of_ne`,
  `PaperLib.Nat.card_subtype_equiv_apply_eq_of_ne`,
  `PaperLib.Nat.card_subtype_equiv_apply_eq_eq_zero_of_ne_left`,
  `PaperLib.Nat.card_subtype_equiv_apply_eq_eq_zero_of_ne_right`: non-degeneracy bound
  `2 ≤ Nat.card α`, `(Nat.card α - 2)!` counting formula, and degenerate emptiness/zero-cardinality
  theorems for two-point-pinned bijections.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions) & Ch. 6 (Cardinal Numbers), ISBN 978-0-12-238440-0.

## Tags

equiv, bijection, option, punctured complement, finite cardinality
-/

public section

namespace PaperLib

namespace Equiv

section ExtendSubtypeNe

variable {α β γ : Type*}

/-- Extends an equivalence `e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}` between punctured complements
to an equivalence `α ≃ β` sending `a` to `b`. -/
def extendSubtypeNe [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) : α ≃ β :=
  (_root_.Equiv.optionSubtypeNe a).symm.trans
    ((_root_.Equiv.optionCongr e).trans (_root_.Equiv.optionSubtypeNe b))

/-- Unfolding characterization of `PaperLib.Equiv.extendSubtypeNe` via `Equiv.optionSubtypeNe` and
`Equiv.optionCongr`. -/
theorem extendSubtypeNe_def [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    extendSubtypeNe a b e =
      (_root_.Equiv.optionSubtypeNe a).symm.trans
        ((_root_.Equiv.optionCongr e).trans (_root_.Equiv.optionSubtypeNe b)) := by
  rfl

/-- `PaperLib.Equiv.extendSubtypeNe a b e` maps the distinguished point `a` to `b`. -/
@[simp, grind =]
theorem extendSubtypeNe_self [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    extendSubtypeNe a b e a = b := by
  rw [extendSubtypeNe_def, _root_.Equiv.trans_apply, _root_.Equiv.trans_apply,
    _root_.Equiv.optionSubtypeNe_symm_self, _root_.Equiv.optionCongr_apply, Option.map_none,
    _root_.Equiv.optionSubtypeNe_none]

/-- Away from `a`, `PaperLib.Equiv.extendSubtypeNe a b e` agrees with `e`. -/
@[simp, grind =]
theorem extendSubtypeNe_of_ne [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) {x : α} (hx : x ≠ a) :
    extendSubtypeNe a b e x = (e ⟨x, hx⟩ : β) := by
  rw [extendSubtypeNe_def, _root_.Equiv.trans_apply, _root_.Equiv.trans_apply,
    _root_.Equiv.optionSubtypeNe_symm_of_ne hx, _root_.Equiv.optionCongr_apply, Option.map_some,
    _root_.Equiv.optionSubtypeNe_some]

/-- Piecewise evaluation formula for `PaperLib.Equiv.extendSubtypeNe`. -/
theorem extendSubtypeNe_apply [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) (x : α) :
    extendSubtypeNe a b e x = if hx : x = a then b else (e ⟨x, hx⟩ : β) := by
  split_ifs with hx
  · exact hx ▸ extendSubtypeNe_self a b e
  · exact extendSubtypeNe_of_ne a b e hx

/-- For `x ≠ a`, `PaperLib.Equiv.extendSubtypeNe a b e x` avoids the basepoint `b`. -/
theorem extendSubtypeNe_ne_of_ne [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) {x : α} (hx : x ≠ a) :
    extendSubtypeNe a b e x ≠ b := by
  rw [extendSubtypeNe_of_ne a b e hx]
  exact (e ⟨x, hx⟩).2

/-- Extending the identity equivalence on `{x : α // x ≠ a}` at `a` recovers `Equiv.refl α`. -/
@[simp, grind =]
theorem extendSubtypeNe_refl [DecidableEq α] (a : α) :
    extendSubtypeNe a a (_root_.Equiv.refl {x : α // x ≠ a}) = _root_.Equiv.refl α := by
  ext x
  by_cases hx : x = a <;> simp [hx]

/-- Symmetry of `PaperLib.Equiv.extendSubtypeNe` commutes with taking the inverse equivalence. -/
@[simp, grind =]
theorem extendSubtypeNe_symm [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    (extendSubtypeNe a b e).symm = extendSubtypeNe b a e.symm := by
  ext y
  rw [_root_.Equiv.symm_apply_eq]
  by_cases hy : y = b
  · simp [hy]
  · simp [hy, (e.symm ⟨y, hy⟩).2]

/-- Composition of pointed extensions agrees with the pointed extension of the composite. -/
@[simp, grind =]
theorem extendSubtypeNe_trans [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (a : α) (b : β) (c : γ) (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b})
    (e' : {y : β // y ≠ b} ≃ {z : γ // z ≠ c}) :
    (extendSubtypeNe a b e).trans (extendSubtypeNe b c e') =
      extendSubtypeNe a c (e.trans e') := by
  ext x
  by_cases hx : x = a
  · simp [hx]
  · simp [hx, (e ⟨x, hx⟩).2]

/-- Equivalences `g : α ≃ β` sending `a` to `b` correspond bijectively to equivalences between the
punctured complements `{x : α // x ≠ a}` and `{y : β // y ≠ b}`. -/
def subtypeEquivSubtypeNe [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    {g : α ≃ β // g a = b} ≃ ({x : α // x ≠ a} ≃ {y : β // y ≠ b}) :=
  ((_root_.Equiv.equivCongr (_root_.Equiv.optionSubtypeNe a)
    (_root_.Equiv.refl β)).symm.subtypeEquiv fun _ ↦ Iff.rfl).trans (_root_.Equiv.optionSubtype b)

/-- Unfolding characterization of `PaperLib.Equiv.subtypeEquivSubtypeNe`. -/
theorem subtypeEquivSubtypeNe_def [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    subtypeEquivSubtypeNe a b =
      ((_root_.Equiv.equivCongr (_root_.Equiv.optionSubtypeNe a)
        (_root_.Equiv.refl β)).symm.subtypeEquiv
          fun _ ↦ Iff.rfl).trans (_root_.Equiv.optionSubtype b) := by
  rfl

/-- Forward evaluation of `PaperLib.Equiv.subtypeEquivSubtypeNe a b g` on `{x : α // x ≠ a}`. -/
@[simp, grind =]
theorem coe_subtypeEquivSubtypeNe_apply [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (g : {g : α ≃ β // g a = b}) (x : {x : α // x ≠ a}) :
    (subtypeEquivSubtypeNe a b g x : β) = g.1 x.1 := by
  rfl

/-- Inverse evaluation of `PaperLib.Equiv.subtypeEquivSubtypeNe a b g` on `{y : β // y ≠ b}`. -/
@[simp, grind =]
theorem coe_subtypeEquivSubtypeNe_apply_symm_apply [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (g : {g : α ≃ β // g a = b}) (y : {y : β // y ≠ b}) :
    ((subtypeEquivSubtypeNe a b g).symm y : α) = g.1.symm y.1 := by
  apply g.1.injective
  rw [← coe_subtypeEquivSubtypeNe_apply a b g, _root_.Equiv.apply_symm_apply,
    _root_.Equiv.apply_symm_apply]

/-- Restricting `PaperLib.Equiv.extendSubtypeNe a b e` away from `a` recovers `e`. -/
@[simp, grind =]
theorem subtypeEquivSubtypeNe_extendSubtypeNe [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    subtypeEquivSubtypeNe a b ⟨extendSubtypeNe a b e, extendSubtypeNe_self a b e⟩ = e := by
  ext x
  simp [x.2]

/-- The inverse of `PaperLib.Equiv.subtypeEquivSubtypeNe a b` is
`PaperLib.Equiv.extendSubtypeNe a b`. -/
@[simp, grind =]
theorem coe_subtypeEquivSubtypeNe_symm_apply [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    ((subtypeEquivSubtypeNe a b).symm e).1 = extendSubtypeNe a b e :=
  congrArg Subtype.val <|
    (subtypeEquivSubtypeNe a b).symm_apply_eq.mpr
      (subtypeEquivSubtypeNe_extendSubtypeNe a b e).symm

/-- Extending the punctured restriction of a pointed bijection `g` recovers `g.1`. -/
@[simp, grind =]
theorem extendSubtypeNe_subtypeEquivSubtypeNe [DecidableEq α] [DecidableEq β] (a : α) (b : β)
    (g : {g : α ≃ β // g a = b}) :
    extendSubtypeNe a b (subtypeEquivSubtypeNe a b g) = g.1 := by
  rw [← coe_subtypeEquivSubtypeNe_symm_apply, _root_.Equiv.symm_apply_apply]

/-- A relation `R` holds everywhere along `PaperLib.Equiv.extendSubtypeNe a b e` if and only if
`R a b` holds and `R` holds everywhere along `e`. -/
theorem forall_extendSubtypeNe_iff [DecidableEq α] [DecidableEq β] {R : α → β → Prop}
    (a : α) (b : β) (e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}) :
    (∀ x : α, R x (extendSubtypeNe a b e x)) ↔
      R a b ∧ ∀ x : {x : α // x ≠ a}, R x.1 (e x).1 :=
  ⟨fun h ↦ ⟨extendSubtypeNe_self a b e ▸ h a, fun x ↦ extendSubtypeNe_of_ne a b e x.2 ▸ h x.1⟩,
    fun ⟨hab, h⟩ x ↦ by
      rcases eq_or_ne x a with rfl | hx
      · rwa [extendSubtypeNe_self]
      · rw [extendSubtypeNe_of_ne a b e hx]
        exact h ⟨x, hx⟩⟩

/-- There exists an equivalence `g : α ≃ β` sending `a` to `b` and satisfying `R x (g x)` for all
`x` if and only if `R a b` holds and there exists an equivalence `e` between the punctured
complements satisfying `R x.1 (e x).1` for all `x ≠ a`. -/
theorem exists_equiv_apply_eq_and_forall_iff {R : α → β → Prop} (a : α) (b : β) :
    (∃ g : α ≃ β, g a = b ∧ ∀ x, R x (g x)) ↔
      R a b ∧ ∃ e : {x : α // x ≠ a} ≃ {y : β // y ≠ b}, ∀ x, R x.1 (e x).1 := by
  classical
  constructor
  · rintro ⟨g, hga, hR⟩
    exact ⟨hga ▸ hR a, subtypeEquivSubtypeNe a b ⟨g, hga⟩, fun x ↦ hR x.1⟩
  · rintro ⟨hab, e, he⟩
    exact ⟨extendSubtypeNe a b e, extendSubtypeNe_self a b e,
      (forall_extendSubtypeNe_iff a b e).mpr ⟨hab, he⟩⟩

/-- No equivalence `g : α ≃ β` can map two distinct points `a₁ ≠ a₂` to equal targets `b₁ = b₂`. -/
theorem isEmpty_subtype_equiv_apply_eq_of_ne_left {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ ≠ a₂) (hb : b₁ = b₂) :
    IsEmpty {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} :=
  ⟨fun ⟨g, h₁, h₂⟩ ↦ ha (g.injective (h₁.trans (hb.trans h₂.symm)))⟩

/-- No equivalence `g : α ≃ β` can map equal points `a₁ = a₂` to distinct targets `b₁ ≠ b₂`. -/
theorem isEmpty_subtype_equiv_apply_eq_of_ne_right {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ ≠ b₂) :
    IsEmpty {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} :=
  ⟨fun ⟨g, h₁, h₂⟩ ↦ hb (h₁.symm.trans ((congrArg g ha).trans h₂))⟩

end ExtendSubtypeNe

end Equiv

namespace Nat

/-- Any finite type containing two distinct elements has cardinality at least `2`. -/
theorem two_le_card_of_ne {α : Type*} [Finite α] {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    2 ≤ _root_.Nat.card α := by
  let := Fintype.ofFinite α
  have : Nontrivial α := ⟨⟨a₁, a₂, ha⟩⟩
  rw [_root_.Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

/-- Between two finite types of equal cardinality, the number of equivalences `g : α ≃ β` sending
distinct points `a₁ ≠ a₂` to distinct points `b₁ ≠ b₂` is `(Nat.card α - 2)!`. -/
theorem card_subtype_equiv_apply_eq_of_ne {α β : Type*} [Finite α]
    (hαβ : _root_.Nat.card α = _root_.Nat.card β) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    _root_.Nat.card {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} = (_root_.Nat.card α - 2).factorial := by
  classical
  have hcardα : 2 ≤ _root_.Nat.card α := two_le_card_of_ne ha
  have : Finite β := _root_.Nat.finite_of_card_ne_zero (by omega)
  let a₂' : {x : α // x ≠ a₁} := ⟨a₂, ha.symm⟩
  let b₂' : {y : β // y ≠ b₁} := ⟨b₂, hb.symm⟩
  let E₁ : {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} ≃
      {g : {g : α ≃ β // g a₁ = b₁} // g.1 a₂ = b₂} :=
    (_root_.Equiv.subtypeSubtypeEquivSubtypeInter
      (fun g : α ≃ β ↦ g a₁ = b₁) (fun g : α ≃ β ↦ g a₂ = b₂)).symm
  let E₂ : {g : {g : α ≃ β // g a₁ = b₁} // g.1 a₂ = b₂} ≃
      {e : {x : α // x ≠ a₁} ≃ {y : β // y ≠ b₁} // e a₂' = b₂'} :=
    (Equiv.subtypeEquivSubtypeNe a₁ b₁).subtypeEquiv fun g ↦ by
      rw [Subtype.ext_iff, Equiv.coe_subtypeEquivSubtypeNe_apply]
  have hcard_compl :
      _root_.Nat.card {x : α // x ≠ a₁} = _root_.Nat.card {y : β // y ≠ b₁} := by
    let := Fintype.ofFinite α
    let := Fintype.ofFinite β
    simpa [Fintype.card_subtype_compl, _root_.Nat.card_eq_fintype_card] using
      congrArg (· - 1) hαβ
  have hcard_a : _root_.Nat.card {x : α // x ≠ a₁} = _root_.Nat.card α - 1 := by
    let := Fintype.ofFinite α
    simp [Fintype.card_subtype_compl, _root_.Nat.card_eq_fintype_card]
  rw [_root_.Nat.card_congr (E₁.trans E₂),
    _root_.Nat.card_subtype_equiv_apply_eq hcard_compl a₂' b₂', hcard_a, _root_.Nat.sub_sub]

/-- When `a₁ ≠ a₂` and `b₁ = b₂`, the subtype of equivalences `g : α ≃ β` satisfying
`g a₁ = b₁ ∧ g a₂ = b₂` has `Nat.card` equal to `0`. -/
theorem card_subtype_equiv_apply_eq_eq_zero_of_ne_left {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ ≠ a₂) (hb : b₁ = b₂) :
    _root_.Nat.card {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} = 0 := by
  have := Equiv.isEmpty_subtype_equiv_apply_eq_of_ne_left ha hb
  exact _root_.Nat.card_of_isEmpty

/-- When `a₁ = a₂` and `b₁ ≠ b₂`, the subtype of equivalences `g : α ≃ β` satisfying
`g a₁ = b₁ ∧ g a₂ = b₂` has `Nat.card` equal to `0`. -/
theorem card_subtype_equiv_apply_eq_eq_zero_of_ne_right {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ ≠ b₂) :
    _root_.Nat.card {g : α ≃ β // g a₁ = b₁ ∧ g a₂ = b₂} = 0 := by
  have := Equiv.isEmpty_subtype_equiv_apply_eq_of_ne_right ha hb
  exact _root_.Nat.card_of_isEmpty

end Nat

-- Non-vacuity check: two-point-pinned bijections on `Fin 3` have cardinality `(3 - 2)! = 1`,
-- while pinning distinct points to equal targets yields `0`.
example :
    _root_.Nat.card {g : Fin 3 ≃ Fin 3 // g 0 = 1 ∧ g 1 = 2} = 1 ∧
      _root_.Nat.card {g : Fin 3 ≃ Fin 3 // g 0 = 1 ∧ g 1 = 1} = 0 := by
  refine ⟨?_, Nat.card_subtype_equiv_apply_eq_eq_zero_of_ne_left (by decide) rfl⟩
  rw [Nat.card_subtype_equiv_apply_eq_of_ne rfl (by decide) (by decide), _root_.Nat.card_fin]
  rfl

end PaperLib
