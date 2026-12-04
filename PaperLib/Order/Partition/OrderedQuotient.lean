/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Order-Connected Setoids and Linearly Ordered Quotients

An equivalence relation `r : Setoid X` on a preordered type `X` is *order-connected*
(order-convex) if every equivalence class is an order-connected subset of `X`. When `X` is
linearly ordered, the quotient `PaperLib.Setoid.OrderedQuotient r hr` inherits a canonical
`LinearOrder` for which the quotient projection `PaperLib.Setoid.OrderedQuotient.mkOrderHom` is
monotone, coarsening relations `r₁ ≤ r₂` induce functorial order homomorphisms
`PaperLib.Setoid.OrderedQuotient.mapOfLe`, and every monotone map `f : X → Y` into a partial
order factors as an order isomorphism `PaperLib.Setoid.OrderedQuotient.kerOrderIsoRange` from the
kernel quotient onto `Set.range f`.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Setoid.IsOrdConnected`: order-connectedness (order-convexity of equivalence classes)
  for a setoid on a preorder.
* `PaperLib.Setoid.OrderedQuotient`: quotient of a linear order by an order-connected setoid,
  with canonical projection `PaperLib.Setoid.OrderedQuotient.mk`, bundled order homomorphism
  `PaperLib.Setoid.OrderedQuotient.mkOrderHom`, and descent `PaperLib.Setoid.OrderedQuotient.lift`.
* `PaperLib.Setoid.OrderedQuotient.mapOfLe`: functorial order homomorphism induced by `r₁ ≤ r₂`.
* `PaperLib.Setoid.OrderedQuotient.kerOrderIsoRange`: first order-isomorphism theorem
  `OrderedQuotient (Setoid.ker f) _ ≃o Set.range f` for monotone maps into a partial order.

## Main results

* `PaperLib.Setoid.isOrdConnected_iff_forall`: interval characterization of order-connectedness.
* `PaperLib.Setoid.isOrdConnected_ker_of_monotone`, `PaperLib.Setoid.isOrdConnected_bot`,
  `PaperLib.Setoid.isOrdConnected_top`, `PaperLib.Setoid.exists_not_isOrdConnected_fin3`:
  monotone kernels and extreme relations are order-connected, while `Fin 3` admits a
  non-order-connected setoid.
* `PaperLib.Setoid.OrderedQuotient.instLinearOrder`: canonical `LinearOrder` on
  `PaperLib.Setoid.OrderedQuotient r hr`.
* `PaperLib.Setoid.OrderedQuotient.mk_le_mk_iff_le_or_rel`,
  `PaperLib.Setoid.OrderedQuotient.mk_lt_mk_iff_forall_lt`: order and strict-order criteria.
* `PaperLib.Setoid.OrderedQuotient.mapOfLe_unique`, `PaperLib.Setoid.OrderedQuotient.mapOfLe_refl`,
  `PaperLib.Setoid.OrderedQuotient.mapOfLe_comp`: uniqueness and functoriality under coarsening.

## References

* George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  DOI `10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`, MR2768581.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, New York, 2002, DOI `10.1017/cbo9780511809088`,
  ISBN `0-521-78451-4`, MR1902334.
-/

public section

namespace PaperLib

namespace Setoid

section IsOrdConnected

/-- An equivalence relation `r : Setoid X` on a preordered type `X` is *order-connected*
(order-convex) if every equivalence class `{y | r x y}` is `Set.OrdConnected`. -/
@[expose] def IsOrdConnected {X : Type*} [Preorder X] (r : Setoid X) : Prop :=
  ∀ x : X, {y : X | r x y}.OrdConnected

/-- Definitional unfolding of `PaperLib.Setoid.IsOrdConnected`. -/
lemma isOrdConnected_def {X : Type*} [Preorder X] (r : Setoid X) :
    IsOrdConnected r = ∀ x : X, {y : X | r x y}.OrdConnected := rfl

/-- Characterization of `PaperLib.Setoid.IsOrdConnected` in terms of `Set.OrdConnected`
equivalence classes. -/
@[grind =] theorem isOrdConnected_iff {X : Type*} [Preorder X] {r : Setoid X} :
    IsOrdConnected r ↔ ∀ x : X, {y : X | r x y}.OrdConnected := Iff.rfl

/-- Elementwise interval characterization of `PaperLib.Setoid.IsOrdConnected`: `r x z` and
`x ≤ y ≤ z` imply `r x y`. -/
theorem isOrdConnected_iff_forall {X : Type*} [Preorder X] {r : Setoid X} :
    IsOrdConnected r ↔ ∀ ⦃x y z : X⦄, r x z → x ≤ y → y ≤ z → r x y :=
  ⟨fun hr x _ _ hxz hxy hyz ↦ (hr x).out' (r.refl x) hxz ⟨hxy, hyz⟩,
   fun h _ ↦ ⟨fun _ hu _ hz _ hy ↦ r.trans hu (h (r.trans (r.symm hu) hz) hy.1 hy.2)⟩⟩

/-- Elimination rule for `PaperLib.Setoid.IsOrdConnected`: `r x z` and `x ≤ y ≤ z` yield
`r x y`. -/
theorem IsOrdConnected.rel_of_le_of_le {X : Type*} [Preorder X] {r : Setoid X}
    (hr : IsOrdConnected r) {x y z : X} (hxz : r x z) (hxy : x ≤ y) (hyz : y ≤ z) : r x y :=
  isOrdConnected_iff_forall.mp hr hxz hxy hyz

/-- The kernel equivalence relation `Setoid.ker f` of any monotone map `f : X → Y` into a
partially ordered type `Y` is order-connected. -/
theorem isOrdConnected_ker_of_monotone {X Y : Type*} [Preorder X] [PartialOrder Y]
    {f : X → Y} (hf : Monotone f) : IsOrdConnected (_root_.Setoid.ker f) :=
  isOrdConnected_iff_forall.mpr fun _ _ _ hxz hxy hyz ↦
    le_antisymm (hf hxy) ((hf hyz).trans_eq hxz.symm)

/-- On any partially ordered type `X`, the equality setoid `⊥` is order-connected. -/
theorem isOrdConnected_bot (X : Type*) [PartialOrder X] : IsOrdConnected (⊥ : Setoid X) :=
  isOrdConnected_iff_forall.mpr fun _ _ _ hxz hxy hyz ↦
    le_antisymm hxy (hyz.trans_eq hxz.symm)

/-- On any preordered type `X`, the universal setoid `⊤` is order-connected. -/
theorem isOrdConnected_top (X : Type*) [Preorder X] : IsOrdConnected (⊤ : Setoid X) :=
  isOrdConnected_iff_forall.mpr fun _ _ _ _ _ _ ↦ trivial

/-- Negative witness on `Fin 3`: the equivalence relation identifying `0` and `2` while isolating
`1` is not order-connected. -/
theorem exists_not_isOrdConnected_fin3 : ∃ r : Setoid (Fin 3), ¬ IsOrdConnected r := by
  let f : Fin 3 → Bool := fun i ↦ i == 1
  refine ⟨_root_.Setoid.ker f, fun hr ↦ ?_⟩
  have h01 : _root_.Setoid.ker f 0 1 :=
    hr.rel_of_le_of_le (x := 0) (y := 1) (z := 2) rfl (by decide) (by decide)
  exact Bool.noConfusion h01

end IsOrdConnected

section OrderedQuotientSection

/-- Quotient of a linearly ordered type `X` by an order-connected equivalence relation
`r : Setoid X`, equipped with its canonical induced `LinearOrder`. -/
@[ext] structure OrderedQuotient {X : Type*} [LinearOrder X]
    (r : Setoid X) (_ : IsOrdConnected r) where
  /-- Constructor wrapping an equivalence class in `Quotient r`. -/
  ofQuot ::
  /-- Underlying equivalence class in `Quotient r`. -/
  toQuot : Quotient r

namespace OrderedQuotient

section BasicAPI

variable {X : Type*} [LinearOrder X]

/-- Canonical quotient projection `x ↦ [x]_r` into `PaperLib.Setoid.OrderedQuotient r hr`. -/
@[expose] def mk {r : Setoid X} (hr : IsOrdConnected r) (x : X) : OrderedQuotient r hr :=
  ⟨Quotient.mk r x⟩

/-- Definitional unfolding of `PaperLib.Setoid.OrderedQuotient.mk`. -/
lemma mk_def {r : Setoid X} (hr : IsOrdConnected r) (x : X) :
    mk hr x = ⟨Quotient.mk r x⟩ := rfl

/-- Underlying quotient class of `PaperLib.Setoid.OrderedQuotient.mk hr x`. -/
@[simp, grind =] theorem toQuot_mk {r : Setoid X} (hr : IsOrdConnected r) (x : X) :
    (mk hr x).toQuot = Quotient.mk r x := rfl

/-- Induction principle for `PaperLib.Setoid.OrderedQuotient r hr` along `OrderedQuotient.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {r : Setoid X} {hr : IsOrdConnected r}
    {P : OrderedQuotient r hr → Prop} (q : OrderedQuotient r hr)
    (h : ∀ x : X, P (mk hr x)) : P q := by
  cases q with | ofQuot q₀ => exact Quotient.inductionOn q₀ h

/-- `PaperLib.Setoid.OrderedQuotient.mk hr` is surjective. -/
theorem mk_surjective {r : Setoid X} (hr : IsOrdConnected r) : Function.Surjective (mk hr) :=
  fun q ↦ q.inductionOn fun x ↦ ⟨x, rfl⟩

/-- Equality criterion in `PaperLib.Setoid.OrderedQuotient r hr`. -/
@[simp, grind =] theorem mk_eq_mk_iff {r : Setoid X} {hr : IsOrdConnected r} {x y : X} :
    mk hr x = mk hr y ↔ r x y :=
  ⟨fun h ↦ Quotient.exact (congrArg toQuot h), fun h ↦ congrArg ofQuot (Quotient.sound h)⟩

/-- Descends a function respecting `r` to `PaperLib.Setoid.OrderedQuotient r hr`. -/
@[expose] def lift {α : Type*} {r : Setoid X} (hr : IsOrdConnected r) (f : X → α)
    (hf : ∀ a b : X, r a b → f a = f b) (q : OrderedQuotient r hr) : α :=
  Quotient.lift f hf q.toQuot

/-- Evaluation of `PaperLib.Setoid.OrderedQuotient.lift` on a quotient class `mk hr x`. -/
@[simp, grind =] theorem lift_mk {α : Type*} {r : Setoid X} (hr : IsOrdConnected r) (f : X → α)
    (hf : ∀ a b : X, r a b → f a = f b) (x : X) : lift hr f hf (mk hr x) = f x := rfl

/-- `PaperLib.Setoid.OrderedQuotient r hr` is finite whenever `X` is finite. -/
instance instFinite [Finite X] {r : Setoid X} (hr : IsOrdConnected r) :
    Finite (OrderedQuotient r hr) :=
  Finite.of_surjective (mk hr) (mk_surjective hr)

/-- `PaperLib.Setoid.OrderedQuotient r hr` is nonempty whenever `X` is nonempty. -/
instance instNonempty [Nonempty X] {r : Setoid X} (hr : IsOrdConnected r) :
    Nonempty (OrderedQuotient r hr) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨mk hr x⟩

private lemma exists_rel_le_iff_le_or_rel {r : Setoid X} (hr : IsOrdConnected r) {x y : X} :
    (∃ x' y' : X, r x x' ∧ r y y' ∧ x' ≤ y') ↔ x ≤ y ∨ r x y := by
  refine ⟨fun ⟨x', y', hx', hy', hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxy : x ≤ y
    · exact Or.inl hxy
    · have hyx : y < x := lt_of_not_ge hxy
      by_cases hxy' : x ≤ y'
      · exact Or.inr (r.symm (hr.rel_of_le_of_le hy' (le_of_lt hyx) hxy'))
      · have hx'y' : r x' y' :=
          hr.rel_of_le_of_le (r.symm hx') hle (le_of_lt (lt_of_not_ge hxy'))
        exact Or.inr (r.trans hx' (r.trans hx'y' (r.symm hy')))
  · rcases h with hxy | hrel
    · exact ⟨x, y, r.refl x, r.refl y, hxy⟩
    · exact ⟨y, y, hrel, r.refl y, le_rfl⟩

/-- Canonical `LinearOrder` on `PaperLib.Setoid.OrderedQuotient r hr` characterized by
`mk hr x ≤ mk hr y ↔ ∃ x' y', r x x' ∧ r y y' ∧ x' ≤ y'`. -/
noncomputable instance instLinearOrder {r : Setoid X} (hr : IsOrdConnected r) :
    LinearOrder (OrderedQuotient r hr) :=
  let wd (a₁ b₁ a₂ b₂ : X) (hx : r a₁ a₂) (hy : r b₁ b₂) :
      ((∃ x' y' : X, r a₁ x' ∧ r b₁ y' ∧ x' ≤ y') =
        (∃ x' y' : X, r a₂ x' ∧ r b₂ y' ∧ x' ≤ y')) :=
    propext
      ⟨fun ⟨x', y', hx', hy', hle⟩ ↦
        ⟨x', y', r.trans (r.symm hx) hx', r.trans (r.symm hy) hy', hle⟩,
       fun ⟨x', y', hx', hy', hle⟩ ↦
        ⟨x', y', r.trans hx hx', r.trans hy hy', hle⟩⟩
  let leRel (q₁ q₂ : OrderedQuotient r hr) : Prop :=
    Quotient.lift₂ (fun x y : X ↦ ∃ x' y' : X, r x x' ∧ r y y' ∧ x' ≤ y') wd
      q₁.toQuot q₂.toQuot
  { le := leRel
    le_refl q := q.inductionOn fun x ↦ ⟨x, x, r.refl x, r.refl x, le_rfl⟩
    le_trans q₁ q₂ q₃ :=
      q₁.inductionOn fun x ↦ q₂.inductionOn fun y ↦ q₃.inductionOn fun z h₁ h₂ ↦ by
        rcases (exists_rel_le_iff_le_or_rel hr).mp h₁ with hxy | hrxy <;>
          rcases (exists_rel_le_iff_le_or_rel hr).mp h₂ with hyz | hryz
        · exact ⟨x, z, r.refl x, r.refl z, le_trans hxy hyz⟩
        · exact ⟨x, y, r.refl x, r.symm hryz, hxy⟩
        · exact ⟨y, z, hrxy, r.refl z, hyz⟩
        · exact ⟨z, z, r.trans hrxy hryz, r.refl z, le_rfl⟩
    le_antisymm q₁ q₂ :=
      q₁.inductionOn fun x ↦ q₂.inductionOn fun y h₁ h₂ ↦ by
        rcases (exists_rel_le_iff_le_or_rel hr).mp h₁ with hxy | hrxy
        · rcases (exists_rel_le_iff_le_or_rel hr).mp h₂ with hyx | hryx
          · exact congrArg (mk hr) (le_antisymm hxy hyx)
          · exact mk_eq_mk_iff.mpr (r.symm hryx)
        · exact mk_eq_mk_iff.mpr hrxy
    le_total q₁ q₂ :=
      q₁.inductionOn fun x ↦ q₂.inductionOn fun y ↦
        (le_total x y).elim
          (fun hxy ↦ Or.inl ⟨x, y, r.refl x, r.refl y, hxy⟩)
          (fun hyx ↦ Or.inr ⟨y, x, r.refl y, r.refl x, hyx⟩)
    toDecidableLE q₁ q₂ := Classical.dec (leRel q₁ q₂) }

/-- Order comparison of classes in `PaperLib.Setoid.OrderedQuotient r hr` via representatives. -/
@[grind =] theorem mk_le_mk_iff {r : Setoid X} {hr : IsOrdConnected r} {x y : X} :
    mk hr x ≤ mk hr y ↔ ∃ x' y' : X, r x x' ∧ r y y' ∧ x' ≤ y' := Iff.rfl

/-- Representative-free order criterion on `PaperLib.Setoid.OrderedQuotient r hr`:
`mk hr x ≤ mk hr y ↔ x ≤ y ∨ r x y`. -/
theorem mk_le_mk_iff_le_or_rel {r : Setoid X} {hr : IsOrdConnected r} {x y : X} :
    mk hr x ≤ mk hr y ↔ x ≤ y ∨ r x y :=
  exists_rel_le_iff_le_or_rel hr

/-- The quotient projection `PaperLib.Setoid.OrderedQuotient.mk hr` is monotone. -/
theorem monotone_mk {r : Setoid X} (hr : IsOrdConnected r) : Monotone (mk hr) :=
  fun x y hxy ↦ ⟨x, y, r.refl x, r.refl y, hxy⟩

/-- Bundled `OrderHom` quotient projection `X →o PaperLib.Setoid.OrderedQuotient r hr`. -/
@[expose] def mkOrderHom {r : Setoid X} (hr : IsOrdConnected r) : X →o OrderedQuotient r hr :=
  ⟨mk hr, monotone_mk hr⟩

/-- Definitional unfolding of `PaperLib.Setoid.OrderedQuotient.mkOrderHom`. -/
lemma mkOrderHom_def {r : Setoid X} (hr : IsOrdConnected r) :
    (mkOrderHom hr : X → OrderedQuotient r hr) = mk hr := rfl

/-- Evaluation of `PaperLib.Setoid.OrderedQuotient.mkOrderHom`. -/
@[simp, grind =] theorem mkOrderHom_apply {r : Setoid X} (hr : IsOrdConnected r) (x : X) :
    mkOrderHom hr x = mk hr x := rfl

/-- Strict order characterization on `PaperLib.Setoid.OrderedQuotient r hr`:
`mk hr x < mk hr y` iff every representative of `x` is strictly below every representative
of `y`. -/
theorem mk_lt_mk_iff_forall_lt {r : Setoid X} {hr : IsOrdConnected r} {x y : X} :
    mk hr x < mk hr y ↔ ∀ x' y' : X, r x x' → r y y' → x' < y' := by
  rw [lt_iff_not_ge, mk_le_mk_iff]
  exact ⟨fun hnot x' y' hx' hy' ↦ lt_of_not_ge fun hyx ↦ hnot ⟨y', x', hy', hx', hyx⟩,
    fun hall ⟨y', x', hy', hx', hyx⟩ ↦ not_lt_of_ge hyx (hall x' y' hx' hy')⟩

/-- Canonical monotone factor map `OrderedQuotient r₁ hr₁ →o OrderedQuotient r₂ hr₂` whenever
`r₁ ≤ r₂`. -/
@[expose] def mapOfLe {r₁ r₂ : Setoid X} (hr₁ : IsOrdConnected r₁) (hr₂ : IsOrdConnected r₂)
    (hle : r₁ ≤ r₂) : OrderedQuotient r₁ hr₁ →o OrderedQuotient r₂ hr₂ where
  toFun := lift hr₁ (mk hr₂) fun _ _ h ↦ mk_eq_mk_iff.mpr (hle h)
  monotone' q₁ q₂ := q₁.inductionOn fun _ ↦ q₂.inductionOn fun _ ⟨x', y', hx', hy', hxy'⟩ ↦
    ⟨x', y', hle hx', hle hy', hxy'⟩

/-- Definitional unfolding of `PaperLib.Setoid.OrderedQuotient.mapOfLe`. -/
lemma mapOfLe_def {r₁ r₂ : Setoid X} (hr₁ : IsOrdConnected r₁) (hr₂ : IsOrdConnected r₂)
    (hle : r₁ ≤ r₂) :
    (mapOfLe hr₁ hr₂ hle : OrderedQuotient r₁ hr₁ → OrderedQuotient r₂ hr₂) =
      lift hr₁ (mk hr₂) (fun _ _ h ↦ mk_eq_mk_iff.mpr (hle h)) := rfl

/-- Evaluation of `PaperLib.Setoid.OrderedQuotient.mapOfLe` on a quotient class `mk hr₁ x`. -/
@[simp, grind =] theorem mapOfLe_mk {r₁ r₂ : Setoid X}
    (hr₁ : IsOrdConnected r₁) (hr₂ : IsOrdConnected r₂) (hle : r₁ ≤ r₂) (x : X) :
    mapOfLe hr₁ hr₂ hle (mk hr₁ x) = mk hr₂ x := rfl

/-- Uniqueness of the coarsening order homomorphism `PaperLib.Setoid.OrderedQuotient.mapOfLe`:
any order homomorphism `g` sending `mk hr₁ x` to `mk hr₂ x` equals `mapOfLe hr₁ hr₂ hle`. -/
theorem mapOfLe_unique {r₁ r₂ : Setoid X} (hr₁ : IsOrdConnected r₁) (hr₂ : IsOrdConnected r₂)
    (hle : r₁ ≤ r₂) {g : OrderedQuotient r₁ hr₁ →o OrderedQuotient r₂ hr₂}
    (hg : ∀ x : X, g (mk hr₁ x) = mk hr₂ x) : g = mapOfLe hr₁ hr₂ hle :=
  DFunLike.ext g (mapOfLe hr₁ hr₂ hle) fun q ↦ q.inductionOn fun x ↦ hg x

/-- Functoriality on identities for `PaperLib.Setoid.OrderedQuotient.mapOfLe`. -/
@[simp, grind =] theorem mapOfLe_refl {r : Setoid X} (hr : IsOrdConnected r) :
    mapOfLe hr hr le_rfl = OrderHom.id := by
  ext q; exact q.inductionOn fun _ ↦ rfl

/-- Functoriality on compositions for `PaperLib.Setoid.OrderedQuotient.mapOfLe`. -/
@[simp, grind =] theorem mapOfLe_comp {r₁ r₂ r₃ : Setoid X}
    (hr₁ : IsOrdConnected r₁) (hr₂ : IsOrdConnected r₂) (hr₃ : IsOrdConnected r₃)
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (mapOfLe hr₂ hr₃ h₂₃).comp (mapOfLe hr₁ hr₂ h₁₂) = mapOfLe hr₁ hr₃ (h₁₂.trans h₂₃) := by
  ext q; exact q.inductionOn fun _ ↦ rfl

/-- First order-isomorphism theorem for monotone maps out of a linear order:
`OrderedQuotient (Setoid.ker f) (PaperLib.Setoid.isOrdConnected_ker_of_monotone hf) ≃o Set.range f`.
-/
noncomputable def kerOrderIsoRange {Y : Type*} [PartialOrder Y] {f : X → Y} (hf : Monotone f) :
    OrderedQuotient (_root_.Setoid.ker f) (isOrdConnected_ker_of_monotone hf) ≃o Set.range f :=
  let hr := isOrdConnected_ker_of_monotone hf
  let g : OrderedQuotient (_root_.Setoid.ker f) hr → Set.range f :=
    lift hr (fun x ↦ ⟨f x, ⟨x, rfl⟩⟩) fun _ _ h ↦ Subtype.ext h
  have hbij : Function.Bijective g :=
    ⟨fun q₁ q₂ ↦ q₁.inductionOn fun x ↦ q₂.inductionOn fun y hEq ↦
        mk_eq_mk_iff.mpr (congrArg Subtype.val hEq),
     fun ⟨_, x, rfl⟩ ↦ ⟨mk hr x, rfl⟩⟩
  { toEquiv := Equiv.ofBijective g hbij
    map_rel_iff' := fun {q₁ q₂} ↦ q₁.inductionOn fun x ↦ q₂.inductionOn fun y ↦ by
      change f x ≤ f y ↔ mk hr x ≤ mk hr y
      refine ⟨fun hfxy ↦ ?_, fun ⟨x', y', hx', hy', hxy'⟩ ↦ ?_⟩
      · rcases le_or_gt x y with hxy | hyx
        · exact monotone_mk hr hxy
        · exact (mk_eq_mk_iff.mpr (le_antisymm hfxy (hf (le_of_lt hyx)))).le
      · calc
          f x = f x' := hx'
          _ ≤ f y' := hf hxy'
          _ = f y := hy'.symm }

/-- Value of `PaperLib.Setoid.OrderedQuotient.kerOrderIsoRange hf` on a quotient class. -/
@[simp, grind =] theorem coe_kerOrderIsoRange_mk {Y : Type*} [PartialOrder Y] {f : X → Y}
    (hf : Monotone f) (x : X) :
    (kerOrderIsoRange hf (mk (isOrdConnected_ker_of_monotone hf) x) : Y) = f x := by
  dsimp [kerOrderIsoRange]
  rfl

end BasicAPI

end OrderedQuotient

end OrderedQuotientSection

end Setoid

end PaperLib
