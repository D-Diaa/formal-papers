module

public import PaperLib.Order.Interval.BiorderDensity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder
import PaperLib.Order.Interval.BiorderRepresentation

/-!
# Interval Orders, Ferrers Relations, and Fishburn Biorder Representations

This module develops the relational and order-theoretic theory of Ferrers binary relations,
biorder numerical representations, Fishburn interval orders, `(2 + 2)`-freeness, and strict
nondegenerate real interval representations, entirely under standard Lean axioms.

## Main Definitions

* `PaperLib.Order.SemiorderFerrersCompare.IsFerrersRelation`: a binary relation `r : α → β → Prop`
  satisfying the Ferrers (biorder) axiom `r a x → r b y → r a y ∨ r b x` (alias of
  `Order.IsBiorder`).
* `PaperLib.Order.SemiorderFerrersCompare.ferrersSuccSet`, `ferrersPredSet`, `ferrersSuccSets`, and
  `ferrersPredSets`: successor and predecessor sets and their families.
* `PaperLib.Order.SemiorderFerrersCompare.ferrersLeftLe`, `ferrersRightLe`, `ferrersLeftLt`, and
  `ferrersRightLt`: weak and strict trace orders, with trace quotients `FerrersLeftQuotient`
  and `FerrersRightQuotient`.
* `PaperLib.Order.SemiorderFerrersCompare.IsBiorderRealRep`: strict real numerical representation
  `∀ a x, r a x ↔ u a < v x` of a binary relation (alias of `Order.RepresentsBiorder`).
* `PaperLib.Order.SemiorderFerrersCompare.IsIntervalOrder` and `IsTwoPlusTwoFreeRel`: Fishburn
  interval orders and `(2 + 2)`-free binary relations.
* `PaperLib.Order.SemiorderFerrersCompare.IsStrictRealIntervalRep`: strict nondegenerate real
  interval representation `(∀ x, l x < r x) ∧ ∀ x y, lt x y ↔ r x < l y`.

## Main Results

* `isFerrersRelation_iff_succSet_nested` and `isFerrersRelation_iff_predSet_nested`:
  characterizations of Ferrers relations via inclusion chains of successor and predecessor sets.
* `IsFerrersRelation.linearOrderLeftQuotient`, `IsFerrersRelation.linearOrderRightQuotient`,
  `IsFerrersRelation.linearOrderSuccSets`, and `IsFerrersRelation.linearOrderPredSets`:
  linear orders induced by a Ferrers relation on its trace quotients and set families.
* `exists_nat_biorderRep_of_finite`, `isFerrersRelation_iff_exists_biorderRealRep_of_finite`,
  and `isFerrersRelation_iff_exists_biorderRealRep_of_countable_left`: finite integer-rank and
  countable real biorder representation theorems.
* `isTwoPlusTwoFreeRel_iff_isEmpty_orderEmbedding` and `intervalOrder_iff_twoPlusTwoFree_ferrers`:
  exact equivalence between interval orders, irreflexive `(2 + 2)`-free relations, irreflexive
  Ferrers relations, and nested predecessor/successor sets.
* `card_ferrersPredSets_eq_card_ferrersSuccSets`: Fishburn's cardinality equality between the
  distinct strict predecessor sets and distinct strict successor sets of a finite interval order.
* `fishburn_finiteIntervalOrder_realIntervals` and
  `fishburn_countableIntervalOrder_realIntervals`: Fishburn's strict nondegenerate real interval
  representation theorems for finite and countable interval orders.
-/

public section

namespace PaperLib.Order.SemiorderFerrersCompare

universe u v

/-! ### Section 1: Ferrers Binary Relations and Staircase Nestedness -/

section FerrersRelations

variable {α : Type u} {β : Type v}

/-- A binary relation `r : α → β → Prop` is a *Ferrers relation* (equivalently, a *biorder*) if
whenever `r a x` and `r b y` hold, at least one of the cross-relations `r a y` or `r b x` holds. -/
abbrev IsFerrersRelation (r : α → β → Prop) : Prop := _root_.Order.IsBiorder r

/-- Definitional unfolding of `IsFerrersRelation`. -/
theorem isFerrersRelation_def (r : α → β → Prop) :
    IsFerrersRelation r = ∀ ⦃a b : α⦄ ⦃x y : β⦄, r a x → r b y → r a y ∨ r b x :=
  _root_.Order.isBiorder_def r

/-- Logical characterization of `IsFerrersRelation`. -/
theorem isFerrersRelation_iff {r : α → β → Prop} :
    IsFerrersRelation r ↔ ∀ ⦃a b : α⦄ ⦃x y : β⦄, r a x → r b y → r a y ∨ r b x :=
  _root_.Order.isBiorder_iff

/-- Elimination rule for `IsFerrersRelation`. -/
theorem IsFerrersRelation.step {r : α → β → Prop} (hr : IsFerrersRelation r)
    {a b : α} {x y : β} (hax : r a x) (hby : r b y) : r a y ∨ r b x :=
  hr.ferrers hax hby

/-- The empty relation is a Ferrers relation. -/
theorem isFerrersRelation_empty : IsFerrersRelation (fun (_ : α) (_ : β) ↦ False) :=
  _root_.Order.isBiorder_empty

/-- The universal relation is a Ferrers relation. -/
theorem isFerrersRelation_top : IsFerrersRelation (fun (_ : α) (_ : β) ↦ True) :=
  _root_.Order.isBiorder_top

/-- The transpose (flip) of a Ferrers relation is a Ferrers relation. -/
theorem IsFerrersRelation.flip {r : α → β → Prop} (hr : IsFerrersRelation r) :
    IsFerrersRelation (_root_.flip r) :=
  _root_.Order.IsBiorder.flip hr

/-- A relation is Ferrers if and only if its transpose is Ferrers. -/
theorem isFerrersRelation_flip_iff {r : α → β → Prop} :
    IsFerrersRelation (_root_.flip r) ↔ IsFerrersRelation r :=
  _root_.Order.isBiorder_flip_iff

/-- The complement of a Ferrers relation is a Ferrers relation. -/
theorem IsFerrersRelation.compl {r : α → β → Prop} (hr : IsFerrersRelation r) :
    IsFerrersRelation (fun a x ↦ ¬ r a x) := by
  rw [isFerrersRelation_iff]
  intro a b x y hax hby
  by_contra h
  push Not at h
  exact (hr.ferrers h.1 h.2).elim hax hby

/-- A relation is Ferrers if and only if its complement is Ferrers. -/
@[simp] theorem isFerrersRelation_compl_iff {r : α → β → Prop} :
    IsFerrersRelation (fun a x ↦ ¬ r a x) ↔ IsFerrersRelation r := by
  refine ⟨fun h ↦ isFerrersRelation_iff.mpr fun a b x y hax hby ↦ ?_,
    IsFerrersRelation.compl⟩
  simpa using h.compl.ferrers (not_not.mpr hax) (not_not.mpr hby)

/-- The dual complement `fun x a ↦ ¬ r a x` of a Ferrers relation is a Ferrers relation. -/
theorem IsFerrersRelation.dualCompl {r : α → β → Prop} (hr : IsFerrersRelation r) :
    IsFerrersRelation (fun x a ↦ ¬ r a x) :=
  _root_.Order.IsBiorder.flip hr.compl

/-- A relation is Ferrers if and only if its dual complement is Ferrers. -/
theorem isFerrersRelation_dualCompl_iff {r : α → β → Prop} :
    IsFerrersRelation (fun x a ↦ ¬ r a x) ↔ IsFerrersRelation r :=
  ⟨fun h ↦ isFerrersRelation_compl_iff.mp (_root_.Order.IsBiorder.flip h),
    IsFerrersRelation.dualCompl⟩

/-- Pullback (comap) of a Ferrers relation along arbitrary maps preserves the Ferrers property. -/
theorem IsFerrersRelation.comap {α' : Type*} {β' : Type*} {r : α → β → Prop}
    (hr : IsFerrersRelation r) (f : α' → α) (g : β' → β) :
    IsFerrersRelation (fun a' x' ↦ r (f a') (g x')) :=
  _root_.Order.IsBiorder.comap hr f g

/-- Pullback along surjective maps reflects and preserves the Ferrers property. -/
theorem isFerrersRelation_comap_iff {α' : Type*} {β' : Type*} {r : α → β → Prop}
    {f : α' → α} {g : β' → β} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsFerrersRelation (fun a' x' ↦ r (f a') (g x')) ↔ IsFerrersRelation r :=
  _root_.Order.isBiorder_comap_iff hf hg

/-- The successor set `{x : β | r a x}` of `a : α` under `r`. -/
def ferrersSuccSet (r : α → β → Prop) (a : α) : Set β := {x | r a x}

/-- Definitional unfolding of `ferrersSuccSet`. -/
theorem ferrersSuccSet_def (r : α → β → Prop) (a : α) :
    ferrersSuccSet r a = {x | r a x} := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `ferrersSuccSet`. -/
@[simp] theorem mem_ferrersSuccSet {r : α → β → Prop} {a : α} {x : β} :
    x ∈ ferrersSuccSet r a ↔ r a x := Iff.rfl

/-- The predecessor set `{a : α | r a x}` of `x : β` under `r`. -/
def ferrersPredSet (r : α → β → Prop) (x : β) : Set α := {a | r a x}

/-- Definitional unfolding of `ferrersPredSet`. -/
theorem ferrersPredSet_def (r : α → β → Prop) (x : β) :
    ferrersPredSet r x = {a | r a x} := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `ferrersPredSet`. -/
@[simp] theorem mem_ferrersPredSet {r : α → β → Prop} {x : β} {a : α} :
    a ∈ ferrersPredSet r x ↔ r a x := Iff.rfl

/-- Successor sets of the transposed relation coincide with predecessor sets of the original. -/
@[simp] theorem ferrersSuccSet_flip (r : α → β → Prop) (x : β) :
    ferrersSuccSet (_root_.flip r) x = ferrersPredSet r x := Set.ext fun _ ↦ Iff.rfl

/-- Predecessor sets of the transposed relation coincide with successor sets of the original. -/
@[simp] theorem ferrersPredSet_flip (r : α → β → Prop) (a : α) :
    ferrersPredSet (_root_.flip r) a = ferrersSuccSet r a := Set.ext fun _ ↦ Iff.rfl

/-- Staircase characterization via successor sets: `r` is a Ferrers relation if and only if its
successor sets are pairwise comparable by inclusion. -/
theorem isFerrersRelation_iff_succSet_nested {r : α → β → Prop} :
    IsFerrersRelation r ↔
      ∀ a b : α, ferrersSuccSet r a ⊆ ferrersSuccSet r b ∨
        ferrersSuccSet r b ⊆ ferrersSuccSet r a := by
  rw [isFerrersRelation_iff]
  constructor
  · intro hr a b
    by_cases h : ferrersSuccSet r a ⊆ ferrersSuccSet r b
    · exact Or.inl h
    · right
      rcases Set.not_subset.mp h with ⟨x, hax, hbx⟩
      intro y hby
      exact (hr hax hby).elim id (fun hbx' ↦ False.elim (hbx hbx'))
  · intro h a b x y hax hby
    exact (h a b).elim (fun hab ↦ Or.inr (hab hax)) (fun hba ↦ Or.inl (hba hby))

/-- Staircase characterization via predecessor sets: `r` is a Ferrers relation if and only if its
predecessor sets are pairwise comparable by inclusion. -/
theorem isFerrersRelation_iff_predSet_nested {r : α → β → Prop} :
    IsFerrersRelation r ↔
      ∀ x y : β, ferrersPredSet r x ⊆ ferrersPredSet r y ∨
        ferrersPredSet r y ⊆ ferrersPredSet r x := by
  rw [← isFerrersRelation_flip_iff, isFerrersRelation_iff_succSet_nested]
  simp

/-- The family of all distinct successor sets `{ferrersSuccSet r a | a : α}`. -/
def ferrersSuccSets (r : α → β → Prop) : Set (Set β) := {s | ∃ a : α, ferrersSuccSet r a = s}

/-- Definitional unfolding of `ferrersSuccSets`. -/
theorem ferrersSuccSets_def (r : α → β → Prop) :
    ferrersSuccSets r = {s | ∃ a : α, ferrersSuccSet r a = s} := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `ferrersSuccSets`. -/
theorem mem_ferrersSuccSets {r : α → β → Prop} {s : Set β} :
    s ∈ ferrersSuccSets r ↔ ∃ a : α, ferrersSuccSet r a = s := Iff.rfl

/-- The family of all distinct predecessor sets `{ferrersPredSet r x | x : β}`. -/
def ferrersPredSets (r : α → β → Prop) : Set (Set α) := {s | ∃ x : β, ferrersPredSet r x = s}

/-- Definitional unfolding of `ferrersPredSets`. -/
theorem ferrersPredSets_def (r : α → β → Prop) :
    ferrersPredSets r = {s | ∃ x : β, ferrersPredSet r x = s} := Set.ext fun _ ↦ Iff.rfl

/-- Membership in `ferrersPredSets`. -/
theorem mem_ferrersPredSets {r : α → β → Prop} {s : Set α} :
    s ∈ ferrersPredSets r ↔ ∃ x : β, ferrersPredSet r x = s := Iff.rfl

/-- Each successor set belongs to `ferrersSuccSets r`. -/
theorem ferrersSuccSet_mem_ferrersSuccSets (r : α → β → Prop) (a : α) :
    ferrersSuccSet r a ∈ ferrersSuccSets r := ⟨a, rfl⟩

/-- Each predecessor set belongs to `ferrersPredSets r`. -/
theorem ferrersPredSet_mem_ferrersPredSets (r : α → β → Prop) (x : β) :
    ferrersPredSet r x ∈ ferrersPredSets r := ⟨x, rfl⟩

end FerrersRelations

/-! ### Section 2: Left and Right Traces, Total Preorders, and Quotient Linear Orders -/

section TracesAndQuotients

variable {α : Type u} {β : Type v}

/-- The weak left trace preorder of `r`: `a` precedes `b` when every successor of `b` is a
successor of `a`. -/
abbrev ferrersLeftLe (r : α → β → Prop) (a b : α) : Prop :=
  _root_.Order.weakLeftTrace r a b

/-- Definitional unfolding of `ferrersLeftLe`. -/
theorem ferrersLeftLe_def (r : α → β → Prop) (a b : α) :
    ferrersLeftLe r a b = (ferrersSuccSet r b ⊆ ferrersSuccSet r a) :=
  propext _root_.Order.weakLeftTrace_iff_forall

/-- Characterization of `ferrersLeftLe`. -/
theorem ferrersLeftLe_iff {r : α → β → Prop} {a b : α} :
    ferrersLeftLe r a b ↔ ferrersSuccSet r b ⊆ ferrersSuccSet r a :=
  _root_.Order.weakLeftTrace_iff_forall

/-- The weak right trace preorder of `r`: `x` precedes `y` when every predecessor of `x` is a
predecessor of `y`. -/
abbrev ferrersRightLe (r : α → β → Prop) (x y : β) : Prop :=
  _root_.Order.weakRightTrace r x y

/-- Definitional unfolding of `ferrersRightLe`. -/
theorem ferrersRightLe_def (r : α → β → Prop) (x y : β) :
    ferrersRightLe r x y = (ferrersPredSet r x ⊆ ferrersPredSet r y) :=
  propext _root_.Order.weakRightTrace_iff_forall

/-- Characterization of `ferrersRightLe`. -/
theorem ferrersRightLe_iff {r : α → β → Prop} {x y : β} :
    ferrersRightLe r x y ↔ ferrersPredSet r x ⊆ ferrersPredSet r y :=
  _root_.Order.weakRightTrace_iff_forall

/-- The strict left trace order of `r`: `ferrersSuccSet r b ⊂ ferrersSuccSet r a`. -/
def ferrersLeftLt (r : α → β → Prop) (a b : α) : Prop :=
  ferrersSuccSet r b ⊂ ferrersSuccSet r a

/-- Definitional unfolding of `ferrersLeftLt`. -/
theorem ferrersLeftLt_def (r : α → β → Prop) (a b : α) :
    ferrersLeftLt r a b = (ferrersSuccSet r b ⊂ ferrersSuccSet r a) := propext Iff.rfl

/-- Characterization of `ferrersLeftLt`. -/
theorem ferrersLeftLt_iff {r : α → β → Prop} {a b : α} :
    ferrersLeftLt r a b ↔ ferrersSuccSet r b ⊂ ferrersSuccSet r a := Iff.rfl

/-- The strict right trace order of `r`: `ferrersPredSet r x ⊂ ferrersPredSet r y`. -/
def ferrersRightLt (r : α → β → Prop) (x y : β) : Prop :=
  ferrersPredSet r x ⊂ ferrersPredSet r y

/-- Definitional unfolding of `ferrersRightLt`. -/
theorem ferrersRightLt_def (r : α → β → Prop) (x y : β) :
    ferrersRightLt r x y = (ferrersPredSet r x ⊂ ferrersPredSet r y) := propext Iff.rfl

/-- Characterization of `ferrersRightLt`. -/
theorem ferrersRightLt_iff {r : α → β → Prop} {x y : β} :
    ferrersRightLt r x y ↔ ferrersPredSet r x ⊂ ferrersPredSet r y := Iff.rfl

/-- `ferrersLeftLe r` is a preorder on `α` for any binary relation `r`. -/
theorem isPreorder_ferrersLeftLe (r : α → β → Prop) : IsPreorder α (ferrersLeftLe r) :=
  _root_.Order.isPreorder_weakLeftTrace r

/-- `ferrersRightLe r` is a preorder on `β` for any binary relation `r`. -/
theorem isPreorder_ferrersRightLe (r : α → β → Prop) : IsPreorder β (ferrersRightLe r) :=
  _root_.Order.isPreorder_weakRightTrace r

/-- `ferrersLeftLt r` is a strict order on `α`. -/
theorem isStrictOrder_ferrersLeftLt (r : α → β → Prop) : IsStrictOrder α (ferrersLeftLt r) where
  irrefl _ := lt_irrefl _
  trans _ _ _ hab hbc := lt_trans hbc hab

/-- `ferrersRightLt r` is a strict order on `β`. -/
theorem isStrictOrder_ferrersRightLt (r : α → β → Prop) : IsStrictOrder β (ferrersRightLt r) where
  irrefl _ := lt_irrefl _
  trans _ _ _ hxy hyz := lt_trans hxy hyz

/-- `r` is a Ferrers relation if and only if its weak left trace is total. -/
theorem isFerrersRelation_iff_total_ferrersLeftLe {r : α → β → Prop} :
    IsFerrersRelation r ↔ Std.Total (ferrersLeftLe r) :=
  _root_.Order.isBiorder_iff_total_weakLeftTrace

/-- `r` is a Ferrers relation if and only if its weak right trace is total. -/
theorem isFerrersRelation_iff_total_ferrersRightLe {r : α → β → Prop} :
    IsFerrersRelation r ↔ Std.Total (ferrersRightLe r) :=
  _root_.Order.isBiorder_iff_total_weakRightTrace

/-- The weak left trace of a Ferrers relation is a total preorder. -/
theorem IsFerrersRelation.totalPreorder_ferrersLeftLe {r : α → β → Prop}
    (hr : IsFerrersRelation r) :
    IsPreorder α (ferrersLeftLe r) ∧ Std.Total (ferrersLeftLe r) :=
  ⟨isPreorder_ferrersLeftLe r, isFerrersRelation_iff_total_ferrersLeftLe.mp hr⟩

/-- The weak right trace of a Ferrers relation is a total preorder. -/
theorem IsFerrersRelation.totalPreorder_ferrersRightLe {r : α → β → Prop}
    (hr : IsFerrersRelation r) :
    IsPreorder β (ferrersRightLe r) ∧ Std.Total (ferrersRightLe r) :=
  ⟨isPreorder_ferrersRightLe r, isFerrersRelation_iff_total_ferrersRightLe.mp hr⟩

/-- Left trace equivalence: `a` and `b` have identical successor sets under `r`. -/
abbrev ferrersLeftEquiv (r : α → β → Prop) (a b : α) : Prop :=
  _root_.Order.leftTraceEquiv r a b

/-- Definitional unfolding of `ferrersLeftEquiv`. -/
theorem ferrersLeftEquiv_def (r : α → β → Prop) (a b : α) :
    ferrersLeftEquiv r a b = (ferrersSuccSet r a = ferrersSuccSet r b) :=
  propext (_root_.Order.leftTraceEquiv_iff_forall.trans
    (Set.ext_iff (a := ferrersSuccSet r a) (b := ferrersSuccSet r b)).symm)

/-- Characterization of `ferrersLeftEquiv`. -/
theorem ferrersLeftEquiv_iff {r : α → β → Prop} {a b : α} :
    ferrersLeftEquiv r a b ↔ ferrersSuccSet r a = ferrersSuccSet r b :=
  _root_.Order.leftTraceEquiv_iff_forall.trans
    (Set.ext_iff (a := ferrersSuccSet r a) (b := ferrersSuccSet r b)).symm

/-- Right trace equivalence: `x` and `y` have identical predecessor sets under `r`. -/
abbrev ferrersRightEquiv (r : α → β → Prop) (x y : β) : Prop :=
  _root_.Order.rightTraceEquiv r x y

/-- Definitional unfolding of `ferrersRightEquiv`. -/
theorem ferrersRightEquiv_def (r : α → β → Prop) (x y : β) :
    ferrersRightEquiv r x y = (ferrersPredSet r x = ferrersPredSet r y) :=
  propext (_root_.Order.rightTraceEquiv_iff_forall.trans
    (Set.ext_iff (a := ferrersPredSet r x) (b := ferrersPredSet r y)).symm)

/-- Characterization of `ferrersRightEquiv`. -/
theorem ferrersRightEquiv_iff {r : α → β → Prop} {x y : β} :
    ferrersRightEquiv r x y ↔ ferrersPredSet r x = ferrersPredSet r y :=
  _root_.Order.rightTraceEquiv_iff_forall.trans
    (Set.ext_iff (a := ferrersPredSet r x) (b := ferrersPredSet r y)).symm

/-- Setoid on `α` identifying elements with the same successor set under `r`. -/
abbrev ferrersLeftSetoid (r : α → β → Prop) : Setoid α :=
  _root_.Order.leftTraceSetoid r

/-- Setoid on `β` identifying elements with the same predecessor set under `r`. -/
abbrev ferrersRightSetoid (r : α → β → Prop) : Setoid β :=
  _root_.Order.rightTraceSetoid r

/-- Quotient of `α` by left trace equivalence. -/
abbrev FerrersLeftQuotient (r : α → β → Prop) : Type u :=
  _root_.Order.LeftTraceQuotient r

/-- Canonical projection into `FerrersLeftQuotient r`. -/
abbrev FerrersLeftQuotient.mk (r : α → β → Prop) (a : α) : FerrersLeftQuotient r :=
  Quotient.mk (_root_.Order.leftTraceSetoid r) a

/-- Equality criterion in `FerrersLeftQuotient r`. -/
@[simp] theorem FerrersLeftQuotient.mk_eq_mk_iff {r : α → β → Prop} {a b : α} :
    FerrersLeftQuotient.mk r a = FerrersLeftQuotient.mk r b ↔
      ferrersSuccSet r a = ferrersSuccSet r b :=
  _root_.Order.leftTraceQuotient_mk_eq_mk.trans ferrersLeftEquiv_iff

/-- Surjectivity of `FerrersLeftQuotient.mk`. -/
theorem FerrersLeftQuotient.surjective_mk (r : α → β → Prop) :
    Function.Surjective (FerrersLeftQuotient.mk r) := Quotient.mk_surjective

/-- Quotient of `β` by right trace equivalence. -/
abbrev FerrersRightQuotient (r : α → β → Prop) : Type v :=
  _root_.Order.RightTraceQuotient r

/-- Canonical projection into `FerrersRightQuotient r`. -/
abbrev FerrersRightQuotient.mk (r : α → β → Prop) (x : β) : FerrersRightQuotient r :=
  Quotient.mk (_root_.Order.rightTraceSetoid r) x

/-- Equality criterion in `FerrersRightQuotient r`. -/
@[simp] theorem FerrersRightQuotient.mk_eq_mk_iff {r : α → β → Prop} {x y : β} :
    FerrersRightQuotient.mk r x = FerrersRightQuotient.mk r y ↔
      ferrersPredSet r x = ferrersPredSet r y :=
  _root_.Order.rightTraceQuotient_mk_eq_mk.trans ferrersRightEquiv_iff

/-- Surjectivity of `FerrersRightQuotient.mk`. -/
theorem FerrersRightQuotient.surjective_mk (r : α → β → Prop) :
    Function.Surjective (FerrersRightQuotient.mk r) := Quotient.mk_surjective

private def leftQuotientLe (r : α → β → Prop) :
    FerrersLeftQuotient r → FerrersLeftQuotient r → Prop :=
  Quotient.lift₂ (ferrersLeftLe r) fun a₁ b₁ a₂ b₂ ha hb ↦
    propext <| by
      have ha' : ferrersSuccSet r a₁ = ferrersSuccSet r a₂ :=
        ferrersLeftEquiv_iff.mp (_root_.Order.leftTraceSetoid_rel.mp ha)
      have hb' : ferrersSuccSet r b₁ = ferrersSuccSet r b₂ :=
        ferrersLeftEquiv_iff.mp (_root_.Order.leftTraceSetoid_rel.mp hb)
      simp only [ferrersLeftLe_iff, ha', hb']

private def rightQuotientLe (r : α → β → Prop) :
    FerrersRightQuotient r → FerrersRightQuotient r → Prop :=
  Quotient.lift₂ (ferrersRightLe r) fun x₁ y₁ x₂ y₂ hx hy ↦
    propext <| by
      have hx' : ferrersPredSet r x₁ = ferrersPredSet r x₂ :=
        ferrersRightEquiv_iff.mp (_root_.Order.rightTraceSetoid_rel.mp hx)
      have hy' : ferrersPredSet r y₁ = ferrersPredSet r y₂ :=
        ferrersRightEquiv_iff.mp (_root_.Order.rightTraceSetoid_rel.mp hy)
      simp only [ferrersRightLe_iff, hx', hy']

/-- Linear order on `FerrersLeftQuotient r` induced by the weak left trace of a Ferrers
relation. -/
@[instance_reducible]
noncomputable def IsFerrersRelation.linearOrderLeftQuotient {r : α → β → Prop}
    (hr : IsFerrersRelation r) : LinearOrder (FerrersLeftQuotient r) := by
  classical
  refine
    { le := leftQuotientLe r
      le_refl := fun q ↦ Quotient.inductionOn q fun a ↦ (isPreorder_ferrersLeftLe r).refl a
      le_trans := fun q₁ q₂ q₃ ↦
        Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ hab hbc ↦
          (isPreorder_ferrersLeftLe r).trans _ _ _ hab hbc
      le_antisymm := fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun _ _ hab hba ↦
          Quotient.sound (_root_.Order.leftTraceSetoid_rel.mpr
            (_root_.Order.leftTraceEquiv_iff.mpr ⟨hab, hba⟩))
      le_total := fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun a b ↦ hr.totalPreorder_ferrersLeftLe.2.total a b
      toDecidableLE := Classical.decRel _ }

/-- On quotient classes, `≤` in `linearOrderLeftQuotient` agrees with `ferrersLeftLe`. -/
theorem IsFerrersRelation.linearOrderLeftQuotient_le_iff {r : α → β → Prop}
    (hr : IsFerrersRelation r) (a b : α) :
    @LE.le _ hr.linearOrderLeftQuotient.toLE
        (FerrersLeftQuotient.mk r a) (FerrersLeftQuotient.mk r b) ↔
      ferrersLeftLe r a b := Iff.rfl

/-- Linear order on `FerrersRightQuotient r` induced by the weak right trace of a Ferrers
relation. -/
@[instance_reducible]
noncomputable def IsFerrersRelation.linearOrderRightQuotient {r : α → β → Prop}
    (hr : IsFerrersRelation r) : LinearOrder (FerrersRightQuotient r) := by
  classical
  refine
    { le := rightQuotientLe r
      le_refl := fun q ↦ Quotient.inductionOn q fun x ↦ (isPreorder_ferrersRightLe r).refl x
      le_trans := fun q₁ q₂ q₃ ↦
        Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ hxy hyz ↦
          (isPreorder_ferrersRightLe r).trans _ _ _ hxy hyz
      le_antisymm := fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun _ _ hxy hyx ↦
          Quotient.sound (_root_.Order.rightTraceSetoid_rel.mpr
            (_root_.Order.rightTraceEquiv_iff.mpr ⟨hxy, hyx⟩))
      le_total := fun q₁ q₂ ↦
        Quotient.inductionOn₂ q₁ q₂ fun x y ↦ hr.totalPreorder_ferrersRightLe.2.total x y
      toDecidableLE := Classical.decRel _ }

/-- On quotient classes, `≤` in `linearOrderRightQuotient` agrees with `ferrersRightLe`. -/
theorem IsFerrersRelation.linearOrderRightQuotient_le_iff {r : α → β → Prop}
    (hr : IsFerrersRelation r) (x y : β) :
    @LE.le _ hr.linearOrderRightQuotient.toLE
        (FerrersRightQuotient.mk r x) (FerrersRightQuotient.mk r y) ↔
      ferrersRightLe r x y := Iff.rfl

/-- For a Ferrers relation, the family `ferrersSuccSets r` of distinct successor sets is linearly
ordered by set inclusion `⊆`. -/
@[instance_reducible]
noncomputable def IsFerrersRelation.linearOrderSuccSets {r : α → β → Prop}
    (hr : IsFerrersRelation r) : LinearOrder (ferrersSuccSets r) := by
  classical
  refine
    { le := fun s t ↦ s.1 ⊆ t.1
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun _ _ _ ↦ Set.Subset.trans
      le_antisymm := fun _ _ hst hts ↦ Subtype.ext (Set.Subset.antisymm hst hts)
      le_total := fun s t ↦ by
        rcases s.2 with ⟨a, ha⟩
        rcases t.2 with ⟨b, hb⟩
        rw [← ha, ← hb]
        exact (isFerrersRelation_iff_succSet_nested.mp hr) a b
      toDecidableLE := Classical.decRel _ }

/-- In `linearOrderSuccSets`, `s ≤ t` is set inclusion `s.1 ⊆ t.1`. -/
theorem IsFerrersRelation.linearOrderSuccSets_le_iff {r : α → β → Prop}
    (hr : IsFerrersRelation r) (s t : ferrersSuccSets r) :
    @LE.le _ hr.linearOrderSuccSets.toLE s t ↔ s.1 ⊆ t.1 := Iff.rfl

/-- For a Ferrers relation, the family `ferrersPredSets r` of distinct predecessor sets is linearly
ordered by set inclusion `⊆`. -/
@[instance_reducible]
noncomputable def IsFerrersRelation.linearOrderPredSets {r : α → β → Prop}
    (hr : IsFerrersRelation r) : LinearOrder (ferrersPredSets r) := by
  classical
  refine
    { le := fun s t ↦ s.1 ⊆ t.1
      le_refl := fun _ ↦ Set.Subset.rfl
      le_trans := fun _ _ _ ↦ Set.Subset.trans
      le_antisymm := fun _ _ hst hts ↦ Subtype.ext (Set.Subset.antisymm hst hts)
      le_total := fun s t ↦ by
        rcases s.2 with ⟨x, hx⟩
        rcases t.2 with ⟨y, hy⟩
        rw [← hx, ← hy]
        exact (isFerrersRelation_iff_predSet_nested.mp hr) x y
      toDecidableLE := Classical.decRel _ }

/-- In `linearOrderPredSets`, `s ≤ t` is set inclusion `s.1 ⊆ t.1`. -/
theorem IsFerrersRelation.linearOrderPredSets_le_iff {r : α → β → Prop}
    (hr : IsFerrersRelation r) (s t : ferrersPredSets r) :
    @LE.le _ hr.linearOrderPredSets.toLE s t ↔ s.1 ⊆ t.1 := Iff.rfl

end TracesAndQuotients

/-! ### Section 3: Biorder Real Numerical Representations -/

section BiorderRepresentation

variable {α : Type u} {β : Type v}

/-- A pair `(u, v)` of real-valued functions is a *biorder real representation* of `r` if
`r a x ↔ u a < v x` for all `a : α` and `x : β`. -/
abbrev IsBiorderRealRep (r : α → β → Prop) (u : α → ℝ) (v : β → ℝ) : Prop :=
  _root_.Order.RepresentsBiorder r u v

/-- Definitional unfolding of `IsBiorderRealRep`. -/
theorem isBiorderRealRep_def (r : α → β → Prop) (u : α → ℝ) (v : β → ℝ) :
    IsBiorderRealRep r u v = ∀ a : α, ∀ x : β, r a x ↔ u a < v x :=
  _root_.Order.representsBiorder_def r u v

/-- Characterization of `IsBiorderRealRep`. -/
theorem isBiorderRealRep_iff {r : α → β → Prop} {u : α → ℝ} {v : β → ℝ} :
    IsBiorderRealRep r u v ↔ ∀ a : α, ∀ x : β, r a x ↔ u a < v x :=
  _root_.Order.representsBiorder_iff

/-- Every relation admitting a biorder real representation is a Ferrers relation. -/
theorem IsBiorderRealRep.isFerrersRelation {r : α → β → Prop} {u : α → ℝ} {v : β → ℝ}
    (h : IsBiorderRealRep r u v) : IsFerrersRelation r :=
  _root_.Order.RepresentsBiorder.isBiorder h

/-- Flipping a biorder real representation negates and swaps the two functions. -/
theorem IsBiorderRealRep.flip {r : α → β → Prop} {u : α → ℝ} {v : β → ℝ}
    (h : IsBiorderRealRep r u v) :
    IsBiorderRealRep (_root_.flip r) (fun x ↦ -v x) (fun a ↦ -u a) :=
  _root_.Order.RepresentsBiorder.flip h

/-- Composing a biorder real representation with a strictly monotone real function yields another
representation. -/
theorem IsBiorderRealRep.comp_strictMono {r : α → β → Prop} {u : α → ℝ} {v : β → ℝ}
    {φ : ℝ → ℝ} (h : IsBiorderRealRep r u v) (hφ : StrictMono φ) :
    IsBiorderRealRep r (φ ∘ u) (φ ∘ v) :=
  _root_.Order.RepresentsBiorder.comp_strictMono h hφ

/-- Pullback of a biorder real representation along maps `f` and `g`. -/
theorem IsBiorderRealRep.comap {α' : Type*} {β' : Type*} {r : α → β → Prop}
    {u : α → ℝ} {v : β → ℝ} (h : IsBiorderRealRep r u v) (f : α' → α) (g : β' → β) :
    IsBiorderRealRep (fun a' x' ↦ r (f a') (g x')) (u ∘ f) (v ∘ g) :=
  isBiorderRealRep_iff.mpr fun a' x' ↦ (isBiorderRealRep_iff.mp h) (f a') (g x')

/-- Explicit finite Ferrers staircase rank construction: every Ferrers relation between finite
types admits integer ranks `u : α → ℕ` and `v : β → ℕ` such that `r a x ↔ u a ≤ v x`. -/
theorem exists_nat_biorderRep_of_finite [Finite α] [Finite β] {r : α → β → Prop}
    (hr : IsFerrersRelation r) :
    ∃ (u : α → ℕ) (v : β → ℕ), ∀ a x, r a x ↔ u a ≤ v x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let P : β → Finset α := fun x ↦ Finset.univ.filter (fun a ↦ r a x)
  let fam : Finset (Finset α) := Finset.univ.image P
  let u : α → ℕ := fun a ↦ (fam.filter (fun s ↦ a ∉ s)).card
  let v : β → ℕ := fun x ↦ (fam.filter (fun s ↦ s ⊂ P x)).card
  refine ⟨u, v, fun a x ↦ ?_⟩
  have hchain : ∀ s t : Finset α, s ∈ fam → t ∈ fam → s ⊆ t ∨ t ⊆ s := by
    intro s t hs ht
    rcases Finset.mem_image.mp hs with ⟨y, -, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨z, -, rfl⟩
    rcases (isFerrersRelation_iff_predSet_nested.mp hr) y z with hyz | hzy
    · exact Or.inl fun c hc ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hyz hc
    · exact Or.inr fun c hc ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hzy hc
  have hPx_mem : P x ∈ fam := Finset.mem_image_of_mem P (Finset.mem_univ x)
  constructor
  · intro hax
    have ha_in : a ∈ P x := by simp [P, hax]
    refine Finset.card_le_card fun s hs ↦ ?_
    simp only [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    rcases hchain s (P x) hs.1 hPx_mem with hsub | hsup
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hs.2 (heq ▸ ha_in)⟩
    · exact False.elim (hs.2 (hsup ha_in))
  · intro huv
    by_contra hax
    have ha_not : a ∉ P x := by simp [P, hax]
    have hss : fam.filter (fun s ↦ s ⊂ P x) ⊂ fam.filter (fun s ↦ a ∉ s) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨P x, by simp [hPx_mem, ha_not], by simp⟩
      · intro s hs
        simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, fun has ↦ ha_not (hs.2.1 has)⟩
    exact not_lt_of_ge huv (Finset.card_lt_card hss)

/-- A binary relation between finite types is a Ferrers relation if and only if it admits a
strict real biorder representation. -/
theorem isFerrersRelation_iff_exists_biorderRealRep_of_finite [Finite α] [Finite β]
    (r : α → β → Prop) :
    IsFerrersRelation r ↔ ∃ (u : α → ℝ) (v : β → ℝ), IsBiorderRealRep r u v := by
  constructor
  · intro hr
    rcases exists_nat_biorderRep_of_finite hr with ⟨u, v, huv⟩
    refine ⟨fun a ↦ (u a : ℝ), fun x ↦ (v x : ℝ) + 1 / 2, isBiorderRealRep_iff.mpr fun a x ↦ ?_⟩
    rw [huv a x]
    refine ⟨fun hle ↦ by linarith [Nat.cast_le (α := ℝ).mpr hle], fun hlt ↦ ?_⟩
    by_contra hnot
    have hgt : (v x : ℝ) + 1 ≤ (u a : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
    linarith
  · rintro ⟨u, v, h⟩
    exact h.isFerrersRelation

/-- Countable-left biorder representation theorem: when `α` is countable, `r : α → β → Prop` is
a Ferrers relation if and only if it admits a biorder real representation. -/
theorem isFerrersRelation_iff_exists_biorderRealRep_of_countable_left [Countable α]
    (r : α → β → Prop) :
    IsFerrersRelation r ↔ ∃ (u : α → ℝ) (v : β → ℝ), IsBiorderRealRep r u v := by
  constructor
  · intro hr
    exact _root_.Order.isBiorderRepresentable_iff.mp hr.isBiorderRepresentable_of_countable_left
  · rintro ⟨u, v, h⟩
    exact h.isFerrersRelation

/-- Countable-right biorder representation theorem: when `β` is countable, `r : α → β → Prop` is
a Ferrers relation if and only if it admits a biorder real representation. -/
theorem isFerrersRelation_iff_exists_biorderRealRep_of_countable_right [Countable β]
    (r : α → β → Prop) :
    IsFerrersRelation r ↔ ∃ (u : α → ℝ) (v : β → ℝ), IsBiorderRealRep r u v := by
  constructor
  · intro hr
    exact _root_.Order.isBiorderRepresentable_iff.mp hr.isBiorderRepresentable_of_countable_right
  · rintro ⟨u, v, h⟩
    exact h.isFerrersRelation

end BiorderRepresentation

/-! ### Section 4: Fishburn Interval Orders and `(2 + 2)`-Freeness -/

section IntervalOrders

variable {α : Type u} {β : Type v}

/-- A binary relation `lt : α → α → Prop` is a *Fishburn interval order* if it is irreflexive
and satisfies the Ferrers condition `lt x y → lt z w → lt x w ∨ lt z y`. -/
def IsIntervalOrder (lt : α → α → Prop) : Prop :=
  (∀ x : α, ¬ lt x x) ∧ ∀ ⦃x y z w : α⦄, lt x y → lt z w → lt x w ∨ lt z y

/-- Definitional unfolding of `IsIntervalOrder`. -/
theorem isIntervalOrder_def (lt : α → α → Prop) :
    IsIntervalOrder lt =
      ((∀ x : α, ¬ lt x x) ∧ ∀ ⦃x y z w : α⦄, lt x y → lt z w → lt x w ∨ lt z y) :=
  propext Iff.rfl

/-- Characterization of `IsIntervalOrder`. -/
theorem isIntervalOrder_iff {lt : α → α → Prop} :
    IsIntervalOrder lt ↔
      (∀ x : α, ¬ lt x x) ∧ ∀ ⦃x y z w : α⦄, lt x y → lt z w → lt x w ∨ lt z y := Iff.rfl

/-- Every interval order is irreflexive. -/
theorem IsIntervalOrder.irrefl {lt : α → α → Prop} (h : IsIntervalOrder lt) (x : α) :
    ¬ lt x x := h.1 x

/-- Every interval order is a Ferrers relation. -/
theorem IsIntervalOrder.isFerrersRelation {lt : α → α → Prop} (h : IsIntervalOrder lt) :
    IsFerrersRelation lt := isFerrersRelation_iff.mpr fun _ _ _ _ hax hby ↦ h.2 hax hby

/-- Every interval order is asymmetric. -/
theorem IsIntervalOrder.asymm {lt : α → α → Prop} (h : IsIntervalOrder lt) {x y : α}
    (hxy : lt x y) : ¬ lt y x := fun hyx ↦ (h.2 hxy hyx).elim (h.1 x) (h.1 y)

/-- Every interval order is transitive. -/
theorem IsIntervalOrder.trans {lt : α → α → Prop} (h : IsIntervalOrder lt) {x y z : α}
    (hxy : lt x y) (hyz : lt y z) : lt x z :=
  (h.2 hxy hyz).elim id (fun hyy ↦ False.elim (h.1 y hyy))

/-- Every interval order is a strict order (`IsStrictOrder`). -/
theorem IsIntervalOrder.isStrictOrder {lt : α → α → Prop} (h : IsIntervalOrder lt) :
    IsStrictOrder α lt where
  irrefl := h.1
  trans _ _ _ := h.trans

/-- The dual (flipped) relation of an interval order is an interval order. -/
theorem IsIntervalOrder.flip {lt : α → α → Prop} (h : IsIntervalOrder lt) :
    IsIntervalOrder (_root_.flip lt) :=
  ⟨h.1, fun _ _ _ _ hxy hzw ↦ h.isFerrersRelation.flip.ferrers hxy hzw⟩

/-- A relation is an interval order if and only if its dual is an interval order. -/
@[simp] theorem isIntervalOrder_flip_iff {lt : α → α → Prop} :
    IsIntervalOrder (_root_.flip lt) ↔ IsIntervalOrder lt :=
  ⟨IsIntervalOrder.flip, IsIntervalOrder.flip⟩

/-- Pulling back an interval order along any function yields an interval order. -/
theorem IsIntervalOrder.comap {lt : α → α → Prop} (h : IsIntervalOrder lt) (f : β → α) :
    IsIntervalOrder (fun x y ↦ lt (f x) (f y)) :=
  ⟨fun x ↦ h.1 (f x), fun _ _ _ _ hxy hzw ↦ h.2 hxy hzw⟩

/-- Pulling back along a surjective function preserves and reflects `IsIntervalOrder`. -/
theorem isIntervalOrder_comap_iff {lt : α → α → Prop} {f : β → α}
    (hf : Function.Surjective f) :
    IsIntervalOrder (fun x y ↦ lt (f x) (f y)) ↔ IsIntervalOrder lt := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun _ _ _ _ hxy hzw ↦ ?_⟩, fun h ↦ h.comap f⟩
  · rcases hf x with ⟨b, rfl⟩
    exact h.1 b
  · exact ((isFerrersRelation_comap_iff hf hf).mp h.isFerrersRelation).ferrers hxy hzw

/-- Order isomorphisms preserve and reflect `IsIntervalOrder` on strict orders of partial orders. -/
theorem isIntervalOrder_iff_of_orderIso [PartialOrder α] [PartialOrder β] (e : α ≃o β) :
    IsIntervalOrder (· < · : α → α → Prop) ↔ IsIntervalOrder (· < · : β → β → Prop) := by
  have heq : (· < · : α → α → Prop) = fun x y ↦ e x < e y := by
    funext x y
    exact propext e.lt_iff_lt.symm
  rw [heq]
  exact isIntervalOrder_comap_iff e.surjective

/-- A binary relation `lt` is *`(2 + 2)`-free* if it contains no quadruple `(a, b, c, d)` with
`lt a b`, `lt c d`, `¬ lt a d`, and `¬ lt c b`. -/
def IsTwoPlusTwoFreeRel (lt : α → α → Prop) : Prop :=
  ¬ ∃ a b c d : α, lt a b ∧ lt c d ∧ ¬ lt a d ∧ ¬ lt c b

/-- Definitional unfolding of `IsTwoPlusTwoFreeRel`. -/
theorem isTwoPlusTwoFreeRel_def (lt : α → α → Prop) :
    IsTwoPlusTwoFreeRel lt = ¬ ∃ a b c d : α, lt a b ∧ lt c d ∧ ¬ lt a d ∧ ¬ lt c b :=
  propext Iff.rfl

/-- Characterization of `IsTwoPlusTwoFreeRel`. -/
theorem isTwoPlusTwoFreeRel_iff {lt : α → α → Prop} :
    IsTwoPlusTwoFreeRel lt ↔ ¬ ∃ a b c d : α, lt a b ∧ lt c d ∧ ¬ lt a d ∧ ¬ lt c b := Iff.rfl

/-- `(2 + 2)`-freeness is equivalent to the Ferrers property. -/
theorem isTwoPlusTwoFreeRel_iff_isFerrersRelation {lt : α → α → Prop} :
    IsTwoPlusTwoFreeRel lt ↔ IsFerrersRelation lt := by
  rw [isTwoPlusTwoFreeRel_iff, isFerrersRelation_iff]
  constructor
  · intro h a c b d hab hcd
    by_contra hnot
    push Not at hnot
    exact h ⟨a, b, c, d, hab, hcd, hnot.1, hnot.2⟩
  · rintro h ⟨a, b, c, d, hab, hcd, had, hcb⟩
    exact (h hab hcd).elim had hcb

/-- Induced `PartialOrder` on `α` from a strict order `IsStrictOrder α lt` via reflexive closure
`x ≤ y ↔ lt x y ∨ x = y`. -/
@[instance_reducible]
def strictOrderPartialOrder (lt : α → α → Prop) (h : IsStrictOrder α lt) : PartialOrder α where
  le x y := lt x y ∨ x = y
  lt := lt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with hxy | rfl
    · rcases hyz with hyz | rfl
      · exact Or.inl (h.trans _ _ _ hxy hyz)
      · exact Or.inl hxy
    · exact hyz
  lt_iff_le_not_ge x y := by
    refine ⟨fun hxy ↦ ⟨Or.inl hxy, ?_⟩, fun ⟨hxy, hnot⟩ ↦ ?_⟩
    · rintro (hyx | rfl)
      · exact h.irrefl _ (h.trans _ _ _ hxy hyx)
      · exact h.irrefl _ hxy
    · rcases hxy with hxy | rfl
      · exact hxy
      · exact False.elim (hnot (Or.inr rfl))
  le_antisymm _ _ hxy hyx := by
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | rfl
      · exact False.elim (h.irrefl _ (h.trans _ _ _ hxy hyx))
      · rfl
    · rfl

/-- Characterization of `≤` in `strictOrderPartialOrder`. -/
theorem strictOrderPartialOrder_le_iff {lt : α → α → Prop} (h : IsStrictOrder α lt) (x y : α) :
    @LE.le _ (strictOrderPartialOrder lt h).toLE x y ↔ lt x y ∨ x = y := Iff.rfl

/-- Characterization of `<` in `strictOrderPartialOrder`. -/
theorem strictOrderPartialOrder_lt_iff {lt : α → α → Prop} (h : IsStrictOrder α lt) (x y : α) :
    @LT.lt _ (strictOrderPartialOrder lt h).toLT x y ↔ lt x y := Iff.rfl

/-- On any partial order, `IsTwoPlusTwoFreeRel (· < ·)` is equivalent to forbidding an order
embedding of the disjoint union poset `Fin 2 ⊕ Fin 2`. -/
theorem isTwoPlusTwoFreeRel_iff_isEmpty_orderEmbedding [PartialOrder α] :
    IsTwoPlusTwoFreeRel (· < · : α → α → Prop) ↔ IsEmpty ((Fin 2 ⊕ Fin 2) ↪o α) := by
  constructor
  · intro hfree
    refine ⟨fun f ↦ ?_⟩
    have hab : f (Sum.inl 0) < f (Sum.inl 1) := f.lt_iff_lt.mpr (Sum.LiftRel.inl (by decide))
    have hcd : f (Sum.inr 0) < f (Sum.inr 1) := f.lt_iff_lt.mpr (Sum.LiftRel.inr (by decide))
    have had : ¬ f (Sum.inl 0) < f (Sum.inr 1) := fun hlt ↦ by
      have hle : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≤ Sum.inr 1 :=
        f.le_iff_le.mp (le_of_lt hlt)
      cases hle
    have hcb : ¬ f (Sum.inr 0) < f (Sum.inl 1) := fun hlt ↦ by
      have hle : (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2) ≤ Sum.inl 1 :=
        f.le_iff_le.mp (le_of_lt hlt)
      cases hle
    exact hfree ⟨f (Sum.inl 0), f (Sum.inl 1), f (Sum.inr 0), f (Sum.inr 1), hab, hcd, had, hcb⟩
  · intro hempty
    by_contra hnot
    rw [isTwoPlusTwoFreeRel_iff, not_not] at hnot
    rcases hnot with ⟨a, b, c, d, hab, hcd, had, hcb⟩
    have h_not_le_ad : ¬ a ≤ d := fun h ↦ by
      rcases lt_or_eq_of_le h with hlt | rfl
      · exact had hlt
      · exact hcb (lt_trans hcd hab)
    have h_not_le_cb : ¬ c ≤ b := fun h ↦ by
      rcases lt_or_eq_of_le h with hlt | rfl
      · exact hcb hlt
      · exact had (lt_trans hab hcd)
    have h_not_le_ac : ¬ a ≤ c := fun h ↦ had (lt_of_le_of_lt h hcd)
    have h_not_le_bd : ¬ b ≤ d := fun h ↦ had (lt_of_lt_of_le hab h)
    have h_not_le_bc : ¬ b ≤ c := fun h ↦ had (lt_trans (lt_of_lt_of_le hab h) hcd)
    have h_not_le_ca : ¬ c ≤ a := fun h ↦ hcb (lt_of_le_of_lt h hab)
    have h_not_le_db : ¬ d ≤ b := fun h ↦ hcb (lt_of_lt_of_le hcd h)
    have h_not_le_da : ¬ d ≤ a := fun h ↦ hcb (lt_trans (lt_of_lt_of_le hcd h) hab)
    let fn : Fin 2 ⊕ Fin 2 → α
      | Sum.inl 0 => a
      | Sum.inl 1 => b
      | Sum.inr 0 => c
      | Sum.inr 1 => d
    have hmap : ∀ u v : Fin 2 ⊕ Fin 2, fn u ≤ fn v ↔ u ≤ v := by
      intro u v
      rcases u with u | u <;> fin_cases u <;> rcases v with v | v <;> fin_cases v
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨fun _ ↦ Sum.LiftRel.inl (by decide), fun _ ↦ le_of_lt hab⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_ac h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_ad h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim ((not_le_of_gt hab) h), fun h ↦ by
          cases h with | inl h' => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h')⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_bc h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_bd h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_ca h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_cb h), fun h ↦ by cases h⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
      · exact ⟨fun _ ↦ Sum.LiftRel.inr (by decide), fun _ ↦ le_of_lt hcd⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_da h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim (h_not_le_db h), fun h ↦ by cases h⟩
      · exact ⟨fun h ↦ False.elim ((not_le_of_gt hcd) h), fun h ↦ by
          cases h with | inr h' => exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h')⟩
      · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hinj : Function.Injective fn := fun u v huv ↦
      le_antisymm ((hmap u v).mp (le_of_eq huv)) ((hmap v u).mp (le_of_eq huv.symm))
    exact hempty.false ⟨⟨fn, hinj⟩, fun {u v} ↦ hmap u v⟩

/-- For any strict order `lt`, `IsTwoPlusTwoFreeRel lt` is equivalent to forbidding an order
embedding of `Fin 2 ⊕ Fin 2` into the induced partial order `strictOrderPartialOrder lt h`. -/
theorem isTwoPlusTwoFreeRel_iff_isEmpty_orderEmbedding_of_isStrictOrder {lt : α → α → Prop}
    (h : IsStrictOrder α lt) :
    IsTwoPlusTwoFreeRel lt ↔
      IsEmpty (@OrderEmbedding (Fin 2 ⊕ Fin 2) α _ (strictOrderPartialOrder lt h).toLE) := by
  let _ : PartialOrder α := strictOrderPartialOrder lt h
  exact isTwoPlusTwoFreeRel_iff_isEmpty_orderEmbedding

/-- Exact five-way characterization of Fishburn interval orders: `IsIntervalOrder lt` is
equivalent to irreflexivity paired with `(2 + 2)`-freeness, the Ferrers property, nested
predecessor sets, or nested successor sets. -/
theorem intervalOrder_iff_twoPlusTwoFree_ferrers (lt : α → α → Prop) :
    (IsIntervalOrder lt ↔ (∀ x : α, ¬ lt x x) ∧ IsTwoPlusTwoFreeRel lt) ∧
    (IsIntervalOrder lt ↔ (∀ x : α, ¬ lt x x) ∧ IsFerrersRelation lt) ∧
    (IsIntervalOrder lt ↔
      (∀ x : α, ¬ lt x x) ∧
        ∀ x y : α, ferrersPredSet lt x ⊆ ferrersPredSet lt y ∨
          ferrersPredSet lt y ⊆ ferrersPredSet lt x) ∧
    (IsIntervalOrder lt ↔
      (∀ x : α, ¬ lt x x) ∧
        ∀ x y : α, ferrersSuccSet lt x ⊆ ferrersSuccSet lt y ∨
          ferrersSuccSet lt y ⊆ ferrersSuccSet lt x) := by
  have hferr : IsIntervalOrder lt ↔ (∀ x : α, ¬ lt x x) ∧ IsFerrersRelation lt :=
    ⟨fun h ↦ ⟨h.1, h.isFerrersRelation⟩,
      fun ⟨hirr, hf⟩ ↦ ⟨hirr, fun _ _ _ _ hxy hzw ↦ hf.ferrers hxy hzw⟩⟩
  refine ⟨?_, hferr, ?_, ?_⟩
  · rw [hferr, isTwoPlusTwoFreeRel_iff_isFerrersRelation]
  · rw [hferr, isFerrersRelation_iff_predSet_nested]
  · rw [hferr, isFerrersRelation_iff_succSet_nested]

/-- For an interval order, the family of distinct strict predecessor sets is linearly ordered
by inclusion `⊆`. -/
@[instance_reducible]
noncomputable def IsIntervalOrder.linearOrderPredSets {lt : α → α → Prop}
    (h : IsIntervalOrder lt) : LinearOrder (ferrersPredSets lt) :=
  h.isFerrersRelation.linearOrderPredSets

/-- For an interval order, the family of distinct strict successor sets is linearly ordered
by inclusion `⊆`. -/
@[instance_reducible]
noncomputable def IsIntervalOrder.linearOrderSuccSets {lt : α → α → Prop}
    (h : IsIntervalOrder lt) : LinearOrder (ferrersSuccSets lt) :=
  h.isFerrersRelation.linearOrderSuccSets

private theorem isTwoPlusTwoFree_of_intervalOrder {lt : α → α → Prop} (h : IsIntervalOrder lt) :
    @PaperLib.Order.IsTwoPlusTwoFree α (strictOrderPartialOrder lt h.isStrictOrder) := by
  let _ : PartialOrder α := strictOrderPartialOrder lt h.isStrictOrder
  rw [PaperLib.Order.isTwoPlusTwoFree_iff_forall]
  intro a b c d hab hcd
  exact (h.2 hab hcd).elim (fun had ↦ Or.inl (Or.inl had)) (fun hcb ↦ Or.inr (Or.inl hcb))

/-- Fishburn's cardinality equality for finite interval orders: the number of distinct strict
predecessor sets equals the number of distinct strict successor sets. -/
theorem card_ferrersPredSets_eq_card_ferrersSuccSets [Finite α] {lt : α → α → Prop}
    (h : IsIntervalOrder lt) :
    Nat.card (ferrersPredSets lt) = Nat.card (ferrersSuccSets lt) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : PartialOrder α := strictOrderPartialOrder lt h.isStrictOrder
  have h22 : PaperLib.Order.IsTwoPlusTwoFree α := isTwoPlusTwoFree_of_intervalOrder h
  have hcard :
      (PaperLib.Order.strictDownSetsFinset α).card =
        (PaperLib.Order.strictUpSetsFinset α).card :=
    PaperLib.Order.card_strictDownSets_eq_card_strictUpSets h22
  let toSet : Finset α → Set α := fun s ↦ (s : Set α)
  have hpred :
      ferrersPredSets lt =
        (toSet '' (PaperLib.Order.strictDownSetsFinset α : Set (Finset α))) := by
    ext s
    simp only [mem_ferrersPredSets, Set.mem_image, Finset.mem_coe,
      PaperLib.Order.mem_strictDownSetsFinset, toSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨PaperLib.Order.finStrictDownSet x, ⟨x, rfl⟩, Set.ext fun a ↦ by
        simp [PaperLib.Order.mem_finStrictDownSet, strictOrderPartialOrder_lt_iff]⟩
    · rintro ⟨t, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Set.ext fun a ↦ by
        simp [PaperLib.Order.mem_finStrictDownSet, strictOrderPartialOrder_lt_iff]⟩
  have hsucc :
      ferrersSuccSets lt =
        (toSet '' (PaperLib.Order.strictUpSetsFinset α : Set (Finset α))) := by
    ext s
    simp only [mem_ferrersSuccSets, Set.mem_image, Finset.mem_coe,
      PaperLib.Order.mem_strictUpSetsFinset, toSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨PaperLib.Order.finStrictUpSet x, ⟨x, rfl⟩, Set.ext fun a ↦ by
        simp [PaperLib.Order.mem_finStrictUpSet, strictOrderPartialOrder_lt_iff]⟩
    · rintro ⟨t, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, Set.ext fun a ↦ by
        simp [PaperLib.Order.mem_finStrictUpSet, strictOrderPartialOrder_lt_iff]⟩
  have hinj : Function.Injective toSet := Finset.coe_injective
  have h1 :
      Nat.card (ferrersPredSets lt) = (PaperLib.Order.strictDownSetsFinset α).card := by
    rw [Nat.card_coe_set_eq, hpred, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have h2 :
      Nat.card (ferrersSuccSets lt) = (PaperLib.Order.strictUpSetsFinset α).card := by
    rw [Nat.card_coe_set_eq, hsucc, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rw [h1, h2, hcard]

end IntervalOrders

/-! ### Section 5: Fishburn's Strict Nondegenerate Real Interval Representations -/

section RealIntervalRepresentations

variable {α : Type u} {β : Type v}

/-- A pair `(l, r)` of real-valued endpoint functions is a *strict nondegenerate closed real
interval representation* of `lt` if every interval `[l x, r x]` is strictly nondegenerate
(`l x < r x`) and `lt x y ↔ r x < l y` for all `x, y : α`. -/
def IsStrictRealIntervalRep (lt : α → α → Prop) (l r : α → ℝ) : Prop :=
  (∀ x : α, l x < r x) ∧ ∀ x y : α, lt x y ↔ r x < l y

/-- Definitional unfolding of `IsStrictRealIntervalRep`. -/
theorem isStrictRealIntervalRep_def (lt : α → α → Prop) (l r : α → ℝ) :
    IsStrictRealIntervalRep lt l r = ((∀ x : α, l x < r x) ∧ ∀ x y : α, lt x y ↔ r x < l y) :=
  propext Iff.rfl

/-- Characterization of `IsStrictRealIntervalRep`. -/
theorem isStrictRealIntervalRep_iff {lt : α → α → Prop} {l r : α → ℝ} :
    IsStrictRealIntervalRep lt l r ↔ (∀ x : α, l x < r x) ∧ ∀ x y : α, lt x y ↔ r x < l y :=
  Iff.rfl

/-- Soundness: every relation admitting a strict nondegenerate real interval representation is a
Fishburn interval order. -/
theorem IsStrictRealIntervalRep.isIntervalOrder {lt : α → α → Prop} {l r : α → ℝ}
    (h : IsStrictRealIntervalRep lt l r) : IsIntervalOrder lt := by
  refine ⟨fun x hxx ↦ not_lt_of_gt ((h.2 x x).mp hxx) (h.1 x), fun x y z w hxy hzw ↦ ?_⟩
  have h1 : r x < l y := (h.2 x y).mp hxy
  have h2 : r z < l w := (h.2 z w).mp hzw
  rcases le_total (l y) (l w) with hle | hle
  · exact Or.inl ((h.2 x w).mpr (lt_of_lt_of_le h1 hle))
  · exact Or.inr ((h.2 z y).mpr (lt_of_lt_of_le h2 hle))

/-- Positive affine rescaling preserves strict nondegenerate real interval representations. -/
theorem IsStrictRealIntervalRep.affine {lt : α → α → Prop} {l r : α → ℝ} {a b : ℝ}
    (ha : 0 < a) (h : IsStrictRealIntervalRep lt l r) :
    IsStrictRealIntervalRep lt (fun x ↦ a * l x + b) (fun x ↦ a * r x + b) := by
  refine ⟨fun x ↦ by linarith [mul_lt_mul_of_pos_left (h.1 x) ha], fun x y ↦ ?_⟩
  rw [h.2 x y]
  refine ⟨fun hlt ↦ by linarith [mul_lt_mul_of_pos_left hlt ha], fun hlt ↦ ?_⟩
  exact lt_of_mul_lt_mul_left (by linarith : a * r x < a * l y) (le_of_lt ha)

/-- Reflecting intervals `x ↦ [-r x, -l x]` represents the dual interval order `flip lt`. -/
theorem IsStrictRealIntervalRep.dual {lt : α → α → Prop} {l r : α → ℝ}
    (h : IsStrictRealIntervalRep lt l r) :
    IsStrictRealIntervalRep (_root_.flip lt) (fun x ↦ -r x) (fun x ↦ -l x) := by
  refine ⟨fun x ↦ neg_lt_neg (h.1 x), fun x y ↦ ?_⟩
  change lt y x ↔ -l x < -r y
  rw [h.2 y x, neg_lt_neg_iff]

/-- Pulling back a strict nondegenerate real interval representation along any map
`f : β → α`. -/
theorem IsStrictRealIntervalRep.comap {lt : α → α → Prop} {l r : α → ℝ}
    (h : IsStrictRealIntervalRep lt l r) (f : β → α) :
    IsStrictRealIntervalRep (fun x y ↦ lt (f x) (f y)) (l ∘ f) (r ∘ f) :=
  ⟨fun x ↦ h.1 (f x), fun x y ↦ h.2 (f x) (f y)⟩

/-- Explicit canonical integer-level representation for finite interval orders: there exist
integer levels `l, r : α → ℕ` with `l x ≤ r x` and `lt x y ↔ r x < l y`. -/
theorem exists_nat_intervalRep_of_finite [Finite α] {lt : α → α → Prop}
    (h : IsIntervalOrder lt) :
    ∃ l r : α → ℕ, (∀ x : α, l x ≤ r x) ∧ ∀ x y : α, lt x y ↔ r x < l y := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : PartialOrder α := strictOrderPartialOrder lt h.isStrictOrder
  have h22 : PaperLib.Order.IsTwoPlusTwoFree α := isTwoPlusTwoFree_of_intervalOrder h
  exact ⟨fun x ↦ (PaperLib.Order.level α x).val, fun x ↦ (PaperLib.Order.uplevel h22 x).val,
    fun x ↦ PaperLib.Order.level_le_uplevel h22 x,
    fun x y ↦ PaperLib.Order.lt_iff_uplevel_lt_level h22 x y⟩

/-- Fishburn's finite interval order representation theorem: a binary relation on a finite type
is an interval order if and only if it is represented by strict nondegenerate closed real
intervals. -/
theorem fishburn_finiteIntervalOrder_realIntervals [Finite α] (lt : α → α → Prop) :
    IsIntervalOrder lt ↔
      ∃ l r : α → ℝ, (∀ x : α, l x < r x) ∧ ∀ x y : α, lt x y ↔ r x < l y := by
  constructor
  · intro h
    rcases exists_nat_intervalRep_of_finite h with ⟨l, r, hlr, hlt⟩
    refine ⟨fun x ↦ (l x : ℝ), fun x ↦ (r x : ℝ) + 1 / 2, fun x ↦ ?_, fun x y ↦ ?_⟩
    · linarith [Nat.cast_le (α := ℝ).mpr (hlr x)]
    · rw [hlt x y]
      refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
      · have h2 : (r x : ℝ) + 1 ≤ (l y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hxy
        linarith
      · by_contra hnot
        have h1 : (l y : ℝ) ≤ (r x : ℝ) := Nat.cast_le.mpr (le_of_not_gt hnot)
        linarith
  · rintro ⟨l, r, hlr, hlt⟩
    exact IsStrictRealIntervalRep.isIntervalOrder ⟨hlr, hlt⟩

/-- Equivalent formulation of Fishburn's finite theorem in terms of
`IsStrictRealIntervalRep`. -/
theorem isIntervalOrder_iff_exists_strictRealIntervalRep_of_finite [Finite α]
    (lt : α → α → Prop) :
    IsIntervalOrder lt ↔ ∃ l r : α → ℝ, IsStrictRealIntervalRep lt l r :=
  fishburn_finiteIntervalOrder_realIntervals lt

private theorem summable_weighted_indicator {α : Type u} (enc : α → ℕ)
    (henc : Function.Injective enc) (p : α → Prop) [DecidablePred p] :
    Summable (fun z : α ↦ if p z then ((1 / 2 : ℝ) ^ (enc z + 1)) else 0) := by
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hw : Summable (fun z : α ↦ (1 / 2 : ℝ) ^ (enc z + 1)) :=
    ((summable_nat_add_iff 1).mpr hgeom).comp_injective henc
  refine Summable.of_nonneg_of_le (fun z ↦ ?_) (fun z ↦ ?_) hw
  · split_ifs <;> positivity
  · split_ifs
    · exact le_rfl
    · positivity

/-- Fishburn's countable interval order representation theorem: a binary relation on a countable
type is an interval order if and only if it is represented by strict nondegenerate closed real
intervals `[l x, r x]` with `l x < r x` and `lt x y ↔ r x < l y`. -/
theorem fishburn_countableIntervalOrder_realIntervals [Countable α] (lt : α → α → Prop) :
    IsIntervalOrder lt ↔
      ∃ l r : α → ℝ, (∀ x : α, l x < r x) ∧ ∀ x y : α, lt x y ↔ r x < l y := by
  constructor
  · intro h
    classical
    rcases (isFerrersRelation_iff_exists_biorderRealRep_of_countable_left lt).mp
      h.isFerrersRelation with ⟨r₀, l₀, hrep⟩
    have hl₀_le_r₀ : ∀ x : α, l₀ x ≤ r₀ x := fun x ↦
      le_of_not_gt fun hgt ↦ h.1 x ((hrep.rel_iff x x).mpr hgt)
    rcases Countable.exists_injective_nat α with ⟨enc, henc⟩
    let w : α → ℝ := fun z ↦ (1 / 2 : ℝ) ^ (enc z + 1)
    have hw_pos : ∀ z : α, 0 < w z := fun z ↦ by positivity
    let fL : α → α → ℝ := fun x z ↦ if r₀ z < l₀ x then w z else 0
    let fR : α → α → ℝ := fun x z ↦ if r₀ z ≤ r₀ x then w z else 0
    have hfL_sum : ∀ x : α, Summable (fL x) :=
      fun x ↦ summable_weighted_indicator enc henc (fun z ↦ r₀ z < l₀ x)
    have hfR_sum : ∀ x : α, Summable (fR x) :=
      fun x ↦ summable_weighted_indicator enc henc (fun z ↦ r₀ z ≤ r₀ x)
    refine ⟨fun x ↦ l₀ x + ∑' z : α, fL x z, fun x ↦ r₀ x + ∑' z : α, fR x z, ?_, ?_⟩
    · intro x
      have hle_pt : ∀ z : α, fL x z ≤ fR x z := fun z ↦ by
        simp only [fL, fR]
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (le_trans (le_of_lt h1) (hl₀_le_r₀ x)))
        · exact le_of_lt (hw_pos z)
        · exact le_rfl
      have hlt_x : fL x x < fR x x := by
        have hnot : ¬ r₀ x < l₀ x := not_lt_of_ge (hl₀_le_r₀ x)
        simp only [fL, fR, ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnot h')),
          ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' le_rfl))]
        exact hw_pos x
      exact add_lt_add_of_le_of_lt (hl₀_le_r₀ x)
        ((hfL_sum x).tsum_lt_tsum hle_pt hlt_x (hfR_sum x))
    · intro x y
      constructor
      · intro hxy
        have h0 : r₀ x < l₀ y := (hrep.rel_iff x y).mp hxy
        have hle_pt : ∀ z : α, fR x z ≤ fL y z := fun z ↦ by
          simp only [fR, fL]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 (lt_of_le_of_lt h1 h0))
          · exact le_of_lt (hw_pos z)
          · exact le_rfl
        exact add_lt_add_of_lt_of_le h0 ((hfR_sum x).tsum_le_tsum hle_pt (hfL_sum y))
      · intro hlt
        by_contra hnot
        have h0 : l₀ y ≤ r₀ x := le_of_not_gt fun hgt ↦ hnot ((hrep.rel_iff x y).mpr hgt)
        have hle_pt : ∀ z : α, fL y z ≤ fR x z := fun z ↦ by
          simp only [fL, fR]
          split_ifs with h1 h2
          · exact le_rfl
          · exact False.elim (h2 (le_trans (le_of_lt h1) h0))
          · exact le_of_lt (hw_pos z)
          · exact le_rfl
        exact not_lt_of_ge (add_le_add h0 ((hfL_sum y).tsum_le_tsum hle_pt (hfR_sum x))) hlt
  · rintro ⟨l, r, hlr, hlt⟩
    exact IsStrictRealIntervalRep.isIntervalOrder ⟨hlr, hlt⟩

/-- Equivalent formulation of Fishburn's countable theorem in terms of
`IsStrictRealIntervalRep`. -/
theorem isIntervalOrder_iff_exists_strictRealIntervalRep_of_countable [Countable α]
    (lt : α → α → Prop) :
    IsIntervalOrder lt ↔ ∃ l r : α → ℝ, IsStrictRealIntervalRep lt l r :=
  fishburn_countableIntervalOrder_realIntervals lt

end RealIntervalRepresentations

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `3 + 1` strict order on `Fin 4`: a 3-chain `0 < 1 < 2` together with an isolated
element `3` incomparable to `0, 1, 2`. -/
def threePlusOneLt (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)

/-- Definitional unfolding of `threePlusOneLt`. -/
theorem threePlusOneLt_def (x y : Fin 4) :
    threePlusOneLt x y = ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)) := propext Iff.rfl

/-- Characterization of `threePlusOneLt`. -/
theorem threePlusOneLt_iff {x y : Fin 4} :
    threePlusOneLt x y ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := Iff.rfl

/-- Left endpoints of a strict nondegenerate real interval representation of `3 + 1`. -/
def threePlusOneLeft : Fin 4 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 0

/-- Right endpoints of a strict nondegenerate real interval representation of `3 + 1`. -/
def threePlusOneRight : Fin 4 → ℝ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 6

/-- The `3 + 1` order on `Fin 4` is represented by the explicit strict nondegenerate real
intervals `[0, 1]`, `[2, 3]`, `[4, 5]`, `[0, 6]`. -/
theorem isStrictRealIntervalRep_threePlusOneLt :
    IsStrictRealIntervalRep threePlusOneLt threePlusOneLeft threePlusOneRight := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · fin_cases x <;> norm_num [threePlusOneLeft, threePlusOneRight]
  · fin_cases x <;> fin_cases y <;>
      norm_num [threePlusOneLt_iff, threePlusOneLeft, threePlusOneRight]

/-- The `3 + 1` poset on `Fin 4` is a Fishburn interval order. -/
theorem isIntervalOrder_threePlusOneLt : IsIntervalOrder threePlusOneLt :=
  isStrictRealIntervalRep_threePlusOneLt.isIntervalOrder

/-- The `2 + 2` strict order on `Fin 4`: two incomparable 2-chains `0 < 1` and `2 < 3`. -/
def twoPlusTwoLt (x y : Fin 4) : Prop := (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)

/-- Definitional unfolding of `twoPlusTwoLt`. -/
theorem twoPlusTwoLt_def (x y : Fin 4) :
    twoPlusTwoLt x y = ((x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)) := propext Iff.rfl

/-- Characterization of `twoPlusTwoLt`. -/
theorem twoPlusTwoLt_iff {x y : Fin 4} :
    twoPlusTwoLt x y ↔ (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) := Iff.rfl

/-- `twoPlusTwoLt` is a strict order on `Fin 4`. -/
theorem isStrictOrder_twoPlusTwoLt : IsStrictOrder (Fin 4) twoPlusTwoLt where
  irrefl x := by fin_cases x <;> simp [twoPlusTwoLt_iff]
  trans x y z hxy hyz := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [twoPlusTwoLt_iff]

/-- Sharpness witness: `twoPlusTwoLt` is not `(2 + 2)`-free. -/
theorem not_isTwoPlusTwoFreeRel_twoPlusTwoLt : ¬ IsTwoPlusTwoFreeRel twoPlusTwoLt := fun h ↦
  h ⟨0, 1, 2, 3, by simp [twoPlusTwoLt_iff], by simp [twoPlusTwoLt_iff],
    by simp [twoPlusTwoLt_iff], by simp [twoPlusTwoLt_iff]⟩

/-- Sharpness witness: `twoPlusTwoLt` is a strict order that fails to be an interval order. -/
theorem not_isIntervalOrder_twoPlusTwoLt : ¬ IsIntervalOrder twoPlusTwoLt := fun h ↦
  not_isTwoPlusTwoFreeRel_twoPlusTwoLt
    (isTwoPlusTwoFreeRel_iff_isFerrersRelation.mpr h.isFerrersRelation)

/-- Sharpness witness: `twoPlusTwoLt` admits no strict nondegenerate real interval
representation. -/
theorem not_exists_strictRealIntervalRep_twoPlusTwoLt :
    ¬ ∃ l r : Fin 4 → ℝ, IsStrictRealIntervalRep twoPlusTwoLt l r := by
  rintro ⟨l, r, h⟩
  exact not_isIntervalOrder_twoPlusTwoLt h.isIntervalOrder

/-- Countable infinite non-linear interval order on `ℤ`: `m` strictly precedes `n` iff
`m + 1 < n` (corresponding to unit closed intervals `[m, m + 1]`). -/
def intUnitIntervalLt (m n : ℤ) : Prop := m + 1 < n

/-- Definitional unfolding of `intUnitIntervalLt`. -/
theorem intUnitIntervalLt_def (m n : ℤ) :
    intUnitIntervalLt m n = (m + 1 < n) := propext Iff.rfl

/-- Characterization of `intUnitIntervalLt`. -/
@[simp] theorem intUnitIntervalLt_iff {m n : ℤ} :
    intUnitIntervalLt m n ↔ m + 1 < n := Iff.rfl

/-- Explicit strict nondegenerate real interval representation of `intUnitIntervalLt` by unit
intervals `[m, m + 1]`. -/
theorem isStrictRealIntervalRep_intUnitIntervalLt :
    IsStrictRealIntervalRep intUnitIntervalLt
      (fun m : ℤ ↦ (m : ℝ)) (fun m : ℤ ↦ (m : ℝ) + 1) := by
  refine ⟨fun m ↦ by linarith, fun m n ↦ ?_⟩
  rw [intUnitIntervalLt_iff]
  dsimp only
  have hcast : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by rw [Int.cast_add, Int.cast_one]
  rw [← hcast, Int.cast_lt]

/-- `intUnitIntervalLt` is a countable infinite Fishburn interval order on `ℤ`. -/
theorem isIntervalOrder_intUnitIntervalLt : IsIntervalOrder intUnitIntervalLt :=
  isStrictRealIntervalRep_intUnitIntervalLt.isIntervalOrder

/-- `intUnitIntervalLt` is genuinely non-total: `0` and `1` are incomparable. -/
theorem not_comparable_intUnitIntervalLt_zero_one :
    ¬ intUnitIntervalLt 0 1 ∧ ¬ intUnitIntervalLt 1 0 := by simp

end Witnesses

end PaperLib.Order.SemiorderFerrersCompare

end
