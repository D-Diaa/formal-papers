module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Strict Weak Orders, Semiorders, and the Scott–Suppes Theorem

This module develops foundational order-theoretic theory under standard Lean axioms:

1. **Preorder specialization and antisymmetrization factorization**: the specialization
   equivalence `x ≤ y ∧ y ≤ x`, the quotient partial order on `PreorderQuot α`, the universal
   factorization property for monotone maps into partial orders, and the induced linear order
   on the quotient of a total preorder.
2. **Strict weak orders and indifference quotients**: asymmetric negatively transitive relations,
   their exact equivalence with total preorders and Mathlib's unbundled `IsStrictWeakOrder`,
   stability under pullback and order duality, and the canonical `LinearOrder` on the
   indifference quotient together with its universal factorization property.
3. **Semiorders, weak-order traces, and the Luce–Scott–Suppes theorem**: irreflexive
   `(2 + 2)`-free and `(3 + 1)`-free relations, proof that the canonical weak-order trace of a
   semiorder is a strict weak order, soundness of unit-threshold real representations, and a
   complete graph-theoretic / Bellman–Ford proof of the finite Scott–Suppes representation
   theorem (`scottSuppes_finiteSemiorder_unitIntervalRep`).
4. **Non-vacuity and sharpness witnesses**: concrete finite relations on `Fin 3` and `Fin 4`
   separating strict weak orders, semiorders, and `(2 + 2)`-free relations (`3 + 1`).
-/

public section

namespace PaperLib.Order.SemiorderFerrersCompare

universe u v

/-! ## Section 1: Preorder Specialization and Antisymmetrization Factorization -/

section PreorderQuot

variable {α : Type u} {β : Type v}

/-- The specialization indifference relation of a preorder: `x ≤ y ∧ y ≤ x`. -/
def preorderIndiff [Preorder α] (x y : α) : Prop := x ≤ y ∧ y ≤ x

theorem preorderIndiff_def [Preorder α] :
    preorderIndiff (α := α) = fun x y => x ≤ y ∧ y ≤ x := by funext x y; rfl

@[simp, grind =]
theorem preorderIndiff_iff [Preorder α] {x y : α} :
    preorderIndiff x y ↔ x ≤ y ∧ y ≤ x := Iff.rfl

theorem preorderIndiff_refl [Preorder α] (x : α) : preorderIndiff x x := ⟨le_refl x, le_refl x⟩

theorem preorderIndiff_symm [Preorder α] {x y : α} (h : preorderIndiff x y) :
    preorderIndiff y x := ⟨h.2, h.1⟩

theorem preorderIndiff_trans [Preorder α] {x y z : α}
    (hxy : preorderIndiff x y) (hyz : preorderIndiff y z) : preorderIndiff x z :=
  ⟨le_trans hxy.1 hyz.1, le_trans hyz.2 hxy.2⟩

/-- Specialization indifference is an equivalence relation on any preorder. -/
theorem preorderIndiff_equivalence (α : Type u) [Preorder α] :
    Equivalence (preorderIndiff (α := α)) :=
  ⟨preorderIndiff_refl, fun h => preorderIndiff_symm h, fun h₁ h₂ => preorderIndiff_trans h₁ h₂⟩

/-- The setoid of specialization equivalence on a preorder. -/
def preorderSetoid (α : Type u) [Preorder α] : Setoid α where
  r := preorderIndiff
  iseqv := preorderIndiff_equivalence α

@[simp]
theorem preorderSetoid_r [Preorder α] {x y : α} :
    (preorderSetoid α).r x y ↔ x ≤ y ∧ y ≤ x := Iff.rfl

/-- The antisymmetrization quotient of a preorder by specialization equivalence. -/
def PreorderQuot (α : Type u) [Preorder α] : Type u := Quotient (preorderSetoid α)

/-- Canonical quotient projection from a preorder to its antisymmetrization. -/
def preorderQuotMk [Preorder α] (x : α) : PreorderQuot α := Quotient.mk (preorderSetoid α) x

theorem preorderQuotMk_eq_iff [Preorder α] {x y : α} :
    preorderQuotMk x = preorderQuotMk y ↔ x ≤ y ∧ y ≤ x := Quotient.eq (r := preorderSetoid α)

theorem preorderQuotMk_surjective (α : Type u) [Preorder α] :
    Function.Surjective (preorderQuotMk (α := α)) := Quotient.exists_rep

/-- The induced partial-order `≤` relation on `PreorderQuot α`. -/
def preorderQuotLe [Preorder α] : PreorderQuot α → PreorderQuot α → Prop :=
  Quotient.lift₂ (· ≤ ·) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => le_trans h₁.2 (le_trans h h₂.1), fun h => le_trans h₁.1 (le_trans h h₂.2)⟩

@[simp]
theorem preorderQuotLe_mk [Preorder α] (x y : α) :
    preorderQuotLe (preorderQuotMk x) (preorderQuotMk y) ↔ x ≤ y := Iff.rfl

/-- The induced strict order `<` relation on `PreorderQuot α`. -/
def preorderQuotLt [Preorder α] : PreorderQuot α → PreorderQuot α → Prop :=
  Quotient.lift₂ (· < ·) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => lt_of_le_of_lt h₁.2 (lt_of_lt_of_le h h₂.1),
      fun h => lt_of_le_of_lt h₁.1 (lt_of_lt_of_le h h₂.2)⟩

@[simp]
theorem preorderQuotLt_mk [Preorder α] (x y : α) :
    preorderQuotLt (preorderQuotMk x) (preorderQuotMk y) ↔ x < y := Iff.rfl

/-- The canonical `PartialOrder` structure on `PreorderQuot α`. -/
@[instance_reducible]
def preorderQuotPartialOrder (α : Type u) [Preorder α] : PartialOrder (PreorderQuot α) where
  le := preorderQuotLe
  lt := preorderQuotLt
  le_refl q := Quotient.inductionOn q fun x => le_refl x
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ h₁ h₂ => le_trans h₁ h₂
  lt_iff_le_not_ge q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y =>
    lt_iff_le_not_ge (a := x) (b := y)
  le_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁ h₂ =>
    Quotient.sound (s := preorderSetoid α) ⟨h₁, h₂⟩

/-- Scoped `PartialOrder` instance on `PreorderQuot α`. -/
scoped instance instPartialOrderPreorderQuot (α : Type u) [Preorder α] :
    PartialOrder (PreorderQuot α) := preorderQuotPartialOrder α

@[simp]
theorem preorderQuotMk_le_iff [Preorder α] {x y : α} :
    preorderQuotMk x ≤ preorderQuotMk y ↔ x ≤ y := Iff.rfl

@[simp]
theorem preorderQuotMk_lt_iff [Preorder α] {x y : α} :
    preorderQuotMk x < preorderQuotMk y ↔ x < y := Iff.rfl

theorem preorderQuotMk_monotone (α : Type u) [Preorder α] :
    Monotone (preorderQuotMk (α := α)) := fun _ _ h => h

/-- Explicit lift of a monotone map into a partial order through `PreorderQuot α`. -/
def preorderQuotLift [Preorder α] [PartialOrder β] (f : α → β) (hf : Monotone f) :
    PreorderQuot α → β :=
  Quotient.lift f fun _ _ h => le_antisymm (hf h.1) (hf h.2)

@[simp]
theorem preorderQuotLift_mk [Preorder α] [PartialOrder β] (f : α → β) (hf : Monotone f) (x : α) :
    preorderQuotLift f hf (preorderQuotMk x) = f x := by dsimp [preorderQuotLift, preorderQuotMk]

theorem preorderQuotLift_monotone [Preorder α] [PartialOrder β] {f : α → β} (hf : Monotone f) :
    Monotone (preorderQuotLift f hf) :=
  fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun _ _ h => hf h

/-- Universal factorization: every monotone map from a preorder into a partial order factors
through `PreorderQuot α` via a monotone map. -/
theorem preorderQuot_factor [Preorder α] [PartialOrder β] {f : α → β} (hf : Monotone f) :
    ∃ g : PreorderQuot α → β, Monotone g ∧ ∀ x, g (preorderQuotMk x) = f x :=
  ⟨preorderQuotLift f hf, preorderQuotLift_monotone hf, fun _ => rfl⟩

/-- Uniqueness of factorization through `PreorderQuot α`. -/
theorem preorderQuot_factor_unique [Preorder α] {g₁ g₂ : PreorderQuot α → β}
    (h : ∀ x, g₁ (preorderQuotMk x) = g₂ (preorderQuotMk x)) : g₁ = g₂ :=
  funext fun q => Quotient.inductionOn q h

/-- Combined existence and uniqueness of monotone factorization through `PreorderQuot α`. -/
theorem preorderQuot_existsUnique_factor [Preorder α] [PartialOrder β]
    {f : α → β} (hf : Monotone f) :
    ∃! g : PreorderQuot α → β, Monotone g ∧ ∀ x, g (preorderQuotMk x) = f x :=
  ⟨preorderQuotLift f hf, ⟨preorderQuotLift_monotone hf, fun _ => rfl⟩,
    fun _ hg => preorderQuot_factor_unique fun x => hg.2 x⟩

/-- Specialization of `PreorderQuot` to a total preorder yields a canonical `LinearOrder`. -/
@[instance_reducible]
noncomputable def preorderQuotLinearOrder [Preorder α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) : LinearOrder (PreorderQuot α) :=
  { preorderQuotPartialOrder α with
    le_total := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y => htot x y
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }

theorem preorderQuotLinearOrder_toPartialOrder [Preorder α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) :
    (preorderQuotLinearOrder htot).toPartialOrder = preorderQuotPartialOrder α := by
  ext q₁ q₂; rfl

theorem preorderQuotLinearOrder_le_iff [Preorder α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) (x y : α) :
    (preorderQuotLinearOrder htot).le (preorderQuotMk x) (preorderQuotMk y) ↔ x ≤ y := Iff.rfl

theorem preorderQuotLinearOrder_lt_iff [Preorder α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) (x y : α) :
    (preorderQuotLinearOrder htot).lt (preorderQuotMk x) (preorderQuotMk y) ↔ x < y := Iff.rfl

end PreorderQuot

/-! ## Section 2: Strict Weak Orders and Indifference Quotient -/

section StrictWeakOrder

variable {α : Type u} {β : Type v} {lt : α → α → Prop}

/-- A binary relation `lt` is a strict weak order if it is asymmetric and negatively transitive. -/
def IsStrictWeakOrder (lt : α → α → Prop) : Prop :=
  (∀ x y, lt x y → ¬ lt y x) ∧ (∀ x y z, ¬ lt x y → ¬ lt y z → ¬ lt x z)

theorem isStrictWeakOrder_def :
    IsStrictWeakOrder (α := α) =
      fun r => (∀ x y, r x y → ¬ r y x) ∧ (∀ x y z, ¬ r x y → ¬ r y z → ¬ r x z) := by
  funext r; rfl

theorem isStrictWeakOrder_iff :
    IsStrictWeakOrder lt ↔
      (∀ x y, lt x y → ¬ lt y x) ∧ (∀ x y z, ¬ lt x y → ¬ lt y z → ¬ lt x z) := Iff.rfl

theorem IsStrictWeakOrder.asymm (h : IsStrictWeakOrder lt) {x y : α} (hxy : lt x y) : ¬ lt y x :=
  h.1 x y hxy

theorem IsStrictWeakOrder.neg_trans (h : IsStrictWeakOrder lt) {x y z : α}
    (hxy : ¬ lt x y) (hyz : ¬ lt y z) : ¬ lt x z := h.2 x y z hxy hyz

theorem IsStrictWeakOrder.irrefl (h : IsStrictWeakOrder lt) (x : α) : ¬ lt x x :=
  fun hxx => h.asymm hxx hxx

theorem IsStrictWeakOrder.lt_or_lt_of_lt (h : IsStrictWeakOrder lt) {x z : α}
    (hxz : lt x z) (y : α) : lt x y ∨ lt y z := by
  by_contra hnot; push Not at hnot; exact h.neg_trans hnot.1 hnot.2 hxz

theorem IsStrictWeakOrder.trans (h : IsStrictWeakOrder lt) {x y z : α}
    (hxy : lt x y) (hyz : lt y z) : lt x z := by
  by_contra hxz; exact h.neg_trans hxz (h.asymm hyz) hxy

/-- Every strict weak order is a strict partial order (`_root_.IsStrictOrder`). -/
theorem IsStrictWeakOrder.isStrictOrder (h : IsStrictWeakOrder lt) : _root_.IsStrictOrder α lt :=
  { irrefl := h.irrefl, trans := fun _ _ _ h₁ h₂ => h.trans h₁ h₂ }

/-- Equivalence between `PaperLib.Order.SemiorderFerrersCompare.IsStrictWeakOrder` and Mathlib's
unbundled `_root_.IsStrictWeakOrder`. -/
theorem isStrictWeakOrder_iff_mathlib : IsStrictWeakOrder lt ↔ _root_.IsStrictWeakOrder α lt := by
  constructor
  · intro h
    exact
      { irrefl := h.irrefl
        trans := fun _ _ _ h₁ h₂ => h.trans h₁ h₂
        incomp_trans := fun _ _ _ h₁ h₂ => ⟨h.neg_trans h₁.1 h₂.1, h.neg_trans h₂.2 h₁.2⟩ }
  · intro h
    refine ⟨fun x y hxy hyx => h.irrefl x (h.trans x y x hxy hyx), fun x y z hxy hyz hxz => ?_⟩
    have hyx : ¬ lt y x := fun hyx => hyz (h.trans y x z hyx hxz)
    have hzy : ¬ lt z y := fun hzy => hxy (h.trans x z y hxz hzy)
    exact (h.incomp_trans x y z ⟨hxy, hyx⟩ ⟨hyz, hzy⟩).1 hxz

/-- The indifference (incomparability) relation associated to a strict relation `lt`. -/
def strictWeakIndiff (lt : α → α → Prop) (x y : α) : Prop := ¬ lt x y ∧ ¬ lt y x

theorem strictWeakIndiff_def (lt : α → α → Prop) :
    strictWeakIndiff lt = fun x y => ¬ lt x y ∧ ¬ lt y x := by funext x y; rfl

@[simp, grind =]
theorem strictWeakIndiff_iff {x y : α} : strictWeakIndiff lt x y ↔ ¬ lt x y ∧ ¬ lt y x := Iff.rfl

/-- Indifference of a strict weak order is an equivalence relation. -/
theorem IsStrictWeakOrder.indiff_equivalence (h : IsStrictWeakOrder lt) :
    Equivalence (strictWeakIndiff lt) where
  refl x := ⟨h.irrefl x, h.irrefl x⟩
  symm hxy := ⟨hxy.2, hxy.1⟩
  trans hxy hyz := ⟨h.neg_trans hxy.1 hyz.1, h.neg_trans hyz.2 hxy.2⟩

/-- The weak preference relation `x ≲ y` induced by `lt`, defined by `¬ lt y x`. -/
def strictWeakLe (lt : α → α → Prop) (x y : α) : Prop := ¬ lt y x

theorem strictWeakLe_def (lt : α → α → Prop) :
    strictWeakLe lt = fun x y => ¬ lt y x := by funext x y; rfl

@[simp, grind =]
theorem strictWeakLe_iff {x y : α} : strictWeakLe lt x y ↔ ¬ lt y x := Iff.rfl

theorem IsStrictWeakOrder.strictWeakLe_refl (h : IsStrictWeakOrder lt) (x : α) :
    strictWeakLe lt x x := h.irrefl x

theorem IsStrictWeakOrder.strictWeakLe_trans (h : IsStrictWeakOrder lt) {x y z : α}
    (hxy : strictWeakLe lt x y) (hyz : strictWeakLe lt y z) : strictWeakLe lt x z :=
  h.neg_trans hyz hxy

theorem IsStrictWeakOrder.strictWeakLe_total (h : IsStrictWeakOrder lt) (x y : α) :
    strictWeakLe lt x y ∨ strictWeakLe lt y x := by
  by_cases hxy : lt y x
  · exact Or.inr (h.asymm hxy)
  · exact Or.inl hxy

theorem IsStrictWeakOrder.strictWeakLe_strict_iff (h : IsStrictWeakOrder lt) (x y : α) :
    strictWeakLe lt x y ∧ ¬ strictWeakLe lt y x ↔ lt x y :=
  ⟨fun ⟨_, hnot⟩ => by by_contra hxy; exact hnot hxy, fun hxy => ⟨h.asymm hxy, fun hn => hn hxy⟩⟩

/-- The canonical total `Preorder` associated to a strict weak order. -/
@[instance_reducible]
def IsStrictWeakOrder.toPreorder (h : IsStrictWeakOrder lt) : Preorder α where
  le := strictWeakLe lt
  lt := lt
  le_refl := h.strictWeakLe_refl
  le_trans _ _ _ := h.strictWeakLe_trans
  lt_iff_le_not_ge x y := (h.strictWeakLe_strict_iff x y).symm

/-- Exact correspondence between strict weak orders and total preorders. -/
theorem isStrictWeakOrder_iff_totalPreorder (lt : α → α → Prop) :
    IsStrictWeakOrder lt ↔
      ∃ inst : Preorder α, (∀ x y, inst.le x y ∨ inst.le y x) ∧ (∀ x y, lt x y ↔ inst.lt x y) := by
  refine ⟨fun h => ⟨h.toPreorder, h.strictWeakLe_total, fun _ _ => Iff.rfl⟩, ?_⟩
  rintro ⟨inst, htot, hlt⟩
  let : Preorder α := inst
  refine ⟨fun x y hxy hyx => lt_asymm ((hlt x y).mp hxy) ((hlt y x).mp hyx),
    fun x y z hxy hyz hxz => ?_⟩
  have hyx : y ≤ x := (htot x y).elim
    (fun hle => by by_contra hyx; exact hxy ((hlt x y).mpr (lt_iff_le_not_ge.mpr ⟨hle, hyx⟩))) id
  have hzy : z ≤ y := (htot y z).elim
    (fun hle => by by_contra hzy; exact hyz ((hlt y z).mpr (lt_iff_le_not_ge.mpr ⟨hle, hzy⟩))) id
  exact (lt_iff_le_not_ge.mp ((hlt x z).mp hxz)).2 (le_trans hzy hyx)

/-- Pullback of a strict weak order along any function is a strict weak order. -/
theorem IsStrictWeakOrder.comap (h : IsStrictWeakOrder lt) (f : β → α) :
    IsStrictWeakOrder (fun x y => lt (f x) (f y)) :=
  ⟨fun _ _ hxy => h.asymm hxy, fun _ _ _ hxy hyz => h.neg_trans hxy hyz⟩

/-- Equivalence transport invariance of strict weak orders. -/
theorem isStrictWeakOrder_comap_equiv_iff (e : β ≃ α) :
    IsStrictWeakOrder (fun x y => lt (e x) (e y)) ↔ IsStrictWeakOrder lt := by
  refine ⟨fun h => ?_, fun h => h.comap e⟩
  have h' := h.comap e.symm
  have heq : (fun x y => lt (e (e.symm x)) (e (e.symm y))) = lt := by funext x y; simp
  rwa [heq] at h'

/-- The dual (flipped) relation of a strict weak order is a strict weak order. -/
theorem IsStrictWeakOrder.dual (h : IsStrictWeakOrder lt) :
    IsStrictWeakOrder (fun x y => lt y x) :=
  ⟨fun _ _ hxy => h.asymm hxy, fun _ _ _ hxy hyz => h.neg_trans hyz hxy⟩

theorem isStrictWeakOrder_dual_iff :
    IsStrictWeakOrder (fun x y => lt y x) ↔ IsStrictWeakOrder lt :=
  ⟨fun h => h.dual, fun h => h.dual⟩

/-- The indifference setoid of a strict weak order. -/
def strictWeakSetoid (h : IsStrictWeakOrder lt) : Setoid α where
  r := strictWeakIndiff lt
  iseqv := h.indiff_equivalence

@[simp]
theorem strictWeakSetoid_r (h : IsStrictWeakOrder lt) {x y : α} :
    (strictWeakSetoid h).r x y ↔ ¬ lt x y ∧ ¬ lt y x := Iff.rfl

private def strictWeakQuotLe (h : IsStrictWeakOrder lt) :
    Quotient (strictWeakSetoid h) → Quotient (strictWeakSetoid h) → Prop :=
  Quotient.lift₂ (strictWeakLe lt) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun hxy => h.neg_trans h₂.2 (h.neg_trans hxy h₁.1),
      fun hxy => h.neg_trans h₂.1 (h.neg_trans hxy h₁.2)⟩

private def strictWeakQuotLt (h : IsStrictWeakOrder lt) :
    Quotient (strictWeakSetoid h) → Quotient (strictWeakSetoid h) → Prop :=
  Quotient.lift₂ lt fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun hxy => by by_contra hn; exact h.neg_trans h₁.1 (h.neg_trans hn h₂.2) hxy,
      fun hxy => by by_contra hn; exact h.neg_trans h₁.2 (h.neg_trans hn h₂.1) hxy⟩

/-- The canonical `LinearOrder` on the indifference quotient of a strict weak order. -/
@[instance_reducible]
noncomputable def strictWeakIndiffQuotLinearOrder (h : IsStrictWeakOrder lt) :
    LinearOrder (Quotient (strictWeakSetoid h)) :=
  { le := strictWeakQuotLe h
    lt := strictWeakQuotLt h
    le_refl := fun q => Quotient.inductionOn q fun x => h.irrefl x
    le_trans := fun q₁ q₂ q₃ => Quotient.inductionOn₃ q₁ q₂ q₃ fun _ _ _ => h.strictWeakLe_trans
    lt_iff_le_not_ge := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y =>
      (h.strictWeakLe_strict_iff x y).symm
    le_antisymm := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun _ _ h₁ h₂ =>
      Quotient.sound (s := strictWeakSetoid h) ⟨h₂, h₁⟩
    le_total := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y => h.strictWeakLe_total x y
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _ }

theorem strictWeakOrder_indifferenceQuot_le_iff (h : IsStrictWeakOrder lt) (x y : α) :
    (strictWeakIndiffQuotLinearOrder h).le
      (Quotient.mk (strictWeakSetoid h) x) (Quotient.mk (strictWeakSetoid h) y) ↔ ¬ lt y x :=
  Iff.rfl

theorem strictWeakOrder_indifferenceQuot_lt_iff (h : IsStrictWeakOrder lt) (x y : α) :
    (strictWeakIndiffQuotLinearOrder h).lt
      (Quotient.mk (strictWeakSetoid h) x) (Quotient.mk (strictWeakSetoid h) y) ↔ lt x y :=
  Iff.rfl

theorem strictWeakOrder_indifferenceQuot_eq_iff (h : IsStrictWeakOrder lt) (x y : α) :
    Quotient.mk (strictWeakSetoid h) x = Quotient.mk (strictWeakSetoid h) y ↔
      strictWeakIndiff lt x y := Quotient.eq (r := strictWeakSetoid h)

/-- Every strict weak order induces a canonical `LinearOrder` on its indifference quotient whose
weak and strict relations reflect `fun x y => ¬ lt y x` and `lt`. -/
theorem strictWeakOrder_indifferenceQuot_linearOrder (h : IsStrictWeakOrder lt) :
    ∃ inst : LinearOrder (Quotient (strictWeakSetoid h)),
      (∀ x y : α,
        inst.le (Quotient.mk (strictWeakSetoid h) x)
          (Quotient.mk (strictWeakSetoid h) y) ↔ ¬ lt y x) ∧
      (∀ x y : α,
        inst.lt (Quotient.mk (strictWeakSetoid h) x)
          (Quotient.mk (strictWeakSetoid h) y) ↔ lt x y) :=
  ⟨strictWeakIndiffQuotLinearOrder h,
    strictWeakOrder_indifferenceQuot_le_iff h,
    strictWeakOrder_indifferenceQuot_lt_iff h⟩

/-- Universal factorization of weak-order-preserving maps from a strict weak order into a
partial order through the indifference quotient. -/
theorem strictWeakOrder_indifferenceQuot_factor (h : IsStrictWeakOrder lt) [PartialOrder β]
    {f : α → β} (hf : ∀ x y, ¬ lt y x → f x ≤ f y) :
    ∃ g : Quotient (strictWeakSetoid h) → β,
      (∀ q₁ q₂, (strictWeakIndiffQuotLinearOrder h).le q₁ q₂ → g q₁ ≤ g q₂) ∧
      ∀ x, g (Quotient.mk (strictWeakSetoid h) x) = f x :=
  ⟨Quotient.lift f fun x y hxy => le_antisymm (hf x y hxy.2) (hf y x hxy.1),
    fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y hxy => hf x y hxy, fun _ => rfl⟩

/-- Uniqueness of factorization through the indifference quotient of a strict weak order. -/
theorem strictWeakOrder_indifferenceQuot_factor_unique (h : IsStrictWeakOrder lt)
    {g₁ g₂ : Quotient (strictWeakSetoid h) → β}
    (heq : ∀ x, g₁ (Quotient.mk (strictWeakSetoid h) x) = g₂ (Quotient.mk (strictWeakSetoid h) x)) :
    g₁ = g₂ := funext fun q => Quotient.inductionOn q heq

end StrictWeakOrder

/-! ## Section 3: Semiorders, Canonical Weak-Order Trace, and Scott–Suppes Theorem -/

section Semiorder

variable {α : Type u} {β : Type v} {lt : α → α → Prop}

/-- A binary relation `lt` is a semiorder (Luce, Scott–Suppes) if it is irreflexive,
`(2 + 2)`-free (Ferrers / interval order axiom), and `(3 + 1)`-free (semitransitive). -/
def IsSemiorder (lt : α → α → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧
  (∀ x y z w, lt x y → lt z w → lt x w ∨ lt z y) ∧
  (∀ x y z w, lt x y → lt y z → lt x w ∨ lt w z)

theorem isSemiorder_def :
    IsSemiorder (α := α) = fun r => (∀ x, ¬ r x x) ∧
      (∀ x y z w, r x y → r z w → r x w ∨ r z y) ∧
      (∀ x y z w, r x y → r y z → r x w ∨ r w z) := by funext r; rfl

theorem isSemiorder_iff :
    IsSemiorder lt ↔ (∀ x, ¬ lt x x) ∧
      (∀ x y z w, lt x y → lt z w → lt x w ∨ lt z y) ∧
      (∀ x y z w, lt x y → lt y z → lt x w ∨ lt w z) := Iff.rfl

theorem IsSemiorder.irrefl (h : IsSemiorder lt) (x : α) : ¬ lt x x := h.1 x

theorem IsSemiorder.twoPlusTwo_free (h : IsSemiorder lt) {x y z w : α}
    (hxy : lt x y) (hzw : lt z w) : lt x w ∨ lt z y := h.2.1 x y z w hxy hzw

theorem IsSemiorder.threePlusOne_free (h : IsSemiorder lt) {x y z : α}
    (hxy : lt x y) (hyz : lt y z) (w : α) : lt x w ∨ lt w z := h.2.2 x y z w hxy hyz

theorem IsSemiorder.asymm (h : IsSemiorder lt) {x y : α} (hxy : lt x y) : ¬ lt y x := fun hyx =>
  (h.twoPlusTwo_free hxy hyx).elim (h.irrefl x) (h.irrefl y)

theorem IsSemiorder.trans (h : IsSemiorder lt) {x y z : α} (hxy : lt x y) (hyz : lt y z) :
    lt x z := (h.threePlusOne_free hxy hyz z).elim id fun hzz => False.elim (h.irrefl z hzz)

/-- Every semiorder is a strict partial order (`_root_.IsStrictOrder`). -/
theorem IsSemiorder.isStrictOrder (h : IsSemiorder lt) : _root_.IsStrictOrder α lt :=
  { irrefl := h.irrefl, trans := fun _ _ _ h₁ h₂ => h.trans h₁ h₂ }

/-- Every strict weak order is a semiorder. -/
theorem IsStrictWeakOrder.isSemiorder (h : IsStrictWeakOrder lt) : IsSemiorder lt :=
  ⟨h.irrefl,
   fun _ _ _ w hxy hzw => (h.lt_or_lt_of_lt hxy w).imp_right fun hwy => h.trans hzw hwy,
   fun _ _ _ w hxy hyz => h.lt_or_lt_of_lt (h.trans hxy hyz) w⟩

/-- The dual (flipped) relation of a semiorder is a semiorder. -/
theorem IsSemiorder.dual (h : IsSemiorder lt) : IsSemiorder (fun x y => lt y x) :=
  ⟨h.irrefl, fun _ _ _ _ hyx hwz => h.twoPlusTwo_free hwz hyx,
   fun _ _ _ w hyx hzy => (h.threePlusOne_free hzy hyx w).symm⟩

theorem isSemiorder_dual_iff : IsSemiorder (fun x y => lt y x) ↔ IsSemiorder lt :=
  ⟨fun h => h.dual, fun h => h.dual⟩

/-- Pullback of a semiorder along any function is a semiorder. -/
theorem IsSemiorder.comap (h : IsSemiorder lt) (f : β → α) :
    IsSemiorder (fun x y => lt (f x) (f y)) :=
  ⟨fun x => h.irrefl (f x), fun _ _ _ _ h₁ h₂ => h.twoPlusTwo_free h₁ h₂,
   fun _ _ _ w h₁ h₂ => h.threePlusOne_free h₁ h₂ (f w)⟩

/-- Equivalence transport invariance of semiorders. -/
theorem isSemiorder_comap_equiv_iff (e : β ≃ α) :
    IsSemiorder (fun x y => lt (e x) (e y)) ↔ IsSemiorder lt := by
  refine ⟨fun h => ?_, fun h => h.comap e⟩
  have h' := h.comap e.symm
  have heq : (fun x y => lt (e (e.symm x)) (e (e.symm y))) = lt := by funext x y; simp
  rwa [heq] at h'

/-- The canonical weak-order trace of a binary relation `lt`: `x` precedes `y` in the trace if
either some `z` satisfies `lt x z ∧ ¬ lt y z` or some `z` satisfies `lt z y ∧ ¬ lt z x`. -/
def semiorderWeakTrace (lt : α → α → Prop) (x y : α) : Prop :=
  (∃ z, lt x z ∧ ¬ lt y z) ∨ (∃ z, lt z y ∧ ¬ lt z x)

theorem semiorderWeakTrace_def (lt : α → α → Prop) :
    semiorderWeakTrace lt = fun x y => (∃ z, lt x z ∧ ¬ lt y z) ∨ (∃ z, lt z y ∧ ¬ lt z x) := by
  funext x y; rfl

theorem semiorderWeakTrace_iff {x y : α} :
    semiorderWeakTrace lt x y ↔ (∃ z, lt x z ∧ ¬ lt y z) ∨ (∃ z, lt z y ∧ ¬ lt z x) := Iff.rfl

/-- The canonical weak-order trace of a semiorder extends `lt`. -/
theorem IsSemiorder.lt_imp_weakTrace (h : IsSemiorder lt) {x y : α} (hxy : lt x y) :
    semiorderWeakTrace lt x y := Or.inl ⟨y, hxy, h.irrefl y⟩

/-- The canonical weak-order trace of any semiorder is a strict weak order. -/
theorem IsSemiorder.isStrictWeakOrder_weakTrace (h : IsSemiorder lt) :
    IsStrictWeakOrder (semiorderWeakTrace lt) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy hyx
    rcases hxy with ⟨z₁, hxz₁, hnyz₁⟩ | ⟨z₁, hz₁y, hnz₁x⟩ <;>
    rcases hyx with ⟨z₂, hyz₂, hnxz₂⟩ | ⟨z₂, hz₂x, hnz₂y⟩
    · exact (h.twoPlusTwo_free hxz₁ hyz₂).elim hnxz₂ hnyz₁
    · exact (h.threePlusOne_free hz₂x hxz₁ y).elim hnz₂y hnyz₁
    · exact (h.threePlusOne_free hz₁y hyz₂ x).elim hnz₁x hnxz₂
    · exact (h.twoPlusTwo_free hz₁y hz₂x).elim hnz₁x hnz₂y
  · intro x y z hxy hyz hxz
    simp only [semiorderWeakTrace_iff, not_or, not_exists, not_and, not_not] at hxy hyz
    rcases hxz with ⟨w, hxw, hnzw⟩ | ⟨w, hwz, hnwx⟩
    · exact hnzw (hyz.1 w (hxy.1 w hxw))
    · exact hnwx (hxy.2 w (hyz.2 w hwz))

/-- For a strict weak order, the canonical weak-order trace coincides with the relation itself. -/
theorem IsStrictWeakOrder.weakTrace_eq (h : IsStrictWeakOrder lt) :
    semiorderWeakTrace lt = lt := by
  funext x y; apply propext
  refine ⟨fun htr => ?_, h.isSemiorder.lt_imp_weakTrace⟩
  rcases htr with ⟨z, hxz, hnyz⟩ | ⟨z, hzy, hnzx⟩
  · by_contra hxy; exact h.neg_trans hxy hnyz hxz
  · by_contra hxy; exact h.neg_trans hnzx hxy hzy

/-- A real function `u : α → ℝ` is a unit-threshold representation of `lt` if
`lt x y ↔ u x + 1 < u y` for all `x, y`. -/
def IsUnitThresholdRep (lt : α → α → Prop) (u : α → ℝ) : Prop :=
  ∀ x y, lt x y ↔ u x + 1 < u y

theorem isUnitThresholdRep_def (lt : α → α → Prop) :
    IsUnitThresholdRep lt = fun u => ∀ x y, lt x y ↔ u x + 1 < u y := by funext u; rfl

theorem isUnitThresholdRep_iff {u : α → ℝ} :
    IsUnitThresholdRep lt u ↔ ∀ x y, lt x y ↔ u x + 1 < u y := Iff.rfl

/-- Unit-threshold representations are invariant under additive translation. -/
theorem IsUnitThresholdRep.add_const {u : α → ℝ} (hu : IsUnitThresholdRep lt u) (c : ℝ) :
    IsUnitThresholdRep lt (fun x => u x + c) := fun x y => by
  rw [hu x y]; constructor <;> intro h <;> linarith

/-- Negating a unit-threshold utility represents the dual (flipped) relation. -/
theorem IsUnitThresholdRep.dual {u : α → ℝ} (hu : IsUnitThresholdRep lt u) :
    IsUnitThresholdRep (fun x y => lt y x) (fun x => -u x) := fun x y => by
  dsimp only; rw [hu y x]; constructor <;> intro h <;> linarith

/-- Pulling back a unit-threshold representation along `f` represents the pulled-back relation. -/
theorem IsUnitThresholdRep.comap {u : α → ℝ} (hu : IsUnitThresholdRep lt u) (f : β → α) :
    IsUnitThresholdRep (fun x y => lt (f x) (f y)) (u ∘ f) := fun x y => hu (f x) (f y)

/-- Soundness: every relation admitting a unit-threshold real representation is a semiorder. -/
theorem IsUnitThresholdRep.isSemiorder {u : α → ℝ} (hu : IsUnitThresholdRep lt u) :
    IsSemiorder lt := by
  refine ⟨fun x hxx => by have := (hu x x).mp hxx; linarith, ?_, ?_⟩
  · intro x y z w hxy hzw
    have h1 := (hu x y).mp hxy; have h2 := (hu z w).mp hzw
    by_contra hn; push Not at hn
    have h3 : ¬ (u x + 1 < u w) := mt (hu x w).mpr hn.1
    have h4 : ¬ (u z + 1 < u y) := mt (hu z y).mpr hn.2
    linarith
  · intro x y z w hxy hyz
    have h1 := (hu x y).mp hxy; have h2 := (hu y z).mp hyz
    by_contra hn; push Not at hn
    have h3 : ¬ (u x + 1 < u w) := mt (hu x w).mpr hn.1
    have h4 : ¬ (u w + 1 < u z) := mt (hu w z).mpr hn.2
    linarith

end Semiorder

/-! ### Private Proof Machinery for the Scott–Suppes Theorem -/

section ScottSuppesProof

variable {α : Type u}

private inductive StepKind | P | N deriving DecidableEq

private def stepValid (lt : α → α → Prop) : StepKind → α → α → Prop
  | .P, x, y => lt x y
  | .N, x, y => ¬ lt y x

private def isPNChain (lt : α → α → Prop) : List (α × StepKind) → α → Prop
  | [], _ => True
  | [(v, k)], t => stepValid lt k v t
  | (v₁, k₁) :: (v₂, k₂) :: rest, t => stepValid lt k₁ v₁ v₂ ∧ isPNChain lt ((v₂, k₂) :: rest) t

private def isClosedPNWalk (lt : α → α → Prop) : List (α × StepKind) → Prop
  | [] => False
  | (v, k) :: rest => isPNChain lt ((v, k) :: rest) v

private def pCount (ks : List StepKind) : ℕ := ks.count StepKind.P

private def qCount (ks : List StepKind) : ℕ := ks.count StepKind.N

private theorem pCount_add_qCount (ks : List StepKind) : pCount ks + qCount ks = ks.length := by
  induction ks with
  | nil => simp [pCount, qCount]
  | cons k rest ih => cases k <;> simp [pCount, qCount] at ih ⊢ <;> omega

private theorem pCount_rotate (ks : List StepKind) (r : ℕ) : pCount (ks.rotate r) = pCount ks := by
  simpa [pCount] using (List.rotate_perm ks r).count_eq (a := StepKind.P)

private theorem qCount_rotate (ks : List StepKind) (r : ℕ) : qCount (ks.rotate r) = qCount ks := by
  simpa [qCount] using (List.rotate_perm ks r).count_eq (a := StepKind.N)

private theorem isPNChain_append_singleton {lt : α → α → Prop}
    (l : List (α × StepKind)) (v t : α) (k : StepKind) (hl : l ≠ []) :
    isPNChain lt (l ++ [(v, k)]) t ↔ isPNChain lt l v ∧ stepValid lt k v t := by
  induction l with
  | nil => contradiction
  | cons hd tl ih =>
      rcases hd with ⟨v₁, k₁⟩
      cases tl with
      | nil => simp [isPNChain]
      | cons hd₂ tl₂ =>
          rcases hd₂ with ⟨v₂, k₂⟩
          change stepValid lt k₁ v₁ v₂ ∧ isPNChain lt (((v₂, k₂) :: tl₂) ++ [(v, k)]) t ↔
            (stepValid lt k₁ v₁ v₂ ∧ isPNChain lt ((v₂, k₂) :: tl₂) v) ∧ stepValid lt k v t
          rw [ih (List.cons_ne_nil _ _), and_assoc]

private theorem isClosedPNWalk_rotate {lt : α → α → Prop}
    {c : List (α × StepKind)} (hc : isClosedPNWalk lt c) (r : ℕ) :
    isClosedPNWalk lt (c.rotate r) := by
  induction r with
  | zero => simpa using hc
  | succ r ih =>
      rw [← List.rotate_rotate]
      cases hcr : c.rotate r with
      | nil => rw [hcr] at ih; exact False.elim ih
      | cons hd tl =>
          rcases hd with ⟨v₁, k₁⟩
          rw [hcr] at ih
          cases tl with
          | nil => simpa [isClosedPNWalk, isPNChain] using ih
          | cons hd₂ tl₂ =>
              rcases hd₂ with ⟨v₂, k₂⟩
              have hrot : ((v₁, k₁) :: (v₂, k₂) :: tl₂).rotate 1 =
                  (v₂, k₂) :: (tl₂ ++ [(v₁, k₁)]) := by simp [List.rotate_cons_succ]
              rw [hrot]
              exact (isPNChain_append_singleton ((v₂, k₂) :: tl₂) v₁ v₂ k₁
                (List.cons_ne_nil _ _)).mpr ⟨ih.2, ih.1⟩

private theorem isPNChain_allP_lt {lt : α → α → Prop} (h : IsSemiorder lt) :
    ∀ (l : List (α × StepKind)) (v t : α),
      isPNChain lt ((v, .P) :: l) t → (∀ x ∈ l, x.2 = .P) → lt v t
  | [], _, _, hch, _ => hch
  | (v₂, k₂) :: rest, _, t, hch, hall => by
      have hk₂ : k₂ = .P := hall (v₂, k₂) (List.mem_cons_self ..)
      subst hk₂
      exact h.trans hch.1
        (isPNChain_allP_lt h rest v₂ t hch.2 fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem rotate_head3 (l : List StepKind) (r : ℕ) (h3 : 3 ≤ l.length) :
    ∃ rest, l.rotate r =
      l[r % l.length]'(Nat.mod_lt _ (by omega)) ::
      l[(1 + r) % l.length]'(Nat.mod_lt _ (by omega)) ::
      l[(2 + r) % l.length]'(Nat.mod_lt _ (by omega)) :: rest := by
  have hlen : 3 ≤ (l.rotate r).length := by simpa [List.length_rotate] using h3
  match hrot : l.rotate r with
  | a :: b :: c :: rest =>
      have h0 := List.getElem_rotate (l := l) (n := r) (k := 0) (by omega)
      have h1 := List.getElem_rotate (l := l) (n := r) (k := 1) (by omega)
      have h2 := List.getElem_rotate (l := l) (n := r) (k := 2) (by omega)
      simp only [hrot, List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add] at h0 h1 h2
      exact ⟨rest, by simp [h0, h1, h2]⟩
  | [] | [_] | [_, _] => simp [hrot] at hlen

/-- Combinatorial cyclic pattern lemma: any binary cycle of `P` and `N` with `p ≥ 2` and
`1 ≤ q ≤ p` admits a cyclic rotation starting with `[P, P, N]` or `[P, N, P]`. -/
private theorem cyclic_pattern_PPN_or_PNP (ks : List StepKind)
    (hp : 2 ≤ pCount ks) (hq1 : 1 ≤ qCount ks) (hqp : qCount ks ≤ pCount ks) :
    ∃ r, (∃ rest, ks.rotate r = .P :: .P :: .N :: rest) ∨
      (∃ rest, ks.rotate r = .P :: .N :: .P :: rest) := by
  have hm : 3 ≤ ks.length := by have := pCount_add_qCount ks; omega
  have hmpos : 0 < ks.length := by omega
  let next : Fin ks.length → Fin ks.length :=
    fun i => ⟨(i.val + 1) % ks.length, Nat.mod_lt _ hmpos⟩
  have hnext_inj : Function.Injective next := by
    intro i j hij
    have hval : (i.val + 1) % ks.length = (j.val + 1) % ks.length := congrArg Fin.val hij
    apply Fin.ext; have hi := i.isLt; have hj := j.isLt
    by_cases hi1 : i.val + 1 < ks.length <;> by_cases hj1 : j.val + 1 < ks.length
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · rw [Nat.mod_eq_of_lt hi1, show j.val + 1 = ks.length by omega, Nat.mod_self] at hval; omega
    · rw [show i.val + 1 = ks.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega
  by_cases hPP : ∃ i : Fin ks.length, ks[i.val] = .P ∧ ks[(next i).val] = .P
  · rcases hPP with ⟨i, hiP, hi1P⟩
    have hNmem : StepKind.N ∈ ks := List.count_pos_iff.mp (by dsimp [qCount] at hq1; omega)
    rcases List.getElem_of_mem hNmem with ⟨jval, hjlt, hjN⟩
    have hex_d : ∃ d : ℕ, ks[(i.val + d) % ks.length]'(Nat.mod_lt _ hmpos) = .N := by
      refine ⟨(jval + ks.length - i.val) % ks.length, ?_⟩
      have hmod : (i.val + (jval + ks.length - i.val) % ks.length) % ks.length = jval := by
        have hi := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + (jval + ks.length - i.val) = jval + ks.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      simpa [hmod] using hjN
    classical
    let d := Nat.find hex_d
    have hdN : ks[(i.val + d) % ks.length]'(Nat.mod_lt _ hmpos) = .N := Nat.find_spec hex_d
    have hd_ne0 : d ≠ 0 := fun hd0 => by
      have h0 : ks[i.val] = .N := by
        rw [hd0] at hdN; simpa [Nat.mod_eq_of_lt i.isLt] using hdN
      rw [hiP] at h0; cases h0
    have hd_ne1 : d ≠ 1 := fun hd1 => by
      have h1 : ks[(next i).val] = .N := by simpa [next, hd1] using hdN
      rw [hi1P] at h1; cases h1
    have hprev : ∀ t < d, ks[(i.val + t) % ks.length]'(Nat.mod_lt _ hmpos) = .P := fun t ht => by
      have hne : ks[(i.val + t) % ks.length]'(Nat.mod_lt _ hmpos) ≠ .N := Nat.find_min hex_d ht
      cases hk : ks[(i.val + t) % ks.length]'(Nat.mod_lt _ hmpos) with
      | P => rfl
      | N => exact False.elim (hne hk)
    let r := (i.val + (d - 2)) % ks.length
    rcases rotate_head3 ks r hm with ⟨rest, hrot⟩
    have h0 : ks[r % ks.length]'(Nat.mod_lt _ hmpos) = .P := by
      simpa [r, Nat.mod_mod] using hprev (d - 2) (by omega)
    have h1 : ks[(1 + r) % ks.length]'(Nat.mod_lt _ hmpos) = .P := by
      have hm1 : (1 + r) % ks.length = (i.val + (d - 1)) % ks.length := by
        dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [hm1] using hprev (d - 1) (by omega)
    have h2 : ks[(2 + r) % ks.length]'(Nat.mod_lt _ hmpos) = .N := by
      have hm2 : (2 + r) % ks.length = (i.val + d) % ks.length := by
        dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [hm2] using hdN
    exact ⟨r, Or.inl ⟨rest, by rw [hrot, h0, h1, h2]⟩⟩
  · push Not at hPP
    let S_P : Finset (Fin ks.length) := Finset.univ.filter fun i => ks[i.val] = .P
    let S_N : Finset (Fin ks.length) := Finset.univ.filter fun i => ks[i.val] = .N
    have hcard_count : ∀ k : StepKind,
        (Finset.univ.filter fun i : Fin ks.length => ks[i.val] = k).card = ks.count k := by
      intro k
      have hmap : ks = (List.finRange ks.length).map (fun i : Fin ks.length => ks[i.val]) :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      have h1 : ks.count k =
          (List.finRange ks.length).countP (fun i : Fin ks.length => decide (ks[i.val] = k)) := by
        rw [List.count_eq_countP]; conv_lhs => rw [hmap]
        rw [List.countP_map]; rfl
      rw [h1, Finset.card_def, List.countP_eq_length_filter]; rfl
    have himg_sub : S_P.image next ⊆ S_N := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have hneP : ks[(next i).val] ≠ .P := hPP i (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hk : ks[(next i).val] with
      | P => exact False.elim (hneP hk)
      | N => rfl
    have himg_eq : S_P.image next = S_N := by
      apply Finset.eq_of_subset_of_card_le himg_sub
      rw [Finset.card_image_of_injective S_P hnext_inj, hcard_count .P, hcard_count .N]
      exact hqp
    have hSP_pos : 0 < S_P.card := by
      rw [hcard_count .P]; exact Nat.lt_of_lt_of_le (by omega) hp
    rcases Finset.card_pos.mp hSP_pos with ⟨i, hi⟩
    have hiP : ks[i.val] = .P := (Finset.mem_filter.mp hi).2
    have h1mem : next i ∈ S_N := himg_eq ▸ Finset.mem_image_of_mem next hi
    have hi1N : ks[(next i).val] = .N := (Finset.mem_filter.mp h1mem).2
    have hi2P : ks[(next (next i)).val] = .P := by
      cases hk : ks[(next (next i)).val] with
      | P => rfl
      | N =>
          have hmem : next (next i) ∈ S_P.image next :=
            himg_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
          have hji : j = next i := hnext_inj hjeq
          subst hji; have := (Finset.mem_filter.mp hj).2; rw [hi1N] at this; cases this
    rcases rotate_head3 ks i.val hm with ⟨rest, hrot⟩
    have h0 : ks[i.val % ks.length]'(Nat.mod_lt _ hmpos) = .P := by
      simpa [Nat.mod_eq_of_lt i.isLt] using hiP
    have h1 : ks[(1 + i.val) % ks.length]'(Nat.mod_lt _ hmpos) = .N := by
      have hm1 : (1 + i.val) % ks.length = (next i).val := by simp [next, Nat.add_comm]
      simpa [hm1] using hi1N
    have h2 : ks[(2 + i.val) % ks.length]'(Nat.mod_lt _ hmpos) = .P := by
      have hm2 : (2 + i.val) % ks.length = (next (next i)).val := by
        dsimp [next]
        rw [Nat.add_mod ((i.val + 1) % ks.length) 1 ks.length, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      simpa [hm2] using hi2P
    exact ⟨i.val, Or.inr ⟨rest, by rw [hrot, h0, h1, h2]⟩⟩

private theorem reduce_step_counts (x y z w : α) (k₁ k₂ k₃ k₄ : StepKind)
    (tl : List (α × StepKind))
    (hk : (k₁ = .P ∧ k₂ = .P ∧ k₃ = .N) ∨ (k₁ = .P ∧ k₂ = .N ∧ k₃ = .P)) :
    let c₁ := (x, k₁) :: (y, k₂) :: (z, k₃) :: (w, k₄) :: tl
    let c₂ := (x, StepKind.P) :: (w, k₄) :: tl
    c₂.length < c₁.length ∧
    pCount (c₂.map Prod.snd) + 1 = pCount (c₁.map Prod.snd) ∧
    qCount (c₂.map Prod.snd) + 1 = qCount (c₁.map Prod.snd) := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [pCount, qCount, List.count_cons]

/-- Cycle Lemma (Step A): in a semiorder, no closed `PN`-walk has `p ≥ 1` and `q ≤ p`. -/
private theorem no_closedPNWalk_p_ge_q {lt : α → α → Prop} (h : IsSemiorder lt) :
    ∀ (L : ℕ) (c : List (α × StepKind)),
      c.length = L → isClosedPNWalk lt c →
      1 ≤ pCount (c.map Prod.snd) →
      qCount (c.map Prod.snd) ≤ pCount (c.map Prod.snd) → False := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro c hlen hc hp hqp
      by_cases hq0 : qCount (c.map Prod.snd) = 0
      · cases c with
        | nil => exact False.elim hc
        | cons hd tl =>
            rcases hd with ⟨v, k⟩
            have hall : ∀ x ∈ ((v, k) :: tl), x.2 = .P := fun x hx => by
              cases hk : x.2 with
              | P => rfl
              | N =>
                  have hpos : 0 < qCount (((v, k) :: tl).map Prod.snd) :=
                    List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, hx, hk⟩)
                  omega
            have hkP : k = .P := hall (v, k) (List.mem_cons_self ..)
            subst hkP
            exact h.irrefl v
              (isPNChain_allP_lt h tl v v hc fun x hx => hall x (List.mem_cons_of_mem _ hx))
      · have hq1 : 1 ≤ qCount (c.map Prod.snd) := by omega
        by_cases hp1 : pCount (c.map Prod.snd) = 1
        · have hq1' : qCount (c.map Prod.snd) = 1 := by omega
          have hlen2 : c.length = 2 := by
            have := pCount_add_qCount (c.map Prod.snd); simp only [List.length_map] at this; omega
          match c with
          | [(a, k₁), (b, k₂)] =>
              cases k₁ <;> cases k₂
              · simp [qCount] at hq1'
              · exact hc.2 hc.1
              · exact hc.1 hc.2
              · simp [pCount] at hp1
          | [] | [_] | _ :: _ :: _ :: _ => simp at hlen2
        · have hp2 : 2 ≤ pCount (c.map Prod.snd) := by omega
          rcases cyclic_pattern_PPN_or_PNP (c.map Prod.snd) hp2 hq1 hqp with
            ⟨r, ⟨rest, hpat⟩ | ⟨rest, hpat⟩⟩
          · let c' := c.rotate r
            have hc' : isClosedPNWalk lt c' := isClosedPNWalk_rotate hc r
            have hmap : c'.map Prod.snd = .P :: .P :: .N :: rest := by
              simpa [c', List.map_rotate] using hpat
            have hp' : pCount (c'.map Prod.snd) = pCount (c.map Prod.snd) := by
              simpa [c', List.map_rotate] using pCount_rotate (c.map Prod.snd) r
            have hq' : qCount (c'.map Prod.snd) = qCount (c.map Prod.snd) := by
              simpa [c', List.map_rotate] using qCount_rotate (c.map Prod.snd) r
            have hlen' : c'.length = L := by simp [c', List.length_rotate, hlen]
            match c' with
            | [(x, k₁), (y, k₂), (z, k₃)] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
                rcases hmap with ⟨rfl, rfl, rfl, _⟩
                exact hc'.2.2 (h.trans hc'.1 hc'.2.1)
            | (x, k₁) :: (y, k₂) :: (z, k₃) :: (w, k₄) :: tl =>
                simp only [List.map_cons, List.cons.injEq] at hmap
                rcases hmap with ⟨rfl, rfl, rfl, _⟩
                have hxw : lt x w :=
                  (h.threePlusOne_free hc'.1 hc'.2.1 w).elim id fun hz => False.elim (hc'.2.2.1 hz)
                have hred := reduce_step_counts x y z w .P .P .N k₄ tl (Or.inl ⟨rfl, rfl, rfl⟩)
                exact ih _ (by omega) ((x, .P) :: (w, k₄) :: tl) rfl ⟨hxw, hc'.2.2.2⟩
                  (by omega) (by omega)
            | [] | [_] | [_, _] => simp at hmap
          · let c' := c.rotate r
            have hc' : isClosedPNWalk lt c' := isClosedPNWalk_rotate hc r
            have hmap : c'.map Prod.snd = .P :: .N :: .P :: rest := by
              simpa [c', List.map_rotate] using hpat
            have hp' : pCount (c'.map Prod.snd) = pCount (c.map Prod.snd) := by
              simpa [c', List.map_rotate] using pCount_rotate (c.map Prod.snd) r
            have hq' : qCount (c'.map Prod.snd) = qCount (c.map Prod.snd) := by
              simpa [c', List.map_rotate] using qCount_rotate (c.map Prod.snd) r
            have hlen' : c'.length = L := by simp [c', List.length_rotate, hlen]
            match c' with
            | [(x, k₁), (y, k₂), (z, k₃)] =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
                rcases hmap with ⟨rfl, rfl, rfl, _⟩
                exact hc'.2.1 (h.trans hc'.2.2 hc'.1)
            | (x, k₁) :: (y, k₂) :: (z, k₃) :: (w, k₄) :: tl =>
                simp only [List.map_cons, List.cons.injEq] at hmap
                rcases hmap with ⟨rfl, rfl, rfl, _⟩
                have hxw : lt x w :=
                  (h.twoPlusTwo_free hc'.1 hc'.2.2.1).elim id fun hzy => False.elim (hc'.2.1 hzy)
                have hred := reduce_step_counts x y z w .P .N .P k₄ tl (Or.inr ⟨rfl, rfl, rfl⟩)
                exact ih _ (by omega) ((x, .P) :: (w, k₄) :: tl) rfl ⟨hxw, hc'.2.2.2⟩
                  (by omega) (by omega)
            | [] | [_] | [_, _] => simp at hmap

private def bfWeight [Fintype α] (lt : α → α → Prop) [DecidableRel lt] (x y : α) : ℤ :=
  let M : ℤ := (Fintype.card α : ℤ) + 1
  if lt x y then M + 1 else -M

private def isValidWalk (lt : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => ¬ lt y x ∧ isValidWalk lt (y :: rest)

private def walkWeight [Fintype α] (lt : α → α → Prop) [DecidableRel lt] : List α → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => bfWeight lt x y + walkWeight lt (y :: rest)

private theorem isValidWalk_append_singleton {lt : α → α → Prop}
    (vs : List α) (x y : α) (hlast : vs.getLast? = some x) :
    isValidWalk lt (vs ++ [y]) ↔ isValidWalk lt vs ∧ ¬ lt y x := by
  induction vs with
  | nil => simp at hlast
  | cons a tl ih =>
      cases tl with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
               simp [isValidWalk]
      | cons b tl₂ =>
          have hlast' : (b :: tl₂).getLast? = some x := by
            simpa [List.getLast?_cons_cons] using hlast
          change ¬ lt b a ∧ isValidWalk lt ((b :: tl₂) ++ [y]) ↔
            (¬ lt b a ∧ isValidWalk lt (b :: tl₂)) ∧ ¬ lt y x
          rw [ih hlast', and_assoc]

private theorem walkWeight_append_singleton [Fintype α] {lt : α → α → Prop} [DecidableRel lt]
    (vs : List α) (x y : α) (hlast : vs.getLast? = some x) :
    walkWeight lt (vs ++ [y]) = walkWeight lt vs + bfWeight lt x y := by
  induction vs with
  | nil => simp at hlast
  | cons a tl ih =>
      cases tl with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
               simp [walkWeight]
      | cons b tl₂ =>
          have hlast' : (b :: tl₂).getLast? = some x := by
            simpa [List.getLast?_cons_cons] using hlast
          change bfWeight lt a b + walkWeight lt ((b :: tl₂) ++ [y]) =
            bfWeight lt a b + walkWeight lt (b :: tl₂) + bfWeight lt x y
          rw [ih hlast']; omega

private theorem isValidWalk_append_shared {lt : α → α → Prop} (l₁ : List α) (v : α) (l₂ : List α) :
    isValidWalk lt (l₁ ++ v :: l₂) ↔ isValidWalk lt (l₁ ++ [v]) ∧ isValidWalk lt (v :: l₂) := by
  induction l₁ with
  | nil => simp [isValidWalk]
  | cons a tl ih =>
      cases tl with
      | nil => simp [isValidWalk]
      | cons b tl₂ =>
          change ¬ lt b a ∧ isValidWalk lt ((b :: tl₂) ++ v :: l₂) ↔
            (¬ lt b a ∧ isValidWalk lt ((b :: tl₂) ++ [v])) ∧ isValidWalk lt (v :: l₂)
          rw [ih, and_assoc]

private theorem walkWeight_append_shared [Fintype α] {lt : α → α → Prop} [DecidableRel lt]
    (l₁ : List α) (v : α) (l₂ : List α) :
    walkWeight lt (l₁ ++ v :: l₂) = walkWeight lt (l₁ ++ [v]) + walkWeight lt (v :: l₂) := by
  induction l₁ with
  | nil => simp [walkWeight]
  | cons a tl ih =>
      cases tl with
      | nil => simp [walkWeight]
      | cons b tl₂ =>
          change bfWeight lt a b + walkWeight lt ((b :: tl₂) ++ v :: l₂) =
            bfWeight lt a b + walkWeight lt ((b :: tl₂) ++ [v]) + walkWeight lt (v :: l₂)
          rw [ih]; omega

private def toPNChain (lt : α → α → Prop) [DecidableRel lt] :
    List α → α → List (α × StepKind)
  | [], _ => []
  | [x], t => [(x, if lt x t then .P else .N)]
  | x :: y :: rest, t => (x, if lt x y then .P else .N) :: toPNChain lt (y :: rest) t

private theorem toPNChain_length (lt : α → α → Prop) [DecidableRel lt] (l : List α) (t : α) :
    (toPNChain lt l t).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [toPNChain, ih]

private theorem toPNChain_valid {lt : α → α → Prop} [DecidableRel lt] (l : List α) (t : α)
    (h : isValidWalk lt (l ++ [t])) : isPNChain lt (toPNChain lt l t) t := by
  induction l with
  | nil => simp [toPNChain, isPNChain]
  | cons x tl ih =>
      cases tl with
      | nil =>
          simp only [toPNChain, isPNChain]; simp only [List.cons_append, List.nil_append,
            isValidWalk] at h
          split_ifs with hlt <;> [exact hlt; exact h.1]
      | cons y rest =>
          simp only [toPNChain]; simp only [List.cons_append, isValidWalk] at h
          have hhead : stepValid lt (if lt x y then .P else .N) x y := by
            split_ifs with hlt <;> [exact hlt; exact h.1]
          cases rest with
          | nil => exact ⟨hhead, ih h.2⟩
          | cons _ _ => exact ⟨hhead, ih h.2⟩

private theorem toPNChain_weight [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (l : List α) (t : α) :
    walkWeight lt (l ++ [t]) =
      (pCount ((toPNChain lt l t).map Prod.snd) : ℤ) * ((Fintype.card α : ℤ) + 2) -
      (qCount ((toPNChain lt l t).map Prod.snd) : ℤ) * ((Fintype.card α : ℤ) + 1) := by
  induction l with
  | nil => simp [toPNChain, walkWeight, pCount, qCount]
  | cons x tl ih =>
      cases tl with
      | nil =>
          simp only [List.cons_append, List.nil_append, walkWeight, toPNChain, List.map_cons,
            List.map_nil, pCount, qCount, bfWeight]
          split_ifs <;> simp
          ring
      | cons y rest =>
          simp only [List.cons_append, walkWeight, toPNChain, List.map_cons, pCount, qCount,
            bfWeight] at ih ⊢
          split_ifs <;> simp <;> linarith

/-- Step B: any valid closed cycle of length `1 ≤ L ≤ Fintype.card α` has weight `≤ 0`. -/
private theorem closedCycle_weight_nonpos [Fintype α] {lt : α → α → Prop} [DecidableRel lt]
    (h : IsSemiorder lt) (v : α) (body : List α)
    (hval : isValidWalk lt (v :: body ++ [v])) (hlen : (v :: body).length ≤ Fintype.card α) :
    walkWeight lt (v :: body ++ [v]) ≤ 0 := by
  let c := toPNChain lt (v :: body) v
  have hclen : c.length = (v :: body).length := toPNChain_length lt (v :: body) v
  have hcvalid : isClosedPNWalk lt c := by
    have hch := toPNChain_valid (v :: body) v hval
    cases body with | nil => exact hch | cons _ _ => exact hch
  rw [toPNChain_weight lt (v :: body) v]
  set p := pCount (c.map Prod.snd); set q := qCount (c.map Prod.snd)
  have hpq : p + q = (v :: body).length := by
    simpa [p, q, List.length_map, hclen] using pCount_add_qCount (c.map Prod.snd)
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hq_gt : p < q := by
      by_contra hle; exact no_closedPNWalk_p_ge_q h c.length c rfl hcvalid (by omega) (by omega)
    have _hpn : (p : ℤ) ≤ (Fintype.card α : ℤ) := by omega
    have _hdiff : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) := by omega
    nlinarith

/-- Cycle deletion via pigeonhole: any valid walk ending at `y` can be shortened to length
`≤ Fintype.card α + 1` without decreasing its weight. -/
private theorem shorten_walk_nondecreasing [Fintype α] {lt : α → α → Prop} [DecidableRel lt]
    (h : IsSemiorder lt) :
    ∀ (L : ℕ) (vs : List α) (y : α),
      vs.length = L → isValidWalk lt vs → vs.getLast? = some y →
      ∃ vs', isValidWalk lt vs' ∧ vs'.getLast? = some y ∧
        vs'.length ≤ Fintype.card α + 1 ∧ walkWeight lt vs ≤ walkWeight lt vs' := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
      intro vs y hlen hval hlast
      by_cases hle : vs.length ≤ Fintype.card α + 1
      · exact ⟨vs, hval, hlast, hle, le_refl _⟩
      · have _hgt : Fintype.card α + 1 < vs.length := by omega
        let f : Fin (Fintype.card α + 1) → α := fun i => vs[i.val]'(by omega)
        rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp) with ⟨i₀, j₀, hne, heq₀⟩
        have hex_lt : ∃ i j : Fin (Fintype.card α + 1), i.val < j.val ∧ f i = f j :=
          (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
            (fun hlt => ⟨i₀, j₀, hlt, heq₀⟩) (fun hgt' => ⟨j₀, i₀, hgt', heq₀.symm⟩)
        rcases hex_lt with ⟨i, j, hij, hfij⟩
        let v := vs[i.val]'(by omega)
        have hvj : vs[j.val]'(by omega) = v := hfij.symm
        let pref := vs.take i.val
        let mid := (vs.drop (i.val + 1)).take (j.val - i.val - 1)
        let suff := vs.drop (j.val + 1)
        have hdecomp' : vs = (pref ++ v :: mid) ++ v :: suff := by
          have h1 := (List.take_append_drop i.val vs).symm
          have h2 : vs.drop i.val = v :: vs.drop (i.val + 1) := by
            rw [← List.cons_getElem_drop_succ (h := by omega)]
          have h3 := (List.take_append_drop (j.val - i.val - 1) (vs.drop (i.val + 1))).symm
          have h4 : (vs.drop (i.val + 1)).drop (j.val - i.val - 1) = vs.drop j.val := by
            rw [List.drop_drop]; congr 1; omega
          have h5 : vs.drop j.val = v :: suff := by
            rw [← List.cons_getElem_drop_succ (h := by omega), hvj]
          rw [h1, h2, h3, h4, h5]; simp [pref, mid, List.append_assoc]
        rw [hdecomp'] at hval hlast
        have hsplit1 := (isValidWalk_append_shared (pref ++ v :: mid) v suff).mp hval
        have hsplit2 := (isValidWalk_append_shared pref v (mid ++ [v])).mp
          (by simpa [List.append_assoc] using hsplit1.1)
        let vs' := pref ++ v :: suff
        have hval' : isValidWalk lt vs' :=
          (isValidWalk_append_shared pref v suff).mpr ⟨hsplit2.1, hsplit1.2⟩
        have hlast' : vs'.getLast? = some y := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast ⊢; exact hlast
        have hcyc_nonpos : walkWeight lt (v :: mid ++ [v]) ≤ 0 :=
          closedCycle_weight_nonpos h v mid hsplit2.2
            (by simp only [List.length_cons, mid, List.length_take, List.length_drop]; omega)
        have hweight_eq : walkWeight lt vs =
            walkWeight lt vs' + walkWeight lt (v :: mid ++ [v]) := by
          rw [hdecomp', walkWeight_append_shared (pref ++ v :: mid) v suff]
          have h1 : walkWeight lt ((pref ++ v :: mid) ++ [v]) =
              walkWeight lt (pref ++ [v]) + walkWeight lt (v :: mid ++ [v]) := by
            simpa [List.append_assoc] using walkWeight_append_shared pref v (mid ++ [v])
          rw [h1, walkWeight_append_shared pref v suff]; omega
        have hlen' : vs'.length < L := by
          have htot := congrArg List.length hdecomp'
          simp only [List.length_append, List.length_cons, vs'] at htot ⊢; omega
        rcases ih vs'.length hlen' vs' y rfl hval' hlast' with ⟨vs'', hv'', hl'', hle'', hw''⟩
        exact ⟨vs'', hv'', hl'', hle'', by omega⟩

private theorem le_fold_max_init (s : Finset α) (b : ℤ) (f : α → ℤ) : b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private theorem le_fold_max_mem (s : Finset α) (b : ℤ) (f : α → ℤ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (ih hxs) (le_max_right _ _)

private theorem fold_max_eq_or_exists (s : Finset α) (b : ℤ) (f : α → ℤ) :
    s.fold max b f = b ∨ ∃ x ∈ s, s.fold max b f = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases le_total (f a) (s.fold max b f) with hle | hle
      · rw [max_eq_right hle]
        exact ih.imp_right fun ⟨x, hx, hfx⟩ => ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
      · rw [max_eq_left hle]
        exact Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩

private def bfStep [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (dp : α → ℤ) (y x : α) : ℤ :=
  if ¬ lt y x then dp x + bfWeight lt x y else dp y

/-- Bellman–Ford dynamic programming table for maximum walk weight of length `≤ k`. -/
private def bfDP [Fintype α] (lt : α → α → Prop) [DecidableRel lt] : ℕ → α → ℤ
  | 0, _ => 0
  | k + 1, y => Finset.univ.fold max (bfDP lt k y) (bfStep lt (bfDP lt k) y)

private theorem bfDP_mono [Fintype α] (lt : α → α → Prop) [DecidableRel lt] (k : ℕ) (y : α) :
    bfDP lt k y ≤ bfDP lt (k + 1) y :=
  le_fold_max_init Finset.univ (bfDP lt k y) (bfStep lt (bfDP lt k) y)

private theorem bfDP_edge_le [Fintype α] (lt : α → α → Prop) [DecidableRel lt]
    (k : ℕ) {x y : α} (hxy : ¬ lt y x) :
    bfDP lt k x + bfWeight lt x y ≤ bfDP lt (k + 1) y := by
  have hle := le_fold_max_mem Finset.univ (bfDP lt k y) (bfStep lt (bfDP lt k) y)
    (Finset.mem_univ x)
  have hstep : bfStep lt (bfDP lt k) y x = bfDP lt k x + bfWeight lt x y := by
    unfold bfStep; split_ifs; rfl
  rwa [hstep] at hle

private theorem bfDP_attained [Fintype α] (lt : α → α → Prop) [DecidableRel lt] :
    ∀ (k : ℕ) (y : α),
      ∃ vs : List α, isValidWalk lt vs ∧ vs.getLast? = some y ∧
        vs.length ≤ k + 1 ∧ bfDP lt k y ≤ walkWeight lt vs := by
  intro k
  induction k with
  | zero => intro y; exact ⟨[y], trivial, rfl, le_refl 1, le_refl 0⟩
  | succ k ih =>
      intro y
      rcases fold_max_eq_or_exists Finset.univ (bfDP lt k y) (bfStep lt (bfDP lt k) y) with
        heq | ⟨x, _, hfx⟩
      · rcases ih y with ⟨vs, hval, hlast, hlen, hw⟩
        exact ⟨vs, hval, hlast, by omega, by simpa [bfDP, heq] using hw⟩
      · have hfx' : bfDP lt (k + 1) y = bfStep lt (bfDP lt k) y x := hfx
        unfold bfStep at hfx'
        split_ifs at hfx' with hxy
        · rcases ih y with ⟨vs, hval, hlast, hlen, hw⟩
          exact ⟨vs, hval, hlast, by omega, by omega⟩
        · rcases ih x with ⟨vs, hval, hlast, hlen, hw⟩
          refine ⟨vs ++ [y], (isValidWalk_append_singleton vs x y hlast).mpr ⟨hval, hxy⟩,
            by simp, by simp; omega, ?_⟩
          rw [walkWeight_append_singleton vs x y hlast]; omega

private theorem walkWeight_le_bfDP [Fintype α] (lt : α → α → Prop) [DecidableRel lt] :
    ∀ (k : ℕ) (vs : List α) (y : α),
      isValidWalk lt vs → vs.getLast? = some y → vs.length ≤ k + 1 →
      walkWeight lt vs ≤ bfDP lt k y := by
  intro k
  induction k with
  | zero =>
      intro vs y hval hlast hlen
      match vs with
      | [] => exact False.elim hval
      | [a] =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast; simp [walkWeight, bfDP]
      | _ :: _ :: _ => simp at hlen
  | succ k ih =>
      intro vs y hval hlast hlen
      match vs with
      | [] => exact False.elim hval
      | [a] =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
          have h0 : (0 : ℤ) ≤ bfDP lt k a := by
            simpa [walkWeight] using ih [a] a trivial rfl (by simp)
          exact le_trans (by simpa [walkWeight] using h0) (bfDP_mono lt k a)
      | a :: b :: rest =>
          have hne : (a :: b :: rest) ≠ [] := List.cons_ne_nil _ _
          have hdrop : (a :: b :: rest).dropLast ++ [y] = a :: b :: rest := by
            rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
            rw [← Option.some.inj hlast]; exact List.dropLast_append_getLast hne
          let init := (a :: b :: rest).dropLast
          have hinit_ne : init ≠ [] := by simp [init]
          let x := init.getLast hinit_ne
          have hinit_last : init.getLast? = some x := List.getLast?_eq_getLast_of_ne_nil hinit_ne
          have hval' : isValidWalk lt (init ++ [y]) := by rw [hdrop]; exact hval
          have hsplit := (isValidWalk_append_singleton init x y hinit_last).mp hval'
          have hih := ih init x hsplit.1 hinit_last
            (by simp only [init, List.length_dropLast, List.length_cons] at hlen ⊢; omega)
          have hedge := bfDP_edge_le lt k hsplit.2
          have hw_eq : walkWeight lt (a :: b :: rest) = walkWeight lt init + bfWeight lt x y := by
            rw [← hdrop]; exact walkWeight_append_singleton init x y hinit_last
          omega

end ScottSuppesProof

/-- **Luce–Scott–Suppes Representation Theorem**: a binary relation on a finite type is a
semiorder if and only if it admits a unit-threshold real utility representation. -/
theorem scottSuppes_finiteSemiorder_unitIntervalRep {α : Type u} [Finite α]
    (lt : α → α → Prop) :
    IsSemiorder lt ↔ ∃ u : α → ℝ, ∀ x y, lt x y ↔ u x + 1 < u y := by
  refine ⟨fun h => ?_, fun ⟨_, hu⟩ => IsUnitThresholdRep.isSemiorder hu⟩
  classical
  have : Fintype α := Fintype.ofFinite α
  let n : ℕ := Fintype.card α; let M : ℤ := (n : ℤ) + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < M)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hbf_stab : ∀ x y : α, ¬ lt y x → bfDP lt n x + bfWeight lt x y ≤ bfDP lt n y := by
    intro x y hxy
    have h1 := bfDP_edge_le lt n hxy
    rcases bfDP_attained lt (n + 1) y with ⟨vs, hval, hlast, _, hw⟩
    rcases shorten_walk_nondecreasing h vs.length vs y rfl hval hlast with
      ⟨vs', hval', hlast', hlen', hw'⟩
    have h2 := walkWeight_le_bfDP lt n vs' y hval' hlast' hlen'
    omega
  refine ⟨fun x => (bfDP lt n x : ℝ) / (M : ℝ), fun x y => ⟨fun hxy => ?_, fun hlt => ?_⟩⟩
  · have hstep := hbf_stab x y (h.asymm hxy)
    have hw : bfWeight lt x y = M + 1 := by simp [bfWeight, M, n, hxy]
    rw [hw] at hstep
    have hreal : (bfDP lt n x : ℝ) + (M : ℝ) + 1 ≤ (bfDP lt n y : ℝ) := by
      exact_mod_cast (by omega : bfDP lt n x + M + 1 ≤ bfDP lt n y)
    have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hMpos)
    have h1M : (0 : ℝ) < 1 / (M : ℝ) := div_pos zero_lt_one hMpos
    have hsplit : ((bfDP lt n x : ℝ) + (M : ℝ) + 1) / (M : ℝ) =
        (bfDP lt n x : ℝ) / (M : ℝ) + 1 + 1 / (M : ℝ) := by
      rw [add_div, add_div, div_self hMne]
    linarith
  · by_contra hxy
    have hstep := hbf_stab y x hxy
    have hw : -M ≤ bfWeight lt y x := by simp only [bfWeight, M, n]; split_ifs <;> omega
    have hreal : (bfDP lt n y : ℝ) ≤ (bfDP lt n x : ℝ) + (M : ℝ) := by
      exact_mod_cast (by omega : bfDP lt n y ≤ bfDP lt n x + M)
    have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hMpos)
    have hsplit : ((bfDP lt n x : ℝ) + (M : ℝ)) / (M : ℝ) =
        (bfDP lt n x : ℝ) / (M : ℝ) + 1 := by
      rw [add_div, div_self hMne]
    linarith

/-- Bundled-predicate phrasing of the finite Scott–Suppes representation theorem. -/
theorem scottSuppes_finiteSemiorder_iff_exists_unitThresholdRep {α : Type u} [Finite α]
    (lt : α → α → Prop) :
    IsSemiorder lt ↔ ∃ u : α → ℝ, IsUnitThresholdRep lt u :=
  scottSuppes_finiteSemiorder_unitIntervalRep lt

/-! ## Section 4: Non-Vacuity and Sharpness Witnesses -/

/-- Concrete strict weak order on `Fin 3` with tied pair `0 ~ 1 < 2`. -/
def strictWeakFin3Rel (x y : Fin 3) : Prop := x.val < 2 ∧ y.val = 2

theorem strictWeakFin3Rel_def :
    strictWeakFin3Rel = fun x y : Fin 3 => x.val < 2 ∧ y.val = 2 := by funext x y; rfl

@[simp, grind =]
theorem strictWeakFin3Rel_iff {x y : Fin 3} :
    strictWeakFin3Rel x y ↔ x.val < 2 ∧ y.val = 2 := Iff.rfl

theorem strictWeakFin3Rel_isStrictWeakOrder : IsStrictWeakOrder strictWeakFin3Rel := by
  refine ⟨fun x y hxy hyx => by simp only [strictWeakFin3Rel_iff] at hxy hyx; omega, ?_⟩
  intro x y z hxy hyz hxz
  simp only [strictWeakFin3Rel_iff] at hxy hyz hxz
  by_cases hy : y.val < 2
  · exact hyz ⟨hy, hxz.2⟩
  · exact hxy ⟨hxz.1, by omega⟩

theorem strictWeakFin3Rel_indiff_zero_one : strictWeakIndiff strictWeakFin3Rel 0 1 := by
  simp [strictWeakIndiff_iff, strictWeakFin3Rel_iff]

theorem strictWeakFin3Rel_lt_zero_two : strictWeakFin3Rel 0 2 := by
  simp [strictWeakFin3Rel_iff]

/-- In the induced linear order on the indifference quotient of `strictWeakFin3Rel`,
the tied elements `0` and `1` identify while lying strictly below `2`. -/
private theorem strictWeakFin3Rel_quotient_witness :
    let h := strictWeakFin3Rel_isStrictWeakOrder
    Quotient.mk (strictWeakSetoid h) (0 : Fin 3) = Quotient.mk (strictWeakSetoid h) 1 ∧
    (strictWeakIndiffQuotLinearOrder h).lt
      (Quotient.mk (strictWeakSetoid h) (0 : Fin 3))
      (Quotient.mk (strictWeakSetoid h) 2) :=
  ⟨(strictWeakOrder_indifferenceQuot_eq_iff _ 0 1).mpr strictWeakFin3Rel_indiff_zero_one,
   (strictWeakOrder_indifferenceQuot_lt_iff _ 0 2).mpr strictWeakFin3Rel_lt_zero_two⟩

/-- Concrete semiorder on `Fin 4` (`x + 2 ≤ y`) that is not a strict weak order. -/
def semiorderFin4Rel (x y : Fin 4) : Prop := x.val + 2 ≤ y.val

theorem semiorderFin4Rel_def :
    semiorderFin4Rel = fun x y : Fin 4 => x.val + 2 ≤ y.val := by funext x y; rfl

@[simp, grind =]
theorem semiorderFin4Rel_iff {x y : Fin 4} : semiorderFin4Rel x y ↔ x.val + 2 ≤ y.val := Iff.rfl

/-- Explicit unit-threshold utility witness for `semiorderFin4Rel`. -/
noncomputable def semiorderFin4Util (x : Fin 4) : ℝ := (2 * (x.val : ℝ)) / 3

theorem semiorderFin4Util_def :
    semiorderFin4Util = fun x : Fin 4 => (2 * (x.val : ℝ)) / 3 := by funext x; rfl

@[simp]
theorem semiorderFin4Util_apply (x : Fin 4) :
    semiorderFin4Util x = (2 * (x.val : ℝ)) / 3 := by dsimp [semiorderFin4Util]

theorem semiorderFin4Rel_unitThresholdRep :
    IsUnitThresholdRep semiorderFin4Rel semiorderFin4Util := by
  intro x y; simp only [semiorderFin4Rel_iff, semiorderFin4Util_apply]
  fin_cases x <;> fin_cases y <;> norm_num

theorem semiorderFin4Rel_isSemiorder : IsSemiorder semiorderFin4Rel :=
  semiorderFin4Rel_unitThresholdRep.isSemiorder

/-- Strict inclusion: `semiorderFin4Rel` is a semiorder that fails negative transitivity. -/
theorem semiorderFin4Rel_not_isStrictWeakOrder : ¬ IsStrictWeakOrder semiorderFin4Rel := fun h =>
  h.neg_trans (x := (0 : Fin 4)) (y := 1) (z := 2)
    (by simp [semiorderFin4Rel_iff]) (by simp [semiorderFin4Rel_iff])
    (by simp [semiorderFin4Rel_iff])

/-- The canonical weak-order trace of `semiorderFin4Rel` recovers the strict linear order `<`. -/
theorem semiorderFin4Rel_weakTrace_iff (x y : Fin 4) :
    semiorderWeakTrace semiorderFin4Rel x y ↔ x.val < y.val := by
  fin_cases x <;> fin_cases y <;> simp only [semiorderWeakTrace_iff, semiorderFin4Rel_iff]
  all_goals
    constructor
    · intro h
      rcases h with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz2⟩ <;> fin_cases z <;> simp_all
    · intro h
      first
      | exact Or.inl ⟨2, by decide, by decide⟩
      | exact Or.inl ⟨3, by decide, by decide⟩
      | exact Or.inr ⟨1, by decide, by decide⟩
      | omega

/-- The `(3 + 1)` poset on `Fin 4` (chain `0 < 1 < 2` together with an isolated element `3`):
it is `(2 + 2)`-free (an interval order) yet fails `(3 + 1)`-freeness. -/
def threePlusOneFin4Rel (x y : Fin 4) : Prop := x.val < y.val ∧ y.val < 3

theorem threePlusOneFin4Rel_def :
    threePlusOneFin4Rel = fun x y : Fin 4 => x.val < y.val ∧ y.val < 3 := by funext x y; rfl

@[simp, grind =]
theorem threePlusOneFin4Rel_iff {x y : Fin 4} :
    threePlusOneFin4Rel x y ↔ x.val < y.val ∧ y.val < 3 := Iff.rfl

theorem threePlusOneFin4Rel_irrefl (x : Fin 4) : ¬ threePlusOneFin4Rel x x := by
  simp [threePlusOneFin4Rel_iff]

theorem threePlusOneFin4Rel_twoPlusTwo_free (x y z w : Fin 4)
    (hxy : threePlusOneFin4Rel x y) (hzw : threePlusOneFin4Rel z w) :
    threePlusOneFin4Rel x w ∨ threePlusOneFin4Rel z y := by
  simp only [threePlusOneFin4Rel_iff] at hxy hzw ⊢; omega

theorem threePlusOneFin4Rel_not_threePlusOne_free :
    ¬ ∀ x y z w : Fin 4,
      threePlusOneFin4Rel x y → threePlusOneFin4Rel y z →
      threePlusOneFin4Rel x w ∨ threePlusOneFin4Rel w z := by
  intro h
  rcases h 0 1 2 3 (by simp [threePlusOneFin4Rel_iff]) (by simp [threePlusOneFin4Rel_iff]) with
    h03 | h32
  · simp [threePlusOneFin4Rel_iff] at h03
  · simp [threePlusOneFin4Rel_iff] at h32

theorem threePlusOneFin4Rel_not_isSemiorder : ¬ IsSemiorder threePlusOneFin4Rel :=
  fun h => threePlusOneFin4Rel_not_threePlusOne_free h.2.2

theorem threePlusOneFin4Rel_no_unitThresholdRep :
    ¬ ∃ u : Fin 4 → ℝ, IsUnitThresholdRep threePlusOneFin4Rel u :=
  fun ⟨_, hu⟩ => threePlusOneFin4Rel_not_isSemiorder hu.isSemiorder

end PaperLib.Order.SemiorderFerrersCompare
