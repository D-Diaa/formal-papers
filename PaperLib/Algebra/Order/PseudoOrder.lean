module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Constructive Apartness, Heyting Pseudo-Orders, and Shift-Left Specifications

This module develops the constructive order-theoretic and algebraic hierarchy built on apartness
relations, Heyting strong setoids, pseudo-orders, pseudo-ring and pseudo-semiring orders, and
bi-inductive shift-left specifications (Heyting, Troelstra--van Dalen, and Krebbers--Spitters).

## Main declarations

- `ConstructiveOrder.Apartness`, `ConstructiveOrder.StrongSetoid`,
  `ConstructiveOrder.TrivialApartness`, `ConstructiveOrder.StrongSetoid.ofDecidableEq`,
  `ConstructiveOrder.StrongExtensional`, `ConstructiveOrder.StrongExtensional.congr`,
  `ConstructiveOrder.StrongExtensional₂`.
- `ConstructiveOrder.PseudoOrder`, `ConstructiveOrder.PseudoOrder.lt_irrefl`,
  `ConstructiveOrder.PseudoOrder.lt_trans`,
  `ConstructiveOrder.PseudoOrder.trichotomous_of_trivialApartness`,
  `ConstructiveOrder.PseudoOrder.ofLinearOrder`.
- `ConstructiveOrder.PseudoRingOrder`, `ConstructiveOrder.PseudoSemiRingOrder`,
  `ConstructiveOrder.FullPseudoSemiRingOrder`,
  `ConstructiveOrder.PseudoRingOrder.toPseudoSemiRingOrder`,
  `ConstructiveOrder.FullPseudoSemiRingOrder.add_le_add`,
  `ConstructiveOrder.FullPseudoSemiRingOrder.zero_lt_two`,
  `ConstructiveOrder.FullPseudoSemiRingOrder.one_lt_two`,
  `ConstructiveOrder.FullPseudoSemiRingOrder.mul_nonneg`,
  `ConstructiveOrder.FullPseudoSemiRingOrder.mul_self_nonneg`.
- `ConstructiveOrder.ShiftL`, `ConstructiveOrder.ShiftLSpec`, `ConstructiveOrder.Biinduction`,
  `ConstructiveOrder.instBiinductionNat`, `ConstructiveOrder.instBiinductionInt`,
  `ConstructiveOrder.shiftl_add_left`, `ConstructiveOrder.shiftl_injective`.
-/

public section

universe u v w

namespace ConstructiveOrder

/-! ### Constructive Apartness and Strong Setoids -/

/-- Typeclass carrying a constructive apartness relation `apart : α → α → Prop`. -/
class Apartness (α : Type u) where
  /-- Constructive apartness witness between two elements of `α`. -/
  apart : α → α → Prop

/-- A Heyting strong setoid equips an apartness relation with irreflexivity, symmetry,
cotransitivity, and tightness (negated apartness characterizes equality). -/
class StrongSetoid (α : Type u) [Apartness α] : Prop where
  /-- No element is apart from itself. -/
  apart_irrefl : ∀ x : α, ¬ Apartness.apart x x
  /-- Apartness is symmetric. -/
  apart_symm : ∀ {x y : α}, Apartness.apart x y → Apartness.apart y x
  /-- Cotransitivity: if `x` and `y` are apart, then any `z` is apart from `x` or from `y`. -/
  apart_cotrans : ∀ {x y : α}, Apartness.apart x y →
    ∀ z : α, Apartness.apart x z ∨ Apartness.apart z y
  /-- Tightness: `x` and `y` fail to be apart if and only if `x = y`. -/
  tight_apart : ∀ x y : α, ¬ Apartness.apart x y ↔ x = y

attribute [simp] StrongSetoid.apart_irrefl

/-- Predicate class asserting that an apartness relation coincides with logical inequality `≠`. -/
class TrivialApartness (α : Type u) [Apartness α] : Prop where
  /-- Apartness is equivalent to `≠`. -/
  trivial_apart : ∀ x y : α, Apartness.apart x y ↔ x ≠ y

section StrongSetoidLemmas

variable {α : Type u} [Apartness α] [StrongSetoid α]

/-- Apart elements in a strong setoid are distinct. -/
theorem StrongSetoid.ne_of_apart {x y : α} (h : Apartness.apart x y) : x ≠ y :=
  fun hxy ↦ StrongSetoid.apart_irrefl x (hxy ▸ h)

/-- Symmetry equivalence for apartness in a strong setoid. -/
theorem StrongSetoid.apart_symm_iff (x y : α) : Apartness.apart x y ↔ Apartness.apart y x :=
  ⟨StrongSetoid.apart_symm, StrongSetoid.apart_symm⟩

/-- Equal elements in a strong setoid are not apart. -/
theorem StrongSetoid.not_apart_of_eq {x y : α} (h : x = y) : ¬ Apartness.apart x y :=
  (StrongSetoid.tight_apart x y).mpr h

end StrongSetoidLemmas

/-- Any type with trivial apartness forms a strong setoid. -/
theorem StrongSetoid.ofDecidableEq {α : Type u} [Apartness α] [TrivialApartness α] :
    StrongSetoid α where
  apart_irrefl x hx := (TrivialApartness.trivial_apart x x).mp hx rfl
  apart_symm {x y} hxy :=
    (TrivialApartness.trivial_apart y x).mpr ((TrivialApartness.trivial_apart x y).mp hxy).symm
  apart_cotrans {x y} hxy z := by
    classical
    by_cases hxz : x = z
    · right
      exact (TrivialApartness.trivial_apart z y).mpr fun hzy ↦
        (TrivialApartness.trivial_apart x y).mp hxy (hxz.trans hzy)
    · left
      exact (TrivialApartness.trivial_apart x z).mpr hxz
  tight_apart x y := by rw [TrivialApartness.trivial_apart, not_ne_iff]

/-- A map `f : α → β` between types with apartness is strongly extensional if apartness of
outputs reflects to apartness of inputs. -/
def StrongExtensional {α : Type u} {β : Type v} [Apartness α] [Apartness β] (f : α → β) : Prop :=
  ∀ x y : α, Apartness.apart (f x) (f y) → Apartness.apart x y

/-- Unfolded definition of `StrongExtensional`. -/
theorem strongExtensional_def {α : Type u} {β : Type v} [Apartness α] [Apartness β] (f : α → β) :
    StrongExtensional f ↔ ∀ x y : α, Apartness.apart (f x) (f y) → Apartness.apart x y :=
  Iff.rfl

/-- Every strongly extensional map between strong setoids respects equality. -/
theorem StrongExtensional.congr {α : Type u} {β : Type v} [Apartness α] [Apartness β]
    [StrongSetoid α] [StrongSetoid β] {f : α → β} (hf : StrongExtensional f) {x y : α}
    (hxy : x = y) : f x = f y :=
  (StrongSetoid.tight_apart (f x) (f y)).mp fun h ↦
    (StrongSetoid.tight_apart x y).mpr hxy (hf x y h)

/-- The identity map is strongly extensional. -/
theorem StrongExtensional.id (α : Type u) [Apartness α] : StrongExtensional (id : α → α) :=
  fun _ _ h ↦ h

/-- Composition of strongly extensional maps is strongly extensional. -/
theorem StrongExtensional.comp {α : Type u} {β : Type v} {γ : Type w} [Apartness α]
    [Apartness β] [Apartness γ] {g : β → γ} {f : α → β} (hg : StrongExtensional g)
    (hf : StrongExtensional f) : StrongExtensional (g ∘ f) :=
  fun x y h ↦ hf x y (hg (f x) (f y) h)

/-- A binary operation `f : α → β → γ` is binary strongly extensional if apartness of outputs
reflects to apartness in at least one coordinate. -/
def StrongExtensional₂ {α : Type u} {β : Type v} {γ : Type w} [Apartness α] [Apartness β]
    [Apartness γ] (f : α → β → γ) : Prop :=
  ∀ (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β),
    Apartness.apart (f x₁ y₁) (f x₂ y₂) → Apartness.apart x₁ x₂ ∨ Apartness.apart y₁ y₂

/-- Unfolded definition of `StrongExtensional₂`. -/
theorem strongExtensional₂_def {α : Type u} {β : Type v} {γ : Type w} [Apartness α]
    [Apartness β] [Apartness γ] (f : α → β → γ) :
    StrongExtensional₂ f ↔
      ∀ (x₁ : α) (y₁ : β) (x₂ : α) (y₂ : β),
        Apartness.apart (f x₁ y₁) (f x₂ y₂) → Apartness.apart x₁ x₂ ∨ Apartness.apart y₁ y₂ :=
  Iff.rfl

/-- Fixing the second argument of a binary strongly extensional map yields a unary strongly
extensional map. -/
theorem StrongExtensional₂.left {α : Type u} {β : Type v} {γ : Type w} [Apartness α]
    [Apartness β] [Apartness γ] [StrongSetoid β] {f : α → β → γ} (hf : StrongExtensional₂ f)
    (y : β) : StrongExtensional (fun x : α ↦ f x y) := fun x₁ x₂ h ↦
  (hf x₁ y x₂ y h).elim (fun hx ↦ hx) (fun hy ↦ False.elim (StrongSetoid.apart_irrefl y hy))

/-- Fixing the first argument of a binary strongly extensional map yields a unary strongly
extensional map. -/
theorem StrongExtensional₂.right {α : Type u} {β : Type v} {γ : Type w} [Apartness α]
    [Apartness β] [Apartness γ] [StrongSetoid α] {f : α → β → γ} (hf : StrongExtensional₂ f)
    (x : α) : StrongExtensional (fun y : β ↦ f x y) := fun y₁ y₂ h ↦
  (hf x y₁ x y₂ h).elim (fun hx ↦ False.elim (StrongSetoid.apart_irrefl x hx)) (fun hy ↦ hy)

/-- A binary strongly extensional map between strong setoids respects equality in both
arguments. -/
theorem StrongExtensional₂.congr {α : Type u} {β : Type v} {γ : Type w} [Apartness α]
    [Apartness β] [Apartness γ] [StrongSetoid α] [StrongSetoid β] [StrongSetoid γ]
    {f : α → β → γ} (hf : StrongExtensional₂ f) {x₁ x₂ : α} {y₁ y₂ : β} (hx : x₁ = x₂)
    (hy : y₁ = y₂) : f x₁ y₁ = f x₂ y₂ :=
  (StrongSetoid.tight_apart (f x₁ y₁) (f x₂ y₂)).mp fun h ↦
    (hf x₁ y₁ x₂ y₂ h).elim
      (fun hxa ↦ (StrongSetoid.tight_apart x₁ x₂).mpr hx hxa)
      (fun hya ↦ (StrongSetoid.tight_apart y₁ y₂).mpr hy hya)

/-! ### Heyting Pseudo-Orders -/

/-- A Heyting pseudo-order equips a strong setoid with an asymmetric, cotransitive strict order
`<` whose symmetric closure recovers the apartness relation. -/
class PseudoOrder (α : Type u) [Apartness α] [LT α] : Prop extends StrongSetoid α where
  /-- Strict inequality is asymmetric. -/
  lt_asymm : ∀ {x y : α}, x < y → ¬ y < x
  /-- Cotransitivity: if `x < y`, then every `z` satisfies `x < z` or `z < y`. -/
  lt_cotrans : ∀ {x y : α}, x < y → ∀ z : α, x < z ∨ z < y
  /-- Apartness decomposes into strict inequality in one of the two directions. -/
  apart_iff_lt_or_gt : ∀ x y : α, Apartness.apart x y ↔ x < y ∨ y < x

section PseudoOrderLemmas

variable {α : Type u} [Apartness α] [LT α] [PseudoOrder α]

/-- Strict inequality in a pseudo-order is irreflexive. -/
@[scoped simp]
theorem PseudoOrder.lt_irrefl (x : α) : ¬ x < x := fun h ↦ PseudoOrder.lt_asymm h h

/-- Strict inequality in a pseudo-order is transitive. -/
theorem PseudoOrder.lt_trans {x y z : α} (hxy : x < y) (hyz : y < z) : x < z :=
  (PseudoOrder.lt_cotrans hxy z).elim (fun hxz ↦ hxz)
    (fun hzy ↦ False.elim (PseudoOrder.lt_asymm hyz hzy))

/-- `x < y` implies `Apartness.apart x y`. -/
theorem PseudoOrder.apart_of_lt {x y : α} (h : x < y) : Apartness.apart x y :=
  (PseudoOrder.apart_iff_lt_or_gt x y).mpr (Or.inl h)

/-- `y < x` implies `Apartness.apart x y`. -/
theorem PseudoOrder.apart_of_gt {x y : α} (h : y < x) : Apartness.apart x y :=
  (PseudoOrder.apart_iff_lt_or_gt x y).mpr (Or.inr h)

/-- `x < y` implies `x ≠ y` in a pseudo-order. -/
theorem PseudoOrder.ne_of_lt {x y : α} (h : x < y) : x ≠ y :=
  StrongSetoid.ne_of_apart (PseudoOrder.apart_of_lt h)

/-- Apart elements in a pseudo-order are strictly ordered in one direction. -/
theorem PseudoOrder.lt_or_gt_of_apart {x y : α} (h : Apartness.apart x y) : x < y ∨ y < x :=
  (PseudoOrder.apart_iff_lt_or_gt x y).mp h

/-- Under trivial apartness, a pseudo-order satisfies trichotomy. -/
theorem PseudoOrder.trichotomous_of_trivialApartness [TrivialApartness α] (x y : α) :
    x < y ∨ x = y ∨ y < x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · rcases PseudoOrder.lt_or_gt_of_apart ((TrivialApartness.trivial_apart x y).mpr hxy) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

end PseudoOrderLemmas

/-- Any classical linear order with trivial apartness induces a `PseudoOrder`. -/
theorem PseudoOrder.ofLinearOrder {α : Type u} [LinearOrder α] [Apartness α]
    [TrivialApartness α] : PseudoOrder α where
  apart_irrefl x hx := (TrivialApartness.trivial_apart x x).mp hx rfl
  apart_symm {x y} hxy :=
    (TrivialApartness.trivial_apart y x).mpr ((TrivialApartness.trivial_apart x y).mp hxy).symm
  apart_cotrans {x y} hxy z := by
    by_cases hxz : x = z
    · right
      exact (TrivialApartness.trivial_apart z y).mpr fun hzy ↦
        (TrivialApartness.trivial_apart x y).mp hxy (hxz.trans hzy)
    · left
      exact (TrivialApartness.trivial_apart x z).mpr hxz
  tight_apart x y := by rw [TrivialApartness.trivial_apart, not_ne_iff]
  lt_asymm := _root_.lt_asymm
  lt_cotrans {x y} hxy z := by
    rcases lt_trichotomy x z with hxz | rfl | hzx
    · exact Or.inl hxz
    · exact Or.inr hxy
    · exact Or.inr (hzx.trans hxy)
  apart_iff_lt_or_gt x y := by rw [TrivialApartness.trivial_apart, ne_iff_lt_or_gt]

/-! ### Pseudo-Ring and Pseudo-Semiring Orders -/

/-- A constructive pseudo-ring order on a ring `α`: a pseudo-order with strictly monotone left
additive translations, positive products of positive elements, and binary strongly extensional
multiplication. -/
class PseudoRingOrder (α : Type u) [Ring α] [Apartness α] [LT α] : Prop
    extends PseudoOrder α where
  /-- Left addition preserves strict inequality. -/
  add_lt_add_left : ∀ {x y : α}, x < y → ∀ z : α, z + x < z + y
  /-- The product of two strictly positive elements is strictly positive. -/
  mul_pos : ∀ {x y : α}, 0 < x → 0 < y → 0 < x * y
  /-- Multiplication is binary strongly extensional. -/
  mul_strongExtensional : StrongExtensional₂ (fun x y : α ↦ x * y)

/-- A constructive pseudo-semiring order on a semiring `α`: a pseudo-order equipped with partial
subtraction for `¬ y < x`, strictly order-embedding left additive translations, positive products
of positive elements, and binary strongly extensional multiplication. -/
class PseudoSemiRingOrder (α : Type u) [Semiring α] [Apartness α] [LT α] : Prop
    extends PseudoOrder α where
  /-- Partial subtraction: whenever `¬ y < x`, `y` decomposes as `x + z` for some `z`. -/
  exists_add_of_not_lt : ∀ {x y : α}, ¬ y < x → ∃ z : α, y = x + z
  /-- Left additive translation is a strict order embedding. -/
  add_lt_add_left_iff : ∀ (z x y : α), z + x < z + y ↔ x < y
  /-- The product of two strictly positive elements is strictly positive. -/
  mul_pos : ∀ {x y : α}, 0 < x → 0 < y → 0 < x * y
  /-- Multiplication is binary strongly extensional. -/
  mul_strongExtensional : StrongExtensional₂ (fun x y : α ↦ x * y)

/-- A full pseudo-semiring order extends `PseudoSemiRingOrder` with a non-strict order `≤`
characterized constructively as the negation of strict inequality `x ≤ y ↔ ¬ y < x`. -/
class FullPseudoSemiRingOrder (α : Type u) [Semiring α] [Apartness α] [LE α] [LT α] : Prop
    extends PseudoSemiRingOrder α where
  /-- Constructive characterization of non-strict inequality via negated strict inequality. -/
  le_iff_not_gt : ∀ x y : α, x ≤ y ↔ ¬ y < x

/-- Every `PseudoRingOrder` over a `Ring` induces a `PseudoSemiRingOrder`, taking `z = y - x`
for partial subtraction and translation by `-z` to reflect `z + x < z + y`. -/
theorem PseudoRingOrder.toPseudoSemiRingOrder {α : Type u} [Ring α] [Apartness α] [LT α]
    [PseudoRingOrder α] : PseudoSemiRingOrder α where
  toPseudoOrder := PseudoRingOrder.toPseudoOrder
  exists_add_of_not_lt {x y} _ := ⟨y - x, (add_sub_cancel x y).symm⟩
  add_lt_add_left_iff z x y :=
    ⟨fun h ↦ by simpa using PseudoRingOrder.add_lt_add_left h (-z),
      fun h ↦ PseudoRingOrder.add_lt_add_left h z⟩
  mul_pos := PseudoRingOrder.mul_pos
  mul_strongExtensional := PseudoRingOrder.mul_strongExtensional

section PseudoRingOrderLemmas

variable {α : Type u} [Ring α] [Apartness α] [LT α] [PseudoRingOrder α]

/-- Additive negation reverses strict inequalities in a `PseudoRingOrder`. -/
theorem PseudoRingOrder.neg_lt_neg {x y : α} (h : x < y) : -y < -x := by
  have h1 := PseudoRingOrder.add_lt_add_left h (-x)
  rw [neg_add_cancel] at h1
  simpa [add_assoc] using PseudoRingOrder.add_lt_add_left h1 (-y)

/-- Equivalence `-y < -x ↔ x < y` in a `PseudoRingOrder`. -/
theorem PseudoRingOrder.neg_lt_neg_iff (x y : α) : -y < -x ↔ x < y :=
  ⟨fun h ↦ by simpa using PseudoRingOrder.neg_lt_neg h, PseudoRingOrder.neg_lt_neg⟩

/-- Positivity of `y - x` characterizes `x < y` in a `PseudoRingOrder`. -/
theorem PseudoRingOrder.sub_pos_iff (x y : α) : 0 < y - x ↔ x < y := by
  have h := (PseudoRingOrder.toPseudoSemiRingOrder (α := α)).add_lt_add_left_iff (-x) x y
  simpa [sub_eq_add_neg, add_comm] using h

end PseudoRingOrderLemmas

section PseudoSemiRingOrderLemmas

variable {α : Type u} [Semiring α] [Apartness α] [LT α] [PseudoSemiRingOrder α]

/-- Left addition preserves strict inequality in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_lt_add_left {x y : α} (h : x < y) (z : α) : z + x < z + y :=
  (PseudoSemiRingOrder.add_lt_add_left_iff z x y).mpr h

/-- Left addition reflects strict inequality in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.lt_of_add_lt_add_left {z x y : α} (h : z + x < z + y) : x < y :=
  (PseudoSemiRingOrder.add_lt_add_left_iff z x y).mp h

/-- Right addition preserves strict inequality in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_lt_add_right {x y : α} (h : x < y) (z : α) : x + z < y + z := by
  simpa only [add_comm] using PseudoSemiRingOrder.add_lt_add_left h z

/-- Right additive translation is a strict order embedding in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_lt_add_right_iff (x y z : α) : x + z < y + z ↔ x < y := by
  simpa only [add_comm] using PseudoSemiRingOrder.add_lt_add_left_iff z x y

/-- Strict inequality is compatible with addition in both arguments in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_lt_add {x₁ y₁ x₂ y₂ : α} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    x₁ + x₂ < y₁ + y₂ :=
  PseudoOrder.lt_trans (PseudoSemiRingOrder.add_lt_add_right h₁ x₂)
    (PseudoSemiRingOrder.add_lt_add_left h₂ y₁)

/-- Left addition by a fixed element is strongly extensional in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_strongExtensional_left (z : α) :
    StrongExtensional (fun x : α ↦ z + x) := fun _ _ h ↦
  (PseudoOrder.lt_or_gt_of_apart h).elim
    (fun hlt ↦ PseudoOrder.apart_of_lt (PseudoSemiRingOrder.lt_of_add_lt_add_left hlt))
    (fun hgt ↦ PseudoOrder.apart_of_gt (PseudoSemiRingOrder.lt_of_add_lt_add_left hgt))

/-- Addition is binary strongly extensional in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.add_strongExtensional : StrongExtensional₂ (fun x y : α ↦ x + y) := by
  intro x₁ y₁ x₂ y₂ h
  dsimp only at h
  rcases StrongSetoid.apart_cotrans h (x₂ + y₁) with h₁ | h₂
  · left
    apply PseudoSemiRingOrder.add_strongExtensional_left y₁
    simpa only [add_comm] using h₁
  · right
    exact PseudoSemiRingOrder.add_strongExtensional_left x₂ y₁ y₂ h₂

/-- Right multiplication by a fixed element is strongly extensional in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.mul_strongExtensional_left (y : α) :
    StrongExtensional (fun x : α ↦ x * y) :=
  PseudoSemiRingOrder.mul_strongExtensional.left y

/-- Left multiplication by a fixed element is strongly extensional in a `PseudoSemiRingOrder`. -/
theorem PseudoSemiRingOrder.mul_strongExtensional_right (x : α) :
    StrongExtensional (fun y : α ↦ x * y) :=
  PseudoSemiRingOrder.mul_strongExtensional.right x

end PseudoSemiRingOrderLemmas

section FullPseudoSemiRingOrderLemmas

variable {α : Type u} [Semiring α] [Apartness α] [LE α] [LT α] [FullPseudoSemiRingOrder α]

/-- Non-strict inequality is reflexive in a `FullPseudoSemiRingOrder`. -/
@[scoped simp]
theorem FullPseudoSemiRingOrder.le_refl (x : α) : x ≤ x :=
  (FullPseudoSemiRingOrder.le_iff_not_gt x x).mpr (PseudoOrder.lt_irrefl x)

/-- Non-strict inequality is transitive in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.le_trans {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt] at hxy hyz ⊢
  intro hzx
  exact (PseudoOrder.lt_cotrans hzx y).elim hyz hxy

/-- Non-strict inequality is antisymmetric in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.le_antisymm {x y : α} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  (StrongSetoid.tight_apart x y).mp fun h ↦
    (PseudoOrder.lt_or_gt_of_apart h).elim
      ((FullPseudoSemiRingOrder.le_iff_not_gt y x).mp hyx)
      ((FullPseudoSemiRingOrder.le_iff_not_gt x y).mp hxy)

/-- Strict inequality decomposes constructively as `x ≤ y ∧ Apartness.apart x y`. -/
theorem FullPseudoSemiRingOrder.lt_iff_le_and_apart (x y : α) :
    x < y ↔ x ≤ y ∧ Apartness.apart x y := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt, PseudoOrder.apart_iff_lt_or_gt]
  exact ⟨fun h ↦ ⟨PseudoOrder.lt_asymm h, Or.inl h⟩,
    fun ⟨hnlt, h⟩ ↦ h.elim (fun hlt ↦ hlt) (fun hgt ↦ False.elim (hnlt hgt))⟩

/-- Strict inequality implies non-strict inequality in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.le_of_lt {x y : α} (h : x < y) : x ≤ y :=
  ((FullPseudoSemiRingOrder.lt_iff_le_and_apart x y).mp h).1

/-- Mixed transitivity `x < y → y ≤ z → x < z` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.lt_of_lt_of_le {x y z : α} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  (PseudoOrder.lt_cotrans hxy z).elim (fun hxz ↦ hxz)
    (fun hzy ↦ False.elim ((FullPseudoSemiRingOrder.le_iff_not_gt y z).mp hyz hzy))

/-- Mixed transitivity `x ≤ y → y < z → x < z` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.lt_of_le_of_lt {x y z : α} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  (PseudoOrder.lt_cotrans hyz x).elim
    (fun hyx ↦ False.elim ((FullPseudoSemiRingOrder.le_iff_not_gt x y).mp hxy hyx))
    (fun hxz ↦ hxz)

/-- Left addition preserves `≤` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.add_le_add_left {x y : α} (h : x ≤ y) (z : α) : z + x ≤ z + y := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt, PseudoSemiRingOrder.add_lt_add_left_iff]
  exact (FullPseudoSemiRingOrder.le_iff_not_gt x y).mp h

/-- Right addition preserves `≤` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.add_le_add_right {x y : α} (h : x ≤ y) (z : α) : x + z ≤ y + z := by
  simpa only [add_comm] using FullPseudoSemiRingOrder.add_le_add_left h z

/-- Non-strict inequality is compatible with addition in both arguments. -/
theorem FullPseudoSemiRingOrder.add_le_add {x₁ y₁ x₂ y₂ : α} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) :
    x₁ + x₂ ≤ y₁ + y₂ :=
  FullPseudoSemiRingOrder.le_trans (FullPseudoSemiRingOrder.add_le_add_right h₁ x₂)
    (FullPseudoSemiRingOrder.add_le_add_left h₂ y₁)

/-- When `(0 : α) < 1`, we have `(0 : α) < 2` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.zero_lt_two (h1 : (0 : α) < 1) : (0 : α) < 2 := by
  simpa [one_add_one_eq_two] using PseudoSemiRingOrder.add_lt_add h1 h1

/-- When `(0 : α) < 1`, we have `(1 : α) < 2` in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.one_lt_two (h1 : (0 : α) < 1) : (1 : α) < 2 := by
  simpa [one_add_one_eq_two] using PseudoSemiRingOrder.add_lt_add_left h1 (1 : α)

/-- Products of non-negative elements are non-negative in a `FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.mul_nonneg {x y : α} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt] at hx hy ⊢
  intro hxy
  have hap0 : Apartness.apart (x * y) (0 * 0) := by
    rw [zero_mul]
    exact PseudoOrder.apart_of_lt hxy
  rcases PseudoSemiRingOrder.mul_strongExtensional x y 0 0 hap0 with hx0 | hy0
  · have hx_pos : 0 < x := (PseudoOrder.lt_or_gt_of_apart hx0).elim (fun h ↦ False.elim (hx h)) id
    have hap_y : Apartness.apart (x * y) (x * 0) := by
      rw [mul_zero]
      exact PseudoOrder.apart_of_lt hxy
    have hy_pos : 0 < y :=
      (PseudoOrder.lt_or_gt_of_apart
        (PseudoSemiRingOrder.mul_strongExtensional_right x y 0 hap_y)).elim
        (fun h ↦ False.elim (hy h)) id
    exact PseudoOrder.lt_asymm hxy (PseudoSemiRingOrder.mul_pos hx_pos hy_pos)
  · have hy_pos : 0 < y := (PseudoOrder.lt_or_gt_of_apart hy0).elim (fun h ↦ False.elim (hy h)) id
    have hap_x : Apartness.apart (x * y) (0 * y) := by
      rw [zero_mul]
      exact PseudoOrder.apart_of_lt hxy
    have hx_pos : 0 < x :=
      (PseudoOrder.lt_or_gt_of_apart
        (PseudoSemiRingOrder.mul_strongExtensional_left y x 0 hap_x)).elim
        (fun h ↦ False.elim (hx h)) id
    exact PseudoOrder.lt_asymm hxy (PseudoSemiRingOrder.mul_pos hx_pos hy_pos)

/-- Every element `x` in a `FullPseudoSemiRingOrder` has non-negative square `0 ≤ x * x`, proved
unconditionally and constructively without decidable comparison with `0` by deriving `x ⪥ 0` from
`x * x < 0` via `mul_strongExtensional` and using partial subtraction when `x < 0`. -/
theorem FullPseudoSemiRingOrder.mul_self_nonneg (x : α) : 0 ≤ x * x := by
  rw [FullPseudoSemiRingOrder.le_iff_not_gt]
  intro hxx
  have hap0 : Apartness.apart (x * x) (0 * 0) := by
    rw [zero_mul]
    exact PseudoOrder.apart_of_lt hxx
  have hx0 : Apartness.apart x 0 :=
    (PseudoSemiRingOrder.mul_strongExtensional x x 0 0 hap0).elim id id
  rcases PseudoOrder.lt_or_gt_of_apart hx0 with hx_neg | hx_pos
  · have hnot : ¬ (0 : α) < x := PseudoOrder.lt_asymm hx_neg
    rcases PseudoSemiRingOrder.exists_add_of_not_lt hnot with ⟨z, hz⟩
    have hz_nonneg : 0 ≤ z := by
      rw [FullPseudoSemiRingOrder.le_iff_not_gt]
      intro hz_neg
      have hlt : x + z < x + 0 := PseudoSemiRingOrder.add_lt_add_left hz_neg x
      rw [← hz, add_zero] at hlt
      exact hnot hlt
    have hsq : x * x = z * z := by
      calc
        x * x = x * x + 0 * z := by rw [zero_mul, add_zero]
        _ = x * x + (x + z) * z := by rw [← hz]
        _ = x * (x + z) + z * z := by rw [add_mul, mul_add, add_assoc]
        _ = z * z := by rw [← hz, mul_zero, zero_add]
    rw [hsq] at hxx
    exact (FullPseudoSemiRingOrder.le_iff_not_gt 0 (z * z)).mp
      (FullPseudoSemiRingOrder.mul_nonneg hz_nonneg hz_nonneg) hxx
  · have hx_nonneg : 0 ≤ x := FullPseudoSemiRingOrder.le_of_lt hx_pos
    exact (FullPseudoSemiRingOrder.le_iff_not_gt 0 (x * x)).mp
      (FullPseudoSemiRingOrder.mul_nonneg hx_nonneg hx_nonneg) hxx

end FullPseudoSemiRingOrderLemmas

/-- Any linearly ordered strict ring with trivial apartness forms a `PseudoRingOrder`. -/
theorem PseudoRingOrder.ofLinearOrderedRing {α : Type u} [Ring α] [LinearOrder α]
    [IsStrictOrderedRing α] [Apartness α] [TrivialApartness α] : PseudoRingOrder α where
  toPseudoOrder := PseudoOrder.ofLinearOrder
  add_lt_add_left {x y} hxy z := add_lt_add_right hxy z
  mul_pos {x y} hx hy := _root_.mul_pos hx hy
  mul_strongExtensional x₁ y₁ x₂ y₂ h := by
    simp only [TrivialApartness.trivial_apart, ne_eq] at h ⊢
    by_cases hx : x₁ = x₂
    · exact Or.inr fun hy ↦ h (by rw [hx, hy])
    · exact Or.inl hx

/-- Any linearly ordered strict semiring with `ExistsAddOfLE` and trivial apartness forms a
`FullPseudoSemiRingOrder`. -/
theorem FullPseudoSemiRingOrder.ofLinearOrderedSemiring {α : Type u} [Semiring α] [LinearOrder α]
    [IsStrictOrderedRing α] [ExistsAddOfLE α] [Apartness α] [TrivialApartness α] :
    FullPseudoSemiRingOrder α where
  toPseudoOrder := PseudoOrder.ofLinearOrder
  exists_add_of_not_lt {x y} h := exists_add_of_le (not_lt.mp h)
  add_lt_add_left_iff z x y := add_lt_add_iff_left z
  mul_pos {x y} hx hy := _root_.mul_pos hx hy
  mul_strongExtensional x₁ y₁ x₂ y₂ h := by
    simp only [TrivialApartness.trivial_apart, ne_eq] at h ⊢
    by_cases hx : x₁ = x₂
    · exact Or.inr fun hy ↦ h (by rw [hx, hy])
    · exact Or.inl hx
  le_iff_not_gt _ _ := not_lt.symm

/-! ### Shift-Left Specifications and Bi-Induction -/

/-- Typeclass carrying a left-shift operation `shiftl : α → β → α`. -/
class ShiftL (α : Type u) (β : Type v) where
  /-- Left shift of `x : α` by `n : β` positions. -/
  shiftl : α → β → α

/-- Axiomatic specification of `ShiftL.shiftl` at `0` and `1 + n`. -/
class ShiftLSpec (α : Type u) (β : Type v) [Semiring α] [AddZeroClass β] [One β]
    [ShiftL α β] : Prop where
  /-- Shifting by `0` is the identity. -/
  shiftl_zero : ∀ x : α, ShiftL.shiftl x (0 : β) = x
  /-- Shifting by `1 + n` doubles the shift by `n`. -/
  shiftl_one_add : ∀ (x : α) (n : β),
    ShiftL.shiftl x ((1 : β) + n) = (2 : α) * ShiftL.shiftl x n

attribute [simp] ShiftLSpec.shiftl_zero

/-- Typeclass asserting two-sided induction from `0` along `n ↔ 1 + n`, satisfied by both `ℕ`
and `ℤ`. -/
class Biinduction (β : Type v) [Zero β] [One β] [Add β] : Prop where
  /-- Any predicate holding at `0` and preserved forward and backward along `n ↦ 1 + n` holds for
  all `n : β`. -/
  biinduction : ∀ (P : β → Prop), P 0 → (∀ n : β, P n ↔ P (1 + n)) → ∀ n : β, P n

/-- Natural numbers satisfy `Biinduction`. -/
instance instBiinductionNat : Biinduction ℕ where
  biinduction P h0 hstep n := by
    induction n with
    | zero => exact h0
    | succ k ih =>
      rw [Nat.add_comm]
      exact (hstep k).mp ih

/-- Integers satisfy `Biinduction`. -/
instance instBiinductionInt : Biinduction ℤ where
  biinduction P h0 hstep n := by
    cases n with
    | ofNat k =>
      induction k with
      | zero => exact h0
      | succ k ih =>
        have h1 : Int.ofNat (k + 1) = (1 : ℤ) + Int.ofNat k := by
          simp only [Int.ofNat_eq_natCast]
          omega
        rw [h1]
        exact (hstep (Int.ofNat k)).mp ih
    | negSucc k =>
      induction k with
      | zero =>
        have h1 : (1 : ℤ) + Int.negSucc 0 = 0 := by omega
        apply (hstep (Int.negSucc 0)).mpr
        rw [h1]
        exact h0
      | succ k ih =>
        have h1 : (1 : ℤ) + Int.negSucc (k + 1) = Int.negSucc k := by omega
        apply (hstep (Int.negSucc (k + 1))).mpr
        rw [h1]
        exact ih

/-- Shifting by `1` doubles `x` when `1 + 0 = 1`. -/
theorem ShiftLSpec.shiftl_one {α : Type u} {β : Type v} [Semiring α] [AddZeroClass β] [One β]
    [ShiftL α β] [ShiftLSpec α β] (x : α) : ShiftL.shiftl x (1 : β) = (2 : α) * x := by
  rw [← add_zero (1 : β), ShiftLSpec.shiftl_one_add, ShiftLSpec.shiftl_zero]

/-- For natural-number shift exponents, `ShiftL.shiftl` distributes over addition unconditionally
without requiring cancellation by `2`. -/
theorem shiftl_add_left_nat {α : Type u} [Semiring α] [ShiftL α ℕ] [ShiftLSpec α ℕ] (x y : α)
    (n : ℕ) : ShiftL.shiftl (x + y) n = ShiftL.shiftl x n + ShiftL.shiftl y n := by
  induction n with
  | zero => simp [ShiftLSpec.shiftl_zero]
  | succ k ih =>
    rw [Nat.add_comm]
    simp only [ShiftLSpec.shiftl_one_add, ih, mul_add]

/-- Over a bi-inductive exponent type `β`, if left multiplication by `(2 : α)` is injective, then
`ShiftL.shiftl` distributes over addition in its first argument. -/
theorem shiftl_add_left {α : Type u} {β : Type v} [Semiring α] [AddZeroClass β] [One β]
    [ShiftL α β] [ShiftLSpec α β] [Biinduction β]
    (h2 : ∀ a b : α, (2 : α) * a = (2 : α) * b → a = b) (x y : α) (n : β) :
    ShiftL.shiftl (x + y) n = ShiftL.shiftl x n + ShiftL.shiftl y n := by
  refine Biinduction.biinduction
    (fun m : β ↦ ShiftL.shiftl (x + y) m = ShiftL.shiftl x m + ShiftL.shiftl y m) ?_ ?_ n
  · simp [ShiftLSpec.shiftl_zero]
  · intro m
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [ShiftLSpec.shiftl_one_add, h, mul_add]
    · apply h2
      simpa only [ShiftLSpec.shiftl_one_add, mul_add] using h

/-- Over a bi-inductive exponent type `β`, if left multiplication by `(2 : α)` is injective, then
`fun x : α ↦ ShiftL.shiftl x n` is injective for every `n : β`. -/
theorem shiftl_injective {α : Type u} {β : Type v} [Semiring α] [AddZeroClass β] [One β]
    [ShiftL α β] [ShiftLSpec α β] [Biinduction β]
    (h2 : ∀ a b : α, (2 : α) * a = (2 : α) * b → a = b) (n : β) :
    Function.Injective (fun x : α ↦ ShiftL.shiftl x n) := by
  suffices h : ∀ m : β, ∀ x y : α, ShiftL.shiftl x m = ShiftL.shiftl y m → x = y from h n
  refine Biinduction.biinduction
    (fun m : β ↦ ∀ x y : α, ShiftL.shiftl x m = ShiftL.shiftl y m → x = y) ?_ ?_
  · intro x y h
    simpa only [ShiftLSpec.shiftl_zero] using h
  · intro m
    refine ⟨fun ih x y h ↦ ?_, fun ih x y h ↦ ?_⟩
    · apply ih
      apply h2
      simpa only [ShiftLSpec.shiftl_one_add] using h
    · apply ih
      simp only [ShiftLSpec.shiftl_one_add, h]

end ConstructiveOrder
