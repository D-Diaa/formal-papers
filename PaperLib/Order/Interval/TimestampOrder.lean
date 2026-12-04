module

public import Mathlib.Order.WithBot

/-!
# Interval, Extended, Abstract, and Endpoint-Pair Timestamp Orders

Order-theoretic constructions for timestamped events and intervals over an arbitrary preorder or
linear order:

1. **Strict-order partial order construction** (`Order.partialOrderOfStrictOrder`): turns any
   irreflexive, transitive strict relation `r` into a `PartialOrder` whose weak order is reflexive
   closure `x = y ∨ r x y` and whose strict order is `r`.
2. **Closed-interval timestamps** (`Order.IntervalTimestamp`): ordered pairs `[lo, hi]` with
   `lo ≤ hi`, equipped with the interval strict order `a.hi < b.lo`, its reflexive closure, the
   resulting `PartialOrder`, decidable equality, the Fishburn `2 + 2`-free interval-order property,
   incomparability of overlapping intervals, and singleton embedding.
3. **Doubly extended timestamps** (`Order.ExtendedStamp`): `WithBot (WithTop α)` adjoining bottom
   and top sentinels around finite stamps via `Order.ExtendedStamp.finite`, preserving and
   reflecting order.
4. **Abstract ID-tagged timestamps** (`Order.AbstractTimestamp`): pairs `(id, stamp)` ordered
   strictly by `stamp`, with decidable equality, strict-order structure, and induced partial order.
5. **Endpoint-pair interval orders** (`Order.endpointPrecedes`, `Order.endpointPrecedesEq`,
   `Order.endpointPartialOrder`): precedence on events with total start times and partial
   (`Option`) end times, proving irreflexivity, transitivity, asymmetry, the interval-order
   property without requiring non-negative durations, and the induced partial order.

All results are proved under standard Lean axioms.

## Main declarations

- `Order.partialOrderOfStrictOrder`, `Order.partialOrderOfStrictOrder_le_iff`,
  `Order.partialOrderOfStrictOrder_lt_iff`
- `Order.IntervalTimestamp`, `Order.IntervalTimestamp.lt`, `Order.IntervalTimestamp.leRel`,
  `Order.instPartialOrderIntervalTimestamp`, `Order.IntervalTimestamp.interval_order`,
  `Order.IntervalTimestamp.not_lt_of_overlap`, `Order.IntervalTimestamp.singleton_lt_iff`,
  `Order.instDecidableEqIntervalTimestamp`
- `Order.ExtendedStamp`, `Order.ExtendedStamp.finite`, `Order.ExtendedStamp.bot_lt_finite`,
  `Order.ExtendedStamp.finite_lt_top`, `Order.ExtendedStamp.bot_lt_top`,
  `Order.ExtendedStamp.finite_lt_finite_iff`, `Order.ExtendedStamp.finite_le_finite_iff`,
  `Order.ExtendedStamp.finite_injective`
- `Order.AbstractTimestamp`, `Order.instDecidableEqAbstractTimestamp`,
  `Order.AbstractTimestamp.lt`, `Order.AbstractTimestamp.leRel`,
  `Order.AbstractTimestamp.isStrictOrder_lt`, `Order.AbstractTimestamp.partialOrder`
- `Order.endpointPrecedes`, `Order.endpointPrecedesEq`, `Order.endpointPrecedes_irrefl`,
  `Order.endpointPrecedes_trans`, `Order.endpointPrecedes_asymm`,
  `Order.endpointPrecedes_interval_order`, `Order.endpointPartialOrder`
-/

public section

namespace Order

universe u v

/-! ### Strict-order partial order construction -/

/-- Construct a `PartialOrder` from an irreflexive, transitive strict relation `r`, taking
`x ≤ y` to be `x = y ∨ r x y` and `x < y` to be `r x y`. -/
@[instance_reducible]
def partialOrderOfStrictOrder {α : Type u} (r : α → α → Prop)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) : PartialOrder α where
  le x y := x = y ∨ r x y
  lt x y := r x y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (htrans hxy hyz)
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      refine ⟨Or.inr hxy, ?_⟩
      rintro (rfl | hyx)
      · exact hirr _ hxy
      · exact hirr _ (htrans hxy hyx)
    · rintro ⟨rfl | hxy, hnyx⟩
      · exact (hnyx (Or.inl rfl)).elim
      · exact hxy
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (hirr _ (htrans hxy hyx)).elim

/-- Characterization of the weak order `≤` in `partialOrderOfStrictOrder`. -/
@[simp]
theorem partialOrderOfStrictOrder_le_iff {α : Type u} (r : α → α → Prop)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (x y : α) :
    (partialOrderOfStrictOrder r hirr htrans).le x y ↔ x = y ∨ r x y :=
  Iff.rfl

/-- Characterization of the strict order `<` in `partialOrderOfStrictOrder`. -/
@[simp]
theorem partialOrderOfStrictOrder_lt_iff {α : Type u} (r : α → α → Prop)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) (x y : α) :
    (partialOrderOfStrictOrder r hirr htrans).lt x y ↔ r x y :=
  Iff.rfl

/-! ### Interval timestamps -/

/-- A closed-interval timestamp `[lo, hi]` over a preordered time domain `α`, satisfying
`lo ≤ hi`. -/
@[ext]
structure IntervalTimestamp (α : Type u) [Preorder α] where
  /-- The lower (start) endpoint of the interval. -/
  lo : α
  /-- The upper (end) endpoint of the interval. -/
  hi : α
  /-- Non-emptiness invariant: the lower endpoint does not exceed the upper endpoint. -/
  le : lo ≤ hi

/-- Strict interval precedence: `a` strictly precedes `b` iff `a.hi < b.lo`. -/
def IntervalTimestamp.lt {α : Type u} [Preorder α] (a b : IntervalTimestamp α) : Prop :=
  a.hi < b.lo

/-- Weak interval precedence: `a` weakly precedes `b` iff `a = b` or `a.hi < b.lo`. -/
def IntervalTimestamp.leRel {α : Type u} [Preorder α] (a b : IntervalTimestamp α) : Prop :=
  a = b ∨ a.hi < b.lo

/-- Function-level unfolding of `IntervalTimestamp.lt`. -/
theorem IntervalTimestamp.lt_def {α : Type u} [Preorder α] :
    (IntervalTimestamp.lt (α := α)) = fun a b => a.hi < b.lo := by
  rfl

/-- Pointwise characterization of `IntervalTimestamp.lt`. -/
@[simp]
theorem IntervalTimestamp.lt_iff {α : Type u} [Preorder α] (a b : IntervalTimestamp α) :
    a.lt b ↔ a.hi < b.lo :=
  Iff.rfl

/-- Function-level unfolding of `IntervalTimestamp.leRel`. -/
theorem IntervalTimestamp.leRel_def {α : Type u} [Preorder α] :
    (IntervalTimestamp.leRel (α := α)) = fun a b => a = b ∨ a.hi < b.lo := by
  rfl

/-- Pointwise characterization of `IntervalTimestamp.leRel`. -/
@[simp]
theorem IntervalTimestamp.leRel_iff {α : Type u} [Preorder α] (a b : IntervalTimestamp α) :
    a.leRel b ↔ a = b ∨ a.hi < b.lo :=
  Iff.rfl

/-- Strict interval precedence is irreflexive. -/
theorem IntervalTimestamp.lt_irrefl {α : Type u} [Preorder α] (a : IntervalTimestamp α) :
    ¬ a.lt a := by
  intro h
  exact _root_.lt_irrefl a.hi (lt_of_lt_of_le h a.le)

/-- Strict interval precedence is transitive. -/
theorem IntervalTimestamp.lt_trans {α : Type u} [Preorder α]
    {a b c : IntervalTimestamp α} (hab : a.lt b) (hbc : b.lt c) : a.lt c :=
  _root_.lt_trans (lt_of_lt_of_le hab b.le) hbc

/-- Strict interval precedence is asymmetric. -/
theorem IntervalTimestamp.lt_asymm {α : Type u} [Preorder α]
    {a b : IntervalTimestamp α} (hab : a.lt b) : ¬ b.lt a :=
  fun hba => IntervalTimestamp.lt_irrefl a (IntervalTimestamp.lt_trans hab hba)

/-- The canonical interval partial order on `IntervalTimestamp α`, with weak relation
`IntervalTimestamp.leRel` and strict relation `IntervalTimestamp.lt`. -/
instance instPartialOrderIntervalTimestamp {α : Type u} [Preorder α] :
    PartialOrder (IntervalTimestamp α) where
  le := IntervalTimestamp.leRel
  lt := IntervalTimestamp.lt
  le_refl _ := by
    rw [IntervalTimestamp.leRel_iff]
    exact Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rw [IntervalTimestamp.leRel_iff] at hab hbc ⊢
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (IntervalTimestamp.lt_trans hab hbc)
  lt_iff_le_not_ge a b := by
    rw [IntervalTimestamp.lt_iff, IntervalTimestamp.leRel_iff, IntervalTimestamp.leRel_iff]
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (rfl | hba)
      · exact IntervalTimestamp.lt_irrefl _ hab
      · exact IntervalTimestamp.lt_asymm hab hba
    · rintro ⟨rfl | hab, hnba⟩
      · exact (hnba (Or.inl rfl)).elim
      · exact hab
  le_antisymm a b hab hba := by
    rw [IntervalTimestamp.leRel_iff] at hab hba
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact (IntervalTimestamp.lt_asymm hab hba).elim

/-- Characterization of `≤` on `IntervalTimestamp α`. -/
@[simp]
theorem IntervalTimestamp.le_iff_eq_or_hi_lt {α : Type u} [Preorder α]
    (a b : IntervalTimestamp α) :
    a ≤ b ↔ a = b ∨ a.hi < b.lo :=
  Iff.rfl

/-- Characterization of `<` on `IntervalTimestamp α`. -/
@[simp]
theorem IntervalTimestamp.lt_iff_hi_lt {α : Type u} [Preorder α]
    (a b : IntervalTimestamp α) :
    a < b ↔ a.hi < b.lo :=
  Iff.rfl

/-- Fishburn's `2 + 2`-free interval-order property: over a `LinearOrder`, if `w < x` and `y < z`
then `w < z` or `y < x`. -/
theorem IntervalTimestamp.interval_order {α : Type u} [LinearOrder α]
    {w x y z : IntervalTimestamp α} (hwx : w < x) (hyz : y < z) :
    w < z ∨ y < x := by
  rw [IntervalTimestamp.lt_iff_hi_lt] at hwx hyz ⊢
  rw [IntervalTimestamp.lt_iff_hi_lt]
  rcases le_total w.hi y.hi with hwy | hyw
  · exact Or.inl (lt_of_le_of_lt hwy hyz)
  · exact Or.inr (lt_of_le_of_lt hyw hwx)

/-- Two overlapping interval timestamps are strictly incomparable. -/
theorem IntervalTimestamp.not_lt_of_overlap {α : Type u} [LinearOrder α]
    {a b : IntervalTimestamp α} (hab : a.lo ≤ b.hi) (hba : b.lo ≤ a.hi) :
    ¬ a < b ∧ ¬ b < a := by
  rw [IntervalTimestamp.lt_iff_hi_lt, IntervalTimestamp.lt_iff_hi_lt]
  exact ⟨not_lt.mpr hba, not_lt.mpr hab⟩

/-- Singleton intervals `[a, a]` embed order-reflectingly into `IntervalTimestamp α`. -/
theorem IntervalTimestamp.singleton_lt_iff {α : Type u} [Preorder α] (a b : α) :
    (⟨a, a, le_rfl⟩ : IntervalTimestamp α) < ⟨b, b, le_rfl⟩ ↔ a < b :=
  IntervalTimestamp.lt_iff_hi_lt _ _

/-- Decidable equality on `IntervalTimestamp α` inherited from `α`. -/
instance instDecidableEqIntervalTimestamp {α : Type u} [Preorder α] [DecidableEq α] :
    DecidableEq (IntervalTimestamp α) := fun a b =>
  if hlo : a.lo = b.lo then
    if hhi : a.hi = b.hi then
      isTrue (IntervalTimestamp.ext hlo hhi)
    else
      isFalse fun h => hhi (congrArg IntervalTimestamp.hi h)
  else
    isFalse fun h => hlo (congrArg IntervalTimestamp.lo h)

/-! ### Extended timestamps (`WithBot (WithTop α)`) -/

/-- A timestamp domain `α` extended with both a least sentinel `⊥` and a greatest sentinel `⊤`. -/
abbrev ExtendedStamp (α : Type u) := WithBot (WithTop α)

/-- Embed a finite timestamp `x : α` into `ExtendedStamp α`. -/
@[expose]
def ExtendedStamp.finite {α : Type u} (x : α) : ExtendedStamp α :=
  ((x : WithTop α) : WithBot (WithTop α))

/-- Function-level unfolding of `ExtendedStamp.finite`. -/
theorem ExtendedStamp.finite_def {α : Type u} :
    (ExtendedStamp.finite (α := α)) =
      fun (x : α) => ((x : WithTop α) : WithBot (WithTop α)) :=
  rfl

/-- The bottom sentinel `⊥` is strictly below every finite stamp. -/
theorem ExtendedStamp.bot_lt_finite {α : Type u} [Preorder α] (x : α) :
    (⊥ : ExtendedStamp α) < ExtendedStamp.finite x :=
  WithBot.bot_lt_coe (x : WithTop α)

/-- Every finite stamp is strictly below the top sentinel `⊤`. -/
theorem ExtendedStamp.finite_lt_top {α : Type u} [Preorder α] (x : α) :
    ExtendedStamp.finite x < (⊤ : ExtendedStamp α) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top x)

/-- The bottom sentinel `⊥` is strictly below the top sentinel `⊤`. -/
theorem ExtendedStamp.bot_lt_top {α : Type u} [Preorder α] :
    (⊥ : ExtendedStamp α) < (⊤ : ExtendedStamp α) :=
  WithBot.bot_lt_coe (⊤ : WithTop α)

/-- The finite embedding strictly preserves and reflects `<`. -/
@[simp]
theorem ExtendedStamp.finite_lt_finite_iff {α : Type u} [Preorder α] {x y : α} :
    ExtendedStamp.finite x < ExtendedStamp.finite y ↔ x < y :=
  (WithBot.coe_lt_coe (a := (x : WithTop α)) (b := (y : WithTop α))).trans WithTop.coe_lt_coe

/-- The finite embedding preserves and reflects `≤`. -/
@[simp]
theorem ExtendedStamp.finite_le_finite_iff {α : Type u} [Preorder α] {x y : α} :
    ExtendedStamp.finite x ≤ ExtendedStamp.finite y ↔ x ≤ y :=
  (WithBot.coe_le_coe (a := (x : WithTop α)) (b := (y : WithTop α))).trans WithTop.coe_le_coe

/-- The finite embedding `ExtendedStamp.finite` is injective. -/
theorem ExtendedStamp.finite_injective {α : Type u} :
    Function.Injective (ExtendedStamp.finite (α := α)) := fun _ _ h =>
  WithTop.coe_injective (WithBot.coe_injective h)

/-! ### Abstract (ID-tagged) timestamps -/

/-- An abstract timestamp pairing an event identifier `id : ι` with a stamp value `stamp : τ`. -/
@[ext]
structure AbstractTimestamp (ι : Type u) (τ : Type v) where
  /-- The event identifier distinguishing distinct events that may share a stamp. -/
  id : ι
  /-- The timestamp value attached to the event. -/
  stamp : τ

/-- Decidable equality on `AbstractTimestamp ι τ` inherited from `ι` and `τ`. -/
instance instDecidableEqAbstractTimestamp {ι : Type u} {τ : Type v}
    [DecidableEq ι] [DecidableEq τ] : DecidableEq (AbstractTimestamp ι τ) := fun a b =>
  if hid : a.id = b.id then
    if hst : a.stamp = b.stamp then
      isTrue (AbstractTimestamp.ext hid hst)
    else
      isFalse fun h => hst (congrArg AbstractTimestamp.stamp h)
  else
    isFalse fun h => hid (congrArg AbstractTimestamp.id h)

/-- Strict comparison on `AbstractTimestamp ι τ` comparing underlying stamps. -/
def AbstractTimestamp.lt {ι : Type u} {τ : Type v} [LT τ]
    (a b : AbstractTimestamp ι τ) : Prop :=
  a.stamp < b.stamp

/-- Weak comparison on `AbstractTimestamp ι τ`: equality or strictly smaller stamp. -/
def AbstractTimestamp.leRel {ι : Type u} {τ : Type v} [LT τ]
    (a b : AbstractTimestamp ι τ) : Prop :=
  a = b ∨ a.stamp < b.stamp

/-- Function-level unfolding of `AbstractTimestamp.lt`. -/
theorem AbstractTimestamp.lt_def {ι : Type u} {τ : Type v} [LT τ] :
    (AbstractTimestamp.lt (ι := ι) (τ := τ)) = fun a b => a.stamp < b.stamp := by
  rfl

/-- Pointwise characterization of `AbstractTimestamp.lt`. -/
@[simp]
theorem AbstractTimestamp.lt_iff {ι : Type u} {τ : Type v} [LT τ]
    (a b : AbstractTimestamp ι τ) :
    a.lt b ↔ a.stamp < b.stamp :=
  Iff.rfl

/-- Function-level unfolding of `AbstractTimestamp.leRel`. -/
theorem AbstractTimestamp.leRel_def {ι : Type u} {τ : Type v} [LT τ] :
    (AbstractTimestamp.leRel (ι := ι) (τ := τ)) = fun a b => a = b ∨ a.stamp < b.stamp := by
  rfl

/-- Pointwise characterization of `AbstractTimestamp.leRel`. -/
@[simp]
theorem AbstractTimestamp.leRel_iff {ι : Type u} {τ : Type v} [LT τ]
    (a b : AbstractTimestamp ι τ) :
    a.leRel b ↔ a = b ∨ a.stamp < b.stamp :=
  Iff.rfl

/-- `AbstractTimestamp.lt` is irreflexive when `τ` is a `Preorder`. -/
theorem AbstractTimestamp.lt_irrefl {ι : Type u} {τ : Type v} [Preorder τ]
    (a : AbstractTimestamp ι τ) : ¬ a.lt a :=
  _root_.lt_irrefl a.stamp

/-- `AbstractTimestamp.lt` is transitive when `τ` is a `Preorder`. -/
theorem AbstractTimestamp.lt_trans {ι : Type u} {τ : Type v} [Preorder τ]
    {a b c : AbstractTimestamp ι τ} (hab : a.lt b) (hbc : b.lt c) : a.lt c :=
  _root_.lt_trans hab hbc

/-- `AbstractTimestamp.lt` defines a strict order on `AbstractTimestamp ι τ`. -/
theorem AbstractTimestamp.isStrictOrder_lt {ι : Type u} {τ : Type v} [Preorder τ] :
    IsStrictOrder (AbstractTimestamp ι τ) AbstractTimestamp.lt where
  irrefl := AbstractTimestamp.lt_irrefl
  trans _ _ _ := AbstractTimestamp.lt_trans

/-- Partial order on `AbstractTimestamp ι τ` induced by `AbstractTimestamp.lt`. -/
@[instance_reducible]
def AbstractTimestamp.partialOrder {ι : Type u} {τ : Type v} [Preorder τ] :
    PartialOrder (AbstractTimestamp ι τ) :=
  partialOrderOfStrictOrder AbstractTimestamp.lt
    AbstractTimestamp.lt_irrefl
    (fun _ _ _ => AbstractTimestamp.lt_trans)

/-- Unfolding of `AbstractTimestamp.partialOrder`. -/
theorem AbstractTimestamp.partialOrder_def {ι : Type u} {τ : Type v} [Preorder τ] :
    AbstractTimestamp.partialOrder (ι := ι) (τ := τ) =
      partialOrderOfStrictOrder AbstractTimestamp.lt
        AbstractTimestamp.lt_irrefl
        (fun _ _ _ => AbstractTimestamp.lt_trans) := by
  rfl

/-- Characterization of `≤` in `AbstractTimestamp.partialOrder`. -/
theorem AbstractTimestamp.partialOrder_le_iff {ι : Type u} {τ : Type v} [Preorder τ]
    (a b : AbstractTimestamp ι τ) :
    (AbstractTimestamp.partialOrder (ι := ι) (τ := τ)).le a b ↔ a = b ∨ a.stamp < b.stamp :=
  Iff.rfl

/-- Characterization of `<` in `AbstractTimestamp.partialOrder`. -/
theorem AbstractTimestamp.partialOrder_lt_iff {ι : Type u} {τ : Type v} [Preorder τ]
    (a b : AbstractTimestamp ι τ) :
    (AbstractTimestamp.partialOrder (ι := ι) (τ := τ)).lt a b ↔ a.stamp < b.stamp :=
  Iff.rfl

/-! ### Endpoint-pair interval orders (partial end times) -/

/-- Strict endpoint precedence for events with total start times `startT` and partial end times
`endT`: `x` strictly precedes `y` iff `x` finishes at some `t < startT y`. -/
def endpointPrecedes {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) (x y : E) : Prop :=
  ∃ t, endT x = some t ∧ t < startT y

/-- Reflexive closure of `endpointPrecedes`. -/
def endpointPrecedesEq {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) (x y : E) : Prop :=
  x = y ∨ endpointPrecedes startT endT x y

/-- Function-level unfolding of `endpointPrecedes`. -/
theorem endpointPrecedes_def {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) :
    endpointPrecedes startT endT = fun x y => ∃ t, endT x = some t ∧ t < startT y := by
  rfl

/-- Pointwise characterization of `endpointPrecedes`. -/
@[simp]
theorem endpointPrecedes_iff {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) (x y : E) :
    endpointPrecedes startT endT x y ↔ ∃ t, endT x = some t ∧ t < startT y :=
  Iff.rfl

/-- Function-level unfolding of `endpointPrecedesEq`. -/
theorem endpointPrecedesEq_def {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) :
    endpointPrecedesEq startT endT = fun x y => x = y ∨ endpointPrecedes startT endT x y := by
  rfl

/-- Pointwise characterization of `endpointPrecedesEq`. -/
@[simp]
theorem endpointPrecedesEq_iff {E : Type u} {α : Type v} [LT α]
    (startT : E → α) (endT : E → Option α) (x y : E) :
    endpointPrecedesEq startT endT x y ↔ x = y ∨ endpointPrecedes startT endT x y :=
  Iff.rfl

/-- `endpointPrecedes` is irreflexive whenever every recorded end time is at least the start
time. -/
theorem endpointPrecedes_irrefl {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t) (x : E) :
    ¬ endpointPrecedes startT endT x x := by
  rintro ⟨t, ht, hlt⟩
  exact _root_.lt_irrefl t (lt_of_lt_of_le hlt (hle x t ht))

/-- `endpointPrecedes` is transitive whenever every recorded end time is at least the start
time. -/
theorem endpointPrecedes_trans {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t)
    {x y z : E} (hxy : endpointPrecedes startT endT x y)
    (hyz : endpointPrecedes startT endT y z) :
    endpointPrecedes startT endT x z := by
  rcases hxy with ⟨t₁, ht₁, hlt₁⟩
  rcases hyz with ⟨t₂, ht₂, hlt₂⟩
  exact ⟨t₁, ht₁, _root_.lt_trans (lt_of_lt_of_le hlt₁ (hle y t₂ ht₂)) hlt₂⟩

/-- `endpointPrecedes` is asymmetric whenever every recorded end time is at least the start
time. -/
theorem endpointPrecedes_asymm {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t)
    {x y : E} (hxy : endpointPrecedes startT endT x y) :
    ¬ endpointPrecedes startT endT y x :=
  fun hyx => endpointPrecedes_irrefl startT endT hle x
    (endpointPrecedes_trans startT endT hle hxy hyx)

/-- Fishburn's `2 + 2`-free interval-order property for `endpointPrecedes` over a `LinearOrder`,
requiring no monotonicity assumption between `startT` and `endT`. -/
theorem endpointPrecedes_interval_order {E : Type u} {α : Type v} [LinearOrder α]
    (startT : E → α) (endT : E → Option α)
    {w x y z : E} (hwx : endpointPrecedes startT endT w x)
    (hyz : endpointPrecedes startT endT y z) :
    endpointPrecedes startT endT w z ∨ endpointPrecedes startT endT y x := by
  rcases hwx with ⟨t₁, ht₁, hlt₁⟩
  rcases hyz with ⟨t₂, ht₂, hlt₂⟩
  rcases le_total t₁ t₂ with h₁₂ | h₂₁
  · exact Or.inl ⟨t₁, ht₁, lt_of_le_of_lt h₁₂ hlt₂⟩
  · exact Or.inr ⟨t₂, ht₂, lt_of_le_of_lt h₂₁ hlt₁⟩

/-- Partial order on `E` induced by `endpointPrecedes` whenever every recorded end time is at least
the start time. -/
@[instance_reducible]
def endpointPartialOrder {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t) : PartialOrder E :=
  partialOrderOfStrictOrder (endpointPrecedes startT endT)
    (endpointPrecedes_irrefl startT endT hle)
    (fun _ _ _ => endpointPrecedes_trans startT endT hle)

/-- Unfolding of `endpointPartialOrder`. -/
theorem endpointPartialOrder_def {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t) :
    endpointPartialOrder startT endT hle =
      partialOrderOfStrictOrder (endpointPrecedes startT endT)
        (endpointPrecedes_irrefl startT endT hle)
        (fun _ _ _ => endpointPrecedes_trans startT endT hle) := by
  rfl

/-- Characterization of `≤` in `endpointPartialOrder`. -/
theorem endpointPartialOrder_le_iff {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t) (x y : E) :
    (endpointPartialOrder startT endT hle).le x y ↔ x = y ∨ endpointPrecedes startT endT x y :=
  Iff.rfl

/-- Characterization of `<` in `endpointPartialOrder`. -/
theorem endpointPartialOrder_lt_iff {E : Type u} {α : Type v} [Preorder α]
    (startT : E → α) (endT : E → Option α)
    (hle : ∀ x t, endT x = some t → startT x ≤ t) (x y : E) :
    (endpointPartialOrder startT endT hle).lt x y ↔ endpointPrecedes startT endT x y :=
  Iff.rfl

end Order
