module

public import Mathlib.Order.Monotone.Basic

/-!
# Execution Spans and Monotonic Representative Clocks

This module formalizes closed execution intervals (`Span`) indexed by a totally or
preordered type of representative time points, together with strictly monotone
natural-number clocks (`RepClock`) embedding representative points into `ℕ`.

## Main definitions

* `Distributed.RepClock`: a strictly monotone natural-number timestamp assignment on a
  linearly ordered type of representative points.
* `Distributed.Span`: a pair of start and end representative points describing an
  execution interval.
* `Distributed.Span.IsOrdered`: the endpoint-ordering predicate `startRep ≤ endRep`.
* `Distributed.Span.precedes`: the strict interval precedence relation
  `s₁.endRep < s₂.startRep`.
* `Distributed.Span.precedesEq`: the reflexive closure of `Span.precedes`.

## Main results

* `Distributed.Span.precedes_irrefl`, `Distributed.Span.precedes_trans`, and
  `Distributed.Span.precedes_asymm`: strict partial order properties on ordered spans.
* `Distributed.Span.precedes_interval_order`: the $(2 + 2)$-free interval-order property
  over any linear order.
* `Distributed.Span.precedes_of_time_lt` and `Distributed.Span.time_lt_of_precedes`:
  equivalence between interval precedence and representative-clock inequalities.
-/

public section

namespace Distributed

universe u

/-- A strictly monotone natural-number clock on a linearly ordered type of representative
points. -/
structure RepClock (Rep : Type u) [LinearOrder Rep] where
  /-- Timestamp assigned to each representative point. -/
  time : Rep → ℕ
  /-- The timestamp function is strictly monotone. -/
  strictMono_time : StrictMono time

namespace RepClock

variable {Rep : Type u} [LinearOrder Rep]

/-- Strict order on representatives is equivalent to strict order on clock timestamps. -/
theorem lt_iff_time_lt (clock : RepClock Rep) (a b : Rep) :
    a < b ↔ clock.time a < clock.time b :=
  clock.strictMono_time.lt_iff_lt.symm

/-- Strict order on clock timestamps simplifies to strict order on representatives. -/
@[simp]
theorem time_lt_iff_lt (clock : RepClock Rep) (a b : Rep) :
    clock.time a < clock.time b ↔ a < b :=
  clock.strictMono_time.lt_iff_lt

/-- Order on representatives is equivalent to order on clock timestamps. -/
theorem le_iff_time_le (clock : RepClock Rep) (a b : Rep) :
    a ≤ b ↔ clock.time a ≤ clock.time b :=
  clock.strictMono_time.le_iff_le.symm

/-- Order on clock timestamps simplifies to order on representatives. -/
@[simp]
theorem time_le_iff_le (clock : RepClock Rep) (a b : Rep) :
    clock.time a ≤ clock.time b ↔ a ≤ b :=
  clock.strictMono_time.le_iff_le

/-- A strictly monotone representative clock is injective. -/
theorem time_injective (clock : RepClock Rep) : Function.Injective clock.time :=
  clock.strictMono_time.injective

/-- Equal timestamps imply equal representative points. -/
@[simp]
theorem time_eq_iff (clock : RepClock Rep) (a b : Rep) :
    clock.time a = clock.time b ↔ a = b :=
  clock.time_injective.eq_iff

/-- Strict inequality on representatives implies strict inequality on timestamps. -/
theorem time_lt_of_lt (clock : RepClock Rep) {a b : Rep} (h : a < b) :
    clock.time a < clock.time b :=
  clock.strictMono_time h

/-- Strict inequality on timestamps implies strict inequality on representatives. -/
theorem lt_of_time_lt (clock : RepClock Rep) {a b : Rep} (h : clock.time a < clock.time b) :
    a < b :=
  (clock.time_lt_iff_lt a b).mp h

end RepClock

/-- An execution span represented by its starting and ending representative points. -/
@[ext]
structure Span (Rep : Type u) where
  /-- Representative point marking the start of the span. -/
  startRep : Rep
  /-- Representative point marking the end of the span. -/
  endRep : Rep

/-- Decidable equality on spans induced by decidable equality on representative points. -/
instance instDecidableEqSpan {Rep : Type u} [DecidableEq Rep] : DecidableEq (Span Rep)
  | ⟨s₁, e₁⟩, ⟨s₂, e₂⟩ =>
    if hs : s₁ = s₂ then
      if he : e₁ = e₂ then isTrue (by subst hs; subst he; rfl)
      else isFalse (fun h => he (congrArg Span.endRep h))
    else isFalse (fun h => hs (congrArg Span.startRep h))

namespace Span

section Preorder

variable {Rep : Type u}

/-- A span is ordered when its start representative precedes or equals its end
representative. -/
def IsOrdered [LE Rep] (s : Span Rep) : Prop :=
  s.startRep ≤ s.endRep

/-- Definitional unfolding of `Span.IsOrdered`. -/
theorem IsOrdered_def [LE Rep] (s : Span Rep) :
    s.IsOrdered = (s.startRep ≤ s.endRep) := by
  rfl

/-- Characterization of span endpoint ordering. -/
@[simp]
theorem IsOrdered_iff [LE Rep] (s : Span Rep) :
    s.IsOrdered ↔ s.startRep ≤ s.endRep := Iff.rfl

/-- One span strictly precedes another when the first ends strictly before the second
starts. -/
def precedes [LT Rep] (s₁ s₂ : Span Rep) : Prop :=
  s₁.endRep < s₂.startRep

/-- Definitional unfolding of `Span.precedes`. -/
theorem precedes_def [LT Rep] (s₁ s₂ : Span Rep) :
    s₁.precedes s₂ = (s₁.endRep < s₂.startRep) := by
  rfl

/-- Characterization of strict interval precedence between spans. -/
@[simp]
theorem precedes_iff [LT Rep] (s₁ s₂ : Span Rep) :
    s₁.precedes s₂ ↔ s₁.endRep < s₂.startRep := Iff.rfl

/-- Reflexive closure of strict interval precedence between spans. -/
def precedesEq [LT Rep] (s₁ s₂ : Span Rep) : Prop :=
  s₁ = s₂ ∨ s₁.precedes s₂

/-- Definitional unfolding of `Span.precedesEq`. -/
theorem precedesEq_def [LT Rep] (s₁ s₂ : Span Rep) :
    s₁.precedesEq s₂ = (s₁ = s₂ ∨ s₁.precedes s₂) := by
  rfl

/-- Characterization of reflexive interval precedence between spans. -/
@[simp]
theorem precedesEq_iff [LT Rep] (s₁ s₂ : Span Rep) :
    s₁.precedesEq s₂ ↔ s₁ = s₂ ∨ s₁.precedes s₂ := Iff.rfl

/-- Strict precedence is irreflexive on ordered spans. -/
theorem precedes_irrefl [Preorder Rep] {s : Span Rep} (hs : s.IsOrdered) :
    ¬ s.precedes s := by
  rw [precedes_iff]
  exact not_lt_of_ge ((IsOrdered_iff s).mp hs)

/-- Strict precedence is transitive whenever the intermediate span is ordered. -/
theorem precedes_trans [Preorder Rep] {s₁ s₂ s₃ : Span Rep} (h₂ : s₂.IsOrdered)
    (h₁₂ : s₁.precedes s₂) (h₂₃ : s₂.precedes s₃) : s₁.precedes s₃ := by
  rw [precedes_iff] at h₁₂ h₂₃ ⊢
  exact lt_trans (lt_of_lt_of_le h₁₂ ((IsOrdered_iff s₂).mp h₂)) h₂₃

/-- Strict precedence is asymmetric on ordered spans. -/
theorem precedes_asymm [Preorder Rep] {s₁ s₂ : Span Rep} (h₁ : s₁.IsOrdered)
    (h₂ : s₂.IsOrdered) (h₁₂ : s₁.precedes s₂) : ¬ s₂.precedes s₁ :=
  fun h₂₁ => precedes_irrefl h₁ (precedes_trans h₂ h₁₂ h₂₁)

/-- Reflexive interval precedence is reflexive. -/
theorem precedesEq_refl [LT Rep] (s : Span Rep) : s.precedesEq s :=
  Or.inl rfl

/-- Reflexive interval precedence is transitive when the intermediate span is ordered. -/
theorem precedesEq_trans [Preorder Rep] {s₁ s₂ s₃ : Span Rep} (h₂ : s₂.IsOrdered)
    (h₁₂ : s₁.precedesEq s₂) (h₂₃ : s₂.precedesEq s₃) : s₁.precedesEq s₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  · rcases h₂₃ with rfl | h₂₃
    · exact Or.inr h₁₂
    · exact Or.inr (precedes_trans h₂ h₁₂ h₂₃)

/-- Reflexive interval precedence is antisymmetric on ordered spans. -/
theorem precedesEq_antisymm [Preorder Rep] {s₁ s₂ : Span Rep} (h₁ : s₁.IsOrdered)
    (h₂ : s₂.IsOrdered) (h₁₂ : s₁.precedesEq s₂) (h₂₁ : s₂.precedesEq s₁) : s₁ = s₂ := by
  rcases h₁₂ with rfl | h₁₂
  · rfl
  · rcases h₂₁ with rfl | h₂₁
    · rfl
    · exact (precedes_asymm h₁ h₂ h₁₂ h₂₁).elim

end Preorder

section LinearOrder

variable {Rep : Type u} [LinearOrder Rep]

/-- Over a linear order, strict span precedence satisfies the $(2 + 2)$-free interval-order
property. -/
theorem precedes_interval_order {s₁ s₂ s₃ s₄ : Span Rep}
    (h₁₂ : s₁.precedes s₂) (h₃₄ : s₃.precedes s₄) :
    s₁.precedes s₄ ∨ s₃.precedes s₂ := by
  rw [precedes_iff] at h₁₂ h₃₄ ⊢
  rcases le_total s₁.endRep s₃.endRep with h | h
  · exact Or.inl (lt_of_le_of_lt h h₃₄)
  · exact Or.inr (lt_of_le_of_lt h h₁₂)

/-- A strict timestamp inequality between the end of `s₁` and the start of `s₂` implies
`s₁.precedes s₂`. -/
theorem precedes_of_time_lt (clock : RepClock Rep) {s₁ s₂ : Span Rep}
    (h : clock.time s₁.endRep < clock.time s₂.startRep) : s₁.precedes s₂ := by
  rw [precedes_iff]
  exact clock.lt_of_time_lt h

/-- Strict span precedence implies a strict timestamp inequality under any representative
clock. -/
theorem time_lt_of_precedes (clock : RepClock Rep) {s₁ s₂ : Span Rep}
    (h : s₁.precedes s₂) : clock.time s₁.endRep < clock.time s₂.startRep :=
  clock.time_lt_of_lt ((precedes_iff s₁ s₂).mp h)

/-- Under a representative clock, strict span precedence is equivalent to the strict
timestamp inequality between end and start points. -/
theorem precedes_iff_time_lt (clock : RepClock Rep) (s₁ s₂ : Span Rep) :
    s₁.precedes s₂ ↔ clock.time s₁.endRep < clock.time s₂.startRep :=
  ⟨time_lt_of_precedes clock, precedes_of_time_lt clock⟩

end LinearOrder

end Span

end Distributed
