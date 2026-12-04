/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Fiberwise Identities and Two-Regime Double-Counting on Finite Products

This module establishes fiberwise cardinality identities for subtypes of finite product types
`α × β`, uniform fiber upper and lower bounds over ordered semirings, and two-regime
regular/exceptional double-counting inequalities over ordered semirings and `ℕ`. All results are
proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Nat.card_prod_subtype_eq_sum_left`: fiberwise decomposition of
  `Nat.card {p : α × β // S p}` as a sum over the first coordinate `a : α`.
- `PaperLib.Nat.card_prod_subtype_eq_sum_right`: fiberwise decomposition of
  `Nat.card {p : α × β // S p}` as a sum over the second coordinate `b : β`.
- `PaperLib.Nat.card_prod_subtype_le_of_forall_le`: uniform upper bound `(Nat.card β : R) * m` on
  `(Nat.card {p : α × β // S p} : R)` from fiberwise upper bounds over `b : β`.
- `PaperLib.Nat.le_card_prod_subtype_of_forall_le`: uniform lower bound `(Nat.card β : R) * m` on
  `(Nat.card {p : α × β // S p} : R)` from fiberwise lower bounds over `b : β`.
- `PaperLib.Finset.sum_filter_card_filter_prod_le`: filtered fiber-sum upper bound over `Fintype`
  slices with coefficients in an ordered semiring.
- `PaperLib.Nat.card_prod_subtype_le_add_mul`: two-regime product subtype double-counting bound
  over an ordered semiring.
- `PaperLib.Nat.card_prod_subtype_le_mul_add_mul`: natural-number two-regime product subtype
  double-counting bound retaining the regular-locus factor `Nat.card {b : β // X b}`.
- `PaperLib.Nat.card_prod_subtype_le_mul_add_card_mul`: natural-number two-regime product subtype
  double-counting bound with coarse regular-locus factor `Nat.card β`.

## References

* [M. Aigner, *Combinatorial Theory*][aigner1997] (1997), Classics in Mathematics, Springer,
  DOI `10.1007/978-3-642-59101-3`, ISBN `978-3-540-61787-7`.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), 2nd ed., Cambridge
  Studies in Advanced Mathematics 49, Cambridge University Press, ISBN `978-1-107-60262-5`.

## Tags

double counting, fiberwise decomposition, finite product, subtype cardinality
-/

public section

section FiberSum

namespace PaperLib.Nat

/-- For a finite type `α` equipped with a `Fintype` instance, a finite type `β`, and any
predicate `S : α × β → Prop`, the cardinality `Nat.card {p : α × β // S p}` equals the sum over
`a : α` of the fiber cardinalities `Nat.card {b : β // S (a, b)}`. -/
theorem card_prod_subtype_eq_sum_left {α β : Type*} [Fintype α] [Finite β]
    (S : α × β → Prop) :
    Nat.card {p : α × β // S p} = ∑ a : α, Nat.card {b : β // S (a, b)} := by
  let e : {p : α × β // S p} ≃ Σ a : α, {b : β // S (a, b)} :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩, fun ⟨a, ⟨b, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_sigma

/-- For a finite type `α`, a finite type `β` equipped with a `Fintype` instance, and any predicate
`S : α × β → Prop`, the cardinality `Nat.card {p : α × β // S p}` equals the sum over `b : β` of
the fiber cardinalities `Nat.card {a : α // S (a, b)}`. -/
theorem card_prod_subtype_eq_sum_right {α β : Type*} [Finite α] [Fintype β]
    (S : α × β → Prop) :
    Nat.card {p : α × β // S p} = ∑ b : β, Nat.card {a : α // S (a, b)} := by
  let e : {p : α × β // S p} ≃ Σ b : β, {a : α // S (a, b)} :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, ⟨a, h⟩⟩, fun ⟨b, ⟨a, h⟩⟩ ↦ ⟨⟨a, b⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  exact (Nat.card_congr e).trans Nat.card_sigma

end PaperLib.Nat

end FiberSum

section UniformFiberBounds

namespace PaperLib.Nat

variable {α β R : Type*} [Finite α] [Finite β] [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- If every second-coordinate fiber of `S : α × β → Prop` has cardinality at most `m` in an
ordered semiring `R`, then `(Nat.card {p : α × β // S p} : R) ≤ (Nat.card β : R) * m`. -/
theorem card_prod_subtype_le_of_forall_le {S : α × β → Prop} {m : R}
    (hS : ∀ b : β, (Nat.card {a : α // S (a, b)} : R) ≤ m) :
    (Nat.card {p : α × β // S p} : R) ≤ (Nat.card β : R) * m := by
  cases nonempty_fintype β
  rw [card_prod_subtype_eq_sum_right, Nat.card_eq_fintype_card, Nat.cast_sum]
  calc
    (∑ b : β, (Nat.card {a : α // S (a, b)} : R))
      ≤ ∑ _b : β, m := Finset.sum_le_sum fun b _ ↦ hS b
    _ = (Fintype.card β : R) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If every second-coordinate fiber of `S : α × β → Prop` has cardinality at least `m` in an
ordered semiring `R`, then `(Nat.card β : R) * m ≤ (Nat.card {p : α × β // S p} : R)`. -/
theorem le_card_prod_subtype_of_forall_le {S : α × β → Prop} {m : R}
    (hS : ∀ b : β, m ≤ (Nat.card {a : α // S (a, b)} : R)) :
    (Nat.card β : R) * m ≤ (Nat.card {p : α × β // S p} : R) := by
  cases nonempty_fintype β
  rw [card_prod_subtype_eq_sum_right, Nat.card_eq_fintype_card, Nat.cast_sum]
  calc
    (Fintype.card β : R) * m
      = ∑ _b : β, m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ b : β, (Nat.card {a : α // S (a, b)} : R) := Finset.sum_le_sum fun b _ ↦ hS b

end PaperLib.Nat

end UniformFiberBounds

section TwoRegimeOrderedSemiring

namespace PaperLib.Finset

/-- Let `α` and `β` be finite types equipped with `Fintype` instances, let `R` be an ordered
semiring, and let decidable predicates `X : β → Prop`, `B : β → α → Prop`, and
`S : α × β → Prop` satisfy `S (a, b) → X b → B b a`. If `0 ≤ c₂` in `R` and each regular
enveloping fiber `{a // B b a}` has cardinality at most `c₂ * Fintype.card α` in `R` whenever
`X b` holds, then the sum of `(Finset.univ.filter fun a ↦ S (a, b)).card` over
`Finset.univ.filter X` is at most `(Fintype.card β : R) * (c₂ * Fintype.card α)` in `R`. -/
theorem sum_filter_card_filter_prod_le {α β R : Type*} [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {X : β → Prop} [DecidablePred X] {B : β → α → Prop} [∀ b, DecidablePred (B b)]
    {S : α × β → Prop} [DecidablePred S] {c₂ : R} (hc₂ : 0 ≤ c₂)
    (hS : ∀ p : α × β, S p → X p.2 → B p.2 p.1)
    (hB : ∀ b : β, X b → ((Finset.univ.filter (B b)).card : R) ≤ c₂ * (Fintype.card α : R)) :
    (∑ b ∈ Finset.univ.filter X,
      ((Finset.univ.filter (fun a : α ↦ S (a, b))).card : R)) ≤
      (Fintype.card β : R) * (c₂ * (Fintype.card α : R)) := by
  have hle : ∀ b ∈ Finset.univ.filter X,
      ((Finset.univ.filter (fun a : α ↦ S (a, b))).card : R) ≤ c₂ * (Fintype.card α : R) := by
    intro b hb
    have hsub : Finset.univ.filter (fun a : α ↦ S (a, b)) ⊆ Finset.univ.filter (B b) :=
      fun a ha ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, hS (a, b) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩
    exact (Nat.mono_cast (Finset.card_le_card hsub)).trans (hB b (Finset.mem_filter.mp hb).2)
  calc
    (∑ b ∈ Finset.univ.filter X, ((Finset.univ.filter (fun a : α ↦ S (a, b))).card : R))
      ≤ ∑ _b ∈ Finset.univ.filter X, (c₂ * (Fintype.card α : R)) := Finset.sum_le_sum hle
    _ = ((Finset.univ.filter X).card : R) * (c₂ * (Fintype.card α : R)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card β : R) * (c₂ * (Fintype.card α : R)) :=
      mul_le_mul_of_nonneg_right
        (Nat.mono_cast (Finset.card_le_univ (Finset.univ.filter X)))
        (mul_nonneg hc₂ (Nat.cast_nonneg _))

end PaperLib.Finset

namespace PaperLib.Nat

private lemma sum_filter_card_filter_prod_le_mul_card {α β : Type*} [Fintype α]
    (s : Finset β) {S : α × β → Prop} [DecidablePred S] {k : ℕ} (hs : s.card ≤ k) :
    (∑ b ∈ s, (Finset.univ.filter (fun a : α ↦ S (a, b))).card) ≤ k * Fintype.card α := by
  calc
    (∑ b ∈ s, (Finset.univ.filter (fun a : α ↦ S (a, b))).card)
      ≤ ∑ _b ∈ s, Fintype.card α := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _
    _ = s.card * Fintype.card α := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ k * Fintype.card α := Nat.mul_le_mul_right _ hs

/-- Let `α` and `β` be finite types, let `R` be an ordered semiring, and let `X : β → Prop`,
`B : β → α → Prop`, and `S : α × β → Prop` satisfy `S (a, b) → X b → B b a`. If `0 ≤ c₂` in `R`,
`Nat.card {b : β // ¬ X b} ≤ c₁ * Nat.card β` in `R`, and for every `b : β` with `X b` we have
`Nat.card {a : α // B b a} ≤ c₂ * Nat.card α` in `R`, then
`(Nat.card {p : α × β // S p} : R) ≤ (c₁ + c₂) * ((Nat.card α : R) * (Nat.card β : R))`. -/
theorem card_prod_subtype_le_add_mul {α β R : Type*} [Finite α] [Finite β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {X : β → Prop} {B : β → α → Prop} {S : α × β → Prop} {c₁ c₂ : R} (hc₂ : 0 ≤ c₂)
    (hS : ∀ p : α × β, S p → X p.2 → B p.2 p.1)
    (hnotX : (Nat.card {b : β // ¬ X b} : R) ≤ c₁ * (Nat.card β : R))
    (hB : ∀ b : β, X b → (Nat.card {a : α // B b a} : R) ≤ c₂ * (Nat.card α : R)) :
    (Nat.card {p : α × β // S p} : R) ≤
      (c₁ + c₂) * ((Nat.card α : R) * (Nat.card β : R)) := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [card_prod_subtype_eq_sum_right]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnotX hB ⊢
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ X, Nat.cast_add, Nat.cast_sum,
    Nat.cast_sum]
  have hsumX := PaperLib.Finset.sum_filter_card_filter_prod_le hc₂ hS hB
  have hnotXNat :=
    sum_filter_card_filter_prod_le_mul_card (Finset.univ.filter fun b ↦ ¬ X b) (S := S) le_rfl
  have hsumNotX : (∑ b ∈ Finset.univ.filter (fun b ↦ ¬ X b),
      ((Finset.univ.filter (fun a : α ↦ S (a, b))).card : R)) ≤
      (c₁ * (Fintype.card β : R)) * (Fintype.card α : R) := by
    calc
      (∑ b ∈ Finset.univ.filter (fun b ↦ ¬ X b),
          ((Finset.univ.filter (fun a : α ↦ S (a, b))).card : R))
        = ((∑ b ∈ Finset.univ.filter (fun b ↦ ¬ X b),
            (Finset.univ.filter (fun a : α ↦ S (a, b))).card : ℕ) : R) := by
          rw [Nat.cast_sum]
      _ ≤ (((Finset.univ.filter (fun b ↦ ¬ X b)).card * Fintype.card α : ℕ) : R) :=
          Nat.mono_cast hnotXNat
      _ = ((Finset.univ.filter (fun b ↦ ¬ X b)).card : R) * (Fintype.card α : R) := by
          rw [Nat.cast_mul]
      _ ≤ (c₁ * (Fintype.card β : R)) * (Fintype.card α : R) :=
          mul_le_mul_of_nonneg_right hnotX (Nat.cast_nonneg _)
  refine (_root_.add_le_add hsumX hsumNotX).trans_eq ?_
  rw [add_mul, add_comm]
  congr 1
  · rw [mul_assoc, Nat.cast_comm (Fintype.card β) (Fintype.card α : R)]
  · rw [Nat.cast_comm (Fintype.card β) (c₂ * (Fintype.card α : R)), mul_assoc]

end PaperLib.Nat

end TwoRegimeOrderedSemiring

section TwoRegimeNat

namespace PaperLib.Nat

variable {α β : Type*} [Finite α] [Finite β]

/-- Let `α` and `β` be finite types, and let `X : β → Prop`, `B : β → α → Prop`, and
`S : α × β → Prop` satisfy `S (a, b) → X b → B b a`. If `Nat.card {b : β // ¬ X b} ≤ k₁` and
every regular enveloping fiber `{a : α // B b a}` with `X b` has cardinality at most `k₂`, then
`Nat.card {p : α × β // S p} ≤ k₁ * Nat.card α + Nat.card {b : β // X b} * k₂`. -/
theorem card_prod_subtype_le_mul_add_mul
    {X : β → Prop} {B : β → α → Prop} {S : α × β → Prop} {k₁ k₂ : ℕ}
    (hS : ∀ p : α × β, S p → X p.2 → B p.2 p.1)
    (hnotX : Nat.card {b : β // ¬ X b} ≤ k₁)
    (hB : ∀ b : β, X b → Nat.card {a : α // B b a} ≤ k₂) :
    Nat.card {p : α × β // S p} ≤ k₁ * Nat.card α + Nat.card {b : β // X b} * k₂ := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [card_prod_subtype_eq_sum_right]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnotX hB ⊢
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ X, Nat.add_comm]
  refine Nat.add_le_add
    ((sum_filter_card_filter_prod_le_mul_card _ (S := S) le_rfl).trans
      (Nat.mul_le_mul_right _ hnotX)) ?_
  calc
    (∑ b ∈ Finset.univ.filter X, (Finset.univ.filter (fun a : α ↦ S (a, b))).card)
      ≤ ∑ _b ∈ Finset.univ.filter X, k₂ := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hsub : Finset.univ.filter (fun a : α ↦ S (a, b)) ⊆ Finset.univ.filter (B b) :=
          fun a ha ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ a,
              hS (a, b) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2⟩
        exact (Finset.card_le_card hsub).trans (hB b (Finset.mem_filter.mp hb).2)
    _ = (Finset.univ.filter X).card * k₂ := by rw [Finset.sum_const, Nat.nsmul_eq_mul]

/-- Let `α` and `β` be finite types, and let `X : β → Prop`, `B : β → α → Prop`, and
`S : α × β → Prop` satisfy `S (a, b) → X b → B b a`. If `Nat.card {b : β // ¬ X b} ≤ k₁` and
every regular enveloping fiber `{a : α // B b a}` with `X b` has cardinality at most `k₂`, then
`Nat.card {p : α × β // S p} ≤ k₁ * Nat.card α + Nat.card β * k₂`. -/
theorem card_prod_subtype_le_mul_add_card_mul
    {X : β → Prop} {B : β → α → Prop} {S : α × β → Prop} {k₁ k₂ : ℕ}
    (hS : ∀ p : α × β, S p → X p.2 → B p.2 p.1)
    (hnotX : Nat.card {b : β // ¬ X b} ≤ k₁)
    (hB : ∀ b : β, X b → Nat.card {a : α // B b a} ≤ k₂) :
    Nat.card {p : α × β // S p} ≤ k₁ * Nat.card α + Nat.card β * k₂ :=
  (card_prod_subtype_le_mul_add_mul hS hnotX hB).trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_right k₂ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)) _)

/-- Concrete non-vacuity and sharpness witness on `ZMod 4 × ZMod 4` over `ℚ` and `ℕ`: for
`X b := b ≠ 0`, `B b a := a = b`, and `S p := p.2 = 0 ∨ p.1 = p.2`, the exceptional locus has
cardinality `1`, every regular fiber has cardinality `1`, and the total relation has cardinality
`7`, witnessing `7 ≤ (1 / 4 + 1 / 4) * (4 * 4)` in `ℚ` and sharp equality `7 = 1 * 4 + 3 * 1` in
`ℕ`. -/
private theorem card_prod_subtype_zmod4_witness :
    let X : ZMod 4 → Prop := fun b ↦ b ≠ 0
    let B : ZMod 4 → ZMod 4 → Prop := fun b a ↦ a = b
    let S : ZMod 4 × ZMod 4 → Prop := fun p ↦ p.2 = 0 ∨ p.1 = p.2
    Nat.card {b : ZMod 4 // ¬ X b} = 1 ∧
    (∀ b : ZMod 4, X b → Nat.card {a : ZMod 4 // B b a} = 1) ∧
    Nat.card {p : ZMod 4 × ZMod 4 // S p} = 7 ∧
    (Nat.card {p : ZMod 4 × ZMod 4 // S p} : ℚ) ≤
      ((1 / 4 : ℚ) + 1 / 4) * ((Nat.card (ZMod 4) : ℚ) * Nat.card (ZMod 4)) ∧
    Nat.card {p : ZMod 4 × ZMod 4 // S p} =
      1 * Nat.card (ZMod 4) + Nat.card {b : ZMod 4 // X b} * 1 := by
  dsimp only
  have h1 : Nat.card {b : ZMod 4 // ¬ b ≠ 0} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have h2 : ∀ b : ZMod 4, b ≠ 0 → Nat.card {a : ZMod 4 // a = b} = 1 := by
    intro b _
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  have h3 : Nat.card {p : ZMod 4 × ZMod 4 // p.2 = 0 ∨ p.1 = p.2} = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have h4 : Nat.card {b : ZMod 4 // b ≠ 0} = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hZ : Nat.card (ZMod 4) = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h3, hZ]
    norm_num
  · rw [h3, hZ, h4]

end PaperLib.Nat

end TwoRegimeNat
