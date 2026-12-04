module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Data.Fintype.Subtype
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Moment, Markov, and Paley–Zygmund Inequalities on Finite Types

This file develops division-free first-moment (Markov and reverse Markov) inequalities, centered
second-moment identities, Chebyshev's inequality, support Cauchy–Schwarz, and Paley–Zygmund lower
tail bounds for functions on a finite type `α`.

All cardinalities of level sets `{x : α // p x}` are expressed via `Nat.card` so that statements
require zero `DecidablePred` assumptions, and all inequalities are stated in multiplicative form
over ordered additive monoids, ordered semirings, or ordered rings so that division by zero never
arises.

## Main declarations

* `Fintype.card_subtype_nsmul_le_sum`: additive-monoid Markov inequality
  `Nat.card {x : α // t ≤ f x} • t ≤ ∑ x, f x` for nonnegative `f`.
* `Fintype.card_subtype_mul_le_sum`: ordered-semiring Markov inequality
  `(Nat.card {x : α // t ≤ f x} : R) * t ≤ ∑ x, f x` for nonnegative `f`.
* `Fintype.sum_le_card_subtype_gt_nsmul_add_card_subtype_le_nsmul`: additive-monoid reverse Markov
  upper bound `∑ x, f x ≤ Nat.card {x // t < f x} • B + Nat.card {x // f x ≤ t} • t`.
* `Fintype.sum_le_card_subtype_gt_mul_add_card_mul`: ordered-semiring reverse Markov inequality
  `∑ x, f x ≤ (Nat.card {x // t < f x} : R) * B + (Fintype.card α : R) * t` for `0 ≤ t`.
* `Fintype.sum_sub_card_mul_le_card_subtype_gt_mul`: sharp ordered-ring reverse Markov inequality
  `∑ x, f x - (Fintype.card α : R) * t ≤ (Nat.card {x // t < f x} : R) * (B - t)`.
* `Fintype.sum_card_mul_sub_sq`: division-free centered second-moment identity
  `∑ x, (card α * f x - ∑ y, f y) ^ 2 = card α * (card α * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2)`.
* `Fintype.sum_sum_sub_sq`: pairwise squared-difference identity
  `∑ x, ∑ y, (f x - f y) ^ 2 = 2 * (card α * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2)`.
* `Fintype.card_subtype_le_abs_mul_sq_le_sum_sq`: uncentered Chebyshev inequality on a finite type.
* `Fintype.card_subtype_le_abs_sub_mul_sq_le`: Chebyshev inequality centered at an arbitrary shift.
* `Fintype.card_subtype_le_abs_card_mul_sub_sum_mul_sq_le`: division-free empirical-mean Chebyshev
  variance inequality on a finite type.
* `Fintype.sq_sum_le_card_subtype_ne_zero_mul_sum_sq`: support Cauchy–Schwarz inequality
  `(∑ x, f x) ^ 2 ≤ (Nat.card {x // f x ≠ 0} : R) * ∑ x, f x ^ 2`.
* `Fintype.sq_sum_sub_card_mul_le_card_subtype_lt_mul_sum_sq`: additive-threshold Paley–Zygmund
  inequality `(∑ x, f x - card α * t) ^ 2 ≤ (Nat.card {x // t < f x} : R) * ∑ x, f x ^ 2`.
* `Fintype.mul_sq_sum_le_card_subtype_lt_mul_sum_sq`: strict multiplicative Paley–Zygmund
  inequality `(1 - θ) ^ 2 * (∑ x, f x) ^ 2 ≤ Nat.card {θ * ∑ f < card α * f x} * ∑ x, f x ^ 2`.
* `Fintype.mul_sq_sum_le_card_subtype_le_mul_sum_sq`: non-strict multiplicative Paley–Zygmund
  inequality `(1 - θ) ^ 2 * (∑ x, f x) ^ 2 ≤ Nat.card {θ * ∑ f ≤ card α * f x} * ∑ x, f x ^ 2`.
* `Fintype.card_subtype_mul_eq_sum_of_zero_or_eq`,
  `Fintype.sum_sub_card_mul_eq_card_subtype_gt_mul_of_eq_or_eq`,
  `Fintype.paleyZygmund_support_cauchySchwarz_zmod4_witness`: sharpness equality theorems and
  concrete `ZMod 4 → ℚ` non-vacuity witness across the moment hierarchy.
-/

public section

namespace Fintype

/-! ### First-moment (Markov and reverse Markov) inequalities -/

section OrderedAddCommMonoid

variable {α M : Type*} [Fintype α] [AddCommMonoid M]

/-- **Markov's inequality** on a finite type with values in a partially ordered additive
commutative monoid: for a pointwise nonnegative function `f : α → M` and any threshold `t : M`,
the number of elements with `t ≤ f x` scalar-multiplied by `t` is at most `∑ x, f x`. -/
theorem card_subtype_nsmul_le_sum [PartialOrder M] [IsOrderedAddMonoid M]
    {f : α → M} {t : M} (hf : ∀ x, 0 ≤ f x) :
    Nat.card {x : α // t ≤ f x} • t ≤ ∑ x : α, f x := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.card_nsmul_le_sum _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).2).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hf x)

/-- **Reverse Markov inequality** on a finite type with values in a linearly ordered additive
commutative monoid: if `f x ≤ B` for every `x : α`, then for any threshold `t : M`, the sum of `f`
is bounded above by `Nat.card {x // t < f x} • B + Nat.card {x // f x ≤ t} • t`. -/
theorem sum_le_card_subtype_gt_nsmul_add_card_subtype_le_nsmul
    [LinearOrder M] [IsOrderedAddMonoid M] {f : α → M} {t B : M} (hB : ∀ x, f x ≤ B) :
    ∑ x : α, f x ≤ Nat.card {x : α // t < f x} • B + Nat.card {x : α // f x ≤ t} • t := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ t < f x) f]
  simp only [not_lt]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact add_le_add (Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ hB x)
    (Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ (Finset.mem_filter.mp hx).2)

end OrderedAddCommMonoid

section OrderedSemiring

variable {α R : Type*} [Fintype α] [Semiring R]

/-- **Markov's inequality** on a finite type with values in a partially ordered semiring: for a
pointwise nonnegative function `f : α → R` and any threshold `t : R`,
`(Nat.card {x : α // t ≤ f x} : R) * t ≤ ∑ x, f x`. -/
theorem card_subtype_mul_le_sum [PartialOrder R] [IsOrderedRing R]
    {f : α → R} {t : R} (hf : ∀ x, 0 ≤ f x) :
    (Nat.card {x : α // t ≤ f x} : R) * t ≤ ∑ x : α, f x := by
  simpa only [nsmul_eq_mul] using card_subtype_nsmul_le_sum hf

/-- **Reverse Markov inequality** on a finite type with values in a linearly ordered semiring: if
`0 ≤ t` and `f x ≤ B` for all `x : α`, then
`∑ x, f x ≤ (Nat.card {x // t < f x} : R) * B + (Fintype.card α : R) * t`. -/
theorem sum_le_card_subtype_gt_mul_add_card_mul [LinearOrder R] [IsOrderedRing R]
    {f : α → R} {t B : R} (ht : 0 ≤ t) (hB : ∀ x, f x ≤ B) :
    ∑ x : α, f x ≤ (Nat.card {x : α // t < f x} : R) * B + (Fintype.card α : R) * t := by
  have hle : Nat.card {x : α // f x ≤ t} ≤ Fintype.card α :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      (Nat.card_eq_fintype_card (α := α))
  calc ∑ x : α, f x
      ≤ (Nat.card {x : α // t < f x} : R) * B + (Nat.card {x : α // f x ≤ t} : R) * t := by
        simpa only [nsmul_eq_mul] using sum_le_card_subtype_gt_nsmul_add_card_subtype_le_nsmul hB
    _ ≤ (Nat.card {x : α // t < f x} : R) * B + (Fintype.card α : R) * t := by
        simpa only [nsmul_eq_mul] using add_le_add le_rfl (nsmul_le_nsmul_left ht hle)

end OrderedSemiring

section OrderedRing

variable {α R : Type*} [Fintype α] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Sharp **reverse Markov inequality** on a finite type with values in a linearly ordered ring:
if `f x ≤ B` for every `x : α`, then for any threshold `t : R`,
`∑ x, f x - (Fintype.card α : R) * t ≤ (Nat.card {x // t < f x} : R) * (B - t)`. -/
theorem sum_sub_card_mul_le_card_subtype_gt_mul {f : α → R} {t B : R} (hB : ∀ x, f x ≤ B) :
    ∑ x : α, f x - (Fintype.card α : R) * t ≤ (Nat.card {x : α // t < f x} : R) * (B - t) := by
  classical
  have hsum : ∑ x : α, f x - (Fintype.card α : R) * t = ∑ x : α, (f x - t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ t < f x),
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul]
  have h₁ : ∑ x ∈ Finset.univ.filter (fun x ↦ t < f x), (f x - t) ≤
      (Finset.univ.filter (fun x ↦ t < f x)).card • (B - t) :=
    Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ sub_le_sub_right (hB x) t
  have h₂ : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ t < f x), (f x - t) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ sub_nonpos.mpr (le_of_not_gt (Finset.mem_filter.mp hx).2)
  simpa only [add_zero] using add_le_add h₁ h₂

/-! ### Second-moment identities, Chebyshev's inequality, and support Cauchy–Schwarz -/

/-- Uncentered **Chebyshev inequality** on a finite type with values in a linearly ordered ring:
for any `f : α → R` and `0 ≤ t`, `(Nat.card {x : α // t ≤ |f x|} : R) * t ^ 2 ≤ ∑ x, f x ^ 2`. -/
theorem card_subtype_le_abs_mul_sq_le_sum_sq (f : α → R) {t : R} (ht : 0 ≤ t) :
    (Nat.card {x : α // t ≤ |f x|} : R) * t ^ 2 ≤ ∑ x : α, f x ^ 2 := by
  have hsub : Nat.card {x : α // t ≤ |f x|} ≤ Nat.card {x : α // t ^ 2 ≤ f x ^ 2} :=
    Finite.card_subtype_mono fun x hx ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ ht hx 2
  have hmul : (Nat.card {x : α // t ≤ |f x|} : R) * t ^ 2 ≤
      (Nat.card {x : α // t ^ 2 ≤ f x ^ 2} : R) * t ^ 2 := by
    simpa only [nsmul_eq_mul] using nsmul_le_nsmul_left (sq_nonneg t) hsub
  exact hmul.trans (card_subtype_mul_le_sum fun x ↦ sq_nonneg (f x))

/-- Shifted **Chebyshev inequality** on a finite type with values in a linearly ordered ring:
for any `f : α → R`, center `μ : R`, and `0 ≤ t`,
`(Nat.card {x : α // t ≤ |f x - μ|} : R) * t ^ 2 ≤ ∑ x, (f x - μ) ^ 2`. -/
theorem card_subtype_le_abs_sub_mul_sq_le (f : α → R) (μ : R) {t : R} (ht : 0 ≤ t) :
    (Nat.card {x : α // t ≤ |f x - μ|} : R) * t ^ 2 ≤ ∑ x : α, (f x - μ) ^ 2 :=
  card_subtype_le_abs_mul_sq_le_sum_sq (fun x ↦ f x - μ) ht

end OrderedRing

section CommRing

variable {α R : Type*} [Fintype α] [CommRing R]

/-- Division-free centered second-moment identity on a finite type over a commutative ring:
`∑ x, (card α * f x - ∑ y, f y) ^ 2 = card α * (card α * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2)`. -/
theorem sum_card_mul_sub_sq (f : α → R) :
    ∑ x : α, ((Fintype.card α : R) * f x - ∑ y : α, f y) ^ 2 =
      (Fintype.card α : R) * ((Fintype.card α : R) * ∑ x : α, f x ^ 2 - (∑ x : α, f x) ^ 2) := by
  simp_rw [sub_sq, mul_pow, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Pairwise squared-difference identity (Lagrange's variance identity) on a finite type over a
commutative ring: `∑ x, ∑ y, (f x - f y) ^ 2 = 2 * (card α * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2)`. -/
theorem sum_sum_sub_sq (f : α → R) :
    ∑ x : α, ∑ y : α, (f x - f y) ^ 2 =
      2 * ((Fintype.card α : R) * ∑ x : α, f x ^ 2 - (∑ x : α, f x) ^ 2) := by
  simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Division-free empirical-mean **Chebyshev variance inequality** on a finite type over a
linearly ordered commutative ring: for any `f : α → R` and `0 ≤ t`,
`Nat.card {x // t ≤ |card α * f x - ∑ y, f y|} * t ^ 2` is bounded above by
`card α * (card α * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2)`. -/
theorem card_subtype_le_abs_card_mul_sub_sum_mul_sq_le [LinearOrder R] [IsOrderedRing R]
    (f : α → R) {t : R} (ht : 0 ≤ t) :
    (Nat.card {x : α // t ≤ |(Fintype.card α : R) * f x - ∑ y : α, f y|} : R) * t ^ 2 ≤
      (Fintype.card α : R) *
        ((Fintype.card α : R) * ∑ x : α, f x ^ 2 - (∑ x : α, f x) ^ 2) :=
  (card_subtype_le_abs_sub_mul_sq_le (fun x ↦ (Fintype.card α : R) * f x)
    (∑ y : α, f y) ht).trans_eq (sum_card_mul_sub_sq f)

end CommRing

section SupportCauchySchwarz

/-- **Support Cauchy–Schwarz inequality** on a finite type: in a linearly ordered strict semiring
with `ExistsAddOfLE`, the square of `∑ x, f x` is bounded above by the cardinality of the support
`{x : α // f x ≠ 0}` times `∑ x, f x ^ 2`. -/
theorem sq_sum_le_card_subtype_ne_zero_mul_sum_sq {α R : Type*} [Fintype α]
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] (f : α → R) :
    (∑ x : α, f x) ^ 2 ≤ (Nat.card {x : α // f x ≠ 0} : R) * ∑ x : α, f x ^ 2 := by
  classical
  have hsum : ∑ x : α, f x = ∑ x ∈ Finset.univ.filter (fun x ↦ f x ≠ 0), f x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · exact not_not.mp hx
  rw [hsum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ sq_nonneg (f x))
    (Nat.cast_nonneg _))

end SupportCauchySchwarz

/-! ### Paley–Zygmund lower tail inequalities -/

section PaleyZygmund

/-- Additive-threshold **Paley–Zygmund inequality** on a finite type over a linearly ordered strict
ring: if `0 ≤ t` and `(Fintype.card α : R) * t ≤ ∑ x, f x`, then
`(∑ x, f x - (Fintype.card α : R) * t) ^ 2 ≤ (Nat.card {x // t < f x} : R) * ∑ x, f x ^ 2`. -/
theorem sq_sum_sub_card_mul_le_card_subtype_lt_mul_sum_sq {α R : Type*} [Fintype α]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {f : α → R} {t : R} (ht₀ : 0 ≤ t) (ht : (Fintype.card α : R) * t ≤ ∑ x : α, f x) :
    (∑ x : α, f x - (Fintype.card α : R) * t) ^ 2 ≤
      (Nat.card {x : α // t < f x} : R) * ∑ x : α, f x ^ 2 := by
  classical
  let s := Finset.univ.filter (fun x : α ↦ t < f x)
  have hcompl : ∑ x ∈ Finset.univ.filter (fun x : α ↦ ¬ t < f x), f x ≤
      (Fintype.card α : R) * t := by
    calc ∑ x ∈ Finset.univ.filter (fun x : α ↦ ¬ t < f x), f x
        ≤ (Finset.univ.filter (fun x : α ↦ ¬ t < f x)).card • t :=
          Finset.sum_le_card_nsmul _ _ _ fun x hx ↦ le_of_not_gt (Finset.mem_filter.mp hx).2
      _ = ((Finset.univ.filter (fun x : α ↦ ¬ t < f x)).card : R) * t := nsmul_eq_mul _ _
      _ ≤ (Fintype.card α : R) * t := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ht₀
  have hsub : ∑ x : α, f x - (Fintype.card α : R) * t ≤ ∑ x ∈ s, f x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ t < f x) f]
    exact sub_le_iff_le_add.mpr (add_le_add le_rfl hcompl)
  calc (∑ x : α, f x - (Fintype.card α : R) * t) ^ 2
      ≤ (∑ x ∈ s, f x) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr ht) hsub 2
    _ ≤ (s.card : R) * ∑ x ∈ s, f x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (Nat.card {x : α // t < f x} : R) * ∑ x : α, f x ^ 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun x _ _ ↦ sq_nonneg (f x))
          (Nat.cast_nonneg _)

/-- Strict multiplicative **Paley–Zygmund inequality** on a finite type over a linearly ordered
strict commutative ring: for any nonnegative `f : α → R` and `θ ∈ [0, 1]`,
`(1 - θ) ^ 2 * (∑ x, f x) ^ 2` is bounded above by
`(Nat.card {x : α // θ * ∑ y, f y < (Fintype.card α : R) * f x} : R) * ∑ x, f x ^ 2`. -/
theorem mul_sq_sum_le_card_subtype_lt_mul_sum_sq {α R : Type*} [Fintype α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {f : α → R} {θ : R} (hf : ∀ x, 0 ≤ f x) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) ^ 2 * (∑ x : α, f x) ^ 2 ≤
      (Nat.card {x : α // θ * ∑ y : α, f y < (Fintype.card α : R) * f x} : R) *
        ∑ x : α, f x ^ 2 := by
  obtain hα | hα := isEmpty_or_nonempty α
  · simp
  have hN : (0 : R) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hS : 0 ≤ ∑ x : α, f x := Finset.sum_nonneg fun x _ ↦ hf x
  have hscaled := sq_sum_sub_card_mul_le_card_subtype_lt_mul_sum_sq
    (f := fun x ↦ (Fintype.card α : R) * f x) (t := θ * ∑ y : α, f y)
    (mul_nonneg hθ₀ hS) (by
      rw [← Finset.mul_sum]
      calc (Fintype.card α : R) * (θ * ∑ x : α, f x)
          = θ * ((Fintype.card α : R) * ∑ x : α, f x) := by ring
        _ ≤ 1 * ((Fintype.card α : R) * ∑ x : α, f x) :=
            mul_le_mul_of_nonneg_right hθ₁ (mul_nonneg hN.le hS)
        _ = (Fintype.card α : R) * ∑ x : α, f x := one_mul _)
  have hLHS : (∑ x : α, (Fintype.card α : R) * f x -
      (Fintype.card α : R) * (θ * ∑ y : α, f y)) ^ 2 =
      (Fintype.card α : R) ^ 2 * ((1 - θ) ^ 2 * (∑ x : α, f x) ^ 2) := by
    rw [← Finset.mul_sum]
    ring
  have hRHS : (Nat.card {x : α // θ * ∑ y : α, f y < (Fintype.card α : R) * f x} : R) *
      ∑ x : α, ((Fintype.card α : R) * f x) ^ 2 =
      (Fintype.card α : R) ^ 2 *
        ((Nat.card {x : α // θ * ∑ y : α, f y < (Fintype.card α : R) * f x} : R) *
          ∑ x : α, f x ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [hLHS, hRHS] at hscaled
  exact le_of_mul_le_mul_left hscaled (pow_pos hN 2)

/-- Non-strict multiplicative **Paley–Zygmund inequality** on a finite type over a linearly ordered
strict commutative ring: for any nonnegative `f : α → R` and `θ ∈ [0, 1]`,
`(1 - θ) ^ 2 * (∑ x, f x) ^ 2` is bounded above by
`(Nat.card {x : α // θ * ∑ y, f y ≤ (Fintype.card α : R) * f x} : R) * ∑ x, f x ^ 2`. -/
theorem mul_sq_sum_le_card_subtype_le_mul_sum_sq {α R : Type*} [Fintype α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {f : α → R} {θ : R} (hf : ∀ x, 0 ≤ f x) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (1 - θ) ^ 2 * (∑ x : α, f x) ^ 2 ≤
      (Nat.card {x : α // θ * ∑ y : α, f y ≤ (Fintype.card α : R) * f x} : R) *
        ∑ x : α, f x ^ 2 := by
  have hsub : (Nat.card {x : α // θ * ∑ y : α, f y < (Fintype.card α : R) * f x} : R) ≤
      Nat.card {x : α // θ * ∑ y : α, f y ≤ (Fintype.card α : R) * f x} :=
    Nat.cast_le.mpr (Finite.card_subtype_mono fun _ ↦ le_of_lt)
  exact (mul_sq_sum_le_card_subtype_lt_mul_sum_sq hf hθ₀ hθ₁).trans
    (mul_le_mul_of_nonneg_right hsub (Finset.sum_nonneg fun x _ ↦ sq_nonneg (f x)))

end PaleyZygmund

/-! ### Sharpness and non-vacuity witnesses -/

section Sharpness

/-- Sharpness of Markov's inequality on two-valued `{0, t}` functions: if `0 ≤ t` and `f x` takes
only the values `0` and `t`, then `(Nat.card {x : α // t ≤ f x} : R) * t = ∑ x, f x`. -/
theorem card_subtype_mul_eq_sum_of_zero_or_eq {α R : Type*} [Fintype α]
    [Semiring R] [PartialOrder R]
    {f : α → R} {t : R} (ht : 0 ≤ t) (hf : ∀ x, f x = 0 ∨ f x = t) :
    (Nat.card {x : α // t ≤ f x} : R) * t = ∑ x : α, f x := by
  classical
  rcases ht.eq_or_lt with rfl | ht
  · have hzero : ∀ x, f x = 0 := fun x ↦ (hf x).elim id id
    simp [hzero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ t ≤ f x) f]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : α ↦ t ≤ f x), t =
      ∑ x ∈ Finset.univ.filter (fun x : α ↦ t ≤ f x), f x :=
    Finset.sum_congr rfl fun x hx ↦ by
      rcases hf x with h0 | hEq
      · exfalso
        exact ht.not_ge (h0 ▸ (Finset.mem_filter.mp hx).2)
      · exact hEq.symm
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : α ↦ ¬ t ≤ f x), f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases hf x with h0 | hEq
      · exact h0
      · exfalso
        exact (Finset.mem_filter.mp hx).2 hEq.ge
  rw [h1, h2, add_zero]

/-- Sharpness of the ordered-ring reverse Markov inequality on two-valued `{t, B}` functions: if
`t < B` and `f x` takes only the values `t` and `B`, then
`∑ x, f x - (Fintype.card α : R) * t = (Nat.card {x : α // t < f x} : R) * (B - t)`. -/
theorem sum_sub_card_mul_eq_card_subtype_gt_mul_of_eq_or_eq {α R : Type*} [Fintype α]
    [Ring R] [PartialOrder R]
    {f : α → R} {t B : R} (htB : t < B) (hf : ∀ x, f x = t ∨ f x = B) :
    ∑ x : α, f x - (Fintype.card α : R) * t = (Nat.card {x : α // t < f x} : R) * (B - t) := by
  classical
  have hsum : ∑ x : α, f x - (Fintype.card α : R) * t = ∑ x : α, (f x - t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ t < f x),
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← nsmul_eq_mul, ← Finset.sum_const]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : α ↦ t < f x), (f x - t) =
      ∑ x ∈ Finset.univ.filter (fun x : α ↦ t < f x), (B - t) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rcases hf x with hEq | hEq
      · exfalso
        exact (Finset.mem_filter.mp hx).2.ne hEq.symm
      · rw [hEq]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : α ↦ ¬ t < f x), (f x - t) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases hf x with hEq | hEq
      · rw [hEq, sub_self]
      · exfalso
        exact (Finset.mem_filter.mp hx).2 (hEq ▸ htB)
  rw [h1, h2, add_zero]

/-- Concrete non-vacuity and sharpness witness on `ZMod 4 → ℚ`: for `g(0) = g(1) = 2` and
`g(2) = g(3) = 0`, we have `∑ g = 4`, `∑ g ^ 2 = 8`, superlevel cardinality `2` at `θ = 1 / 2`,
strict Paley–Zygmund satisfaction `4 ≤ 16`, and exact support Cauchy–Schwarz equality
`(∑ g) ^ 2 = 2 * ∑ g ^ 2`. -/
theorem paleyZygmund_support_cauchySchwarz_zmod4_witness :
    let g : ZMod 4 → ℚ := fun x ↦ if x = 0 ∨ x = 1 then 2 else 0
    (∑ x : ZMod 4, g x) = 4 ∧
    (∑ x : ZMod 4, g x ^ 2) = 8 ∧
    Nat.card {x : ZMod 4 // (1 / 2 : ℚ) * ∑ y : ZMod 4, g y < (Fintype.card (ZMod 4) : ℚ) * g x} =
      2 ∧
    (1 - (1 / 2 : ℚ)) ^ 2 * (∑ x : ZMod 4, g x) ^ 2 ≤
      (Nat.card {x : ZMod 4 //
        (1 / 2 : ℚ) * ∑ y : ZMod 4, g y < (Fintype.card (ZMod 4) : ℚ) * g x} : ℚ) *
        ∑ x : ZMod 4, g x ^ 2 ∧
    (∑ x : ZMod 4, g x) ^ 2 = (Nat.card {x : ZMod 4 // g x ≠ 0} : ℚ) * ∑ x : ZMod 4, g x ^ 2 := by
  dsimp only
  have h01 : (Finset.univ.filter fun x : ZMod 4 ↦ x = 0 ∨ x = 1).card = 2 := by decide
  have hsum : (∑ x : ZMod 4, (if x = 0 ∨ x = 1 then (2 : ℚ) else 0)) = 4 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, h01]
    norm_num
  have hsq : (∑ x : ZMod 4, (if x = 0 ∨ x = 1 then (2 : ℚ) else 0) ^ 2) = 8 := by
    have hfun : ∀ x : ZMod 4,
        (if x = 0 ∨ x = 1 then (2 : ℚ) else 0) ^ 2 = if x = 0 ∨ x = 1 then (4 : ℚ) else 0 := by
      intro x
      split_ifs <;> norm_num
    simp_rw [hfun]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, h01]
    norm_num
  have hsup : Nat.card {x : ZMod 4 //
      (1 / 2 : ℚ) * ∑ y : ZMod 4, (if y = 0 ∨ y = 1 then (2 : ℚ) else 0) <
        (Fintype.card (ZMod 4) : ℚ) * (if x = 0 ∨ x = 1 then (2 : ℚ) else 0)} = 2 := by
    have hcard : Fintype.card (ZMod 4) = 4 := by decide
    simp_rw [hsum, hcard]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : ZMod 4 ↦
        (1 / 2 : ℚ) * 4 < ((4 : ℕ) : ℚ) * (if x = 0 ∨ x = 1 then (2 : ℚ) else 0)) =
        Finset.univ.filter fun x : ZMod 4 ↦ x = 0 ∨ x = 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = 0 ∨ x = 1 <;> simp [hx]
      norm_num
    rw [hfilt, h01]
  have hsupp : Nat.card {x : ZMod 4 // (if x = 0 ∨ x = 1 then (2 : ℚ) else 0) ≠ 0} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun x : ZMod 4 ↦
        (if x = 0 ∨ x = 1 then (2 : ℚ) else 0) ≠ 0) =
        Finset.univ.filter fun x : ZMod 4 ↦ x = 0 ∨ x = 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = 0 ∨ x = 1 <;> simp [hx]
    rw [hfilt, h01]
  refine ⟨hsum, hsq, hsup, ?_, ?_⟩
  · rw [hsup, hsum, hsq]
    norm_num
  · rw [hsum, hsq, hsupp]
    norm_num

end Sharpness

end Fintype

end
