/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArtinPrimitiveRoot.OrderReciprocalSum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# The Murty--Srinivasan Criterion for Artin's Primitive Root Conjecture

Formalizes the Murty--Srinivasan sufficient condition for Artin's primitive root conjecture:
if `a : ℤ` satisfies `a ≠ -1` and `¬ IsSquare a`, and the order-reciprocal summatory function
satisfies
$$S_a(x) := \sum_{\substack{p < x \\ p \nmid a}} \frac{1}{\mathrm{ord}_p(a)} = O(x^{1/4})$$
as $x \to \infty$, then `a` is a primitive root modulo infinitely many prime numbers
(`Int.IsArtinPrimitiveRoot a`).

The first section establishes unconditional safe-prime base cases (`p = 2q + 1` with `q` prime)
and hypothesis-sharpness witnesses (`a = 0`, `a = ±1`) strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The second section isolates the deep analytic
sieve theorem `Int.murtySrinivasan_isArtinPrimitiveRoot` (M. R. Murty and S. Srinivasan,
*Some remarks on Artin's conjecture*, Canad. Math. Bull. 30 (1987), no. 1, 80--85) as a
canonical `megatheorem` together with its `@[megatheorem_corollary]` consequences.

## Main declarations

- Unmarked standard-Lean-axioms base cases and sharpness witnesses:
  `Int.orderOf_zmod_eq_sub_one_of_safe_prime`, `Int.orderOf_two_zmod_eleven`,
  `Int.isArtinPrimitiveRoot_of_infinite_safe_primes`,
  `Int.not_murtySrinivasan_without_not_isSquare`,
  `Int.not_murtySrinivasan_premise_at_neg_one_and_one`.
- Published external pillar and `@[megatheorem_corollary]` consequences:
  `Int.murtySrinivasan_isArtinPrimitiveRoot`, `Int.murtySrinivasan_isArtinPrimitiveRoot_of_rpow`,
  `Int.murtySrinivasan_isArtinPrimitiveRoot_of_one_lt`,
  `Int.artinPrimitiveRootConjecture_of_forall_artinOrderRecipSum_isBigO`.
-/

public section

namespace Int

open Asymptotics Filter

/-! ### 1. Safe-Prime Base Cases and Hypothesis Sharpness (Standard Lean Axioms) -/

/-- **Safe-prime primitive-root criterion**: if `p = 2 * q + 1` is prime with `q` prime, and
`a : ℤ` satisfies `(a : ZMod p) ≠ -1` and `¬ IsSquare (a : ZMod p)`, then `a` has multiplicative
order `p - 1` modulo `p` (i.e., `a` is a primitive root modulo `p`). -/
theorem orderOf_zmod_eq_sub_one_of_safe_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p = 2 * q + 1) {a : ℤ} (ha_neg : (a : ZMod p) ≠ -1)
    (hnsq : ¬ IsSquare (a : ZMod p)) :
    orderOf (a : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hd
    apply hnsq
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd]
    exact IsSquare.zero
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ha_ne1 : (a : ZMod p) ≠ 1 := fun h1 ↦ hnsq (h1 ▸ IsSquare.one)
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
  refine (ZMod.orderOf_intCast_eq_sub_one_iff hp a).mpr ⟨hpa, hpow, fun l hl hl_dvd ↦ ?_⟩
  have hp_sub : p - 1 = 2 * q := by omega
  rw [hp_sub] at hl_dvd ⊢
  rcases hl.dvd_mul.mp hl_dvd with hl2 | hlq
  · have hl_eq : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hl2
    rw [hl_eq, Nat.mul_div_right q (by decide)]
    intro haq
    rcases eq_or_ne q 2 with rfl | hq2
    · have hmul : ((a : ZMod p) - 1) * ((a : ZMod p) + 1) = 0 := by
        linear_combination haq
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact ha_ne1 (sub_eq_zero.mp h0)
      · exact ha_neg (eq_neg_of_add_eq_zero_left h0)
    · obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
      have hq_succ : q + 1 = 2 * (k + 1) := by omega
      apply hnsq
      refine ⟨(a : ZMod p) ^ (k + 1), ?_⟩
      calc
        (a : ZMod p) = (a : ZMod p) ^ q * (a : ZMod p) := by rw [haq, one_mul]
        _ = (a : ZMod p) ^ (q + 1) := (pow_succ (a : ZMod p) q).symm
        _ = (a : ZMod p) ^ (2 * (k + 1)) := by rw [hq_succ]
        _ = (a : ZMod p) ^ ((k + 1) + (k + 1)) := by rw [two_mul]
        _ = (a : ZMod p) ^ (k + 1) * (a : ZMod p) ^ (k + 1) := pow_add _ _ _
  · have hl_eq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq
    rw [hl_eq, Nat.mul_div_cancel _ hq.pos]
    intro hsq_eq
    have hmul : ((a : ZMod p) - 1) * ((a : ZMod p) + 1) = 0 := by
      linear_combination hsq_eq
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact ha_ne1 (sub_eq_zero.mp h0)
    · exact ha_neg (eq_neg_of_add_eq_zero_left h0)

/-- Concrete safe-prime base case (`p = 11 = 2 * 5 + 1`, `a = 2`):
`orderOf ((2 : ℤ) : ZMod 11) = 11 - 1`, proved directly under standard Lean axioms. -/
theorem orderOf_two_zmod_eleven : orderOf ((2 : ℤ) : ZMod 11) = 11 - 1 := by
  have hp11 : Nat.Prime 11 := by norm_num
  have hq5 : Nat.Prime 5 := by norm_num
  have hnsq : ¬ IsSquare ((2 : ℤ) : ZMod 11) := by
    have : Fact (Nat.Prime 11) := ⟨hp11⟩
    refine ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp ?_
    rw [jacobiSym.at_two ⟨5, by norm_num⟩, ZMod.χ₈_nat_eq_if_mod_eight]
    simp
  exact orderOf_zmod_eq_sub_one_of_safe_prime hp11 hq5 rfl (by decide) hnsq

/-- Conditional infinitude from safe primes: if there are infinitely many safe primes
`p = 2 * q + 1` modulo which `a ≢ -1` and `a` is a quadratic nonresidue, then
`Int.IsArtinPrimitiveRoot a` holds unconditionally under standard Lean axioms. -/
theorem isArtinPrimitiveRoot_of_infinite_safe_primes {a : ℤ}
    (hinf : {p : ℕ | ∃ q : ℕ, q.Prime ∧ p = 2 * q + 1 ∧ p.Prime ∧
      (a : ZMod p) ≠ -1 ∧ ¬ IsSquare (a : ZMod p)}.Infinite) :
    IsArtinPrimitiveRoot a := by
  rw [isArtinPrimitiveRoot_iff]
  refine hinf.mono ?_
  rintro p ⟨q, hq, hpq, hp, hneg, hnsq⟩
  exact ⟨hp, orderOf_zmod_eq_sub_one_of_safe_prime hp hq hpq hneg hnsq⟩

/-- **Sharpness of `¬ IsSquare a`**: dropping the hypothesis `¬ IsSquare a` renders the
Murty--Srinivasan conclusion false even when `a ≠ -1`, as witnessed by `a = 0` where
`artinOrderRecipSum 0 =O[Filter.atTop] (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))` holds trivially yet
`¬ Int.IsArtinPrimitiveRoot 0`. -/
theorem not_murtySrinivasan_without_not_isSquare :
    ∃ a : ℤ, a ≠ -1 ∧
      ((fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) ∧
      ¬ IsArtinPrimitiveRoot a := by
  refine ⟨0, by omega, ?_, not_isArtinPrimitiveRoot_zero⟩
  refine Asymptotics.isBigO_iff.mpr ⟨0, Filter.Eventually.of_forall fun x ↦ ?_⟩
  simp

/-- **Failure of `O(x ^ (1 / 4))` growth and primitivity at `a = ±1`**: neither `a = -1` nor
`a = 1` satisfies the `O(x ^ (1 / 4))` growth bound or `Int.IsArtinPrimitiveRoot`. -/
theorem not_murtySrinivasan_premise_at_neg_one_and_one :
    ¬ ((fun x : ℝ ↦ artinOrderRecipSum (-1) x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) ∧
      ¬ ((fun x : ℝ ↦ artinOrderRecipSum 1 x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) ∧
      ¬ IsArtinPrimitiveRoot (-1) ∧ ¬ IsArtinPrimitiveRoot 1 :=
  ⟨not_artinOrderRecipSum_isBigO_quarter_neg_one,
    not_artinOrderRecipSum_isBigO_quarter_one,
    not_isArtinPrimitiveRoot_neg_one, not_isArtinPrimitiveRoot_one⟩

/-! ### 2. Murty--Srinivasan Criterion (`megatheorem`) and Corollaries -/

/-- **Murty--Srinivasan Criterion** (M. R. Murty and S. Srinivasan, *Some remarks on Artin's
conjecture*, Canad. Math. Bull. 30 (1987), no. 1, 80--85): if `a : ℤ` satisfies `a ≠ -1` and
`¬ IsSquare a`, and the order-reciprocal sum satisfies
`∑_{p < x, p ∤ a} 1 / ord_p(a) = O(x ^ (1 / 4))` as `x → ∞`, then `a` is a primitive root modulo
infinitely many prime numbers. -/
megatheorem murtySrinivasan_isArtinPrimitiveRoot {a : ℤ} (ha₁ : a ≠ -1) (ha₂ : ¬ IsSquare a)
    (hS : (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) :
    IsArtinPrimitiveRoot a

/-- Sub-quarter exponent corollary of `Int.murtySrinivasan_isArtinPrimitiveRoot`: if `a ≠ -1`,
`¬ IsSquare a`, and `artinOrderRecipSum a x = O(x ^ ε)` for some `ε ≤ 1 / 4`, then
`Int.IsArtinPrimitiveRoot a`. -/
@[megatheorem_corollary]
theorem murtySrinivasan_isArtinPrimitiveRoot_of_rpow {a : ℤ} (ha₁ : a ≠ -1) (ha₂ : ¬ IsSquare a)
    {ε : ℝ} (hε : ε ≤ 1 / 4)
    (hS : (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop] (fun x : ℝ ↦ x ^ ε)) :
    IsArtinPrimitiveRoot a := by
  refine murtySrinivasan_isArtinPrimitiveRoot ha₁ ha₂ (hS.trans ?_)
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0 ε),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hx1 hε

/-- Positive non-square base specialization (`1 < a`) of `Int.murtySrinivasan_isArtinPrimitiveRoot`.
-/
@[megatheorem_corollary]
theorem murtySrinivasan_isArtinPrimitiveRoot_of_one_lt {a : ℤ} (ha : 1 < a) (ha₂ : ¬ IsSquare a)
    (hS : (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) :
    IsArtinPrimitiveRoot a :=
  murtySrinivasan_isArtinPrimitiveRoot (by omega) ha₂ hS

/-- Reduction of `Int.ArtinPrimitiveRootConjecture` to the uniform `O(x ^ (1 / 4))`
Murty--Srinivasan estimate across all non-square integers `a ≠ -1`. -/
@[megatheorem_corollary]
theorem artinPrimitiveRootConjecture_of_forall_artinOrderRecipSum_isBigO
    (h : ∀ a : ℤ, a ≠ -1 → ¬ IsSquare a →
      (fun x : ℝ ↦ artinOrderRecipSum a x) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4))) :
    ArtinPrimitiveRootConjecture :=
  fun a ha₁ ha₂ ↦ murtySrinivasan_isArtinPrimitiveRoot ha₁ ha₂ (h a ha₁ ha₂)

end Int
