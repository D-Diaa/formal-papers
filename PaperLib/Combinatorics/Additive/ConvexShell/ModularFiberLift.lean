module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coprime Weight Reduction, Congruence Fiber Lifting, and Carry-Free Sumset Products

This module develops the modular reduction and carry-free product algebra underlying density bounds
for sets avoiding translation-invariant three-variable linear equations `u * x + v * y + w * z = 0`
with `u + v + w = 0` (following Ruzsa's framework for linear equations in sets of integers):

1. **Coprime weight reduction**: `AvoidsPairWeights S c₁ c₂` rules out nontrivial solutions to
   `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃`. Dividing by `Nat.gcd c₁ c₂` defines `coprimeLeftWeight` and
   `coprimeRightWeight`, compressing height bounds `L` to `L / gcd(c₁, c₂)` while preserving exact
   solution-set avoidance (`avoidsPairWeights_iff_coprime`).
2. **Zero-sum signed triple reduction**: every nonzero `u + v + w = 0` with `|u|, |v| ≤ L` reduces
   solutions `u * x + v * y + w * z = 0` to either a two-variable equality or a positive-weight star
   equation of height at most `L` (`zero_sum_triple_star_reduction`).
3. **Congruence fiber pigeonhole and affine lifting**: `modResidueFiber S q r` extracts a residue
   class with `#S ≤ q * #(modResidueFiber S q r)`, and `affineScaleShift q r` (`q ≠ 0`) preserves
   exact cardinality and `AvoidsPairWeights`.
4. **Carry-free sumset products**: `separatedSumsetLift step A B` multiplies cardinalities when
   `|a₁ - a₂| < step` on `A` and preserves `AvoidsPairWeights · c₁ c₂` under the sharp threshold
   `(c₁ + c₂) * (M - 1) < step` (`avoidsPairWeights_separatedSumsetLift`).

## Main declarations

* `AvoidsPairWeights`, `coprimeLeftWeight`, `coprimeRightWeight`, `coprime_reduced_weights`,
  `avoidsPairWeights_iff_coprime`: star avoidance and GCD-reduced coprime weights.
* `zero_sum_triple_star_reduction`, `zero_sum_triple_eq_of_coprime_avoidance`: exhaustive sign
  reduction of general zero-sum triples `u * x + v * y + w * z = 0`.
* `modResidueFiber`, `exists_modResidueFiber_card_ge`, `exists_modResidueFiber_real_card_ge`,
  `affineScaleShift`, `card_affineScaleShift`, `avoidsPairWeights_affineScaleShift_iff`: congruence
  fiber pigeonhole extraction and affine dilation invariance.
* `separatedSumsetLift`, `card_separatedSumsetLift_of_abs_sub_lt`,
  `avoidsPairWeights_separatedSumsetLift`, `iteratedSeparatedLift`: carry-free sumset tensor product
  and iterated power construction.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Additive.ConvexShell.ModularFiberLift

/-! ### 1. Pair-Weight Star Avoidance -/

section PairWeightAvoidance

/-- A finite integer set `S` avoids nontrivial solutions for the weight pair `(c₁, c₂)` if every
triple `(s₁, s₂, s₃) ∈ S³` satisfying `c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` is diagonal
(`s₁ = s₃` and `s₂ = s₃`). -/
def AvoidsPairWeights (S : Finset ℤ) (c₁ c₂ : ℕ) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
    (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ → s₁ = s₃ ∧ s₂ = s₃

/-- Definitional equality for `AvoidsPairWeights`. -/
lemma avoidsPairWeights_def (S : Finset ℤ) (c₁ c₂ : ℕ) :
    AvoidsPairWeights S c₁ c₂ =
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
        (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ → s₁ = s₃ ∧ s₂ = s₃) := rfl

/-- Logical characterization of `AvoidsPairWeights`. -/
lemma avoidsPairWeights_iff {S : Finset ℤ} {c₁ c₂ : ℕ} :
    AvoidsPairWeights S c₁ c₂ ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S,
        (c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ → s₁ = s₃ ∧ s₂ = s₃ := Iff.rfl

/-- The empty set avoids all weight pairs. -/
@[scoped simp]
lemma avoidsPairWeights_empty (c₁ c₂ : ℕ) : AvoidsPairWeights ∅ c₁ c₂ :=
  fun s₁ hs₁ ↦ (notMem_empty s₁ hs₁).elim

/-- Every singleton avoids all weight pairs. -/
@[scoped simp]
lemma avoidsPairWeights_singleton (a : ℤ) (c₁ c₂ : ℕ) : AvoidsPairWeights {a} c₁ c₂ := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ _
  rw [mem_singleton.mp hs₁, mem_singleton.mp hs₂, mem_singleton.mp hs₃]
  exact ⟨rfl, rfl⟩

/-- `AvoidsPairWeights` is hereditary under passing to subsets. -/
lemma AvoidsPairWeights.subset {S T : Finset ℤ} {c₁ c₂ : ℕ}
    (hT : AvoidsPairWeights T c₁ c₂) (hST : S ⊆ T) :
    AvoidsPairWeights S c₁ c₂ :=
  fun s₁ hs₁ s₂ hs₂ s₃ hs₃ heq ↦ hT s₁ (hST hs₁) s₂ (hST hs₂) s₃ (hST hs₃) heq

/-- Swapping `c₁` and `c₂` preserves `AvoidsPairWeights`. -/
lemma AvoidsPairWeights.symm_weights {S : Finset ℤ} {c₁ c₂ : ℕ}
    (h : AvoidsPairWeights S c₁ c₂) :
    AvoidsPairWeights S c₂ c₁ := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  have hswap : (c₁ : ℤ) * s₂ + (c₂ : ℤ) * s₁ = ((c₁ + c₂ : ℕ) : ℤ) * s₃ := by
    push_cast at heq ⊢
    linarith
  exact (h s₂ hs₂ s₁ hs₁ s₃ hs₃ hswap).symm

/-- `AvoidsPairWeights` is symmetric in the two weights `(c₁, c₂)`. -/
lemma avoidsPairWeights_comm {S : Finset ℤ} {c₁ c₂ : ℕ} :
    AvoidsPairWeights S c₁ c₂ ↔ AvoidsPairWeights S c₂ c₁ :=
  ⟨AvoidsPairWeights.symm_weights, AvoidsPairWeights.symm_weights⟩

/-- At equal unit weights `(1, 1)`, `AvoidsPairWeights S 1 1` coincides with avoidance of
nontrivial three-term arithmetic progressions `s₁ + s₂ = 2 * s₃`. -/
lemma avoidsPairWeights_one_one_iff {S : Finset ℤ} :
    AvoidsPairWeights S 1 1 ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  constructor
  · intro h s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    apply h s₁ hs₁ s₂ hs₂ s₃ hs₃
    push_cast
    linarith
  · intro h s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    apply h s₁ hs₁ s₂ hs₂ s₃ hs₃
    push_cast at heq
    linarith

/-- Any set of cardinality at most `1` avoids all weight pairs. -/
lemma avoidsPairWeights_of_card_le_one {S : Finset ℤ} (hS : #S ≤ 1) (c₁ c₂ : ℕ) :
    AvoidsPairWeights S c₁ c₂ :=
  fun s₁ hs₁ s₂ hs₂ s₃ hs₃ _ ↦ ⟨card_le_one.mp hS s₁ hs₁ s₃ hs₃, card_le_one.mp hS s₂ hs₂ s₃ hs₃⟩

/-- Every two-element integer set `{a, b}` avoids every pair of positive weights
`1 ≤ c₁` and `1 ≤ c₂`, because every element of `{a, b}` is an extreme point of `{a, b}`. -/
theorem avoidsPairWeights_pair {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (a b : ℤ) :
    AvoidsPairWeights {a, b} c₁ c₂ := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
  have hc₁z : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
  have hc₂z : (1 : ℤ) ≤ (c₂ : ℤ) := by exact_mod_cast hc₂
  have hdiff : (c₁ : ℤ) * (s₁ - s₃) + (c₂ : ℤ) * (s₂ - s₃) = 0 := by
    push_cast at heq
    linarith
  have hext : (s₃ ≤ s₁ ∧ s₃ ≤ s₂) ∨ (s₁ ≤ s₃ ∧ s₂ ≤ s₃) := by omega
  rcases hext with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

/-- Every finite integer set of cardinality at most `2` avoids every pair of positive weights
`1 ≤ c₁` and `1 ≤ c₂`. -/
theorem avoidsPairWeights_of_card_le_two {S : Finset ℤ} {c₁ c₂ : ℕ}
    (hS : #S ≤ 2) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) :
    AvoidsPairWeights S c₁ c₂ := by
  by_cases h1 : #S ≤ 1
  · exact avoidsPairWeights_of_card_le_one h1 c₁ c₂
  · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (show #S = 2 by omega)
    exact avoidsPairWeights_pair hc₁ hc₂ a b

/-- Sharpness of positivity in `avoidsPairWeights_of_card_le_two`: whenever `#S > 1`, `S` fails
`AvoidsPairWeights S c₁ 0` for every `c₁ : ℕ` because `s₂ ∈ S` is unconstrained when `c₂ = 0`. -/
lemma not_avoidsPairWeights_zero_right_of_one_lt_card {S : Finset ℤ}
    (hS : 1 < #S) (c₁ : ℕ) :
    ¬ AvoidsPairWeights S c₁ 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hS
  intro havoid
  have hrel : (c₁ : ℤ) * a + ((0 : ℕ) : ℤ) * b = ((c₁ + 0 : ℕ) : ℤ) * a := by
    push_cast
    ring
  exact hab (havoid a ha b hb a ha hrel).2.symm

end PairWeightAvoidance

/-! ### 2. Coprime Weight Reduction and Height Compression -/

section CoprimeWeightReduction

/-- Left weight reduced by the greatest common divisor `Nat.gcd c₁ c₂`. -/
def coprimeLeftWeight (c₁ c₂ : ℕ) : ℕ := c₁ / Nat.gcd c₁ c₂

/-- Right weight reduced by the greatest common divisor `Nat.gcd c₁ c₂`. -/
def coprimeRightWeight (c₁ c₂ : ℕ) : ℕ := c₂ / Nat.gcd c₁ c₂

/-- Definitional unfolding of `coprimeLeftWeight`. -/
lemma coprimeLeftWeight_def (c₁ c₂ : ℕ) : coprimeLeftWeight c₁ c₂ = c₁ / Nat.gcd c₁ c₂ := rfl

/-- Definitional unfolding of `coprimeRightWeight`. -/
lemma coprimeRightWeight_def (c₁ c₂ : ℕ) : coprimeRightWeight c₁ c₂ = c₂ / Nat.gcd c₁ c₂ := rfl

/-- Swapping arguments interchanges `coprimeRightWeight` and `coprimeLeftWeight`. -/
lemma coprimeRightWeight_eq_swap (c₁ c₂ : ℕ) :
    coprimeRightWeight c₁ c₂ = coprimeLeftWeight c₂ c₁ := by
  rw [coprimeRightWeight, coprimeLeftWeight, Nat.gcd_comm]

/-- When the left weight is `1`, `coprimeLeftWeight 1 c₂ = 1`. -/
@[scoped simp]
lemma coprimeLeftWeight_one_left (c₂ : ℕ) : coprimeLeftWeight 1 c₂ = 1 := by
  rw [coprimeLeftWeight, Nat.gcd_one_left]

/-- When the right weight is `1`, `coprimeRightWeight c₁ 1 = 1`. -/
@[scoped simp]
lemma coprimeRightWeight_one_right (c₁ : ℕ) : coprimeRightWeight c₁ 1 = 1 := by
  rw [coprimeRightWeight, Nat.gcd_one_right, Nat.div_one]

/-- Exact multiplicative reconstruction `gcd(c₁, c₂) * coprimeLeftWeight c₁ c₂ = c₁`. -/
lemma gcd_mul_coprimeLeftWeight (c₁ c₂ : ℕ) :
    Nat.gcd c₁ c₂ * coprimeLeftWeight c₁ c₂ = c₁ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left c₁ c₂)

/-- Exact multiplicative reconstruction `gcd(c₁, c₂) * coprimeRightWeight c₁ c₂ = c₂`. -/
lemma gcd_mul_coprimeRightWeight (c₁ c₂ : ℕ) :
    Nat.gcd c₁ c₂ * coprimeRightWeight c₁ c₂ = c₂ :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right c₁ c₂)

/-- If `c₁` and `c₂` are already coprime, `coprimeLeftWeight c₁ c₂ = c₁`. -/
lemma coprimeLeftWeight_eq_of_coprime {c₁ c₂ : ℕ} (h : Nat.Coprime c₁ c₂) :
    coprimeLeftWeight c₁ c₂ = c₁ := by
  rw [coprimeLeftWeight, h.gcd_eq_one, Nat.div_one]

/-- If `c₁` and `c₂` are already coprime, `coprimeRightWeight c₁ c₂ = c₂`. -/
lemma coprimeRightWeight_eq_of_coprime {c₁ c₂ : ℕ} (h : Nat.Coprime c₁ c₂) :
    coprimeRightWeight c₁ c₂ = c₂ := by
  rw [coprimeRightWeight, h.gcd_eq_one, Nat.div_one]

/-- `coprimeLeftWeight` is scale-invariant under positive integer multiples `(k * c₁, k * c₂)`. -/
lemma coprimeLeftWeight_mul_left {k : ℕ} (hk : 0 < k) (c₁ c₂ : ℕ) :
    coprimeLeftWeight (k * c₁) (k * c₂) = coprimeLeftWeight c₁ c₂ := by
  rw [coprimeLeftWeight, coprimeLeftWeight, Nat.gcd_mul_left]
  exact Nat.mul_div_mul_left c₁ (Nat.gcd c₁ c₂) hk

/-- `coprimeRightWeight` is scale-invariant under positive integer multiples `(k * c₁, k * c₂)`. -/
lemma coprimeRightWeight_mul_left {k : ℕ} (hk : 0 < k) (c₁ c₂ : ℕ) :
    coprimeRightWeight (k * c₁) (k * c₂) = coprimeRightWeight c₁ c₂ := by
  rw [coprimeRightWeight_eq_swap, coprimeLeftWeight_mul_left hk, coprimeRightWeight_eq_swap]

/-- Positivity and upper bound `1 ≤ coprimeLeftWeight c₁ c₂ ≤ c₁` for `0 < c₁`. -/
lemma coprimeLeftWeight_bounds {c₁ : ℕ} (hc₁ : 0 < c₁) (c₂ : ℕ) :
    1 ≤ coprimeLeftWeight c₁ c₂ ∧ coprimeLeftWeight c₁ c₂ ≤ c₁ := by
  refine ⟨?_, Nat.div_le_self c₁ (Nat.gcd c₁ c₂)⟩
  have hle : Nat.gcd c₁ c₂ ≤ c₁ := Nat.le_of_dvd hc₁ (Nat.gcd_dvd_left c₁ c₂)
  have hg : 0 < Nat.gcd c₁ c₂ := Nat.gcd_pos_of_pos_left c₂ hc₁
  exact (Nat.le_div_iff_mul_le hg).mpr (by omega)

/-- Positivity and upper bound `1 ≤ coprimeRightWeight c₁ c₂ ≤ c₂` for `0 < c₂`. -/
lemma coprimeRightWeight_bounds (c₁ : ℕ) {c₂ : ℕ} (hc₂ : 0 < c₂) :
    1 ≤ coprimeRightWeight c₁ c₂ ∧ coprimeRightWeight c₁ c₂ ≤ c₂ := by
  rw [coprimeRightWeight_eq_swap]
  exact coprimeLeftWeight_bounds hc₂ c₁

/-- For positive weights `0 < c₁` and `0 < c₂`, the reduced weights `coprimeLeftWeight c₁ c₂` and
`coprimeRightWeight c₁ c₂` are coprime. -/
theorem coprime_reduced_weights {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Nat.Coprime (coprimeLeftWeight c₁ c₂) (coprimeRightWeight c₁ c₂) := by
  have hprod : 0 < c₁ * c₂ := Nat.mul_pos hc₁ hc₂
  have hgl : Nat.gcd c₁ c₂ * Nat.lcm c₁ c₂ = c₁ * c₂ := Nat.gcd_mul_lcm c₁ c₂
  have hg : 0 < Nat.gcd c₁ c₂ := by
    by_contra hzero
    have hg0 : Nat.gcd c₁ c₂ = 0 := by omega
    rw [hg0, zero_mul] at hgl
    omega
  exact Nat.coprime_div_gcd_div_gcd hg

/-- The sum of the coprime reduced weights equals `(c₁ + c₂) / Nat.gcd c₁ c₂`. -/
lemma coprimeWeight_sum_eq_div (c₁ c₂ : ℕ) :
    coprimeLeftWeight c₁ c₂ + coprimeRightWeight c₁ c₂ = (c₁ + c₂) / Nat.gcd c₁ c₂ := by
  by_cases hg : Nat.gcd c₁ c₂ = 0
  · simp [coprimeLeftWeight, coprimeRightWeight, hg]
  · have hg_pos : 0 < Nat.gcd c₁ c₂ := Nat.pos_of_ne_zero hg
    have hmul :
        Nat.gcd c₁ c₂ * (coprimeLeftWeight c₁ c₂ + coprimeRightWeight c₁ c₂) = c₁ + c₂ := by
      rw [mul_add, gcd_mul_coprimeLeftWeight, gcd_mul_coprimeRightWeight]
    rw [← hmul, Nat.mul_div_cancel_left _ hg_pos]

/-- Dividing out `g = Nat.gcd c₁ c₂` compresses any height bound `c₁ ≤ L, c₂ ≤ L` to `L / g`. -/
theorem coprimeWeight_height_compression {c₁ c₂ L : ℕ} (hc₁ : c₁ ≤ L) (hc₂ : c₂ ≤ L) :
    coprimeLeftWeight c₁ c₂ ≤ L / Nat.gcd c₁ c₂ ∧
      coprimeRightWeight c₁ c₂ ≤ L / Nat.gcd c₁ c₂ :=
  ⟨Nat.div_le_div_right hc₁, Nat.div_le_div_right hc₂⟩

/-- Whenever `c₁` and `c₂` share a nontrivial common divisor `g = Nat.gcd c₁ c₂ ≥ 2`, both reduced
weights are strictly smaller than the original positive weights. -/
theorem coprimeWeight_strict_lt_of_two_le_gcd {c₁ c₂ : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hg : 2 ≤ Nat.gcd c₁ c₂) :
    coprimeLeftWeight c₁ c₂ < c₁ ∧ coprimeRightWeight c₁ c₂ < c₂ :=
  ⟨Nat.div_lt_self hc₁ hg, Nat.div_lt_self hc₂ hg⟩

/-- Multiplying both weights by a positive integer `k` leaves `AvoidsPairWeights` unchanged. -/
theorem avoidsPairWeights_mul_left_iff {S : Finset ℤ} {k c₁ c₂ : ℕ} (hk : 0 < k) :
    AvoidsPairWeights S (k * c₁) (k * c₂) ↔ AvoidsPairWeights S c₁ c₂ := by
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · intro h s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    apply h s₁ hs₁ s₂ hs₂ s₃ hs₃
    have hscaled : (k : ℤ) * ((c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂) =
        (k : ℤ) * (((c₁ + c₂ : ℕ) : ℤ) * s₃) := by
      rw [heq]
    push_cast at hscaled ⊢
    linarith
  · intro h s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
    apply h s₁ hs₁ s₂ hs₂ s₃ hs₃
    have hfact :
        (k : ℤ) * ((c₁ : ℤ) * s₁ + (c₂ : ℤ) * s₂) =
          (k : ℤ) * (((c₁ + c₂ : ℕ) : ℤ) * s₃) := by
      push_cast at heq ⊢
      linarith
    exact mul_left_cancel₀ hkz hfact

/-- Exact solution-set equivalence under GCD reduction: for positive weights `0 < c₁` and `0 < c₂`,
`S` avoids `(c₁, c₂)` iff `S` avoids `(coprimeLeftWeight c₁ c₂, coprimeRightWeight c₁ c₂)`. -/
theorem avoidsPairWeights_iff_coprime {S : Finset ℤ} {c₁ c₂ : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    AvoidsPairWeights S c₁ c₂ ↔
      AvoidsPairWeights S (coprimeLeftWeight c₁ c₂) (coprimeRightWeight c₁ c₂) := by
  have hprod : 0 < c₁ * c₂ := Nat.mul_pos hc₁ hc₂
  have hgl : Nat.gcd c₁ c₂ * Nat.lcm c₁ c₂ = c₁ * c₂ := Nat.gcd_mul_lcm c₁ c₂
  have hg : 0 < Nat.gcd c₁ c₂ := by
    by_contra hzero
    have hg0 : Nat.gcd c₁ c₂ = 0 := by omega
    rw [hg0, zero_mul] at hgl
    omega
  have hiff := avoidsPairWeights_mul_left_iff (S := S)
    (c₁ := coprimeLeftWeight c₁ c₂) (c₂ := coprimeRightWeight c₁ c₂) hg
  rwa [gcd_mul_coprimeLeftWeight, gcd_mul_coprimeRightWeight] at hiff

end CoprimeWeightReduction

/-! ### 3. Exhaustive Sign Reduction of Zero-Sum Signed Triples -/

section SignedTripleReduction

private lemma eq_of_zero_sum_two {a b x y : ℤ} (hsum : a + b = 0) (ha : a ≠ 0)
    (heq : a * x + b * y = 0) : x = y := by
  have hb : b = -a := by omega
  have hlin : a * (x - y) = 0 := by
    rw [hb] at heq
    linarith
  rcases mul_eq_zero.mp hlin with hbad | hxy
  · exact (ha hbad).elim
  · omega

private lemma abs_le_of_same_sign_sum {a w c B : ℤ} (hsum : a + w + c = 0)
    (haw : 0 < a * w) (hc : |c| ≤ B) : |w| ≤ B := by
  rw [abs_le] at hc ⊢
  by_cases hap : 0 < a
  · have hwp : 0 < w := by nlinarith
    omega
  · have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at haw
      omega
    have han : a < 0 := lt_of_le_of_ne (le_of_not_gt hap) ha_ne
    have hwn : w < 0 := by nlinarith
    omega

private lemma star_eq_of_same_sign {a b c x y z : ℤ} {L : ℕ}
    (hsum : a + b + c = 0) (hab : 0 < a * b) (haL : |a| ≤ (L : ℤ)) (hbL : |b| ≤ (L : ℤ))
    (heq : a * x + b * y + c * z = 0) :
    1 ≤ a.natAbs ∧ a.natAbs ≤ L ∧ 1 ≤ b.natAbs ∧ b.natAbs ≤ L ∧
      (a.natAbs : ℤ) * x + (b.natAbs : ℤ) * y = ((a.natAbs + b.natAbs : ℕ) : ℤ) * z := by
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hab
    exact lt_irrefl 0 hab
  have hb_ne : b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hab
    exact lt_irrefl 0 hab
  have ha1 : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha_ne)
  have hb1 : 1 ≤ b.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb_ne)
  have ha_le : a.natAbs ≤ L := by exact_mod_cast ((Int.natCast_natAbs a).trans_le haL)
  have hb_le : b.natAbs ≤ L := by exact_mod_cast ((Int.natCast_natAbs b).trans_le hbL)
  refine ⟨ha1, ha_le, hb1, hb_le, ?_⟩
  have hc_eq : c = -(a + b) := by omega
  rw [hc_eq] at heq
  push_cast
  by_cases ha_pos : 0 < a
  · have hb_pos : 0 < b := by nlinarith
    rw [abs_of_pos ha_pos, abs_of_pos hb_pos]
    linarith
  · have ha_neg : a < 0 := lt_of_le_of_ne (le_of_not_gt ha_pos) ha_ne
    have hb_neg : b < 0 := by nlinarith
    rw [abs_of_neg ha_neg, abs_of_neg hb_neg]
    linarith

/-- **General Zero-Sum Signed Triple Reduction**: let `u, v, w : ℤ` satisfy `u + v + w = 0`,
`u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0`, `|u| ≤ L`, and `|v| ≤ L`. Every integer triple `(x, y, z)` solving
`u * x + v * y + w * z = 0` satisfies either a degenerate two-variable equality (`w = 0 ∧ x = y`,
`v = 0 ∧ x = z`, or `u = 0 ∧ y = z`) or a positive-weight star equation
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` among `{x, y, z}` with `1 ≤ c₁ ≤ L` and `1 ≤ c₂ ≤ L`. -/
theorem zero_sum_triple_star_reduction {u v w x y z : ℤ} {L : ℕ}
    (hsum : u + v + w = 0) (hnez : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hu : |u| ≤ (L : ℤ)) (hv : |v| ≤ (L : ℤ))
    (heq : u * x + v * y + w * z = 0) :
    ((w = 0 ∧ x = y) ∨ (v = 0 ∧ x = z) ∨ (u = 0 ∧ y = z)) ∨
      ∃ c₁ c₂ : ℕ, 1 ≤ c₁ ∧ c₁ ≤ L ∧ 1 ≤ c₂ ∧ c₂ ≤ L ∧
        (((c₁ : ℤ) * x + (c₂ : ℤ) * y = ((c₁ + c₂ : ℕ) : ℤ) * z) ∨
          ((c₁ : ℤ) * x + (c₂ : ℤ) * z = ((c₁ + c₂ : ℕ) : ℤ) * y) ∨
          ((c₁ : ℤ) * y + (c₂ : ℤ) * z = ((c₁ + c₂ : ℕ) : ℤ) * x)) := by
  by_cases hw0 : w = 0
  · have hu0 : u ≠ 0 := by
      rcases hnez with h | h | h
      · exact h
      · omega
      · exact (h hw0).elim
    have heq' : u * x + v * y = 0 := by
      rw [hw0] at heq
      linarith
    exact Or.inl (Or.inl ⟨hw0, eq_of_zero_sum_two (by omega) hu0 heq'⟩)
  · by_cases hv0 : v = 0
    · have heq' : u * x + w * z = 0 := by
        rw [hv0] at heq
        linarith
      exact Or.inl (Or.inr (Or.inl ⟨hv0, eq_of_zero_sum_two (by omega) (by omega) heq'⟩))
    · by_cases hu0 : u = 0
      · have heq' : v * y + w * z = 0 := by
          rw [hu0] at heq
          linarith
        exact Or.inl (Or.inr (Or.inr ⟨hu0, eq_of_zero_sum_two (by omega) hv0 heq'⟩))
      · right
        by_cases huv_sign : 0 < u * v
        · obtain ⟨hc₁1, hc₁L, hc₂1, hc₂L, hstar⟩ :=
            star_eq_of_same_sign hsum huv_sign hu hv heq
          exact ⟨u.natAbs, v.natAbs, hc₁1, hc₁L, hc₂1, hc₂L, Or.inl hstar⟩
        · have huv_neg : u * v < 0 := lt_of_le_of_ne (le_of_not_gt huv_sign) (mul_ne_zero hu0 hv0)
          by_cases huw_sign : 0 < u * w
          · have hwL := abs_le_of_same_sign_sum (a := u) (w := w) (c := v) (by omega) huw_sign hv
            obtain ⟨hc₁1, hc₁L, hc₂1, hc₂L, hstar⟩ :=
              star_eq_of_same_sign (x := x) (y := z) (z := y)
                (by omega : u + w + v = 0) huw_sign hu hwL (by linarith)
            exact ⟨u.natAbs, w.natAbs, hc₁1, hc₁L, hc₂1, hc₂L, Or.inr (Or.inl hstar)⟩
          · have huw_neg : u * w < 0 := lt_of_le_of_ne (le_of_not_gt huw_sign) (mul_ne_zero hu0 hw0)
            have hvw_sign : 0 < v * w := by
              by_cases hup : 0 < u
              · have hvn : v < 0 := by nlinarith
                have hwn : w < 0 := by nlinarith
                nlinarith
              · have hun : u < 0 := lt_of_le_of_ne (le_of_not_gt hup) hu0
                have hvp : 0 < v := by nlinarith
                have hwp : 0 < w := by nlinarith
                nlinarith
            have hwL := abs_le_of_same_sign_sum (a := v) (w := w) (c := u) (by omega) hvw_sign hu
            obtain ⟨hc₁1, hc₁L, hc₂1, hc₂L, hstar⟩ :=
              star_eq_of_same_sign (x := y) (y := z) (z := x)
                (by omega : v + w + u = 0) hvw_sign hv hwL (by linarith)
            exact ⟨v.natAbs, w.natAbs, hc₁1, hc₁L, hc₂1, hc₂L, Or.inr (Or.inr hstar)⟩

/-- If `S` avoids every **coprime** positive weight pair `(c₁, c₂)` of height `1 ≤ c₁, c₂ ≤ L`,
then every zero-sum linear equation `u * x + v * y + w * z = 0` with three nonzero coefficients and
`|u| ≤ L`, `|v| ≤ L` admits only diagonal solutions `x = z ∧ y = z` in `S`. -/
theorem zero_sum_triple_eq_of_coprime_avoidance {S : Finset ℤ} {L : ℕ}
    (hcop : ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
      Nat.Coprime c₁ c₂ → AvoidsPairWeights S c₁ c₂)
    {u v w x y z : ℤ} (hsum : u + v + w = 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu : |u| ≤ (L : ℤ)) (hv : |v| ≤ (L : ℤ))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (heq : u * x + v * y + w * z = 0) :
    x = z ∧ y = z := by
  have hred := zero_sum_triple_star_reduction hsum (Or.inl hu0) hu hv heq
  rcases hred with hdeg | ⟨c₁, c₂, hc₁1, hc₁L, hc₂1, hc₂L, hstar⟩
  · rcases hdeg with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact (hw0 hbad).elim
    · exact (hv0 hbad).elim
    · exact (hu0 hbad).elim
  · have hc₁_pos : 0 < c₁ := by omega
    have hc₂_pos : 0 < c₂ := by omega
    have hleft_bds := coprimeLeftWeight_bounds hc₁_pos c₂
    have hright_bds := coprimeRightWeight_bounds c₁ hc₂_pos
    have havoid_red :=
      hcop (coprimeLeftWeight c₁ c₂) (coprimeRightWeight c₁ c₂)
        hleft_bds.1 (hleft_bds.2.trans hc₁L) hright_bds.1 (hright_bds.2.trans hc₂L)
        (coprime_reduced_weights hc₁_pos hc₂_pos)
    have havoid : AvoidsPairWeights S c₁ c₂ :=
      (avoidsPairWeights_iff_coprime hc₁_pos hc₂_pos).mpr havoid_red
    rcases hstar with hxy_z | hxz_y | hyz_x
    · exact havoid x hx y hy z hz hxy_z
    · obtain ⟨hxy, hzy⟩ := havoid x hx z hz y hy hxz_y
      exact ⟨hxy.trans hzy.symm, hzy.symm⟩
    · obtain ⟨hyx, hzx⟩ := havoid y hy z hz x hx hyz_x
      exact ⟨hzx.symm, hyx.trans hzx.symm⟩

/-- Under coprime pair-weight avoidance up to height `L`, no nonzero zero-sum triple equation of
height `|u| ≤ L, |v| ≤ L` admits a solution `(x, y, z) ∈ S³` with pairwise distinct entries. -/
theorem zero_sum_triple_not_pairwise_distinct {S : Finset ℤ} {L : ℕ}
    (hcop : ∀ c₁ c₂ : ℕ, 1 ≤ c₁ → c₁ ≤ L → 1 ≤ c₂ → c₂ ≤ L →
      Nat.Coprime c₁ c₂ → AvoidsPairWeights S c₁ c₂)
    {u v w x y z : ℤ} (hsum : u + v + w = 0) (hnez : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hu : |u| ≤ (L : ℤ)) (hv : |v| ≤ (L : ℤ))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (heq : u * x + v * y + w * z = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_cases hw0 : w = 0
  · have hu0 : u ≠ 0 := by
      rcases hnez with h | h | h
      · exact h
      · omega
      · exact (h hw0).elim
    have heq' : u * x + v * y = 0 := by
      rw [hw0] at heq
      linarith
    exact Or.inl (eq_of_zero_sum_two (by omega) hu0 heq')
  · by_cases hv0 : v = 0
    · have heq' : u * x + w * z = 0 := by
        rw [hv0] at heq
        linarith
      exact Or.inr (Or.inl (eq_of_zero_sum_two (by omega) (by omega) heq'))
    · by_cases hu0 : u = 0
      · have heq' : v * y + w * z = 0 := by
          rw [hu0] at heq
          linarith
        exact Or.inr (Or.inr (eq_of_zero_sum_two (by omega) hv0 heq'))
      · exact Or.inr (Or.inl
          (zero_sum_triple_eq_of_coprime_avoidance hcop hsum hu0 hv0 hw0 hu hv hx hy hz heq).1)

end SignedTripleReduction

/-! ### 4. Congruence Fiber Pigeonhole and Affine Scale-Shift Lifting -/

section ModularFiberAndAffineLift

/-- The congruence fiber `{x ∈ S | x % q = r}` of a finite integer set `S` modulo `q : ℕ`. -/
def modResidueFiber (S : Finset ℤ) (q : ℕ) (r : ℤ) : Finset ℤ :=
  S.filter fun x ↦ x % (q : ℤ) = r

/-- Definitional equality for `modResidueFiber`. -/
lemma modResidueFiber_def (S : Finset ℤ) (q : ℕ) (r : ℤ) :
    modResidueFiber S q r = S.filter fun x ↦ x % (q : ℤ) = r := rfl

/-- Membership characterization for `modResidueFiber`. -/
@[scoped simp]
lemma mem_modResidueFiber_iff {S : Finset ℤ} {q : ℕ} {r x : ℤ} :
    x ∈ modResidueFiber S q r ↔ x ∈ S ∧ x % (q : ℤ) = r := mem_filter

/-- Every congruence fiber of the empty set is empty. -/
@[scoped simp]
lemma modResidueFiber_empty (q : ℕ) (r : ℤ) : modResidueFiber ∅ q r = ∅ := filter_empty _

/-- Every congruence fiber is a subset of the ambient set `S`. -/
lemma modResidueFiber_subset (S : Finset ℤ) (q : ℕ) (r : ℤ) :
    modResidueFiber S q r ⊆ S := filter_subset _ S

/-- `modResidueFiber` is monotone in `S`. -/
lemma modResidueFiber_mono {S₁ S₂ : Finset ℤ} (h : S₁ ⊆ S₂) (q : ℕ) (r : ℤ) :
    modResidueFiber S₁ q r ⊆ modResidueFiber S₂ q r := filter_subset_filter _ h

/-- Distinct target residues yield disjoint congruence fibers. -/
lemma modResidueFiber_disjoint {q : ℕ} {r₁ r₂ : ℤ} (hne : r₁ ≠ r₂) (S : Finset ℤ) :
    Disjoint (modResidueFiber S q r₁) (modResidueFiber S q r₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_modResidueFiber_iff] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- Exact partition of `S` into its congruence fibers across `r ∈ Finset.Ico 0 q` for `1 ≤ q`. -/
lemma biUnion_modResidueFiber_Ico {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ) :
    (Finset.Ico (0 : ℤ) (q : ℤ)).biUnion (modResidueFiber S q) = S := by
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  ext x
  rw [mem_biUnion]
  constructor
  · rintro ⟨_, _, hx⟩
    exact (mem_modResidueFiber_iff.mp hx).1
  · intro hx
    refine ⟨x % (q : ℤ), ?_, mem_modResidueFiber_iff.mpr ⟨hx, rfl⟩⟩
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg x hqz.ne', Int.emod_lt_of_pos x hqz⟩

/-- Exact cardinality partition `#S = ∑ r ∈ Ico 0 q, #(modResidueFiber S q r)` for `1 ≤ q`. -/
theorem sum_card_modResidueFiber_Ico {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) (q : ℤ), #(modResidueFiber S q r) = #S := by
  have hdisj :
      (Finset.Ico (0 : ℤ) (q : ℤ) : Set ℤ).PairwiseDisjoint (modResidueFiber S q) :=
    fun _ _ _ _ hne ↦ modResidueFiber_disjoint hne S
  rw [← card_biUnion hdisj, biUnion_modResidueFiber_Ico hq S]

/-- **Congruence Fiber Pigeonhole Principle (integer form)**: for every modulus `1 ≤ q` and every
finite set `S : Finset ℤ`, there exists a canonical residue `r ∈ Finset.Ico 0 q` satisfying
`#S ≤ q * #(modResidueFiber S q r)`. -/
theorem exists_modResidueFiber_card_ge {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ) :
    ∃ r ∈ Finset.Ico (0 : ℤ) (q : ℤ), #S ≤ q * #(modResidueFiber S q r) := by
  have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hne : (Finset.Ico (0 : ℤ) (q : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_refl 0, hqz⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
    exists_max_image (Finset.Ico (0 : ℤ) (q : ℤ)) (fun r ↦ #(modResidueFiber S q r)) hne
  refine ⟨r₀, hr₀_mem, ?_⟩
  have hcard_Ico : #(Finset.Ico (0 : ℤ) (q : ℤ)) = q := by
    rw [Int.card_Ico]
    omega
  calc #S
      = ∑ r ∈ Finset.Ico (0 : ℤ) (q : ℤ), #(modResidueFiber S q r) :=
        (sum_card_modResidueFiber_Ico hq S).symm
    _ ≤ ∑ _r ∈ Finset.Ico (0 : ℤ) (q : ℤ), #(modResidueFiber S q r₀) :=
        sum_le_sum fun r hr ↦ hr₀_max r hr
    _ = #(Finset.Ico (0 : ℤ) (q : ℤ)) * #(modResidueFiber S q r₀) := by
        rw [sum_const, smul_eq_mul]
    _ = q * #(modResidueFiber S q r₀) := by rw [hcard_Ico]

/-- **Congruence Fiber Pigeonhole Principle (real-valued form)**: for `1 ≤ q` and `S : Finset ℤ`,
some `r ∈ Finset.Ico 0 q` satisfies `(#S : ℝ) ≤ (q : ℝ) * (#(modResidueFiber S q r) : ℝ)`. -/
theorem exists_modResidueFiber_real_card_ge {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ) :
    ∃ r ∈ Finset.Ico (0 : ℤ) (q : ℤ),
      (#S : ℝ) ≤ (q : ℝ) * (#(modResidueFiber S q r) : ℝ) := by
  obtain ⟨r, hr, hcard⟩ := exists_modResidueFiber_card_ge hq S
  exact ⟨r, hr, by exact_mod_cast hcard⟩

/-- Affine dilation and translation `A.image (fun x ↦ q * x + r)` of a finite integer set `A`. -/
def affineScaleShift (q : ℤ) (r : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image fun x ↦ q * x + r

/-- Definitional equality for `affineScaleShift`. -/
lemma affineScaleShift_def (q : ℤ) (r : ℤ) (A : Finset ℤ) :
    affineScaleShift q r A = A.image fun x ↦ q * x + r := rfl

/-- Membership characterization for `affineScaleShift`. -/
lemma mem_affineScaleShift_iff {q r y : ℤ} {A : Finset ℤ} :
    y ∈ affineScaleShift q r A ↔ ∃ x ∈ A, q * x + r = y := mem_image

/-- `affineScaleShift` maps the empty set to the empty set. -/
@[scoped simp]
lemma affineScaleShift_empty (q r : ℤ) : affineScaleShift q r ∅ = ∅ := image_empty _

/-- `affineScaleShift` maps a singleton `{a}` to `{q * a + r}`. -/
@[scoped simp]
lemma affineScaleShift_singleton (q r a : ℤ) :
    affineScaleShift q r {a} = {q * a + r} := image_singleton _ _

/-- Identity law `affineScaleShift 1 0 A = A`. -/
lemma affineScaleShift_one_zero (A : Finset ℤ) : affineScaleShift 1 0 A = A := by
  ext x
  simp [affineScaleShift]

/-- Composition of affine scale-shifts obeys the semidirect product multiplication law. -/
lemma affineScaleShift_comp (q₁ r₁ q₂ r₂ : ℤ) (A : Finset ℤ) :
    affineScaleShift q₁ r₁ (affineScaleShift q₂ r₂ A) =
      affineScaleShift (q₁ * q₂) (q₁ * r₂ + r₁) A := by
  ext y
  simp only [mem_affineScaleShift_iff]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨q₂ * x + r₂, ⟨x, hx, rfl⟩, by ring⟩

/-- Nonzero dilation preserves exact cardinality: `#(affineScaleShift q r A) = #A` for `q ≠ 0`. -/
theorem card_affineScaleShift {q : ℤ} (hq : q ≠ 0) (r : ℤ) (A : Finset ℤ) :
    #(affineScaleShift q r A) = #A := by
  apply card_image_of_injOn
  intro x₁ _ x₂ _ heq
  exact mul_left_cancel₀ hq (by linarith)

/-- For `0 ≤ q`, `affineScaleShift` maps `Icc a b` into `Icc (q * a + r) (q * b + r)`. -/
theorem affineScaleShift_subset_Icc {q r a b : ℤ} {A : Finset ℤ}
    (hq : 0 ≤ q) (hA : A ⊆ Finset.Icc a b) :
    affineScaleShift q r A ⊆ Finset.Icc (q * a + r) (q * b + r) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_affineScaleShift_iff.mp hy
  have hx_Icc := Finset.mem_Icc.mp (hA hx)
  rw [Finset.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For `1 ≤ q` and `0 ≤ r`, `affineScaleShift q r` maps `A ⊆ Finset.Icc 1 M` into
`Finset.Icc 1 (q * M + r)`. -/
theorem affineScaleShift_subset_Icc_one {q r M : ℤ} {A : Finset ℤ}
    (hq : 1 ≤ q) (hr : 0 ≤ r) (hA : A ⊆ Finset.Icc (1 : ℤ) M) :
    affineScaleShift q r A ⊆ Finset.Icc (1 : ℤ) (q * M + r) := by
  have hsub := affineScaleShift_subset_Icc (q := q) (r := r) (by omega) hA
  intro y hy
  have hy_mem := Finset.mem_Icc.mp (hsub hy)
  rw [Finset.mem_Icc]
  exact ⟨by linarith, hy_mem.2⟩

/-- **Affine Dilation Invariance**: for every nonzero scale `q ≠ 0` and shift `r : ℤ`,
`affineScaleShift q r A` avoids `(c₁, c₂)` if and only if `A` avoids `(c₁, c₂)`. -/
theorem avoidsPairWeights_affineScaleShift_iff {q : ℤ} (hq : q ≠ 0) (r : ℤ)
    (A : Finset ℤ) (c₁ c₂ : ℕ) :
    AvoidsPairWeights (affineScaleShift q r A) c₁ c₂ ↔ AvoidsPairWeights A c₁ c₂ := by
  constructor
  · intro h a₁ ha₁ a₂ ha₂ a₃ ha₃ heq
    have hm₁ : q * a₁ + r ∈ affineScaleShift q r A := mem_affineScaleShift_iff.mpr ⟨a₁, ha₁, rfl⟩
    have hm₂ : q * a₂ + r ∈ affineScaleShift q r A := mem_affineScaleShift_iff.mpr ⟨a₂, ha₂, rfl⟩
    have hm₃ : q * a₃ + r ∈ affineScaleShift q r A := mem_affineScaleShift_iff.mpr ⟨a₃, ha₃, rfl⟩
    have hlin :
        (c₁ : ℤ) * (q * a₁ + r) + (c₂ : ℤ) * (q * a₂ + r) =
          ((c₁ + c₂ : ℕ) : ℤ) * (q * a₃ + r) := by
      have hscaled :
          q * ((c₁ : ℤ) * a₁ + (c₂ : ℤ) * a₂) = q * (((c₁ + c₂ : ℕ) : ℤ) * a₃) := by rw [heq]
      push_cast at hscaled ⊢
      linarith
    obtain ⟨heq₁, heq₂⟩ := h (q * a₁ + r) hm₁ (q * a₂ + r) hm₂ (q * a₃ + r) hm₃ hlin
    exact ⟨mul_left_cancel₀ hq (by linarith), mul_left_cancel₀ hq (by linarith)⟩
  · intro h y₁ hy₁ y₂ hy₂ y₃ hy₃ heq
    obtain ⟨a₁, ha₁, rfl⟩ := mem_affineScaleShift_iff.mp hy₁
    obtain ⟨a₂, ha₂, rfl⟩ := mem_affineScaleShift_iff.mp hy₂
    obtain ⟨a₃, ha₃, rfl⟩ := mem_affineScaleShift_iff.mp hy₃
    have hfact :
        q * ((c₁ : ℤ) * a₁ + (c₂ : ℤ) * a₂ - ((c₁ + c₂ : ℕ) : ℤ) * a₃) = 0 := by
      push_cast at heq ⊢
      linarith
    have hinner : (c₁ : ℤ) * a₁ + (c₂ : ℤ) * a₂ = ((c₁ + c₂ : ℕ) : ℤ) * a₃ := by
      rcases mul_eq_zero.mp hfact with hbad | hzero
      · exact (hq hbad).elim
      · linarith
    obtain ⟨ha₁₃, ha₂₃⟩ := h a₁ ha₁ a₂ ha₂ a₃ ha₃ hinner
    rw [ha₁₃, ha₂₃]
    exact ⟨rfl, rfl⟩

/-- Euclidean quotient reconstruction: for `1 ≤ q`, applying `affineScaleShift q r` to the integer
quotients `x / q` of `modResidueFiber S q r` recovers `modResidueFiber S q r` identically. -/
theorem affineScaleShift_div_modResidueFiber {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ) (r : ℤ) :
    affineScaleShift (q : ℤ) r ((modResidueFiber S q r).image fun x ↦ x / (q : ℤ)) =
      modResidueFiber S q r := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (show 0 < q by omega).ne'
  ext y
  simp only [mem_affineScaleShift_iff, mem_image, mem_modResidueFiber_iff]
  constructor
  · rintro ⟨t, ⟨x, ⟨hxS, hxr⟩, rfl⟩, rfl⟩
    have hdiv : (q : ℤ) * (x / (q : ℤ)) + r = x := by
      have heucl := Int.mul_ediv_add_emod x (q : ℤ)
      omega
    rw [hdiv]
    exact ⟨hxS, hxr⟩
  · rintro ⟨hyS, hyr⟩
    refine ⟨y / (q : ℤ), ⟨y, ⟨hyS, hyr⟩, rfl⟩, ?_⟩
    have heucl := Int.mul_ediv_add_emod y (q : ℤ)
    have hnot : ¬ (q : ℤ) = 0 := hqz
    omega

/-- **Modular Pigeonhole Quotient Pullback**: for `1 ≤ q`, any `(c₁, c₂)`-avoiding set `S` admits a
residue `r ∈ Finset.Ico 0 q` and an integer quotient pullback `A` such that
`affineScaleShift q r A = modResidueFiber S q r`, `#S ≤ q * #A`, and `AvoidsPairWeights A c₁ c₂`. -/
theorem exists_quotient_pullback_of_mod_pigeonhole {q : ℕ} (hq : 1 ≤ q) {S : Finset ℤ}
    {c₁ c₂ : ℕ} (hS : AvoidsPairWeights S c₁ c₂) :
    ∃ r ∈ Finset.Ico (0 : ℤ) (q : ℤ), ∃ A : Finset ℤ,
      affineScaleShift (q : ℤ) r A = modResidueFiber S q r ∧
        #S ≤ q * #A ∧ AvoidsPairWeights A c₁ c₂ := by
  obtain ⟨r, hr_mem, hr_card⟩ := exists_modResidueFiber_card_ge hq S
  let A : Finset ℤ := (modResidueFiber S q r).image fun x ↦ x / (q : ℤ)
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast (show 0 < q by omega).ne'
  have hrec : affineScaleShift (q : ℤ) r A = modResidueFiber S q r :=
    affineScaleShift_div_modResidueFiber hq S r
  have hcardA : #A = #(modResidueFiber S q r) := by
    rw [← card_affineScaleShift hqz r A, hrec]
  have havoid_fib : AvoidsPairWeights (modResidueFiber S q r) c₁ c₂ :=
    hS.subset (modResidueFiber_subset S q r)
  have havoidA : AvoidsPairWeights A c₁ c₂ := by
    rw [← hrec] at havoid_fib
    exact (avoidsPairWeights_affineScaleShift_iff hqz r A c₁ c₂).mp havoid_fib
  refine ⟨r, hr_mem, A, hrec, ?_, havoidA⟩
  rwa [hcardA]

end ModularFiberAndAffineLift

/-! ### 5. Iterated Carry-Free Sumset Product (`A + step • B`) -/

section SeparatedSumsetLift

/-- The separated sumset product `{a + step * b | a ∈ A, b ∈ B}` of two finite integer sets. -/
def separatedSumsetLift (step : ℤ) (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image fun p ↦ p.1 + step * p.2

/-- Definitional equality for `separatedSumsetLift`. -/
lemma separatedSumsetLift_def (step : ℤ) (A B : Finset ℤ) :
    separatedSumsetLift step A B = (A ×ˢ B).image fun p ↦ p.1 + step * p.2 := rfl

/-- Membership characterization for `separatedSumsetLift`. -/
lemma mem_separatedSumsetLift_iff {step z : ℤ} {A B : Finset ℤ} :
    z ∈ separatedSumsetLift step A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + step * b = z := by
  simp only [separatedSumsetLift, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- `separatedSumsetLift` with empty left factor is empty. -/
@[scoped simp]
lemma separatedSumsetLift_empty_left (step : ℤ) (B : Finset ℤ) :
    separatedSumsetLift step ∅ B = ∅ := by simp [separatedSumsetLift]

/-- `separatedSumsetLift` with empty right factor is empty. -/
@[scoped simp]
lemma separatedSumsetLift_empty_right (step : ℤ) (A : Finset ℤ) :
    separatedSumsetLift step A ∅ = ∅ := by simp [separatedSumsetLift]

/-- With singleton left factor `{a}`, `separatedSumsetLift step {a} B` equals
`affineScaleShift step a B`. -/
lemma separatedSumsetLift_singleton_left (step a : ℤ) (B : Finset ℤ) :
    separatedSumsetLift step {a} B = affineScaleShift step a B := by
  ext z
  simp only [mem_separatedSumsetLift_iff, mem_affineScaleShift_iff, mem_singleton, exists_eq_left]
  exact exists_congr fun b ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- With singleton right factor `{b}`, `separatedSumsetLift step A {b}` equals the translate
`affineScaleShift 1 (step * b) A`. -/
lemma separatedSumsetLift_singleton_right (step b : ℤ) (A : Finset ℤ) :
    separatedSumsetLift step A {b} = affineScaleShift 1 (step * b) A := by
  ext z
  simp only [mem_separatedSumsetLift_iff, mem_affineScaleShift_iff, mem_singleton, exists_eq_left]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Associativity of two-stage separated sumset products under multiplicative step composition. -/
lemma separatedSumsetLift_assoc (step₁ step₂ : ℤ) (A B C : Finset ℤ) :
    separatedSumsetLift (step₁ * step₂) (separatedSumsetLift step₁ A B) C =
      separatedSumsetLift step₁ A (separatedSumsetLift step₂ B C) := by
  ext z
  simp only [mem_separatedSumsetLift_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + step₂ * c, ⟨b, hb, c, hc, rfl⟩, by ring⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + step₁ * b, ⟨a, ha, b, hb, rfl⟩, c, hc, by ring⟩

/-- Interval containment for `separatedSumsetLift` with `0 ≤ step`. -/
theorem separatedSumsetLift_subset_Icc {step a₁ a₂ b₁ b₂ : ℤ} {A B : Finset ℤ}
    (hstep : 0 ≤ step) (hA : A ⊆ Finset.Icc a₁ a₂) (hB : B ⊆ Finset.Icc b₁ b₂) :
    separatedSumsetLift step A B ⊆ Finset.Icc (a₁ + step * b₁) (a₂ + step * b₂) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_separatedSumsetLift_iff.mp hz
  have ha_mem := Finset.mem_Icc.mp (hA ha)
  have hb_mem := Finset.mem_Icc.mp (hB hb)
  rw [Finset.mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Injectivity of Carry-Free Sumset Encoding**: if `|a₁ - a₂| < step` for all `a₁, a₂ ∈ A`, then
`(a, b) ↦ a + step * b` is injective on `A ×ˢ B`. -/
theorem injOn_separatedSumsetLift_of_abs_sub_lt {step : ℤ} {A B : Finset ℤ}
    (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, |a₁ - a₂| < step) :
    Set.InjOn (fun p : ℤ × ℤ ↦ p.1 + step * p.2) ((A ×ˢ B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
  rw [mem_coe, mem_product] at hp₁ hp₂
  dsimp only at heq
  have hstep_pos : 0 < step := by
    have hself := hsep a₁ hp₁.1 a₁ hp₁.1
    rwa [sub_self, abs_zero] at hself
  have hlt : |a₁ - a₂| < step := hsep a₁ hp₁.1 a₂ hp₂.1
  have hdiff : a₁ - a₂ = step * (b₂ - b₁) := by linarith
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    have hb_abs : 1 ≤ |b₂ - b₁| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hne))
    have hmul_abs : |a₁ - a₂| = step * |b₂ - b₁| := by
      rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    nlinarith
  have ha_eq : a₁ = a₂ := by
    rw [hb_eq] at heq
    linarith
  exact Prod.ext ha_eq hb_eq

/-- **Exact Cardinality Multiplication**: if `|a₁ - a₂| < step` for all `a₁, a₂ ∈ A`, then
`#(separatedSumsetLift step A B) = #A * #B`. -/
theorem card_separatedSumsetLift_of_abs_sub_lt {step : ℤ} {A B : Finset ℤ}
    (hsep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, |a₁ - a₂| < step) :
    #(separatedSumsetLift step A B) = #A * #B := by
  rw [separatedSumsetLift, card_image_of_injOn (injOn_separatedSumsetLift_of_abs_sub_lt hsep),
    card_product]

/-- Interval specialization of cardinality multiplication: whenever `A ⊆ Finset.Icc 1 M` and
`M ≤ step`, `#(separatedSumsetLift step A B) = #A * #B`. -/
theorem card_separatedSumsetLift_of_subset_Icc {step M : ℤ} {A : Finset ℤ} (B : Finset ℤ)
    (hA : A ⊆ Finset.Icc (1 : ℤ) M) (hM : M ≤ step) :
    #(separatedSumsetLift step A B) = #A * #B := by
  apply card_separatedSumsetLift_of_abs_sub_lt
  intro a₁ ha₁ a₂ ha₂
  have h₁ := Finset.mem_Icc.mp (hA ha₁)
  have h₂ := Finset.mem_Icc.mp (hA ha₂)
  rw [abs_lt]
  omega

/-- Diameter-based **Relation-Avoidance Tensor Theorem**: if `0 ≤ D`, every pair in `A` satisfies
`|a₁ - a₂| ≤ D`, `((c₁ + c₂ : ℕ) : ℤ) * D < step`, and both `A` and `B` avoid `(c₁, c₂)`, then
`separatedSumsetLift step A B` also avoids `(c₁, c₂)`. -/
theorem avoidsPairWeights_separatedSumsetLift_of_abs_sub_le {step D : ℤ} {A B : Finset ℤ}
    {c₁ c₂ : ℕ} (hD : 0 ≤ D) (hdiam : ∀ a₁ ∈ A, ∀ a₂ ∈ A, |a₁ - a₂| ≤ D)
    (hstep : ((c₁ + c₂ : ℕ) : ℤ) * D < step)
    (hA : AvoidsPairWeights A c₁ c₂) (hB : AvoidsPairWeights B c₁ c₂) :
    AvoidsPairWeights (separatedSumsetLift step A B) c₁ c₂ := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_separatedSumsetLift_iff.mp hs₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_separatedSumsetLift_iff.mp hs₂
  obtain ⟨a₃, ha₃, b₃, hb₃, rfl⟩ := mem_separatedSumsetLift_iff.mp hs₃
  have hc₁_nn : (0 : ℤ) ≤ (c₁ : ℤ) := Nat.cast_nonneg c₁
  have hc₂_nn : (0 : ℤ) ≤ (c₂ : ℤ) := Nat.cast_nonneg c₂
  have hcsum_nn : (0 : ℤ) ≤ ((c₁ + c₂ : ℕ) : ℤ) := Nat.cast_nonneg (c₁ + c₂)
  have hstep_pos : 0 < step := lt_of_le_of_lt (mul_nonneg hcsum_nn hD) hstep
  let deltaA : ℤ := (c₁ : ℤ) * (a₁ - a₃) + (c₂ : ℤ) * (a₂ - a₃)
  let deltaB : ℤ := (c₁ : ℤ) * b₁ + (c₂ : ℤ) * b₂ - ((c₁ + c₂ : ℕ) : ℤ) * b₃
  have hsplit : deltaA = -(step * deltaB) := by
    dsimp only [deltaA, deltaB]
    push_cast at heq ⊢
    linarith
  have hdeltaA_le : |deltaA| ≤ ((c₁ + c₂ : ℕ) : ℤ) * D := by
    calc |deltaA|
        ≤ |(c₁ : ℤ) * (a₁ - a₃)| + |(c₂ : ℤ) * (a₂ - a₃)| := abs_add_le _ _
      _ = (c₁ : ℤ) * |a₁ - a₃| + (c₂ : ℤ) * |a₂ - a₃| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc₁_nn, abs_of_nonneg hc₂_nn]
      _ ≤ (c₁ : ℤ) * D + (c₂ : ℤ) * D := by
          have h₁ := mul_le_mul_of_nonneg_left (hdiam a₁ ha₁ a₃ ha₃) hc₁_nn
          have h₂ := mul_le_mul_of_nonneg_left (hdiam a₂ ha₂ a₃ ha₃) hc₂_nn
          linarith
      _ = ((c₁ + c₂ : ℕ) : ℤ) * D := by
          push_cast
          ring
  have hdeltaB_zero : deltaB = 0 := by
    by_contra hne
    have hb_ge : 1 ≤ |deltaB| := Int.one_le_abs hne
    have habs_eq : |deltaA| = step * |deltaB| := by
      rw [hsplit, abs_neg, abs_mul, abs_of_pos hstep_pos]
    have hlt_step : |deltaA| < step := lt_of_le_of_lt hdeltaA_le hstep
    nlinarith
  have hB_eq : (c₁ : ℤ) * b₁ + (c₂ : ℤ) * b₂ = ((c₁ + c₂ : ℕ) : ℤ) * b₃ := by
    dsimp only [deltaB] at hdeltaB_zero
    linarith
  obtain ⟨hb₁₃, hb₂₃⟩ := hB b₁ hb₁ b₂ hb₂ b₃ hb₃ hB_eq
  have hdeltaA_zero : deltaA = 0 := by rw [hsplit, hdeltaB_zero, mul_zero, neg_zero]
  have hA_eq : (c₁ : ℤ) * a₁ + (c₂ : ℤ) * a₂ = ((c₁ + c₂ : ℕ) : ℤ) * a₃ := by
    dsimp only [deltaA] at hdeltaA_zero
    push_cast at hdeltaA_zero ⊢
    linarith
  obtain ⟨ha₁₃, ha₂₃⟩ := hA a₁ ha₁ a₂ ha₂ a₃ ha₃ hA_eq
  rw [ha₁₃, ha₂₃, hb₁₃, hb₂₃]
  exact ⟨rfl, rfl⟩

/-- **Interval Relation-Avoidance Tensor Theorem**: if `A ⊆ Finset.Icc 1 M`,
`((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step`, and both `A` and `B` satisfy
`AvoidsPairWeights · c₁ c₂`, then `separatedSumsetLift step A B` satisfies
`AvoidsPairWeights · c₁ c₂`. -/
theorem avoidsPairWeights_separatedSumsetLift {step : ℤ} {A B : Finset ℤ} {M c₁ c₂ : ℕ}
    (hA_sub : A ⊆ Finset.Icc (1 : ℤ) (M : ℤ))
    (hstep : ((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step)
    (hA : AvoidsPairWeights A c₁ c₂) (hB : AvoidsPairWeights B c₁ c₂) :
    AvoidsPairWeights (separatedSumsetLift step A B) c₁ c₂ := by
  by_cases hM : M = 0
  · have hA_empty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hx_mem := Finset.mem_Icc.mp (hA_sub hx)
      omega
    rw [hA_empty, separatedSumsetLift_empty_left]
    exact avoidsPairWeights_empty c₁ c₂
  · refine avoidsPairWeights_separatedSumsetLift_of_abs_sub_le (by omega) ?_ hstep hA hB
    intro a₁ ha₁ a₂ ha₂
    have h₁ := Finset.mem_Icc.mp (hA_sub ha₁)
    have h₂ := Finset.mem_Icc.mp (hA_sub ha₂)
    rw [abs_le]
    omega

/-- Simultaneous cardinality multiplication and relation avoidance for `separatedSumsetLift` when
`1 ≤ c₁ + c₂`, `A ⊆ Finset.Icc 1 M`, and `((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step`. -/
theorem separatedSumsetLift_card_and_avoids {step : ℤ} {A B : Finset ℤ} {M c₁ c₂ : ℕ}
    (hA_sub : A ⊆ Finset.Icc (1 : ℤ) (M : ℤ)) (hc : 1 ≤ c₁ + c₂)
    (hstep : ((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step)
    (hA : AvoidsPairWeights A c₁ c₂) (hB : AvoidsPairWeights B c₁ c₂) :
    #(separatedSumsetLift step A B) = #A * #B ∧
      AvoidsPairWeights (separatedSumsetLift step A B) c₁ c₂ := by
  refine ⟨?_, avoidsPairWeights_separatedSumsetLift hA_sub hstep hA hB⟩
  by_cases hM : M = 0
  · have hA_empty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hx_mem := Finset.mem_Icc.mp (hA_sub hx)
      omega
    simp [hA_empty]
  · have hcz : (1 : ℤ) ≤ ((c₁ + c₂ : ℕ) : ℤ) := by exact_mod_cast hc
    have hM1_nn : (0 : ℤ) ≤ (M : ℤ) - 1 := by omega
    have hle_prod : (M : ℤ) - 1 ≤ ((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) := by nlinarith
    exact card_separatedSumsetLift_of_subset_Icc B hA_sub (by omega)

/-- Iterated `k`-fold carry-free sumset lift with fixed left digit set `A` and radix `step`. -/
def iteratedSeparatedLift (step : ℤ) (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | k + 1 => separatedSumsetLift step A (iteratedSeparatedLift step A k)

/-- Base stage `k = 0` of `iteratedSeparatedLift` is `{0}`. -/
@[scoped simp]
lemma iteratedSeparatedLift_zero (step : ℤ) (A : Finset ℤ) :
    iteratedSeparatedLift step A 0 = {0} := rfl

/-- Successor stage `k + 1` of `iteratedSeparatedLift`. -/
@[scoped simp]
lemma iteratedSeparatedLift_succ (step : ℤ) (A : Finset ℤ) (k : ℕ) :
    iteratedSeparatedLift step A (k + 1) =
      separatedSumsetLift step A (iteratedSeparatedLift step A k) := rfl

/-- Every stage `k` of `iteratedSeparatedLift step A k` has exact cardinality `(#A) ^ k` and
satisfies `AvoidsPairWeights · c₁ c₂` whenever `1 ≤ c₁ + c₂`, `A ⊆ Finset.Icc 1 M`,
`((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step`, and `AvoidsPairWeights A c₁ c₂`. -/
theorem iteratedSeparatedLift_card_and_avoids {step : ℤ} {A : Finset ℤ} {M c₁ c₂ : ℕ}
    (hA_sub : A ⊆ Finset.Icc (1 : ℤ) (M : ℤ)) (hc : 1 ≤ c₁ + c₂)
    (hstep : ((c₁ + c₂ : ℕ) : ℤ) * ((M : ℤ) - 1) < step)
    (hA : AvoidsPairWeights A c₁ c₂) (k : ℕ) :
    #(iteratedSeparatedLift step A k) = (#A) ^ k ∧
      AvoidsPairWeights (iteratedSeparatedLift step A k) c₁ c₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedSeparatedLift_succ]
    obtain ⟨hcard_next, havoid_next⟩ :=
      separatedSumsetLift_card_and_avoids hA_sub hc hstep hA ih.2
    rw [hcard_next, ih.1, pow_succ']
    exact ⟨rfl, havoid_next⟩

/-- Explicit exponential-size family for arbitrary positive weights `1 ≤ c₁` and `1 ≤ c₂`:
iterating `{1, 2}` at radix `step = c₁ + c₂ + 1` yields a `2 ^ k`-element set avoiding `(c₁, c₂)`
for every `k : ℕ`. -/
theorem iteratedSeparatedLift_pair_card_and_avoids {c₁ c₂ : ℕ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (k : ℕ) :
    #(iteratedSeparatedLift (((c₁ + c₂ : ℕ) : ℤ) + 1) ({1, 2} : Finset ℤ) k) = 2 ^ k ∧
      AvoidsPairWeights
        (iteratedSeparatedLift (((c₁ + c₂ : ℕ) : ℤ) + 1) ({1, 2} : Finset ℤ) k) c₁ c₂ := by
  have hsub : ({1, 2} : Finset ℤ) ⊆ Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ) := by decide
  have hc : 1 ≤ c₁ + c₂ := by omega
  have hstep : ((c₁ + c₂ : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1) < ((c₁ + c₂ : ℕ) : ℤ) + 1 := by omega
  have hpair : AvoidsPairWeights ({1, 2} : Finset ℤ) c₁ c₂ := avoidsPairWeights_pair hc₁ hc₂ 1 2
  have hcard12 : #({1, 2} : Finset ℤ) = 2 := by decide
  obtain ⟨hcard, havoid⟩ :=
    iteratedSeparatedLift_card_and_avoids (M := 2) hsub hc hstep hpair k
  rw [hcard12] at hcard
  exact ⟨hcard, havoid⟩

end SeparatedSumsetLift

/-! ### 6. Concrete Evaluations and Sharpness Boundary Theorems -/

section ConcreteWitnessesAndSharpness

/-- Concrete evaluation `coprimeLeftWeight 6 4 = 3`. -/
lemma coprimeLeftWeight_six_four : coprimeLeftWeight 6 4 = 3 := by decide

/-- Concrete evaluation `coprimeRightWeight 6 4 = 2`. -/
lemma coprimeRightWeight_six_four : coprimeRightWeight 6 4 = 2 := by decide

/-- Concrete evaluation `coprimeLeftWeight 12 18 = 2`. -/
lemma coprimeLeftWeight_twelve_eighteen : coprimeLeftWeight 12 18 = 2 := by decide

/-- Concrete evaluation `coprimeRightWeight 12 18 = 3`. -/
lemma coprimeRightWeight_twelve_eighteen : coprimeRightWeight 12 18 = 3 := by decide

/-- Concrete GCD reduction equivalence: avoiding `(6, 4)` is equivalent to avoiding `(3, 2)`. -/
theorem avoidsPairWeights_six_four_iff (S : Finset ℤ) :
    AvoidsPairWeights S 6 4 ↔ AvoidsPairWeights S 3 2 := by
  have hiff := avoidsPairWeights_iff_coprime (S := S) (c₁ := 6) (c₂ := 4) (by decide) (by decide)
  rwa [coprimeLeftWeight_six_four, coprimeRightWeight_six_four] at hiff

/-- Concrete residue fiber evaluation: the even elements of `[1, 6]` form `{2, 4, 6}`. -/
lemma modResidueFiber_Icc_one_six_even :
    modResidueFiber (Finset.Icc 1 6) 2 0 = {2, 4, 6} := by decide

/-- Concrete dense residue fiber modulo `3`: on `{1, 2, 4, 5, 7, 10}`, residue `1` extracts four of
the six elements `{1, 4, 7, 10}`. -/
lemma modResidueFiber_mod_three_witness :
    modResidueFiber ({1, 2, 4, 5, 7, 10} : Finset ℤ) 3 1 = {1, 4, 7, 10} := by decide

/-- Concrete positive-scale evaluation `affineScaleShift 3 1 {1, 2, 4} = {4, 7, 13}`. -/
lemma affineScaleShift_three_one_witness :
    affineScaleShift 3 1 ({1, 2, 4} : Finset ℤ) = {4, 7, 13} := by decide

/-- Concrete negative-scale evaluation `affineScaleShift (-2) 5 {1, 2, 4} = {-3, 1, 3}`. -/
lemma affineScaleShift_neg_two_five_witness :
    affineScaleShift (-2) 5 ({1, 2, 4} : Finset ℤ) = {-3, 1, 3} := by decide

/-- Zero-scale collapse: for every nonempty set `A`, `affineScaleShift 0 r A` collapses to `{r}`. -/
theorem affineScaleShift_zero_eq_singleton {r : ℤ} {A : Finset ℤ} (hA : A.Nonempty) :
    affineScaleShift 0 r A = {r} := by
  ext y
  simp only [mem_affineScaleShift_iff, zero_mul, zero_add, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ Exists.elim hA fun a ha ↦ ⟨a, ha, h.symm⟩⟩

/-- **Boundary Sharpness for `q ≠ 0` in `affineScaleShift`**: at `q = 0`, `affineScaleShift 0 5`
collapses `{1, 2, 3}` from cardinality `3` to cardinality `1`, and produces `{5}` satisfying
`AvoidsPairWeights {5} 1 1` even though `{1, 2, 3}` fails `AvoidsPairWeights {1, 2, 3} 1 1`
(via `1 + 3 = 2 * 2`). -/
theorem affineScaleShift_zero_degeneracy_witness :
    affineScaleShift 0 5 ({1, 2, 3} : Finset ℤ) = {5} ∧
      #(affineScaleShift 0 5 ({1, 2, 3} : Finset ℤ)) = 1 ∧
      AvoidsPairWeights (affineScaleShift 0 5 ({1, 2, 3} : Finset ℤ)) 1 1 ∧
      ¬ AvoidsPairWeights ({1, 2, 3} : Finset ℤ) 1 1 := by
  have heq : affineScaleShift 0 5 ({1, 2, 3} : Finset ℤ) = {5} := by decide
  refine ⟨heq, ?_, ?_, fun havoid ↦ ?_⟩
  · rw [heq]
    rfl
  · rw [heq]
    exact avoidsPairWeights_singleton 5 1 1
  · have h123 : (1 : ℤ) * 1 + (1 : ℤ) * 3 = ((1 + 1 : ℕ) : ℤ) * 2 := by norm_num
    exact absurd (havoid 1 (by decide) 3 (by decide) 2 (by decide) h123).1 (by decide)

/-- Concrete producer: `{1, 2}` avoids `(1, 1)`. -/
lemma avoidsPairWeights_one_two_one_one :
    AvoidsPairWeights ({1, 2} : Finset ℤ) 1 1 :=
  avoidsPairWeights_pair (by decide) (by decide) 1 2

/-- **Boundary Sharpness at `step = 1` on `{1, 2}`**: although `{1, 2} ⊆ [1, 2]` avoids `(1, 1)`,
taking `step = 1 < M = 2` causes both cardinality loss (`# = 3 < 4`) and progression formation
(`2 + 4 = 2 * 3` inside `separatedSumsetLift 1 {1, 2} {1, 2} = {2, 3, 4}`). -/
theorem separatedSumsetLift_step_one_one_two :
    separatedSumsetLift 1 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {2, 3, 4} ∧
      #(separatedSumsetLift 1 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) = 3 ∧
      ¬ AvoidsPairWeights (separatedSumsetLift 1 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) 1 1 := by
  have heval : separatedSumsetLift 1 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {2, 3, 4} := by
    decide
  refine ⟨heval, ?_, fun havoid ↦ ?_⟩
  · rw [heval]
    decide
  · rw [heval] at havoid
    have hrel : (1 : ℤ) * 2 + (1 : ℤ) * 4 = ((1 + 1 : ℕ) : ℤ) * 3 := by norm_num
    exact absurd (havoid 2 (by decide) 4 (by decide) 3 (by decide) hrel).1 (by decide)

/-- **Exact Threshold Sharpness at `step = 2 = (1 + 1) * (2 - 1)` on `{1, 2}`**: at `step = 2`,
`separatedSumsetLift 2 {1, 2} {1, 2} = {3, 4, 5, 6}` is already injective (`# = 4`), yet fails
`AvoidsPairWeights · 1 1` via the cross-block progression `3 + 5 = 2 * 4`. -/
theorem separatedSumsetLift_step_two_one_two :
    separatedSumsetLift 2 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {3, 4, 5, 6} ∧
      #(separatedSumsetLift 2 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) = 4 ∧
      ¬ AvoidsPairWeights (separatedSumsetLift 2 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) 1 1 := by
  have heval : separatedSumsetLift 2 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {3, 4, 5, 6} := by
    decide
  refine ⟨heval, ?_, fun havoid ↦ ?_⟩
  · rw [heval]
    decide
  · rw [heval] at havoid
    have hrel : (1 : ℤ) * 3 + (1 : ℤ) * 5 = ((1 + 1 : ℕ) : ℤ) * 4 := by norm_num
    exact absurd (havoid 3 (by decide) 5 (by decide) 4 (by decide) hrel).1 (by decide)

/-- **Threshold Success at `step = 3 = (1 + 1) * (2 - 1) + 1` on `{1, 2}`**: increasing `step`
from `2` to `3` yields `separatedSumsetLift 3 {1, 2} {1, 2} = {4, 5, 7, 8}`, which has exact
cardinality `4` and avoids `(1, 1)`. -/
theorem separatedSumsetLift_step_three_one_two :
    separatedSumsetLift 3 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {4, 5, 7, 8} ∧
      #(separatedSumsetLift 3 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) = 4 ∧
      AvoidsPairWeights (separatedSumsetLift 3 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ)) 1 1 := by
  have heval : separatedSumsetLift 3 ({1, 2} : Finset ℤ) ({1, 2} : Finset ℤ) = {4, 5, 7, 8} := by
    decide
  obtain ⟨hcard, havoid⟩ :=
    separatedSumsetLift_card_and_avoids (step := 3) (M := 2) (c₁ := 1) (c₂ := 1)
      (by decide) (by decide) (by decide)
      avoidsPairWeights_one_two_one_one avoidsPairWeights_one_two_one_one
  have h12 : #({1, 2} : Finset ℤ) = 2 := by decide
  rw [h12] at hcard
  exact ⟨heval, hcard, havoid⟩

/-- Concrete three-element producer: `{1, 2, 4}` avoids `(1, 1)`. -/
lemma avoidsPairWeights_one_two_four_one_one : AvoidsPairWeights ({1, 2, 4} : Finset ℤ) 1 1 := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
  push_cast at heq
  omega

/-- Weight sensitivity: `{1, 2, 4}` avoids `(1, 1)` yet fails to avoid `(2, 1)` via
`2 * 1 + 1 * 4 = 3 * 2`. -/
lemma not_avoidsPairWeights_one_two_four_two_one : ¬ AvoidsPairWeights ({1, 2, 4} : Finset ℤ) 2 1 :=
  fun havoid ↦ absurd
    (havoid 1 (by decide) 4 (by decide) 2 (by decide) (by norm_num)).1 (by decide)

/-- **Exact Threshold Sharpness at `step = 6 = (1 + 1) * (4 - 1)` on `{1, 2, 4}`**: at `step = 6`,
`separatedSumsetLift 6 {1, 2, 4} {1, 2, 4}` has size `9` yet contains `10 + 16 = 2 * 13`
(`10 = 4 + 6 * 1`, `16 = 4 + 6 * 2`, `13 = 1 + 6 * 2`). -/
theorem not_avoidsPairWeights_lift_six_one_two_four :
    #(separatedSumsetLift 6 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ)) = 9 ∧
      ¬ AvoidsPairWeights
        (separatedSumsetLift 6 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ)) 1 1 := by
  have hcard3 : #({1, 2, 4} : Finset ℤ) = 3 := by decide
  have hmul := card_separatedSumsetLift_of_subset_Icc (step := 6) (M := 4)
    (A := ({1, 2, 4} : Finset ℤ)) ({1, 2, 4} : Finset ℤ) (by decide) (by omega)
  rw [hcard3] at hmul
  refine ⟨hmul, fun havoid ↦ ?_⟩
  have hrel : (1 : ℤ) * 10 + (1 : ℤ) * 16 = ((1 + 1 : ℕ) : ℤ) * 13 := by norm_num
  exact absurd (havoid 10 (by decide) 16 (by decide) 13 (by decide) hrel).1 (by decide)

/-- **Nine-Element Progression-Free Lift at `step = 7` on `{1, 2, 4}`**: since
`(1 + 1) * (4 - 1) = 6 < 7`, `separatedSumsetLift 7 {1, 2, 4} {1, 2, 4}` has exact cardinality `9`
and avoids both `(1, 1)` and `(2, 2)`. -/
theorem separatedSumsetLift_seven_one_two_four :
    #(separatedSumsetLift 7 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ)) = 9 ∧
      AvoidsPairWeights
        (separatedSumsetLift 7 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ)) 1 1 ∧
      AvoidsPairWeights
        (separatedSumsetLift 7 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ)) 2 2 := by
  have hcard3 : #({1, 2, 4} : Finset ℤ) = 3 := by decide
  obtain ⟨hcard, havoid11⟩ :=
    separatedSumsetLift_card_and_avoids (step := 7) (M := 4) (c₁ := 1) (c₂ := 1)
      (by decide) (by decide) (by decide)
      avoidsPairWeights_one_two_four_one_one avoidsPairWeights_one_two_four_one_one
  rw [hcard3] at hcard
  have havoid22 := (avoidsPairWeights_mul_left_iff
    (S := separatedSumsetLift 7 ({1, 2, 4} : Finset ℤ) ({1, 2, 4} : Finset ℤ))
    (k := 2) (c₁ := 1) (c₂ := 1) (by decide)).mpr havoid11
  exact ⟨hcard, havoid11, havoid22⟩

/-- Concrete three-element producer for asymmetric weights: `{1, 2, 5}` avoids `(2, 1)`. -/
lemma avoidsPairWeights_one_two_five_two_one :
    AvoidsPairWeights ({1, 2, 5} : Finset ℤ) 2 1 := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
  push_cast at heq
  omega

/-- `{1, 2, 5}` also avoids `(1, 1)`. -/
lemma avoidsPairWeights_one_two_five_one_one :
    AvoidsPairWeights ({1, 2, 5} : Finset ℤ) 1 1 := by
  intro s₁ hs₁ s₂ hs₂ s₃ hs₃ heq
  simp only [mem_insert, mem_singleton] at hs₁ hs₂ hs₃
  push_cast at heq
  omega

/-- **Asymmetric Threshold Sharpness at `step = 12 = (2 + 1) * (5 - 1)` on `{1, 2, 5}`**: at
`step = 12`, `separatedSumsetLift 12 {1, 2, 5} {1, 2, 5}` has size `9` yet fails
`AvoidsPairWeights · 2 1` via `2 * 29 + 1 * 17 = 3 * 25`
(`29 = 5 + 12 * 2`, `17 = 5 + 12 * 1`, `25 = 1 + 12 * 2`). -/
theorem not_avoidsPairWeights_lift_twelve_one_two_five :
    #(separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) = 9 ∧
      ¬ AvoidsPairWeights
        (separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) 2 1 := by
  have hcard3 : #({1, 2, 5} : Finset ℤ) = 3 := by decide
  have hcard9 : #(separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) = 9 := by
    have hmul :=
      card_separatedSumsetLift_of_subset_Icc (step := 12) (M := 5)
        (A := ({1, 2, 5} : Finset ℤ)) ({1, 2, 5} : Finset ℤ) (by decide) (by omega)
    rw [hmul, hcard3]
  refine ⟨hcard9, fun havoid ↦ ?_⟩
  have h29 : (29 : ℤ) ∈ separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ) := by
    decide
  have h17 : (17 : ℤ) ∈ separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ) := by
    decide
  have h25 : (25 : ℤ) ∈ separatedSumsetLift 12 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ) := by
    decide
  have hrel : (2 : ℤ) * 29 + (1 : ℤ) * 17 = ((2 + 1 : ℕ) : ℤ) * 25 := by norm_num
  exact absurd (havoid 29 h29 17 h17 25 h25 hrel).1 (by decide)

/-- **Simultaneous Nine-Element Lift at `step = 13` on `{1, 2, 5}`**: since
`(2 + 1) * (5 - 1) = 12 < 13`, `separatedSumsetLift 13 {1, 2, 5} {1, 2, 5}` has exact cardinality
`9` and simultaneously avoids `(2, 1)`, `(1, 2)`, and `(1, 1)`. -/
theorem separatedSumsetLift_thirteen_one_two_five :
    #(separatedSumsetLift 13 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) = 9 ∧
      AvoidsPairWeights
        (separatedSumsetLift 13 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) 2 1 ∧
      AvoidsPairWeights
        (separatedSumsetLift 13 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) 1 2 ∧
      AvoidsPairWeights
        (separatedSumsetLift 13 ({1, 2, 5} : Finset ℤ) ({1, 2, 5} : Finset ℤ)) 1 1 := by
  have hcard3 : #({1, 2, 5} : Finset ℤ) = 3 := by decide
  obtain ⟨hcard, havoid21⟩ :=
    separatedSumsetLift_card_and_avoids (step := 13) (M := 5) (c₁ := 2) (c₂ := 1)
      (by decide) (by decide) (by decide)
      avoidsPairWeights_one_two_five_two_one avoidsPairWeights_one_two_five_two_one
  rw [hcard3] at hcard
  have havoid11 :=
    avoidsPairWeights_separatedSumsetLift (step := 13) (M := 5) (c₁ := 1) (c₂ := 1)
      (by decide) (by decide)
      avoidsPairWeights_one_two_five_one_one avoidsPairWeights_one_two_five_one_one
  exact ⟨hcard, havoid21, havoid21.symm_weights, havoid11⟩

end ConcreteWitnessesAndSharpness

end Additive.ConvexShell.ModularFiberLift
