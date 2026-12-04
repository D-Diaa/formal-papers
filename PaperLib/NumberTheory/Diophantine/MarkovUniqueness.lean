/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frobenius's Markov Uniqueness Conjecture

Defines positive integer Markov triples, Markov numbers, and Frobenius's Markov uniqueness
conjecture (1913) stating that the largest entry of an ordered positive integer Markov triple
uniquely determines the remaining two entries, alongside unconditional uniqueness proofs for the
initial Markov numbers `1`, `2`, and `5` and a non-Markov sharpness witness at `3`. All results
are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.IsPositiveMarkovTriple`: predicate for positive integer solutions
  `(x, y, z)` to `x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z`.
* `PaperLib.NumberTheory.IsMarkovNumber`: predicate asserting that `m : ℕ` appears in a positive
  integer Markov triple.
* `PaperLib.NumberTheory.MarkovUniquenessConjecture`: Frobenius's conjecture that any two ordered
  positive integer Markov triples `1 ≤ x₁ ≤ y₁ ≤ m` and `1 ≤ x₂ ≤ y₂ ≤ m` sharing the largest
  entry `m` coincide (`x₁ = x₂ ∧ y₁ = y₂`).

## Main results

* `PaperLib.NumberTheory.uniqueness_for_one`, `PaperLib.NumberTheory.uniqueness_for_two`,
  `PaperLib.NumberTheory.uniqueness_for_five`: unconditional uniqueness for `m = 1, 2, 5`.
* `PaperLib.NumberTheory.not_isMarkovNumber_three`: sharpness witness showing `3` is not a Markov
  number.
* `PaperLib.NumberTheory.MarkovUniquenessConjecture.eq_of_isPositiveMarkovTriple`: conditional
  uniqueness of the smaller coordinates under `MarkovUniquenessConjecture`.

## References

* G. Frobenius, *Über die Markoffschen Zahlen*, Sitzungsberichte der Königlich Preußischen
  Akademie der Wissenschaften zu Berlin (1913), 458--487.
* M. Aigner, *Markov's Theorem and 100 Years of the Uniqueness Conjecture*, Springer (2013),
  doi:10.1007/978-3-319-00888-2.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press (2008), doi:10.1093/oso/9780199219858.001.0001.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004),
  doi:10.1007/978-0-387-26677-0.
-/

public section

namespace PaperLib.NumberTheory

/-! ### Positive Markov triples and Frobenius's uniqueness conjecture -/

/-- A triple `(x, y, z)` of natural numbers is a *positive Markov triple* if `x, y, z > 0` and
`x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z` in `ℤ`. -/
def IsPositiveMarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * x * y * z

/-- Unfolding `IsPositiveMarkovTriple x y z` to positivity and the integer Markov equation. -/
theorem isPositiveMarkovTriple_iff {x y z : ℕ} :
    IsPositiveMarkovTriple x y z ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * x * y * z :=
  Iff.rfl

/-- Positivity of the first coordinate of a positive Markov triple. -/
theorem IsPositiveMarkovTriple.pos₁ {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) : 0 < x :=
  h.1

/-- Positivity of the second coordinate of a positive Markov triple. -/
theorem IsPositiveMarkovTriple.pos₂ {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) : 0 < y :=
  h.2.1

/-- Positivity of the third coordinate of a positive Markov triple. -/
theorem IsPositiveMarkovTriple.pos₃ {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) : 0 < z :=
  h.2.2.1

/-- The Diophantine equation satisfied by a positive Markov triple. -/
theorem IsPositiveMarkovTriple.eq {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) :
    (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * x * y * z :=
  h.2.2.2

/-- Symmetry of `IsPositiveMarkovTriple` in its first two entries. -/
theorem IsPositiveMarkovTriple.swap₁₂ {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) :
    IsPositiveMarkovTriple y x z :=
  ⟨h.pos₂, h.pos₁, h.pos₃, by linear_combination h.eq⟩

/-- Symmetry of `IsPositiveMarkovTriple` in its last two entries. -/
theorem IsPositiveMarkovTriple.swap₂₃ {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) :
    IsPositiveMarkovTriple x z y :=
  ⟨h.pos₁, h.pos₃, h.pos₂, by linear_combination h.eq⟩

/-- Cyclic permutation invariance of `IsPositiveMarkovTriple`. -/
theorem IsPositiveMarkovTriple.rotate {x y z : ℕ} (h : IsPositiveMarkovTriple x y z) :
    IsPositiveMarkovTriple y z x :=
  ⟨h.pos₂, h.pos₃, h.pos₁, by linear_combination h.eq⟩

/-- A triple `(x, y, z)` with `x = 0` is never a positive Markov triple. -/
@[simp]
theorem not_isPositiveMarkovTriple_zero_left (y z : ℕ) : ¬ IsPositiveMarkovTriple 0 y z :=
  fun h ↦ Nat.lt_irrefl 0 h.pos₁

/-- A triple `(x, y, z)` with `y = 0` is never a positive Markov triple. -/
@[simp]
theorem not_isPositiveMarkovTriple_zero_middle (x z : ℕ) : ¬ IsPositiveMarkovTriple x 0 z :=
  fun h ↦ Nat.lt_irrefl 0 h.pos₂

/-- A triple `(x, y, z)` with `z = 0` is never a positive Markov triple. -/
@[simp]
theorem not_isPositiveMarkovTriple_zero_right (x y : ℕ) : ¬ IsPositiveMarkovTriple x y 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos₃

/-- A natural number `m` is a *Markov number* if it occurs as an entry of a positive integer
Markov triple. -/
def IsMarkovNumber (m : ℕ) : Prop :=
  ∃ x y : ℕ, IsPositiveMarkovTriple x y m

/-- Unfolding `IsMarkovNumber m`. -/
theorem isMarkovNumber_iff {m : ℕ} :
    IsMarkovNumber m ↔ ∃ x y : ℕ, IsPositiveMarkovTriple x y m :=
  Iff.rfl

/-- `0` is not a Markov number. -/
@[simp]
theorem not_isMarkovNumber_zero : ¬ IsMarkovNumber 0 :=
  fun ⟨x, y, h⟩ ↦ not_isPositiveMarkovTriple_zero_right x y h

/-- **Frobenius's Markov Uniqueness Conjecture (1913).** Every positive integer `m` is the largest
entry of at most one ordered positive integer Markov triple `(x, y, m)` with `x ≤ y ≤ m`. -/
def MarkovUniquenessConjecture : Prop :=
  ∀ x₁ y₁ x₂ y₂ m : ℕ,
    IsPositiveMarkovTriple x₁ y₁ m →
    IsPositiveMarkovTriple x₂ y₂ m →
    x₁ ≤ y₁ → y₁ ≤ m → x₂ ≤ y₂ → y₂ ≤ m →
    x₁ = x₂ ∧ y₁ = y₂

/-- Unfolding `MarkovUniquenessConjecture`. -/
theorem markovUniquenessConjecture_iff :
    MarkovUniquenessConjecture ↔
      ∀ x₁ y₁ x₂ y₂ m : ℕ,
        IsPositiveMarkovTriple x₁ y₁ m →
        IsPositiveMarkovTriple x₂ y₂ m →
        x₁ ≤ y₁ → y₁ ≤ m → x₂ ≤ y₂ → y₂ ≤ m →
        x₁ = x₂ ∧ y₁ = y₂ :=
  Iff.rfl

/-! ### Unconditional small Markov numbers and uniqueness cases -/

/-- `(1, 1, 1)` is a positive Markov triple. -/
@[simp]
theorem isPositiveMarkovTriple_one_one_one : IsPositiveMarkovTriple 1 1 1 := by
  rw [isPositiveMarkovTriple_iff]
  norm_num

/-- `(1, 1, 2)` is a positive Markov triple. -/
@[simp]
theorem isPositiveMarkovTriple_one_one_two : IsPositiveMarkovTriple 1 1 2 := by
  rw [isPositiveMarkovTriple_iff]
  norm_num

/-- `(1, 2, 5)` is a positive Markov triple. -/
@[simp]
theorem isPositiveMarkovTriple_one_two_five : IsPositiveMarkovTriple 1 2 5 := by
  rw [isPositiveMarkovTriple_iff]
  norm_num

/-- `1` is a Markov number. -/
@[simp]
theorem isMarkovNumber_one : IsMarkovNumber 1 :=
  ⟨1, 1, isPositiveMarkovTriple_one_one_one⟩

/-- `2` is a Markov number. -/
@[simp]
theorem isMarkovNumber_two : IsMarkovNumber 2 :=
  ⟨1, 1, isPositiveMarkovTriple_one_one_two⟩

/-- `5` is a Markov number. -/
@[simp]
theorem isMarkovNumber_five : IsMarkovNumber 5 :=
  ⟨1, 2, isPositiveMarkovTriple_one_two_five⟩

/-- `1`, `2`, and `5` are Markov numbers. -/
theorem isMarkovNumber_one_two_five :
    IsMarkovNumber 1 ∧ IsMarkovNumber 2 ∧ IsMarkovNumber 5 :=
  ⟨isMarkovNumber_one, isMarkovNumber_two, isMarkovNumber_five⟩

/-- Unconditional uniqueness at `m = 1`: `(1, 1, 1)` is the unique ordered positive Markov triple
with largest entry `1`. -/
theorem uniqueness_for_one {x y : ℕ} (h : IsPositiveMarkovTriple x y 1)
    (hxy : x ≤ y) (hy1 : y ≤ 1) : x = 1 ∧ y = 1 := by
  have hx := h.pos₁
  have hy := h.pos₂
  omega

/-- Unconditional uniqueness at `m = 2`: `(1, 1, 2)` is the unique ordered positive Markov triple
with largest entry `2`. -/
theorem uniqueness_for_two {x y : ℕ} (h : IsPositiveMarkovTriple x y 2)
    (hxy : x ≤ y) (hy2 : y ≤ 2) : x = 1 ∧ y = 1 := by
  have hx := h.pos₁
  have hy := h.pos₂
  have heq := h.eq
  have hx2 : x ≤ 2 := le_trans hxy hy2
  interval_cases x <;> interval_cases y <;> omega

/-- Unconditional uniqueness at `m = 5`: `(1, 2, 5)` is the unique ordered positive Markov triple
with largest entry `5`. -/
theorem uniqueness_for_five {x y : ℕ} (h : IsPositiveMarkovTriple x y 5)
    (hxy : x ≤ y) (hy5 : y ≤ 5) : x = 1 ∧ y = 2 := by
  have hx := h.pos₁
  have hy := h.pos₂
  have heq := h.eq
  have hx5 : x ≤ 5 := le_trans hxy hy5
  interval_cases x <;> interval_cases y <;> omega

private lemma no_pos_sol_le {x y : ℕ} (hxy : x ≤ y) (hx : 0 < x)
    (heq : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 9 = 9 * x * y)
    (ih : ∀ m < x + y, ∀ u v : ℕ, u + v = m → 0 < u → 0 < v →
      (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + 9 ≠ 9 * u * v) : False := by
  -- Step 1: Bound `y < 9 * x` since `x ^ 2 + 9 > 0`.
  have hlt_9x : y < 9 * x := by
    by_contra hge
    have hge' : (9 : ℤ) * x ≤ y := by exact_mod_cast Nat.le_of_not_lt hge
    have hyz : (0 : ℤ) < y := by exact_mod_cast lt_of_lt_of_le hx hxy
    have hprod : (9 : ℤ) * x * y ≤ (y : ℤ) ^ 2 := by
      simpa only [sq] using mul_le_mul_of_nonneg_right hge' hyz.le
    linarith [sq_nonneg (x : ℤ), hprod, heq]
  -- Step 2: Check `x = 1` exhaustively; for `x ≥ 2`, apply Vieta descent to `(x, 9 * x - y)`.
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx) with hx1 | hx2
  · subst hx1
    have hy9 : y < 9 := by omega
    have hy0 : 0 < y := lt_of_lt_of_le (by omega) hxy
    interval_cases y <;> norm_num at heq
  · have hgt_8x : 8 * x < y := by
      by_contra hle8
      have hle8z : (y : ℤ) ≤ 8 * x := by exact_mod_cast Nat.le_of_not_lt hle8
      have hx_le : (x : ℤ) ≤ y := by exact_mod_cast hxy
      have hx2z : (2 : ℤ) ≤ x := by exact_mod_cast hx2
      have hquad : (0 : ℤ) ≤ ((y : ℤ) - x) * (8 * x - y) :=
        mul_nonneg (sub_nonneg.mpr hx_le) (sub_nonneg.mpr hle8z)
      have hsq : (4 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith [hx2z]
      have hid : ((y : ℤ) - x) * (8 * x - y) + ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 9 - 9 * x * y) =
          9 - 7 * (x : ℤ) ^ 2 := by ring
      linarith [hquad, hsq, hid, heq]
    have hy' : 0 < 9 * x - y := by omega
    exact ih (x + (9 * x - y)) (by omega) x (9 * x - y) rfl hx hy' (by
      push_cast [Nat.le_of_lt hlt_9x]
      linear_combination heq)

private lemma no_pos_sol_aux : ∀ s x y : ℕ, x + y = s → 0 < x → 0 < y →
    (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 9 ≠ 9 * x * y := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x y hs hx hy heq
    subst hs
    rcases le_total x y with hxy | hyx
    · exact no_pos_sol_le hxy hx heq ih
    · exact no_pos_sol_le hyx hy (by linear_combination heq) fun m hm u v huv hu hv ↦
        ih m (by omega) u v huv hu hv

/-- Sharpness and non-tautology witness: `3` is not a Markov number. -/
theorem not_isMarkovNumber_three : ¬ IsMarkovNumber 3 := by
  rintro ⟨x, y, h⟩
  exact no_pos_sol_aux (x + y) x y rfl h.pos₁ h.pos₂ (by linear_combination h.eq)

/-! ### Conditional uniqueness corollary -/

/-- Assuming Frobenius's Markov Uniqueness Conjecture, any two ordered positive Markov triples
sharing the largest entry `m` have identical smaller entries. -/
theorem MarkovUniquenessConjecture.eq_of_isPositiveMarkovTriple
    (hU : MarkovUniquenessConjecture) {x₁ y₁ x₂ y₂ m : ℕ}
    (h₁ : IsPositiveMarkovTriple x₁ y₁ m) (h₂ : IsPositiveMarkovTriple x₂ y₂ m)
    (hxy₁ : x₁ ≤ y₁) (hym₁ : y₁ ≤ m) (hxy₂ : x₂ ≤ y₂) (hym₂ : y₂ ≤ m) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  hU x₁ y₁ x₂ y₂ m h₁ h₂ hxy₁ hym₁ hxy₂ hym₂

end PaperLib.NumberTheory
