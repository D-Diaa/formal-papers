/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsThree

/-!
# Four-Variable Clutter Expansions, Symmetric Vertices, and Symmetric Lines

This module establishes the `Fin 4` case-split and 16-subset expansions (`fin4_eq_cases`,
`sum_finset_fin4`), the closed-form clutter-probability formulas for the seven canonical `Fin 4`
threshold clutters, the quadratic discriminant nonnegativity helper (`quad_nonneg_of_disc_nonneg`),
and the half-threshold vertex, line, curve, and star bounds (`vert4_half_bound`,
`c41_line_bound`, `curve2_bound`, `star3_bound`), corresponding.

## Main declarations

* `ProbabilityTheory.fin4_eq_cases`, `ProbabilityTheory.quad_nonneg_of_disc_nonneg`
* `ProbabilityTheory.vert4_half_bound`, `ProbabilityTheory.c41_line_bound`,
  `ProbabilityTheory.curve2_bound`, `ProbabilityTheory.star3_bound`
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Quadratic Helper and Explicit Subset Expansions on `Fin 4` -/

section ClutterFormulas

/-- Exhaustive four-case split for elements of `Fin 4`. -/
theorem fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-- A homogeneous binary quadratic form `α * q^2 + β * (p * q) + γ * p^2` with `0 ≤ α`, `0 ≤ γ`,
and nonnegative discriminant `0 ≤ 4 * α * γ - β^2` is nonnegative for all `p, q : ℝ`. -/
theorem quad_nonneg_of_disc_nonneg {α β γ p q : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hdisc : 0 ≤ 4 * α * γ - β ^ 2) :
    0 ≤ α * q ^ 2 + β * (p * q) + γ * p ^ 2 := by
  by_cases hα0 : α = 0
  · subst hα0
    have hβ0 : β = 0 := by nlinarith [sq_nonneg β]
    subst hβ0; simp only [zero_mul, add_zero, zero_add]; positivity
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hid : 4 * α * (α * q ^ 2 + β * (p * q) + γ * p ^ 2) =
        (2 * α * q + β * p) ^ 2 + (4 * α * γ - β ^ 2) * p ^ 2 := by ring
    have hnn : 0 ≤ 4 * α * (α * q ^ 2 + β * (p * q) + γ * p ^ 2) := by rw [hid]; positivity
    nlinarith

/-- Expansion of a sum over all 16 subsets of `Fin 4`. -/
theorem sum_finset_fin4 (F : Finset (Fin 4) → ℝ) :
    (∑ S : Finset (Fin 4), F S) =
      F ∅ + F {0} + F {1} + F {2} + F {3} +
        F {0, 1} + F {0, 2} + F {0, 3} + F {1, 2} + F {1, 3} + F {2, 3} +
        F {0, 1, 2} + F {0, 1, 3} + F {0, 2, 3} + F {1, 2, 3} + F {0, 1, 2, 3} := by
  rw [sum_finset_succAbove (0 : Fin 4), sum_finset_fin3]
  have hm0 : ({0} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {1} := by decide
  have hm1 : ({1} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {2} := by decide
  have hm2 : ({2} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {3} := by decide
  have hm01 : ({0, 1} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {1, 2} := by decide
  have hm02 : ({0, 2} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {1, 3} := by decide
  have hm12 : ({1, 2} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {2, 3} := by decide
  have hm012 : ({0, 1, 2} : Finset (Fin 3)).map (0 : Fin 4).succAboveEmb = {1, 2, 3} := by decide
  simp only [map_empty, insert_empty_eq, hm0, hm1, hm2, hm01, hm02, hm12, hm012]
  ring

private lemma sdiff_fin4_all :
    univ \ (∅ : Finset (Fin 4)) = {0, 1, 2, 3} ∧
    univ \ ({0} : Finset (Fin 4)) = {1, 2, 3} ∧
    univ \ ({1} : Finset (Fin 4)) = {0, 2, 3} ∧
    univ \ ({2} : Finset (Fin 4)) = {0, 1, 3} ∧
    univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} ∧
    univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} ∧
    univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} ∧
    univ \ ({0, 3} : Finset (Fin 4)) = {1, 2} ∧
    univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} ∧
    univ \ ({1, 3} : Finset (Fin 4)) = {0, 2} ∧
    univ \ ({2, 3} : Finset (Fin 4)) = {0, 1} ∧
    univ \ ({0, 1, 2} : Finset (Fin 4)) = {3} ∧
    univ \ ({0, 1, 3} : Finset (Fin 4)) = {2} ∧
    univ \ ({0, 2, 3} : Finset (Fin 4)) = {1} ∧
    univ \ ({1, 2, 3} : Finset (Fin 4)) = {0} ∧
    univ \ ({0, 1, 2, 3} : Finset (Fin 4)) = ∅ := by decide

private lemma clutterProb_filter_fin4_eq (P : Finset (Fin 4) → Prop) [DecidablePred P]
    (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter P) μ w =
      (if P ∅ then (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) else 0) +
      (if P {0} then (μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) else 0) +
      (if P {1} then (μ 1 / w 1) * (1 - μ 0 / w 0) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) else 0) +
      (if P {2} then (μ 2 / w 2) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 3 / w 3) else 0) +
      (if P {3} then (μ 3 / w 3) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) else 0) +
      (if P {0, 1} then (μ 0 / w 0) * (μ 1 / w 1) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) else 0) +
      (if P {0, 2} then (μ 0 / w 0) * (μ 2 / w 2) * (1 - μ 1 / w 1) * (1 - μ 3 / w 3) else 0) +
      (if P {0, 3} then (μ 0 / w 0) * (μ 3 / w 3) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) else 0) +
      (if P {1, 2} then (μ 1 / w 1) * (μ 2 / w 2) * (1 - μ 0 / w 0) * (1 - μ 3 / w 3) else 0) +
      (if P {1, 3} then (μ 1 / w 1) * (μ 3 / w 3) * (1 - μ 0 / w 0) * (1 - μ 2 / w 2) else 0) +
      (if P {2, 3} then (μ 2 / w 2) * (μ 3 / w 3) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) else 0) +
      (if P {0, 1, 2} then (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2) * (1 - μ 3 / w 3) else 0) +
      (if P {0, 1, 3} then (μ 0 / w 0) * (μ 1 / w 1) * (μ 3 / w 3) * (1 - μ 2 / w 2) else 0) +
      (if P {0, 2, 3} then (μ 0 / w 0) * (μ 2 / w 2) * (μ 3 / w 3) * (1 - μ 1 / w 1) else 0) +
      (if P {1, 2, 3} then (μ 1 / w 1) * (μ 2 / w 2) * (μ 3 / w 3) * (1 - μ 0 / w 0) else 0) +
      (if P {0, 1, 2, 3} then (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2) * (μ 3 / w 3) else 0) := by
  rw [clutterProb_eq_sum_univ_ite, sum_finset_fin4]
  have hs := sdiff_fin4_all
  simp only [mem_filter, mem_univ, true_and, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  repeat rw [prod_insert (by decide)]
  simp only [prod_empty, prod_singleton]
  repeat refine congrArg₂ (· + ·) ?_ (by split_ifs <;> ring)
  split_ifs <;> ring

/-- Closed form of `clutterProb` on `C_{4.1} = {S : #S ≤ 1}`. -/
theorem clutterProb_c41_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ w =
      (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) +
        (μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) +
        (μ 1 / w 1) * (1 - μ 0 / w 0) * (1 - μ 2 / w 2) * (1 - μ 3 / w 3) +
        (μ 2 / w 2) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 3 / w 3) +
        (μ 3 / w 3) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on `C_{4.2} = {S : #S ≤ 1 ∨ S = {0, 1}}`. -/
theorem clutterProb_c42_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}) μ w =
      (1 - μ 2 / w 2) * (1 - μ 3 / w 3) +
        (μ 2 / w 2 + μ 3 / w 3 - 2 * (μ 2 / w 2) * (μ 3 / w 3)) *
          (1 - μ 0 / w 0) * (1 - μ 1 / w 1) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on `C_{4.5} = {S : (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}}`. -/
theorem clutterProb_c45_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) μ w =
      (1 - μ 3 / w 3) * (1 - (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2)) +
        (μ 3 / w 3) * (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on `C_{4.6} = {S : 3 ∉ S ∨ S = {3}}` (`Star3`). -/
theorem clutterProb_c46_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ 3 ∉ S ∨ S = {3}) μ w =
      1 - (μ 3 / w 3) * (1 - (1 - μ 0 / w 0) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2)) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on
`C_{4.7} = {S : (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3}}`. -/
theorem clutterProb_c47_eq (μ w : Fin 4 → ℝ) :
    clutterProb
        (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3})
        μ w =
      (1 - μ 3 / w 3) * (1 - (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2)) +
        (μ 3 / w 3) * (1 - μ 1 / w 1) * (1 - μ 2 / w 2) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on `C_{4.11} = {S : #S ≤ 2}`. -/
theorem clutterProb_c411_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ w =
      1 - (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2) * (μ 3 / w 3) -
        (1 - μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2) * (μ 3 / w 3) -
        (1 - μ 1 / w 1) * (μ 0 / w 0) * (μ 2 / w 2) * (μ 3 / w 3) -
        (1 - μ 2 / w 2) * (μ 0 / w 0) * (μ 1 / w 1) * (μ 3 / w 3) -
        (1 - μ 3 / w 3) * (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

/-- Closed form of `clutterProb` on `C_{4.13} = {S : #S ≤ 2 ∨ S = {0, 1, 2}}`. -/
theorem clutterProb_c413_eq (μ w : Fin 4 → ℝ) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2 ∨ S = {0, 1, 2}) μ w =
      1 - (μ 3 / w 3) * ((μ 0 / w 0) * (μ 1 / w 1) + (μ 0 / w 0) * (μ 2 / w 2) +
        (μ 1 / w 1) * (μ 2 / w 2) - 2 * (μ 0 / w 0) * (μ 1 / w 1) * (μ 2 / w 2)) := by
  rw [clutterProb_filter_fin4_eq]
  repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  ring

end ClutterFormulas

/-! ### `Vert4_half`, `Line-4.1`, `Curve2`, and `Star3` -/

section HalfAndStarBounds

private def v4hDiff (m₀ m₁ m₂ m₃ : ℝ) : ℝ :=
  ((1 - 2 * m₀) * (1 - 2 * m₁) * (1 - 2 * m₂) * (1 - 2 * m₃) +
      2 * m₀ * (1 - 2 * m₁) * (1 - 2 * m₂) * (1 - 2 * m₃) +
      2 * m₁ * (1 - 2 * m₀) * (1 - 2 * m₂) * (1 - 2 * m₃) +
      2 * m₂ * (1 - 2 * m₀) * (1 - 2 * m₁) * (1 - 2 * m₃) +
      2 * m₃ * (1 - 2 * m₀) * (1 - 2 * m₁) * (1 - 2 * m₂)) * (1 - m₂) ^ 3 -
    (1 - m₂ - m₀) * (1 - m₂ - m₁) * (1 - m₂ - m₃)

private lemma v4hDiff_double_nonneg {a t m₃ : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) (htm₃ : t ≤ m₃)
    (hm₃_half : m₃ ≤ 1 / 2) (hsum : 2 * a + t + m₃ ≤ 1) : 0 ≤ v4hDiff a a t m₃ := by
  have hm₃_tt : 2 * a + 2 * t ≤ 1 → 0 ≤ v4hDiff a a t t := fun h2 ↦ by
    let c₀ := 1 - 2 * a - 2 * t; let c₁ := 2 * t - 2 * a; let c₂ := 4 * a
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4hDiff a a t t =
        (7 / 1024 : ℝ) * c₂ ^ 7 + (21 / 512 : ℝ) * c₁ * c₂ ^ 6 +
        (3 / 32 : ℝ) * c₁ ^ 2 * c₂ ^ 5 + (9 / 64 : ℝ) * c₁ ^ 3 * c₂ ^ 4 +
        (7 / 64 : ℝ) * c₁ ^ 4 * c₂ ^ 3 + (1 / 32 : ℝ) * c₁ ^ 5 * c₂ ^ 2 +
        (31 / 256 : ℝ) * c₀ * c₂ ^ 6 + (17 / 32 : ℝ) * c₀ * c₁ * c₂ ^ 5 +
        (31 / 32 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 4 + (35 / 32 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 3 +
        (5 / 8 : ℝ) * c₀ * c₁ ^ 4 * c₂ ^ 2 + (1 / 8 : ℝ) * c₀ * c₁ ^ 5 * c₂ +
        (93 / 128 : ℝ) * c₀ ^ 2 * c₂ ^ 5 + (5 / 2 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 4 +
        (235 / 64 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 +
        (99 / 32 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ ^ 2 + (19 / 16 : ℝ) * c₀ ^ 2 * c₁ ^ 4 * c₂ +
        (1 / 8 : ℝ) * c₀ ^ 2 * c₁ ^ 5 + (67 / 32 : ℝ) * c₀ ^ 3 * c₂ ^ 4 +
        (45 / 8 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 3 + (103 / 16 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ ^ 2 +
        (15 / 4 : ℝ) * c₀ ^ 3 * c₁ ^ 3 * c₂ + (3 / 4 : ℝ) * c₀ ^ 3 * c₁ ^ 4 +
        (203 / 64 : ℝ) * c₀ ^ 4 * c₂ ^ 3 + (203 / 32 : ℝ) * c₀ ^ 4 * c₁ * c₂ ^ 2 +
        (83 / 16 : ℝ) * c₀ ^ 4 * c₁ ^ 2 * c₂ + (13 / 8 : ℝ) * c₀ ^ 4 * c₁ ^ 3 +
        (39 / 16 : ℝ) * c₀ ^ 5 * c₂ ^ 2 + (13 / 4 : ℝ) * c₀ ^ 5 * c₁ * c₂ +
        (3 / 2 : ℝ) * c₀ ^ 5 * c₁ ^ 2 + (3 / 4 : ℝ) * c₀ ^ 6 * c₂ + (1 / 2 : ℝ) * c₀ ^ 6 * c₁ := by
      dsimp only [v4hDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  have hm₃_hi : 0 ≤ v4hDiff a a t (min (1 / 2) (1 - t - 2 * a)) := by
    rcases min_cases (1 / 2 : ℝ) (1 - t - 2 * a) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
    · rw [hEq]
      let c₀ := 1 - 4 * a - 2 * t; let c₁ := 2 * t - 2 * a; let c₂ := 6 * a
      have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
      have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
      have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
      have hid : v4hDiff a a t (1 / 2) =
        (17 / 729 : ℝ) * c₂ ^ 7 + (131 / 729 : ℝ) * c₁ * c₂ ^ 6 +
        (223 / 486 : ℝ) * c₁ ^ 2 * c₂ ^ 5 + (85 / 162 : ℝ) * c₁ ^ 3 * c₂ ^ 4 +
        (5 / 18 : ℝ) * c₁ ^ 4 * c₂ ^ 3 + (1 / 18 : ℝ) * c₁ ^ 5 * c₂ ^ 2 +
        (439 / 1458 : ℝ) * c₀ * c₂ ^ 6 + (422 / 243 : ℝ) * c₀ * c₁ * c₂ ^ 5 +
        (563 / 162 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 4 + (167 / 54 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 3 +
        (11 / 9 : ℝ) * c₀ * c₁ ^ 4 * c₂ ^ 2 + (1 / 6 : ℝ) * c₀ * c₁ ^ 5 * c₂ +
        (163 / 108 : ℝ) * c₀ ^ 2 * c₂ ^ 5 + (2177 / 324 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 4 +
        (745 / 72 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 +
        (163 / 24 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ ^ 2 + (43 / 24 : ℝ) * c₀ ^ 2 * c₁ ^ 4 * c₂ +
        (1 / 8 : ℝ) * c₀ ^ 2 * c₁ ^ 5 + (95 / 24 : ℝ) * c₀ ^ 3 * c₂ ^ 4 +
        (1453 / 108 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 3 + (91 / 6 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ ^ 2 +
        (79 / 12 : ℝ) * c₀ ^ 3 * c₁ ^ 3 * c₂ + (7 / 8 : ℝ) * c₀ ^ 3 * c₁ ^ 4 +
        (1291 / 216 : ℝ) * c₀ ^ 4 * c₂ ^ 3 + (355 / 24 : ℝ) * c₀ ^ 4 * c₁ * c₂ ^ 2 +
        (263 / 24 : ℝ) * c₀ ^ 4 * c₁ ^ 2 * c₂ + (19 / 8 : ℝ) * c₀ ^ 4 * c₁ ^ 3 +
        (21 / 4 : ℝ) * c₀ ^ 5 * c₂ ^ 2 + (17 / 2 : ℝ) * c₀ ^ 5 * c₁ * c₂ +
        (25 / 8 : ℝ) * c₀ ^ 5 * c₁ ^ 2 + (5 / 2 : ℝ) * c₀ ^ 6 * c₂ + 2 * c₀ ^ 6 * c₁ +
        (1 / 2 : ℝ) * c₀ ^ 7 := by
        dsimp only [v4hDiff, c₀, c₁, c₂]; ring
      rw [hid]; positivity
    · rw [hEq]
      let c₀ := 2 * t - 2 * a; let c₁ := 3 - 6 * a - 6 * t; let c₂ := 8 * a + 4 * t - 2
      have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
      have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
      have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
      have hid : v4hDiff a a t (1 - t - 2 * a) =
        (7 / 1024 : ℝ) * c₂ ^ 7 + (77 / 1536 : ℝ) * c₁ * c₂ ^ 6 +
        (365 / 2304 : ℝ) * c₁ ^ 2 * c₂ ^ 5 + (989 / 3456 : ℝ) * c₁ ^ 3 * c₂ ^ 4 +
        (71 / 216 : ℝ) * c₁ ^ 4 * c₂ ^ 3 + (319 / 1296 : ℝ) * c₁ ^ 5 * c₂ ^ 2 +
        (163 / 1458 : ℝ) * c₁ ^ 6 * c₂ + (17 / 729 : ℝ) * c₁ ^ 7 +
        (21 / 512 : ℝ) * c₀ * c₂ ^ 6 + (107 / 384 : ℝ) * c₀ * c₁ * c₂ ^ 5 +
        (317 / 384 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 4 + (595 / 432 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 3 +
        (1769 / 1296 : ℝ) * c₀ * c₁ ^ 4 * c₂ ^ 2 + (367 / 486 : ℝ) * c₀ * c₁ ^ 5 * c₂ +
        (131 / 729 : ℝ) * c₀ * c₁ ^ 6 + (3 / 32 : ℝ) * c₀ ^ 2 * c₂ ^ 5 +
        (119 / 192 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 4 + (967 / 576 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 +
        (2003 / 864 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ ^ 2 +
        (263 / 162 : ℝ) * c₀ ^ 2 * c₁ ^ 4 * c₂ + (223 / 486 : ℝ) * c₀ ^ 2 * c₁ ^ 5 +
        (9 / 64 : ℝ) * c₀ ^ 3 * c₂ ^ 4 + (25 / 32 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 3 +
        (469 / 288 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ ^ 2 + (163 / 108 : ℝ) * c₀ ^ 3 * c₁ ^ 3 * c₂ +
        (85 / 162 : ℝ) * c₀ ^ 3 * c₁ ^ 4 + (7 / 64 : ℝ) * c₀ ^ 4 * c₂ ^ 3 +
        (43 / 96 : ℝ) * c₀ ^ 4 * c₁ * c₂ ^ 2 + (11 / 18 : ℝ) * c₀ ^ 4 * c₁ ^ 2 * c₂ +
        (5 / 18 : ℝ) * c₀ ^ 4 * c₁ ^ 3 + (1 / 32 : ℝ) * c₀ ^ 5 * c₂ ^ 2 +
        (1 / 12 : ℝ) * c₀ ^ 5 * c₁ * c₂ + (1 / 18 : ℝ) * c₀ ^ 5 * c₁ ^ 2 := by
        dsimp only [v4hDiff, c₀, c₁, c₂]; ring
      rw [hid]; positivity
  let c_0 := v4hDiff a a t 0
  let c_1 := v4hDiff a a t 1 - c_0
  have hlin : ∀ z, v4hDiff a a t z = c_0 + c_1 * z := fun z ↦ by
    dsimp only [c_0, c_1, v4hDiff]; ring
  rw [hlin m₃]
  exact affine_nonneg_of_endpoints (b := min (1 / 2) (1 - t - 2 * a)) htm₃
    (le_min hm₃_half (by linarith))
    (by rw [← hlin t]; exact hm₃_tt (by linarith))
    (by rw [← hlin (min (1 / 2) (1 - t - 2 * a))]; exact hm₃_hi)

private lemma v4hDiff_sum_t_nonneg {t m₃ : ℝ} (htm₃ : t ≤ m₃) (hm₃_half : m₃ ≤ 1 / 2)
    (ht_le_S : t ≤ 1 - t - m₃) (hS_le_2t : 1 - t - m₃ ≤ 2 * t) :
    0 ≤ v4hDiff ((1 - t - m₃) - t) t t m₃ := by
  let S := 1 - t - m₃
  by_cases ht4 : t ≤ 1 / 4
  · let c₀ := 3 - 12 * t; let c₁ := 2 - 4 * m₃; let c₂ := 12 * t + 4 * m₃ - 4
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4hDiff (S - t) t t m₃ =
(3 / 256 : ℝ) * c₂ ^ 7 + (37 / 512 : ℝ) * c₁ * c₂ ^ 6 +
(197 / 1024 : ℝ) * c₁ ^ 2 * c₂ ^ 5 + (295 / 1024 : ℝ) * c₁ ^ 3 * c₂ ^ 4 +
(135 / 512 : ℝ) * c₁ ^ 4 * c₂ ^ 3 + (19 / 128 : ℝ) * c₁ ^ 5 * c₂ ^ 2 +
(49 / 1024 : ℝ) * c₁ ^ 6 * c₂ + (7 / 1024 : ℝ) * c₁ ^ 7 +
(77 / 768 : ℝ) * c₀ * c₂ ^ 6 + (65 / 128 : ℝ) * c₀ * c₁ * c₂ ^ 5 +
(1657 / 1536 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 4 + (159 / 128 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 3 +
(53 / 64 : ℝ) * c₀ * c₁ ^ 4 * c₂ ^ 2 + (59 / 192 : ℝ) * c₀ * c₁ ^ 5 * c₂ +
(77 / 1536 : ℝ) * c₀ * c₁ ^ 6 + (205 / 576 : ℝ) * c₀ ^ 2 * c₂ ^ 5 +
(277 / 192 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 4 +
(5417 / 2304 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 +
(4507 / 2304 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ ^ 2 +
(653 / 768 : ℝ) * c₀ ^ 2 * c₁ ^ 4 * c₂ + (365 / 2304 : ℝ) * c₀ ^ 2 * c₁ ^ 5 +
(49 / 72 : ℝ) * c₀ ^ 3 * c₂ ^ 4 + (1831 / 864 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 3 +
(8581 / 3456 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ ^ 2 +
(2299 / 1728 : ℝ) * c₀ ^ 3 * c₁ ^ 3 * c₂ + (989 / 3456 : ℝ) * c₀ ^ 3 * c₁ ^ 4 +
(1961 / 2592 : ℝ) * c₀ ^ 4 * c₂ ^ 3 + (731 / 432 : ℝ) * c₀ ^ 4 * c₁ * c₂ ^ 2 +
(3277 / 2592 : ℝ) * c₀ ^ 4 * c₁ ^ 2 * c₂ + (71 / 216 : ℝ) * c₀ ^ 4 * c₁ ^ 3 +
(1895 / 3888 : ℝ) * c₀ ^ 5 * c₂ ^ 2 + (1345 / 1944 : ℝ) * c₀ ^ 5 * c₁ * c₂ +
(319 / 1296 : ℝ) * c₀ ^ 5 * c₁ ^ 2 + (122 / 729 : ℝ) * c₀ ^ 6 * c₂ +
(163 / 1458 : ℝ) * c₀ ^ 6 * c₁ + (17 / 729 : ℝ) * c₀ ^ 7 := by
      dsimp only [v4hDiff, S, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  · let c₀ := 4 - 8 * t - 4 * m₃; let c₁ := 4 * m₃ - 4 * t; let c₂ := 12 * t - 3
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4hDiff (S - t) t t m₃ =
(2 / 729 : ℝ) * c₂ ^ 7 + (59 / 2916 : ℝ) * c₁ * c₂ ^ 6 +
(257 / 3888 : ℝ) * c₁ ^ 2 * c₂ ^ 5 + (73 / 576 : ℝ) * c₁ ^ 3 * c₂ ^ 4 +
(5 / 32 : ℝ) * c₁ ^ 4 * c₂ ^ 3 + (95 / 768 : ℝ) * c₁ ^ 5 * c₂ ^ 2 +
(11 / 192 : ℝ) * c₁ ^ 6 * c₂ + (3 / 256 : ℝ) * c₁ ^ 7 +
(37 / 1458 : ℝ) * c₀ * c₂ ^ 6 + (319 / 1944 : ℝ) * c₀ * c₁ * c₂ ^ 5 +
(2359 / 5184 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 4 + (1213 / 1728 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 3 +
(1475 / 2304 : ℝ) * c₀ * c₁ ^ 4 * c₂ ^ 2 + (251 / 768 : ℝ) * c₀ * c₁ ^ 5 * c₂ +
(37 / 512 : ℝ) * c₀ * c₁ ^ 6 + (61 / 648 : ℝ) * c₀ ^ 2 * c₂ ^ 5 +
(2653 / 5184 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 4 +
(1969 / 1728 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 +
(3017 / 2304 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ ^ 2 +
(599 / 768 : ℝ) * c₀ ^ 2 * c₁ ^ 4 * c₂ + (197 / 1024 : ℝ) * c₀ ^ 2 * c₁ ^ 5 +
(317 / 1728 : ℝ) * c₀ ^ 3 * c₂ ^ 4 + (1379 / 1728 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 3 +
(339 / 256 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ ^ 2 + (383 / 384 : ℝ) * c₀ ^ 3 * c₁ ^ 3 * c₂ +
(295 / 1024 : ℝ) * c₀ ^ 3 * c₁ ^ 4 + (353 / 1728 : ℝ) * c₀ ^ 4 * c₂ ^ 3 +
(763 / 1152 : ℝ) * c₀ ^ 4 * c₁ * c₂ ^ 2 + (277 / 384 : ℝ) * c₀ ^ 4 * c₁ ^ 2 * c₂ +
(135 / 512 : ℝ) * c₀ ^ 4 * c₁ ^ 3 + (151 / 1152 : ℝ) * c₀ ^ 5 * c₂ ^ 2 +
(215 / 768 : ℝ) * c₀ ^ 5 * c₁ * c₂ + (19 / 128 : ℝ) * c₀ ^ 5 * c₁ ^ 2 +
(35 / 768 : ℝ) * c₀ ^ 6 * c₂ + (49 / 1024 : ℝ) * c₀ ^ 6 * c₁ + (7 / 1024 : ℝ) * c₀ ^ 7 := by
      dsimp only [v4hDiff, S, c₀, c₁, c₂]; ring
    rw [hid]; positivity

private lemma v4hDiff_sorted_nonneg {m₀ m₁ t m₃ : ℝ} (hm₀ : 0 ≤ m₀) (hm₀₁ : m₀ ≤ m₁)
    (hm₁t : m₁ ≤ t) (htm₃ : t ≤ m₃) (hm₃_half : m₃ ≤ 1 / 2)
    (hsum : m₀ + m₁ + t + m₃ < 1) : 0 ≤ v4hDiff m₀ m₁ t m₃ := by
  have h0 : 0 ≤ v4hDiff 0 m₁ t m₃ := by
    have h3 := vert3_sorted_poly_nonneg (hm₀.trans hm₀₁) hm₁t htm₃ hm₃_half (by linarith)
    dsimp only at h3
    have hid : v4hDiff 0 m₁ t m₃ = (1 - t) *
        (0 + ((-4 * t) * (1 - t) ^ 2 + (1 - t)) * (m₁ + m₃) +
          ((16 * t - 4) * (1 - t) ^ 2 - 1) * (m₁ * m₃)) := by
      unfold v4hDiff; ring
    have h1t : 0 ≤ 1 - t := by linarith
    rw [hid]; exact mul_nonneg h1t h3
  have h_hi : 0 ≤ v4hDiff (min m₁ (1 - m₁ - t - m₃)) m₁ t m₃ := by
    rcases min_cases m₁ (1 - m₁ - t - m₃) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
    · rw [hEq]; exact v4hDiff_double_nonneg (hm₀.trans hm₀₁) hm₁t htm₃ hm₃_half (by linarith)
    · rw [hEq]
      let S := 1 - t - m₃
      have hS_le_2m1 : S ≤ 2 * m₁ := by dsimp only [S]; linarith
      have hm1_le_min : m₁ ≤ min t S := le_min hm₁t (by dsimp only [S]; linarith)
      let K₀ := ((1 - 2 * t) * (1 - 2 * m₃) +
          (2 * t * (1 - 2 * m₃) + 2 * m₃ * (1 - 2 * t)) * (1 - 2 * S)) * (1 - t) ^ 3 -
          ((1 - t) ^ 2 - (1 - t) * S) * (1 - t - m₃)
      let K₁ := (-4 * (1 - 2 * t) * (1 - 2 * m₃) +
          4 * (2 * t * (1 - 2 * m₃) + 2 * m₃ * (1 - 2 * t))) * (1 - t) ^ 3 - (1 - t - m₃)
      have hbil_S : ∀ x, v4hDiff (S - x) x t m₃ = K₀ + K₁ * (x * (S - x)) := fun x ↦ by
        dsimp only [v4hDiff, K₀, K₁, S]; ring
      have h_mid : 0 ≤ K₀ + K₁ * ((S / 2) * (S - S / 2)) := by
        rw [← hbil_S (S / 2)]
        have hsub : S - S / 2 = S / 2 := by ring
        rw [hsub]
        exact v4hDiff_double_nonneg (by linarith) (by linarith) htm₃ hm₃_half
          (by dsimp only [S]; linarith)
      have h_end : 0 ≤ K₀ + K₁ * ((min t S) * (S - min t S)) := by
        rw [← hbil_S (min t S)]
        rcases min_cases t S with ⟨hE2, hle2⟩ | ⟨hE2, hle2⟩
        · rw [hE2]
          exact v4hDiff_sum_t_nonneg htm₃ hm₃_half hle2
            (by dsimp only [S] at hS_le_2m1; linarith)
        · rw [hE2, sub_self]
          have h3 := vert3_sorted_poly_nonneg (by dsimp only [S]; linarith : 0 ≤ S)
            hle2.le htm₃ hm₃_half (by dsimp only [S]; linarith)
          dsimp only at h3
          have hid : v4hDiff 0 S t m₃ = (1 - t) *
              (0 + ((-4 * t) * (1 - t) ^ 2 + (1 - t)) * (S + m₃) +
                ((16 * t - 4) * (1 - t) ^ 2 - 1) * (S * m₃)) := by
            unfold v4hDiff; ring
          rw [hid]; exact mul_nonneg (by linarith) h3
      have hp_lo : (min t S) * (S - min t S) ≤ m₁ * (S - m₁) := by
        have hid : m₁ * (S - m₁) - (min t S) * (S - min t S) =
            (min t S - m₁) * (m₁ + min t S - S) := by ring
        have hge_m : m₁ ≤ min t S := hm1_le_min
        have hnn_p : 0 ≤ (min t S - m₁) * (m₁ + min t S - S) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hp_hi : m₁ * (S - m₁) ≤ (S / 2) * (S - S / 2) := by
        have hid : (S / 2) * (S - S / 2) - m₁ * (S - m₁) = (m₁ - S / 2) ^ 2 := by ring
        nlinarith [sq_nonneg (m₁ - S / 2)]
      have hfin := affine_nonneg_of_endpoints hp_lo hp_hi h_end h_mid
      have hgoal : v4hDiff (1 - m₁ - t - m₃) m₁ t m₃ = v4hDiff (S - m₁) m₁ t m₃ := by
        dsimp only [S]; ring_nf
      rw [hgoal, hbil_S m₁]; exact hfin
  let d_0 := v4hDiff 0 m₁ t m₃
  let d_1 := v4hDiff 1 m₁ t m₃ - d_0
  have hlin0 : ∀ x, v4hDiff x m₁ t m₃ = d_0 + d_1 * x := fun x ↦ by
    dsimp only [d_0, d_1, v4hDiff]; ring
  rw [hlin0 m₀]
  exact affine_nonneg_of_endpoints (b := min m₁ (1 - m₁ - t - m₃)) hm₀
    (le_min hm₀₁ (by linarith))
    (by rw [← hlin0 0]; exact h0) (by rw [← hlin0 _]; exact h_hi)

/-- **Vertex-4 (`1 / 2`) Bound**: at `w = ![1 / 2, 1 / 2, 1 / 2, 1 / 2]` on
`C_{4.1} = {S : #S ≤ 1}`, if `0 ≤ μ i ≤ 1 / 2` and `∑ i, μ i < 1`, then
`samuelsQSubset μ T ≤ clutterProb C_{4.1} μ w` for some singleton `T`. -/
theorem vert4_half_bound {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ_half : ∀ i, μ i ≤ 1 / 2)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
          ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  classical
  let σ : Equiv.Perm (Fin 4) := Tuple.sort μ
  let m : Fin 4 → ℝ := μ ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort μ
  have hm0 : 0 ≤ m 0 := hμ0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hm23 : m 2 ≤ m 3 := hm_mono (by decide)
  have hm3_half : m 3 ≤ 1 / 2 := hμ_half (σ 3)
  have hmsum : m 0 + m 1 + m 2 + m 3 < 1 := by
    have hs : ∑ i, m i = ∑ i, μ i := Equiv.sum_comp σ μ
    rw [Fin.sum_univ_four] at hs; linarith
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1
  have hC_perm : C.map (Equiv.finsetCongr σ.symm).toEmbedding = C := by
    ext S; simp only [C, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, by ext x; simp [Equiv.finsetCongr]⟩⟩
    · rintro ⟨R, hR, rfl⟩; have hc : #(Equiv.finsetCongr σ.symm R) = #R := card_map _; omega
    · have hc : #(Equiv.finsetCongr σ S) = #S := card_map _; omega
  have hw_perm : (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) = ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  have hcl_eq : clutterProb C m ![1 / 2, 1 / 2, 1 / 2, 1 / 2] =
      clutterProb C μ ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
    rw [← hw_perm]
    have h := clutterProb_comp_perm C μ (fun _ ↦ (1 / 2 : ℝ)) σ
    change clutterProb C m (fun _ ↦ 1 / 2) = _
    rwa [hC_perm] at h
  refine ⟨({2} : Finset (Fin 4)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
  rw [← samuelsQSubset_comp_perm μ σ {2}, ← hcl_eq, clutterProb_c41_eq]
  have hQ2 : samuelsQSubset m {2} =
      ((1 - m 2 - m 0) * (1 - m 2 - m 1) * (1 - m 2 - m 3)) / (1 - m 2) ^ 3 := by
    rw [samuelsQSubset_def]
    have hc : univ \ ({2} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have hd : 1 - m 2 ≠ 0 := by linarith
    rw [hc, prod_insert (by decide), prod_pair (by decide), sum_singleton]; field_simp
  rw [hQ2, div_le_iff₀ (pow_pos (by linarith : 0 < 1 - m 2) 3)]
  have hw0 : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) 0 = 1 / 2 := rfl
  have hw1 : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) 1 = 1 / 2 := rfl
  have hw2 : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) 2 = 1 / 2 := rfl
  have hw3 : (![1 / 2, 1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) 3 = 1 / 2 := rfl
  rw [hw0, hw1, hw2, hw3]
  have hnn := v4hDiff_sorted_nonneg hm0 hm01 hm12 hm23 hm3_half hmsum
  unfold v4hDiff at hnn; linarith

private lemma c41_d2_at_half_nonneg {a b c d : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hsum : a + b + c + d < 1) :
    let e₁ := b + c + d
    let e₂ := b * c + b * d + c * d
    let e₃ := b * c * d
    0 ≤ a * (e₁ - 2 * e₂ + 3 * e₃) + 3 * (e₂ * (1 - 2 * a) + 3 * a * e₃) -
      12 * e₃ * (2 - 3 * a) := by
  intro e₁ e₂ e₃
  let v : Fin 3 → ℝ := ![b, c, d]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort v
  let m : Fin 3 → ℝ := v ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort v
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> simp [v, hb0, hc0, hd0]
  have hm0 : 0 ≤ m 0 := hv0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hs1 : m 0 + m 1 + m 2 = b + c + d := by
    have h := Equiv.sum_comp σ v
    simpa [m, v, Fin.sum_univ_three, add_assoc] using h
  have hs2 : m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = e₂ := by
    have hsq : ∑ i, (m i) ^ 2 = ∑ i, (v i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (v i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsq
    dsimp only [e₂]; nlinarith [hs1]
  have hs3 : m 0 * m 1 * m 2 = e₃ := by
    have hp : ∏ i, m i = ∏ i, v i := Equiv.prod_comp σ v
    simpa [m, v, Fin.prod_univ_three, e₃, mul_assoc] using hp
  let a' := a; let b₀ := m 0; let p := m 1 - m 0; let q := m 2 - m 1
  let r := 1 - a - (m 0 + m 1 + m 2)
  have ha' : 0 ≤ a' := ha0
  have hb₀ : 0 ≤ b₀ := hm0
  have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hid : a * (e₁ - 2 * e₂ + 3 * e₃) + 3 * (e₂ * (1 - 2 * a) + 3 * a * e₃) -
      12 * e₃ * (2 - 3 * a) =
        3 * p * q * r ^ 2 + 6 * p * q ^ 2 * r + 3 * p * q ^ 3 + 3 * p ^ 2 * r ^ 2 +
        18 * p ^ 2 * q * r + 15 * p ^ 2 * q ^ 2 + 12 * p ^ 3 * r + 24 * p ^ 3 * q +
        12 * p ^ 4 + 6 * b₀ * q * r ^ 2 + 12 * b₀ * q ^ 2 * r + 6 * b₀ * q ^ 3 +
        12 * b₀ * p * r ^ 2 + 42 * b₀ * p * q * r + 30 * b₀ * p * q ^ 2 +
        42 * b₀ * p ^ 2 * r + 54 * b₀ * p ^ 2 * q + 36 * b₀ * p ^ 3 + 9 * b₀ ^ 2 * r ^ 2 +
        30 * b₀ ^ 2 * q * r + 21 * b₀ ^ 2 * q ^ 2 + 60 * b₀ ^ 2 * p * r +
        39 * b₀ ^ 2 * p * q + 39 * b₀ ^ 2 * p ^ 2 + 30 * b₀ ^ 3 * r + 12 * b₀ ^ 3 * q +
        24 * b₀ ^ 3 * p + 9 * b₀ ^ 4 + a' * q * r ^ 2 + 2 * a' * q ^ 2 * r + a' * q ^ 3 +
        2 * a' * p * r ^ 2 + 6 * a' * p * q * r + 4 * a' * p * q ^ 2 + 6 * a' * p ^ 2 * r +
        6 * a' * p ^ 2 * q + 4 * a' * p ^ 3 + 3 * a' * b₀ * r ^ 2 + 8 * a' * b₀ * q * r +
        5 * a' * b₀ * q ^ 2 + 16 * a' * b₀ * p * r + 38 * a' * b₀ * p * q +
        38 * a' * b₀ * p ^ 2 + 12 * a' * b₀ ^ 2 * r + 33 * a' * b₀ ^ 2 * q +
        66 * a' * b₀ ^ 2 * p + 33 * a' * b₀ ^ 3 + 2 * a' ^ 2 * q * r + 2 * a' ^ 2 * q ^ 2 +
        4 * a' ^ 2 * p * r + 3 * a' ^ 2 * p * q + 3 * a' ^ 2 * p ^ 2 + 6 * a' ^ 2 * b₀ * r +
        2 * a' ^ 2 * b₀ * q + 4 * a' ^ 2 * b₀ * p + 3 * a' ^ 2 * b₀ ^ 2 + a' ^ 3 * q +
        2 * a' ^ 3 * p + 3 * a' ^ 3 * b₀ := by
    have he1 : e₁ = m 0 + m 1 + m 2 := hs1.symm
    rw [he1, ← hs2, ← hs3]
    have hone : a' + 3 * b₀ + 2 * p + q + r = 1 := by dsimp only [a', b₀, p, q, r]; ring
    calc a * (m 0 + m 1 + m 2 - 2 * (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) + 3 * (m 0 * m 1 * m 2)) +
          3 * ((m 0 * m 1 + m 0 * m 2 + m 1 * m 2) * (1 - 2 * a) + 3 * a * (m 0 * m 1 * m 2)) -
          12 * (m 0 * m 1 * m 2) * (2 - 3 * a)
        = a' * ((3 * b₀ + 2 * p + q) * (a' + 3 * b₀ + 2 * p + q + r) ^ 2 -
            2 * (b₀ * (b₀ + p) + b₀ * (b₀ + p + q) + (b₀ + p) * (b₀ + p + q)) *
              (a' + 3 * b₀ + 2 * p + q + r) +
            3 * (b₀ * (b₀ + p) * (b₀ + p + q))) +
          3 * ((b₀ * (b₀ + p) + b₀ * (b₀ + p + q) + (b₀ + p) * (b₀ + p + q)) *
            ((a' + 3 * b₀ + 2 * p + q + r) - 2 * a') * (a' + 3 * b₀ + 2 * p + q + r) +
            3 * a' * (b₀ * (b₀ + p) * (b₀ + p + q))) -
          12 * (b₀ * (b₀ + p) * (b₀ + p + q)) * (2 * (a' + 3 * b₀ + 2 * p + q + r) - 3 * a') := by
          rw [hone]; dsimp only [a', b₀, p, q]; ring
      _ = _ := by ring
  rw [hid]; positivity

private lemma c41_right_singleton {μ : Fin 4 → ℝ} {r : Fin 4} (hr0 : r ≠ 0)
    (hμ0 : ∀ i, 0 ≤ μ i) (hge : 1 / 2 ≤ μ r) (hle : ∀ j, j ≠ 0 → μ j ≤ μ r)
    (hsum : ∑ i, μ i < 1) :
    samuelsQSubset μ {r} ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
        ![1 - μ r, μ r, μ r, μ r] := by
  let C41 := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1
  have hr_pos : 0 < μ r := by linarith
  have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 < 1 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
  have h1r_pos : 0 < 1 - μ r := by
    rcases (fin4_eq_cases r) with rfl | rfl | rfl | rfl <;>
      [contradiction; linarith [hμ0 0, hμ0 2, hμ0 3];
        linarith [hμ0 0, hμ0 1, hμ0 3]; linarith [hμ0 0, hμ0 1, hμ0 2]]
  have hr_ne : μ r ≠ 0 := hr_pos.ne'
  rw [clutterProb_c41_eq, samuelsQSubset_def]
  have hw0 : (![1 - μ r, μ r, μ r, μ r] : Fin 4 → ℝ) 0 = 1 - μ r := rfl
  have hw1 : (![1 - μ r, μ r, μ r, μ r] : Fin 4 → ℝ) 1 = μ r := rfl
  have hw2 : (![1 - μ r, μ r, μ r, μ r] : Fin 4 → ℝ) 2 = μ r := rfl
  have hw3 : (![1 - μ r, μ r, μ r, μ r] : Fin 4 → ℝ) 3 = μ r := rfl
  rw [hw0, hw1, hw2, hw3, sum_singleton]
  rcases (fin4_eq_cases r) with rfl | rfl | rfl | rfl
  · contradiction
  · have hc : univ \ ({1} : Finset (Fin 4)) = {0, 2, 3} := by decide
    rw [hc, prod_insert (by decide), prod_pair (by decide), ← mul_assoc]
    simp only [div_self hr_ne, sub_self, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    have h0_nn : 0 ≤ 1 - μ 0 / (1 - μ 1) :=
      sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 2, hμ0 3]))
    have h2 : 1 - μ 2 / (1 - μ 1) ≤ 1 - μ 2 / μ 1 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 2) h1r_pos (by linarith)) 1
    have h3 : 1 - μ 3 / (1 - μ 1) ≤ 1 - μ 3 / μ 1 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 3) h1r_pos (by linarith)) 1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 h0_nn) h3
      (sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 0, hμ0 2])))
      (mul_nonneg h0_nn (sub_nonneg.mpr ((div_le_one hr_pos).mpr (hle 2 (by decide)))))
  · have hc : univ \ ({2} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [hc, prod_insert (by decide), prod_pair (by decide), ← mul_assoc]
    simp only [div_self hr_ne, sub_self, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    have h0_nn : 0 ≤ 1 - μ 0 / (1 - μ 2) :=
      sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 1, hμ0 3]))
    have h1 : 1 - μ 1 / (1 - μ 2) ≤ 1 - μ 1 / μ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 1) h1r_pos (by linarith)) 1
    have h3 : 1 - μ 3 / (1 - μ 2) ≤ 1 - μ 3 / μ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 3) h1r_pos (by linarith)) 1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0_nn) h3
      (sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 0, hμ0 1])))
      (mul_nonneg h0_nn (sub_nonneg.mpr ((div_le_one hr_pos).mpr (hle 1 (by decide)))))
  · have hc : univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [hc, prod_insert (by decide), prod_pair (by decide), ← mul_assoc]
    simp only [div_self hr_ne, sub_self, mul_zero, add_zero, zero_add, one_mul]
    have h0_nn : 0 ≤ 1 - μ 0 / (1 - μ 3) :=
      sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 1, hμ0 2]))
    have h1 : 1 - μ 1 / (1 - μ 3) ≤ 1 - μ 1 / μ 3 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 1) h1r_pos (by linarith)) 1
    have h2 : 1 - μ 2 / (1 - μ 3) ≤ 1 - μ 2 / μ 3 :=
      sub_le_sub_left (div_le_div_of_nonneg_left (hμ0 2) h1r_pos (by linarith)) 1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0_nn) h2
      (sub_nonneg.mpr ((div_le_one h1r_pos).mpr (by linarith [hμ0 0, hμ0 1])))
      (mul_nonneg h0_nn (sub_nonneg.mpr ((div_le_one hr_pos).mpr (hle 1 (by decide)))))

private lemma c41_right_endpoint {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ0_half : μ 0 ≤ 1 / 2) (hsum : ∑ i, μ i < 1) :
    let s_hi := min (1 / 2 : ℝ) (1 - max (μ 1) (max (μ 2) (μ 3)))
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
          ![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] := by
  intro s_hi
  let M := max (μ 1) (max (μ 2) (μ 3))
  dsimp only [s_hi]
  rcases min_cases (1 / 2 : ℝ) (1 - M) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
  · rw [hEq]; norm_num
    have hM_half : M ≤ 1 / 2 := by linarith
    refine vert4_half_bound hμ0 (fun i ↦ ?_) hsum
    fin_cases i
    · exact hμ0_half
    · exact (le_max_left (μ 1) _).trans hM_half
    · exact ((le_max_left (μ 2) (μ 3)).trans (le_max_right (μ 1) _)).trans hM_half
    · exact ((le_max_right (μ 2) (μ 3)).trans (le_max_right (μ 1) _)).trans hM_half
  · rw [hEq]
    have hM_ge : 1 / 2 ≤ M := by linarith
    have hsubM : 1 - (1 - M) = M := by ring
    rw [hsubM]; dsimp only [M] at hM_ge ⊢
    rcases max_cases (μ 1) (max (μ 2) (μ 3)) with ⟨hM1, hle1⟩ | ⟨hM1, hle1⟩
    · rw [hM1] at hM_ge ⊢
      refine ⟨{1}, by decide, c41_right_singleton (by decide) hμ0 hM_ge (fun j hj ↦ ?_) hsum⟩
      fin_cases j <;> [contradiction; exact le_rfl;
        exact (le_max_left _ _).trans hle1; exact (le_max_right _ _).trans hle1]
    · rcases max_cases (μ 2) (μ 3) with ⟨hM2, hle2⟩ | ⟨hM2, hle2⟩
      · have hMc : max (μ 1) (max (μ 2) (μ 3)) = μ 2 := hM1.trans hM2
        rw [hMc] at hM_ge ⊢; rw [hM2] at hle1
        refine ⟨{2}, by decide, c41_right_singleton (by decide) hμ0 hM_ge (fun j hj ↦ ?_) hsum⟩
        fin_cases j <;> [contradiction; exact hle1.le; exact le_rfl; exact hle2]
      · have hMd : max (μ 1) (max (μ 2) (μ 3)) = μ 3 := hM1.trans hM2
        rw [hMd] at hM_ge ⊢; rw [hM2] at hle1
        refine ⟨{3}, by decide, c41_right_singleton (by decide) hμ0 hM_ge (fun j hj ↦ ?_) hsum⟩
        fin_cases j <;> [contradiction; exact hle1.le; exact hle2.le; exact le_rfl]

private lemma c41_zero_mono {μ : Fin 4 → ℝ} {s s_hi : ℝ} (ha0 : μ 0 = 0)
    (hμ0 : ∀ i, 0 ≤ μ i) (hs_le : s ≤ s_hi) (hshi_half : s_hi ≤ 1 / 2)
    (hb_hi : μ 1 ≤ 1 - s_hi) (hc_hi : μ 2 ≤ 1 - s_hi) (hd_hi : μ 3 ≤ 1 - s_hi) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
        ![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
        ![s, 1 - s, 1 - s, 1 - s] := by
  rw [clutterProb_c41_eq, clutterProb_c41_eq]
  let b := μ 1; let c := μ 2; let d := μ 3
  have hb_nn : 0 ≤ b := hμ0 1; have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  let u_hi := 1 - s_hi; let u := 1 - s
  have huhi_pos : 0 < u_hi := by dsimp only [u_hi]; linarith
  have hu_ge : u_hi ≤ u := by dsimp only [u_hi, u]; linarith
  have hu_pos : 0 < u := huhi_pos.trans_le hu_ge
  let e₂ := b * c + b * d + c * d; let e₃ := b * c * d
  have he23 : 0 ≤ e₂ * u_hi - 3 * e₃ := by
    have h1 : 0 ≤ u_hi - b := sub_nonneg.mpr hb_hi
    have h2 : 0 ≤ u_hi - c := sub_nonneg.mpr hc_hi
    have h3 : 0 ≤ u_hi - d := sub_nonneg.mpr hd_hi
    have hid : e₂ * u_hi - 3 * e₃ =
        b * c * (u_hi - d) + b * d * (u_hi - c) + c * d * (u_hi - b) := by
      dsimp only [e₂, e₃]; ring
    rw [hid]; positivity
  have hnum_nn : 0 ≤ (u - u_hi) * ((e₂ * u_hi - 3 * e₃) * (3 * u * (u + u_hi)) +
      3 * e₃ * (u - u_hi) * (u + 2 * u_hi)) := by
    have hus : 0 ≤ u - u_hi := sub_nonneg.mpr hu_ge
    have he3_nn : 0 ≤ e₃ := by dsimp only [e₃]; positivity
    positivity
  have hdiff : ((1 - 0 / s) * (1 - μ 1 / (1 - s)) * (1 - μ 2 / (1 - s)) * (1 - μ 3 / (1 - s)) +
      (0 / s) * (1 - μ 1 / (1 - s)) * (1 - μ 2 / (1 - s)) * (1 - μ 3 / (1 - s)) +
      (μ 1 / (1 - s)) * (1 - 0 / s) * (1 - μ 2 / (1 - s)) * (1 - μ 3 / (1 - s)) +
      (μ 2 / (1 - s)) * (1 - 0 / s) * (1 - μ 1 / (1 - s)) * (1 - μ 3 / (1 - s)) +
      (μ 3 / (1 - s)) * (1 - 0 / s) * (1 - μ 1 / (1 - s)) * (1 - μ 2 / (1 - s))) -
    ((1 - 0 / s_hi) * (1 - μ 1 / (1 - s_hi)) * (1 - μ 2 / (1 - s_hi)) * (1 - μ 3 / (1 - s_hi)) +
      (0 / s_hi) * (1 - μ 1 / (1 - s_hi)) * (1 - μ 2 / (1 - s_hi)) * (1 - μ 3 / (1 - s_hi)) +
      (μ 1 / (1 - s_hi)) * (1 - 0 / s_hi) * (1 - μ 2 / (1 - s_hi)) * (1 - μ 3 / (1 - s_hi)) +
      (μ 2 / (1 - s_hi)) * (1 - 0 / s_hi) * (1 - μ 1 / (1 - s_hi)) * (1 - μ 3 / (1 - s_hi)) +
      (μ 3 / (1 - s_hi)) * (1 - 0 / s_hi) * (1 - μ 1 / (1 - s_hi)) * (1 - μ 2 / (1 - s_hi))) =
    ((u - u_hi) * ((e₂ * u_hi - 3 * e₃) * (3 * u * (u + u_hi)) +
      3 * e₃ * (u - u_hi) * (u + 2 * u_hi))) / (3 * u ^ 3 * u_hi ^ 3) := by
    have hu_ne : 1 - s ≠ 0 := hu_pos.ne'
    have huhi_ne : 1 - s_hi ≠ 0 := huhi_pos.ne'
    dsimp only [b, c, d, e₂, e₃, u, u_hi]; field_simp; ring
  have hdiv_nn : 0 ≤ ((u - u_hi) * ((e₂ * u_hi - 3 * e₃) * (3 * u * (u + u_hi)) +
      3 * e₃ * (u - u_hi) * (u + 2 * u_hi))) / (3 * u ^ 3 * u_hi ^ 3) :=
    div_nonneg hnum_nn (by positivity)
  have hw0_s : (![s, 1 - s, 1 - s, 1 - s] : Fin 4 → ℝ) 0 = s := rfl
  have hw1_s : (![s, 1 - s, 1 - s, 1 - s] : Fin 4 → ℝ) 1 = 1 - s := rfl
  have hw2_s : (![s, 1 - s, 1 - s, 1 - s] : Fin 4 → ℝ) 2 = 1 - s := rfl
  have hw3_s : (![s, 1 - s, 1 - s, 1 - s] : Fin 4 → ℝ) 3 = 1 - s := rfl
  have hw0_h : (![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] : Fin 4 → ℝ) 0 = s_hi := rfl
  have hw1_h : (![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] : Fin 4 → ℝ) 1 = 1 - s_hi := rfl
  have hw2_h : (![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] : Fin 4 → ℝ) 2 = 1 - s_hi := rfl
  have hw3_h : (![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] : Fin 4 → ℝ) 3 = 1 - s_hi := rfl
  rw [hw0_s, hw1_s, hw2_s, hw3_s, hw0_h, hw1_h, hw2_h, hw3_h, ha0]; linarith

/-- **Line-4.1 Bound**: along `w = ![s, 1 - s, 1 - s, 1 - s]` (`s ∈ (0, 1 / 2]`) on
`C_{4.1} = {S : #S ≤ 1}`, concavity in `s` reduces `clutterProb C_{4.1} μ w` to `s = μ 0`,
`s = 1 - max (μ 1, μ 2, μ 3)`, or `s = 1 / 2` (`vert4_half_bound`). -/
theorem c41_line_bound {μ : Fin 4 → ℝ} {s : ℝ} (hs0 : 0 < s) (hs_half : s ≤ 1 / 2)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ s ∧ μ 1 ≤ 1 - s ∧ μ 2 ≤ 1 - s ∧ μ 3 ≤ 1 - s)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) μ
          ![s, 1 - s, 1 - s, 1 - s] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha_nn : 0 ≤ a := hμ0 0; have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1
  let M := max b (max c d)
  let s_hi := min (1 / 2 : ℝ) (1 - M)
  have hM_le : M ≤ 1 - s := max_le hμ_le.2.1 (max_le hμ_le.2.2.1 hμ_le.2.2.2)
  have hs_le_hi : s ≤ s_hi := le_min hs_half (by linarith)
  have h_right : ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤ clutterProb C μ ![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi] :=
    c41_right_endpoint hμ0 (hμ_le.1.trans hs_half) hsum
  by_cases ha0 : a = 0
  · rcases h_right with ⟨T, hT, hle_r⟩
    refine ⟨T, hT, hle_r.trans (c41_zero_mono ha0 hμ0 hs_le_hi (min_le_left _ _) ?_ ?_ ?_)⟩
    · have := min_le_right (1 / 2) (1 - M); linarith [le_max_left b (max c d)]
    · have := min_le_right (1 / 2) (1 - M)
      linarith [(le_max_left c d).trans (le_max_right b (max c d))]
    · have := min_le_right (1 / 2) (1 - M)
      linarith [(le_max_right c d).trans (le_max_right b (max c d))]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    let e₁ := b + c + d; let e₂ := b * c + b * d + c * d; let e₃ := b * c * d
    let A₁ := a * (e₁ - 2 * e₂ + 3 * e₃)
    let B₂ := e₂ * (1 - 2 * a) + 3 * a * e₃
    let B₃ := -e₃ * (2 - 3 * a)
    have hA₁_nn : 0 ≤ A₁ := by
      have hid : e₁ - 2 * e₂ + 3 * e₃ =
          b * (1 - c) * (1 - d) + c * (1 - b) * (1 - d) + d * (1 - b) * (1 - c) := by
        dsimp only [e₁, e₂, e₃]; ring
      have h1b : 0 ≤ 1 - b := by linarith
      have h1c : 0 ≤ 1 - c := by linarith
      have h1d : 0 ≤ 1 - d := by linarith
      dsimp only [A₁]; rw [hid]; positivity
    have hB₂_nn : 0 ≤ B₂ := by
      have h12a : 0 ≤ 1 - 2 * a := by linarith [hμ_le.1, hs_half]
      have he₂_nn : 0 ≤ e₂ := by dsimp only [e₂]; positivity
      have he₃_nn : 0 ≤ e₃ := by dsimp only [e₃]; positivity
      dsimp only [B₂]; positivity
    have hpf : ∀ x ∈ Set.Icc a s_hi,
        clutterProb C μ ![x, 1 - x, 1 - x, 1 - x] =
          1 - invPowTerm A₁ 0 0 1 0 x - invPowTerm A₁ B₂ B₃ (-1) 1 x := by
      intro x hx
      have hx0 : x ≠ 0 := (ha_pos.trans_le hx.1).ne'
      have hu0 : 1 - x ≠ 0 := (by have := hx.2.trans (min_le_left _ _); linarith : 0 < 1 - x).ne'
      rw [clutterProb_c41_eq, invPowTerm_def, invPowTerm_def]
      have hw0 : (![x, 1 - x, 1 - x, 1 - x] : Fin 4 → ℝ) 0 = x := rfl
      have hw1 : (![x, 1 - x, 1 - x, 1 - x] : Fin 4 → ℝ) 1 = 1 - x := rfl
      have hw2 : (![x, 1 - x, 1 - x, 1 - x] : Fin 4 → ℝ) 2 = 1 - x := rfl
      have hw3 : (![x, 1 - x, 1 - x, 1 - x] : Fin 4 → ℝ) 3 = 1 - x := rfl
      rw [hw0, hw1, hw2, hw3]
      have hx_rw : 1 * x + 0 = x := by ring
      have hu_rw : -1 * x + 1 = 1 - x := by ring
      rw [hx_rw, hu_rw]; dsimp only [a, b, c, d, A₁, B₂, B₃, e₁, e₂, e₃]
      field_simp; ring
    have hd2 : ∀ x ∈ Set.Icc a s_hi,
        0 ≤ invPowTerm'' A₁ 0 0 1 0 x + invPowTerm'' A₁ B₂ B₃ (-1) 1 x := by
      intro x hx
      have hx_pos : 0 < x := ha_pos.trans_le hx.1
      have hx_half : x ≤ 1 / 2 := hx.2.trans (min_le_left _ _)
      let u := 1 - x
      have hu_half : 1 / 2 ≤ u := by dsimp only [u]; linarith
      have hu_pos : 0 < u := by linarith
      rw [invPowTerm''_def, invPowTerm''_def]
      have h1 : 1 * x + 0 = x := by ring
      have h2 : -1 * x + 1 = u := by dsimp only [u]; ring
      rw [h1, h2]
      have hpow_le : u ^ 2 / u ^ 5 ≤ 1 / x ^ 3 := by
        have hux : x ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hx_pos.le (by linarith) 3
        have hdiv : 1 / u ^ 3 ≤ 1 / x ^ 3 :=
          one_div_le_one_div_of_le (pow_pos hx_pos 3) hux
        have heq : u ^ 2 / u ^ 5 = 1 / u ^ 3 := by field_simp
        rwa [heq]
      have hterm1 : (2 * A₁ * u ^ 2) / u ^ 5 ≤
          1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 := by
        have hl : (2 * A₁ * u ^ 2) / u ^ 5 = 2 * A₁ * (u ^ 2 / u ^ 5) := by ring
        have hr : 1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 =
            2 * A₁ * (1 / x ^ 3) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'; field_simp; ring
        rw [hl, hr]; exact mul_le_mul_of_nonneg_left hpow_le (by linarith)
      have hc41 := c41_d2_at_half_nonneg ha_nn hb_nn hc_nn hd_nn hsum4
      dsimp only at hc41
      have hnum_nn : 0 ≤ 4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃ := by
        have hid : 4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃ =
            (A₁ + 3 * B₂ + 12 * B₃) +
              (u - 1 / 2) * (4 * A₁ * (u + 1 / 2) + 6 * B₂) := by
          dsimp only [A₁, B₂, B₃]; ring
        have hu_sub : 0 ≤ u - 1 / 2 := by linarith
        have hu_add : 0 ≤ u + 1 / 2 := by linarith
        have hcore : 0 ≤ A₁ + 3 * B₂ + 12 * B₃ := by
          dsimp only [A₁, B₂, B₃, e₁, e₂, e₃]; linarith
        rw [hid]; positivity
      have hsum_div : 0 ≤ (4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃) / u ^ 5 :=
        div_nonneg hnum_nn (pow_pos hu_pos 5).le
      have hsplit : (-1) ^ 2 * (2 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃) / u ^ 5 =
          (4 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃) / u ^ 5 - (2 * A₁ * u ^ 2) / u ^ 5 := by ring
      linarith
    have hconc := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0) (α₁ := 1) (β₁ := 0)
      (B₁ := A₁) (B₂ := B₂) (B₃ := B₃) (α₂ := -1) (β₂ := 1) hμ_le.1 hs_le_hi
      (fun x hx ↦ by have := ha_pos.trans_le hx.1; linarith)
      (fun x hx ↦ by have := hx.2.trans (min_le_left _ _); linarith) hd2
    dsimp only at hconc
    rw [← hpf a ⟨le_rfl, hμ_le.1.trans hs_le_hi⟩,
      ← hpf s_hi ⟨hμ_le.1.trans hs_le_hi, le_rfl⟩,
      ← hpf s ⟨hμ_le.1, hs_le_hi⟩] at hconc
    rcases le_total (clutterProb C μ ![a, 1 - a, 1 - a, 1 - a])
        (clutterProb C μ ![s_hi, 1 - s_hi, 1 - s_hi, 1 - s_hi]) with hle | hle
    · rw [min_eq_left hle] at hconc
      refine ⟨{0}, by decide, (le_of_eq ?_).trans hconc⟩
      rw [clutterProb_c41_eq, samuelsQSubset_def]
      have hc_s : univ \ ({0} : Finset (Fin 4)) = {1, 2, 3} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![a, 1 - a, 1 - a, 1 - a] : Fin 4 → ℝ) 0 = a := rfl
      have hw1 : (![a, 1 - a, 1 - a, 1 - a] : Fin 4 → ℝ) 1 = 1 - a := rfl
      have hw2 : (![a, 1 - a, 1 - a, 1 - a] : Fin 4 → ℝ) 2 = 1 - a := rfl
      have hw3 : (![a, 1 - a, 1 - a, 1 - a] : Fin 4 → ℝ) 3 = 1 - a := rfl
      rw [hw0, hw1, hw2, hw3]
      have ha_ne : μ 0 ≠ 0 := ha_pos.ne'
      dsimp only [a]; rw [div_self ha_ne]; ring
    · rw [min_eq_right hle] at hconc
      rcases h_right with ⟨T, hT, hle_r⟩
      exact ⟨T, hT, hle_r.trans hconc⟩

private lemma curve2_left_endpoint {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (h0_half : μ 0 ≤ 1 / 2) (h1_half : μ 1 ≤ 1 / 2) (hsum : ∑ i, μ i < 1) :
    let t_lo := max (1 / 2 : ℝ) (max (μ 2) (μ 3))
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}) μ
          ![1 - t_lo, 1 - t_lo, t_lo, t_lo] := by
  intro t_lo
  let c := μ 2; let d := μ 3
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}
  have hsum4 : μ 0 + μ 1 + c + d < 1 := by simpa [c, d, Fin.sum_univ_four, add_assoc] using hsum
  dsimp only [t_lo, c, d]
  rcases max_cases (1 / 2 : ℝ) (max (μ 2) (μ 3)) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
  · rw [hEq]; norm_num
    have hC41_sub : (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) ⊆ C := fun S hS ↦
      mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp hS).2⟩
    have hμ_half : ∀ i, μ i ≤ 1 / 2 := fun i ↦ by
      rcases (fin4_eq_cases i) with rfl | rfl | rfl | rfl
      · exact h0_half
      · exact h1_half
      · exact (le_max_left _ _).trans hle
      · exact (le_max_right _ _).trans hle
    rcases vert4_half_bound hμ0 hμ_half hsum with ⟨T, hT, hle_v⟩
    exact ⟨T, hT, hle_v.trans (clutterProb_mono_subset hC41_sub
      (fun i ↦ by fin_cases i <;> norm_num) hμ0
      (fun i ↦ by
        rcases (fin4_eq_cases i) with rfl | rfl | rfl | rfl <;>
          simpa using hμ_half _))⟩
  · rw [hEq]
    change ∃ T, #T < 4 ∧
      samuelsQSubset μ T ≤ clutterProb C μ ![1 - max c d, 1 - max c d, max c d, max c d]
    rcases max_cases c d with ⟨hM, _⟩ | ⟨hM, _⟩
    · rw [hM] at hle ⊢
      refine ⟨{2}, by decide, ?_⟩
      rw [clutterProb_c42_eq, samuelsQSubset_def]
      have hc_s : univ \ ({2} : Finset (Fin 4)) = {0, 1, 3} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![1 - c, 1 - c, c, c] : Fin 4 → ℝ) 0 = 1 - c := rfl
      have hw1 : (![1 - c, 1 - c, c, c] : Fin 4 → ℝ) 1 = 1 - c := rfl
      have hw2 : (![1 - c, 1 - c, c, c] : Fin 4 → ℝ) 2 = c := rfl
      have hw3 : (![1 - c, 1 - c, c, c] : Fin 4 → ℝ) 3 = c := rfl
      rw [hw0, hw1, hw2, hw3]
      have hc_pos : 0 < c := by linarith
      have h1c_pos : 0 < 1 - c := by linarith [hμ0 0, hμ0 1, hμ0 3]
      have hc_ne : μ 2 ≠ 0 := hc_pos.ne'
      dsimp only [c]; rw [div_self hc_ne]
      have hd_le : μ 3 / (1 - μ 2) ≥ μ 3 / μ 2 :=
        div_le_div_of_nonneg_left (hμ0 3) h1c_pos (by dsimp only [c] at hle; linarith)
      have h01_nn : 0 ≤ (1 - μ 0 / (1 - μ 2)) * (1 - μ 1 / (1 - μ 2)) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one h1c_pos).mpr (by linarith [hμ0 1, hμ0 3])))
          (sub_nonneg.mpr ((div_le_one h1c_pos).mpr (by linarith [hμ0 0, hμ0 3])))
      have hid : (1 - 1) * (1 - μ 3 / μ 2) +
          (1 + μ 3 / μ 2 - 2 * 1 * (μ 3 / μ 2)) *
            (1 - μ 0 / (1 - μ 2)) * (1 - μ 1 / (1 - μ 2)) =
          (1 - μ 0 / (1 - μ 2)) * (1 - μ 1 / (1 - μ 2)) * (1 - μ 3 / μ 2) := by ring
      rw [← mul_assoc, hid]; exact mul_le_mul_of_nonneg_left (by linarith) h01_nn
    · rw [hM] at hle ⊢
      refine ⟨{3}, by decide, ?_⟩
      rw [clutterProb_c42_eq, samuelsQSubset_def]
      have hc_s : univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![1 - d, 1 - d, d, d] : Fin 4 → ℝ) 0 = 1 - d := rfl
      have hw1 : (![1 - d, 1 - d, d, d] : Fin 4 → ℝ) 1 = 1 - d := rfl
      have hw2 : (![1 - d, 1 - d, d, d] : Fin 4 → ℝ) 2 = d := rfl
      have hw3 : (![1 - d, 1 - d, d, d] : Fin 4 → ℝ) 3 = d := rfl
      rw [hw0, hw1, hw2, hw3]
      have hd_pos : 0 < d := by linarith
      have h1d_pos : 0 < 1 - d := by linarith [hμ0 0, hμ0 1, hμ0 2]
      have hd_ne : μ 3 ≠ 0 := hd_pos.ne'
      dsimp only [d]; rw [div_self hd_ne]
      have hc_le : μ 2 / (1 - μ 3) ≥ μ 2 / μ 3 :=
        div_le_div_of_nonneg_left (hμ0 2) h1d_pos (by dsimp only [d] at hle; linarith)
      have h01_nn : 0 ≤ (1 - μ 0 / (1 - μ 3)) * (1 - μ 1 / (1 - μ 3)) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one h1d_pos).mpr (by linarith [hμ0 1, hμ0 2])))
          (sub_nonneg.mpr ((div_le_one h1d_pos).mpr (by linarith [hμ0 0, hμ0 2])))
      have hid : (1 - μ 2 / μ 3) * (1 - 1) +
          (μ 2 / μ 3 + 1 - 2 * (μ 2 / μ 3) * 1) *
            (1 - μ 0 / (1 - μ 3)) * (1 - μ 1 / (1 - μ 3)) =
          (1 - μ 0 / (1 - μ 3)) * (1 - μ 1 / (1 - μ 3)) * (1 - μ 2 / μ 3) := by ring
      rw [← mul_assoc, hid]; exact mul_le_mul_of_nonneg_left (by linarith) h01_nn

private lemma curve2_zero_mono {μ : Fin 4 → ℝ} {t_lo t : ℝ} (ha0 : μ 0 = 0) (hb0 : μ 1 = 0)
    (hμ0 : ∀ i, 0 ≤ μ i) (htlo_pos : 0 < t_lo) (ht_ge : t_lo ≤ t) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}) μ
        ![1 - t_lo, 1 - t_lo, t_lo, t_lo] ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}) μ
        ![1 - t, 1 - t, t, t] := by
  rw [clutterProb_c42_eq, clutterProb_c42_eq]
  have hw0_l : (![1 - t_lo, 1 - t_lo, t_lo, t_lo] : Fin 4 → ℝ) 0 = 1 - t_lo := rfl
  have hw1_l : (![1 - t_lo, 1 - t_lo, t_lo, t_lo] : Fin 4 → ℝ) 1 = 1 - t_lo := rfl
  have hw2_l : (![1 - t_lo, 1 - t_lo, t_lo, t_lo] : Fin 4 → ℝ) 2 = t_lo := rfl
  have hw3_l : (![1 - t_lo, 1 - t_lo, t_lo, t_lo] : Fin 4 → ℝ) 3 = t_lo := rfl
  have hw0_t : (![1 - t, 1 - t, t, t] : Fin 4 → ℝ) 0 = 1 - t := rfl
  have hw1_t : (![1 - t, 1 - t, t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
  have hw2_t : (![1 - t, 1 - t, t, t] : Fin 4 → ℝ) 2 = t := rfl
  have hw3_t : (![1 - t, 1 - t, t, t] : Fin 4 → ℝ) 3 = t := rfl
  rw [hw0_l, hw1_l, hw2_l, hw3_l, hw0_t, hw1_t, hw2_t, hw3_t, ha0, hb0]
  have ht_pos : 0 < t := htlo_pos.trans_le ht_ge
  have hdiv : μ 2 * μ 3 / t ^ 2 ≤ μ 2 * μ 3 / t_lo ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg (hμ0 2) (hμ0 3)) (pow_pos htlo_pos 2) (by nlinarith)
  have hid1 : (1 - μ 2 / t_lo) * (1 - μ 3 / t_lo) +
      (μ 2 / t_lo + μ 3 / t_lo - 2 * (μ 2 / t_lo) * (μ 3 / t_lo)) * (1 - 0 / (1 - t_lo)) *
        (1 - 0 / (1 - t_lo)) = 1 - μ 2 * μ 3 / t_lo ^ 2 := by
    have := htlo_pos.ne'; field_simp; ring
  have hid2 : (1 - μ 2 / t) * (1 - μ 3 / t) +
      (μ 2 / t + μ 3 / t - 2 * (μ 2 / t) * (μ 3 / t)) * (1 - 0 / (1 - t)) *
        (1 - 0 / (1 - t)) = 1 - μ 2 * μ 3 / t ^ 2 := by
    have := ht_pos.ne'; field_simp; ring
  linarith

/-- **Curve-2 Bound**: along `w = ![1 - t, 1 - t, t, t]` (`t ∈ [1 / 2, 1)`) on
`C_{4.2} = {S : #S ≤ 1 ∨ S = {0, 1}}`, `clutterProb C_{4.2} μ w` is bounded below by
`samuelsQSubset μ T` for some proper subset `T`. -/
theorem curve2_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht_half : 1 / 2 ≤ t) (ht1 : t < 1)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - t ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}) μ
          ![1 - t, 1 - t, t, t] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha_nn : 0 ≤ a := hμ0 0; have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1 ∨ S = {0, 1}
  have hQ01 : samuelsQSubset μ {0, 1} = (1 - c / (1 - a - b)) * (1 - d / (1 - a - b)) := by
    rw [samuelsQSubset_def]
    have hc_s : univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} := by decide
    rw [hc_s, prod_pair (by decide), sum_pair (by decide)]; dsimp only [a, b, c, d]; ring
  have h_hi : ∀ x, 1 - a - b ≤ x → x < 1 → c ≤ x → d ≤ x → a ≤ 1 - x → b ≤ 1 - x →
      samuelsQSubset μ {0, 1} ≤ clutterProb C μ ![1 - x, 1 - x, x, x] := by
    intro x hx_ge hx1 hcx hdx hax hbx
    rw [hQ01, clutterProb_c42_eq]
    have hw0 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 0 = 1 - x := rfl
    have hw1 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 1 = 1 - x := rfl
    have hw2 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 2 = x := rfl
    have hw3 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 3 = x := rfl
    rw [hw0, hw1, hw2, hw3]
    have hx_pos : 0 < x := by linarith
    have hu_pos : 0 < 1 - x := by linarith
    have h1ab_pos : 0 < 1 - a - b := by linarith
    have hextra : 0 ≤ (μ 2 / x + μ 3 / x - 2 * (μ 2 / x) * (μ 3 / x)) *
        (1 - μ 0 / (1 - x)) * (1 - μ 1 / (1 - x)) := by
      have hcd : μ 2 / x + μ 3 / x - 2 * (μ 2 / x) * (μ 3 / x) =
          (μ 2 / x) * (1 - μ 3 / x) + (μ 3 / x) * (1 - μ 2 / x) := by ring
      have hc1 : 0 ≤ 1 - μ 2 / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hcx)
      have hd1 : 0 ≤ 1 - μ 3 / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hdx)
      have ha1 : 0 ≤ 1 - μ 0 / (1 - x) := sub_nonneg.mpr ((div_le_one hu_pos).mpr hax)
      have hb1 : 0 ≤ 1 - μ 1 / (1 - x) := sub_nonneg.mpr ((div_le_one hu_pos).mpr hbx)
      rw [hcd]; positivity
    have h1 : 1 - c / (1 - a - b) ≤ 1 - c / x :=
      sub_le_sub_left (div_le_div_of_nonneg_left hc_nn h1ab_pos hx_ge) 1
    have h2 : 1 - d / (1 - a - b) ≤ 1 - d / x :=
      sub_le_sub_left (div_le_div_of_nonneg_left hd_nn h1ab_pos hx_ge) 1
    have hmain : (1 - c / (1 - a - b)) * (1 - d / (1 - a - b)) ≤ (1 - μ 2 / x) * (1 - μ 3 / x) :=
      mul_le_mul h1 h2 (sub_nonneg.mpr ((div_le_one h1ab_pos).mpr (by linarith)))
        (sub_nonneg.mpr ((div_le_one hx_pos).mpr hcx))
    linarith
  by_cases hge : 1 - a - b ≤ t
  · exact ⟨{0, 1}, by decide, h_hi t hge ht1 hμ_le.2.2.1 hμ_le.2.2.2 hμ_le.1 hμ_le.2.1⟩
  · push Not at hge
    by_cases hab0 : a + b = 0
    · rcases curve2_left_endpoint hμ0 (by linarith [hμ_le.1]) (by linarith [hμ_le.2.1]) hsum with
        ⟨T, hT, hle_l⟩
      exact ⟨T, hT, hle_l.trans (curve2_zero_mono (by dsimp only [a, b] at hab0; linarith)
        (by dsimp only [a, b] at hab0; linarith) hμ0
        (by have := le_max_left (1 / 2) (max (μ 2) (μ 3)); linarith)
        (max_le ht_half (max_le hμ_le.2.2.1 hμ_le.2.2.2)))⟩
    · let t_lo := max (1 / 2 : ℝ) (max c d)
      have ht_ge_lo : t_lo ≤ t := max_le ht_half (max_le hμ_le.2.2.1 hμ_le.2.2.2)
      have h_left : ∃ T : Finset (Fin 4), #T < 4 ∧
          samuelsQSubset μ T ≤ clutterProb C μ ![1 - t_lo, 1 - t_lo, t_lo, t_lo] :=
        curve2_left_endpoint hμ0 (by linarith [hμ_le.1]) (by linarith [hμ_le.2.1]) hsum
      let s_ab := a + b; let p_ab := a * b; let S_cd := c + d; let P_cd := c * d
      have hs_pos : 0 < s_ab := lt_of_le_of_ne (by dsimp only [s_ab]; linarith) (Ne.symm hab0)
      have hS_sub_2P : 0 ≤ S_cd - 2 * P_cd := by
        have hc1 : 0 ≤ 1 - c := by linarith
        have hd1 : 0 ≤ 1 - d := by linarith
        have hid : S_cd - 2 * P_cd = c * (1 - d) + d * (1 - c) := by dsimp only [S_cd, P_cd]; ring
        rw [hid]; positivity
      have hs_sub_p : 0 ≤ s_ab - p_ab := by
        have hb1 : 0 ≤ 1 - b := by linarith
        have hid : s_ab - p_ab = a * (1 - b) + b := by dsimp only [s_ab, p_ab]; ring
        rw [hid]; positivity
      let A₁ := (S_cd - 2 * P_cd) * (s_ab - p_ab) + 2 * P_cd * p_ab
      let A₂ := P_cd * (1 - 2 * s_ab + 2 * p_ab)
      let B₂ := -(S_cd - 2 * P_cd) * p_ab
      have hA₁_nn : 0 ≤ A₁ := by
        have hp_nn : 0 ≤ p_ab := mul_nonneg ha_nn hb_nn
        have hP_nn : 0 ≤ P_cd := mul_nonneg hc_nn hd_nn
        dsimp only [A₁]; positivity
      have hA₂_nn : 0 ≤ A₂ := by
        have h12s : 0 ≤ 1 - 2 * s_ab := by dsimp only [s_ab]; linarith [ht_half]
        have hp_nn : 0 ≤ p_ab := mul_nonneg ha_nn hb_nn
        have hP_nn : 0 ≤ P_cd := mul_nonneg hc_nn hd_nn
        dsimp only [A₂]; positivity
      have hpf : ∀ x ∈ Set.Icc t_lo (1 - s_ab),
          clutterProb C μ ![1 - x, 1 - x, x, x] =
            1 - invPowTerm A₁ A₂ 0 1 0 x - invPowTerm A₁ B₂ 0 (-1) 1 x := by
        intro x hx
        have hx0 : x ≠ 0 :=
          (by have := (le_max_left (1 / 2) (max c d)).trans hx.1; linarith : 0 < x).ne'
        have hu0 : 1 - x ≠ 0 := (by linarith [hx.2] : 0 < 1 - x).ne'
        rw [clutterProb_c42_eq, invPowTerm_def, invPowTerm_def]
        have hw0 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 0 = 1 - x := rfl
        have hw1 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 1 = 1 - x := rfl
        have hw2 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 2 = x := rfl
        have hw3 : (![1 - x, 1 - x, x, x] : Fin 4 → ℝ) 3 = x := rfl
        rw [hw0, hw1, hw2, hw3]
        have hx_rw : 1 * x + 0 = x := by ring
        have hu_rw : -1 * x + 1 = 1 - x := by ring
        rw [hx_rw, hu_rw]; dsimp only [a, b, c, d, A₁, A₂, B₂, s_ab, p_ab, S_cd, P_cd]
        field_simp; ring
      have hd2 : ∀ x ∈ Set.Icc t_lo (1 - s_ab),
          0 ≤ invPowTerm'' A₁ A₂ 0 1 0 x + invPowTerm'' A₁ B₂ 0 (-1) 1 x := by
        intro x hx
        have hx_pos : 0 < x := by have := (le_max_left (1 / 2) (max c d)).trans hx.1; linarith
        let u := 1 - x
        have hu_ge_s : s_ab ≤ u := by dsimp only [u]; linarith [hx.2]
        have hu_pos : 0 < u := hs_pos.trans_le hu_ge_s
        rw [invPowTerm''_def, invPowTerm''_def]
        have h1 : 1 * x + 0 = x := by ring
        have h2 : -1 * x + 1 = u := by dsimp only [u]; ring
        rw [h1, h2]
        have ht1_nn : 0 ≤ 1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * A₂ * x + 12 * 0) / x ^ 5 := by positivity
        have hcore : 0 ≤ (s_ab - p_ab) * s_ab - 3 * p_ab := by
          have hid : (s_ab - p_ab) * s_ab - 3 * p_ab =
              (a - b) ^ 2 * (3 + s_ab) / 4 + s_ab ^ 2 * (1 - s_ab) / 4 := by
            dsimp only [s_ab, p_ab]; ring
          have h1s : 0 ≤ 1 - s_ab := by dsimp only [s_ab]; linarith
          rw [hid]; positivity
        have hquad : 0 ≤ 2 * A₁ * u ^ 2 + 6 * B₂ * u := by
          have hid : 2 * A₁ * u ^ 2 + 6 * B₂ * u =
              2 * u * ((S_cd - 2 * P_cd) * (((s_ab - p_ab) * s_ab - 3 * p_ab) +
                (s_ab - p_ab) * (u - s_ab)) + 2 * P_cd * p_ab * u) := by
            dsimp only [A₁, B₂]; ring
          have hus : 0 ≤ u - s_ab := sub_nonneg.mpr hu_ge_s
          have hp_nn : 0 ≤ p_ab := mul_nonneg ha_nn hb_nn
          have hP_nn : 0 ≤ P_cd := mul_nonneg hc_nn hd_nn
          rw [hid]; positivity
        have ht2_nn : 0 ≤ (-1) ^ 2 * (2 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * 0) / u ^ 5 :=
          div_nonneg (by linarith) (pow_pos hu_pos 5).le
        linarith
      have ht_le_sab : t ≤ 1 - s_ab := by dsimp only [s_ab]; linarith
      have hconc := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := A₂) (A₃ := 0)
        (α₁ := 1) (β₁ := 0)
        (B₁ := A₁) (B₂ := B₂) (B₃ := 0) (α₂ := -1) (β₂ := 1) ht_ge_lo ht_le_sab
        (fun x hx ↦ by have := (le_max_left (1 / 2) (max c d)).trans hx.1; linarith)
        (fun x hx ↦ by linarith [hx.2]) hd2
      dsimp only at hconc
      rw [← hpf t_lo ⟨le_rfl, ht_ge_lo.trans ht_le_sab⟩,
        ← hpf (1 - s_ab) ⟨ht_ge_lo.trans ht_le_sab, le_rfl⟩,
        ← hpf t ⟨ht_ge_lo, ht_le_sab⟩] at hconc
      rcases le_total (clutterProb C μ ![1 - t_lo, 1 - t_lo, t_lo, t_lo])
          (clutterProb C μ ![1 - (1 - s_ab), 1 - (1 - s_ab), 1 - s_ab, 1 - s_ab]) with hle | hle
      · rw [min_eq_left hle] at hconc
        rcases h_left with ⟨T, hT, hle_l⟩
        exact ⟨T, hT, hle_l.trans hconc⟩
      · rw [min_eq_right hle] at hconc
        refine ⟨{0, 1}, by decide, (h_hi (1 - s_ab) (by dsimp only [s_ab]; linarith)
          (by linarith) ?_ ?_ (by dsimp only [s_ab]; linarith)
          (by dsimp only [s_ab]; linarith)).trans hconc⟩
        · exact ((le_max_left c d).trans (le_max_right _ _)).trans (ht_ge_lo.trans ht_le_sab)
        · exact ((le_max_right c d).trans (le_max_right _ _)).trans (ht_ge_lo.trans ht_le_sab)

private lemma star3_poly_nonneg {a b c u : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (he1_le : a + b + c ≤ u) (hu_le1 : u ≤ 1) :
    let e₁ := a + b + c
    let e₂ := a * b + a * c + b * c
    let e₃ := a * b * c
    0 ≤ 2 * (e₁ - e₂ + e₃) * u ^ 2 - 6 * (e₂ - e₃) * u + 12 * e₃ := by
  intro e₁ e₂ e₃
  let v : Fin 3 → ℝ := ![a, b, c]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort v
  let m : Fin 3 → ℝ := v ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort v
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> simp [v, ha0, hb0, hc0]
  have hm0 : 0 ≤ m 0 := hv0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hs1 : m 0 + m 1 + m 2 = e₁ := by
    have h := Equiv.sum_comp σ v
    simpa [m, v, e₁, Fin.sum_univ_three, add_assoc] using h
  have hs2 : m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = e₂ := by
    have hsq : ∑ i, (m i) ^ 2 = ∑ i, (v i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (v i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsq
    dsimp only [e₁, e₂] at hs1 ⊢; nlinarith [hs1]
  have hs3 : m 0 * m 1 * m 2 = e₃ := by
    have hp : ∏ i, m i = ∏ i, v i := Equiv.prod_comp σ v
    simpa [m, v, Fin.prod_univ_three, e₃, mul_assoc] using hp
  let a₀ := m 0; let p := m 1 - m 0; let q := m 2 - m 1; let r := 1 - (m 0 + m 1 + m 2)
  have ha₀ : 0 ≤ a₀ := hm0
  have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith [hs1]
  have hone : 3 * a₀ + 2 * p + q + r = 1 := by dsimp only [a₀, p, q, r]; ring
  have hr0_nn : 0 ≤ 2 * (e₁ - e₂ + e₃) * e₁ ^ 2 - 6 * (e₂ - e₃) * e₁ + 12 * e₃ := by
    have hid : 2 * (e₁ - e₂ + e₃) * e₁ ^ 2 - 6 * (e₂ - e₃) * e₁ + 12 * e₃ =
        2 * q ^ 3 * r ^ 2 + 4 * q ^ 4 * r + 2 * q ^ 5 + 6 * p * q ^ 2 * r ^ 2 +
        18 * p * q ^ 3 * r + 12 * p * q ^ 4 + 6 * p ^ 2 * q * r ^ 2 +
        26 * p ^ 2 * q ^ 2 * r + 24 * p ^ 2 * q ^ 3 + 4 * p ^ 3 * r ^ 2 +
        16 * p ^ 3 * q * r + 16 * p ^ 3 * q ^ 2 + 8 * p ^ 4 * r + 6 * a₀ * q ^ 2 * r ^ 2 +
        20 * a₀ * q ^ 3 * r + 14 * a₀ * q ^ 4 + 18 * a₀ * p * q * r ^ 2 +
        66 * a₀ * p * q ^ 2 * r + 60 * a₀ * p * q ^ 3 + 18 * a₀ * p ^ 2 * r ^ 2 +
        78 * a₀ * p ^ 2 * q * r + 76 * a₀ * p ^ 2 * q ^ 2 + 52 * a₀ * p ^ 3 * r +
        32 * a₀ * p ^ 3 * q + 16 * a₀ * p ^ 4 + 12 * a₀ ^ 2 * q * r ^ 2 +
        36 * a₀ ^ 2 * q ^ 2 * r + 32 * a₀ ^ 2 * q ^ 3 + 24 * a₀ ^ 2 * p * r ^ 2 +
        108 * a₀ ^ 2 * p * q * r + 96 * a₀ ^ 2 * p * q ^ 2 + 108 * a₀ ^ 2 * p ^ 2 * r +
        96 * a₀ ^ 2 * p ^ 2 * q + 64 * a₀ ^ 2 * p ^ 3 + 12 * a₀ ^ 3 * r ^ 2 +
        48 * a₀ ^ 3 * q * r + 32 * a₀ ^ 3 * q ^ 2 + 96 * a₀ ^ 3 * p * r +
        92 * a₀ ^ 3 * p * q + 92 * a₀ ^ 3 * p ^ 2 + 36 * a₀ ^ 4 * r + 30 * a₀ ^ 4 * q +
        60 * a₀ ^ 4 * p + 18 * a₀ ^ 5 := by
      rw [← hs1, ← hs2, ← hs3]
      calc 2 * (m 0 + m 1 + m 2 - (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) + m 0 * m 1 * m 2) *
              (m 0 + m 1 + m 2) ^ 2 -
            6 * (m 0 * m 1 + m 0 * m 2 + m 1 * m 2 - m 0 * m 1 * m 2) * (m 0 + m 1 + m 2) +
            12 * (m 0 * m 1 * m 2)
          = 2 * ((3 * a₀ + 2 * p + q) * (3 * a₀ + 2 * p + q + r) ^ 2 -
              (a₀ * (a₀ + p) + a₀ * (a₀ + p + q) + (a₀ + p) * (a₀ + p + q)) *
                (3 * a₀ + 2 * p + q + r) + a₀ * (a₀ + p) * (a₀ + p + q)) *
              (3 * a₀ + 2 * p + q) ^ 2 -
            6 * ((a₀ * (a₀ + p) + a₀ * (a₀ + p + q) + (a₀ + p) * (a₀ + p + q)) *
              (3 * a₀ + 2 * p + q + r) - a₀ * (a₀ + p) * (a₀ + p + q)) *
              (3 * a₀ + 2 * p + q) * (3 * a₀ + 2 * p + q + r) +
            12 * (a₀ * (a₀ + p) * (a₀ + p + q)) * (3 * a₀ + 2 * p + q + r) ^ 2 := by
            rw [hone]; dsimp only [a₀, p, q]; ring
        _ = _ := by ring
    rw [hid]; positivity
  have hr1_nn : 0 ≤ 4 * (e₁ - e₂ + e₃) * e₁ - 6 * (e₂ - e₃) := by
    have hid : 4 * (e₁ - e₂ + e₃) * e₁ - 6 * (e₂ - e₃) =
        4 * q ^ 2 * r ^ 2 + 8 * q ^ 3 * r + 4 * q ^ 4 + 10 * p * q * r ^ 2 +
        32 * p * q ^ 2 * r + 22 * p * q ^ 3 + 10 * p ^ 2 * r ^ 2 + 48 * p ^ 2 * q * r +
        46 * p ^ 2 * q ^ 2 + 32 * p ^ 3 * r + 48 * p ^ 3 * q + 24 * p ^ 4 +
        12 * a₀ * q * r ^ 2 + 40 * a₀ * q ^ 2 * r + 28 * a₀ * q ^ 3 + 24 * a₀ * p * r ^ 2 +
        118 * a₀ * p * q * r + 118 * a₀ * p * q ^ 2 + 118 * a₀ * p ^ 2 * r +
        186 * a₀ * p ^ 2 * q + 124 * a₀ * p ^ 3 + 18 * a₀ ^ 2 * r ^ 2 + 78 * a₀ ^ 2 * q * r +
        76 * a₀ ^ 2 * q ^ 2 + 156 * a₀ ^ 2 * p * r + 244 * a₀ ^ 2 * p * q +
        244 * a₀ ^ 2 * p ^ 2 + 78 * a₀ ^ 3 * r + 112 * a₀ ^ 3 * q + 224 * a₀ ^ 3 * p +
        84 * a₀ ^ 4 := by
      rw [← hs1, ← hs2, ← hs3]
      calc 4 * (m 0 + m 1 + m 2 - (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) + m 0 * m 1 * m 2) *
              (m 0 + m 1 + m 2) - 6 * (m 0 * m 1 + m 0 * m 2 + m 1 * m 2 - m 0 * m 1 * m 2)
          = 4 * ((3 * a₀ + 2 * p + q) * (3 * a₀ + 2 * p + q + r) ^ 2 -
              (a₀ * (a₀ + p) + a₀ * (a₀ + p + q) + (a₀ + p) * (a₀ + p + q)) *
                (3 * a₀ + 2 * p + q + r) + a₀ * (a₀ + p) * (a₀ + p + q)) * (3 * a₀ + 2 * p + q) -
            6 * ((a₀ * (a₀ + p) + a₀ * (a₀ + p + q) + (a₀ + p) * (a₀ + p + q)) *
              (3 * a₀ + 2 * p + q + r) - a₀ * (a₀ + p) * (a₀ + p + q)) *
              (3 * a₀ + 2 * p + q + r) := by
            rw [hone]; dsimp only [a₀, p, q]; ring
        _ = _ := by ring
    rw [hid]; positivity
  have he123_nn : 0 ≤ e₁ - e₂ + e₃ := by
    have h1b : 0 ≤ 1 - b := by linarith
    have h1c : 0 ≤ 1 - c := by linarith
    have hid : e₁ - e₂ + e₃ = a * (1 - b) * (1 - c) + b * (1 - c) + c := by
      dsimp only [e₁, e₂, e₃]; ring
    rw [hid]; positivity
  have hue : 0 ≤ u - e₁ := sub_nonneg.mpr he1_le
  have hexp : 2 * (e₁ - e₂ + e₃) * u ^ 2 - 6 * (e₂ - e₃) * u + 12 * e₃ =
      (2 * (e₁ - e₂ + e₃) * e₁ ^ 2 - 6 * (e₂ - e₃) * e₁ + 12 * e₃) +
        (u - e₁) * (4 * (e₁ - e₂ + e₃) * e₁ - 6 * (e₂ - e₃)) +
        2 * (e₁ - e₂ + e₃) * (u - e₁) ^ 2 := by ring
  rw [hexp]; positivity

/-- **Star-3 Bound**: along `w = ![1 - t, 1 - t, 1 - t, t]` (`t ∈ (0, 1)`) on
`C_{4.6} = {S : 3 ∉ S ∨ S = {3}}`, `clutterProb C_{4.6} μ w` is bounded below by either
`samuelsQSubset μ {3}` or `samuelsQSubset μ {0, 1, 2}`. -/
theorem star3_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - t ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ 3 ∉ S ∨ S = {3}) μ
          ![1 - t, 1 - t, 1 - t, t] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha_nn : 0 ≤ a := hμ0 0; have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 4) ↦ 3 ∉ S ∨ S = {3}
  have hQ012 : samuelsQSubset μ {0, 1, 2} = 1 - d / (1 - a - b - c) := by
    rw [samuelsQSubset_def]
    have hc_s : univ \ ({0, 1, 2} : Finset (Fin 4)) = {3} := by decide
    rw [hc_s, prod_singleton, sum_insert (by decide), sum_pair (by decide)]
    dsimp only [a, b, c, d]; ring
  have hQ3 : samuelsQSubset μ {3} =
      (1 - a / (1 - d)) * (1 - b / (1 - d)) * (1 - c / (1 - d)) := by
    rw [samuelsQSubset_def]
    have hc_s : univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
    dsimp only [a, b, c, d]; ring
  by_cases hhi : 1 - a - b - c ≤ t
  · refine ⟨{0, 1, 2}, by decide, ?_⟩
    rw [hQ012, clutterProb_c46_eq]
    have hw0 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 1 - t := rfl
    have hw1 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
    have hw2 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
    have hw3 : (![1 - t, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
    rw [hw0, hw1, hw2, hw3]
    have hu_pos : 0 < 1 - t := by linarith
    have hP_nn : 0 ≤ (1 - μ 0 / (1 - t)) * (1 - μ 1 / (1 - t)) * (1 - μ 2 / (1 - t)) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hu_pos).mpr hμ_le.1))
        (sub_nonneg.mpr ((div_le_one hu_pos).mpr hμ_le.2.1)))
        (sub_nonneg.mpr ((div_le_one hu_pos).mpr hμ_le.2.2.1))
    have h1 : (μ 3 / t) * (1 - (1 - μ 0 / (1 - t)) * (1 - μ 1 / (1 - t)) * (1 - μ 2 / (1 - t))) ≤
        d / t := mul_le_of_le_one_right (div_nonneg hd_nn ht0.le) (by linarith)
    have h2 : d / t ≤ d / (1 - a - b - c) :=
      div_le_div_of_nonneg_left hd_nn (by linarith) hhi
    linarith
  · push Not at hhi
    by_cases hd0 : d = 0
    · refine ⟨{0, 1, 2}, by decide, ?_⟩
      have hd' : μ 3 = 0 := hd0
      rw [hQ012, clutterProb_c46_eq, hd0, hd']; simp
    · let e₁ := a + b + c; let e₂ := a * b + a * c + b * c; let e₃ := a * b * c
      by_cases he1_0 : e₁ = 0
      · refine ⟨{3}, by decide, ?_⟩
        have ha0 : a = 0 := by dsimp only [e₁] at he1_0; linarith
        have hb0 : b = 0 := by dsimp only [e₁] at he1_0; linarith
        have hc0 : c = 0 := by dsimp only [e₁] at he1_0; linarith
        have ha' : μ 0 = 0 := ha0; have hb' : μ 1 = 0 := hb0; have hc' : μ 2 = 0 := hc0
        rw [hQ3, clutterProb_c46_eq, ha0, hb0, hc0, ha', hb', hc']; simp
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
        have he1_pos : 0 < e₁ := lt_of_le_of_ne (by dsimp only [e₁]; linarith) (Ne.symm he1_0)
        let A₁ := d * (e₁ - e₂ + e₃)
        let B₂ := -d * (e₂ - e₃)
        let B₃ := d * e₃
        have hA₁_nn : 0 ≤ A₁ := by
          have h1b : 0 ≤ 1 - b := by linarith
          have h1c : 0 ≤ 1 - c := by linarith
          have hid : e₁ - e₂ + e₃ = a * (1 - b) * (1 - c) + b * (1 - c) + c := by
            dsimp only [e₁, e₂, e₃]; ring
          dsimp only [A₁]; rw [hid]; positivity
        have hpf : ∀ x ∈ Set.Icc d (1 - e₁),
            clutterProb C μ ![1 - x, 1 - x, 1 - x, x] =
              1 - invPowTerm A₁ 0 0 1 0 x - invPowTerm A₁ B₂ B₃ (-1) 1 x := by
          intro x hx
          have hx0 : x ≠ 0 := (hd_pos.trans_le hx.1).ne'
          have hu0 : 1 - x ≠ 0 := (by linarith [hx.2] : 0 < 1 - x).ne'
          rw [clutterProb_c46_eq, invPowTerm_def, invPowTerm_def]
          have hw0 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 0 = 1 - x := rfl
          have hw1 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 1 = 1 - x := rfl
          have hw2 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 2 = 1 - x := rfl
          have hw3 : (![1 - x, 1 - x, 1 - x, x] : Fin 4 → ℝ) 3 = x := rfl
          rw [hw0, hw1, hw2, hw3]
          have hx_rw : 1 * x + 0 = x := by ring
          have hu_rw : -1 * x + 1 = 1 - x := by ring
          rw [hx_rw, hu_rw]; dsimp only [a, b, c, d, A₁, B₂, B₃, e₁, e₂, e₃]
          field_simp; ring
        have hd2 : ∀ x ∈ Set.Icc d (1 - e₁),
            0 ≤ invPowTerm'' A₁ 0 0 1 0 x + invPowTerm'' A₁ B₂ B₃ (-1) 1 x := by
          intro x hx
          have hx_pos : 0 < x := hd_pos.trans_le hx.1
          let u := 1 - x
          have hu_ge : e₁ ≤ u := by dsimp only [u]; linarith [hx.2]
          have hu_le1 : u ≤ 1 := by dsimp only [u]; linarith
          have hu_pos : 0 < u := he1_pos.trans_le hu_ge
          rw [invPowTerm''_def, invPowTerm''_def]
          have h1 : 1 * x + 0 = x := by ring
          have h2 : -1 * x + 1 = u := by dsimp only [u]; ring
          rw [h1, h2]
          have ht1_nn : 0 ≤ 1 ^ 2 * (2 * A₁ * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 := by positivity
          have hst := star3_poly_nonneg ha_nn hb_nn hc_nn hu_ge hu_le1
          dsimp only at hst
          have hnum : (-1) ^ 2 * (2 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃) =
              d * (2 * (e₁ - e₂ + e₃) * u ^ 2 - 6 * (e₂ - e₃) * u + 12 * e₃) := by
            dsimp only [A₁, B₂, B₃, e₁, e₂, e₃]; ring
          have ht2_nn : 0 ≤ (-1) ^ 2 * (2 * A₁ * u ^ 2 + 6 * B₂ * u + 12 * B₃) / u ^ 5 := by
            rw [hnum]; exact div_nonneg (mul_nonneg hd_nn hst) (pow_pos hu_pos 5).le
          linarith
        have hconc := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0)
          (α₁ := 1) (β₁ := 0)
          (B₁ := A₁) (B₂ := B₂) (B₃ := B₃) (α₂ := -1) (β₂ := 1) hμ_le.2.2.2
          (by dsimp only [e₁]; linarith)
          (fun x hx ↦ by have := hd_pos.trans_le hx.1; linarith)
          (fun x hx ↦ by linarith [hx.2]) hd2
        dsimp only at hconc
        have hd_le_r : d ≤ 1 - e₁ := by dsimp only [e₁]; linarith
        rw [← hpf d ⟨le_rfl, hd_le_r⟩, ← hpf (1 - e₁) ⟨hd_le_r, le_rfl⟩,
          ← hpf t ⟨hμ_le.2.2.2, by dsimp only [e₁]; linarith⟩] at hconc
        rcases le_total (clutterProb C μ ![1 - d, 1 - d, 1 - d, d])
            (clutterProb C μ ![1 - (1 - e₁), 1 - (1 - e₁), 1 - (1 - e₁), 1 - e₁]) with hle | hle
        · rw [min_eq_left hle] at hconc
          refine ⟨{3}, by decide, (le_of_eq ?_).trans hconc⟩
          rw [hQ3, clutterProb_c46_eq]
          have hw0 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 0 = 1 - d := rfl
          have hw1 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 1 = 1 - d := rfl
          have hw2 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 2 = 1 - d := rfl
          have hw3 : (![1 - d, 1 - d, 1 - d, d] : Fin 4 → ℝ) 3 = d := rfl
          rw [hw0, hw1, hw2, hw3]
          have hd_ne : μ 3 ≠ 0 := hd_pos.ne'
          dsimp only [a, b, c, d]; rw [div_self hd_ne]; ring
        · rw [min_eq_right hle] at hconc
          refine ⟨{0, 1, 2}, by decide, (?_ : samuelsQSubset μ {0, 1, 2} ≤ _).trans hconc⟩
          rw [hQ012, clutterProb_c46_eq]
          have hw0 : (![1 - (1 - e₁), 1 - (1 - e₁), 1 - (1 - e₁), 1 - e₁] : Fin 4 → ℝ) 0 =
              1 - (1 - e₁) := rfl
          have hw1 : (![1 - (1 - e₁), 1 - (1 - e₁), 1 - (1 - e₁), 1 - e₁] : Fin 4 → ℝ) 1 =
              1 - (1 - e₁) := rfl
          have hw2 : (![1 - (1 - e₁), 1 - (1 - e₁), 1 - (1 - e₁), 1 - e₁] : Fin 4 → ℝ) 2 =
              1 - (1 - e₁) := rfl
          have hw3 : (![1 - (1 - e₁), 1 - (1 - e₁), 1 - (1 - e₁), 1 - e₁] : Fin 4 → ℝ) 3 =
              1 - e₁ := rfl
          rw [hw0, hw1, hw2, hw3]
          have hsub : 1 - (1 - e₁) = e₁ := by ring
          rw [hsub]
          have hP_nn : 0 ≤ (1 - μ 0 / e₁) * (1 - μ 1 / e₁) * (1 - μ 2 / e₁) :=
            mul_nonneg (mul_nonneg
              (sub_nonneg.mpr ((div_le_one he1_pos).mpr (by dsimp only [e₁, a, b, c]; linarith)))
              (sub_nonneg.mpr ((div_le_one he1_pos).mpr (by dsimp only [e₁, a, b, c]; linarith))))
              (sub_nonneg.mpr ((div_le_one he1_pos).mpr (by dsimp only [e₁, a, b, c]; linarith)))
          have h1 : (μ 3 / (1 - e₁)) * (1 - (1 - μ 0 / e₁) * (1 - μ 1 / e₁) * (1 - μ 2 / e₁)) ≤
              d / (1 - e₁) :=
            mul_le_of_le_one_right (div_nonneg hd_nn (by linarith)) (by linarith)
          have heq : 1 - a - b - c = 1 - e₁ := by dsimp only [e₁]; ring
          rw [heq]; linarith

end HalfAndStarBounds

end ProbabilityTheory
