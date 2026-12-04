/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsFourHalf

/-!
# Four-Variable Triple-Threshold Clutter Bounds

This module establishes three four-variable extreme-point inequalities for Samuels' conjecture:
* the uniform `1 / 3`-weight bound on `{S : Finset (Fin 4) | #S ≤ 2}` (`vert4_third_bound`),
* the symmetric triple-weight line bound along `![1 - 2 * t, t, t, t]` for `t ∈ [1 / 3, 1 / 2)`
  on `{S : Finset (Fin 4) | #S ≤ 2}` (`c411_line_bound`), and
* the low-parameter bound along `![s, s, s, 1 - 2 * s]` for `s ∈ (0, 1 / 3]` on
  `{S : Finset (Fin 4) | #S ≤ 2 ∨ S = {0, 1, 2}}` (`curve13_lo_bound`).

## Main declarations

* `ProbabilityTheory.vert4_third_bound`: uniform `1 / 3`-weight bound on `#S ≤ 2`.
* `ProbabilityTheory.c411_line_bound`: symmetric triple-weight line bound on `#S ≤ 2`.
* `ProbabilityTheory.curve13_lo_bound`: low-parameter bound on `#S ≤ 2 ∨ S = {0, 1, 2}`.
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Triple-Threshold Vertex, Line, and Low-Parameter Bounds -/

section ThirdAndTripleBounds

private def v4tDiff (m₀ m₁ m₂ m₃ : ℝ) : ℝ :=
  (1 - 81 * m₀ * m₁ * m₂ * m₃ -
      27 * (1 - 3 * m₀) * m₁ * m₂ * m₃ -
      27 * (1 - 3 * m₁) * m₀ * m₂ * m₃ -
      27 * (1 - 3 * m₂) * m₀ * m₁ * m₃ -
      27 * (1 - 3 * m₃) * m₀ * m₁ * m₂) * (1 - m₁ - m₂) ^ 2 -
    (1 - m₁ - m₂ - m₀) * (1 - m₁ - m₂ - m₃)

private lemma v4tDiff_m1_m2_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (hm₂_th : m₂ ≤ 1 / 3) (hsum : 2 * m₁ + 2 * m₂ ≤ 1) : 0 ≤ v4tDiff m₁ m₁ m₂ m₂ := by
  by_cases h2 : 2 * m₁ ≤ m₂
  · let c₀ := 1 - 3 * m₂; let c₁ := 3 * m₂ - 6 * m₁; let c₂ := 6 * m₁
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff m₁ m₁ m₂ m₂ =
        (1 / 144 : ℝ) * c₂ ^ 6 + (7 / 72 : ℝ) * c₁ * c₂ ^ 5 +
        (23 / 48 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (41 / 36 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (17 / 12 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (8 / 9 : ℝ) * c₁ ^ 5 * c₂ + (2 / 9 : ℝ) * c₁ ^ 6 +
        (11 / 72 : ℝ) * c₀ * c₂ ^ 5 + (95 / 72 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (38 / 9 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (19 / 3 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (9 / 2 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (11 / 9 : ℝ) * c₀ * c₁ ^ 5 +
        (11 / 12 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + (16 / 3 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (43 / 4 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + 9 * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (8 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (41 / 18 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (145 / 18 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (26 / 3 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (26 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (79 / 36 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (34 / 9 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (14 / 9 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (1 / 2 : ℝ) * c₀ ^ 5 * c₂ + (1 / 3 : ℝ) * c₀ ^ 5 * c₁ := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  · let c₀ := 1 - 2 * m₁ - 2 * m₂; let c₁ := 6 * m₂ - 6 * m₁; let c₂ := 8 * m₁ - 4 * m₂
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff m₁ m₁ m₂ m₂ =
        (3 / 1024 : ℝ) * c₂ ^ 6 + (9 / 512 : ℝ) * c₁ * c₂ ^ 5 +
        (415 / 9216 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (145 / 2304 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (41 / 768 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (1 / 36 : ℝ) * c₁ ^ 5 * c₂ +
        (1 / 144 : ℝ) * c₁ ^ 6 + (23 / 256 : ℝ) * c₀ * c₂ ^ 5 +
        (115 / 256 : ℝ) * c₀ * c₁ * c₂ ^ 4 + (547 / 576 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 +
        (101 / 96 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 + (59 / 96 : ℝ) * c₀ * c₁ ^ 4 * c₂ +
        (11 / 72 : ℝ) * c₀ * c₁ ^ 5 + (179 / 256 : ℝ) * c₀ ^ 2 * c₂ ^ 4 +
        (179 / 64 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 + (845 / 192 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 +
        (77 / 24 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ + (11 / 12 : ℝ) * c₀ ^ 2 * c₁ ^ 4 +
        (33 / 16 : ℝ) * c₀ ^ 3 * c₂ ^ 3 + (99 / 16 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 +
        (461 / 72 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ + (41 / 18 : ℝ) * c₀ ^ 3 * c₁ ^ 3 +
        (35 / 16 : ℝ) * c₀ ^ 4 * c₂ ^ 2 + (35 / 8 : ℝ) * c₀ ^ 4 * c₁ * c₂ +
        (79 / 36 : ℝ) * c₀ ^ 4 * c₁ ^ 2 + (1 / 2 : ℝ) * c₀ ^ 5 * c₂ +
        (1 / 2 : ℝ) * c₀ ^ 5 * c₁ := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity

private lemma v4tDiff_m1_th_nonneg {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (hm₂_th : m₂ ≤ 1 / 3) (hsum : 2 * m₁ + m₂ ≤ 2 / 3) : 0 ≤ v4tDiff m₁ m₁ m₂ (1 / 3) := by
  by_cases hm₁_6 : m₁ ≤ 1 / 6
  · by_cases h2 : 2 * m₁ ≤ m₂
    · let c₀ := 1 - 3 * m₂; let c₁ := 3 * m₂ - 6 * m₁; let c₂ := 6 * m₁
      have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
      have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
      have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
      have hid : v4tDiff m₁ m₁ m₂ (1 / 3) =
        (1 / 144 : ℝ) * c₂ ^ 6 + (7 / 72 : ℝ) * c₁ * c₂ ^ 5 +
        (23 / 48 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (41 / 36 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (17 / 12 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (8 / 9 : ℝ) * c₁ ^ 5 * c₂ + (2 / 9 : ℝ) * c₁ ^ 6 +
        (5 / 36 : ℝ) * c₀ * c₂ ^ 5 + (23 / 18 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (155 / 36 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (61 / 9 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (91 / 18 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (13 / 9 : ℝ) * c₀ * c₁ ^ 5 +
        (127 / 144 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + (203 / 36 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (451 / 36 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (35 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (35 / 9 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (91 / 36 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (95 / 9 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (41 / 3 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (50 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (61 / 18 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (73 / 9 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (40 / 9 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (35 / 18 : ℝ) * c₀ ^ 5 * c₂ + (17 / 9 : ℝ) * c₀ ^ 5 * c₁ + (1 / 3 : ℝ) * c₀ ^ 6 := by
        dsimp only [v4tDiff, c₀, c₁, c₂]; ring
      rw [hid]; positivity
    · let c₀ := 1 - 6 * m₁; let c₁ := 12 * m₁ - 6 * m₂; let c₂ := 6 * m₂ - 6 * m₁
      have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
      have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
      have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
      have hid : v4tDiff m₁ m₁ m₂ (1 / 3) =
        (1 / 144 : ℝ) * c₂ ^ 6 + (1 / 16 : ℝ) * c₁ * c₂ ^ 5 +
        (11 / 48 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (7 / 16 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (11 / 24 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (1 / 4 : ℝ) * c₁ ^ 5 * c₂ + (1 / 18 : ℝ) * c₁ ^ 6 +
        (5 / 36 : ℝ) * c₀ * c₂ ^ 5 + (15 / 16 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (181 / 72 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (479 / 144 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (13 / 6 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (5 / 9 : ℝ) * c₀ * c₁ ^ 5 +
        (127 / 144 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + (9 / 2 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (1225 / 144 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (127 / 18 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (13 / 6 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (91 / 36 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (109 / 12 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (43 / 4 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (151 / 36 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (61 / 18 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (91 / 12 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (151 / 36 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (35 / 18 : ℝ) * c₀ ^ 5 * c₂ + 2 * c₀ ^ 5 * c₁ + (1 / 3 : ℝ) * c₀ ^ 6 := by
        dsimp only [v4tDiff, c₀, c₁, c₂]; ring
      rw [hid]; positivity
  · -- 1/6 < m₁, m₁ ≤ m₂ ≤ 1/3, 2*m₁ + m₂ ≤ 2/3: vertices (1/6,1/6), (1/6,1/3), (2/9,2/9)
    let c₀ := 4 - 12 * m₁ - 6 * m₂; let c₁ := 6 * m₂ - 6 * m₁; let c₂ := 18 * m₁ - 3
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff m₁ m₁ m₂ (1 / 3) =
        (13 / 2187 : ℝ) * c₂ ^ 6 + (167 / 4374 : ℝ) * c₁ * c₂ ^ 5 +
        (137 / 1458 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (13 / 108 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (115 / 1296 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (1 / 27 : ℝ) * c₁ ^ 5 * c₂ +
        (1 / 144 : ℝ) * c₁ ^ 6 + (136 / 2187 : ℝ) * c₀ * c₂ ^ 5 +
        (307 / 972 : ℝ) * c₀ * c₁ * c₂ ^ 4 + (599 / 972 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 +
        (97 / 162 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 + (43 / 144 : ℝ) * c₀ * c₁ ^ 4 * c₂ +
        (1 / 16 : ℝ) * c₀ * c₁ ^ 5 + (707 / 2916 : ℝ) * c₀ ^ 2 * c₂ ^ 4 +
        (311 / 324 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (1813 / 1296 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 +
        (197 / 216 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ + (11 / 48 : ℝ) * c₀ ^ 2 * c₁ ^ 4 +
        (457 / 972 : ℝ) * c₀ ^ 3 * c₂ ^ 3 + (223 / 162 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 +
        (577 / 432 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ + (7 / 16 : ℝ) * c₀ ^ 3 * c₁ ^ 3 +
        (79 / 162 : ℝ) * c₀ ^ 4 * c₂ ^ 2 + (17 / 18 : ℝ) * c₀ ^ 4 * c₁ * c₂ +
        (11 / 24 : ℝ) * c₀ ^ 4 * c₁ ^ 2 + (7 / 27 : ℝ) * c₀ ^ 5 * c₂ +
        (1 / 4 : ℝ) * c₀ ^ 5 * c₁ + (1 / 18 : ℝ) * c₀ ^ 6 := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity

private lemma v4tDiff_sum_faces_nonneg (m₁ m₂ : ℝ) (hm₁₂ : m₁ ≤ m₂) (hm₂_th : m₂ ≤ 1 / 3) :
    (2 * m₁ + m₂ ≥ 2 / 3 → 2 * m₁ + 2 * m₂ ≤ 1 → 0 ≤ v4tDiff m₁ m₁ m₂ (1 - 2 * m₁ - m₂)) ∧
    (m₁ + 2 * m₂ ≤ 1 → 1 ≤ 2 * m₁ + 2 * m₂ → 0 ≤ v4tDiff (1 - m₁ - 2 * m₂) m₁ m₂ m₂) ∧
    (m₁ + m₂ ≤ 2 / 3 → 2 / 3 ≤ 2 * m₁ + m₂ → 0 ≤ v4tDiff (2 / 3 - m₁ - m₂) m₁ m₂ (1 / 3)) := by
  have hv_m1_sum : 2 * m₁ + m₂ ≥ 2 / 3 → 2 * m₁ + 2 * m₂ ≤ 1 →
      0 ≤ v4tDiff m₁ m₁ m₂ (1 - 2 * m₁ - m₂) := fun hge hle ↦ by
    let c₀ := 6 * m₂ - 6 * m₁; let c₁ := 9 - 18 * m₁ - 18 * m₂; let c₂ := 24 * m₁ + 12 * m₂ - 8
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff m₁ m₁ m₂ (1 - 2 * m₁ - m₂) =
        (3 / 1024 : ℝ) * c₂ ^ 6 + (7 / 384 : ℝ) * c₁ * c₂ ^ 5 +
        (1003 / 20736 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (367 / 5184 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (59 / 972 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (253 / 8748 : ℝ) * c₁ ^ 5 * c₂ +
        (13 / 2187 : ℝ) * c₁ ^ 6 + (9 / 512 : ℝ) * c₀ * c₂ ^ 5 +
        (667 / 6912 : ℝ) * c₀ * c₁ * c₂ ^ 4 + (283 / 1296 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 +
        (331 / 1296 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 + (899 / 5832 : ℝ) * c₀ * c₁ ^ 4 * c₂ +
        (167 / 4374 : ℝ) * c₀ * c₁ ^ 5 + (415 / 9216 : ℝ) * c₀ ^ 2 * c₂ ^ 4 +
        (1429 / 6912 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (53 / 144 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (389 / 1296 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (137 / 1458 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (145 / 2304 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (131 / 576 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (367 / 1296 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (13 / 108 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (41 / 768 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (235 / 1728 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (115 / 1296 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (1 / 36 : ℝ) * c₀ ^ 5 * c₂ + (1 / 27 : ℝ) * c₀ ^ 5 * c₁ + (1 / 144 : ℝ) * c₀ ^ 6 := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  have hv_sum_m2 : m₁ + 2 * m₂ ≤ 1 → 1 ≤ 2 * m₁ + 2 * m₂ →
      0 ≤ v4tDiff (1 - m₁ - 2 * m₂) m₁ m₂ m₂ := fun hle hge ↦ by
    let c₀' := 6 * m₂ - 6 * m₁; let c₁' := 4 - 12 * m₂; let c₂' := 6 * m₁ + 6 * m₂ - 3
    have hc₀ : 0 ≤ c₀' := by dsimp only [c₀']; linarith
    have hc₁ : 0 ≤ c₁' := by dsimp only [c₁']; linarith
    have hc₂ : 0 ≤ c₂' := by dsimp only [c₂']; linarith
    have hid : v4tDiff (1 - m₁ - 2 * m₂) m₁ m₂ m₂ =
        (1 / 48 : ℝ) * c₁' ^ 2 * c₂' ^ 4 + (31 / 576 : ℝ) * c₁' ^ 3 * c₂' ^ 3 +
        (103 / 2304 : ℝ) * c₁' ^ 4 * c₂' ^ 2 + (1 / 64 : ℝ) * c₁' ^ 5 * c₂' +
        (3 / 1024 : ℝ) * c₁' ^ 6 + (1 / 24 : ℝ) * c₀' * c₁' * c₂' ^ 4 +
        (17 / 96 : ℝ) * c₀' * c₁' ^ 2 * c₂' ^ 3 + (61 / 288 : ℝ) * c₀' * c₁' ^ 3 * c₂' ^ 2 +
        (217 / 2304 : ℝ) * c₀' * c₁' ^ 4 * c₂' + (9 / 512 : ℝ) * c₀' * c₁' ^ 5 +
        (1 / 36 : ℝ) * c₀' ^ 2 * c₂' ^ 4 + (31 / 144 : ℝ) * c₀' ^ 2 * c₁' * c₂' ^ 3 +
        (25 / 64 : ℝ) * c₀' ^ 2 * c₁' ^ 2 * c₂' ^ 2 + (527 / 2304 : ℝ) * c₀' ^ 2 * c₁' ^ 3 * c₂' +
        (415 / 9216 : ℝ) * c₀' ^ 2 * c₁' ^ 4 + (7 / 72 : ℝ) * c₀' ^ 3 * c₂' ^ 3 +
        (49 / 144 : ℝ) * c₀' ^ 3 * c₁' * c₂' ^ 2 + (37 / 128 : ℝ) * c₀' ^ 3 * c₁' ^ 2 * c₂' +
        (145 / 2304 : ℝ) * c₀' ^ 3 * c₁' ^ 3 + (17 / 144 : ℝ) * c₀' ^ 4 * c₂' ^ 2 +
        (7 / 36 : ℝ) * c₀' ^ 4 * c₁' * c₂' + (41 / 768 : ℝ) * c₀' ^ 4 * c₁' ^ 2 +
        (1 / 18 : ℝ) * c₀' ^ 5 * c₂' + (1 / 36 : ℝ) * c₀' ^ 5 * c₁' + (1 / 144 : ℝ) * c₀' ^ 6 := by
      dsimp only [v4tDiff, c₀', c₁', c₂']; ring
    rw [hid]; positivity
  have hv_sum_th : m₁ + m₂ ≤ 2 / 3 → 2 / 3 ≤ 2 * m₁ + m₂ →
      0 ≤ v4tDiff (2 / 3 - m₁ - m₂) m₁ m₂ (1 / 3) := fun hle hge ↦ by
    -- Vertices (1/6,1/3), (2/9,2/9), (1/3,1/3):
    -- m2 - m1 = c0/6 => c0 = 6*(m2 - m1); 1/3 - m2 = c1/9 => c1 = 3 - 9*m2;
    -- c2 = 1 - c0 - c1 = 6*m1 + 3*m2 - 2!
    let c₀ := 6 * m₂ - 6 * m₁; let c₁ := 3 - 9 * m₂; let c₂ := 6 * m₁ + 3 * m₂ - 2
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff (2 / 3 - m₁ - m₂) m₁ m₂ (1 / 3) =
        (1 / 27 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (28 / 243 : ℝ) * c₁ ^ 3 * c₂ ^ 3 +
        (86 / 729 : ℝ) * c₁ ^ 4 * c₂ ^ 2 + (100 / 2187 : ℝ) * c₁ ^ 5 * c₂ +
        (13 / 2187 : ℝ) * c₁ ^ 6 + (1 / 18 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (8 / 27 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (107 / 243 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (56 / 243 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (167 / 4374 : ℝ) * c₀ * c₁ ^ 5 +
        (1 / 36 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + (5 / 18 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (23 / 36 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (112 / 243 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (137 / 1458 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (7 / 72 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (47 / 108 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (305 / 648 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (13 / 108 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (17 / 144 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (1 / 4 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (115 / 1296 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (1 / 18 : ℝ) * c₀ ^ 5 * c₂ + (1 / 27 : ℝ) * c₀ ^ 5 * c₁ + (1 / 144 : ℝ) * c₀ ^ 6 := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  exact ⟨hv_m1_sum, hv_sum_m2, hv_sum_th⟩

private lemma v4tDiff_sorted_nonneg {m₀ m₁ m₂ m₃ : ℝ} (hm₀ : 0 ≤ m₀) (hm₀₁ : m₀ ≤ m₁)
    (hm₁₂ : m₁ ≤ m₂) (hm₂₃ : m₂ ≤ m₃) (hm₃_th : m₃ ≤ 1 / 3)
    (hsum : m₀ + m₁ + m₂ + m₃ < 1) : 0 ≤ v4tDiff m₀ m₁ m₂ m₃ := by
  let S := 1 - m₁ - m₂
  let B₀ := v4tDiff 0 m₁ m₂ 0
  let B₁ := v4tDiff 1 m₁ m₂ 0 - B₀
  let B₂ := v4tDiff 1 m₁ m₂ 1 - B₀ - 2 * B₁
  have hbil : ∀ x y, v4tDiff x m₁ m₂ y = B₀ + B₁ * (x + y) + B₂ * (x * y) := fun x y ↦ by
    dsimp only [B₀, B₁, B₂, v4tDiff]; ring
  have hv_0_m2 : 0 ≤ v4tDiff 0 m₁ m₂ m₂ := by
    let c₀ := 1 - 3 * m₂; let c₁ := 3 * (m₂ - m₁); let c₂ := 3 * m₁
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff 0 m₁ m₂ m₂ =
        (1 / 9 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (5 / 9 : ℝ) * c₁ ^ 3 * c₂ ^ 3 + c₁ ^ 4 * c₂ ^ 2 +
        (7 / 9 : ℝ) * c₁ ^ 5 * c₂ + (2 / 9 : ℝ) * c₁ ^ 6 + (1 / 3 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (19 / 9 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (40 / 9 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (35 / 9 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (11 / 9 : ℝ) * c₀ * c₁ ^ 5 +
        (1 / 3 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + 3 * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (23 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (23 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (8 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (13 / 9 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (52 / 9 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (65 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (26 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (13 / 9 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        3 * c₀ ^ 4 * c₁ * c₂ + (14 / 9 : ℝ) * c₀ ^ 4 * c₁ ^ 2 + (1 / 3 : ℝ) * c₀ ^ 5 * c₂ +
        (1 / 3 : ℝ) * c₀ ^ 5 * c₁ := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  have hv_0_th : 0 ≤ v4tDiff 0 m₁ m₂ (1 / 3) := by
    let c₀ := 1 - 3 * m₂; let c₁ := 3 * (m₂ - m₁); let c₂ := 3 * m₁
    have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
    have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
    have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
    have hid : v4tDiff 0 m₁ m₂ (1 / 3) =
        (1 / 9 : ℝ) * c₁ ^ 2 * c₂ ^ 4 + (5 / 9 : ℝ) * c₁ ^ 3 * c₂ ^ 3 + c₁ ^ 4 * c₂ ^ 2 +
        (7 / 9 : ℝ) * c₁ ^ 5 * c₂ + (2 / 9 : ℝ) * c₁ ^ 6 + (1 / 3 : ℝ) * c₀ * c₁ * c₂ ^ 4 +
        (20 / 9 : ℝ) * c₀ * c₁ ^ 2 * c₂ ^ 3 + (44 / 9 : ℝ) * c₀ * c₁ ^ 3 * c₂ ^ 2 +
        (40 / 9 : ℝ) * c₀ * c₁ ^ 4 * c₂ + (13 / 9 : ℝ) * c₀ * c₁ ^ 5 +
        (1 / 3 : ℝ) * c₀ ^ 2 * c₂ ^ 4 + (10 / 3 : ℝ) * c₀ ^ 2 * c₁ * c₂ ^ 3 +
        (85 / 9 : ℝ) * c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 2 + (31 / 3 : ℝ) * c₀ ^ 2 * c₁ ^ 3 * c₂ +
        (35 / 9 : ℝ) * c₀ ^ 2 * c₁ ^ 4 + (16 / 9 : ℝ) * c₀ ^ 3 * c₂ ^ 3 +
        (76 / 9 : ℝ) * c₀ ^ 3 * c₁ * c₂ ^ 2 + (110 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 2 * c₂ +
        (50 / 9 : ℝ) * c₀ ^ 3 * c₁ ^ 3 + (26 / 9 : ℝ) * c₀ ^ 4 * c₂ ^ 2 +
        (22 / 3 : ℝ) * c₀ ^ 4 * c₁ * c₂ + (40 / 9 : ℝ) * c₀ ^ 4 * c₁ ^ 2 +
        (16 / 9 : ℝ) * c₀ ^ 5 * c₂ + (17 / 9 : ℝ) * c₀ ^ 5 * c₁ + (1 / 3 : ℝ) * c₀ ^ 6 := by
      dsimp only [v4tDiff, c₀, c₁, c₂]; ring
    rw [hid]; positivity
  rcases v4tDiff_sum_faces_nonneg m₁ m₂ hm₁₂ (hm₂₃.trans hm₃_th) with
    ⟨hv_m1_sum, hv_sum_m2, hv_sum_th⟩
  rw [hbil m₀ m₃]
  refine symm_bilinear_nonneg_of_box_faces (S := S) hm₀ hm₀₁ hm₂₃ hm₃_th
    (hm₀₁.trans (hm₁₂.trans hm₂₃)) (by dsimp only [S]; linarith) ?_ ?_ ?_ ?_ ?_
  · intro y' hy₀ hy₁ _ _
    have := affine_nonneg_of_endpoints (c₀ := B₀) (c₁ := B₁) hy₀ hy₁
      (by rw [hbil 0 m₂] at hv_0_m2; linarith)
      (by rw [hbil 0 (1 / 3)] at hv_0_th; linarith)
    linarith
  · intro y' hy₀ hy₁ _ hsum'
    have h2m12 : 2 * m₁ + 2 * m₂ ≤ 1 := by dsimp only [S] at hsum'; linarith
    rcases min_cases (1 / 3 : ℝ) (S - m₁) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * m₁) (c₁ := B₁ + B₂ * m₁) hy₀ hy₁
        (by have h := v4tDiff_m1_m2_nonneg (hm₀.trans hm₀₁) hm₁₂ (hm₂₃.trans hm₃_th) h2m12
            rw [hbil m₁ m₂] at h; linarith)
        (by have h := v4tDiff_m1_th_nonneg (hm₀.trans hm₀₁) hm₁₂ (hm₂₃.trans hm₃_th)
              (by dsimp only [S] at hle; linarith)
            rw [hbil m₁ (1 / 3)] at h; linarith)
      linarith
    · have hy_le : y' ≤ 1 - 2 * m₁ - m₂ := by dsimp only [S] at hsum'; linarith
      have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * m₁) (c₁ := B₁ + B₂ * m₁) hy₀ hy_le
        (by have h := v4tDiff_m1_m2_nonneg (hm₀.trans hm₀₁) hm₁₂ (hm₂₃.trans hm₃_th) h2m12
            rw [hbil m₁ m₂] at h; linarith)
        (by have h := hv_m1_sum (by dsimp only [S] at hle; linarith) h2m12
            rw [hbil m₁ (1 - 2 * m₁ - m₂)] at h; linarith)
      linarith
  · intro t _ ht_le hy₀ _ h2t
    have ht_eq1 : m₁ = m₂ := le_antisymm hm₁₂ (hy₀.trans ht_le)
    have ht_eq2 : t = m₂ := le_antisymm (ht_le.trans hm₁₂) hy₀
    subst ht_eq1 ht_eq2
    have h := v4tDiff_m1_m2_nonneg (hm₀.trans hm₀₁) le_rfl (hm₂₃.trans hm₃_th)
      (by dsimp only [S] at h2t; linarith)
    rw [hbil t t] at h; linarith
  · intro x' hx₀ hx₁ _ hsum'
    have hm122 : m₁ + 2 * m₂ ≤ 1 := by dsimp only [S] at hsum'; linarith
    rcases min_cases m₁ (S - m₂) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * m₂) (c₁ := B₁ + B₂ * m₂) hx₀ hx₁
        (by rw [hbil 0 m₂] at hv_0_m2; linarith)
        (by have h := v4tDiff_m1_m2_nonneg (hm₀.trans hm₀₁) hm₁₂ (hm₂₃.trans hm₃_th)
              (by dsimp only [S] at hle; linarith)
            rw [hbil m₁ m₂] at h; linarith)
      linarith
    · have hx_le : x' ≤ 1 - m₁ - 2 * m₂ := by dsimp only [S] at hsum'; linarith
      have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * m₂) (c₁ := B₁ + B₂ * m₂) hx₀ hx_le
        (by rw [hbil 0 m₂] at hv_0_m2; linarith)
        (by have h := hv_sum_m2 hm122 (by dsimp only [S] at hle; linarith)
            rw [hbil (1 - m₁ - 2 * m₂) m₂] at h; linarith)
      linarith
  · intro x' hx₀ hx₁ _ hsum'
    have hm12_23 : m₁ + m₂ ≤ 2 / 3 := by dsimp only [S] at hsum'; linarith
    rcases min_cases m₁ (S - 1 / 3) with ⟨_, hle⟩ | ⟨_, hle⟩
    · have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * (1 / 3)) (c₁ := B₁ + B₂ * (1 / 3))
        hx₀ hx₁ (by rw [hbil 0 (1 / 3)] at hv_0_th; linarith)
        (by have h := v4tDiff_m1_th_nonneg (hm₀.trans hm₀₁) hm₁₂ (hm₂₃.trans hm₃_th)
              (by dsimp only [S] at hle; linarith)
            rw [hbil m₁ (1 / 3)] at h; linarith)
      linarith
    · have hx_le : x' ≤ 2 / 3 - m₁ - m₂ := by dsimp only [S] at hsum'; linarith
      have := affine_nonneg_of_endpoints (c₀ := B₀ + B₁ * (1 / 3)) (c₁ := B₁ + B₂ * (1 / 3))
        hx₀ hx_le (by rw [hbil 0 (1 / 3)] at hv_0_th; linarith)
        (by have h := hv_sum_th hm12_23 (by dsimp only [S] at hle; linarith)
            rw [hbil (2 / 3 - m₁ - m₂) (1 / 3)] at h; linarith)
      linarith

/-- Uniform `1 / 3`-weight bound on `C = {S : Finset (Fin 4) | #S ≤ 2}`:
at `w = ![1 / 3, 1 / 3, 1 / 3, 1 / 3]`, if `0 ≤ μ i ≤ 1 / 3` for all `i` and `∑ i, μ i < 1`,
then `samuelsQSubset μ T ≤ clutterProb C μ w` for some proper subset `T` (`#T < 4`). -/
theorem vert4_third_bound {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ_th : ∀ i, μ i ≤ 1 / 3)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ
          ![1 / 3, 1 / 3, 1 / 3, 1 / 3] := by
  classical
  let σ : Equiv.Perm (Fin 4) := Tuple.sort μ
  let m : Fin 4 → ℝ := μ ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort μ
  have hm0 : 0 ≤ m 0 := hμ0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hm23 : m 2 ≤ m 3 := hm_mono (by decide)
  have hm3_th : m 3 ≤ 1 / 3 := hμ_th (σ 3)
  have hmsum : m 0 + m 1 + m 2 + m 3 < 1 := by
    have hs : ∑ i, m i = ∑ i, μ i := Equiv.sum_comp σ μ
    rw [Fin.sum_univ_four] at hs; linarith
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2
  have hC_perm : C.map (Equiv.finsetCongr σ.symm).toEmbedding = C := by
    ext S; simp only [C, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hS ↦ ⟨Equiv.finsetCongr σ S, ?_, by ext x; simp [Equiv.finsetCongr]⟩⟩
    · rintro ⟨R, hR, rfl⟩; have hc : #(Equiv.finsetCongr σ.symm R) = #R := card_map _; omega
    · have hc : #(Equiv.finsetCongr σ S) = #S := card_map _; omega
  have hw_perm : (fun _ : Fin 4 ↦ (1 / 3 : ℝ)) = ![1 / 3, 1 / 3, 1 / 3, 1 / 3] := by
    ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rfl
  have hcl_eq : clutterProb C m ![1 / 3, 1 / 3, 1 / 3, 1 / 3] =
      clutterProb C μ ![1 / 3, 1 / 3, 1 / 3, 1 / 3] := by
    rw [← hw_perm]
    have h := clutterProb_comp_perm C μ (fun _ ↦ (1 / 3 : ℝ)) σ
    change clutterProb C m (fun _ ↦ 1 / 3) = _
    rwa [hC_perm] at h
  refine ⟨({1, 2} : Finset (Fin 4)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
  rw [← samuelsQSubset_comp_perm μ σ {1, 2}, ← hcl_eq, clutterProb_c411_eq]
  have hQ12 : samuelsQSubset m {1, 2} =
      ((1 - m 1 - m 2 - m 0) * (1 - m 1 - m 2 - m 3)) / (1 - m 1 - m 2) ^ 2 := by
    rw [samuelsQSubset_def]
    have hc_s : univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} := by decide
    have hd : 1 - m 1 - m 2 ≠ 0 := by linarith
    rw [hc_s, prod_pair (by decide), sum_pair (by decide)]
    have hsub : 1 - (m 1 + m 2) = 1 - m 1 - m 2 := by ring
    rw [hsub]; field_simp
  rw [hQ12, div_le_iff₀ (pow_pos (by linarith : 0 < 1 - m 1 - m 2) 2)]
  have hw0 : (![1 / 3, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) 0 = 1 / 3 := rfl
  have hw1 : (![1 / 3, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) 1 = 1 / 3 := rfl
  have hw2 : (![1 / 3, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) 2 = 1 / 3 := rfl
  have hw3 : (![1 / 3, 1 / 3, 1 / 3, 1 / 3] : Fin 4 → ℝ) 3 = 1 / 3 := rfl
  rw [hw0, hw1, hw2, hw3]
  have hnn := v4tDiff_sorted_nonneg hm0 hm01 hm12 hm23 hm3_th hmsum
  unfold v4tDiff at hnn
  have hid : (1 - m 0 / (1 / 3) * (m 1 / (1 / 3)) * (m 2 / (1 / 3)) * (m 3 / (1 / 3)) -
      (1 - m 0 / (1 / 3)) * (m 1 / (1 / 3)) * (m 2 / (1 / 3)) * (m 3 / (1 / 3)) -
      (1 - m 1 / (1 / 3)) * (m 0 / (1 / 3)) * (m 2 / (1 / 3)) * (m 3 / (1 / 3)) -
      (1 - m 2 / (1 / 3)) * (m 0 / (1 / 3)) * (m 1 / (1 / 3)) * (m 3 / (1 / 3)) -
      (1 - m 3 / (1 / 3)) * (m 0 / (1 / 3)) * (m 1 / (1 / 3)) * (m 2 / (1 / 3))) *
      (1 - m 1 - m 2) ^ 2 =
      (1 - 81 * m 0 * m 1 * m 2 * m 3 - 27 * (1 - 3 * m 0) * m 1 * m 2 * m 3 -
        27 * (1 - 3 * m 1) * m 0 * m 2 * m 3 - 27 * (1 - 3 * m 2) * m 0 * m 1 * m 3 -
        27 * (1 - 3 * m 3) * m 0 * m 1 * m 2) * (1 - m 1 - m 2) ^ 2 := by ring
  linarith

private lemma fin3_eq_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  revert j; decide

/-- Dimension-reduction helper on `{S : Finset (Fin 4) | #S ≤ 2}` when coordinate `r` is tight
(`w r = μ r > 0`). -/
private lemma c411_coord_tight_reduce {μ w : Fin 4 → ℝ} (r : Fin 4) (hμ0 : ∀ i, 0 ≤ μ i)
    (hsum : ∑ i, μ i < 1) (hr_pos : 0 < μ r) (hwr : w r = μ r)
    (h3 : ∃ T' : Finset (Fin 3), #T' < 3 ∧
      samuelsQSubset (fun j ↦ μ (r.succAbove j) / (1 - μ r)) T' ≤
        clutterProb (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1)
          (fun j ↦ μ (r.succAbove j) / (1 - μ r))
          (fun j ↦ w (r.succAbove j) / (1 - μ r))) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ w := by
  rcases h3 with ⟨T', hT', hle'⟩
  let μ' : Fin 3 → ℝ := fun j ↦ μ (r.succAbove j) / (1 - μ r)
  let w' : Fin 3 → ℝ := fun j ↦ w (r.succAbove j) / (1 - μ r)
  have h1r_pos : 0 < 1 - μ r := by
    have := Fin.sum_univ_four μ
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;> linarith [hμ0 0, hμ0 1, hμ0 2, hμ0 3]
  have h1r_ne : 1 - μ r ≠ 0 := h1r_pos.ne'
  have hr_ne : μ r ≠ 0 := hr_pos.ne'
  let T : Finset (Fin 4) := insert r (T'.map r.succAboveEmb)
  have hr_not : r ∉ T'.map r.succAboveEmb := by
    simp only [mem_map, Fin.succAboveEmb_apply]
    rintro ⟨j, _, hj⟩; exact Fin.succAbove_ne r j hj
  have hT_card : #T < 4 := by
    rw [card_insert_of_notMem hr_not, card_map]; omega
  have hQ_eq : samuelsQSubset μ T = samuelsQSubset μ' T' := by
    rw [samuelsQSubset_def, samuelsQSubset_def]
    have hsum_T : ∑ k ∈ T, μ k = μ r + ∑ j ∈ T', μ (r.succAbove j) := by
      rw [sum_insert hr_not, sum_map]; rfl
    have hsum_μ' : 1 - ∑ j ∈ T', μ' j = (1 - ∑ k ∈ T, μ k) / (1 - μ r) := by
      rw [hsum_T]; dsimp only [μ']; rw [← sum_div]; field_simp; ring
    have hcompl : univ \ T = (univ \ T').map r.succAboveEmb := by
      ext k; simp only [T, mem_sdiff, mem_univ, true_and, mem_insert, mem_map,
        Fin.succAboveEmb_apply, not_or, not_exists, not_and]
      constructor
      · rintro ⟨hkr, hall⟩
        rcases Fin.exists_succAbove_eq hkr with ⟨j, rfl⟩
        exact ⟨j, fun hj ↦ hall j hj rfl, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Fin.succAbove_ne r j, fun i hi hEq ↦ hj (r.succAbove_right_injective hEq ▸ hi)⟩
    rw [hcompl, prod_map, hsum_μ']
    refine prod_congr rfl fun j _ ↦ ?_
    dsimp only [μ']
    rw [Fin.succAboveEmb_apply, div_div_div_cancel_right₀ h1r_ne]
  have hcl_eq : clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ w =
      clutterProb (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) μ' w' := by
    rw [clutterProb_c411_eq, clutterProb_eq_sum_univ_ite, sum_finset_fin3]
    have hm : (∅ : Finset (Fin 3)) ∈ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({0} : Finset (Fin 3)) ∈ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({1} : Finset (Fin 3)) ∈ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({2} : Finset (Fin 3)) ∈ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({0, 1} : Finset (Fin 3)) ∉ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({0, 2} : Finset (Fin 3)) ∉ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({1, 2} : Finset (Fin 3)) ∉ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) ∧
        ({0, 1, 2} : Finset (Fin 3)) ∉ (univ.filter fun S : Finset (Fin 3) ↦ #S ≤ 1) := by
      simp only [mem_filter, mem_univ, true_and]; decide
    have hc0 : univ \ (∅ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hc1 : univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    have hc2 : univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
    have hc3 : univ \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2, ↓reduceIte, hc0, hc1, hc2, hc3]
    repeat rw [prod_insert (by decide)]
    simp only [prod_empty, prod_singleton]
    have hdiv : ∀ j, μ' j / w' j = μ (r.succAbove j) / w (r.succAbove j) := fun j ↦
      div_div_div_cancel_right₀ h1r_ne _ _
    simp only [hdiv]
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
    · rw [show (0 : Fin 4).succAbove 0 = 1 from rfl,
          show (0 : Fin 4).succAbove 1 = 2 from rfl,
          show (0 : Fin 4).succAbove 2 = 3 from rfl, hwr, div_self hr_ne]; ring
    · rw [show (1 : Fin 4).succAbove 0 = 0 from rfl,
          show (1 : Fin 4).succAbove 1 = 2 from rfl,
          show (1 : Fin 4).succAbove 2 = 3 from rfl, hwr, div_self hr_ne]; ring
    · rw [show (2 : Fin 4).succAbove 0 = 0 from rfl,
          show (2 : Fin 4).succAbove 1 = 1 from rfl,
          show (2 : Fin 4).succAbove 2 = 3 from rfl, hwr, div_self hr_ne]; ring
    · rw [show (3 : Fin 4).succAbove 0 = 0 from rfl,
          show (3 : Fin 4).succAbove 1 = 1 from rfl,
          show (3 : Fin 4).succAbove 2 = 2 from rfl, hwr, div_self hr_ne]; ring
  exact ⟨T, hT_card, by rwa [hQ_eq, hcl_eq]⟩

private lemma c411_left_coord {μ : Fin 4 → ℝ} (r : Fin 4) (hr0 : r ≠ 0)
    (hμ0 : ∀ i, 0 ≤ μ i) (hge : 1 / 3 ≤ μ r) (hlt : μ r < 1 / 2)
    (hμ0_le : μ 0 ≤ 1 - 2 * μ r) (hle : ∀ j, j ≠ 0 → μ j ≤ μ r) (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ
          ![1 - 2 * μ r, μ r, μ r, μ r] := by
  have hr_pos : 0 < μ r := by linarith
  have h1r_pos : 0 < 1 - μ r := by linarith
  let s' := (1 - 2 * μ r) / (1 - μ r)
  have hs'_pos : 0 < s' := div_pos (by linarith) h1r_pos
  have hs'_half : s' ≤ 1 / 2 := by
    rw [div_le_iff₀ h1r_pos]; linarith
  have h1s' : 1 - s' = μ r / (1 - μ r) := by dsimp only [s']; field_simp; ring
  have hw_eq : (fun j : Fin 3 ↦ (![1 - 2 * μ r, μ r, μ r, μ r] : Fin 4 → ℝ) (r.succAbove j) /
      (1 - μ r)) = ![s', 1 - s', 1 - s'] := by
    ext j; rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
      [contradiction; skip; skip; skip] <;>
      rcases fin3_eq_cases j with rfl | rfl | rfl <;>
      (try rw [show (1 : Fin 4).succAbove 0 = 0 from rfl];
       try rw [show (1 : Fin 4).succAbove 1 = 2 from rfl];
       try rw [show (1 : Fin 4).succAbove 2 = 3 from rfl];
       try rw [show (2 : Fin 4).succAbove 0 = 0 from rfl];
       try rw [show (2 : Fin 4).succAbove 1 = 1 from rfl];
       try rw [show (2 : Fin 4).succAbove 2 = 3 from rfl];
       try rw [show (3 : Fin 4).succAbove 0 = 0 from rfl];
       try rw [show (3 : Fin 4).succAbove 1 = 1 from rfl];
       try rw [show (3 : Fin 4).succAbove 2 = 2 from rfl];
       simp [s', h1s'])
  have hsum' : ∑ j : Fin 3, μ (r.succAbove j) / (1 - μ r) < 1 := by
    rw [← sum_div, div_lt_one h1r_pos, Fin.sum_univ_three]
    have := Fin.sum_univ_four μ
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
    · contradiction
    · rw [show (1 : Fin 4).succAbove 0 = 0 from rfl,
          show (1 : Fin 4).succAbove 1 = 2 from rfl,
          show (1 : Fin 4).succAbove 2 = 3 from rfl]; linarith
    · rw [show (2 : Fin 4).succAbove 0 = 0 from rfl,
          show (2 : Fin 4).succAbove 1 = 1 from rfl,
          show (2 : Fin 4).succAbove 2 = 3 from rfl]; linarith
    · rw [show (3 : Fin 4).succAbove 0 = 0 from rfl,
          show (3 : Fin 4).succAbove 1 = 1 from rfl,
          show (3 : Fin 4).succAbove 2 = 2 from rfl]; linarith
  refine c411_coord_tight_reduce r hμ0 hsum hr_pos
    (by rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;> [contradiction; rfl; rfl; rfl]) ?_
  rw [hw_eq]
  refine c31_line_bound hs'_pos hs'_half (fun j ↦ div_nonneg (hμ0 _) h1r_pos.le) ⟨?_, ?_, ?_⟩ hsum'
  · have h0 : r.succAbove 0 = 0 := by
      rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;> [contradiction; rfl; rfl; rfl]
    rw [h0]; exact div_le_div_of_nonneg_right hμ0_le h1r_pos.le
  · rw [h1s']; refine div_le_div_of_nonneg_right (hle _ ?_) h1r_pos.le
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;> [contradiction; decide; decide; decide]
  · rw [h1s']; refine div_le_div_of_nonneg_right (hle _ ?_) h1r_pos.le
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;> [contradiction; decide; decide; decide]

/-- Symmetric triple-weight line bound on `C = {S : Finset (Fin 4) | #S ≤ 2}`:
along `w = ![1 - 2 * t, t, t, t]` (`t ∈ [1 / 3, 1 / 2)`), partial-fraction concavity reduces
`clutterProb C μ w` to `vert4_third_bound`, `c31_line_bound`, or `vert3_clutter_bound`. -/
theorem c411_line_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht_th : 1 / 3 ≤ t) (ht_half : t < 1 / 2)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ 1 - 2 * t ∧ μ 1 ≤ t ∧ μ 2 ≤ t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) μ
          ![1 - 2 * t, t, t, t] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha_nn : 0 ≤ a := hμ0 0; have hb_nn : 0 ≤ b := hμ0 1
  have hc_nn : 0 ≤ c := hμ0 2; have hd_nn : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  let C := univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2
  let M := max b (max c d)
  let t_lo := max (1 / 3 : ℝ) M
  have ht_ge_lo : t_lo ≤ t := max_le ht_th (max_le hμ_le.2.1 (max_le hμ_le.2.2.1 hμ_le.2.2.2))
  have h_left : ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤ clutterProb C μ ![1 - 2 * t_lo, t_lo, t_lo, t_lo] := by
    dsimp only [t_lo]
    rcases max_cases (1 / 3 : ℝ) M with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
    · rw [hEq]; norm_num
      refine vert4_third_bound hμ0 (fun i ↦ ?_) hsum
      rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · linarith [hμ_le.1]
      · exact (le_max_left b _).trans hle
      · exact ((le_max_left c d).trans (le_max_right b _)).trans hle
      · exact ((le_max_right c d).trans (le_max_right b _)).trans hle
    · rw [hEq]; dsimp only [M] at hle ⊢
      have hM_half : max b (max c d) < 1 / 2 :=
        (max_le hμ_le.2.1 (max_le hμ_le.2.2.1 hμ_le.2.2.2)).trans_lt ht_half
      have ha_le_M : a ≤ 1 - 2 * max b (max c d) := by
        have := max_le hμ_le.2.1 (max_le hμ_le.2.2.1 hμ_le.2.2.2); linarith [hμ_le.1]
      rcases max_cases b (max c d) with ⟨hM1, hle1⟩ | ⟨hM1, hle1⟩
      · rw [hM1] at hle hM_half ha_le_M ⊢
        refine c411_left_coord 1 (by decide) hμ0 hle.le hM_half ha_le_M (fun j hj ↦ ?_) hsum
        rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;> [contradiction; exact le_rfl;
          exact (le_max_left c d).trans hle1; exact (le_max_right c d).trans hle1]
      · rcases max_cases c d with ⟨hM2, hle2⟩ | ⟨hM2, hle2⟩
        · have hMc : max b (max c d) = c := hM1.trans hM2
          rw [hMc] at hle hM_half ha_le_M ⊢; rw [hM2] at hle1
          refine c411_left_coord 2 (by decide) hμ0 hle.le hM_half ha_le_M (fun j hj ↦ ?_) hsum
          rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
            [contradiction; exact hle1.le; exact le_rfl; exact hle2]
        · have hMd : max b (max c d) = d := hM1.trans hM2
          rw [hMd] at hle hM_half ha_le_M ⊢; rw [hM2] at hle1
          refine c411_left_coord 3 (by decide) hμ0 hle.le hM_half ha_le_M (fun j hj ↦ ?_) hsum
          rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
            [contradiction; exact hle1.le; exact hle2.le; exact le_rfl]
  by_cases ha0 : a = 0
  · rcases h_left with ⟨T, hT, hle_l⟩
    refine ⟨T, hT, hle_l.trans ?_⟩
    rw [clutterProb_c411_eq, clutterProb_c411_eq]
    have ha' : μ 0 = 0 := ha0
    have hw0_l : (![1 - 2 * t_lo, t_lo, t_lo, t_lo] : Fin 4 → ℝ) 0 = 1 - 2 * t_lo := rfl
    have hw1_l : (![1 - 2 * t_lo, t_lo, t_lo, t_lo] : Fin 4 → ℝ) 1 = t_lo := rfl
    have hw2_l : (![1 - 2 * t_lo, t_lo, t_lo, t_lo] : Fin 4 → ℝ) 2 = t_lo := rfl
    have hw3_l : (![1 - 2 * t_lo, t_lo, t_lo, t_lo] : Fin 4 → ℝ) 3 = t_lo := rfl
    have hw0_t : (![1 - 2 * t, t, t, t] : Fin 4 → ℝ) 0 = 1 - 2 * t := rfl
    have hw1_t : (![1 - 2 * t, t, t, t] : Fin 4 → ℝ) 1 = t := rfl
    have hw2_t : (![1 - 2 * t, t, t, t] : Fin 4 → ℝ) 2 = t := rfl
    have hw3_t : (![1 - 2 * t, t, t, t] : Fin 4 → ℝ) 3 = t := rfl
    rw [hw0_l, hw1_l, hw2_l, hw3_l, hw0_t, hw1_t, hw2_t, hw3_t]
    simp only [ha', zero_div, sub_zero, one_mul, zero_mul, sub_zero]
    have htlo_pos : 0 < t_lo := by have : 1 / 3 ≤ t_lo := le_max_left _ _; linarith
    have hp3 : t_lo ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ htlo_pos.le ht_ge_lo 3
    have hdiv : b * c * d / t ^ 3 ≤ b * c * d / t_lo ^ 3 :=
      div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hb_nn hc_nn) hd_nn)
        (pow_pos htlo_pos 3) hp3
    have hid1 : 1 - (μ 1 / t_lo) * (μ 2 / t_lo) * (μ 3 / t_lo) = 1 - b * c * d / t_lo ^ 3 := by
      dsimp only [b, c, d]; ring
    have hid2 : 1 - (μ 1 / t) * (μ 2 / t) * (μ 3 / t) = 1 - b * c * d / t ^ 3 := by
      dsimp only [b, c, d]; ring
    linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    let t_hi := (1 - a) / 2
    have ht_le_hi : t ≤ t_hi := by dsimp only [t_hi]; linarith [hμ_le.1]
    let e₂ := b * c + b * d + c * d; let e₃ := b * c * d
    have he26_nn : 0 ≤ e₂ - 6 * e₃ := by
      have h12b : 0 ≤ 1 - 2 * b := by linarith [hμ_le.2.1]
      have h12c : 0 ≤ 1 - 2 * c := by linarith [hμ_le.2.2.1]
      have h12d : 0 ≤ 1 - 2 * d := by linarith [hμ_le.2.2.2]
      have hid : e₂ - 6 * e₃ = b * c * (1 - 2 * d) + b * d * (1 - 2 * c) + c * d * (1 - 2 * b) := by
        dsimp only [e₂, e₃]; ring
      rw [hid]; positivity
    have h13a_nn : 0 ≤ 1 - 3 * a := by linarith [hμ_le.1, ht_th]
    let A₁ := 4 * a * (e₂ - 6 * e₃)
    let B₁ := 2 * a * (e₂ - 6 * e₃)
    let B₂ := a * (e₂ - 6 * e₃)
    let B₃ := e₃ * (1 - 3 * a)
    have hpf : ∀ x ∈ Set.Icc t_lo t_hi,
        clutterProb C μ ![1 - 2 * x, x, x, x] =
          1 - invPowTerm A₁ 0 0 (-2) 1 x - invPowTerm B₁ B₂ B₃ 1 0 x := by
      intro x hx
      have hx0 : x ≠ 0 := (by have := (le_max_left (1 / 3) M).trans hx.1; linarith : 0 < x).ne'
      have hu0 : 1 - 2 * x ≠ 0 := (by dsimp only [t_hi] at hx; linarith [hx.2] : 0 < 1 - 2 * x).ne'
      rw [clutterProb_c411_eq, invPowTerm_def, invPowTerm_def]
      have hw0 : (![1 - 2 * x, x, x, x] : Fin 4 → ℝ) 0 = 1 - 2 * x := rfl
      have hw1 : (![1 - 2 * x, x, x, x] : Fin 4 → ℝ) 1 = x := rfl
      have hw2 : (![1 - 2 * x, x, x, x] : Fin 4 → ℝ) 2 = x := rfl
      have hw3 : (![1 - 2 * x, x, x, x] : Fin 4 → ℝ) 3 = x := rfl
      rw [hw0, hw1, hw2, hw3]
      have hu_rw : -2 * x + 1 = 1 - 2 * x := by ring
      have hx_rw : 1 * x + 0 = x := by ring
      rw [hu_rw, hx_rw]; dsimp only [a, b, c, d, A₁, B₁, B₂, B₃, e₂, e₃]
      field_simp; ring
    have hd2 : ∀ x ∈ Set.Icc t_lo t_hi,
        0 ≤ invPowTerm'' A₁ 0 0 (-2) 1 x + invPowTerm'' B₁ B₂ B₃ 1 0 x := by
      intro x hx
      have hx_pos : 0 < x := by have := (le_max_left (1 / 3) M).trans hx.1; linarith
      have hu_pos : 0 < -2 * x + 1 := by dsimp only [t_hi] at hx; linarith [hx.2]
      have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
      have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
      have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
      have he₃_nn : 0 ≤ e₃ := by dsimp only [e₃]; positivity
      have hB₃_nn : 0 ≤ B₃ := by dsimp only [B₃]; positivity
      rw [invPowTerm''_def, invPowTerm''_def]
      have h1x : 0 < 1 * x + 0 := by linarith
      positivity
    have hconc := min_le_one_sub_two_invPowTerm (A₁ := A₁) (A₂ := 0) (A₃ := 0) (α₁ := -2) (β₁ := 1)
      (B₁ := B₁) (B₂ := B₂) (B₃ := B₃) (α₂ := 1) (β₂ := 0) ht_ge_lo ht_le_hi
      (fun x hx ↦ by dsimp only [t_hi] at hx; linarith [hx.2])
      (fun x hx ↦ by have := (le_max_left (1 / 3) M).trans hx.1; linarith) hd2
    dsimp only at hconc
    rw [← hpf t_lo ⟨le_rfl, ht_ge_lo.trans ht_le_hi⟩,
      ← hpf t_hi ⟨ht_ge_lo.trans ht_le_hi, le_rfl⟩,
      ← hpf t ⟨ht_ge_lo, ht_le_hi⟩] at hconc
    rcases le_total (clutterProb C μ ![1 - 2 * t_lo, t_lo, t_lo, t_lo])
        (clutterProb C μ ![1 - 2 * t_hi, t_hi, t_hi, t_hi]) with hle | hle
    · rw [min_eq_left hle] at hconc
      rcases h_left with ⟨T, hT, hle_l⟩
      exact ⟨T, hT, hle_l.trans hconc⟩
    · rw [min_eq_right hle] at hconc
      have h1a_pos : 0 < 1 - a := by linarith
      have hw_hi : (fun j : Fin 3 ↦ (![1 - 2 * t_hi, t_hi, t_hi, t_hi] : Fin 4 → ℝ)
          ((0 : Fin 4).succAbove j) / (1 - μ 0)) = ![1 / 2, 1 / 2, 1 / 2] := by
        have h1m0 : 1 - μ 0 ≠ 0 := by dsimp only [a] at h1a_pos; exact h1a_pos.ne'
        ext j; rcases fin3_eq_cases j with rfl | rfl | rfl <;>
          (dsimp only [t_hi, a]; simp; field_simp)
      have hsum' : ∑ j : Fin 3, μ ((0 : Fin 4).succAbove j) / (1 - μ 0) < 1 := by
        rw [← sum_div, div_lt_one h1a_pos, Fin.sum_univ_three]
        dsimp only [a] at hsum4; simpa [add_assoc] using (by linarith : b + c + d < 1 - a)
      have h_red : ∃ T : Finset (Fin 4), #T < 4 ∧
          samuelsQSubset μ T ≤ clutterProb C μ ![1 - 2 * t_hi, t_hi, t_hi, t_hi] := by
        refine c411_coord_tight_reduce 0 hμ0 hsum ha_pos
          (by dsimp only [t_hi, a]; simp; ring) ?_
        rw [hw_hi]
        refine vert3_clutter_bound (fun j ↦ div_nonneg (hμ0 _) h1a_pos.le) (fun j ↦ ?_) hsum'
        rw [div_le_iff₀ h1a_pos]
        have : μ ((0 : Fin 4).succAbove j) ≤ t_hi := by
          fin_cases j <;> [exact hμ_le.2.1.trans ht_le_hi;
            exact hμ_le.2.2.1.trans ht_le_hi; exact hμ_le.2.2.2.trans ht_le_hi]
        dsimp only [t_hi, a] at this; linarith
      rcases h_red with ⟨T, hT, hle_r⟩
      exact ⟨T, hT, hle_r.trans hconc⟩

private lemma curve13_cubic_le_one {x y z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (x * y + x * z + y * z - 2 * x * y * z) * (3 - x - y - z) ≤ 1 := by
  let v : Fin 3 → ℝ := ![x, y, z]
  let σ : Equiv.Perm (Fin 3) := Tuple.sort v
  let m : Fin 3 → ℝ := v ∘ σ
  have hm_mono : Monotone m := Tuple.monotone_sort v
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by fin_cases i <;> simp [v, hx0, hy0, hz0]
  have hv1 : ∀ i, v i ≤ 1 := fun i ↦ by fin_cases i <;> simp [v, hx1, hy1, hz1]
  have hm0 : 0 ≤ m 0 := hv0 (σ 0)
  have hm01 : m 0 ≤ m 1 := hm_mono (by decide)
  have hm12 : m 1 ≤ m 2 := hm_mono (by decide)
  have hm2_1 : m 2 ≤ 1 := hv1 (σ 2)
  have hs1 : m 0 + m 1 + m 2 = x + y + z := by
    have h := Equiv.sum_comp σ v
    simpa [m, v, Fin.sum_univ_three, add_assoc] using h
  have hs2 : m 0 * m 1 + m 0 * m 2 + m 1 * m 2 = x * y + x * z + y * z := by
    have hsq : ∑ i, (m i) ^ 2 = ∑ i, (v i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (v i) ^ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsq
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hsq
    nlinarith [hs1]
  have hs3 : m 0 * m 1 * m 2 = x * y * z := by
    have hp : ∏ i, m i = ∏ i, v i := Equiv.prod_comp σ v
    simpa [m, v, Fin.prod_univ_three, mul_assoc] using hp
  let c₀ := 1 - m 2; let c₁ := m 2 - m 1; let c₂ := m 1 - m 0; let c₃ := m 0
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; linarith
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; linarith
  have hc₂ : 0 ≤ c₂ := by dsimp only [c₂]; linarith
  have hc₃ : 0 ≤ c₃ := hm0
  have hone : c₀ + c₁ + c₂ + c₃ = 1 := by dsimp only [c₀, c₁, c₂, c₃]; ring
  have hid : 1 - (x * y + x * z + y * z - 2 * x * y * z) * (3 - x - y - z) =
      (c₀ * c₃ + c₁ * c₃) * (2 * c₀ - c₃) ^ 2 + (c₂ ^ 2 + c₁ * c₂) * (c₀ - c₃) ^ 2 +
        (
        c₃ ^ 4 + 3 * c₂ * c₃ ^ 3 + 2 * c₂ ^ 2 * c₃ ^ 2 + c₂ ^ 3 * c₃ + c₁ * c₃ ^ 3 +
        2 * c₁ * c₂ * c₃ ^ 2 + c₁ * c₂ ^ 2 * c₃ + c₁ ^ 2 * c₂ ^ 2 + 2 * c₁ ^ 3 * c₂ +
        c₁ ^ 4 + c₀ * c₂ ^ 2 * c₃ + c₀ * c₁ * c₃ ^ 2 + c₀ * c₁ * c₂ * c₃ +
        3 * c₀ * c₁ * c₂ ^ 2 + 2 * c₀ * c₁ ^ 2 * c₃ + 7 * c₀ * c₁ ^ 2 * c₂ +
        4 * c₀ * c₁ ^ 3 + c₀ ^ 2 * c₃ ^ 2 + 2 * c₀ ^ 2 * c₂ ^ 2 + 2 * c₀ ^ 2 * c₁ * c₃ +
        8 * c₀ ^ 2 * c₁ * c₂ + 6 * c₀ ^ 2 * c₁ ^ 2 + 4 * c₀ ^ 3 * c₂ + 4 * c₀ ^ 3 * c₁ +
        c₀ ^ 4
        ) := by
    have hsub : 3 - x - y - z = 3 - (m 0 + m 1 + m 2) := by linarith
    have h2xyz : 2 * x * y * z = 2 * (m 0 * m 1 * m 2) := by linarith [hs3]
    rw [hsub, ← hs2, h2xyz]
    calc 1 - (m 0 * m 1 + m 0 * m 2 + m 1 * m 2 - 2 * (m 0 * m 1 * m 2)) * (3 - (m 0 + m 1 + m 2))
        = (c₀ + c₁ + c₂ + c₃) ^ 4 -
            ((c₃ * (c₂ + c₃) + c₃ * (c₁ + c₂ + c₃) + (c₂ + c₃) * (c₁ + c₂ + c₃)) *
              (c₀ + c₁ + c₂ + c₃) - 2 * c₃ * (c₂ + c₃) * (c₁ + c₂ + c₃)) *
            (3 * (c₀ + c₁ + c₂ + c₃) - (c₃ + (c₂ + c₃) + (c₁ + c₂ + c₃))) := by
          rw [hone]; dsimp only [c₁, c₂, c₃]; ring
      _ = _ := by ring
  have hnn : 0 ≤ 1 - (x * y + x * z + y * z - 2 * x * y * z) * (3 - x - y - z) := by
    rw [hid]; positivity
  linarith

/-- Low-parameter bound on `C = {S : Finset (Fin 4) | #S ≤ 2 ∨ S = {0, 1, 2}}`:
along `w = ![s, s, s, 1 - 2 * s]` (`s ∈ (0, 1 / 3]`),
`samuelsQSubset μ {0, 1, 2} ≤ clutterProb C μ w`. -/
theorem curve13_lo_bound {μ : Fin 4 → ℝ} {s : ℝ} (hs0 : 0 < s) (hs_th : s ≤ 1 / 3)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ_le : μ 0 ≤ s ∧ μ 1 ≤ s ∧ μ 2 ≤ s ∧ μ 3 ≤ 1 - 2 * s)
    (hsum : ∑ i, μ i < 1) :
    samuelsQSubset μ {0, 1, 2} ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2 ∨ S = {0, 1, 2}) μ
        ![s, s, s, 1 - 2 * s] := by
  have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 < 1 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
  rw [clutterProb_c413_eq, samuelsQSubset_def]
  have hc_s : univ \ ({0, 1, 2} : Finset (Fin 4)) = {3} := by decide
  rw [hc_s, prod_singleton, sum_insert (by decide), sum_pair (by decide)]
  have hw0 : (![s, s, s, 1 - 2 * s] : Fin 4 → ℝ) 0 = s := rfl
  have hw1 : (![s, s, s, 1 - 2 * s] : Fin 4 → ℝ) 1 = s := rfl
  have hw2 : (![s, s, s, 1 - 2 * s] : Fin 4 → ℝ) 2 = s := rfl
  have hw3 : (![s, s, s, 1 - 2 * s] : Fin 4 → ℝ) 3 = 1 - 2 * s := rfl
  rw [hw0, hw1, hw2, hw3]
  let x := μ 0 / s; let y := μ 1 / s; let z := μ 2 / s
  have hx0 : 0 ≤ x := div_nonneg (hμ0 0) hs0.le
  have hy0 : 0 ≤ y := div_nonneg (hμ0 1) hs0.le
  have hz0 : 0 ≤ z := div_nonneg (hμ0 2) hs0.le
  have hx1 : x ≤ 1 := (div_le_one hs0).mpr hμ_le.1
  have hy1 : y ≤ 1 := (div_le_one hs0).mpr hμ_le.2.1
  have hz1 : z ≤ 1 := (div_le_one hs0).mpr hμ_le.2.2.1
  let Q := x * y + x * z + y * z - 2 * x * y * z
  have hQ_le1 : Q ≤ 1 := by
    have hid : 1 - Q = (1 - x) * (1 - y) * (1 - z) + x * (1 - y) * (1 - z) +
        y * (1 - x) * (1 - z) + z * (1 - x) * (1 - y) := by dsimp only [Q]; ring
    have h1x : 0 ≤ 1 - x := by linarith
    have h1y : 0 ≤ 1 - y := by linarith
    have h1z : 0 ≤ 1 - z := by linarith
    have hnn : 0 ≤ 1 - Q := by rw [hid]; positivity
    linarith
  have hcub := curve13_cubic_le_one hx0 hx1 hy0 hy1 hz0 hz1
  have hlin_s : Q * (1 - s * (x + y + z)) ≤ 1 - 2 * s := by
    have h0_end : 0 ≤ (1 - Q) + (-2 + Q * (x + y + z)) * 0 := by linarith
    have h3_end : 0 ≤ (1 - Q) + (-2 + Q * (x + y + z)) * (1 / 3) := by
      dsimp only [Q] at *; linarith
    have haff := affine_nonneg_of_endpoints hs0.le hs_th h0_end h3_end
    linarith
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have h1sum_pos : 0 < 1 - (μ 0 + (μ 1 + μ 2)) := by linarith [hμ0 3]
  have hs_xyz : s * (x + y + z) = μ 0 + (μ 1 + μ 2) := by
    dsimp only [x, y, z]; have hs_ne : s ≠ 0 := hs0.ne'; field_simp; ring
  rw [hs_xyz] at hlin_s
  have hdiv : (μ 3 / (1 - 2 * s)) * Q ≤ μ 3 / (1 - (μ 0 + (μ 1 + μ 2))) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h12s_pos h1sum_pos]
    nlinarith [hμ0 3]
  change 1 - μ 3 / (1 - (μ 0 + (μ 1 + μ 2))) ≤ 1 - (μ 3 / (1 - 2 * s)) * Q
  linarith

end ThirdAndTripleBounds

end ProbabilityTheory
