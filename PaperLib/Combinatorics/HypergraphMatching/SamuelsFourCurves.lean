/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsFourCurve5a

/-!
# Four-Variable Asymmetric Threshold Curves (`Curve7_lo` and `Curve5b`)

This module establishes the `C_{4.7}` middle-parameter inequality `curve7_lo_bound`
(`t ∈ (1 / 2, 2 / 3]`) and the `C_{4.5}` high-parameter inequality `curve5b_bound`
(`t ∈ [2 / 3, 1)`), completing all explicit curve bounds required for Samuels's conjecture in four
variables.

## Main declarations

* `ProbabilityTheory.curve7_lo_bound`: clutter lower bound along `C_{4.7}` for `t ∈ (1 / 2, 2 / 3]`.
* `ProbabilityTheory.curve5b_bound`: clutter lower bound along `C_{4.5}` for `t ∈ [2 / 3, 1)`.
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### `Curve7_lo` (`t ∈ (1 / 2, 2 / 3]` on `C_{4.7}`) -/

section Curve7Lo

private noncomputable def c7Form (t a c b d : ℝ) : ℝ :=
  let v := 2 * t - 1
  let u := 1 - t
  let S := 1 - a - c
  ((t - d) * (v * u ^ 2 - a * b * c) + d * v * (u - b) * (u - c)) * S ^ 2 -
    t * v * u ^ 2 * (S - b) * (S - d)

private lemma c7Form_quad_eq {t a c b d v₀ p₁ : ℝ} (hv₀ : v₀ = 2 * t - 1)
    (hvp : v₀ * p₁ = a) (hbd : b + d = 1 - a - c) :
    let u := 1 - t
    let S := 1 - a - c
    let α := u * ((t - S) * u + S * (u - c))
    let γ := t * (u ^ 2 - p₁ * c * S)
    let β := (2 * t - S) * (2 * u ^ 2 - p₁ * c * S) + S * (2 * u - S) * (u - c) -
      t * u ^ 2 - α - γ
    c7Form t a c b d = v₀ * (α * d ^ 2 + β * (b * d) + γ * b ^ 2) := by
  intro u S α γ β
  unfold c7Form; dsimp only [α, β, γ, u, S]
  rw [← hbd, ← hvp, ← hv₀]; ring

private lemma c7Form_at_dt {t a b c : ℝ} (ht_half : 1 / 2 < t) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hbc : b ≤ c) (hsum_u : a + b + c ≤ 1 - t) : 0 ≤ c7Form t a c b t := by
  let q := c - b; let r := (1 - t) - (a + b + c); let h := 2 * t - 1
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hh : 0 ≤ h := hh_pos.le
  have ht0 : 0 ≤ t := by linarith
  have hu_eq : 1 - t = a + 2 * b + q + r := by dsimp only [q, r]; ring
  have hone : 2 * (a + 2 * b + q + r) + h = 1 := by rw [← hu_eq]; dsimp only [h]; ring
  have hinner : 0 ≤ (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
      (1 - t) ^ 2 * (1 - a - c - b) * (1 - a - c - t) := by
    have hid : (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
        (1 - t) ^ 2 * (1 - a - c - b) * (1 - a - c - t) =
      h ^ 2 * r ^ 2 + 3 * h * r ^ 3 + 2 * r ^ 4 + q * (h ^ 2 * r + 4 * h * r ^ 2 + 3 * r ^ 3)
      + q ^ 2 * (h * r + r ^ 2) + b * (2 * h ^ 2 * r + 9 * h * r ^ 2 + 8 * r ^ 3 + q * (h ^ 2
      + 8 * h * r + 9 * r ^ 2) + q ^ 2 * (h + 2 * r)) + b ^ 2 * (h ^ 2 + 8 * h * r + 11 * r ^
      2 + q * (4 * h + 9 * r) + q ^ 2) + b ^ 3 * (2 * h + 6 * r + 3 * q) + b ^ 4 + a * (2 * h
      ^ 2 * r + 8 * h * r ^ 2 + 7 * r ^ 3 + q * (h ^ 2 + 8 * h * r + 10 * r ^ 2) + q ^ 2 * (2
      * h + 5 * r) + q ^ 3 + b * (2 * h ^ 2 + 18 * h * r + 25 * r ^ 2 + q * (10 * h + 26 * r)
      + 7 * q ^ 2) + b ^ 2 * (10 * h + 30 * r + 17 * q) + 12 * b ^ 3) + a ^ 2 * (h ^ 2 + 7 * h
      * r + 9 * r ^ 2 + q * (4 * h + 10 * r) + 3 * q ^ 2 + b * (9 * h + 24 * r + 14 * q) + 16
      * b ^ 2) + a ^ 3 * (2 * h + 5 * r + 3 * q + 7 * b) + a ^ 4 := by
      calc (1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
              (1 - t) ^ 2 * (1 - a - c - b) * (1 - a - c - t)
          = ((a + 2 * b + q + r) - b) * ((a + 2 * b + q + r) - (b + q)) *
              (2 * (a + 2 * b + q + r) + h - a - (b + q)) ^ 2 -
            (a + 2 * b + q + r) ^ 2 *
              (2 * (a + 2 * b + q + r) + h - a - (b + q) - b) *
              (2 * (a + 2 * b + q + r) + h - a - (b + q) - ((a + 2 * b + q + r) + h)) := by
            rw [hone, hu_eq]; dsimp only [q, h]; ring
        _ = _ := by ring
    rw [hid]; positivity
  have hfac : c7Form t a c b t = t * (2 * t - 1) *
      ((1 - t - b) * (1 - t - c) * (1 - a - c) ^ 2 -
        (1 - t) ^ 2 * (1 - a - c - b) * (1 - a - c - t)) := by
    unfold c7Form; ring
  rw [hfac]; exact mul_nonneg (mul_nonneg ht0 hh) hinner

private noncomputable def c7DiscP1_s0 (q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  q₁ ^ 8 * (q₂ ^ 6 * ((15 / 64 : ℝ) * w₀ ^ 6 + (85 / 32 : ℝ) * w₀ ^ 5 * v₀ + (633 / 64 : ℝ) *
  w₀ ^ 4 * v₀ ^ 2 + (267 / 16 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (865 / 64 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + (149
  / 32 : ℝ) * w₀ * v₀ ^ 5 + (23 / 64 : ℝ) * v₀ ^ 6)) + q₁ ^ 8 * (p₂ * (q₂ ^ 5 * ((29 / 16 : ℝ)
  * w₀ ^ 6 + (79 / 4 : ℝ) * w₀ ^ 5 * v₀ + (1209 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (275 / 2 : ℝ) *
  w₀ ^ 3 * v₀ ^ 3 + (2055 / 16 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + (235 / 4 : ℝ) * w₀ * v₀ ^ 5 + (163 / 16
  : ℝ) * v₀ ^ 6))) + q₁ ^ 8 * (p₂ ^ 2 * (q₂ ^ 4 * ((57 / 16 : ℝ) * w₀ ^ 6 + (167 / 4 : ℝ) * w₀
  ^ 5 * v₀ + (2691 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 322 * w₀ ^ 3 * v₀ ^ 3 + (5111 / 16 : ℝ) * w₀ ^
  2 * v₀ ^ 4 + (633 / 4 : ℝ) * w₀ * v₀ ^ 5 + (493 / 16 : ℝ) * v₀ ^ 6)))

private lemma c7DiscP1_s0_nn {q₁ p₂ q₂ v₀ w₀ : ℝ} : 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s0 q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c7DiscP1_s0; positivity

private noncomputable def c7DiscP1_s1 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  q₁ ^ 8 * (p₂ ^ 3 * (q₂ ^ 3 * ((11 / 4 : ℝ) * w₀ ^ 6 + (151 / 4 : ℝ) * w₀ ^ 5 * v₀ + (655 / 4
  : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 330 * w₀ ^ 3 * v₀ ^ 3 + (1371 / 4 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + (713 / 4
  : ℝ) * w₀ * v₀ ^ 5 + (147 / 4 : ℝ) * v₀ ^ 6))) + q₁ ^ 8 * (p₂ ^ 4 * (q₂ ^ 2 * ((3 / 4 : ℝ) *
  w₀ ^ 6 + 15 * w₀ ^ 5 * v₀ + 73 * w₀ ^ 4 * v₀ ^ 2 + (313 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 170 * w₀
  ^ 2 * v₀ ^ 4 + 92 * w₀ * v₀ ^ 5 + (79 / 4 : ℝ) * v₀ ^ 6))) + q₁ ^ 8 * (p₂ ^ 5 * (q₂ * (2 * w₀
  ^ 5 * v₀ + 12 * w₀ ^ 4 * v₀ ^ 2 + 28 * w₀ ^ 3 * v₀ ^ 3 + 32 * w₀ ^ 2 * v₀ ^ 4 + 18 * w₀ * v₀
  ^ 5 + 4 * v₀ ^ 6))) + p₁ * (q₁ ^ 7 * (q₂ ^ 6 * ((57 / 32 : ℝ) * w₀ ^ 6 + (775 / 32 : ℝ) * w₀
  ^ 5 * v₀ + (797 / 8 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (2943 / 16 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (5313 / 32 :
  ℝ) * w₀ ^ 2 * v₀ ^ 4 + (2171 / 32 : ℝ) * w₀ * v₀ ^ 5 + (137 / 16 : ℝ) * v₀ ^ 6)))

private lemma c7DiscP1_s1_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s1 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP1_s1; positivity

private noncomputable def c7DiscP1_s2 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ * (q₁ ^ 7 * (p₂ * (q₂ ^ 5 * ((219 / 16 : ℝ) * w₀ ^ 6 + (345 / 2 : ℝ) * w₀ ^ 5 * v₀ +
  (11437 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 1385 * w₀ ^ 3 * v₀ ^ 3 + (21973 / 16 : ℝ) * w₀ ^ 2 * v₀
  ^ 4 + (1337 / 2 : ℝ) * w₀ * v₀ ^ 5 + (1987 / 16 : ℝ) * v₀ ^ 6)))) + p₁ * (q₁ ^ 7 * (p₂ ^ 2 *
  (q₂ ^ 4 * ((53 / 2 : ℝ) * w₀ ^ 6 + 366 * w₀ ^ 5 * v₀ + (12743 / 8 : ℝ) * w₀ ^ 4 * v₀ ^ 2 +
  3220 * w₀ ^ 3 * v₀ ^ 3 + (13395 / 4 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + 1735 * w₀ * v₀ ^ 5 + (2823 / 8 :
  ℝ) * v₀ ^ 6)))) + p₁ * (q₁ ^ 7 * (p₂ ^ 3 * (q₂ ^ 3 * ((81 / 4 : ℝ) * w₀ ^ 6 + (1397 / 4 : ℝ)
  * w₀ ^ 5 * v₀ + 1641 * w₀ ^ 4 * v₀ ^ 2 + (6943 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (14991 / 4 : ℝ) *
  w₀ ^ 2 * v₀ ^ 4 + (8073 / 4 : ℝ) * w₀ * v₀ ^ 5 + 430 * v₀ ^ 6))))

private lemma c7DiscP1_s2_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s2 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP1_s2; positivity

private noncomputable def c7DiscP1_s3 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ * (q₁ ^ 7 * (p₂ ^ 4 * (q₂ ^ 2 * ((11 / 2 : ℝ) * w₀ ^ 6 + (327 / 2 : ℝ) * w₀ ^ 5 * v₀ +
  (1717 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (3823 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 2134 * w₀ ^ 2 * v₀ ^ 4
  + (2365 / 2 : ℝ) * w₀ * v₀ ^ 5 + (519 / 2 : ℝ) * v₀ ^ 6)))) + p₁ * (q₁ ^ 7 * (p₂ ^ 5 * (q₂ *
  (37 * w₀ ^ 5 * v₀ + 222 * w₀ ^ 4 * v₀ ^ 2 + 519 * w₀ ^ 3 * v₀ ^ 3 + 595 * w₀ ^ 2 * v₀ ^ 4 +
  336 * w₀ * v₀ ^ 5 + 75 * v₀ ^ 6)))) + p₁ * (q₁ ^ 7 * (p₂ ^ 6 * (4 * w₀ ^ 5 * v₀ + 24 * w₀ ^ 4
  * v₀ ^ 2 + 56 * w₀ ^ 3 * v₀ ^ 3 + 64 * w₀ ^ 2 * v₀ ^ 4 + 36 * w₀ * v₀ ^ 5 + 8 * v₀ ^ 6))) +
  p₁ ^ 2 * (q₁ ^ 6 * (q₂ ^ 6 * ((369 / 64 : ℝ) * w₀ ^ 6 + (721 / 8 : ℝ) * w₀ ^ 5 * v₀ + (12513
  / 32 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (11987 / 16 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (44809 / 64 : ℝ) * w₀ ^ 2
  * v₀ ^ 4 + (4757 / 16 : ℝ) * w₀ * v₀ ^ 5 + (631 / 16 : ℝ) * v₀ ^ 6)))

private lemma c7DiscP1_s3_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s3 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP1_s3; positivity

private noncomputable def c7DiscP1_s4 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 2 * (q₁ ^ 6 * (p₂ * (q₂ ^ 5 * ((709 / 16 : ℝ) * w₀ ^ 6 + (4991 / 8 : ℝ) * w₀ ^ 5 * v₀ +
  (10797 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (21463 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (86773 / 16 : ℝ) * w₀
  ^ 2 * v₀ ^ 4 + (21443 / 8 : ℝ) * w₀ * v₀ ^ 5 + (4017 / 8 : ℝ) * v₀ ^ 6)))) + p₁ ^ 2 * (q₁ ^ 6
  * (p₂ ^ 2 * (q₂ ^ 4 * ((675 / 8 : ℝ) * w₀ ^ 6 + (10555 / 8 : ℝ) * w₀ ^ 5 * v₀ + (95399 / 16 :
  ℝ) * w₀ ^ 4 * v₀ ^ 2 + (49033 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (25725 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 4
  + (53543 / 8 : ℝ) * w₀ * v₀ ^ 5 + (21755 / 16 : ℝ) * v₀ ^ 6)))) + p₁ ^ 2 * (q₁ ^ 6 * (p₂ ^ 3
  * (q₂ ^ 3 * ((255 / 4 : ℝ) * w₀ ^ 6 + (2595 / 2 : ℝ) * w₀ ^ 5 * v₀ + (25143 / 4 : ℝ) * w₀ ^ 4
  * v₀ ^ 2 + 13382 * w₀ ^ 3 * v₀ ^ 3 + (57641 / 4 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + 7703 * w₀ * v₀ ^ 5 +
  (6487 / 4 : ℝ) * v₀ ^ 6))))

private lemma c7DiscP1_s4_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s4 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP1_s4; positivity

private noncomputable def c7DiscP1_s5 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 2 * (q₁ ^ 6 * (p₂ ^ 4 * (q₂ ^ 2 * ((69 / 4 : ℝ) * w₀ ^ 6 + 662 * w₀ ^ 5 * v₀ + 3523 * w₀
  ^ 4 * v₀ ^ 2 + (15551 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 8537 * w₀ ^ 2 * v₀ ^ 4 + 4631 * w₀ * v₀ ^
  5 + 991 * v₀ ^ 6)))) + p₁ ^ 2 * (q₁ ^ 6 * (p₂ ^ 5 * (q₂ * (179 * w₀ ^ 5 * v₀ + 1045 * w₀ ^ 4
  * v₀ ^ 2 + 2370 * w₀ ^ 3 * v₀ ^ 3 + 2628 * w₀ ^ 2 * v₀ ^ 4 + 1431 * w₀ * v₀ ^ 5 + 307 * v₀ ^
  6)))) + p₁ ^ 2 * (q₁ ^ 6 * (p₂ ^ 6 * (24 * w₀ ^ 5 * v₀ + 139 * w₀ ^ 4 * v₀ ^ 2 + 312 * w₀ ^ 3
  * v₀ ^ 3 + 342 * w₀ ^ 2 * v₀ ^ 4 + 184 * w₀ * v₀ ^ 5 + 39 * v₀ ^ 6)))

private lemma c7DiscP1_s5_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP1_s5 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP1_s5; positivity

private noncomputable def c7DiscP1 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  c7DiscP1_s0 q₁ p₂ q₂ v₀ w₀ + c7DiscP1_s1 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP1_s2 p₁ q₁ p₂ q₂ v₀ w₀
  + c7DiscP1_s3 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP1_s4 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP1_s5 p₁ q₁ p₂ q₂ v₀
  w₀

private lemma c7DiscP1_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁)
    (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂)
    (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) :
    0 ≤ c7DiscP1 p₁ q₁ p₂ q₂ v₀ w₀ := by
  unfold c7DiscP1
  have h0 := c7DiscP1_s0_nn hq₁ hp₂ hq₂ hv₀ hw₀
  have h1 := c7DiscP1_s1_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h2 := c7DiscP1_s2_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h3 := c7DiscP1_s3_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h4 := c7DiscP1_s4_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h5 := c7DiscP1_s5_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  linarith


private noncomputable def c7DiscP2_s0 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 3 * (q₁ ^ 5 * (q₂ ^ 6 * ((165 / 16 : ℝ) * w₀ ^ 6 + (2905 / 16 : ℝ) * w₀ ^ 5 * v₀ +
  (13095 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (25781 / 16 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (6207 / 4 : ℝ) * w₀
  ^ 2 * v₀ ^ 4 + (5507 / 8 : ℝ) * w₀ * v₀ ^ 5 + (399 / 4 : ℝ) * v₀ ^ 6))) + p₁ ^ 3 * (q₁ ^ 5 *
  (p₂ * (q₂ ^ 5 * ((1279 / 16 : ℝ) * w₀ ^ 6 + (9843 / 8 : ℝ) * w₀ ^ 5 * v₀ + (43799 / 8 : ℝ) *
  w₀ ^ 4 * v₀ ^ 2 + (44225 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (181303 / 16 : ℝ) * w₀ ^ 2 * v₀ ^ 4 +
  (45547 / 8 : ℝ) * w₀ * v₀ ^ 5 + (4361 / 4 : ℝ) * v₀ ^ 6)))) + p₁ ^ 3 * (q₁ ^ 5 * (p₂ ^ 2 *
  (q₂ ^ 4 * ((597 / 4 : ℝ) * w₀ ^ 6 + (20611 / 8 : ℝ) * w₀ ^ 5 * v₀ + (47529 / 4 : ℝ) * w₀ ^ 4
  * v₀ ^ 2 + (98195 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 25771 * w₀ ^ 2 * v₀ ^ 4 + (107247 / 8 : ℝ) *
  w₀ * v₀ ^ 5 + 2724 * v₀ ^ 6))))

private lemma c7DiscP2_s0_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s0 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s0; positivity

private noncomputable def c7DiscP2_s1 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 3 * (q₁ ^ 5 * (p₂ ^ 3 * (q₂ ^ 3 * ((445 / 4 : ℝ) * w₀ ^ 6 + 2574 * w₀ ^ 5 * v₀ + (25201
  / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (53265 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (113179 / 4 : ℝ) * w₀ ^ 2 *
  v₀ ^ 4 + (29747 / 2 : ℝ) * w₀ * v₀ ^ 5 + 3071 * v₀ ^ 6)))) + p₁ ^ 3 * (q₁ ^ 5 * (p₂ ^ 4 * (q₂
  ^ 2 * (30 * w₀ ^ 6 + (2767 / 2 : ℝ) * w₀ ^ 5 * v₀ + (14637 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 +
  (31637 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 16898 * w₀ ^ 2 * v₀ ^ 4 + (17743 / 2 : ℝ) * w₀ * v₀ ^ 5 +
  (3653 / 2 : ℝ) * v₀ ^ 6)))) + p₁ ^ 3 * (q₁ ^ 5 * (p₂ ^ 5 * (q₂ * (410 * w₀ ^ 5 * v₀ + 2322 *
  w₀ ^ 4 * v₀ ^ 2 + 5088 * w₀ ^ 3 * v₀ ^ 3 + 5425 * w₀ ^ 2 * v₀ ^ 4 + 2823 * w₀ * v₀ ^ 5 + 574
  * v₀ ^ 6)))) + p₁ ^ 3 * (q₁ ^ 5 * (p₂ ^ 6 * (60 * w₀ ^ 5 * v₀ + 336 * w₀ ^ 4 * v₀ ^ 2 + 726 *
  w₀ ^ 3 * v₀ ^ 3 + 762 * w₀ ^ 2 * v₀ ^ 4 + 390 * w₀ * v₀ ^ 5 + 78 * v₀ ^ 6)))

private lemma c7DiscP2_s1_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s1 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s1; positivity

private noncomputable def c7DiscP2_s2 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 4 * (q₁ ^ 4 * (q₂ ^ 6 * ((705 / 64 : ℝ) * w₀ ^ 6 + (6965 / 32 : ℝ) * w₀ ^ 5 * v₀ +
  (65281 / 64 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (16639 / 8 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (16811 / 8 : ℝ) * w₀
  ^ 2 * v₀ ^ 4 + (4043 / 4 : ℝ) * w₀ * v₀ ^ 5 + (349 / 2 : ℝ) * v₀ ^ 6))) + p₁ ^ 4 * (q₁ ^ 4 *
  (p₂ * (q₂ ^ 5 * ((1395 / 16 : ℝ) * w₀ ^ 6 + (5795 / 4 : ℝ) * w₀ ^ 5 * v₀ + (105721 / 16 : ℝ)
  * w₀ ^ 4 * v₀ ^ 2 + (54375 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 14260 * w₀ ^ 2 * v₀ ^ 4 + (29699 / 4
  : ℝ) * w₀ * v₀ ^ 5 + 1509 * v₀ ^ 6)))) + p₁ ^ 4 * (q₁ ^ 4 * (p₂ ^ 2 * (q₂ ^ 4 * ((635 / 4 :
  ℝ) * w₀ ^ 6 + (11915 / 4 : ℝ) * w₀ ^ 5 * v₀ + (222953 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (115607 /
  4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (487333 / 16 : ℝ) * w₀ ^ 2 * v₀ ^ 4 + (63955 / 4 : ℝ) * w₀ * v₀ ^
  5 + 3315 * v₀ ^ 6))))

private lemma c7DiscP2_s2_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s2 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s2; positivity

private noncomputable def c7DiscP2_s3 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 4 * (q₁ ^ 4 * (p₂ ^ 3 * (q₂ ^ 3 * ((465 / 4 : ℝ) * w₀ ^ 6 + (11955 / 4 : ℝ) * w₀ ^ 5 *
  v₀ + (58661 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (61327 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 32098 * w₀ ^ 2 *
  v₀ ^ 4 + (33219 / 2 : ℝ) * w₀ * v₀ ^ 5 + 3382 * v₀ ^ 6)))) + p₁ ^ 4 * (q₁ ^ 4 * (p₂ ^ 4 * (q₂
  ^ 2 * ((125 / 4 : ℝ) * w₀ ^ 6 + 1660 * w₀ ^ 5 * v₀ + 8667 * w₀ ^ 4 * v₀ ^ 2 + 18275 * w₀ ^ 3
  * v₀ ^ 3 + 18918 * w₀ ^ 2 * v₀ ^ 4 + 9560 * w₀ * v₀ ^ 5 + 1879 * v₀ ^ 6)))) + p₁ ^ 4 * (q₁ ^
  4 * (p₂ ^ 5 * (q₂ * (520 * w₀ ^ 5 * v₀ + 2858 * w₀ ^ 4 * v₀ ^ 2 + 6042 * w₀ ^ 3 * v₀ ^ 3 +
  6166 * w₀ ^ 2 * v₀ ^ 4 + 3036 * w₀ * v₀ ^ 5 + 574 * v₀ ^ 6)))) + p₁ ^ 4 * (q₁ ^ 4 * (p₂ ^ 6 *
  (80 * w₀ ^ 5 * v₀ + 434 * w₀ ^ 4 * v₀ ^ 2 + 902 * w₀ ^ 3 * v₀ ^ 3 + 901 * w₀ ^ 2 * v₀ ^ 4 +
  432 * w₀ * v₀ ^ 5 + 79 * v₀ ^ 6)))

private lemma c7DiscP2_s3_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s3 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s3; positivity

private noncomputable def c7DiscP2_s4 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 5 * (q₁ ^ 3 * (q₂ ^ 6 * ((225 / 32 : ℝ) * w₀ ^ 6 + (5075 / 32 : ℝ) * w₀ ^ 5 * v₀ +
  (12533 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 1688 * w₀ ^ 3 * v₀ ^ 3 + 1841 * w₀ ^ 2 * v₀ ^ 4 + (1993
  / 2 : ℝ) * w₀ * v₀ ^ 5 + 211 * v₀ ^ 6))) + p₁ ^ 5 * (q₁ ^ 3 * (p₂ * (q₂ ^ 5 * ((929 / 16 : ℝ)
  * w₀ ^ 6 + (4149 / 4 : ℝ) * w₀ ^ 5 * v₀ + (78073 / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (41439 / 4 :
  ℝ) * w₀ ^ 3 * v₀ ^ 3 + 11346 * w₀ ^ 2 * v₀ ^ 4 + 6296 * w₀ * v₀ ^ 5 + 1409 * v₀ ^ 6)))) + p₁
  ^ 5 * (q₁ ^ 3 * (p₂ ^ 2 * (q₂ ^ 4 * (102 * w₀ ^ 6 + (8267 / 4 : ℝ) * w₀ ^ 5 * v₀ + (78659 / 8
  : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (82541 / 4 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (44257 / 2 : ℝ) * w₀ ^ 2 * v₀ ^
  4 + 11975 * w₀ * v₀ ^ 5 + 2616 * v₀ ^ 6))))

private lemma c7DiscP2_s4_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s4 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s4; positivity

private noncomputable def c7DiscP2_s5 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 5 * (q₁ ^ 3 * (p₂ ^ 3 * (q₂ ^ 3 * ((291 / 4 : ℝ) * w₀ ^ 6 + (8221 / 4 : ℝ) * w₀ ^ 5 * v₀
  + 10106 * w₀ ^ 4 * v₀ ^ 2 + 20973 * w₀ ^ 3 * v₀ ^ 3 + (43553 / 2 : ℝ) * w₀ ^ 2 * v₀ ^ 4 +
  11229 * w₀ * v₀ ^ 5 + 2304 * v₀ ^ 6)))) + p₁ ^ 5 * (q₁ ^ 3 * (p₂ ^ 4 * (q₂ ^ 2 * ((39 / 2 :
  ℝ) * w₀ ^ 6 + (2325 / 2 : ℝ) * w₀ ^ 5 * v₀ + (11967 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 12308 * w₀ ^
  3 * v₀ ^ 3 + 12346 * w₀ ^ 2 * v₀ ^ 4 + 6008 * w₀ * v₀ ^ 5 + 1130 * v₀ ^ 6)))) + p₁ ^ 5 * (q₁
  ^ 3 * (p₂ ^ 5 * (q₂ * (377 * w₀ ^ 5 * v₀ + 2014 * w₀ ^ 4 * v₀ ^ 2 + 4101 * w₀ ^ 3 * v₀ ^ 3 +
  3980 * w₀ ^ 2 * v₀ ^ 4 + 1828 * w₀ * v₀ ^ 5 + 312 * v₀ ^ 6)))) + p₁ ^ 5 * (q₁ ^ 3 * (p₂ ^ 6 *
  (60 * w₀ ^ 5 * v₀ + 316 * w₀ ^ 4 * v₀ ^ 2 + 630 * w₀ ^ 3 * v₀ ^ 3 + 592 * w₀ ^ 2 * v₀ ^ 4 +
  258 * w₀ * v₀ ^ 5 + 40 * v₀ ^ 6)))

private lemma c7DiscP2_s5_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s5 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s5; positivity

private noncomputable def c7DiscP2_s6 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 6 * (q₁ ^ 2 * (q₂ ^ 6 * ((159 / 64 : ℝ) * w₀ ^ 6 + (1085 / 16 : ℝ) * w₀ ^ 5 * v₀ + (5823
  / 16 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (1711 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + (4151 / 4 : ℝ) * w₀ ^ 2 * v₀
  ^ 4 + 642 * w₀ * v₀ ^ 5 + 161 * v₀ ^ 6))) + p₁ ^ 6 * (q₁ ^ 2 * (p₂ * (q₂ ^ 5 * ((359 / 16 :
  ℝ) * w₀ ^ 6 + (3475 / 8 : ℝ) * w₀ ^ 5 * v₀ + (17189 / 8 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 4828 * w₀ ^
  3 * v₀ ^ 3 + 5682 * w₀ ^ 2 * v₀ ^ 4 + 3452 * w₀ * v₀ ^ 5 + 862 * v₀ ^ 6)))) + p₁ ^ 6 * (q₁ ^
  2 * (p₂ ^ 2 * (q₂ ^ 4 * ((297 / 8 : ℝ) * w₀ ^ 6 + (6543 / 8 : ℝ) * w₀ ^ 5 * v₀ + (64269 / 16
  : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 8713 * w₀ ^ 3 * v₀ ^ 3 + 9777 * w₀ ^ 2 * v₀ ^ 4 + 5638 * w₀ * v₀ ^ 5
  + 1339 * v₀ ^ 6)))) + p₁ ^ 6 * (q₁ ^ 2 * (p₂ ^ 3 * (q₂ ^ 3 * ((101 / 4 : ℝ) * w₀ ^ 6 + 788 *
  w₀ ^ 5 * v₀ + (15685 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + (16389 / 2 : ℝ) * w₀ ^ 3 * v₀ ^ 3 + 8626 *
  w₀ ^ 2 * v₀ ^ 4 + 4578 * w₀ * v₀ ^ 5 + 988 * v₀ ^ 6))))

private lemma c7DiscP2_s6_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s6 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s6; positivity

private noncomputable def c7DiscP2_s7 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 6 * (q₁ ^ 2 * (p₂ ^ 4 * (q₂ ^ 2 * ((27 / 4 : ℝ) * w₀ ^ 6 + 446 * w₀ ^ 5 * v₀ + 2273 * w₀
  ^ 4 * v₀ ^ 2 + 4586 * w₀ ^ 3 * v₀ ^ 3 + 4497 * w₀ ^ 2 * v₀ ^ 4 + 2143 * w₀ * v₀ ^ 5 + 398 *
  v₀ ^ 6)))) + p₁ ^ 6 * (q₁ ^ 2 * (p₂ ^ 5 * (q₂ * (147 * w₀ ^ 5 * v₀ + 765 * w₀ ^ 4 * v₀ ^ 2 +
  1496 * w₀ ^ 3 * v₀ ^ 3 + 1368 * w₀ ^ 2 * v₀ ^ 4 + 574 * w₀ * v₀ ^ 5 + 84 * v₀ ^ 6)))) + p₁ ^
  6 * (q₁ ^ 2 * (p₂ ^ 6 * (24 * w₀ ^ 5 * v₀ + 123 * w₀ ^ 4 * v₀ ^ 2 + 234 * w₀ ^ 3 * v₀ ^ 3 +
  203 * w₀ ^ 2 * v₀ ^ 4 + 76 * w₀ * v₀ ^ 5 + 8 * v₀ ^ 6))) + p₁ ^ 7 * (q₁ * (q₂ ^ 6 * ((3 / 8 :
  ℝ) * w₀ ^ 6 + (121 / 8 : ℝ) * w₀ ^ 5 * v₀ + (375 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 251 * w₀ ^ 3 *
  v₀ ^ 3 + 346 * w₀ ^ 2 * v₀ ^ 4 + 242 * w₀ * v₀ ^ 5 + 68 * v₀ ^ 6)))

private lemma c7DiscP2_s7_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s7 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s7; positivity

private noncomputable def c7DiscP2_s8 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 7 * (q₁ * (p₂ * (q₂ ^ 5 * ((69 / 16 : ℝ) * w₀ ^ 6 + (751 / 8 : ℝ) * w₀ ^ 5 * v₀ + (2043
  / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 1270 * w₀ ^ 3 * v₀ ^ 3 + 1663 * w₀ ^ 2 * v₀ ^ 4 + 1122 * w₀ * v₀
  ^ 5 + 308 * v₀ ^ 6)))) + p₁ ^ 7 * (q₁ * (p₂ ^ 2 * (q₂ ^ 4 * ((25 / 4 : ℝ) * w₀ ^ 6 + (1255 /
  8 : ℝ) * w₀ ^ 5 * v₀ + (1667 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 + 1969 * w₀ ^ 3 * v₀ ^ 3 + 2436 * w₀
  ^ 2 * v₀ ^ 4 + 1558 * w₀ * v₀ ^ 5 + 408 * v₀ ^ 6)))) + p₁ ^ 7 * (q₁ * (p₂ ^ 3 * (q₂ ^ 3 *
  ((15 / 4 : ℝ) * w₀ ^ 6 + (275 / 2 : ℝ) * w₀ ^ 5 * v₀ + (1441 / 2 : ℝ) * w₀ ^ 4 * v₀ ^ 2 +
  1593 * w₀ ^ 3 * v₀ ^ 3 + 1810 * w₀ ^ 2 * v₀ ^ 4 + 1060 * w₀ * v₀ ^ 5 + 256 * v₀ ^ 6)))) + p₁
  ^ 7 * (q₁ * (p₂ ^ 4 * (q₂ ^ 2 * (w₀ ^ 6 + (149 / 2 : ℝ) * w₀ ^ 5 * v₀ + (767 / 2 : ℝ) * w₀ ^
  4 * v₀ ^ 2 + 780 * w₀ ^ 3 * v₀ ^ 3 + 782 * w₀ ^ 2 * v₀ ^ 4 + 392 * w₀ * v₀ ^ 5 + 80 * v₀ ^
  6))))

private lemma c7DiscP2_s8_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s8 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s8; positivity

private noncomputable def c7DiscP2_s9 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 7 * (q₁ * (p₂ ^ 5 * (q₂ * (24 * w₀ ^ 5 * v₀ + 122 * w₀ ^ 4 * v₀ ^ 2 + 228 * w₀ ^ 3 * v₀
  ^ 3 + 194 * w₀ ^ 2 * v₀ ^ 4 + 72 * w₀ * v₀ ^ 5 + 8 * v₀ ^ 6)))) + p₁ ^ 7 * (q₁ * (p₂ ^ 6 * (4
  * w₀ ^ 5 * v₀ + 20 * w₀ ^ 4 * v₀ ^ 2 + 36 * w₀ ^ 3 * v₀ ^ 3 + 28 * w₀ ^ 2 * v₀ ^ 4 + 8 * w₀ *
  v₀ ^ 5))) + p₁ ^ 8 * (q₂ ^ 6 * ((5 / 4 : ℝ) * w₀ ^ 5 * v₀ + (41 / 4 : ℝ) * w₀ ^ 4 * v₀ ^ 2 +
  33 * w₀ ^ 3 * v₀ ^ 3 + 52 * w₀ ^ 2 * v₀ ^ 4 + 40 * w₀ * v₀ ^ 5 + 12 * v₀ ^ 6)) + p₁ ^ 8 * (p₂
  * (q₂ ^ 5 * ((1 / 4 : ℝ) * w₀ ^ 6 + (29 / 4 : ℝ) * w₀ ^ 5 * v₀ + 49 * w₀ ^ 4 * v₀ ^ 2 + 146 *
  w₀ ^ 3 * v₀ ^ 3 + 220 * w₀ ^ 2 * v₀ ^ 4 + 164 * w₀ * v₀ ^ 5 + 48 * v₀ ^ 6))) + p₁ ^ 8 * (p₂ ^
  2 * (q₂ ^ 4 * ((3 / 16 : ℝ) * w₀ ^ 6 + (33 / 4 : ℝ) * w₀ ^ 5 * v₀ + 59 * w₀ ^ 4 * v₀ ^ 2 +
  178 * w₀ ^ 3 * v₀ ^ 3 + 267 * w₀ ^ 2 * v₀ ^ 4 + 196 * w₀ * v₀ ^ 5 + 56 * v₀ ^ 6)))

private lemma c7DiscP2_s9_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} :
    0 ≤ p₁ → 0 ≤ q₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s9 p₁ q₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4 h5; unfold c7DiscP2_s9; positivity

private noncomputable def c7DiscP2_s10 (p₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  p₁ ^ 8 * (p₂ ^ 3 * (q₂ ^ 3 * (4 * w₀ ^ 5 * v₀ + 32 * w₀ ^ 4 * v₀ ^ 2 + 100 * w₀ ^ 3 * v₀ ^ 3
  + 152 * w₀ ^ 2 * v₀ ^ 4 + 112 * w₀ * v₀ ^ 5 + 32 * v₀ ^ 6))) + p₁ ^ 8 * (p₂ ^ 4 * (q₂ ^ 2 *
  (w₀ ^ 5 * v₀ + 8 * w₀ ^ 4 * v₀ ^ 2 + 25 * w₀ ^ 3 * v₀ ^ 3 + 38 * w₀ ^ 2 * v₀ ^ 4 + 28 * w₀ *
  v₀ ^ 5 + 8 * v₀ ^ 6)))

private lemma c7DiscP2_s10_nn {p₁ p₂ q₂ v₀ w₀ : ℝ} : 0 ≤ p₁ → 0 ≤ p₂ → 0 ≤ q₂ → 0 ≤ v₀ → 0 ≤ w₀ →
    0 ≤ c7DiscP2_s10 p₁ p₂ q₂ v₀ w₀ := by intro h0 h1 h2 h3 h4; unfold c7DiscP2_s10; positivity

private noncomputable def c7DiscP2 (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) : ℝ :=
  c7DiscP2_s0 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s1 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s2 p₁ q₁ p₂ q₂ v₀ w₀
  + c7DiscP2_s3 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s4 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s5 p₁ q₁ p₂ q₂ v₀
  w₀ + c7DiscP2_s6 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s7 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s8 p₁ q₁ p₂ q₂
  v₀ w₀ + c7DiscP2_s9 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2_s10 p₁ p₂ q₂ v₀ w₀

private lemma c7DiscP2_nn {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁)
    (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂) (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) :
    0 ≤ c7DiscP2 p₁ q₁ p₂ q₂ v₀ w₀ := by
  unfold c7DiscP2
  have h0 := c7DiscP2_s0_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h1 := c7DiscP2_s1_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h2 := c7DiscP2_s2_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h3 := c7DiscP2_s3_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h4 := c7DiscP2_s4_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h5 := c7DiscP2_s5_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h6 := c7DiscP2_s6_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h7 := c7DiscP2_s7_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h8 := c7DiscP2_s8_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h9 := c7DiscP2_s9_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀
  have h10 := c7DiscP2_s10_nn hp₁ hp₂ hq₂ hv₀ hw₀
  linarith

private lemma c7Disc_parts {p₁ q₁ p₂ q₂ v₀ w₀ : ℝ} (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁)
    (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂) (hv₀ : 0 ≤ v₀) (hw₀ : 0 ≤ w₀) :
    0 ≤ c7DiscP1 p₁ q₁ p₂ q₂ v₀ w₀ ∧ 0 ≤ c7DiscP2 p₁ q₁ p₂ q₂ v₀ w₀ :=
  ⟨c7DiscP1_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀, c7DiscP2_nn hp₁ hq₁ hp₂ hq₂ hv₀ hw₀⟩

private lemma c7Disc_poly_id (p₁ q₁ p₂ q₂ v₀ w₀ : ℝ) :
    let Z₁ := p₁ + q₁
    let Z₂ := p₂ + q₂
    let U := (v₀ + w₀) * (Z₁ * Z₂)
    let T := (2 * v₀ + w₀) * (Z₁ * Z₂)
    let ONE := (3 * v₀ + 2 * w₀) * (Z₁ * Z₂)
    let A := (v₀ * p₁) * Z₂
    let C := q₂ * ((1 / 2 : ℝ) * (v₀ * q₁ + w₀ * Z₁)) + p₂ * ((v₀ + w₀) * Z₁)
    let S := ONE - A - C
    let α := U * Z₁ * ((T - S) * U + S * (U - C))
    let γ := T * (U ^ 2 * Z₁ - p₁ * C * S)
    let β := (2 * T - S) * (2 * U ^ 2 * Z₁ - p₁ * C * S) +
      Z₁ * S * (2 * U - S) * (U - C) - T * U ^ 2 * Z₁ - α - γ
    4 * α * γ - β ^ 2 = c7DiscP1 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2 p₁ q₁ p₂ q₂ v₀ w₀ := by
  intro Z₁ Z₂ U T ONE A C S α γ β
  dsimp only [α, β, γ, S, A, C, U, T, ONE, Z₁, Z₂]
  unfold c7DiscP1 c7DiscP1_s0 c7DiscP1_s1 c7DiscP1_s2 c7DiscP1_s3 c7DiscP1_s4 c7DiscP1_s5
  unfold c7DiscP2 c7DiscP2_s0 c7DiscP2_s1 c7DiscP2_s2 c7DiscP2_s3 c7DiscP2_s4 c7DiscP2_s5
  unfold c7DiscP2_s6 c7DiscP2_s7 c7DiscP2_s8 c7DiscP2_s9 c7DiscP2_s10
  ring

private lemma c7Form_sum_nonneg {t a c b d : ℝ} (ht_half : 1 / 2 < t) (ht_23 : t ≤ 2 / 3)
    (ha0 : 0 ≤ a) (hav : a ≤ 2 * t - 1) (ha2c : 1 - t ≤ a + 2 * c) (hcu : c ≤ 1 - t)
    (hbd : b + d = 1 - a - c) : 0 ≤ c7Form t a c b d := by
  let v₀ := 2 * t - 1; let w₀ := 2 - 3 * t; let u := 1 - t; let S := 1 - a - c
  have hv₀_pos : 0 < v₀ := by dsimp only [v₀]; linarith
  have hw₀ : 0 ≤ w₀ := by dsimp only [w₀]; linarith
  let p₁ := a / v₀; let q₁ := (v₀ - a) / v₀
  let c_min := (u - a) / 2
  have hucm_pos : 0 < u - c_min := by dsimp only [c_min]; linarith
  let p₂ := (c - c_min) / (u - c_min); let q₂ := (u - c) / (u - c_min)
  have hp₁ : 0 ≤ p₁ := div_nonneg ha0 hv₀_pos.le
  have hq₁ : 0 ≤ q₁ := div_nonneg (by linarith) hv₀_pos.le
  have hp₂ : 0 ≤ p₂ := div_nonneg (by dsimp only [c_min]; linarith) hucm_pos.le
  have hq₂ : 0 ≤ q₂ := div_nonneg (by dsimp only [u]; linarith) hucm_pos.le
  have hZ1 : p₁ + q₁ = 1 := by dsimp only [p₁, q₁]; have := hv₀_pos.ne'; field_simp; ring
  have hZ2 : p₂ + q₂ = 1 := by dsimp only [p₂, q₂]; have := hucm_pos.ne'; field_simp; ring
  have hu_eq : (v₀ + w₀) * ((p₁ + q₁) * (p₂ + q₂)) = u := by
    rw [hZ1, hZ2]; dsimp only [v₀, w₀, u]; ring
  have ht_eq : (2 * v₀ + w₀) * ((p₁ + q₁) * (p₂ + q₂)) = t := by
    rw [hZ1, hZ2]; dsimp only [v₀, w₀]; ring
  have hone_eq : (3 * v₀ + 2 * w₀) * ((p₁ + q₁) * (p₂ + q₂)) = 1 := by
    rw [hZ1, hZ2]; dsimp only [v₀, w₀]; ring
  have ha_eq : (v₀ * p₁) * (p₂ + q₂) = a := by
    rw [hZ2]; dsimp only [p₁]; have := hv₀_pos.ne'; field_simp
  have hc_eq : q₂ * ((1 / 2 : ℝ) * (v₀ * q₁ + w₀ * (p₁ + q₁))) +
      p₂ * ((v₀ + w₀) * (p₁ + q₁)) = c := by
    rw [hZ1]; have hvw : v₀ + w₀ = u := by dsimp only [v₀, w₀, u]; ring
    have hvq : v₀ * q₁ + w₀ * 1 = u - a := by
      dsimp only [q₁]; have := hv₀_pos.ne'; rw [← hvw]; field_simp; ring
    rw [hvq, hvw]; dsimp only [p₂, q₂]; have := hucm_pos.ne'; field_simp; dsimp only [c_min]; ring
  let α := u * ((t - S) * u + S * (u - c))
  let γ := t * (u ^ 2 - p₁ * c * S)
  let β := (2 * t - S) * (2 * u ^ 2 - p₁ * c * S) + S * (2 * u - S) * (u - c) - t * u ^ 2 - α - γ
  have hα : 0 ≤ α := by
    let g_α_0 : ℝ := q₁ ^ 4 * (q₂ ^ 3 * ((1 / 4 : ℝ) * w₀ ^ 3 + (5 / 4 : ℝ) * w₀ ^ 2 * v₀ + (7
    / 4 : ℝ) * w₀ * v₀ ^ 2 + (3 / 4 : ℝ) * v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((1 / 4 : ℝ) * w₀ ^ 3 + (7
    / 4 : ℝ) * w₀ ^ 2 * v₀ + (11 / 4 : ℝ) * w₀ * v₀ ^ 2 + (5 / 4 : ℝ) * v₀ ^ 3)) + p₂ ^ 2 * (q₂
    * ((1 / 2 : ℝ) * w₀ ^ 2 * v₀ + w₀ * v₀ ^ 2 + (1 / 2 : ℝ) * v₀ ^ 3))) + p₁ * (q₁ ^ 3 * (q₂ ^
    3 * (w₀ ^ 3 + 6 * w₀ ^ 2 * v₀ + (19 / 2 : ℝ) * w₀ * v₀ ^ 2 + (9 / 2 : ℝ) * v₀ ^ 3) + p₂ *
    (q₂ ^ 2 * (w₀ ^ 3 + (19 / 2 : ℝ) * w₀ ^ 2 * v₀ + 17 * w₀ * v₀ ^ 2 + (17 / 2 : ℝ) * v₀ ^ 3))
    + p₂ ^ 2 * (q₂ * ((9 / 2 : ℝ) * w₀ ^ 2 * v₀ + (19 / 2 : ℝ) * w₀ * v₀ ^ 2 + 5 * v₀ ^ 3)) +
    p₂ ^ 3 * (w₀ ^ 2 * v₀ + 2 * w₀ * v₀ ^ 2 + v₀ ^ 3)))
    have hg_α_0 : 0 ≤ g_α_0 := by dsimp only [g_α_0]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    let g_α_1 : ℝ := p₁ ^ 2 * (q₁ ^ 2 * (q₂ ^ 3 * ((3 / 2 : ℝ) * w₀ ^ 3 + (21 / 2 : ℝ) * w₀ ^ 2
    * v₀ + (71 / 4 : ℝ) * w₀ * v₀ ^ 2 + (35 / 4 : ℝ) * v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((3 / 2 : ℝ) *
    w₀ ^ 3 + 18 * w₀ ^ 2 * v₀ + (135 / 4 : ℝ) * w₀ * v₀ ^ 2 + (69 / 4 : ℝ) * v₀ ^ 3)) + p₂ ^ 2
    * (q₂ * ((21 / 2 : ℝ) * w₀ ^ 2 * v₀ + 22 * w₀ * v₀ ^ 2 + (23 / 2 : ℝ) * v₀ ^ 3)) + p₂ ^ 3 *
    (3 * w₀ ^ 2 * v₀ + 6 * w₀ * v₀ ^ 2 + 3 * v₀ ^ 3))) + p₁ ^ 3 * (q₁ * (q₂ ^ 3 * (w₀ ^ 3 + 8 *
    w₀ ^ 2 * v₀ + 14 * w₀ * v₀ ^ 2 + 7 * v₀ ^ 3) + p₂ * (q₂ ^ 2 * (w₀ ^ 3 + (29 / 2 : ℝ) * w₀ ^
    2 * v₀ + (55 / 2 : ℝ) * w₀ * v₀ ^ 2 + 14 * v₀ ^ 3)) + p₂ ^ 2 * (q₂ * ((19 / 2 : ℝ) * w₀ ^ 2
    * v₀ + (39 / 2 : ℝ) * w₀ * v₀ ^ 2 + 10 * v₀ ^ 3)) + p₂ ^ 3 * (3 * w₀ ^ 2 * v₀ + 6 * w₀ * v₀
    ^ 2 + 3 * v₀ ^ 3)))
    have hg_α_1 : 0 ≤ g_α_1 := by dsimp only [g_α_1]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    let g_α_2 : ℝ := p₁ ^ 4 * (q₂ ^ 3 * ((1 / 4 : ℝ) * w₀ ^ 3 + (9 / 4 : ℝ) * w₀ ^ 2 * v₀ + 4 *
    w₀ * v₀ ^ 2 + 2 * v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((1 / 4 : ℝ) * w₀ ^ 3 + (17 / 4 : ℝ) * w₀ ^ 2 *
    v₀ + 8 * w₀ * v₀ ^ 2 + 4 * v₀ ^ 3)) + p₂ ^ 2 * (q₂ * (3 * w₀ ^ 2 * v₀ + 6 * w₀ * v₀ ^ 2 + 3
    * v₀ ^ 3)) + p₂ ^ 3 * (w₀ ^ 2 * v₀ + 2 * w₀ * v₀ ^ 2 + v₀ ^ 3))
    have hg_α_2 : 0 ≤ g_α_2 := by dsimp only [g_α_2]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    have hid : α = g_α_0 + g_α_1 + g_α_2 := by
      let Z := (p₁ + q₁) * (p₂ + q₂)
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ * p₁) * (p₂ + q₂)
      let C := q₂ * ((1 / 2 : ℝ) * (v₀ * q₁ + w₀ * (p₁ + q₁))) + p₂ * ((v₀ + w₀) * (p₁ + q₁))
      calc α = U * (p₁ + q₁) * ((T - (ONE - A - C)) * U + (ONE - A - C) * (U - C)) := by
            dsimp only [Z, U, T, ONE, A, C, α, S]
            rw [hu_eq, ht_eq, hone_eq, ha_eq, hc_eq, hZ1]; ring
        _ = _ := by
            dsimp only [g_α_0, g_α_1, g_α_2, Z, U, T, ONE, A, C]
            clear_value p₁ q₁ p₂ q₂ v₀ w₀; ring
    linarith
  have hγ : 0 ≤ γ := by
    let g_γ_0 : ℝ := q₁ ^ 4 * (q₂ ^ 3 * (w₀ ^ 3 + 4 * w₀ ^ 2 * v₀ + 5 * w₀ * v₀ ^ 2 + 2 * v₀ ^
    3) + p₂ * (q₂ ^ 2 * (3 * w₀ ^ 3 + 12 * w₀ ^ 2 * v₀ + 15 * w₀ * v₀ ^ 2 + 6 * v₀ ^ 3)) + p₂ ^
    2 * (q₂ * (3 * w₀ ^ 3 + 12 * w₀ ^ 2 * v₀ + 15 * w₀ * v₀ ^ 2 + 6 * v₀ ^ 3)) + p₂ ^ 3 * (w₀ ^
    3 + 4 * w₀ ^ 2 * v₀ + 5 * w₀ * v₀ ^ 2 + 2 * v₀ ^ 3)) + p₁ * (q₁ ^ 3 * (q₂ ^ 3 * ((13 / 4 :
    ℝ) * w₀ ^ 3 + (25 / 2 : ℝ) * w₀ ^ 2 * v₀ + (59 / 4 : ℝ) * w₀ * v₀ ^ 2 + (11 / 2 : ℝ) * v₀ ^
    3) + p₂ * (q₂ ^ 2 * ((37 / 4 : ℝ) * w₀ ^ 3 + 35 * w₀ ^ 2 * v₀ + (161 / 4 : ℝ) * w₀ * v₀ ^ 2
    + (29 / 2 : ℝ) * v₀ ^ 3)) + p₂ ^ 2 * (q₂ * (9 * w₀ ^ 3 + (67 / 2 : ℝ) * w₀ ^ 2 * v₀ + (75 /
    2 : ℝ) * w₀ * v₀ ^ 2 + 13 * v₀ ^ 3)) + p₂ ^ 3 * (3 * w₀ ^ 3 + 11 * w₀ ^ 2 * v₀ + 12 * w₀ *
    v₀ ^ 2 + 4 * v₀ ^ 3)))
    have hg_γ_0 : 0 ≤ g_γ_0 := by dsimp only [g_γ_0]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    let g_γ_1 : ℝ := p₁ ^ 2 * (q₁ ^ 2 * (q₂ ^ 3 * ((15 / 4 : ℝ) * w₀ ^ 3 + (29 / 2 : ℝ) * w₀ ^
    2 * v₀ + (71 / 4 : ℝ) * w₀ * v₀ ^ 2 + (15 / 2 : ℝ) * v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((39 / 4 : ℝ)
    * w₀ ^ 3 + (71 / 2 : ℝ) * w₀ ^ 2 * v₀ + (157 / 4 : ℝ) * w₀ * v₀ ^ 2 + (29 / 2 : ℝ) * v₀ ^
    3)) + p₂ ^ 2 * (q₂ * (9 * w₀ ^ 3 + 31 * w₀ ^ 2 * v₀ + (61 / 2 : ℝ) * w₀ * v₀ ^ 2 + 9 * v₀ ^
    3)) + p₂ ^ 3 * (3 * w₀ ^ 3 + 10 * w₀ ^ 2 * v₀ + 9 * w₀ * v₀ ^ 2 + 2 * v₀ ^ 3))) + p₁ ^ 3 *
    (q₁ * (q₂ ^ 3 * ((7 / 4 : ℝ) * w₀ ^ 3 + (15 / 2 : ℝ) * w₀ ^ 2 * v₀ + 11 * w₀ * v₀ ^ 2 + 6 *
    v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((15 / 4 : ℝ) * w₀ ^ 3 + 14 * w₀ ^ 2 * v₀ + 17 * w₀ * v₀ ^ 2 + 8 *
    v₀ ^ 3)) + p₂ ^ 2 * (q₂ * (3 * w₀ ^ 3 + (19 / 2 : ℝ) * w₀ ^ 2 * v₀ + 8 * w₀ * v₀ ^ 2 + 2 *
    v₀ ^ 3)) + p₂ ^ 3 * (w₀ ^ 3 + 3 * w₀ ^ 2 * v₀ + 2 * w₀ * v₀ ^ 2)))
    have hg_γ_1 : 0 ≤ g_γ_1 := by dsimp only [g_γ_1]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    let g_γ_2 : ℝ := p₁ ^ 4 * (q₂ ^ 3 * ((1 / 4 : ℝ) * w₀ ^ 3 + (3 / 2 : ℝ) * w₀ ^ 2 * v₀ + 3 *
    w₀ * v₀ ^ 2 + 2 * v₀ ^ 3) + p₂ * (q₂ ^ 2 * ((1 / 4 : ℝ) * w₀ ^ 3 + (3 / 2 : ℝ) * w₀ ^ 2 *
    v₀ + 3 * w₀ * v₀ ^ 2 + 2 * v₀ ^ 3)))
    have hg_γ_2 : 0 ≤ g_γ_2 := by dsimp only [g_γ_2]; clear_value p₁ q₁ p₂ q₂ v₀ w₀; positivity
    have hid : γ = g_γ_0 + g_γ_1 + g_γ_2 := by
      let Z := (p₁ + q₁) * (p₂ + q₂)
      let U := (v₀ + w₀) * Z; let T := (2 * v₀ + w₀) * Z; let ONE := (3 * v₀ + 2 * w₀) * Z
      let A := (v₀ * p₁) * (p₂ + q₂)
      let C := q₂ * ((1 / 2 : ℝ) * (v₀ * q₁ + w₀ * (p₁ + q₁))) + p₂ * ((v₀ + w₀) * (p₁ + q₁))
      calc γ = T * (U ^ 2 * (p₁ + q₁) - p₁ * C * (ONE - A - C)) := by
            dsimp only [Z, U, T, ONE, A, C, γ, S]
            rw [hu_eq, ht_eq, hone_eq, ha_eq, hc_eq, hZ1]; ring
        _ = _ := by
            dsimp only [g_γ_0, g_γ_1, g_γ_2, Z, U, T, ONE, A, C]
            clear_value p₁ q₁ p₂ q₂ v₀ w₀; ring
    linarith
  have hdisc : 0 ≤ 4 * α * γ - β ^ 2 := by
    rcases c7Disc_parts hp₁ hq₁ hp₂ hq₂ hv₀_pos.le hw₀ with ⟨hd1, hd2⟩
    have hid := c7Disc_poly_id p₁ q₁ p₂ q₂ v₀ w₀
    dsimp only at hid
    rw [hu_eq, ht_eq, hone_eq, ha_eq, hc_eq, hZ1] at hid
    have hsimp : 4 * α * γ - β ^ 2 = c7DiscP1 p₁ q₁ p₂ q₂ v₀ w₀ + c7DiscP2 p₁ q₁ p₂ q₂ v₀ w₀ := by
      dsimp only [α, β, γ, S]; rw [← hid]
      clear_value p₁ q₁ p₂ q₂ v₀ w₀; ring
    linarith
  have hq := quad_nonneg_of_disc_nonneg (p := b) (q := d) hα hγ hdisc
  have hvp : v₀ * p₁ = a := by dsimp only [p₁]; exact mul_div_cancel₀ a hv₀_pos.ne'
  rw [c7Form_quad_eq rfl hvp hbd]; exact mul_nonneg hv₀_pos.le hq

/-- **Curve-7 Low Bound**: along `w = ![2 * t - 1, 1 - t, 1 - t, t]` (`t ∈ (1 / 2, 2 / 3]`) on
`C_{4.7}`, `clutterProb C_{4.7} μ w` is bounded below by `samuelsQSubset μ T` for some proper
subset `T`. -/
theorem curve7_lo_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht_half : 1 / 2 < t) (ht_23 : t ≤ 2 / 3)
    (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ_le : μ 0 ≤ 2 * t - 1 ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦
          (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3}) μ
          ![2 * t - 1, 1 - t, 1 - t, t] := by
  rcases exists_perm_fix03_sort12 μ with ⟨σ, hσ0, hσ3, h12, _, hC7_perm⟩
  let m := μ ∘ σ
  let C := univ.filter fun S : Finset (Fin 4) ↦
    (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3} ∨ S = {0, 3}
  have hw_perm : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) ∘ σ =
      ![2 * t - 1, 1 - t, 1 - t, t] := by
    ext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [hσ0]
    · have hne0 : σ 1 ≠ 0 := fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 1) with h | h | h | h <;>
        [contradiction; simp [h]; simp [h]; contradiction]
    · have hne0 : σ 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 2) with h | h | h | h <;>
        [contradiction; simp [h]; simp [h]; contradiction]
    · simp [hσ3]
  have hcl_m : clutterProb C m ![2 * t - 1, 1 - t, 1 - t, t] =
      clutterProb C μ ![2 * t - 1, 1 - t, 1 - t, t] := by
    have h := clutterProb_comp_perm C μ ![2 * t - 1, 1 - t, 1 - t, t] σ
    rwa [hC7_perm, hw_perm] at h
  refine ⟨({0, 2} : Finset (Fin 4)).map σ.toEmbedding, by rw [card_map]; decide, ?_⟩
  rw [← samuelsQSubset_comp_perm μ σ {0, 2}, ← hcl_m, clutterProb_c47_eq, samuelsQSubset_def]
  have hc_s : univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} := by decide
  rw [hc_s, prod_pair (by decide), sum_pair (by decide)]
  have hw0 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 2 * t - 1 := rfl
  have hw1 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
  have hw2 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
  have hw3 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
  rw [hw0, hw1, hw2, hw3]
  let a := m 0; let b := m 1; let c := m 2; let d := m 3
  have ha0 : 0 ≤ a := hμ0 (σ 0); have hb0 : 0 ≤ b := hμ0 (σ 1)
  have hc0 : 0 ≤ c := hμ0 (σ 2); have hd0 : 0 ≤ d := hμ0 (σ 3)
  have hav : a ≤ 2 * t - 1 := by change μ (σ 0) ≤ 2 * t - 1; rw [hσ0]; exact hμ_le.1
  have hdt : d ≤ t := by change μ (σ 3) ≤ t; rw [hσ3]; exact hμ_le.2.2.2
  have hcu : c ≤ 1 - t := by
    have hne0 : σ 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
    have hne3 : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
    rcases fin4_eq_cases (σ 2) with h | h | h | h
    · contradiction
    · change μ (σ 2) ≤ 1 - t; rw [h]; exact hμ_le.2.1
    · change μ (σ 2) ≤ 1 - t; rw [h]; exact hμ_le.2.2.1
    · contradiction
  have hsum_m : a + b + c + d < 1 := by
    have hs : ∑ i, m i = ∑ i, μ i := Equiv.sum_comp σ μ
    rw [Fin.sum_univ_four] at hs; dsimp only [a, b, c, d]; linarith
  have ht_pos : 0 < t := by linarith
  have hv_pos : 0 < 2 * t - 1 := by linarith
  have hu_pos : 0 < 1 - t := by linarith
  have hS_pos : 0 < 1 - a - c := by dsimp only [a, b, c, d] at *; linarith
  have hd_0 : 0 ≤ c7Form t a c b 0 := by
    have hfac : c7Form t a c b 0 =
        t * b * (1 - a - c) *
          ((2 * t - 1 - a) * ((1 - t) ^ 2 - a * c) + a * (1 - t - c) ^ 2) := by
      unfold c7Form; ring
    have hac_u2 : a * c ≤ (1 - t) ^ 2 := by
      rw [sq]; exact mul_le_mul (hav.trans (by linarith)) hcu hc0 hu_pos.le
    have hva : 0 ≤ 2 * t - 1 - a := by linarith
    have hu2ac : 0 ≤ (1 - t) ^ 2 - a * c := by linarith
    rw [hfac]; clear_value a b c d; positivity
  have hd_hi : 0 ≤ c7Form t a c b (min t (1 - a - c - b)) := by
    rcases min_cases t (1 - a - c - b) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
    · rw [hEq]; exact c7Form_at_dt ht_half ha0 hb0 h12 (by linarith)
    · rw [hEq]
      exact c7Form_sum_nonneg ht_half ht_23 ha0 hav
        (by dsimp only [a, b, c, d, m, Function.comp] at *; linarith) hcu (by ring)
  let L₀ := c7Form t a c b 0
  let L₁ := c7Form t a c b 1 - L₀
  have hlin : ∀ z, c7Form t a c b z = L₀ + L₁ * z := fun z ↦ by
    dsimp only [L₀, L₁, c7Form]; ring
  have hform_nn : 0 ≤ c7Form t a c b d := by
    rw [hlin d]
    exact affine_nonneg_of_endpoints (b := min t (1 - a - c - b)) hd0
      (le_min hdt (by linarith)) (by rw [← hlin 0]; exact hd_0)
      (by rw [← hlin (min t (1 - a - c - b))]; exact hd_hi)
  have hdenom_pos : 0 < t * (2 * t - 1) * (1 - t) ^ 2 * (1 - a - c) ^ 2 := by
    clear_value a b c d; positivity
  have hrel : ((1 - d / t) * (1 - (a / (2 * t - 1)) * (b / (1 - t)) * (c / (1 - t))) +
        (d / t) * (1 - b / (1 - t)) * (1 - c / (1 - t))) -
      (1 - b / (1 - (a + c))) * (1 - d / (1 - (a + c))) =
      c7Form t a c b d / (t * (2 * t - 1) * (1 - t) ^ 2 * (1 - a - c) ^ 2) := by
    have hid : ∀ {v u S : ℝ}, t ≠ 0 → v ≠ 0 → u ≠ 0 → S ≠ 0 →
        ((1 - d / t) * (1 - (a / v) * (b / u) * (c / u)) +
          (d / t) * (1 - b / u) * (1 - c / u)) - (1 - b / S) * (1 - d / S) =
          (((t - d) * (v * u ^ 2 - a * b * c) + d * v * (u - b) * (u - c)) * S ^ 2 -
            t * v * u ^ 2 * (S - b) * (S - d)) / (t * v * u ^ 2 * S ^ 2) := by
      intro v u S _ _ _ _
      field_simp
    have hS2 : 1 - (a + c) = 1 - a - c := by ring
    rw [hS2]
    exact hid ht_pos.ne' hv_pos.ne' hu_pos.ne' hS_pos.ne'
  have hdiv_nn := div_nonneg hform_nn hdenom_pos.le
  dsimp only [a, b, c, d] at hrel; linarith

end Curve7Lo

/-! ### `Curve5b` (`t ∈ [2 / 3, 1)` on `C_{4.5}`) -/

section Curve5b

private noncomputable def c5bForm (t b c a d : ℝ) : ℝ :=
  let v := 2 * t - 1
  let u := 1 - t
  let S := 1 - b - c
  ((t - d) * (v * u ^ 2 - a * b * c) + d * (v - a) * (u - b) * (u - c)) * S ^ 2 -
    t * v * u ^ 2 * (S - a) * (S - d)

private noncomputable def c5bDisc_s0 (r d_br p h : ℝ) : ℝ :=
  d_br * (4 * h ^ 3 * p ^ 4 + 16 * h ^ 2 * p ^ 5 + 20 * h * p ^ 6 + 8 * p ^ 7) + d_br ^ 2 *
  (12 * h ^ 3 * p ^ 3 + 59 * h ^ 2 * p ^ 4 + 86 * h * p ^ 5 + 39 * p ^ 6) + d_br ^ 3 * (12 *
  h ^ 3 * p ^ 2 + 82 * h ^ 2 * p ^ 3 + 148 * h * p ^ 4 + 78 * p ^ 5) + d_br ^ 4 * (4 * h ^ 3
  * p + 51 * h ^ 2 * p ^ 2 + 126 * h * p ^ 3 + 79 * p ^ 4) + d_br ^ 5 * (12 * h ^ 2 * p + 52
  * h * p ^ 2 + 40 * p ^ 3) + d_br ^ 6 * (8 * h * p + 8 * p ^ 2) + r * (4 * h ^ 4 * p ^ 3 +
  24 * h ^ 3 * p ^ 4 + 52 * h ^ 2 * p ^ 5 + 48 * h * p ^ 6 + 16 * p ^ 7 + d_br * (4 * h ^ 4
  * p ^ 2 + 68 * h ^ 3 * p ^ 3 + 262 * h ^ 2 * p ^ 4 + 354 * h * p ^ 5 + 156 * p ^ 6) + d_br
  ^ 2 * (80 * h ^ 3 * p ^ 2 + 508 * h ^ 2 * p ^ 3 + 902 * h * p ^ 4 + 478 * p ^ 5) + d_br ^
  3 * (44 * h ^ 3 * p + 462 * h ^ 2 * p ^ 2 + 1098 * h * p ^ 3 + 700 * p ^ 4) + d_br ^ 4 *
  (8 * h ^ 3 + 188 * h ^ 2 * p + 674 * h * p ^ 2 + 530 * p ^ 3) + d_br ^ 5 * (24 * h ^ 2 +
  188 * h * p + 192 * p ^ 2) + d_br ^ 6 * (16 * h + 24 * p))

private noncomputable def c5bDisc_s1 (r d_br p h : ℝ) : ℝ :=
  r ^ 2 * (16 * h ^ 4 * p ^ 2 + 140 * h ^ 3 * p ^ 3 + 395 * h ^ 2 * p ^ 4 + 444 * h * p ^ 5 +
  172 * p ^ 6 + d_br * (12 * h ^ 4 * p + 256 * h ^ 3 * p ^ 2 + 1248 * h ^ 2 * p ^ 3 + 2040 *
  h * p ^ 4 + 1048 * p ^ 5) + d_br ^ 2 * (168 * h ^ 3 * p + 1559 * h ^ 2 * p ^ 2 + 3602 * h *
  p ^ 3 + 2313 * p ^ 4) + d_br ^ 3 * (44 * h ^ 3 + 894 * h ^ 2 * p + 3092 * h * p ^ 2 + 2506
  * p ^ 3) + d_br ^ 4 * (188 * h ^ 2 + 1266 * h * p + 1377 * p ^ 2) + d_br ^ 5 * (188 * h +
  336 * p) + 24 * d_br ^ 6) + r ^ 3 * (24 * h ^ 4 * p + 320 * h ^ 3 * p ^ 2 + 1226 * h ^ 2 *
  p ^ 3 + 1728 * h * p ^ 4 + 792 * p ^ 5 + d_br * (8 * h ^ 4 + 376 * h ^ 3 * p + 2692 * h ^ 2
  * p ^ 2 + 5732 * h * p ^ 3 + 3576 * p ^ 4) + d_br ^ 2 * (112 * h ^ 3 + 2102 * h ^ 2 * p +
  7108 * h * p ^ 2 + 5858 * p ^ 3) + d_br ^ 3 * (596 * h ^ 2 + 3988 * h * p + 4584 * p ^ 2) +
  d_br ^ 4 * (844 * h + 1694 * p) + 224 * d_br ^ 5)

private noncomputable def c5bDisc_s2 (r d_br p h : ℝ) : ℝ :=
  r ^ 4 * (12 * h ^ 4 + 340 * h ^ 3 * p + 1963 * h ^ 2 * p ^ 2 + 3660 * h * p ^ 3 + 2044 * p
  ^ 4 + d_br * (188 * h ^ 3 + 2790 * h ^ 2 * p + 8766 * h * p ^ 2 + 7060 * p ^ 3) + d_br ^ 2
  * (1051 * h ^ 2 + 7060 * h * p + 8399 * p ^ 2) + d_br ^ 3 * (1994 * h + 4370 * p) + 847 *
  d_br ^ 4) + r ^ 5 * (136 * h ^ 3 + 1620 * h ^ 2 * p + 4488 * h * p ^ 2 + 3232 * p ^ 3 +
  d_br * (1116 * h ^ 2 + 7080 * h * p + 8312 * p ^ 2) + d_br ^ 2 * (2824 * h + 6564 * p) +
  1748 * d_br ^ 3) + r ^ 6 * (540 * h ^ 2 + 3024 * h * p + 3168 * p ^ 2 + d_br * (2360 * h +
  5488 * p) + 2188 * d_br ^ 2) + r ^ 7 * (864 * h + 1792 * p + 1568 * d_br) + 448 * r ^ 8

private lemma c5bDisc_s0_nn {r d_br p h : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d_br) (hp : 0 ≤ p)
    (hh : 0 ≤ h) : 0 ≤ c5bDisc_s0 r d_br p h := by unfold c5bDisc_s0; positivity

private lemma c5bDisc_s1_nn {r d_br p h : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d_br) (hp : 0 ≤ p)
    (hh : 0 ≤ h) : 0 ≤ c5bDisc_s1 r d_br p h := by unfold c5bDisc_s1; positivity

private lemma c5bDisc_s2_nn {r d_br p h : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d_br) (hp : 0 ≤ p)
    (hh : 0 ≤ h) : 0 ≤ c5bDisc_s2 r d_br p h := by unfold c5bDisc_s2; positivity

private lemma c5bForm_sum_nonneg {t b c a d : ℝ} (ht_23 : 2 / 3 ≤ t) (hge : 1 - b - c ≤ t)
    (hbc : b ≤ c) (hcu : c ≤ 1 - t) (had : a + d = 1 - b - c) : 0 ≤ c5bForm t b c a d := by
  let u := 1 - t; let v := 2 * t - 1; let S := 1 - b - c
  let r := u - c; let d_br := b - r; let p := c - b; let h := 1 - 3 * u
  have hr : 0 ≤ r := by dsimp only [r, u]; linarith
  have hd_br : 0 ≤ d_br := by dsimp only [d_br, r, u]; linarith
  have hp : 0 ≤ p := by dsimp only [p]; linarith
  have hh : 0 ≤ h := by dsimp only [h, u]; linarith
  have hb_eq : r + d_br = b := by dsimp only [d_br]; ring
  have hc_eq : r + d_br + p = c := by dsimp only [d_br, p]; ring
  have hu_eq : 2 * r + d_br + p = u := by dsimp only [r, d_br, p]; ring
  have hone_eq : 3 * (2 * r + d_br + p) + h = 1 := by rw [hu_eq]; dsimp only [h]; ring
  have ht_eq : (3 * (2 * r + d_br + p) + h) - (2 * r + d_br + p) = t := by
    rw [hone_eq, hu_eq]; dsimp only [u]; ring
  have hv_eq : 2 * ((3 * (2 * r + d_br + p) + h) - (2 * r + d_br + p)) -
      (3 * (2 * r + d_br + p) + h) = v := by rw [ht_eq, hone_eq]
  let α := (t - S) * v * u ^ 2 + S * v * (u - b) * (u - c)
  let γ := t * (v * u ^ 2 - S * b * c)
  let β := (2 * t - S) * (2 * v * u ^ 2 - S * b * c) +
      S * (2 * v - S) * (u - b) * (u - c) - t * v * u ^ 2 - α - γ
  have hα : 0 ≤ α := by
    let g_α : ℝ := d_br * (h * p ^ 2 + p ^ 3) + d_br ^ 2 * (2 * h * p + 3 * p ^ 2) +
      d_br ^ 3 * (h + 3 * p) + d_br ^ 4 + r * (h ^ 2 * p + 3 * h * p ^ 2 + 2 * p ^ 3 +
      d_br * (6 * h * p + 9 * p ^ 2) + d_br ^ 2 * (4 * h + 13 * p) + 6 * d_br ^ 3) +
      r ^ 2 * (h ^ 2 + 9 * h * p + 10 * p ^ 2 + d_br * (6 * h + 21 * p) + 13 * d_br ^ 2) +
      r ^ 3 * (6 * h + 16 * p + 14 * d_br) + 8 * r ^ 4
    have hg : 0 ≤ g_α := by dsimp only [g_α]; clear_value r d_br p h; positivity
    have hid : α = g_α := by
      let R := 2 * r + d_br + p; let ONE := 3 * R + h; let T := ONE - R; let V := 2 * T - ONE
      let B := r + d_br; let C := r + d_br + p; let SS := ONE - B - C
      calc α = (T - SS) * V * R ^ 2 + SS * V * (R - B) * (R - C) := by
            dsimp only [SS, V, T, ONE, R, B, C, α, S]
            rw [hv_eq, ht_eq, hone_eq, hu_eq, hc_eq, hb_eq]
        _ = g_α := by
            dsimp only [g_α, SS, V, T, ONE, R, B, C]
            clear_value r d_br p h; ring
    linarith
  have hγ : 0 ≤ γ := by
    let g_γ : ℝ := h ^ 2 * p ^ 2 + 3 * h * p ^ 3 + 2 * p ^ 4 +
      d_br * (h ^ 2 * p + 5 * h * p ^ 2 + 4 * p ^ 3) + d_br ^ 2 * (2 * h * p + 2 * p ^ 2) +
      r * (3 * h ^ 2 * p + 14 * h * p ^ 2 + 12 * p ^ 3 +
      d_br * (2 * h ^ 2 + 17 * h * p + 18 * p ^ 2) + d_br ^ 2 * (4 * h + 6 * p)) +
      r ^ 2 * (3 * h ^ 2 + 24 * h * p + 28 * p ^ 2 + d_br * (17 * h + 30 * p) + 6 * d_br ^ 2) +
      r ^ 3 * (16 * h + 32 * p + 20 * d_br) + 16 * r ^ 4
    have hg : 0 ≤ g_γ := by dsimp only [g_γ]; clear_value r d_br p h; positivity
    have hid : γ = g_γ := by
      let R := 2 * r + d_br + p; let ONE := 3 * R + h; let T := ONE - R; let V := 2 * T - ONE
      let B := r + d_br; let C := r + d_br + p; let SS := ONE - B - C
      calc γ = T * (V * R ^ 2 - SS * B * C) := by
            dsimp only [SS, V, T, ONE, R, B, C, γ, S]
            rw [hv_eq, ht_eq, hone_eq, hu_eq, hc_eq, hb_eq]
        _ = g_γ := by
            dsimp only [g_γ, SS, V, T, ONE, R, B, C]
            clear_value r d_br p h; ring
    linarith
  have hdisc : 0 ≤ 4 * α * γ - β ^ 2 := by
    have hs0 := c5bDisc_s0_nn hr hd_br hp hh
    have hs1 := c5bDisc_s1_nn hr hd_br hp hh
    have hs2 := c5bDisc_s2_nn hr hd_br hp hh
    have hid : 4 * α * γ - β ^ 2 =
        c5bDisc_s0 r d_br p h + c5bDisc_s1 r d_br p h + c5bDisc_s2 r d_br p h := by
      let R := 2 * r + d_br + p; let ONE := 3 * R + h; let T := ONE - R; let V := 2 * T - ONE
      let B := r + d_br; let C := r + d_br + p; let SS := ONE - B - C
      let AL := (T - SS) * V * R ^ 2 + SS * V * (R - B) * (R - C)
      let GA := T * (V * R ^ 2 - SS * B * C)
      let BE := (2 * T - SS) * (2 * V * R ^ 2 - SS * B * C) +
          SS * (2 * V - SS) * (R - B) * (R - C) - T * V * R ^ 2 - AL - GA
      calc 4 * α * γ - β ^ 2 = 4 * AL * GA - BE ^ 2 := by
            dsimp only [AL, GA, BE, SS, V, T, ONE, R, B, C, α, β, γ, S]
            rw [hv_eq, ht_eq, hone_eq, hu_eq, hc_eq, hb_eq]
        _ = _ := by
            dsimp only [AL, GA, BE, SS, V, T, ONE, R, B, C]
            unfold c5bDisc_s0 c5bDisc_s1 c5bDisc_s2
            clear_value r d_br p h; ring
    linarith
  have hq := quad_nonneg_of_disc_nonneg (p := a) (q := d) hα hγ hdisc
  have hform : c5bForm t b c a d = α * d ^ 2 + β * (a * d) + γ * a ^ 2 := by
    unfold c5bForm; dsimp only [α, β, γ, v, u, S]; rw [← had]; ring
  rw [hform]; exact hq

private lemma curve5b_hi_sorted {μ : Fin 4 → ℝ} {t : ℝ} (ht_23 : 2 / 3 ≤ t) (ht1 : t < 1)
    (hge : 1 - μ 1 - μ 2 ≤ t) (h12 : μ 1 ≤ μ 2) (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ_le : μ 0 ≤ 2 * t - 1 ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    samuelsQSubset μ {1, 2} ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
        μ ![2 * t - 1, 1 - t, 1 - t, t] := by
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha0 : 0 ≤ a := hμ0 0; have hb0 : 0 ≤ b := hμ0 1
  have hc0 : 0 ≤ c := hμ0 2; have hd0 : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  have ht_pos : 0 < t := by linarith
  have hv_pos : 0 < 2 * t - 1 := by linarith
  have hu_pos : 0 < 1 - t := by linarith
  have hS_pos : 0 < 1 - b - c := by dsimp only [a, b, c, d] at *; linarith
  rw [clutterProb_c45_eq, samuelsQSubset_def]
  have hc_s : univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} := by decide
  rw [hc_s, prod_pair (by decide), sum_pair (by decide)]
  have hw0 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 2 * t - 1 := rfl
  have hw1 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
  have hw2 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
  have hw3 : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
  rw [hw0, hw1, hw2, hw3]
  have hd_0 : 0 ≤ c5bForm t b c a 0 := by
    have hfac : c5bForm t b c a 0 =
        t * a * (1 - b - c) *
          ((2 * t - 1 - b) * ((1 - t) ^ 2 - b * c) + b * (1 - t - c) ^ 2) := by
      unfold c5bForm; ring
    have hbc_u2 : b * c ≤ (1 - t) ^ 2 := by
      rw [sq]; exact mul_le_mul hμ_le.2.1 hμ_le.2.2.1 hc0 hu_pos.le
    have hvb : 0 ≤ 2 * t - 1 - b := by linarith [hμ_le.2.1]
    have hu2bc : 0 ≤ (1 - t) ^ 2 - b * c := by linarith
    rw [hfac]; clear_value a b c d; positivity
  have hd_hi : 0 ≤ c5bForm t b c a (1 - b - c - a) :=
    c5bForm_sum_nonneg ht_23 hge h12 hμ_le.2.2.1 (by ring)
  let L₀ := c5bForm t b c a 0
  let L₁ := c5bForm t b c a 1 - L₀
  have hlin : ∀ z, c5bForm t b c a z = L₀ + L₁ * z := fun z ↦ by
    dsimp only [L₀, L₁, c5bForm]; ring
  have hform_nn : 0 ≤ c5bForm t b c a d := by
    rw [hlin d]
    exact affine_nonneg_of_endpoints (b := 1 - b - c - a) hd0 (by linarith)
      (by rw [← hlin 0]; exact hd_0) (by rw [← hlin (1 - b - c - a)]; exact hd_hi)
  have hdenom_pos : 0 < t * (2 * t - 1) * (1 - t) ^ 2 * (1 - b - c) ^ 2 := by
    clear_value a b c d; positivity
  have hrel : ((1 - d / t) * (1 - (a / (2 * t - 1)) * (b / (1 - t)) * (c / (1 - t))) +
        (d / t) * (1 - a / (2 * t - 1)) * (1 - b / (1 - t)) * (1 - c / (1 - t))) -
      (1 - a / (1 - (b + c))) * (1 - d / (1 - (b + c))) =
      c5bForm t b c a d / (t * (2 * t - 1) * (1 - t) ^ 2 * (1 - b - c) ^ 2) := by
    have hid : ∀ {v u S : ℝ}, t ≠ 0 → v ≠ 0 → u ≠ 0 → S ≠ 0 →
        ((1 - d / t) * (1 - (a / v) * (b / u) * (c / u)) +
          (d / t) * (1 - a / v) * (1 - b / u) * (1 - c / u)) - (1 - a / S) * (1 - d / S) =
          (((t - d) * (v * u ^ 2 - a * b * c) + d * (v - a) * (u - b) * (u - c)) * S ^ 2 -
            t * v * u ^ 2 * (S - a) * (S - d)) / (t * v * u ^ 2 * S ^ 2) := by
      intro v u S _ _ _ _
      field_simp
    have hS2 : 1 - (b + c) = 1 - b - c := by ring
    rw [hS2]
    exact hid ht_pos.ne' hv_pos.ne' hu_pos.ne' hS_pos.ne'
  have hdiv_nn := div_nonneg hform_nn hdenom_pos.le
  dsimp only [a, b, c, d] at hrel; linarith

private lemma curve5b_lo_left_endpoint {μ : Fin 4 → ℝ} (hμ0 : ∀ i, 0 ≤ μ i)
    (h12 : μ 1 ≤ μ 2) (hbc_lt : max (2 / 3 : ℝ) (max ((1 + μ 0) / 2) (μ 3)) < 1 - μ 1 - μ 2)
    (hsum : ∑ i, μ i < 1) :
    let t_lo := max (2 / 3 : ℝ) (max ((1 + μ 0) / 2) (μ 3))
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
          μ ![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] := by
  intro t_lo
  let a := μ 0; let b := μ 1; let c := μ 2; let d := μ 3
  have ha0 : 0 ≤ a := hμ0 0; have hb0 : 0 ≤ b := hμ0 1
  have hc0 : 0 ≤ c := hμ0 2; have hd0 : 0 ≤ d := hμ0 3
  have hsum4 : a + b + c + d < 1 := by simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum
  dsimp only [t_lo]
  rcases max_cases (2 / 3 : ℝ) (max ((1 + a) / 2) d) with ⟨hEq, hle⟩ | ⟨hEq, hle⟩
  · rw [hEq]
    have hvec : (![2 * (2 / 3 : ℝ) - 1, 1 - 2 / 3, 1 - 2 / 3, 2 / 3] : Fin 4 → ℝ) =
        ![1 - 2 / 3, 1 - 2 / 3, 1 - 2 / 3, 2 / 3] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> norm_num
    rw [hvec]
    have ha_th : a ≤ 1 / 3 := by have := (le_max_left _ _).trans hle; linarith
    have hd_23 : d ≤ 2 / 3 := (le_max_right _ _).trans hle
    have hc_th : c ≤ 1 / 3 := by
      have : 2 / 3 < 1 - b - c := by
        have hM := le_max_left (2 / 3 : ℝ) (max ((1 + a) / 2) d); linarith [hbc_lt]
      linarith
    exact curve5a_bound (by norm_num) le_rfl hμ0
      ⟨by linarith, by linarith, by linarith, hd_23⟩ hsum
  · rw [hEq]
    rcases max_cases ((1 + a) / 2) d with ⟨hM, hda⟩ | ⟨hM, had⟩
    · rw [hM] at hle ⊢
      refine ⟨{0}, by decide, ?_⟩
      rw [clutterProb_c45_eq, samuelsQSubset_def]
      have hc_s : univ \ ({0} : Finset (Fin 4)) = {1, 2, 3} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![2 * ((1 + a) / 2) - 1, 1 - (1 + a) / 2, 1 - (1 + a) / 2, (1 + a) / 2] :
          Fin 4 → ℝ) 0 = 2 * ((1 + a) / 2) - 1 := rfl
      have hw1 : (![2 * ((1 + a) / 2) - 1, 1 - (1 + a) / 2, 1 - (1 + a) / 2, (1 + a) / 2] :
          Fin 4 → ℝ) 1 = 1 - (1 + a) / 2 := rfl
      have hw2 : (![2 * ((1 + a) / 2) - 1, 1 - (1 + a) / 2, 1 - (1 + a) / 2, (1 + a) / 2] :
          Fin 4 → ℝ) 2 = 1 - (1 + a) / 2 := rfl
      have hw3 : (![2 * ((1 + a) / 2) - 1, 1 - (1 + a) / 2, 1 - (1 + a) / 2, (1 + a) / 2] :
          Fin 4 → ℝ) 3 = (1 + a) / 2 := rfl
      rw [hw0, hw1, hw2, hw3]
      have ha_th : 1 / 3 ≤ a := by linarith
      have ha_pos : 0 < a := by linarith
      have h1a_lt : (1 + a) / 2 < 1 - b - c := by
        have := (le_max_left ((1 + a) / 2) d).trans (le_max_right (2 / 3 : ℝ) _)
        linarith [hbc_lt]
      have h1a_pos : 0 < 1 - a := by linarith
      have h2bc : 2 * (b + c) ≤ 1 - a := by linarith
      have hv_eq : 2 * ((1 + a) / 2) - 1 = μ 0 := by dsimp only [a]; ring
      have hu_eq : 1 - (1 + a) / 2 = (1 - a) / 2 := by ring
      rw [hv_eq, div_self ha_pos.ne', hu_eq]
      have h1mu0_pos : 0 < 1 - μ 0 := h1a_pos
      have hd_fac : 1 - μ 3 / (1 - μ 0) ≤ 1 - μ 3 / ((1 + a) / 2) :=
        sub_le_sub_left
          (div_le_div_of_nonneg_left hd0 h1mu0_pos (by dsimp only [a] at ha_th ⊢; linarith)) 1
      have hd_nn : 0 ≤ 1 - μ 3 / (1 - μ 0) :=
        sub_nonneg.mpr ((div_le_one h1mu0_pos).mpr (by dsimp only [a, b, c, d] at *; linarith))
      have hbc_fac : (1 - μ 1 / (1 - μ 0)) * (1 - μ 2 / (1 - μ 0)) ≤
          1 - 1 * (μ 1 / ((1 - a) / 2)) * (μ 2 / ((1 - a) / 2)) := by
        have hid : (1 - 1 * (b / ((1 - a) / 2)) * (c / ((1 - a) / 2))) -
            (1 - b / (1 - a)) * (1 - c / (1 - a)) =
            ((b + c) * (1 - a - 2 * (b + c)) + (5 / 4 : ℝ) * (b - c) ^ 2 +
              (3 / 4 : ℝ) * (b + c) ^ 2) / (1 - a) ^ 2 := by
          have := h1a_pos.ne'; field_simp; ring
        have hsub : 0 ≤ 1 - a - 2 * (b + c) := by linarith
        have hnn : 0 ≤ ((b + c) * (1 - a - 2 * (b + c)) + (5 / 4 : ℝ) * (b - c) ^ 2 +
            (3 / 4 : ℝ) * (b + c) ^ 2) / (1 - a) ^ 2 := by
          clear_value a b c d; positivity
        dsimp only [a, b, c] at hid; linarith
      have hrhs : (1 - μ 3 / ((1 + a) / 2)) *
          (1 - 1 * (μ 1 / ((1 - a) / 2)) * (μ 2 / ((1 - a) / 2))) +
          (μ 3 / ((1 + a) / 2)) * (1 - 1) * (1 - μ 1 / ((1 - a) / 2)) *
            (1 - μ 2 / ((1 - a) / 2)) =
          ((1 - 1 * (μ 1 / ((1 - a) / 2)) * (μ 2 / ((1 - a) / 2))) *
            (1 - μ 3 / ((1 + a) / 2))) := by ring
      have hb_le1 : 0 ≤ 1 - μ 1 / (1 - μ 0) :=
        sub_nonneg.mpr ((div_le_one h1mu0_pos).mpr (by dsimp only [a, b, c, d] at *; linarith))
      have hc_le1 : 0 ≤ 1 - μ 2 / (1 - μ 0) :=
        sub_nonneg.mpr ((div_le_one h1mu0_pos).mpr (by dsimp only [a, b, c, d] at *; linarith))
      rw [← mul_assoc, hrhs]
      exact mul_le_mul hbc_fac hd_fac hd_nn ((mul_nonneg hb_le1 hc_le1).trans hbc_fac)
    · rw [hM] at hle ⊢
      refine ⟨{3}, by decide, ?_⟩
      rw [clutterProb_c45_eq, samuelsQSubset_def]
      have hc_s : univ \ ({3} : Finset (Fin 4)) = {0, 1, 2} := by decide
      rw [hc_s, prod_insert (by decide), prod_pair (by decide), sum_singleton]
      have hw0 : (![2 * d - 1, 1 - d, 1 - d, d] : Fin 4 → ℝ) 0 = 2 * d - 1 := rfl
      have hw1 : (![2 * d - 1, 1 - d, 1 - d, d] : Fin 4 → ℝ) 1 = 1 - d := rfl
      have hw2 : (![2 * d - 1, 1 - d, 1 - d, d] : Fin 4 → ℝ) 2 = 1 - d := rfl
      have hw3 : (![2 * d - 1, 1 - d, 1 - d, d] : Fin 4 → ℝ) 3 = d := rfl
      rw [hw0, hw1, hw2, hw3]
      have hd_pos : 0 < d := by linarith
      have h1d_pos : 0 < 1 - d := by linarith
      dsimp only [d] at hle ⊢
      rw [div_self hd_pos.ne']
      have ha_fac : 1 - μ 0 / (1 - μ 3) ≤ 1 - μ 0 / (2 * μ 3 - 1) :=
        sub_le_sub_left (div_le_div_of_nonneg_left ha0 h1d_pos (by linarith)) 1
      have h12_nn : 0 ≤ (1 - μ 1 / (1 - μ 3)) * (1 - μ 2 / (1 - μ 3)) :=
        mul_nonneg (sub_nonneg.mpr ((div_le_one h1d_pos).mpr (by linarith)))
          (sub_nonneg.mpr ((div_le_one h1d_pos).mpr (by linarith)))
      have hrhs : (1 - 1) * (1 - (μ 0 / (2 * μ 3 - 1)) * (μ 1 / (1 - μ 3)) * (μ 2 / (1 - μ 3))) +
          1 * (1 - μ 0 / (2 * μ 3 - 1)) * (1 - μ 1 / (1 - μ 3)) * (1 - μ 2 / (1 - μ 3)) =
          (1 - μ 0 / (2 * μ 3 - 1)) * ((1 - μ 1 / (1 - μ 3)) * (1 - μ 2 / (1 - μ 3))) := by ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right ha_fac h12_nn

private lemma curve5b_lo_u_d2_nonneg {a b c d u : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hsum : a + b + c + d < 1) (hsu : b + c ≤ u) :
    let s := b + c
    let p := b * c
    let Bu₁ := 2 * a * p + d * (s - p - a * s)
    let Bu₂ := p * (a - d)
    0 ≤ 2 * Bu₁ * u + 6 * Bu₂ := by
  intro s p Bu₁ Bu₂
  have hp_nn : 0 ≤ p := mul_nonneg hb0 hc0; have hs_nn : 0 ≤ s := add_nonneg hb0 hc0
  have hus : 0 ≤ u - s := sub_nonneg.mpr hsu; have hs1a_p : 0 ≤ s * (1 - a) - p := by
    have h1as : 0 ≤ 1 - a - s := by dsimp only [s]; linarith
    have hid : s * (1 - a) - p = s * (1 - a - s) + b ^ 2 + b * c + c ^ 2 := by
      dsimp only [s, p]; ring
    rw [hid]; positivity
  by_cases hda : d ≤ a
  · have hBu₁ : 0 ≤ Bu₁ := by
      have hid : Bu₁ = 2 * a * p + d * (s * (1 - a) - p) := by dsimp only [Bu₁]; ring
      rw [hid]; positivity
    have hBu₂ : 0 ≤ Bu₂ := mul_nonneg hp_nn (sub_nonneg.mpr hda)
    have hu0 : 0 ≤ u := hs_nn.trans hsu
    positivity
  · have h1a : 0 ≤ 1 - a := by linarith
    have hcore : 0 ≤ 2 * d * (1 - s - 4 * a) + 6 * a := by
      by_cases h4 : 0 ≤ 1 - s - 4 * a
      · positivity
      · have hd_le : d ≤ 1 - a - s := by dsimp only [s]; linarith
        have hge : 2 * (1 - a - s) * (1 - s - 4 * a) + 6 * a ≤
            2 * d * (1 - s - 4 * a) + 6 * a := by nlinarith
        have hid : 2 * (1 - a - s) * (1 - s - 4 * a) + 6 * a =
            2 * (1 - s - a) ^ 2 + 6 * a ^ 2 + 6 * a * s := by ring
        have hnn : 0 ≤ 2 * (1 - a - s) * (1 - s - 4 * a) + 6 * a := by rw [hid]; positivity
        linarith
    have hexp : 2 * Bu₁ * u + 6 * Bu₂ =
        4 * a * p * u + 2 * d * (s * (1 - a) - p) * (u - s) +
          2 * d * (1 - a) * (b - c) ^ 2 + p * (2 * d * (1 - s - 4 * a) + 6 * a) := by
      dsimp only [Bu₁, Bu₂, s, p]; ring
    have hu0 : 0 ≤ u := hs_nn.trans hsu
    rw [hexp]; positivity

private lemma curve5b_zero_bc_mono {m : Fin 4 → ℝ} {t_lo t : ℝ} (hb0 : m 1 = 0) (hc0 : m 2 = 0)
    (hm0 : ∀ i, 0 ≤ m i) (htlo_23 : 2 / 3 ≤ t_lo) (ht_ge : t_lo ≤ t) :
    clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) m
        ![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] ≤
      clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) m
        ![2 * t - 1, 1 - t, 1 - t, t] := by
  rw [clutterProb_c45_eq, clutterProb_c45_eq]
  have hw0_l : (![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] : Fin 4 → ℝ) 0 = 2 * t_lo - 1 := rfl
  have hw1_l : (![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] : Fin 4 → ℝ) 1 = 1 - t_lo := rfl
  have hw2_l : (![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] : Fin 4 → ℝ) 2 = 1 - t_lo := rfl
  have hw3_l : (![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo] : Fin 4 → ℝ) 3 = t_lo := rfl
  have hw0_t : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 0 = 2 * t - 1 := rfl
  have hw1_t : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 1 = 1 - t := rfl
  have hw2_t : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 2 = 1 - t := rfl
  have hw3_t : (![2 * t - 1, 1 - t, 1 - t, t] : Fin 4 → ℝ) 3 = t := rfl
  rw [hw0_l, hw1_l, hw2_l, hw3_l, hw0_t, hw1_t, hw2_t, hw3_t, hb0, hc0]
  have hvlo_pos : 0 < 2 * t_lo - 1 := by linarith
  have htlo_pos : 0 < t_lo := by linarith
  have ht_pos : 0 < t := by linarith
  have hv_pos : 0 < 2 * t - 1 := by linarith
  have hdiv : (m 0 * m 3) / (t * (2 * t - 1)) ≤ (m 0 * m 3) / (t_lo * (2 * t_lo - 1)) :=
    div_le_div_of_nonneg_left (mul_nonneg (hm0 0) (hm0 3)) (mul_pos htlo_pos hvlo_pos)
      (mul_le_mul ht_ge (by linarith) hvlo_pos.le ht_pos.le)
  have hid1 : (1 - m 3 / t_lo) * (1 - (m 0 / (2 * t_lo - 1)) * (0 / (1 - t_lo)) *
        (0 / (1 - t_lo))) + (m 3 / t_lo) * (1 - m 0 / (2 * t_lo - 1)) * (1 - 0 / (1 - t_lo)) *
        (1 - 0 / (1 - t_lo)) = 1 - (m 0 * m 3) / (t_lo * (2 * t_lo - 1)) := by
    have := htlo_pos.ne'; have := hvlo_pos.ne'; field_simp; ring
  have hid2 : (1 - m 3 / t) * (1 - (m 0 / (2 * t - 1)) * (0 / (1 - t)) *
        (0 / (1 - t))) + (m 3 / t) * (1 - m 0 / (2 * t - 1)) * (1 - 0 / (1 - t)) *
        (1 - 0 / (1 - t)) = 1 - (m 0 * m 3) / (t * (2 * t - 1)) := by
    have := ht_pos.ne'; have := hv_pos.ne'; field_simp; ring
  linarith

private lemma curve5b_sorted {m : Fin 4 → ℝ} {t : ℝ} (ht_23 : 2 / 3 ≤ t) (ht1 : t < 1)
    (h12 : m 1 ≤ m 2) (hm0 : ∀ i, 0 ≤ m i)
    (hm_le : m 0 ≤ 2 * t - 1 ∧ m 1 ≤ 1 - t ∧ m 2 ≤ 1 - t ∧ m 3 ≤ t)
    (hsum_m : ∑ i, m i < 1) :
    let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
    ∃ T' : Finset (Fin 4), #T' < 4 ∧
      samuelsQSubset m T' ≤ clutterProb C m ![2 * t - 1, 1 - t, 1 - t, t] := by
  intro C
  by_cases hge : 1 - m 1 - m 2 ≤ t
  · exact ⟨{1, 2}, by decide, curve5b_hi_sorted ht_23 ht1 hge h12 hm0 hm_le hsum_m⟩
  · push Not at hge
    let a := m 0; let b := m 1; let c := m 2; let d := m 3
    let t_lo := max (2 / 3 : ℝ) (max ((1 + a) / 2) d)
    have ht_ge_lo : t_lo ≤ t :=
      max_le ht_23 (max_le (by dsimp only [a]; linarith [hm_le.1]) hm_le.2.2.2)
    by_cases hbc0 : b + c = 0
    · rcases curve5b_lo_left_endpoint hm0 h12 (ht_ge_lo.trans_lt hge) hsum_m with ⟨T', hT', hle_l⟩
      exact ⟨T', hT', hle_l.trans (curve5b_zero_bc_mono
        (by dsimp only [b, c] at hbc0; linarith [hm0 1, hm0 2])
        (by dsimp only [b, c] at hbc0; linarith [hm0 1, hm0 2]) hm0 (le_max_left _ _) ht_ge_lo)⟩
    · let s := b + c; let p := b * c
      have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg (hm0 1) (hm0 2)) (Ne.symm hbc0)
      let Av := a * (4 * p + 2 * d * (1 - 2 * s))
      let Ax := d * (s - p - a * (1 - s))
      let Bu₁ := 2 * a * p + d * (s - p - a * s)
      let Bu₂ := p * (a - d)
      have hs_th : s ≤ 1 / 3 := by dsimp only [s]; linarith
      have hAv_nn : 0 ≤ Av := by
        have h12s : 0 ≤ 1 - 2 * s := by linarith
        have hp_nn : 0 ≤ p := mul_nonneg (hm0 1) (hm0 2)
        have ha_nn : 0 ≤ a := hm0 0; have hd_nn : 0 ≤ d := hm0 3
        dsimp only [Av]; positivity
      have h8Av_2Ax : 0 ≤ 8 * Av + 2 * Ax := by
        have hsp : 0 ≤ s - p := by
          have hc1 : 0 ≤ 1 - c := by
            dsimp only [c]; have := Fin.sum_univ_four m; linarith [hm0 0, hm0 1, hm0 3]
          have : s - p = b * (1 - c) + c := by dsimp only [s, p]; ring
          have hb_nn : 0 ≤ b := hm0 1; have hc_nn : 0 ≤ c := hm0 2
          rw [this]; positivity
        have h14_30 : 0 ≤ 14 - 30 * s := by linarith
        have hid : 8 * Av + 2 * Ax = 32 * a * p + 2 * d * (s - p) + d * a * (14 - 30 * s) := by
          dsimp only [Av, Ax]; ring
        have hp_nn : 0 ≤ p := mul_nonneg (hm0 1) (hm0 2)
        have ha_nn : 0 ≤ a := hm0 0; have hd_nn : 0 ≤ d := hm0 3
        rw [hid]; positivity
      have ht_le_hi : t ≤ 1 - s := by dsimp only [s, b, c]; linarith
      have hpf : ∀ x ∈ Set.Icc t_lo (1 - s),
          clutterProb C m ![2 * x - 1, 1 - x, 1 - x, x] =
            1 - invPowTerm Av 0 0 2 (-1) x - invPowTerm Ax 0 0 1 0 x -
              invPowTerm Bu₁ Bu₂ 0 (-1) 1 x := by
        intro x hx
        have hx_23 : 2 / 3 ≤ x := (le_max_left _ _).trans hx.1
        have hv_pos : 0 < 2 * x - 1 := by linarith
        have hx_pos : 0 < x := by linarith
        have hu_pos : 0 < 1 - x := by linarith [hx.2]
        have := hv_pos.ne'; have := hx_pos.ne'; have := hu_pos.ne'
        rw [clutterProb_c45_eq, invPowTerm_def, invPowTerm_def, invPowTerm_def]
        have hw0 : (![2 * x - 1, 1 - x, 1 - x, x] : Fin 4 → ℝ) 0 = 2 * x - 1 := rfl
        have hw1 : (![2 * x - 1, 1 - x, 1 - x, x] : Fin 4 → ℝ) 1 = 1 - x := rfl
        have hw2 : (![2 * x - 1, 1 - x, 1 - x, x] : Fin 4 → ℝ) 2 = 1 - x := rfl
        have hw3 : (![2 * x - 1, 1 - x, 1 - x, x] : Fin 4 → ℝ) 3 = x := rfl
        rw [hw0, hw1, hw2, hw3]
        have hv_ne : 2 * x - 1 ≠ 0 := hv_pos.ne'
        have hx_ne : x ≠ 0 := hx_pos.ne'
        have hu_ne : 1 - x ≠ 0 := hu_pos.ne'
        have hv_rw : 2 * x + -1 = 2 * x - 1 := by ring
        have hx_rw : 1 * x + 0 = x := by ring
        have hu_rw : -1 * x + 1 = 1 - x := by ring
        rw [hv_rw, hx_rw, hu_rw]; simp only [zero_div, add_zero]
        have hid : ∀ {v u : ℝ}, x ≠ 0 → v ≠ 0 → u ≠ 0 → v = 2 * x - 1 → u = 1 - x →
            (1 - d / x) * (1 - a / v * (b / u) * (c / u)) +
              d / x * (1 - a / v) * (1 - b / u) * (1 - c / u) =
              1 - Av / v - Ax / x - (Bu₁ / u + Bu₂ / u ^ 2) := by
          intro v u _ _ _ hv_eq hu_eq
          field_simp
          rw [hv_eq, hu_eq]
          dsimp only [a, b, c, d, Av, Ax, Bu₁, Bu₂, s, p]
          ring
        exact hid hx_ne hv_ne hu_ne rfl rfl
      have hd2 : ∀ x ∈ Set.Icc t_lo (1 - s),
          0 ≤ invPowTerm'' Av 0 0 2 (-1) x + invPowTerm'' Ax 0 0 1 0 x +
            invPowTerm'' Bu₁ Bu₂ 0 (-1) 1 x := by
        intro x hx
        have hx_23 : 2 / 3 ≤ x := (le_max_left _ _).trans hx.1
        have hx_lt1 : x < 1 := by linarith [hx.2]
        let v := 2 * x - 1; let u := 1 - x
        have hv_pos : 0 < v := by dsimp only [v]; linarith
        have hx_pos : 0 < x := by linarith
        have hu_ge_s : s ≤ u := by dsimp only [u]; linarith [hx.2]
        have hu_pos : 0 < u := hs_pos.trans_le hu_ge_s
        rw [invPowTerm''_def, invPowTerm''_def, invPowTerm''_def]
        have h1 : 2 * x + -1 = v := by dsimp only [v]; ring
        have h2 : 1 * x + 0 = x := by ring
        have h3 : -1 * x + 1 = u := by dsimp only [u]; ring
        rw [h1, h2, h3]
        have hv_le_x : v ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hv_pos.le (by dsimp only [v]; linarith) 3
        have hv_div : 1 / x ^ 3 ≤ 1 / v ^ 3 := one_div_le_one_div_of_le (pow_pos hv_pos 3) hv_le_x
        have hvx_nn : 0 ≤ 2 ^ 2 * (2 * Av * v ^ 2 + 6 * 0 * v + 12 * 0) / v ^ 5 +
            1 ^ 2 * (2 * Ax * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 := by
          have hr1 : 2 ^ 2 * (2 * Av * v ^ 2 + 6 * 0 * v + 12 * 0) / v ^ 5 =
              8 * Av * (1 / v ^ 3) := by have := hv_pos.ne'; field_simp; ring
          have hr2 : 1 ^ 2 * (2 * Ax * x ^ 2 + 6 * 0 * x + 12 * 0) / x ^ 5 =
              2 * Ax * (1 / x ^ 3) := by have := hx_pos.ne'; field_simp; ring
          rw [hr1, hr2]
          have hstep : 8 * Av * (1 / x ^ 3) ≤ 8 * Av * (1 / v ^ 3) :=
            mul_le_mul_of_nonneg_left hv_div (by linarith)
          have hsum_nn : 0 ≤ (8 * Av + 2 * Ax) * (1 / x ^ 3) :=
            mul_nonneg h8Av_2Ax (by positivity)
          linarith
        have hsum_m4 : a + b + c + d < 1 := by
          simpa [a, b, c, d, Fin.sum_univ_four, add_assoc] using hsum_m
        have hu_d2 := curve5b_lo_u_d2_nonneg (hm0 0) (hm0 1) (hm0 2) (hm0 3) hsum_m4 hu_ge_s
        dsimp only at hu_d2
        have hu_term : 0 ≤ (-1) ^ 2 * (2 * Bu₁ * u ^ 2 + 6 * Bu₂ * u + 12 * 0) / u ^ 5 := by
          have hnum : (-1) ^ 2 * (2 * Bu₁ * u ^ 2 + 6 * Bu₂ * u + 12 * 0) =
              u * (2 * Bu₁ * u + 6 * Bu₂) := by ring
          rw [hnum]; exact div_nonneg (mul_nonneg hu_pos.le hu_d2) (pow_pos hu_pos 5).le
        linarith
      have hconc := min_le_one_sub_three_invPowTerm
        (A₁ := Av) (A₂ := 0) (A₃ := 0) (α₁ := 2) (β₁ := -1)
        (B₁ := Ax) (B₂ := 0) (B₃ := 0) (α₂ := 1) (β₂ := 0)
        (C₁ := Bu₁) (C₂ := Bu₂) (C₃ := 0) (α₃ := -1) (β₃ := 1)
        ht_ge_lo ht_le_hi
        (fun x hx ↦ by have := (le_max_left (2 / 3 : ℝ) _).trans hx.1; linarith)
        (fun x hx ↦ by have := (le_max_left (2 / 3 : ℝ) _).trans hx.1; linarith)
        (fun x hx ↦ by linarith [hx.2]) hd2
      dsimp only at hconc
      rw [← hpf t_lo ⟨le_rfl, ht_ge_lo.trans ht_le_hi⟩,
        ← hpf (1 - s) ⟨ht_ge_lo.trans ht_le_hi, le_rfl⟩,
        ← hpf t ⟨ht_ge_lo, ht_le_hi⟩] at hconc
      rcases le_total (clutterProb C m ![2 * t_lo - 1, 1 - t_lo, 1 - t_lo, t_lo])
          (clutterProb C m ![2 * (1 - s) - 1, 1 - (1 - s), 1 - (1 - s), 1 - s]) with hle | hle
      · rw [min_eq_left hle] at hconc
        rcases curve5b_lo_left_endpoint hm0 h12 (ht_ge_lo.trans_lt hge) hsum_m with
          ⟨T', hT', hle_l⟩
        exact ⟨T', hT', hle_l.trans hconc⟩
      · rw [min_eq_right hle] at hconc
        have h1s_23 : 2 / 3 ≤ 1 - s := (le_max_left _ _).trans (ht_ge_lo.trans ht_le_hi)
        have ha_hi : m 0 ≤ 2 * (1 - s) - 1 := by
          have := ((le_max_left ((1 + a) / 2) d).trans (le_max_right (2 / 3 : ℝ) _)).trans
            (ht_ge_lo.trans ht_le_hi)
          dsimp only [a] at this; linarith
        have hd_hi : m 3 ≤ 1 - s :=
          ((le_max_right ((1 + a) / 2) d).trans (le_max_right (2 / 3 : ℝ) _)).trans
            (ht_ge_lo.trans ht_le_hi)
        refine ⟨{1, 2}, by decide, (curve5b_hi_sorted h1s_23 (by linarith)
          (by dsimp only [s, b, c]; linarith) h12 hm0
          ⟨ha_hi, by have := hm0 2; dsimp only [s, b, c]; linarith,
            by have := hm0 1; dsimp only [s, b, c]; linarith, hd_hi⟩ hsum_m).trans hconc⟩


/-- **Curve-5b Bound**: along `w = ![2 * t - 1, 1 - t, 1 - t, t]` (`t ∈ [2 / 3, 1)`) on
`C_{4.5}`, `clutterProb C_{4.5} μ w` is bounded below by `samuelsQSubset μ T` for some proper
subset `T`. -/
theorem curve5b_bound {μ : Fin 4 → ℝ} {t : ℝ} (ht_23 : 2 / 3 ≤ t) (ht1 : t < 1)
    (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ_le : μ 0 ≤ 2 * t - 1 ∧ μ 1 ≤ 1 - t ∧ μ 2 ≤ 1 - t ∧ μ 3 ≤ t)
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3})
          μ ![2 * t - 1, 1 - t, 1 - t, t] := by
  rcases exists_perm_fix03_sort12 μ with ⟨σ, hσ0, hσ3, h12, hC5_perm, _⟩
  let m := μ ∘ σ
  let C := univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}
  have hw_perm : ∀ x, (![2 * x - 1, 1 - x, 1 - x, x] : Fin 4 → ℝ) ∘ σ =
      ![2 * x - 1, 1 - x, 1 - x, x] := fun x ↦ by
    ext i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [hσ0]
    · have hne0 : σ 1 ≠ 0 := fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 1) with h | h | h | h <;>
        [contradiction; simp [h]; simp [h]; contradiction]
    · have hne0 : σ 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 2) with h | h | h | h <;>
        [contradiction; simp [h]; simp [h]; contradiction]
    · simp [hσ3]
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ hμ0 (σ i)
  have hm_le : m 0 ≤ 2 * t - 1 ∧ m 1 ≤ 1 - t ∧ m 2 ≤ 1 - t ∧ m 3 ≤ t := by
    refine ⟨by change μ (σ 0) ≤ 2 * t - 1; rw [hσ0]; exact hμ_le.1, ?_, ?_,
      by change μ (σ 3) ≤ t; rw [hσ3]; exact hμ_le.2.2.2⟩
    · have hne0 : σ 1 ≠ 0 := fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 1 ≠ 3 := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 1) with h | h | h | h <;>
        [contradiction; (change μ _ ≤ 1 - t; rw [h]; exact hμ_le.2.1);
          (change μ _ ≤ 1 - t; rw [h]; exact hμ_le.2.2.1); contradiction]
    · have hne0 : σ 2 ≠ 0 := fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (σ.injective (h.trans hσ0.symm))
      have hne3 : σ 2 ≠ 3 := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (σ.injective (h.trans hσ3.symm))
      rcases fin4_eq_cases (σ 2) with h | h | h | h <;>
        [contradiction; (change μ _ ≤ 1 - t; rw [h]; exact hμ_le.2.1);
          (change μ _ ≤ 1 - t; rw [h]; exact hμ_le.2.2.1); contradiction]
  have hsum_m : ∑ i, m i < 1 := by
    change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
  suffices h_m : ∃ T' : Finset (Fin 4), #T' < 4 ∧
      samuelsQSubset m T' ≤ clutterProb C m ![2 * t - 1, 1 - t, 1 - t, t] by
    rcases h_m with ⟨T', hT', hle'⟩
    have hcl := clutterProb_comp_perm C μ ![2 * t - 1, 1 - t, 1 - t, t] σ
    rw [hC5_perm, hw_perm t] at hcl
    rw [hcl, samuelsQSubset_comp_perm μ σ T'] at hle'
    exact ⟨T'.map σ.toEmbedding, by rwa [card_map], hle'⟩
  exact curve5b_sorted ht_23 ht1 h12 hm0 hm_le hsum_m
end Curve5b

end ProbabilityTheory
