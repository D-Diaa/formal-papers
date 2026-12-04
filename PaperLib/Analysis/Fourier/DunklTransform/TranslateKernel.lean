/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Rösler's One-Dimensional Dunkl Translation Kernel

Constructs the radial Gegenbauer product kernel `Real.dunklTranslateRadKernel` and Rösler's
one-dimensional Dunkl product kernel `Real.dunklTranslateKernel`, proves their symmetries,
support bounds, total-variation bound `≤ 4`, and unit integral against
`MeasureTheory.dunklMeasure1D k`.

## Main declarations

* `Real.dunklTranslateRadKernel`, `Real.dunklTranslateRadKernel_def`,
  `Real.integral_dunklTranslateRadKernel`: radial Gegenbauer product kernel and its unit mass
  against `MeasureTheory.dunklMeasure1D k` for `-1 / 2 < k`.
* `Real.dunklTranslateKernel`, `Real.dunklTranslateKernel_def`, `Real.dunklTranslateKernel_comm`,
  `Real.dunklTranslateKernel_neg_neg`, `Real.dunklTranslateKernel_neg_neg_left`,
  `Real.dunklTranslateKernel_neg_left`, `Real.dunklTranslateKernel_neg_right`,
  `Real.dunklTranslateKernel_support`, `Real.abs_dunklTranslateKernel_le`,
  `Real.integral_abs_dunklTranslateKernel_le`, `Real.integral_abs_dunklTranslateKernel_left_le`,
  `Real.integral_dunklTranslateKernel_eq_one`: Rösler's 1D Dunkl product kernel, its symmetries,
  support bounds, total-variation bound `≤ 4`, and unit integral.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Real

/-- Radial Gegenbauer product kernel `K_k(r, s, u)` on `(|r - s|, r + s)` for `r, s > 0`,
normalized so that `∫ u, dunklTranslateRadKernel k r s u ∂(dunklMeasure1D k) = 1` for `-1 / 2 < k`.
-/
def dunklTranslateRadKernel (k r s u : ℝ) : ℝ :=
  if |r - s| < u ∧ u < r + s ∧ 0 < r ∧ 0 < s then
    (2 ^ (k + 2) * Real.Gamma (k + 1) ^ 2 / (Real.sqrt π * Real.Gamma (k + 1 / 2))) *
      (((r + s) ^ 2 - u ^ 2) * (u ^ 2 - (r - s) ^ 2)) ^ (k - 1 / 2) /
        (2 * r * s * u) ^ (2 * k)
  else 0

/-- Definitional unfolding of `Real.dunklTranslateRadKernel`. -/
theorem dunklTranslateRadKernel_def (k r s u : ℝ) :
    dunklTranslateRadKernel k r s u =
      if |r - s| < u ∧ u < r + s ∧ 0 < r ∧ 0 < s then
        (2 ^ (k + 2) * Real.Gamma (k + 1) ^ 2 / (Real.sqrt π * Real.Gamma (k + 1 / 2))) *
          (((r + s) ^ 2 - u ^ 2) * (u ^ 2 - (r - s) ^ 2)) ^ (k - 1 / 2) /
            (2 * r * s * u) ^ (2 * k)
      else 0 := rfl

private lemma dunklTranslateRadKernel_cond_perm (r s u : ℝ) :
    (|r - s| < u ∧ u < r + s ∧ 0 < r ∧ 0 < s) ↔
      (|r - u| < s ∧ s < r + u ∧ 0 < r ∧ 0 < u) := by
  constructor <;> rintro ⟨h1, h2, hr, h⟩ <;> obtain ⟨h1a, h1b⟩ := abs_sub_lt_iff.mp h1 <;>
    exact ⟨abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩, by linarith, hr,
      lt_of_le_of_lt (abs_nonneg _) h1⟩

private lemma dunklTranslateRadKernel_symm (k r s u : ℝ) :
    dunklTranslateRadKernel k r s u = dunklTranslateRadKernel k s r u := by
  simp only [dunklTranslateRadKernel_def]
  split_ifs with h1 h2 h2
  · rw [show ((r + s) ^ 2 - u ^ 2) * (u ^ 2 - (r - s) ^ 2) =
        ((s + r) ^ 2 - u ^ 2) * (u ^ 2 - (s - r) ^ 2) by ring,
      show 2 * r * s * u = 2 * s * r * u by ring]
  · exact absurd ⟨by simpa [abs_sub_comm] using h1.1, by simpa [add_comm] using h1.2.1,
      h1.2.2.2, h1.2.2.1⟩ h2
  · exact absurd ⟨by simpa [abs_sub_comm] using h2.1, by simpa [add_comm] using h2.2.1,
      h2.2.2.2, h2.2.2.1⟩ h1
  · rfl

private lemma dunklTranslateRadKernel_perm (k r s u : ℝ) :
    dunklTranslateRadKernel k r s u = dunklTranslateRadKernel k r u s := by
  simp only [dunklTranslateRadKernel_def]
  split_ifs with h1 h2 h2
  · rw [show ((r + s) ^ 2 - u ^ 2) * (u ^ 2 - (r - s) ^ 2) =
        ((r + u) ^ 2 - s ^ 2) * (s ^ 2 - (r - u) ^ 2) by ring,
      show 2 * r * s * u = 2 * r * u * s by ring]
  · exact absurd ((dunklTranslateRadKernel_cond_perm r s u).mp h1) h2
  · exact absurd ((dunklTranslateRadKernel_cond_perm r s u).mpr h2) h1
  · rfl

/-- Nonnegativity of `Real.dunklTranslateRadKernel` for `-1 / 2 ≤ k`. -/
theorem dunklTranslateRadKernel_nonneg {k : ℝ} (hk : -1 / 2 ≤ k) (r s u : ℝ) :
    0 ≤ dunklTranslateRadKernel k r s u := by
  rw [dunklTranslateRadKernel_def]; split_ifs with h
  · rcases h with ⟨h1, h2, hr, hs⟩
    have hu : 0 < u := lt_of_le_of_lt (abs_nonneg _) h1
    have hsq1 : u ^ 2 < (r + s) ^ 2 := sq_lt_sq' (by linarith) h2
    have hsq2 : (r - s) ^ 2 < u ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (r - s)]) h1
    have hpoly : 0 ≤ ((r + s) ^ 2 - u ^ 2) * (u ^ 2 - (r - s) ^ 2) := by nlinarith
    have hΓ1 : 0 ≤ Real.Gamma (k + 1) ^ 2 := sq_nonneg _
    have hΓ2 : 0 ≤ Real.Gamma (k + 1 / 2) := Real.Gamma_nonneg_of_nonneg (by linarith)
    positivity
  · exact le_rfl

private lemma measurable_dunklTranslateRadKernel (k : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ dunklTranslateRadKernel k p.1 p.2.1 p.2.2 := by
  simp only [dunklTranslateRadKernel_def]
  have hp1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have hp2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hp3 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have hcond : MeasurableSet {p : ℝ × ℝ × ℝ |
      |p.1 - p.2.1| < p.2.2 ∧ p.2.2 < p.1 + p.2.1 ∧ 0 < p.1 ∧ 0 < p.2.1} :=
    (measurableSet_lt (continuous_abs.measurable.comp (hp1.sub hp2)) hp3).inter
      ((measurableSet_lt hp3 (hp1.add hp2)).inter
        ((measurableSet_lt measurable_const hp1).inter (measurableSet_lt measurable_const hp2)))
  refine Measurable.ite hcond ?_ measurable_const
  exact ((measurable_const.mul
    ((((hp1.add hp2).pow_const 2 |>.sub (hp3.pow_const 2)).mul
      ((hp3.pow_const 2).sub ((hp1.sub hp2).pow_const 2))).pow_const (k - 1 / 2))).div
    ((((hp1.const_mul 2).mul hp2).mul hp3).pow_const (2 * k)))

/-- Rösler's one-dimensional Dunkl product kernel `W_k(x, y, w)` for `k > -1 / 2` and
`x, y, w ∈ ℝ`. -/
def dunklTranslateKernel (k x y w : ℝ) : ℝ :=
  if x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 then
    dunklTranslateRadKernel k |x| |y| |w| *
      ((1 - (x ^ 2 + y ^ 2 - w ^ 2) / (2 * x * y) +
        (w ^ 2 + x ^ 2 - y ^ 2) / (2 * w * x) +
        (w ^ 2 + y ^ 2 - x ^ 2) / (2 * w * y)) / 2)
  else 0

/-- Definitional unfolding of `Real.dunklTranslateKernel`. -/
theorem dunklTranslateKernel_def (k x y w : ℝ) :
    dunklTranslateKernel k x y w =
      if x ≠ 0 ∧ y ≠ 0 ∧ w ≠ 0 then
        dunklTranslateRadKernel k |x| |y| |w| *
          ((1 - (x ^ 2 + y ^ 2 - w ^ 2) / (2 * x * y) +
            (w ^ 2 + x ^ 2 - y ^ 2) / (2 * w * x) +
            (w ^ 2 + y ^ 2 - x ^ 2) / (2 * w * y)) / 2)
      else 0 := rfl

/-- Joint measurability of `Real.dunklTranslateKernel k`. -/
theorem measurable_dunklTranslateKernel (k : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ dunklTranslateKernel k p.1 p.2.1 p.2.2 := by
  simp only [dunklTranslateKernel_def]
  have hp1 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have hp2 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hp3 : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.2 := measurable_snd.comp measurable_snd
  have ha1 : Measurable fun p : ℝ × ℝ × ℝ ↦ |p.1| := continuous_abs.measurable.comp hp1
  have ha2 : Measurable fun p : ℝ × ℝ × ℝ ↦ |p.2.1| := continuous_abs.measurable.comp hp2
  have ha3 : Measurable fun p : ℝ × ℝ × ℝ ↦ |p.2.2| := continuous_abs.measurable.comp hp3
  have hrad := (measurable_dunklTranslateRadKernel k).comp (ha1.prodMk (ha2.prodMk ha3))
  have hang : Measurable fun p : ℝ × ℝ × ℝ ↦
      (1 - (p.1 ^ 2 + p.2.1 ^ 2 - p.2.2 ^ 2) / (2 * p.1 * p.2.1) +
        (p.2.2 ^ 2 + p.1 ^ 2 - p.2.1 ^ 2) / (2 * p.2.2 * p.1) +
        (p.2.2 ^ 2 + p.2.1 ^ 2 - p.1 ^ 2) / (2 * p.2.2 * p.2.1)) / 2 :=
    ((((measurable_const.sub (((hp1.pow_const 2).add (hp2.pow_const 2)).sub
      (hp3.pow_const 2) |>.div ((hp1.const_mul 2).mul hp2))).add
      (((hp3.pow_const 2).add (hp1.pow_const 2)).sub (hp2.pow_const 2) |>.div
        ((hp3.const_mul 2).mul hp1))).add
      (((hp3.pow_const 2).add (hp2.pow_const 2)).sub (hp1.pow_const 2) |>.div
        ((hp3.const_mul 2).mul hp2))).div_const 2)
  exact Measurable.ite (((measurableSet_singleton 0).compl.preimage hp1).inter
    (((measurableSet_singleton 0).compl.preimage hp2).inter
      ((measurableSet_singleton 0).compl.preimage hp3))) (hrad.mul hang) measurable_const

/-- Rational angular factor `(w ^ 2 - (x - y) ^ 2) * (w + x + y) / (4 * x * y * w)` appearing
in Rösler's 1D Dunkl translation kernel. -/
def dunklAng (x y w : ℝ) : ℝ :=
  (w ^ 2 - (x - y) ^ 2) * (w + x + y) / (4 * x * y * w)

/-- Definitional unfolding of `Real.dunklAng`. -/
theorem dunklAng_def (x y w : ℝ) :
    dunklAng x y w = (w ^ 2 - (x - y) ^ 2) * (w + x + y) / (4 * x * y * w) := rfl

/-- Algebraic simplification of the angular weight in `Real.dunklTranslateKernel` away from `0`. -/
theorem dunklTranslateKernel_ang_eq {x y w : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    (1 - (x ^ 2 + y ^ 2 - w ^ 2) / (2 * x * y) +
      (w ^ 2 + x ^ 2 - y ^ 2) / (2 * w * x) +
      (w ^ 2 + y ^ 2 - x ^ 2) / (2 * w * y)) / 2 = dunklAng x y w := by
  dsimp [dunklAng]; field_simp; ring

/-- Symmetry of `Real.dunklTranslateKernel` in `x` and `y`. -/
theorem dunklTranslateKernel_comm (k x y w : ℝ) :
    dunklTranslateKernel k x y w = dunklTranslateKernel k y x w := by
  simp only [dunklTranslateKernel_def]
  split_ifs with h1 h2 h2
  · rw [dunklTranslateRadKernel_symm k |x| |y| |w|]; congr 1; ring
  · exact absurd ⟨h1.2.1, h1.1, h1.2.2⟩ h2
  · exact absurd ⟨h2.2.1, h2.1, h2.2.2⟩ h1
  · rfl

/-- Left zero-vanishing of `Real.dunklTranslateKernel`: `W_k(0, y, w) = 0`. -/
@[simp]
theorem dunklTranslateKernel_zero_left (k y w : ℝ) :
    dunklTranslateKernel k 0 y w = 0 := by
  simp [dunklTranslateKernel_def]

/-- Middle zero-vanishing of `Real.dunklTranslateKernel`: `W_k(x, 0, w) = 0`. -/
@[simp]
theorem dunklTranslateKernel_zero_mid (k x w : ℝ) :
    dunklTranslateKernel k x 0 w = 0 := by
  simp [dunklTranslateKernel_def]

/-- Right zero-vanishing of `Real.dunklTranslateKernel`: `W_k(x, y, 0) = 0`. -/
@[simp]
theorem dunklTranslateKernel_zero_right (k x y : ℝ) :
    dunklTranslateKernel k x y 0 = 0 := by
  simp [dunklTranslateKernel_def]

/-- Joint reflection invariance `W_k(-x, -y, -w) = W_k(x, y, w)`. -/
theorem dunklTranslateKernel_neg_neg (k x y w : ℝ) :
    dunklTranslateKernel k (-x) (-y) (-w) = dunklTranslateKernel k x y w := by
  simp only [dunklTranslateKernel_def, neg_ne_zero, abs_neg]
  split_ifs <;> [congr 1; rfl]; ring

/-- Reflection identity `W_k(-x, -y, w) = W_k(x, y, -w)`. -/
theorem dunklTranslateKernel_neg_neg_left (k x y w : ℝ) :
    dunklTranslateKernel k (-x) (-y) w = dunklTranslateKernel k x y (-w) := by
  simpa only [neg_neg] using dunklTranslateKernel_neg_neg k x y (-w)

/-- Left reflection identity `W_k(-x, w, y) = W_k(x, y, w)`. -/
theorem dunklTranslateKernel_neg_left (k x y w : ℝ) :
    dunklTranslateKernel k (-x) w y = dunklTranslateKernel k x y w := by
  simp only [dunklTranslateKernel_def, neg_ne_zero, abs_neg]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨hx, hw, hy⟩
    rw [dunklTranslateRadKernel_perm k |x| |w| |y|,
      dunklTranslateKernel_ang_eq (neg_ne_zero.mpr hx) hw hy,
      dunklTranslateKernel_ang_eq hx hy hw]
    dsimp [dunklAng]; congr 1; field_simp; ring
  · exact absurd ⟨h1.1, h1.2.2, h1.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.2, h2.2.1⟩ h1
  · rfl

/-- Exact convolution transposition identity `W_k(x, -y, w) = W_k(x, -w, y)`. -/
theorem dunklTranslateKernel_neg_right (k x y w : ℝ) :
    dunklTranslateKernel k x (-y) w = dunklTranslateKernel k x (-w) y := by
  simp only [dunklTranslateKernel_def, neg_ne_zero, abs_neg]
  split_ifs with h1 h2 h2
  · rcases h1 with ⟨hx, hy, hw⟩
    rw [dunklTranslateRadKernel_perm k |x| |y| |w|,
      dunklTranslateKernel_ang_eq hx (neg_ne_zero.mpr hy) hw,
      dunklTranslateKernel_ang_eq hx (neg_ne_zero.mpr hw) hy]
    dsimp [dunklAng]; congr 1; field_simp; ring
  · exact absurd ⟨h1.1, h1.2.2, h1.2.1⟩ h2
  · exact absurd ⟨h2.1, h2.2.2, h2.2.1⟩ h1
  · rfl

/-- Triangle-inequality support condition for `Real.dunklTranslateKernel`. -/
theorem dunklTranslateKernel_support {k x y w : ℝ} (h : dunklTranslateKernel k x y w ≠ 0) :
    |(|x| - |y|)| < |w| ∧ |w| < |x| + |y| := by
  rw [dunklTranslateKernel_def] at h; split_ifs at h with hne
  · have hrad : dunklTranslateRadKernel k |x| |y| |w| ≠ 0 := left_ne_zero_of_mul h
    rw [dunklTranslateRadKernel_def] at hrad
    split_ifs at hrad with hsupp <;> [exact ⟨hsupp.1, hsupp.2.1⟩; exact absurd rfl hrad]
  · exact absurd rfl h

private lemma abs_dunklTranslateKernel_le_two {k : ℝ} (hk : -1 / 2 ≤ k) (x y w : ℝ) :
    |dunklTranslateKernel k x y w| ≤ 2 * dunklTranslateRadKernel k |x| |y| |w| := by
  by_cases h0 : dunklTranslateKernel k x y w = 0
  · rw [h0, abs_zero]
    exact mul_nonneg zero_le_two (dunklTranslateRadKernel_nonneg hk |x| |y| |w|)
  obtain ⟨hsupp1, hsupp2⟩ := dunklTranslateKernel_support h0
  rw [dunklTranslateKernel_def] at h0 ⊢; split_ifs with hne
  · rcases hne with ⟨hx, hy, hw⟩
    rw [dunklTranslateKernel_ang_eq hx hy hw, abs_mul,
      abs_of_nonneg (dunklTranslateRadKernel_nonneg hk |x| |y| |w|), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (dunklTranslateRadKernel_nonneg hk |x| |y| |w|)
    set r : ℝ := |x|; set s : ℝ := |y|; set u : ℝ := |w|
    set a : ℝ := u - r + s; set b : ℝ := u + r - s; set c : ℝ := r + s - u
    obtain ⟨h1a, h1b⟩ := abs_sub_lt_iff.mp hsupp1
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    have hc : 0 < c := by dsimp [c]; linarith
    have hden_pos : 0 < 4 * r * s * u := by positivity
    have h8rsu : 8 * r * s * u = (b + c) * (a + c) * (a + b) := by dsimp [a, b, c]; ring
    dsimp [dunklAng]
    rw [abs_div, show |4 * x * y * w| = 4 * r * s * u by simp [abs_mul, r, s, u],
      div_le_iff₀ hden_pos, abs_mul]
    rcases le_total 0 (x * y) with hxy | hxy
    · have hxy' : x * y = r * s := by rw [← abs_of_nonneg hxy, abs_mul]
      have hdiff : w ^ 2 - (x - y) ^ 2 = a * b := by
        dsimp [a, b, r, s, u] at hxy' ⊢
        calc w ^ 2 - (x - y) ^ 2 = w ^ 2 - (x ^ 2 + y ^ 2 - 2 * (x * y)) := by ring
          _ = |w| ^ 2 - (|x| ^ 2 + |y| ^ 2 - 2 * (|x| * |y|)) := by
              rw [sq_abs, sq_abs, sq_abs, hxy']
          _ = (|w| - |x| + |y|) * (|w| + |x| - |y|) := by ring
      have hsum : |w + x + y| ≤ a + b + c := by
        have habc : |w| + |x| + |y| = a + b + c := by dsimp [a, b, c, r, s, u]; ring
        linarith [abs_add_le (w + x) y, abs_add_le w x]
      have h1 : |w ^ 2 - (x - y) ^ 2| * |w + x + y| ≤ a * b * (a + b + c) := by
        rw [hdiff, abs_of_pos (mul_pos ha hb)]
        exact mul_le_mul_of_nonneg_left hsum (mul_pos ha hb).le
      nlinarith [mul_pos ha hc, mul_pos hb hc, mul_pos ha hb]
    · have hxy' : x * y = -(r * s) := by
        have habs : |x * y| = -(x * y) := abs_of_neg (lt_of_le_of_ne hxy (mul_ne_zero hx hy))
        rw [abs_mul] at habs; linarith
      have habc_pos : 0 < a + b + c := by positivity
      have hdiff : |w ^ 2 - (x - y) ^ 2| = c * (a + b + c) := by
        have hsub : (x - y) ^ 2 - w ^ 2 = c * (a + b + c) := by
          dsimp [a, b, c, r, s, u] at hxy' ⊢
          calc (x - y) ^ 2 - w ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) - w ^ 2 := by ring
            _ = |x| ^ 2 + |y| ^ 2 + 2 * (|x| * |y|) - |w| ^ 2 := by
                rw [sq_abs, sq_abs, sq_abs, hxy']; ring
            _ = _ := by ring
        rw [← abs_neg, neg_sub, hsub, abs_of_pos (mul_pos hc habc_pos)]
      have hxy_abs : |x + y| = |r - s| := by
        rw [← Real.sqrt_sq_eq_abs (x + y), ← Real.sqrt_sq_eq_abs (r - s)]; congr 1
        dsimp [r, s] at hxy' ⊢
        calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
          _ = |x| ^ 2 + |y| ^ 2 - 2 * (|x| * |y|) := by rw [sq_abs, sq_abs, hxy']; ring
          _ = (|x| - |y|) ^ 2 := by ring
      have hsum : |w + x + y| ≤ a + b := by
        have hrs : |r - s| ≤ (a + b) / 2 :=
          abs_le.mpr ⟨by dsimp [a, b]; linarith, by dsimp [a, b]; linarith⟩
        have hadd : |w + x + y| ≤ |w| + |x + y| := by simpa [add_assoc] using abs_add_le w (x + y)
        have hu_eq : |w| = (a + b) / 2 := by dsimp [a, b, u]; ring
        linarith
      have h1 : |w ^ 2 - (x - y) ^ 2| * |w + x + y| ≤ c * (a + b + c) * (a + b) := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left hsum (mul_pos hc habc_pos).le
      nlinarith [mul_pos ha hb, mul_pos ha (add_pos ha hb)]
  · exfalso; split_ifs at h0; exact h0 rfl

/-- Pointwise radial domination `|W_k(x, y, w)| ≤ 4 K_k(|x|, |y|, |w|)` for `-1 / 2 ≤ k`. -/
theorem abs_dunklTranslateKernel_le {k : ℝ} (hk : -1 / 2 ≤ k) (x y w : ℝ) :
    |dunklTranslateKernel k x y w| ≤ 4 * dunklTranslateRadKernel k |x| |y| |w| := by
  linarith [abs_dunklTranslateKernel_le_two hk x y w, dunklTranslateRadKernel_nonneg hk |x| |y| |w|]

/-- Integrability of the Gegenbauer Beta weight `(1 - t ^ 2) ^ (k - 1 / 2)` on `(-1, 1)` for
`-1 / 2 < k`. -/
theorem integrableOn_Ioo_one_sub_sq_rpow_k {k : ℝ} (hk : -1 / 2 < k) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (k - 1 / 2)) (Ioo (-1) 1) := by
  have h := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := k + 1 / 2) (by linarith)
  rwa [show k + 1 / 2 - 1 = k - 1 / 2 by ring] at h

/-- Normalization identity `dunklMehlerConst k * ∫ t in Ioo (-1) 1, (1 - t ^ 2) ^ (k - 1 / 2) = 1`
for `-1 / 2 < k`. -/
theorem dunklMehlerConst_mul_Ioo {k : ℝ} (hk : -1 / 2 < k) :
    dunklMehlerConst k * ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (k - 1 / 2) = 1 := by
  have h := TauCeti.integral_Ioo_one_sub_sq_rpow (a := k + 1 / 2) (by linarith)
  rw [show k + 1 / 2 - 1 = k - 1 / 2 by ring, ProbabilityTheory.beta,
    show (1 / 2 : ℝ) + (k + 1 / 2) = k + 1 by ring] at h
  rw [h, dunklMehlerConst_def, Real.Gamma_one_half_eq]
  have h1 : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (k + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [div_mul_div_cancel₀ (mul_ne_zero h3 h2), div_self h1]

private lemma integral_dunklTranslateRadKernel_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k r s : ℝ} (hk : -1 / 2 < k) (hr : 0 < r) (hs : 0 < s)
    (g : ℝ → E) :
    ∫ u, dunklTranslateRadKernel k r s u • g u ∂(MeasureTheory.dunklMeasure1D k) =
      dunklMehlerConst k •
        ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t ^ 2) ^ (k - 1 / 2) • g (Real.sqrt (r ^ 2 + s ^ 2 + 2 * r * s * t)) := by
  let radMap : ℝ → ℝ := fun t ↦ Real.sqrt (r ^ 2 + s ^ 2 + 2 * r * s * t)
  have hquad : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 + 2 * r * s * t := fun t ht ↦ by
    have h1 : (r - s) ^ 2 + 2 * r * s * (1 + t) = r ^ 2 + s ^ 2 + 2 * r * s * t := by ring
    nlinarith [sq_nonneg (r - s),
      mul_pos (by positivity : 0 < 2 * r * s) (by linarith [ht.1] : 0 < 1 + t)]
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, radMap t ∈ Ioo |r - s| (r + s) := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (abs_nonneg (r - s)), sq_abs]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      have hp : 0 < 2 * r * s * (t + 1) :=
        mul_pos (by positivity) (by linarith [ht.1])
      linarith
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ r + s)]
      refine Real.sqrt_lt_sqrt (hquad t ht).le ?_
      have hp : 0 < 2 * r * s * (1 - t) :=
        mul_pos (by positivity) (by linarith [ht.2])
      linarith
  have hinj : InjOn radMap (Ioo (-1 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h ↦ by
    have hsq1 : radMap t₁ ^ 2 = r ^ 2 + s ^ 2 + 2 * r * s * t₁ := Real.sq_sqrt (hquad t₁ ht₁).le
    have hsq2 : radMap t₂ ^ 2 = r ^ 2 + s ^ 2 + 2 * r * s * t₂ := Real.sq_sqrt (hquad t₂ ht₂).le
    exact mul_left_cancel₀ (by positivity : 2 * r * s ≠ 0) (by rw [h] at hsq1; linarith)
  have himg : radMap '' Ioo (-1 : ℝ) 1 = Ioo |r - s| (r + s) := by
    ext u
    refine ⟨?_, fun hu ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact hmem t ht
    · have hu0 : 0 < u := lt_of_le_of_lt (abs_nonneg _) hu.1
      have h1 : (r - s) ^ 2 < u ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (r - s)]) hu.1
      have h2 : u ^ 2 < (r + s) ^ 2 := sq_lt_sq' (by linarith) hu.2
      have h2rs : 0 < 2 * r * s := by positivity
      refine ⟨(u ^ 2 - r ^ 2 - s ^ 2) / (2 * r * s), ⟨by rw [lt_div_iff₀ h2rs]; nlinarith,
        by rw [div_lt_iff₀ h2rs]; nlinarith⟩, ?_⟩
      dsimp [radMap]; rw [mul_div_cancel₀ _ h2rs.ne',
        show r ^ 2 + s ^ 2 + (u ^ 2 - r ^ 2 - s ^ 2) = u ^ 2 by ring, Real.sqrt_sq hu0.le]
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt radMap (r * s / radMap t) (Ioo (-1) 1) t :=
    fun t ht ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ r ^ 2 + s ^ 2 + 2 * r * s * x) (2 * r * s) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * r * s)).const_add (r ^ 2 + s ^ 2)
      exact (hlin.sqrt (hquad t ht).ne').hasDerivWithinAt.congr_deriv
        (by dsimp [radMap]; field_simp)
  have hind : (fun u ↦ dunklTranslateRadKernel k r s u • g u) =
      (Ioo |r - s| (r + s)).indicator (fun u ↦ dunklTranslateRadKernel k r s u • g u) := by
    ext u; by_cases hu : u ∈ Ioo |r - s| (r + s)
    · simp [hu]
    · simp only [hu, not_false_eq_true, indicator_of_notMem, dunklTranslateRadKernel_def]
      split_ifs with h <;> [exact absurd ⟨h.1, h.2.1⟩ hu; exact zero_smul ℝ _]
  rw [hind, integral_indicator measurableSet_Ioo, MeasureTheory.dunklMeasure1D_def,
    restrict_withDensity measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul
      ((MeasureTheory.measurable_dunklWeight1D k).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      rw [ENNReal.toReal_ofReal (MeasureTheory.dunklWeight1D_nonneg (by linarith) u), smul_smul],
    ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hq := hquad t ht
  have hu_pos : 0 < radMap t := Real.sqrt_pos.mpr hq
  have hu_mem := hmem t ht
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hrpow1 : (((r + s) ^ 2 - radMap t ^ 2) * (radMap t ^ 2 - (r - s) ^ 2)) ^ (k - 1 / 2) =
      (2 * r * s) ^ (2 * k - 1) * (1 - t ^ 2) ^ (k - 1 / 2) := by
    rw [show ((r + s) ^ 2 - radMap t ^ 2) * (radMap t ^ 2 - (r - s) ^ 2) =
          (2 * r * s) ^ 2 * (1 - t ^ 2)
        from by rw [Real.sq_sqrt hq.le]; ring,
      Real.mul_rpow (by positivity) h1t.le, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have h2pow : (2 : ℝ) ^ (k + 2) / (2 : ℝ) ^ (k + 1) = 2 := by
    rw [← Real.rpow_sub two_pos, show k + 2 - (k + 1) = (1 : ℝ) by ring, Real.rpow_one]
  have h2rs_pow : (2 * r * s) ^ (2 * k - 1) / (2 * r * s) ^ (2 * k) = (2 * r * s)⁻¹ := by
    rw [← Real.rpow_sub (by positivity), show 2 * k - 1 - 2 * k = (-1 : ℝ) by ring,
      Real.rpow_neg_one]
  have hupow : (radMap t) ^ (2 * k + 1) / (radMap t) ^ (2 * k) / radMap t = 1 := by
    rw [← Real.rpow_sub hu_pos, show 2 * k + 1 - 2 * k = (1 : ℝ) by ring, Real.rpow_one,
      div_self hu_pos.ne']
  have hΓ : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [smul_smul, smul_smul]; congr 1
  rw [abs_of_pos (div_pos (mul_pos hr hs) hu_pos), MeasureTheory.dunklWeight1D_def,
    abs_of_pos hu_pos, dunklTranslateRadKernel_def, ite_eq_left ⟨hu_mem.1, hu_mem.2, hr, hs⟩,
    hrpow1, Real.mul_rpow (by positivity) hu_pos.le, dunklMehlerConst_def]
  calc (r * s / radMap t) * ((radMap t ^ (2 * k + 1) / (2 ^ (k + 1) * Real.Gamma (k + 1))) *
          ((2 ^ (k + 2) * Real.Gamma (k + 1) ^ 2 / (Real.sqrt π * Real.Gamma (k + 1 / 2))) *
            ((2 * r * s) ^ (2 * k - 1) * (1 - t ^ 2) ^ (k - 1 / 2)) /
            ((2 * r * s) ^ (2 * k) * radMap t ^ (2 * k))))
      = (2 ^ (k + 2) / 2 ^ (k + 1)) * ((2 * r * s) ^ (2 * k - 1) / (2 * r * s) ^ (2 * k)) *
          (radMap t ^ (2 * k + 1) / radMap t ^ (2 * k) / radMap t) *
          (r * s) * (Real.Gamma (k + 1) ^ 2 / Real.Gamma (k + 1)) /
          (Real.sqrt π * Real.Gamma (k + 1 / 2)) * (1 - t ^ 2) ^ (k - 1 / 2) := by ring
    _ = 2 * (2 * r * s)⁻¹ * 1 * (r * s) * Real.Gamma (k + 1) /
          (Real.sqrt π * Real.Gamma (k + 1 / 2)) * (1 - t ^ 2) ^ (k - 1 / 2) := by
        rw [h2pow, h2rs_pow, hupow, sq, mul_div_cancel_right₀ _ hΓ]
    _ = (Real.Gamma (k + 1) / (Real.sqrt π * Real.Gamma (k + 1 / 2))) *
          (1 - t ^ 2) ^ (k - 1 / 2) := by field_simp [hr.ne', hs.ne']

/-- Unit total mass of the radial Gegenbauer product kernel `dunklTranslateRadKernel k r s`
against `MeasureTheory.dunklMeasure1D k` for `-1 / 2 < k` and `0 < r, s`. -/
theorem integral_dunklTranslateRadKernel {k r s : ℝ} (hk : -1 / 2 < k) (hr : 0 < r)
    (hs : 0 < s) :
    ∫ u, dunklTranslateRadKernel k r s u ∂(MeasureTheory.dunklMeasure1D k) = 1 := by
  have h := integral_dunklTranslateRadKernel_mul hk hr hs (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, dunklMehlerConst_mul_Ioo hk]

private lemma integrable_dunklTranslateRadKernel_abs {k r s : ℝ} (hk : -1 / 2 < k) (hr : 0 < r)
    (hs : 0 < s) :
    Integrable (fun w : ℝ ↦ dunklTranslateRadKernel k r s |w|)
        (MeasureTheory.dunklMeasure1D k) ∧
      ∫ w : ℝ, dunklTranslateRadKernel k r s |w| ∂(MeasureTheory.dunklMeasure1D k) = 2 := by
  have h0 : ∀ u ≤ (0 : ℝ), dunklTranslateRadKernel k r s u = 0 := fun u hu ↦ by
    rw [dunklTranslateRadKernel_def, ite_eq_right]
    rintro ⟨h1, _⟩
    linarith [abs_nonneg (r - s)]
  have hint1 : Integrable (fun u : ℝ ↦ dunklTranslateRadKernel k r s u)
      (MeasureTheory.dunklMeasure1D k) :=
    Integrable.of_integral_ne_zero
      (by rw [integral_dunklTranslateRadKernel hk hr hs]; exact one_ne_zero)
  have hint2 : Integrable (fun w : ℝ ↦ dunklTranslateRadKernel k r s (-w))
      (MeasureTheory.dunklMeasure1D k) :=
    (MeasureTheory.measurePreserving_neg_dunklMeasure1D k).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hint1
  rw [show (fun w : ℝ ↦ dunklTranslateRadKernel k r s |w|) =
        fun w ↦ dunklTranslateRadKernel k r s w + dunklTranslateRadKernel k r s (-w) from by
      ext w; rcases lt_trichotomy w 0 with hw | rfl | hw
      · rw [abs_of_neg hw, h0 w hw.le, zero_add]
      · simp [h0 0 le_rfl]
      · rw [abs_of_pos hw, h0 (-w) (neg_nonpos.mpr hw.le), add_zero],
    integral_add hint1 hint2,
    MeasureTheory.integral_dunklMeasure1D_neg k (fun u ↦ dunklTranslateRadKernel k r s u),
    integral_dunklTranslateRadKernel hk hr hs]
  exact ⟨hint1.add hint2, by norm_num⟩

/-- Integrability of `w ↦ |W_k(x, y, w)|` against `MeasureTheory.dunklMeasure1D k` for
`-1 / 2 < k` and `x, y ≠ 0`. -/
theorem integrable_abs_dunklTranslateKernel {k x y : ℝ} (hk : -1 / 2 < k) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Integrable (fun w : ℝ ↦ |dunklTranslateKernel k x y w|)
      (MeasureTheory.dunklMeasure1D k) :=
  Integrable.mono'
    ((integrable_dunklTranslateRadKernel_abs hk
      (abs_pos.mpr hx) (abs_pos.mpr hy)).1.const_mul 2)
    (continuous_abs.measurable.comp ((measurable_dunklTranslateKernel k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by simpa using abs_dunklTranslateKernel_le_two (by linarith) x y w)

/-- Uniform $L^1(\mu_k)$ bound `∫ w, |W_k(x, y, w)| dμ_k(w) ≤ 4` for `-1 / 2 < k` and `x, y ≠ 0`.
-/
theorem integral_abs_dunklTranslateKernel_le {k x y : ℝ} (hk : -1 / 2 < k) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    ∫ w, |dunklTranslateKernel k x y w| ∂(MeasureTheory.dunklMeasure1D k) ≤ 4 := by
  obtain ⟨hrad_int, hrad_val⟩ :=
    integrable_dunklTranslateRadKernel_abs hk (abs_pos.mpr hx) (abs_pos.mpr hy)
  have hle := integral_mono (integrable_abs_dunklTranslateKernel hk hx hy) (hrad_int.const_mul 2)
    (abs_dunklTranslateKernel_le_two (by linarith) x y)
  rw [integral_const_mul, hrad_val] at hle; linarith

/-- Uniform left $L^1(\mu_k)$ bound `∫ y, |W_k(x, y, w)| dμ_k(y) ≤ 4` for `-1 / 2 < k` and
`x, w ≠ 0`. -/
theorem integral_abs_dunklTranslateKernel_left_le {k x w : ℝ} (hk : -1 / 2 < k) (hx : x ≠ 0)
    (hw : w ≠ 0) :
    ∫ y, |dunklTranslateKernel k x y w| ∂(MeasureTheory.dunklMeasure1D k) ≤ 4 := by
  rw [show (fun y : ℝ ↦ |dunklTranslateKernel k x y w|) =
      fun y ↦ |dunklTranslateKernel k x (-w) (-y)| from
      funext fun y ↦ by rw [show y = -(-y) by ring, dunklTranslateKernel_neg_right, neg_neg],
    MeasureTheory.integral_dunklMeasure1D_neg k fun y ↦ |dunklTranslateKernel k x (-w) y|]
  exact integral_abs_dunklTranslateKernel_le hk hx (neg_ne_zero.mpr hw)

/-- Reduction of `∫ w, W_k(x, y, w) • g w ∂(dunklMeasure1D k)` to a Gegenbauer integral on
`(-1, 1)`. -/
theorem integral_dunklTranslateKernel_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k x y : ℝ} (hk : -1 / 2 < k) (hx : x ≠ 0) (hy : y ≠ 0)
    {g : ℝ → E}
    (hg : Integrable (fun w ↦ dunklTranslateKernel k x y w • g w)
      (MeasureTheory.dunklMeasure1D k)) :
    ∫ w, dunklTranslateKernel k x y w • g w ∂(MeasureTheory.dunklMeasure1D k) =
      dunklMehlerConst k •
        ∫ t in Ioo (-1 : ℝ) 1,
          (1 - t ^ 2) ^ (k - 1 / 2) •
            (dunklAng x y (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) •
                g (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) +
              dunklAng x y (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) •
                g (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t))) := by
  rw [MeasureTheory.integral_dunklMeasure1D_eq_even_odd (by linarith) hg]
  let F : ℝ → E := fun u ↦
    dunklTranslateRadKernel k |x| |y| u • (dunklAng x y u • g u + dunklAng x y (-u) • g (-u))
  rw [show ∫ u in Ioi (0 : ℝ),
        (dunklTranslateKernel k x y u • g u + dunklTranslateKernel k x y (-u) • g (-u))
        ∂(MeasureTheory.dunklMeasure1D k) =
      ∫ u in Ioi (0 : ℝ), F u ∂(MeasureTheory.dunklMeasure1D k) from
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
        dsimp [F]
        rw [dunklTranslateKernel_def, ite_eq_left ⟨hx, hy, hu0⟩, abs_of_pos hu,
          dunklTranslateKernel_ang_eq hx hy hu0, dunklTranslateKernel_def,
          ite_eq_left ⟨hx, hy, neg_ne_zero.mpr hu0⟩, abs_neg, abs_of_pos hu,
          dunklTranslateKernel_ang_eq hx hy (neg_ne_zero.mpr hu0), smul_add, ← smul_smul,
          ← smul_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      have hu0 : u ≤ 0 := not_lt.mp hu
      have hrad : dunklTranslateRadKernel k |x| |y| u = 0 := by
        rw [dunklTranslateRadKernel_def, ite_eq_right]
        rintro ⟨h1, _⟩
        linarith [abs_nonneg (|x| - |y|)]
      dsimp [F]; rw [hrad, zero_smul]]
  exact integral_dunklTranslateRadKernel_mul hk (abs_pos.mpr hx) (abs_pos.mpr hy)
    (fun u ↦ dunklAng x y u • g u + dunklAng x y (-u) • g (-u))

/-- Unit integral `∫ w, W_k(x, y, w) dμ_k(w) = 1` for `-1 / 2 < k` and `x, y ≠ 0`. -/
theorem integral_dunklTranslateKernel_eq_one {k x y : ℝ} (hk : -1 / 2 < k) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    ∫ w, dunklTranslateKernel k x y w ∂(MeasureTheory.dunklMeasure1D k) = 1 := by
  have hint : Integrable (fun w ↦ dunklTranslateKernel k x y w • (1 : ℝ))
      (MeasureTheory.dunklMeasure1D k) :=
    Integrable.mono' (integrable_abs_dunklTranslateKernel hk hx hy)
      (((measurable_dunklTranslateKernel k).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable.smul
        aestronglyMeasurable_const)
      (ae_of_all _ fun w ↦ by simp)
  have h := integral_dunklTranslateKernel_mul hk hx hy hint
  simp only [smul_eq_mul, mul_one] at h
  have hi0 := integrableOn_Ioo_one_sub_sq_rpow_k hk
  have hi1 : IntegrableOn (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (k - 1 / 2)) (Ioo (-1) 1) := by
    refine hi0.mono' (continuous_id.aestronglyMeasurable.mul hi0.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 ≤ (1 - t ^ 2) ^ (k - 1 / 2) := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
    exact mul_le_of_le_one_left h1t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  have h1 : ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (k - 1 / 2) *
        (dunklAng x y (Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)) +
          dunklAng x y (-Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t))) =
      ∫ t in Ioo (-1 : ℝ) 1,
        ((1 - t ^ 2) ^ (k - 1 / 2) +
          (|x| * |y| / (x * y)) * (t * (1 - t ^ 2) ^ (k - 1 / 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hq : 0 < |x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t := by
      have hsq1 : (|x| - |y|) ^ 2 + 2 * |x| * |y| * (1 + t) =
          |x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t := by ring
      nlinarith [sq_nonneg (|x| - |y|),
        mul_pos (by positivity : 0 < 2 * |x| * |y|) (by linarith [ht.1] : 0 < 1 + t)]
    set u := Real.sqrt (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t)
    have hu : u ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hsum : dunklAng x y u + dunklAng x y (-u) = 1 + (|x| * |y| / (x * y)) * t := by
      dsimp [dunklAng]
      calc _ = (u ^ 2 - (x - y) ^ 2) / (2 * x * y) := by field_simp [hx, hy, hu]; ring
        _ = (|x| ^ 2 + |y| ^ 2 + 2 * |x| * |y| * t - (x - y) ^ 2) / (2 * x * y) := by
            rw [Real.sq_sqrt hq.le]
        _ = 1 + (|x| * |y| / (x * y)) * t := by
            rw [sq_abs x, sq_abs y]; field_simp [hx, hy]; ring
    rw [hsum]; ring
  have hodd : ∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (k - 1 / 2) = 0 :=
    intervalIntegral.integral_eq_zero_of_odd
      (g := fun t : ℝ ↦ t * (1 - t ^ 2) ^ (k - 1 / 2))
      (fun t ↦ by simp only [neg_sq, neg_mul]) 1
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hodd
  rw [h, h1, integral_add hi0 (hi1.const_mul _), integral_const_mul, hodd, mul_zero, add_zero,
    dunklMehlerConst_mul_Ioo hk]

end Real
