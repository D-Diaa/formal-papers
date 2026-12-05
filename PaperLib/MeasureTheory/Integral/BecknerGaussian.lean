module

public import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convolution.Young

/-!
# Beckner's Euclidean Sharp Young Constant and Gaussian Extremizers

This module extends Beckner's sharp Young convolution constants to extended nonnegative exponents
`ℝ≥0∞`, proves the sharp Euclidean Young convolution inequality across all admissible interior and
boundary exponents on finite-dimensional real normed spaces equipped with additive Haar measures,
and establishes exact equality for isotropic Gaussians together with compactly supported Gaussian
truncation witnesses on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

- `MeasureTheory.becknerFactor`, `MeasureTheory.becknerEuclideanYoungConst`: Beckner's squared
  exponent factor and $d$-dimensional Euclidean sharp Young constant on `ℝ≥0∞`.
- `MeasureTheory.becknerFactor_mul_conj`, `MeasureTheory.becknerFactor_eq_sq_becknerYoungConst`,
  `MeasureTheory.becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow`,
  `MeasureTheory.becknerEuclideanYoungConst_lt_one`,
  `MeasureTheory.becknerEuclideanYoungConst_le_one`: duality, trilinear-constant representation,
  boundary values, and strict interior submultiplicativity ($< 1$ for $d \ge 1$).
- `MeasureTheory.eLpNorm_conv_le_becknerEuclideanYoungConst_of_isAddHaarMeasure`: sharp Euclidean
  Young convolution inequality across all admissible exponents $1 \le p_1, p_2 \le \infty$ with
  $1 \le p_1^{-1} + p_2^{-1}$.
- `MeasureTheory.becknerGaussian`, `MeasureTheory.eLpNorm_conv_becknerGaussian_eq`,
  `MeasureTheory.exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst`: isotropic
  Gaussian extremizers on `Fin d → ℝ` and compactly supported radial truncations on
  `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

- `\label{def:bg-beckner-constants}`: `MeasureTheory.becknerFactor`,
  `MeasureTheory.becknerEuclideanYoungConst`, `MeasureTheory.becknerGaussian`
- `\label{prop:bg-beckner-properties}`: `MeasureTheory.becknerFactor_pos`,
  `MeasureTheory.becknerFactor_mul_conj`, `MeasureTheory.becknerFactor_eq_sq_becknerYoungConst`,
  `MeasureTheory.becknerEuclideanYoungConst_of_inv_add_inv_eq_one`,
  `MeasureTheory.becknerEuclideanYoungConst_pos`,
  `MeasureTheory.becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow`,
  `MeasureTheory.becknerEuclideanYoungConst_lt_one`,
  `MeasureTheory.becknerEuclideanYoungConst_le_one`
- `\label{thm:bg-euclidean-sharp-young}`:
  `MeasureTheory.eLpNorm_conv_le_becknerEuclideanYoungConst_of_isAddHaarMeasure`
- `\label{thm:bg-gaussian-extremizer}`:
  `MeasureTheory.eLpNorm_conv_becknerGaussian_eq`,
  `MeasureTheory.exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst`
-/

public section

open Filter Set
open scoped Convolution ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Beckner Factors and the Euclidean Sharp Young Constant -/

/-- **Beckner's squared factor** on extended nonnegative exponents: $1$ when $p \le 1$ or
$p = \infty$, and $r^{1/r} / (r')^{1/r'}$ with $r = p.\mathrm{toReal}$ and $r' = r / (r - 1)$
when $1 < p < \infty$. -/
noncomputable def becknerFactor (p : ℝ≥0∞) : ℝ :=
  if p ≤ 1 ∨ p = ∞ then 1
  else let r := p.toReal; let r' := r / (r - 1); r ^ (1 / r) / r' ^ (1 / r')

theorem becknerFactor_def (p : ℝ≥0∞) :
    becknerFactor p = if p ≤ 1 ∨ p = ∞ then 1
      else let r := p.toReal; let r' := r / (r - 1); r ^ (1 / r) / r' ^ (1 / r') := by
  unfold becknerFactor; rfl

@[simp, grind =] theorem becknerFactor_one : becknerFactor 1 = 1 := by simp [becknerFactor_def]

@[simp, grind =] theorem becknerFactor_top : becknerFactor ∞ = 1 := by simp [becknerFactor_def]

theorem becknerFactor_of_le_one {p : ℝ≥0∞} (hp : p ≤ 1) : becknerFactor p = 1 := by
  rw [becknerFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hp) h]

/-- For $1 < p < \infty$, `becknerFactor p` equals the square of `becknerYoungConst p.toReal`. -/
theorem becknerFactor_eq_sq_becknerYoungConst {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    becknerFactor p = becknerYoungConst p.toReal ^ 2 := by
  have hnot : ¬ (p ≤ 1 ∨ p = ∞) := by rintro (hle | rfl); exacts [not_lt_of_ge hle hp1, hptop rfl]
  have hr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hrr' : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
    simpa [Real.conjExponent] using Real.HolderConjugate.conjExponent hr
  rw [becknerFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    becknerYoungConst_eq_of_holderConjugate hrr']
  exact (Real.sq_sqrt (div_nonneg (Real.rpow_nonneg hrr'.pos.le _)
    (Real.rpow_nonneg hrr'.symm.pos.le _))).symm

/-- `becknerFactor p` is strictly positive for every $p \in [0, \infty]$. -/
theorem becknerFactor_pos (p : ℝ≥0∞) : 0 < becknerFactor p := by
  by_cases h : p ≤ 1 ∨ p = ∞
  · rw [becknerFactor_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; exact zero_lt_one
  · push Not at h; rw [becknerFactor_eq_sq_becknerYoungConst h.1 h.2]
    exact sq_pos_of_pos (becknerYoungConst_pos
      (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h.2).mpr h.1))

/-- Conjugate-exponent duality `becknerFactor p * becknerFactor (1 - p⁻¹)⁻¹ = 1` for $1 \le p$. -/
theorem becknerFactor_mul_conj {p : ℝ≥0∞} (hp : 1 ≤ p) :
    becknerFactor p * becknerFactor (1 - p⁻¹)⁻¹ = 1 := by
  rcases eq_or_lt_of_le hp with rfl | hp1; · simp
  rcases eq_or_ne p ∞ with rfl | hptop; · simp
  have hp_inv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp1
  have hq1 : 1 < (1 - p⁻¹)⁻¹ := by
    rw [← ENNReal.inv_lt_one, inv_inv]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.inv_pos.mpr hptop).ne'
  have hqtop : (1 - p⁻¹)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp_inv_lt).ne'
  have hr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hconj : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
    simpa [Real.conjExponent] using Real.HolderConjugate.conjExponent hr1
  have hq_tr : ((1 - p⁻¹)⁻¹).toReal = p.toReal / (p.toReal - 1) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp_inv_lt.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv]
    field_simp [(zero_lt_one.trans hr1).ne', (sub_pos.mpr hr1).ne']
  rw [becknerFactor_eq_sq_becknerYoungConst hp1 hptop,
    becknerFactor_eq_sq_becknerYoungConst hq1 hqtop, ← mul_pow, hq_tr,
    becknerYoungConst_mul_conj hconj, one_pow]

/-- **Beckner's $d$-dimensional Euclidean sharp Young constant** $Y_{\mathbb{R}^d}(p_1, p_2)$. -/
noncomputable def becknerEuclideanYoungConst (p₁ p₂ : ℝ≥0∞) (d : ℕ) : ℝ :=
  (becknerFactor p₁ * becknerFactor p₂ / becknerFactor (p₁⁻¹ + p₂⁻¹ - 1)⁻¹) ^ ((d : ℝ) / 2)

theorem becknerEuclideanYoungConst_def (p₁ p₂ : ℝ≥0∞) (d : ℕ) :
    becknerEuclideanYoungConst p₁ p₂ d =
      (becknerFactor p₁ * becknerFactor p₂ /
        becknerFactor (p₁⁻¹ + p₂⁻¹ - 1)⁻¹) ^ ((d : ℝ) / 2) := by
  unfold becknerEuclideanYoungConst; rfl

@[simp, grind =] theorem becknerEuclideanYoungConst_zero (p₁ p₂ : ℝ≥0∞) :
    becknerEuclideanYoungConst p₁ p₂ 0 = 1 := by simp [becknerEuclideanYoungConst_def]

@[simp, grind =] theorem becknerEuclideanYoungConst_one_left (p₂ : ℝ≥0∞) (d : ℕ) :
    becknerEuclideanYoungConst 1 p₂ d = 1 := by
  rw [becknerEuclideanYoungConst_def, becknerFactor_one, one_mul, inv_one, add_comm,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_inv,
    div_self (becknerFactor_pos p₂).ne', Real.one_rpow]

@[simp, grind =] theorem becknerEuclideanYoungConst_one_right (p₁ : ℝ≥0∞) (d : ℕ) :
    becknerEuclideanYoungConst p₁ 1 d = 1 := by
  rw [becknerEuclideanYoungConst_def, becknerFactor_one, mul_one, inv_one,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_inv,
    div_self (becknerFactor_pos p₁).ne', Real.one_rpow]

/-- Along the Hölder boundary $p_1^{-1} + p_2^{-1} = 1$, `becknerEuclideanYoungConst` is $1$. -/
theorem becknerEuclideanYoungConst_of_inv_add_inv_eq_one {p₁ p₂ : ℝ≥0∞}
    (hp₁₂ : p₁⁻¹ + p₂⁻¹ = 1) (d : ℕ) : becknerEuclideanYoungConst p₁ p₂ d = 1 := by
  have hp₁_le : p₁⁻¹ ≤ 1 := le_iff_exists_add.mpr ⟨p₂⁻¹, hp₁₂.symm⟩
  have hp₂_eq : p₂ = (1 - p₁⁻¹)⁻¹ := by
    rw [← inv_inv p₂, ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top hp₁_le)
      (add_comm p₁⁻¹ p₂⁻¹ ▸ hp₁₂.symm)]
  rw [becknerEuclideanYoungConst_def, hp₁₂, tsub_self, ENNReal.inv_zero, becknerFactor_top,
    div_one, hp₂_eq, becknerFactor_mul_conj (ENNReal.inv_le_one.mp hp₁_le), Real.one_rpow]

/-- `becknerEuclideanYoungConst p₁ p₂ d` is strictly positive for all arguments. -/
theorem becknerEuclideanYoungConst_pos (p₁ p₂ : ℝ≥0∞) (d : ℕ) :
    0 < becknerEuclideanYoungConst p₁ p₂ d :=
  becknerEuclideanYoungConst_def p₁ p₂ d ▸ Real.rpow_pos_of_pos
    (div_pos (mul_pos (becknerFactor_pos p₁) (becknerFactor_pos p₂)) (becknerFactor_pos _)) _

private lemma interior_inv_toReal_bounds {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) :
    0 < p₁⁻¹.toReal ∧ p₁⁻¹.toReal < 1 ∧ 0 < p₂⁻¹.toReal ∧ p₂⁻¹.toReal < 1 ∧
      0 < 2 - p₁⁻¹.toReal - p₂⁻¹.toReal ∧ 2 - p₁⁻¹.toReal - p₂⁻¹.toReal < 1 := by
  have h1l : p₁⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp₁
  have h2l : p₂⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp₂
  have h1t : p₁⁻¹ ≠ ∞ := (h1l.trans_le le_top).ne
  have h2t : p₂⁻¹ ≠ ∞ := (h2l.trans_le le_top).ne
  have hc₁ : 0 < p₁⁻¹.toReal := ENNReal.toReal_pos (ENNReal.inv_pos.mpr hp₁_top.ne).ne' h1t
  have hc₂ : 0 < p₂⁻¹.toReal := ENNReal.toReal_pos (ENNReal.inv_pos.mpr hp₂_top.ne).ne' h2t
  have hc₁' : p₁⁻¹.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal h1t ENNReal.one_ne_top).mpr h1l
  have hc₂' : p₂⁻¹.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal h2t ENNReal.one_ne_top).mpr h2l
  have hsum : 1 < p₁⁻¹.toReal + p₂⁻¹.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top
      (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩)).mpr hp₁₂
    rwa [ENNReal.toReal_one, ENNReal.toReal_add h1t h2t] at h
  exact ⟨hc₁, hc₁', hc₂, hc₂', by linarith, by linarith⟩

/-- For interior exponents, `becknerEuclideanYoungConst` is `becknerTrilinearConst ^ d`. -/
theorem becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) (d : ℕ) :
    becknerEuclideanYoungConst p₁ p₂ d =
      becknerTrilinearConst p₁⁻¹.toReal p₂⁻¹.toReal (2 - p₁⁻¹.toReal - p₂⁻¹.toReal) ^ d := by
  obtain ⟨hc₁, hc₁', hc₂, hc₂', hc₃, hc₃'⟩ :=
    interior_inv_toReal_bounds hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  set c₁ := p₁⁻¹.toReal; set c₂ := p₂⁻¹.toReal; set c₃ := 2 - c₁ - c₂
  have h1t : p₁⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₁).trans_le le_top).ne
  have h2t : p₂⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₂).trans_le le_top).ne
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  have hp_gt : 1 < p := by
    dsimp [p]; rw [← ENNReal.inv_lt_one, inv_inv]
    exact ENNReal.sub_lt_of_lt_add hp₁₂.le
      (ENNReal.add_lt_add (ENNReal.inv_lt_one.mpr hp₁) (ENNReal.inv_lt_one.mpr hp₂))
  have hp_top : p ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp₁₂).ne'
  have hp_tr : p.toReal = 1 / (1 - c₃) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp₁₂.le (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩),
      ENNReal.toReal_add h1t h2t, ENNReal.toReal_one]; dsimp [c₁, c₂, c₃]; ring_nf
  have hconj₃ : (1 / (1 - c₃)).HolderConjugate (1 / c₃) := by
    simpa only [one_div] using (Real.HolderConjugate.inv_one_sub_inv hc₃ hc₃').symm
  have hbase : becknerFactor p₁ * becknerFactor p₂ / becknerFactor p =
      becknerTrilinearConst c₁ c₂ c₃ ^ 2 := by
    rw [becknerFactor_eq_sq_becknerYoungConst hp₁ hp₁_top.ne,
      becknerFactor_eq_sq_becknerYoungConst hp₂ hp₂_top.ne,
      becknerFactor_eq_sq_becknerYoungConst hp_gt hp_top,
      show p₁.toReal = 1 / c₁ by simp [c₁, ENNReal.toReal_inv],
      show p₂.toReal = 1 / c₂ by simp [c₂, ENNReal.toReal_inv], hp_tr,
      becknerTrilinearConst_eq_mul_becknerYoungConst hc₁ hc₂ hc₃ hc₁' hc₂' hc₃']
    have hpos3 := becknerYoungConst_pos (one_lt_one_div (sub_pos.mpr hc₃') (sub_lt_self 1 hc₃))
    rw [div_eq_iff (pow_ne_zero 2 hpos3.ne')]
    have hsq : becknerYoungConst (1 / c₃) ^ 2 * becknerYoungConst (1 / (1 - c₃)) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, becknerYoungConst_mul_conj hconj₃, one_pow]
    linear_combination -becknerYoungConst (1 / c₁) ^ 2 * becknerYoungConst (1 / c₂) ^ 2 * hsq
  rw [becknerEuclideanYoungConst_def, hbase, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (becknerTrilinearConst_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃').le]
  push_cast; rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]

private lemma becknerTrilinearConst_lt_one {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₁' : c₁ < 1) (hc₂' : c₂ < 1) (hc₃' : c₃ < 1) (hsum : c₁ + c₂ + c₃ = 2) :
    becknerTrilinearConst c₁ c₂ c₃ < 1 := by
  set a₁ := 1 - c₁; set a₂ := 1 - c₂; set a₃ := 1 - c₃
  have ha₁ : 0 < a₁ := sub_pos.mpr hc₁'; have ha₂ : 0 < a₂ := sub_pos.mpr hc₂'
  have ha₃ : 0 < a₃ := sub_pos.mpr hc₃'
  have hstep : ∀ {u v w : ℝ}, 0 < u → 0 < v → 0 < w → u + v + w = 1 →
      u ^ u < (u + v) ^ u * (u + w) ^ u := fun {u v w} hu hv hw h1 ↦ by
    rw [← Real.mul_rpow (add_pos hu hv).le (add_pos hu hw).le]
    refine Real.rpow_lt_rpow hu.le ?_ hu
    linarith [mul_pos hv hw, show u * (u + v + w) + v * w = (u + v) * (u + w) by ring,
      show u * (u + v + w) = u by rw [h1, mul_one]]
  have hi1 := hstep ha₁ ha₂ ha₃ (by dsimp [a₁, a₂, a₃]; linarith)
  have hi2 := hstep ha₂ ha₃ ha₁ (by dsimp [a₁, a₂, a₃]; linarith)
  have hi3 := hstep ha₃ ha₁ ha₂ (by dsimp [a₁, a₂, a₃]; linarith)
  have hmul123 := mul_lt_mul'' (mul_lt_mul'' hi1 hi2 (Real.rpow_pos_of_pos ha₁ _).le
      (Real.rpow_pos_of_pos ha₂ _).le) hi3
    (mul_pos (Real.rpow_pos_of_pos ha₁ _) (Real.rpow_pos_of_pos ha₂ _)).le
    (Real.rpow_pos_of_pos ha₃ _).le
  rw [becknerTrilinearConst_def, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
  refine hmul123.trans_eq ?_
  rw [show a₁ + a₂ = c₃ by dsimp [a₁, a₂]; linarith,
    show a₁ + a₃ = c₂ by dsimp [a₁, a₃]; linarith,
    show a₂ + a₃ = c₁ by dsimp [a₂, a₃]; linarith,
    show a₂ + a₁ = c₃ by dsimp [a₁, a₂]; linarith,
    show a₃ + a₁ = c₂ by dsimp [a₁, a₃]; linarith,
    show a₃ + a₂ = c₁ by dsimp [a₂, a₃]; linarith]
  calc (c₃ ^ a₁ * c₂ ^ a₁) * (c₁ ^ a₂ * c₃ ^ a₂) * (c₂ ^ a₃ * c₁ ^ a₃)
      = (c₁ ^ a₂ * c₁ ^ a₃) * (c₂ ^ a₁ * c₂ ^ a₃) * (c₃ ^ a₁ * c₃ ^ a₂) := by ring
    _ = c₁ ^ c₁ * c₂ ^ c₂ * c₃ ^ c₃ := by
        rw [← Real.rpow_add hc₁, ← Real.rpow_add hc₂, ← Real.rpow_add hc₃,
          show a₂ + a₃ = c₁ by dsimp [a₂, a₃]; linarith,
          show a₁ + a₃ = c₂ by dsimp [a₁, a₃]; linarith,
          show a₁ + a₂ = c₃ by dsimp [a₁, a₂]; linarith]

/-- **Strict interior bound**: for $1 < p_1, p_2 < \infty$, $1 < p_1^{-1} + p_2^{-1}$, and
$d \ge 1$, Beckner's sharp Euclidean Young constant is strictly less than $1$. -/
theorem becknerEuclideanYoungConst_lt_one {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {d : ℕ} (hd : 1 ≤ d) :
    becknerEuclideanYoungConst p₁ p₂ d < 1 := by
  obtain ⟨hc₁, hc₁', hc₂, hc₂', hc₃, hc₃'⟩ :=
    interior_inv_toReal_bounds hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  rw [becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow hp₁ hp₁_top hp₂ hp₂_top hp₁₂ d]
  exact pow_lt_one₀ (becknerTrilinearConst_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃').le
    (becknerTrilinearConst_lt_one hc₁ hc₂ hc₃ hc₁' hc₂' hc₃' (by ring)) (Nat.ne_of_gt hd)

/-- For all admissible Young exponents, `becknerEuclideanYoungConst p₁ p₂ d ≤ 1`. -/
theorem becknerEuclideanYoungConst_le_one {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₁₂ : 1 ≤ p₁⁻¹ + p₂⁻¹) (d : ℕ) :
    becknerEuclideanYoungConst p₁ p₂ d ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁_gt; · simp
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_gt; · simp
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · exact absurd (ENNReal.inv_lt_one.mpr hp₂_gt) (not_lt_of_ge (by simpa using hp₁₂))
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · exact absurd (ENNReal.inv_lt_one.mpr hp₁_gt) (not_lt_of_ge (by simpa using hp₁₂))
  rcases eq_or_lt_of_le hp₁₂ with hp₁₂_eq | hp₁₂_gt
  · rw [becknerEuclideanYoungConst_of_inv_add_inv_eq_one hp₁₂_eq.symm]
  · exact (becknerEuclideanYoungConst_lt_one hp₁_gt hp₁_top.lt_top hp₂_gt hp₂_top.lt_top
      hp₁₂_gt hd).le

/-! ### Section 2: Sharp Euclidean Young Inequality and Gaussian Extremizers -/

/-- **Sharp Euclidean Young convolution inequality across all admissible exponents**: for any
additive Haar measure $\mu$ on a finite-dimensional real normed space $E$, exponents
$1 \le p_1, p_2 \le \infty$ with $1 \le p_1^{-1} + p_2^{-1}$, and measurable
$\varphi_1, \varphi_2 : E \to \mathbb{C}$,
$$\|\varphi_1 * \varphi_2\|_{L^p(\mu)} \le
  Y_{\mathbb{R}^{\dim E}}(p_1, p_2)\,\|\varphi_1\|_{L^{p_1}(\mu)}\,\|\varphi_2\|_{L^{p_2}(\mu)},
  \qquad p = (p_1^{-1} + p_2^{-1} - 1)^{-1}.$$ -/
theorem eLpNorm_conv_le_becknerEuclideanYoungConst_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₁₂ : 1 ≤ p₁⁻¹ + p₂⁻¹)
    {φ₁ φ₂ : E → ℂ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    eLpNorm (fun z ↦ ∫ y, φ₁ y * φ₂ (z - y) ∂μ) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
      ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ (Module.finrank ℝ E)) *
        eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  set d := Module.finrank ℝ E
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  have hpqr : p₁⁻¹ + p₂⁻¹ = 1 + p⁻¹ := by
    dsimp [p]; rw [inv_inv, add_comm 1, tsub_add_cancel_of_le hp₁₂]
  have hbdry_conv : eLpNorm (fun z ↦ ∫ y, φ₁ y * φ₂ (z - y) ∂μ) p μ ≤
      eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
    have hle := eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.mul ℝ ℂ)
      hp₁ hp₂ hpqr hφ₁.aestronglyMeasurable hφ₂.aestronglyMeasurable (μ := μ)
    have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    exact hle.trans ((by gcongr : _ ≤ 1 * eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ).trans_eq (by simp))
  rcases eq_or_lt_of_le hp₁ with rfl | hp₁_gt
  · simpa [becknerEuclideanYoungConst_one_left] using hbdry_conv
  rcases eq_or_lt_of_le hp₂ with rfl | hp₂_gt
  · simpa [becknerEuclideanYoungConst_one_right] using hbdry_conv
  rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
  · exact absurd (ENNReal.inv_lt_one.mpr hp₂_gt) (not_lt_of_ge (by simpa using hp₁₂))
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · exact absurd (ENNReal.inv_lt_one.mpr hp₁_gt) (not_lt_of_ge (by simpa using hp₁₂))
  rcases eq_or_lt_of_le hp₁₂ with hp₁₂_eq | hp₁₂_gt
  · simpa [becknerEuclideanYoungConst_of_inv_add_inv_eq_one hp₁₂_eq.symm] using hbdry_conv
  obtain ⟨hc₁, hc₁', hc₂, hc₂', hc₃, hc₃'⟩ :=
    interior_inv_toReal_bounds hp₁_gt hp₁_top.lt_top hp₂_gt hp₂_top.lt_top hp₁₂_gt
  have hsub_pos : 0 < p₁⁻¹ + p₂⁻¹ - 1 := tsub_pos_of_lt hp₁₂_gt
  have hsub_lt : p₁⁻¹ + p₂⁻¹ - 1 < 1 := ENNReal.sub_lt_of_lt_add hp₁₂_gt.le
    (ENNReal.add_lt_add (ENNReal.inv_lt_one.mpr hp₁_gt) (ENNReal.inv_lt_one.mpr hp₂_gt))
  have hp_gt : 1 < p := by dsimp [p]; rwa [← ENNReal.inv_lt_one, inv_inv]
  have hp_top : p ≠ ∞ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
  set q₁ := p₁.toReal; set q₂ := p₂.toReal; set r := p.toReal
  have hq₁ : 1 < q₁ := by
    simpa [q₁] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁_gt
  have hq₂ : 1 < q₂ := by
    simpa [q₂] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂_top).mpr hp₂_gt
  have hr : 1 < r := by
    simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt
  have hrr' : r.HolderConjugate (r / (r - 1)) := by
    simpa [Real.conjExponent] using Real.HolderConjugate.conjExponent hr
  have hq₁₂r : 1 / q₁ + 1 / q₂ = 1 + 1 / r := by
    have htr := congrArg ENNReal.toReal hpqr
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₁_gt).ne')
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₂_gt).ne'),
      ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne'),
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
      ← one_div, ← one_div, ← one_div] at htr
  have hconv_asm : AEStronglyMeasurable (fun z ↦ ∫ y, φ₁ y * φ₂ (z - y) ∂μ) μ :=
    hφ₁.aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℂ) hφ₂.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp_gt).ne' hp_top hconv_asm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₁_gt).ne' hp₁_top
      hφ₁.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₂_gt).ne' hp₂_top
      hφ₂.aestronglyMeasurable]
  have hsharp := lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure (μ := μ)
    hq₁ hq₂ hr hrr' hq₁₂r hφ₁.eNorm hφ₂.eNorm
  have hconst_eq : (becknerYoungConst q₁ * becknerYoungConst q₂ *
      becknerYoungConst (r / (r - 1))) ^ d = becknerEuclideanYoungConst p₁ p₂ d := by
    rw [becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow hp₁_gt hp₁_top.lt_top
      hp₂_gt hp₂_top.lt_top hp₁₂_gt d,
      becknerTrilinearConst_eq_mul_becknerYoungConst hc₁ hc₂ hc₃ hc₁' hc₂' hc₃']
    congr 1; congr 1
    · congr 1 <;> simp [q₁, q₂, ENNReal.toReal_inv]
    · congr 1
      have h1 : 1 / r = p₁⁻¹.toReal + p₂⁻¹.toReal - 1 := by
        have : 1 / q₁ + 1 / q₂ - 1 = 1 / r := by linarith
        rw [← this]; simp [q₁, q₂, ENNReal.toReal_inv]
      have hden : 2 - p₁⁻¹.toReal - p₂⁻¹.toReal = 1 - 1 / r := by linarith
      rw [hden]; field_simp [(sub_pos.mpr hr).ne', (zero_lt_one.trans hr).ne']
  calc (∫⁻ z, ‖∫ y, φ₁ y * φ₂ (z - y) ∂μ‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ z, (∫⁻ y, ‖φ₁ y‖ₑ * ‖φ₂ (z - y)‖ₑ ∂μ) ^ r ∂μ) ^ (1 / r) := by
        gcongr with z
        exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (lintegral_congr fun _ ↦ eNorm_mul _ _)
    _ ≤ ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) *
          (∫⁻ x, ‖φ₁ x‖ₑ ^ q₁ ∂μ) ^ (1 / q₁) * (∫⁻ y, ‖φ₂ y‖ₑ ^ q₂ ∂μ) ^ (1 / q₂) := by
        rwa [← hconst_eq]

/-- **Beckner's isotropic Gaussian extremizer** on `Fin d → ℝ`:
$g_p(x) = \exp\bigl(-\pi (1 - p^{-1})^{-1} \sum_{j=1}^d x_j^2\bigr)$. -/
noncomputable def becknerGaussian (p : ℝ≥0∞) (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  ((Real.exp (-Real.pi * (1 - p⁻¹.toReal)⁻¹ * ∑ j, (x j) ^ 2) : ℝ) : ℂ)

theorem becknerGaussian_def (p : ℝ≥0∞) (d : ℕ) :
    becknerGaussian p d = fun x ↦
      ((Real.exp (-Real.pi * (1 - p⁻¹.toReal)⁻¹ * ∑ j, (x j) ^ 2) : ℝ) : ℂ) := by
  unfold becknerGaussian; rfl

@[simp, grind =]
theorem becknerGaussian_apply (p : ℝ≥0∞) (d : ℕ) (x : Fin d → ℝ) :
    becknerGaussian p d x =
      ((Real.exp (-Real.pi * (1 - p⁻¹.toReal)⁻¹ * ∑ j, (x j) ^ 2) : ℝ) : ℂ) := by
  unfold becknerGaussian; rfl

private lemma complex_enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma integrable_exp_neg_mul_sum_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-b * ∑ j, (x j) ^ 2)) volume := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
    exact integrable_const 1
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hsp : ((fun x : Fin (d + 1) → ℝ ↦ Real.exp (-b * ∑ j, (x j) ^ 2)) ∘ e.symm) =
        fun p : ℝ × (Fin d → ℝ) ↦
          Real.exp (-b * p.1 ^ 2) * Real.exp (-b * ∑ j, (p.2 j) ^ 2) := by
      ext ⟨t, w⟩; dsimp [Function.comp]; rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
      simp [e, MeasurableEquiv.piFinSuccAbove]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mp
      (hsp ▸ (integrable_exp_neg_mul_sq hb).mul_prod ih)

private lemma integral_exp_neg_mul_sum_sq (d : ℕ) (b : ℝ) :
    ∫ x : Fin d → ℝ, Real.exp (-b * ∑ j, (x j) ^ 2) = Real.sqrt (Real.pi / b) ^ d := by
  induction d with
  | zero =>
    have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 i
    simp [Measure.real, huniv]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    rw [← he.symm.integral_comp']
    have hsplit : (fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (-b * ∑ j, (e.symm p j) ^ 2)) =
        fun p ↦ Real.exp (-b * p.1 ^ 2) * Real.exp (-b * ∑ j, (p.2 j) ^ 2) := by
      ext ⟨t, w⟩; rw [Fin.sum_univ_succ, mul_add, Real.exp_add]
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [hsplit,
      integral_prod_mul (f := fun t : ℝ ↦ Real.exp (-b * t ^ 2))
        (g := fun w : Fin d → ℝ ↦ Real.exp (-b * ∑ j, (w j) ^ 2)),
      integral_gaussian b, ih, pow_succ']

private lemma eLpNorm_exp_neg_mul_sum_sq (d : ℕ) {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) :
    eLpNorm (fun x : Fin d → ℝ ↦ ((Real.exp (-α * ∑ j, (x j) ^ 2) : ℝ) : ℂ)) p volume =
      ENNReal.ofReal ((Real.pi / (α * p.toReal)) ^ ((d : ℝ) / (2 * p.toReal))) := by
  set q := p.toReal
  have hq1 : 1 < q := by
    simpa [q] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hm : Measurable (fun x : Fin d → ℝ ↦ ((Real.exp (-α * ∑ j, (x j) ^ 2) : ℝ) : ℂ)) := by
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hptop
    hm.aestronglyMeasurable]
  have hfun : (fun x : Fin d → ℝ ↦ ‖((Real.exp (-α * ∑ j, (x j) ^ 2) : ℝ) : ℂ)‖ₑ ^ q) =
      fun x ↦ ENNReal.ofReal (Real.exp (-(α * q) * ∑ j, (x j) ^ 2)) := by
    ext x
    rw [complex_enorm_ofReal_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le, ← Real.exp_mul]
    ring_nf
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_sum_sq d (mul_pos hα hq0)) (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_mul_sum_sq d (α * q),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  congr 1; dsimp [q]; field_simp [hq0.ne']

/-- **Gaussian extremizer equality on `Fin d → ℝ`**: for interior exponents $1 < p_1, p_2 < \infty$
with $1 < p_1^{-1} + p_2^{-1}$, Beckner's isotropic Gaussians achieve exact equality in the sharp
Euclidean Young inequality, with finite nonzero norms. -/
theorem eLpNorm_conv_becknerGaussian_eq {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) (d : ℕ) :
    0 < eLpNorm (becknerGaussian p₁ d) p₁ volume ∧
      eLpNorm (becknerGaussian p₁ d) p₁ volume < ∞ ∧
      0 < eLpNorm (becknerGaussian p₂ d) p₂ volume ∧
      eLpNorm (becknerGaussian p₂ d) p₂ volume < ∞ ∧
      eLpNorm (fun z ↦ ∫ y, becknerGaussian p₁ d y * becknerGaussian p₂ d (z - y))
          (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ volume =
        ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) *
          eLpNorm (becknerGaussian p₁ d) p₁ volume *
          eLpNorm (becknerGaussian p₂ d) p₂ volume := by
  obtain ⟨hc₁, hc₁', hc₂, hc₂', hc₃, hc₃'⟩ :=
    interior_inv_toReal_bounds hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  set c₁ := p₁⁻¹.toReal; set c₂ := p₂⁻¹.toReal; set c₃ := 2 - c₁ - c₂
  set a₁ := 1 - c₁; set a₂ := 1 - c₂; set a₃ := 1 - c₃
  have ha₁ : 0 < a₁ := sub_pos.mpr hc₁'
  have ha₂ : 0 < a₂ := sub_pos.mpr hc₂'
  have ha₃ : 0 < a₃ := sub_pos.mpr hc₃'
  set α₁ := Real.pi * a₁⁻¹; set α₂ := Real.pi * a₂⁻¹
  have hα₁ : 0 < α₁ := mul_pos Real.pi_pos (inv_pos.mpr ha₁)
  have hα₂ : 0 < α₂ := mul_pos Real.pi_pos (inv_pos.mpr ha₂)
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  have hsub_pos : 0 < p₁⁻¹ + p₂⁻¹ - 1 := tsub_pos_of_lt hp₁₂
  have hp_gt : 1 < p := by
    have hsub_lt : p₁⁻¹ + p₂⁻¹ - 1 < 1 := ENNReal.sub_lt_of_lt_add hp₁₂.le
      (ENNReal.add_lt_add (ENNReal.inv_lt_one.mpr hp₁) (ENNReal.inv_lt_one.mpr hp₂))
    dsimp [p]; rwa [← ENNReal.inv_lt_one, inv_inv]
  have hp_top : p ≠ ∞ := ENNReal.inv_ne_top.mpr hsub_pos.ne'
  have h1t : p₁⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₁).trans_le le_top).ne
  have h2t : p₂⁻¹ ≠ ∞ := ((ENNReal.inv_lt_one.mpr hp₂).trans_le le_top).ne
  have hp₁_tr : p₁.toReal = c₁⁻¹ := by simp [c₁, ENNReal.toReal_inv]
  have hp₂_tr : p₂.toReal = c₂⁻¹ := by simp [c₂, ENNReal.toReal_inv]
  have hp_tr : p.toReal = a₃⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp₁₂.le (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩),
      ENNReal.toReal_add h1t h2t, ENNReal.toReal_one]
    dsimp [c₁, c₂, a₃, c₃]; ring_nf
  have hg₁_eq : becknerGaussian p₁ d =
      fun x ↦ ((Real.exp (-α₁ * ∑ j, (x j) ^ 2) : ℝ) : ℂ) := by
    ext x; rw [becknerGaussian_apply]; dsimp [α₁, a₁, c₁]; ring_nf
  have hg₂_eq : becknerGaussian p₂ d =
      fun x ↦ ((Real.exp (-α₂ * ∑ j, (x j) ^ 2) : ℝ) : ℂ) := by
    ext x; rw [becknerGaussian_apply]; dsimp [α₂, a₂, c₂]; ring_nf
  have hn₁ := hg₁_eq ▸ eLpNorm_exp_neg_mul_sum_sq d hα₁ hp₁ hp₁_top.ne
  have hn₂ := hg₂_eq ▸ eLpNorm_exp_neg_mul_sum_sq d hα₂ hp₂ hp₂_top.ne
  have hα_sum : α₁ + α₂ = Real.pi * c₃ / (a₁ * a₂) := by
    dsimp [α₁, α₂]; field_simp [ha₁.ne', ha₂.ne']
    have : a₂ + a₁ = c₃ := by dsimp [a₁, a₂, c₃]; ring
    linarith
  have hα_harm : α₁ * α₂ / (α₁ + α₂) = Real.pi / c₃ := by
    rw [hα_sum]; dsimp [α₁, α₂]; field_simp [ha₁.ne', ha₂.ne', hc₃.ne', Real.pi_pos.ne']
  have hconv : (fun z : Fin d → ℝ ↦ ∫ y, becknerGaussian p₁ d y * becknerGaussian p₂ d (z - y)) =
      fun z ↦ ((Real.sqrt (Real.pi / (α₁ + α₂)) ^ d *
        Real.exp (-(Real.pi / c₃) * ∑ j, (z j) ^ 2) : ℝ) : ℂ) := by
    ext z
    have hid : ∀ y : Fin d → ℝ, becknerGaussian p₁ d y * becknerGaussian p₂ d (z - y) =
        ((Real.exp (-(Real.pi / c₃) * ∑ j, (z j) ^ 2) *
          Real.exp (-(α₁ + α₂) * ∑ j, (y j - (α₂ / (α₁ + α₂)) * z j) ^ 2) : ℝ) : ℂ) := by
      intro y
      rw [hg₁_eq, hg₂_eq]; dsimp only
      rw [← Complex.ofReal_mul]; congr 1
      simp_rw [Pi.sub_apply]
      rw [← Real.exp_add, ← Real.exp_add, ← hα_harm]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : α₁ + α₂ ≠ 0 := (add_pos hα₁ hα₂).ne'
      field_simp [hpos]; ring
    simp_rw [hid]
    rw [integral_complex_ofReal, integral_const_mul]
    let shift : Fin d → ℝ := fun j ↦ (α₂ / (α₁ + α₂)) * z j
    have htr : (∫ y : Fin d → ℝ, Real.exp (-(α₁ + α₂) * ∑ j, (y j - shift j) ^ 2)) =
        ∫ y : Fin d → ℝ, Real.exp (-(α₁ + α₂) * ∑ j, (y j) ^ 2) :=
      integral_sub_right_eq_self
        (fun u : Fin d → ℝ ↦ Real.exp (-(α₁ + α₂) * ∑ j, (u j) ^ 2)) shift
    rw [htr, integral_exp_neg_mul_sum_sq d (α₁ + α₂), mul_comm]
  have hn_conv : eLpNorm (fun z ↦ ∫ y, becknerGaussian p₁ d y * becknerGaussian p₂ d (z - y))
      p volume =
      ENNReal.ofReal (Real.sqrt (Real.pi / (α₁ + α₂)) ^ d) *
        ENNReal.ofReal ((Real.pi / ((Real.pi / c₃) * p.toReal)) ^
          ((d : ℝ) / (2 * p.toReal))) := by
    rw [hconv]
    have hsmul : (fun z : Fin d → ℝ ↦ ((Real.sqrt (Real.pi / (α₁ + α₂)) ^ d *
        Real.exp (-(Real.pi / c₃) * ∑ j, (z j) ^ 2) : ℝ) : ℂ)) =
        (Real.sqrt (Real.pi / (α₁ + α₂)) ^ d : ℝ) •
          fun z ↦ ((Real.exp (-(Real.pi / c₃) * ∑ j, (z j) ^ 2) : ℝ) : ℂ) := by
      ext z; simp
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity),
      eLpNorm_exp_neg_mul_sum_sq d (div_pos Real.pi_pos hc₃) hp_gt hp_top]
  have hq₁_pos : 0 < p₁.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp₁_top.ne
  have hq₂_pos : 0 < p₂.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp₂).ne' hp₂_top.ne
  have hbt_nn : 0 ≤ becknerTrilinearConst c₁ c₂ c₃ ^ d :=
    pow_nonneg (becknerTrilinearConst_pos hc₁ hc₂ hc₃ hc₁' hc₂' hc₃').le d
  refine ⟨?_, hn₁ ▸ ENNReal.ofReal_lt_top, ?_, hn₂ ▸ ENNReal.ofReal_lt_top, ?_⟩
  · rw [hn₁]; exact ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (div_pos Real.pi_pos (mul_pos hα₁ hq₁_pos)) _)
  · rw [hn₂]; exact ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (div_pos Real.pi_pos (mul_pos hα₂ hq₂_pos)) _)
  · rw [hn_conv, hn₁, hn₂,
      becknerEuclideanYoungConst_eq_becknerTrilinearConst_pow hp₁ hp₁_top hp₂ hp₂_top hp₁₂ d,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hbt_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hbt_nn (by positivity))]
    congr 1
    have hq₁_simp : Real.pi / (α₁ * p₁.toReal) = a₁ * c₁ := by
      rw [hp₁_tr]; dsimp [α₁]; field_simp [ha₁.ne', hc₁.ne', Real.pi_pos.ne']
    have hq₂_simp : Real.pi / (α₂ * p₂.toReal) = a₂ * c₂ := by
      rw [hp₂_tr]; dsimp [α₂]; field_simp [ha₂.ne', hc₂.ne', Real.pi_pos.ne']
    have hr_simp : Real.pi / ((Real.pi / c₃) * p.toReal) = a₃ * c₃ := by
      rw [hp_tr]; field_simp [ha₃.ne', hc₃.ne', Real.pi_pos.ne']
    have hpi_sum : Real.pi / (α₁ + α₂) = a₁ * a₂ / c₃ := by
      rw [hα_sum]; field_simp [ha₁.ne', ha₂.ne', hc₃.ne', Real.pi_pos.ne']
    rw [hq₁_simp, hq₂_simp, hr_simp, hpi_sum, becknerTrilinearConst_def]
    have hexp₁ : (d : ℝ) / (2 * p₁.toReal) = c₁ * ((d : ℝ) / 2) := by
      rw [hp₁_tr]; field_simp [hc₁.ne']
    have hexp₂ : (d : ℝ) / (2 * p₂.toReal) = c₂ * ((d : ℝ) / 2) := by
      rw [hp₂_tr]; field_simp [hc₂.ne']
    have hexp₃ : (d : ℝ) / (2 * p.toReal) = a₃ * ((d : ℝ) / 2) := by
      rw [hp_tr]; field_simp [ha₃.ne']
    rw [hexp₁, hexp₂, hexp₃,
      Real.sqrt_eq_rpow (a₁ * a₂ / c₃), ← Real.rpow_natCast _ d,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * d = (d : ℝ) / 2 by ring,
      Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow ha₁.le hc₁.le, Real.mul_rpow ha₂.le hc₂.le, Real.mul_rpow ha₃.le hc₃.le]
    have ha₁_id : a₁ ^ a₁ * a₁ ^ c₁ = a₁ := by
      rw [← Real.rpow_add ha₁, show a₁ + c₁ = 1 by dsimp [a₁]; ring, Real.rpow_one]
    have ha₂_id : a₂ ^ a₂ * a₂ ^ c₂ = a₂ := by
      rw [← Real.rpow_add ha₂, show a₂ + c₂ = 1 by dsimp [a₂]; ring, Real.rpow_one]
    have hc₃_id : c₃ ^ a₃ * c₃ ^ c₃ = c₃ := by
      rw [← Real.rpow_add hc₃, show a₃ + c₃ = 1 by dsimp [a₃]; ring, Real.rpow_one]
    have hden_ne : c₁ ^ c₁ * c₂ ^ c₂ * c₃ ^ c₃ ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff hden_ne hc₃.ne']
    calc (a₁ ^ a₁ * a₂ ^ a₂ * a₃ ^ a₃) * (a₁ ^ c₁ * c₁ ^ c₁) * (a₂ ^ c₂ * c₂ ^ c₂) * c₃
        = (a₁ ^ a₁ * a₁ ^ c₁) * (a₂ ^ a₂ * a₂ ^ c₂) * a₃ ^ a₃ * c₁ ^ c₁ * c₂ ^ c₂ * c₃ := by ring
      _ = a₁ * a₂ * a₃ ^ a₃ * c₁ ^ c₁ * c₂ ^ c₂ * (c₃ ^ a₃ * c₃ ^ c₃) := by
          rw [ha₁_id, ha₂_id, hc₃_id]
      _ = a₁ * a₂ * (a₃ ^ a₃ * c₃ ^ a₃) * (c₁ ^ c₁ * c₂ ^ c₂ * c₃ ^ c₃) := by ring

/-- **Compactly supported Euclidean sharpness witnesses**: for interior exponents
$1 < p_1, p_2 < \infty$ with $1 < p_1^{-1} + p_2^{-1}$ and any $Y_1 < Y_{\mathbb{R}^d}(p_1, p_2)$,
radial tent truncations of Beckner's isotropic Gaussians yield continuous nonnegative functions
supported in a ball around $0 \in \mathbb{R}^d$ whose convolution exceeds $Y_1$ times the product
of their $L^{p_i}$ norms. -/
theorem exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst {d : ℕ} {p₁ p₂ : ℝ≥0∞}
    (hp₁ : 1 < p₁) (hp₁_top : p₁ < ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞)
    (hp₁₂ : 1 < p₁⁻¹ + p₂⁻¹) {Y₁ : ℝ} (hY₁ : Y₁ < becknerEuclideanYoungConst p₁ p₂ d) :
    ∃ (R : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < R ∧
      Continuous f₁ ∧ Continuous f₂ ∧ (∀ u, 0 ≤ f₁ u) ∧ (∀ u, 0 ≤ f₂ u) ∧
      Function.support f₁ ⊆ Metric.ball 0 R ∧ Function.support f₂ ⊆ Metric.ball 0 R ∧
      0 < ∫⁻ u, ENNReal.ofReal (f₁ u ^ p₁.toReal) ∂volume ∧
      ∫⁻ u, ENNReal.ofReal (f₁ u ^ p₁.toReal) ∂volume < ∞ ∧
      0 < ∫⁻ u, ENNReal.ofReal (f₂ u ^ p₂.toReal) ∂volume ∧
      ∫⁻ u, ENNReal.ofReal (f₂ u ^ p₂.toReal) ∂volume < ∞ ∧
      ENNReal.ofReal Y₁ * (∫⁻ u, ENNReal.ofReal (f₁ u ^ p₁.toReal) ∂volume) ^ (1 / p₁.toReal) *
          (∫⁻ u, ENNReal.ofReal (f₂ u ^ p₂.toReal) ∂volume) ^ (1 / p₂.toReal) <
        (∫⁻ z, (∫⁻ y, ENNReal.ofReal (f₁ y * f₂ (z - y)) ∂volume) ^
          ((p₁⁻¹ + p₂⁻¹ - 1)⁻¹).toReal ∂volume) ^ (1 / ((p₁⁻¹ + p₂⁻¹ - 1)⁻¹).toReal) := by
  obtain ⟨hc₁, hc₁', hc₂, hc₂', _, _⟩ :=
    interior_inv_toReal_bounds hp₁ hp₁_top hp₂ hp₂_top hp₁₂
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  have hp_gt : 1 < p := by
    dsimp [p]; rw [← ENNReal.inv_lt_one, inv_inv]
    exact ENNReal.sub_lt_of_lt_add hp₁₂.le
      (ENNReal.add_lt_add (ENNReal.inv_lt_one.mpr hp₁) (ENNReal.inv_lt_one.mpr hp₂))
  have hp_top : p ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp₁₂).ne'
  set q₁ := p₁.toReal; set q₂ := p₂.toReal; set r := p.toReal
  have hq₁0 : 0 < q₁ := ENNReal.toReal_pos (zero_lt_one.trans hp₁).ne' hp₁_top.ne
  have hq₂0 : 0 < q₂ := ENNReal.toReal_pos (zero_lt_one.trans hp₂).ne' hp₂_top.ne
  have hr0 : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans hp_gt).ne' hp_top
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let g : ℝ≥0∞ → (Fin d → ℝ) → ℝ := fun q x ↦
    Real.exp (-Real.pi * (1 - q⁻¹.toReal)⁻¹ * ∑ j, (x j) ^ 2)
  let G₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ g p₁ (e u)
  let G₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ g p₂ (e u)
  have hG₁_c : Continuous G₁ := by dsimp [G₁, g]; fun_prop
  have hG₂_c : Continuous G₂ := by dsimp [G₂, g]; fun_prop
  have mp : MeasurePreserving (e : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have me : MeasurableEmbedding (e : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    e.toHomeomorph.measurableEmbedding
  have hm_bg : ∀ q, Measurable (becknerGaussian q d) := fun q ↦ by
    rw [becknerGaussian_def]; fun_prop
  obtain ⟨hg₁_pos, hg₁_fin, hg₂_pos, hg₂_fin, hg_conv⟩ :=
    eLpNorm_conv_becknerGaussian_eq hp₁ hp₁_top hp₂ hp₂_top hp₁₂ d
  set IG₁ := ∫⁻ u, ENNReal.ofReal (G₁ u ^ q₁) ∂volume
  set IG₂ := ∫⁻ u, ENNReal.ofReal (G₂ u ^ q₂) ∂volume
  have hn₁ : eLpNorm (becknerGaussian p₁ d) p₁ volume = IG₁ ^ (1 / q₁) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₁).ne' hp₁_top.ne
      (hm_bg p₁).aestronglyMeasurable]
    dsimp [IG₁]; rw [← mp.lintegral_comp_emb me]; congr 1; refine lintegral_congr fun u ↦ ?_
    rw [becknerGaussian_apply, complex_enorm_ofReal_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq₁0.le]
  have hn₂ : eLpNorm (becknerGaussian p₂ d) p₂ volume = IG₂ ^ (1 / q₂) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₂).ne' hp₂_top.ne
      (hm_bg p₂).aestronglyMeasurable]
    dsimp [IG₂]; rw [← mp.lintegral_comp_emb me]; congr 1; refine lintegral_congr fun u ↦ ?_
    rw [becknerGaussian_apply, complex_enorm_ofReal_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq₂0.le]
  have hIG₁_pos : 0 < IG₁ := by
    by_contra! h0; rw [le_zero_iff.mp h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq₁0)] at hn₁
    exact hg₁_pos.ne' hn₁
  have hIG₂_pos : 0 < IG₂ := by
    by_contra! h0; rw [le_zero_iff.mp h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq₂0)] at hn₂
    exact hg₂_pos.ne' hn₂
  have hIG₁_fin : IG₁ < ∞ := by
    by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq₁0)] at hn₁
    exact hg₁_fin.ne hn₁
  have hIG₂_fin : IG₂ < ∞ := by
    by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq₂0)] at hn₂
    exact hg₂_fin.ne hn₂
  have hconv_E : (∫⁻ w, (∫⁻ u, ENNReal.ofReal (G₁ u * G₂ (w - u)) ∂volume) ^ r
      ∂volume) ^ (1 / r) =
      ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) * IG₁ ^ (1 / q₁) * IG₂ ^ (1 / q₂) := by
    rw [← hn₁, ← hn₂, ← hg_conv]
    have hc_asm : AEStronglyMeasurable
        (fun z ↦ ∫ y, becknerGaussian p₁ d y * becknerGaussian p₂ d (z - y)) volume :=
      (hm_bg p₁).aestronglyMeasurable.convolution (ContinuousLinearMap.mul ℝ ℂ)
        (hm_bg p₂).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp_gt).ne' hp_top hc_asm,
      ← mp.lintegral_comp_emb me]
    congr 1; refine lintegral_congr fun w ↦ ?_; congr 1
    have hα₁ : 0 < Real.pi * (1 - p₁⁻¹.toReal)⁻¹ :=
      mul_pos Real.pi_pos (inv_pos.mpr (sub_pos.mpr hc₁'))
    have hint : Integrable (fun y : Fin d → ℝ ↦ g p₁ y * g p₂ (e w - y)) volume := by
      refine (integrable_exp_neg_mul_sum_sq d hα₁).mono' (by dsimp [g]; fun_prop)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      have hα₂ : 0 < Real.pi * (1 - p₂⁻¹.toReal)⁻¹ :=
        mul_pos Real.pi_pos (inv_pos.mpr (sub_pos.mpr hc₂'))
      have hle1 : g p₂ (e w - y) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have heq1 : g p₁ y = Real.exp (-(Real.pi * (1 - p₁⁻¹.toReal)⁻¹) * ∑ j, (y j) ^ 2) := by
        dsimp [g]; ring_nf
      rw [← heq1]; exact mul_le_of_le_one_right (Real.exp_pos _).le hle1
    have hcast : (fun y : Fin d → ℝ ↦
        becknerGaussian p₁ d y * becknerGaussian p₂ d (e w - y)) =
        fun y ↦ ((g p₁ y * g p₂ (e w - y) : ℝ) : ℂ) := by
      ext y; simp [becknerGaussian_apply, g]
    rw [hcast, integral_complex_ofReal,
      complex_enorm_ofReal_of_nonneg (integral_nonneg fun _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← mp.lintegral_comp_emb me]
    rfl
  let χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n u ↦ max 0 (1 - ‖u‖ / ((n : ℝ) + 1))
  let f₁_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n u ↦ χ n u * G₁ u
  let f₂_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n u ↦ χ n u * G₂ u
  have hχ_c : ∀ n, Continuous (χ n) := fun n ↦
    continuous_const.max (continuous_const.sub (continuous_norm.div_const _))
  have hf₁_c : ∀ n, Continuous (f₁_n n) := fun n ↦ (hχ_c n).mul hG₁_c
  have hf₂_c : ∀ n, Continuous (f₂_n n) := fun n ↦ (hχ_c n).mul hG₂_c
  have hχ_nn : ∀ n u, 0 ≤ χ n u := fun _ _ ↦ le_max_left _ _
  have hχ_le1 : ∀ n u, χ n u ≤ 1 := fun n u ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (norm_nonneg u) (by positivity)))
  have hχ_mono : ∀ u, Monotone (fun n ↦ χ n u) := fun u m n hmn ↦
    max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (norm_nonneg u)
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) 1)
  have hχ_lim : ∀ u, Tendsto (fun n : ℕ ↦ χ n u) atTop (𝓝 1) := fun u ↦ by
    have hdiv : Tendsto (fun n : ℕ ↦ ‖u‖ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using
      (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  have hmono_pt : ∀ w u, Monotone (fun n ↦ ENNReal.ofReal (f₁_n n u * f₂_n n (w - u))) :=
    fun w u m n hmn ↦ ENNReal.ofReal_le_ofReal (mul_le_mul
      (mul_le_mul_of_nonneg_right (hχ_mono u hmn) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right (hχ_mono (w - u) hmn) (Real.exp_pos _).le)
      (mul_nonneg (hχ_nn m _) (Real.exp_pos _).le)
      (mul_nonneg (hχ_nn n _) (Real.exp_pos _).le))
  have hsup_pt : ∀ w u, (⨆ n, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u))) =
      ENNReal.ofReal (G₁ u * G₂ (w - u)) := fun w u ↦
    iSup_eq_of_tendsto (hmono_pt w u) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [f₁_n, f₂_n] using
        ((hχ_lim u).mul_const (G₁ u)).mul ((hχ_lim (w - u)).mul_const (G₂ (w - u)))))
  have hm_in : ∀ w n, Measurable (fun u ↦ ENNReal.ofReal (f₁_n n u * f₂_n n (w - u))) :=
    fun w n ↦ ENNReal.continuous_ofReal.measurable.comp
      (((hf₁_c n).mul ((hf₂_c n).comp (continuous_const.sub continuous_id))).measurable)
  have hm_out : ∀ n, Measurable (fun w ↦
      (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r) := fun n ↦ by
    have hpm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (f₁_n n q.2 * f₂_n n (q.1 - q.2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hf₁_c n).comp continuous_snd).mul
          ((hf₂_c n).comp (continuous_fst.sub continuous_snd))).measurable
    exact hpm.lintegral_prod_right'.pow_const r
  have hmono_out : Monotone (fun n (w : EuclideanSpace ℝ (Fin d)) ↦
      (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r) :=
    fun m n hmn w ↦ ENNReal.rpow_le_rpow (lintegral_mono fun u ↦ hmono_pt w u hmn) hr0.le
  have hsup_all : (⨆ n, (∫⁻ w, (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r
      ∂volume) ^ (1 / r)) =
      ENNReal.ofReal (becknerEuclideanYoungConst p₁ p₂ d) * IG₁ ^ (1 / q₁) * IG₂ ^ (1 / q₂) := by
    rw [← hconv_E]
    change (⨆ n, ENNReal.orderIsoRpow (1 / r) (one_div_pos.mpr hr0)
      (∫⁻ w, (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r ∂volume)) = _
    rw [← (ENNReal.orderIsoRpow (1 / r) (one_div_pos.mpr hr0)).map_iSup,
      ← lintegral_iSup hm_out hmono_out]
    change (∫⁻ w, ⨆ n, (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r
      ∂volume) ^ (1 / r) = _
    congr 1; refine lintegral_congr fun w ↦ ?_
    change (⨆ n, ENNReal.orderIsoRpow r hr0
      (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume)) = _
    rw [← (ENNReal.orderIsoRpow r hr0).map_iSup, ← lintegral_iSup (hm_in w)
      (fun m n hmn u ↦ hmono_pt w u hmn)]
    exact congrArg (fun k ↦ k ^ r) (lintegral_congr fun u ↦ hsup_pt w u)
  have hprod_pos : 0 < IG₁ ^ (1 / q₁) * IG₂ ^ (1 / q₂) :=
    ENNReal.mul_pos (ENNReal.rpow_pos hIG₁_pos hIG₁_fin.ne).ne'
      (ENNReal.rpow_pos hIG₂_pos hIG₂_fin.ne).ne'
  have hprod_fin : IG₁ ^ (1 / q₁) * IG₂ ^ (1 / q₂) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIG₁_fin.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIG₂_fin.ne)
  have hlt_sup : ENNReal.ofReal Y₁ * IG₁ ^ (1 / q₁) * IG₂ ^ (1 / q₂) <
      ⨆ n, (∫⁻ w, (∫⁻ u, ENNReal.ofReal (f₁_n n u * f₂_n n (w - u)) ∂volume) ^ r
        ∂volume) ^ (1 / r) := by
    rw [hsup_all, mul_assoc, mul_assoc]
    exact ENNReal.mul_lt_mul_left hprod_pos.ne' hprod_fin.ne
      ((ENNReal.ofReal_lt_ofReal_iff (becknerEuclideanYoungConst_pos p₁ p₂ d)).mpr hY₁)
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_sup
  have hsupp_χ : Function.support (χ N) ⊆ Metric.ball 0 ((N : ℝ) + 1) := fun u hu ↦ by
    have hpos : 0 < 1 - ‖u‖ / ((N : ℝ) + 1) := by
      by_contra! hle; exact hu (max_eq_left hle)
    rw [Metric.mem_ball, dist_zero_right]
    exact (div_lt_one (by positivity)).mp (by linarith)
  have hI1_le : ∫⁻ u, ENNReal.ofReal (f₁_n N u ^ q₁) ∂volume ≤ IG₁ :=
    lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg (hχ_nn N u) (Real.exp_pos _).le)
      (mul_le_of_le_one_left (Real.exp_pos _).le (hχ_le1 N u)) hq₁0.le)
  have hI2_le : ∫⁻ u, ENNReal.ofReal (f₂_n N u ^ q₂) ∂volume ≤ IG₂ :=
    lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (mul_nonneg (hχ_nn N u) (Real.exp_pos _).le)
      (mul_le_of_le_one_left (Real.exp_pos _).le (hχ_le1 N u)) hq₂0.le)
  have hI1_pos : 0 < ∫⁻ u, ENNReal.ofReal (f₁_n N u ^ q₁) ∂volume := by
    have hc_pow : Continuous (fun u ↦ f₁_n N u ^ q₁) :=
      (hf₁_c N).rpow_const fun _ ↦ Or.inr hq₁0.le
    rw [lintegral_pos_iff_support (f := fun u ↦ ENNReal.ofReal (f₁_n N u ^ q₁))
      (ENNReal.continuous_ofReal.comp hc_pow).measurable]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
        Function.support (fun u ↦ ENNReal.ofReal (f₁_n N u ^ q₁)) := by
      simp [f₁_n, χ, G₁, g]
    exact (isOpen_compl_singleton.preimage (ENNReal.continuous_ofReal.comp hc_pow)).measure_pos
      volume ⟨0, h0_mem⟩
  have hI2_pos : 0 < ∫⁻ u, ENNReal.ofReal (f₂_n N u ^ q₂) ∂volume := by
    have hc_pow : Continuous (fun u ↦ f₂_n N u ^ q₂) :=
      (hf₂_c N).rpow_const fun _ ↦ Or.inr hq₂0.le
    rw [lintegral_pos_iff_support (f := fun u ↦ ENNReal.ofReal (f₂_n N u ^ q₂))
      (ENNReal.continuous_ofReal.comp hc_pow).measurable]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
        Function.support (fun u ↦ ENNReal.ofReal (f₂_n N u ^ q₂)) := by
      simp [f₂_n, χ, G₂, g]
    exact (isOpen_compl_singleton.preimage (ENNReal.continuous_ofReal.comp hc_pow)).measure_pos
      volume ⟨0, h0_mem⟩
  refine ⟨(N : ℝ) + 1, f₁_n N, f₂_n N, by positivity, hf₁_c N, hf₂_c N,
    fun u ↦ mul_nonneg (hχ_nn N u) (Real.exp_pos _).le,
    fun u ↦ mul_nonneg (hχ_nn N u) (Real.exp_pos _).le,
    (Function.support_mul_subset_left _ _).trans hsupp_χ,
    (Function.support_mul_subset_left _ _).trans hsupp_χ,
    hI1_pos, hI1_le.trans_lt hIG₁_fin, hI2_pos, hI2_le.trans_lt hIG₂_fin, ?_⟩
  exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hI1_le (by positivity)))
    (ENNReal.rpow_le_rpow hI2_le (by positivity))).trans_lt hN

end MeasureTheory
