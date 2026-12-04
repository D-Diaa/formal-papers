/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier Symbol and $\ell^2(\mathbb{Z})$ Bounds for Truncated Mellin Difference Kernels

Piecewise-linear cutoff ramp $\eta(t) = \max(0, \min(1, 2 - 2 t))$, the discrete Mellin
difference kernel $K_{u,N}(k) = \eta(k / N)\bigl((k + 1)^{-i u} - k^{-i u}\bigr)$ ($k \ge 1$),
$K_{u,N}(0) = 1$, its total-summation partner $a_{u,N}$, the uniform $O((1 + |u|)^2)$ Fourier
symbol bound on $[-\pi, \pi]$, and the resulting uniform $\ell^2(\mathbb{Z})$ convolution
estimate.

## Main declarations

* `MeasureTheory.mellinRamp`: piecewise-linear cutoff ramp on $[1/2, 1]$.
* `MeasureTheory.mellinDiffRampKernel`: smoothly truncated discrete difference kernel on
  $\mathbb{Z}$.
* `MeasureTheory.mellinTotalKernel`: boundary-summation kernel whose difference with
  `mellinDiffRampKernel` has unit $\ell^1(\mathbb{Z})$ norm.
* `MeasureTheory.mellinDiffConv`, `MeasureTheory.mellinTotalConv`: discrete convolution
  operators on $\mathbb{Z} \to \mathbb{C}$.
* `MeasureTheory.norm_mellinDiffRampKernel_fourier_le`: uniform $O((1 + |u|)^2)$ symbol bound.
* `MeasureTheory.eLpNorm_mellinDiffConv_two_le`: uniform $\ell^2(\mathbb{Z})$ convolution bound.
* `MeasureTheory.eLpNorm_mellinRampDiffConv_le`: $\ell^q(\mathbb{Z})$ contraction ($1 \le q \le
  \infty$) for the ramp-difference remainder kernel.

## Source correspondence

* Literature: Coifman–Rochberg–Weiss (1978); Cowling (1983), *Ann. of Math.* (2) **117**,
  267–283.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators
open Filter MeasureTheory Set

namespace MeasureTheory

/-! ### 1. Piecewise-Linear Ramp and Mellin Difference Kernels -/

/-- Piecewise-linear cutoff ramp $\eta(t) = \max(0, \min(1, 2 - 2 t))$ equal to $1$ on
$(-\infty, 1/2]$ and $0$ on $[1, \infty)$. -/
def mellinRamp (t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t))

/-- Definitional unfolding of `MeasureTheory.mellinRamp`. -/
lemma mellinRamp_def (t : ℝ) : mellinRamp t = max 0 (min 1 (2 - 2 * t)) :=
  rfl

/-- Nonnegativity of `mellinRamp`. -/
lemma mellinRamp_nonneg (t : ℝ) : 0 ≤ mellinRamp t := le_max_left _ _

/-- Upper bound `mellinRamp t ≤ 1`. -/
lemma mellinRamp_le_one (t : ℝ) : mellinRamp t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- Constant value `mellinRamp t = 1` for `t ≤ 1 / 2`. -/
lemma mellinRamp_eq_one_of_le {t : ℝ} (ht : t ≤ 1 / 2) : mellinRamp t = 1 := by
  have h : 1 ≤ 2 - 2 * t := by linarith
  simp [mellinRamp, min_eq_left h]

/-- Vanishing of `mellinRamp t` for `1 ≤ t`. -/
lemma mellinRamp_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) : mellinRamp t = 0 := by
  have h1 : 2 - 2 * t ≤ 0 := by linarith
  have h2 : min 1 (2 - 2 * t) ≤ 0 := (min_le_right _ _).trans h1
  simp [mellinRamp, h2]

/-- `mellinRamp` is monotone nonincreasing on `ℝ`. -/
lemma mellinRamp_antitone : Antitone mellinRamp := fun _ _ hab ↦
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- `mellinRamp` is $2$-Lipschitz on `ℝ`. -/
lemma abs_mellinRamp_sub_le (t₁ t₂ : ℝ) : |mellinRamp t₁ - mellinRamp t₂| ≤ 2 * |t₁ - t₂| := by
  have h1 : |min (1 : ℝ) (2 - 2 * t₁) - min (1 : ℝ) (2 - 2 * t₂)| ≤
      |(2 - 2 * t₁) - (2 - 2 * t₂)| := by
    rw [abs_sub_le_iff]
    constructor <;> grind
  have h2 : |mellinRamp t₁ - mellinRamp t₂| ≤
      |min (1 : ℝ) (2 - 2 * t₁) - min (1 : ℝ) (2 - 2 * t₂)| := by
    rw [abs_sub_le_iff]
    constructor <;> grind [mellinRamp]
  refine h2.trans (h1.trans ?_)
  rw [show (2 - 2 * t₁) - (2 - 2 * t₂) = -2 * (t₁ - t₂) by ring, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Smoothly truncated discrete Mellin difference kernel on $\mathbb{Z}$:
$K_{u, N}(0) = 1$, $K_{u, N}(k) = \eta(k / N)\bigl((k+1)^{-iu} - k^{-iu}\bigr)$ for $k \ge 1$,
and $0$ otherwise. -/
def mellinDiffRampKernel (u : ℝ) (N : ℕ) (k : ℤ) : ℂ :=
  if k = 0 then 1
  else if 1 ≤ k ∧ N ≠ 0 then
    (mellinRamp ((k : ℝ) / N) : ℂ) *
      (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (k : ℂ) ^ (-Complex.I * (u : ℂ)))
  else 0

/-- Definitional unfolding of `MeasureTheory.mellinDiffRampKernel`. -/
theorem mellinDiffRampKernel_def (u : ℝ) (N : ℕ) (k : ℤ) :
    mellinDiffRampKernel u N k =
      if k = 0 then 1
      else if 1 ≤ k ∧ N ≠ 0 then
        (mellinRamp ((k : ℝ) / N) : ℂ) *
          (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (k : ℂ) ^ (-Complex.I * (u : ℂ)))
      else 0 :=
  rfl

/-- Normalization `mellinDiffRampKernel u N 0 = 1`. -/
@[simp]
theorem mellinDiffRampKernel_zero (u : ℝ) (N : ℕ) : mellinDiffRampKernel u N 0 = 1 := by
  simp [mellinDiffRampKernel]

/-- Vanishing of `mellinDiffRampKernel u N k` at negative indices `k < 0`. -/
theorem mellinDiffRampKernel_of_neg {u : ℝ} {N : ℕ} {k : ℤ} (hk : k < 0) :
    mellinDiffRampKernel u N k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ (1 ≤ k ∧ N ≠ 0) := by omega
  simp [mellinDiffRampKernel, hk0, hnot]

/-- Vanishing of `mellinDiffRampKernel u N k` beyond the cutoff `N ≤ k` (`k ≠ 0`). -/
theorem mellinDiffRampKernel_of_ge {u : ℝ} {N : ℕ} {k : ℤ} (hk : (N : ℤ) ≤ k) (hk0 : k ≠ 0) :
    mellinDiffRampKernel u N k = 0 := by
  simp only [mellinDiffRampKernel, hk0, ↓reduceIte]
  split_ifs with h
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2)
    have hge : 1 ≤ (k : ℝ) / N := (one_le_div hNpos).mpr (by exact_mod_cast hk)
    simp [mellinRamp_eq_zero_of_ge hge]
  · rfl

/-- Exact difference formula `(k + 1)^{-iu} - k^{-iu}` in the plateau `1 ≤ k`, `2 * k ≤ N`. -/
theorem mellinDiffRampKernel_eq_of_pos_le {u : ℝ} {N : ℕ} {k : ℤ} (hk : 1 ≤ k)
    (hkN : 2 * k ≤ N) :
    mellinDiffRampKernel u N k =
      ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (k : ℂ) ^ (-Complex.I * (u : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hle : (k : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos zero_lt_two]
    linarith [show (2 : ℝ) * k ≤ N by exact_mod_cast hkN]
  simp [mellinDiffRampKernel, hk0, hk, hN0, mellinRamp_eq_one_of_le hle]

/-- Summation-by-parts total kernel on $\mathbb{Z}$ associated with the ramp weights
$b_{u,N}(k) = \eta(k / N) (k + 1)^{-iu}$ for $0 \le k \le N$. -/
def mellinTotalKernel (u : ℝ) (N : ℕ) (k : ℤ) : ℂ :=
  if k = 0 then 1
  else if 1 ≤ k ∧ k ≤ N ∧ N ≠ 0 then
    (mellinRamp ((k : ℝ) / N) : ℂ) * ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) -
      (mellinRamp (((k : ℝ) - 1) / N) : ℂ) * (k : ℂ) ^ (-Complex.I * (u : ℂ))
  else 0

/-- Normalization `mellinTotalKernel u N 0 = 1`. -/
theorem mellinTotalKernel_zero (u : ℝ) (N : ℕ) : mellinTotalKernel u N 0 = 1 := by
  simp [mellinTotalKernel]

/-- Vanishing of `mellinTotalKernel u N k` at negative indices `k < 0`. -/
theorem mellinTotalKernel_of_neg {u : ℝ} {N : ℕ} {k : ℤ} (hk : k < 0) :
    mellinTotalKernel u N k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬ (1 ≤ k ∧ k ≤ (N : ℤ) ∧ N ≠ 0) := by omega
  simp [mellinTotalKernel, hk0, hnot]

/-- Vanishing of `mellinTotalKernel u N k` above the upper truncation cutoff `N < k`. -/
theorem mellinTotalKernel_of_gt {u : ℝ} {N : ℕ} {k : ℤ} (hk : (N : ℤ) < k) :
    mellinTotalKernel u N k = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [mellinTotalKernel, hk0, not_le.mpr hk]

/-- Definitional unfolding of `MeasureTheory.mellinTotalKernel`. -/
theorem mellinTotalKernel_def (u : ℝ) (N : ℕ) (k : ℤ) :
    mellinTotalKernel u N k =
      if k = 0 then 1
      else if 1 ≤ k ∧ k ≤ N ∧ N ≠ 0 then
        (mellinRamp ((k : ℝ) / N) : ℂ) * ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) -
          (mellinRamp (((k : ℝ) - 1) / N) : ℂ) * (k : ℂ) ^ (-Complex.I * (u : ℂ))
      else 0 :=
  rfl

/-- Explicit formula for `mellinTotalKernel u N k` when `1 ≤ k ≤ N` and `N ≠ 0`. -/
theorem mellinTotalKernel_of_mem {u : ℝ} {N : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hN0 : N ≠ 0) :
    mellinTotalKernel u N k =
      (mellinRamp ((k : ℝ) / N) : ℂ) * ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) -
        (mellinRamp (((k : ℝ) - 1) / N) : ℂ) * (k : ℂ) ^ (-Complex.I * (u : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  simp [mellinTotalKernel, hk0, hk1, hkN, hN0]

/-- Difference `mellinTotalKernel u N - mellinDiffRampKernel u N`, which has $\ell^1(\mathbb{Z})$
norm bounded by $1$. -/
def mellinRampDiffKernel (u : ℝ) (N : ℕ) (k : ℤ) : ℂ :=
  mellinTotalKernel u N k - mellinDiffRampKernel u N k

/-- Definitional unfolding of `MeasureTheory.mellinRampDiffKernel`. -/
theorem mellinRampDiffKernel_def (u : ℝ) (N : ℕ) (k : ℤ) :
    mellinRampDiffKernel u N k = mellinTotalKernel u N k - mellinDiffRampKernel u N k :=
  rfl

/-- Decomposition `mellinTotalKernel = mellinDiffRampKernel + mellinRampDiffKernel`. -/
theorem mellinTotalKernel_eq_add (u : ℝ) (N : ℕ) (k : ℤ) :
    mellinTotalKernel u N k = mellinDiffRampKernel u N k + mellinRampDiffKernel u N k := by
  simp [mellinRampDiffKernel]

/-- Vanishing of `mellinRampDiffKernel u N k` outside `[1, N] ∩ ℤ` (or when `N = 0`). -/
theorem mellinRampDiffKernel_of_not_mem {u : ℝ} {N : ℕ} {k : ℤ}
    (hk : ¬ (1 ≤ k ∧ k ≤ N ∧ N ≠ 0)) :
    mellinRampDiffKernel u N k = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [mellinRampDiffKernel, mellinTotalKernel, mellinDiffRampKernel]
  · simp only [mellinRampDiffKernel, mellinTotalKernel, mellinDiffRampKernel, hk0, ↓reduceIte,
      hk, zero_sub, neg_eq_zero]
    split_ifs with h2
    · have hgt : (N : ℤ) < k := by omega
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2.2)
      have hge : 1 ≤ (k : ℝ) / N := (one_le_div hNpos).mpr (by exact_mod_cast hgt.le)
      simp [mellinRamp_eq_zero_of_ge hge]
    · rfl

/-- Explicit formula for `mellinRampDiffKernel u N k` on `[1, N] ∩ ℤ` (`N ≠ 0`). -/
theorem mellinRampDiffKernel_of_mem {u : ℝ} {N : ℕ} {k : ℤ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hN0 : N ≠ 0) :
    mellinRampDiffKernel u N k =
      ((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) - 1) / N) : ℝ) : ℂ) *
        (k : ℂ) ^ (-Complex.I * (u : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  simp only [mellinRampDiffKernel, mellinTotalKernel, mellinDiffRampKernel, hk0, ↓reduceIte]
  split_ifs with h1 h2
  · push_cast; ring
  · exact absurd ⟨hk1, hN0⟩ h2
  · exact absurd ⟨hk1, hkN, hN0⟩ h1
  · exact absurd ⟨hk1, hkN, hN0⟩ h1

private lemma norm_real_cpow_neg_I {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ‖(x : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private lemma norm_int_cpow_neg_I {k : ℤ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 := by
  rw [← Complex.ofReal_intCast]
  exact norm_real_cpow_neg_I (by exact_mod_cast hk) u

/-- Uniform $\ell^1(\mathbb{Z})$ bound $\sum_{k=1}^N \|R_{u, N}(k)\| \le 1$ by telescoping the
cutoff ramp $\eta$. -/
theorem sum_norm_mellinRampDiffKernel_le (u : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖mellinRampDiffKernel u N k‖ ≤ 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hterm : ∀ k ∈ Finset.Icc (1 : ℤ) N,
      ‖mellinRampDiffKernel u N k‖ =
        mellinRamp (((k : ℝ) - 1) / N) - mellinRamp ((k : ℝ) / N) := fun k hk ↦ by
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    rw [mellinRampDiffKernel_of_mem hk1 hkN hN0, norm_mul, norm_int_cpow_neg_I hk1 u, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hanti : mellinRamp ((k : ℝ) / N) ≤ mellinRamp (((k : ℝ) - 1) / N) :=
      mellinRamp_antitone (div_le_div_of_nonneg_right (by linarith) hNpos.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc (1 : ℤ) M,
        (mellinRamp (((k : ℝ) - 1) / N) - mellinRamp ((k : ℝ) / N)) =
        mellinRamp 0 - mellinRamp ((M : ℝ) / N) := fun M hM ↦ by
    induction M, hM using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton]
      simp
    | succ m hm ih =>
      have hs : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
          insert ((m : ℤ) + 1) (Finset.Icc (1 : ℤ) m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [hs, Finset.sum_insert (by simp), ih]
      push_cast
      rw [add_sub_cancel_right]
      ring
  rw [htele N (Nat.pos_of_ne_zero hN0)]
  have h0 : mellinRamp 0 = 1 := mellinRamp_eq_one_of_le (by norm_num)
  have h1 : mellinRamp ((N : ℝ) / N) = 0 :=
    mellinRamp_eq_zero_of_ge (by rw [div_self hNpos.ne'])
  rw [h0, h1, sub_zero]

/-! ### 2. Kernel Estimates and First/Second Difference Bounds -/

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have heq : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · simp
  rw [heq, norm_mul, show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      2 * Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ) := by
    rw [Complex.sin]
    have h1 : -Complex.I * ((θ / 2 : ℝ) : ℂ) = -(((θ / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [h1]
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (θ / 2)|
      ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |θ| := by rw [abs_div, abs_two]; ring

private lemma norm_exp_I_mul_sub_exp_I_mul_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have heq : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [heq, norm_mul, show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_mul_sub_one_le (α - β)

private lemma norm_cpow_neg_I_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (u : ℝ) :
    ‖(y : ℂ) ^ (-Complex.I * (u : ℂ)) - (x : ℂ) ^ (-Complex.I * (u : ℂ))‖ ≤
      |u| * (y - x) / x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hx.le,
    show (Real.log y : ℂ) * (-Complex.I * (u : ℂ)) = Complex.I * ((-u * Real.log y : ℝ) : ℂ) by
      push_cast; ring,
    show (Real.log x : ℂ) * (-Complex.I * (u : ℂ)) = Complex.I * ((-u * Real.log x : ℝ) : ℂ) by
      push_cast; ring]
  refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
  rw [show -u * Real.log y - -u * Real.log x = -u * (Real.log y - Real.log x) by ring,
    abs_mul, abs_neg, ← Real.log_div hy.ne' hx.ne',
    abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hxy))]
  calc |u| * Real.log (y / x)
      ≤ |u| * (y / x - 1) := by gcongr; exact Real.log_le_sub_one_of_pos (div_pos hy hx)
    _ = |u| * (y - x) / x := by field_simp [hx.ne']

/-- First-difference kernel bound $\|K_{u,N}(k)\| \le |u| / k$ for $k \ge 1$. -/
theorem norm_mellinDiffRampKernel_le {u : ℝ} {N : ℕ} {k : ℤ} (hk : 1 ≤ k) :
    ‖mellinDiffRampKernel u N k‖ ≤ |u| / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  simp only [mellinDiffRampKernel, hk0, ↓reduceIte]
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellinRamp_nonneg _)]
    have hdiff := norm_cpow_neg_I_sub_le hkpos (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) u
    push_cast at hdiff ⊢
    rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, mul_one] at hdiff
    calc mellinRamp ((k : ℝ) / N) * ‖((k : ℂ) + 1) ^ (-Complex.I * (u : ℂ)) -
          (k : ℂ) ^ (-Complex.I * (u : ℂ))‖
        ≤ 1 * (|u| / (k : ℝ)) := mul_le_mul (mellinRamp_le_one _) hdiff (norm_nonneg _) zero_le_one
      _ = |u| / (k : ℝ) := one_mul _
  · rw [norm_zero]; positivity

private lemma norm_exp_I_mul_sub_one_sub_I_mul_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ 3 * t ^ 2 := by
  by_cases ht : |t| ≤ 1
  · have hw : ‖Complex.I * (t : ℂ)‖ ≤ 1 := by simpa using ht
    have hb := Complex.exp_bound (x := Complex.I * (t : ℂ)) hw (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two] at hb
    rw [show Complex.exp (Complex.I * (t : ℂ)) - (1 + Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ) by ring] at hb
    refine hb.trans ?_
    have hnorm : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
    rw [hnorm, sq_abs]
    norm_num at hb ⊢
    nlinarith [sq_nonneg t]
  · have hgt : 1 < |t| := lt_of_not_ge ht
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
    have htri : ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤
        ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [h1, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at htri
    nlinarith [sq_abs t]

private lemma norm_second_diff_cpow_le {k : ℤ} (hk : 1 ≤ k) (u : ℝ) :
    ‖(((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (k : ℂ) ^ (-Complex.I * (u : ℂ))) -
        (((k + 2 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) -
          ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)))‖ ≤
      (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set α : ℝ := u * Real.log (((k : ℝ) + 1) / (k : ℝ))
  set β : ℝ := u * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
  have hpow : ∀ x : ℝ, 0 < x → (x : ℂ) ^ (-Complex.I * (u : ℂ)) =
      Complex.exp (Complex.I * ((-u * Real.log x : ℝ) : ℂ)) := fun x hx ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
    congr 1; push_cast; ring
  have hlog1 : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) =
      Real.log (((k : ℝ) + 1) / (k : ℝ)) :=
    (Real.log_div hk1pos.ne' hkpos.ne').symm
  have hlog2 : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) =
      Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
    (Real.log_div hk2pos.ne' hk1pos.ne').symm
  have hmul_a : (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
      Complex.exp (Complex.I * (α : ℂ)) = ((k : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) := by
    rw [hpow ((k : ℝ) + 1) hk1pos, hpow (k : ℝ) hkpos, ← Complex.exp_add]
    congr 2; dsimp [α]; rw [← hlog1]; push_cast; ring
  have hmul_b : (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
      Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) =
        (((k : ℝ) + 2 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) := by
    rw [hpow ((k : ℝ) + 1) hk1pos, hpow ((k : ℝ) + 2) hk2pos, ← Complex.exp_add]
    congr 2; dsimp [β]; rw [← hlog2]; push_cast; ring
  have hfactor :
      (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (k : ℂ) ^ (-Complex.I * (u : ℂ))) -
        (((k + 2 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) -
          ((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ))) =
        -((((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ)) *
          ((Complex.exp (Complex.I * (α : ℂ)) - 1 - Complex.I * (α : ℂ)) +
            (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1 - Complex.I * ((-β : ℝ) : ℂ)) +
            Complex.I * ((α - β : ℝ) : ℂ))) := by
    have hlin : (Complex.exp (Complex.I * (α : ℂ)) - 1 - Complex.I * (α : ℂ)) +
        (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1 - Complex.I * ((-β : ℝ) : ℂ)) +
        Complex.I * ((α - β : ℝ) : ℂ) =
        Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 2 := by
      push_cast; ring
    rw [hlin, mul_sub, mul_add, hmul_a, hmul_b]
    push_cast
    ring
  have hnorm_pref : ‖(((k : ℝ) + 1 : ℝ) : ℂ) ^ (-Complex.I * (u : ℂ))‖ = 1 :=
    norm_real_cpow_neg_I hk1pos u
  have hα : |α| ≤ |u| / (k : ℝ) := by
    dsimp [α]
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg ((one_le_div hkpos).mpr (by linarith)))]
    have hl := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
    have hdiv : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hkpos.ne']; ring
    rw [hdiv] at hl
    calc |u| * Real.log (((k : ℝ) + 1) / (k : ℝ))
        ≤ |u| * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hl (abs_nonneg u)
      _ = |u| / (k : ℝ) := by ring
  have hβ : |β| ≤ |u| / (k : ℝ) := by
    dsimp [β]
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg ((one_le_div hk1pos).mpr (by linarith)))]
    have hl := Real.log_le_sub_one_of_pos (div_pos hk2pos hk1pos)
    have hdiv : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1pos.ne']; ring
    rw [hdiv] at hl
    calc |u| * Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
        ≤ |u| * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hl (abs_nonneg u)
      _ ≤ |u| * (1 / (k : ℝ)) := by gcongr; linarith
      _ = |u| / (k : ℝ) := by ring
  have hαβ : |α - β| ≤ |u| / (k : ℝ) ^ 2 := by
    dsimp [α, β]
    rw [← mul_sub, ← Real.log_div (div_pos hk1pos hkpos).ne' (div_pos hk2pos hk1pos).ne', abs_mul]
    have hratio : (((k : ℝ) + 1) / (k : ℝ)) / (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
        1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by
      field_simp [hkpos.ne', hk2pos.ne']; ring
    rw [hratio, abs_of_nonneg (Real.log_nonneg (by
      have : 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
      linarith))]
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) by positivity)
    rw [add_sub_cancel_left] at hl
    calc |u| * Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))
        ≤ |u| * (1 / ((k : ℝ) * ((k : ℝ) + 2))) := mul_le_mul_of_nonneg_left hl (abs_nonneg u)
      _ ≤ |u| * (1 / (k : ℝ) ^ 2) := by gcongr; nlinarith
      _ = |u| / (k : ℝ) ^ 2 := by ring
  rw [hfactor, norm_neg, norm_mul, hnorm_pref, one_mul]
  have h1 := norm_exp_I_mul_sub_one_sub_I_mul_le α
  have h2 := norm_exp_I_mul_sub_one_sub_I_mul_le (-β)
  have h3 : ‖Complex.I * ((α - β : ℝ) : ℂ)‖ = |α - β| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hαsq : α ^ 2 ≤ u ^ 2 / (k : ℝ) ^ 2 := by
    rw [← sq_abs α, ← sq_abs u, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg α) hα 2
  have hβsq : (-β) ^ 2 ≤ u ^ 2 / (k : ℝ) ^ 2 := by
    rw [neg_sq, ← sq_abs β, ← sq_abs u, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg β) hβ 2
  have htri : ‖(Complex.exp (Complex.I * (α : ℂ)) - 1 - Complex.I * (α : ℂ)) +
      (Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1 - Complex.I * ((-β : ℝ) : ℂ)) +
      Complex.I * ((α - β : ℝ) : ℂ)‖ ≤
      ‖Complex.exp (Complex.I * (α : ℂ)) - 1 - Complex.I * (α : ℂ)‖ +
        ‖Complex.exp (Complex.I * ((-β : ℝ) : ℂ)) - 1 - Complex.I * ((-β : ℝ) : ℂ)‖ +
        ‖Complex.I * ((α - β : ℝ) : ℂ)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [show (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 =
      3 * (u ^ 2 / (k : ℝ) ^ 2) + 3 * (u ^ 2 / (k : ℝ) ^ 2) + |u| / (k : ℝ) ^ 2 by ring]
  linarith [htri, h1, h2, h3, hαsq, hβsq, hαβ]

/-- Discrete second-difference bound on $\|K_{u, N}(k) - K_{u, N}(k + 1)\|$ for $k \ge 1$. -/
theorem norm_mellinDiffRampKernel_sub_succ_le {u : ℝ} {N : ℕ} {k : ℤ} (hk : 1 ≤ k) :
    ‖mellinDiffRampKernel u N k - mellinDiffRampKernel u N (k + 1)‖ ≤
      (if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
        2 * |u| / ((N : ℝ) * (k : ℝ)) else 0) + (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := by
  have hk0 : k ≠ 0 := by omega
  have hk10 : k + 1 ≠ 0 := by omega
  have hk1 : 1 ≤ k + 1 := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hN : N = 0
  · subst hN
    rw [show mellinDiffRampKernel u 0 k = 0 by simp [mellinDiffRampKernel, hk0],
      show mellinDiffRampKernel u 0 (k + 1) = 0 by simp [mellinDiffRampKernel, hk10],
      sub_self, norm_zero]
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set Δ : ℤ → ℂ := fun j ↦
    ((j + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - (j : ℂ) ^ (-Complex.I * (u : ℂ))
  have hk_eq : mellinDiffRampKernel u N k = (mellinRamp ((k : ℝ) / N) : ℂ) * Δ k := by
    simp [mellinDiffRampKernel, hk0, hk, hN, Δ]
  have hk1_eq : mellinDiffRampKernel u N (k + 1) =
      (mellinRamp (((k : ℝ) + 1) / N) : ℂ) * Δ (k + 1) := by
    simp [mellinDiffRampKernel, hk10, hk1, hN, Δ]
  have hsplit : mellinDiffRampKernel u N k - mellinDiffRampKernel u N (k + 1) =
      ((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) * Δ (k + 1) +
        (mellinRamp ((k : ℝ) / N) : ℂ) * (Δ k - Δ (k + 1)) := by
    rw [hk_eq, hk1_eq]; push_cast; ring
  have hΔ1 : ‖Δ (k + 1)‖ ≤ |u| / (k : ℝ) := by
    have h := norm_cpow_neg_I_sub_le (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 2) u
    dsimp only [Δ]
    rw [show (k + 1 + 1 : ℤ) = k + 2 by omega]
    push_cast at h ⊢
    rw [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring, mul_one] at h
    exact h.trans (div_le_div_of_nonneg_left (abs_nonneg u) hkpos (by linarith))
  have hterm2 : ‖(mellinRamp ((k : ℝ) / N) : ℂ) * (Δ k - Δ (k + 1))‖ ≤
      (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellinRamp_nonneg _)]
    have hsd : ‖Δ k - Δ (k + 1)‖ ≤ (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := by
      dsimp only [Δ]
      rw [show (k + 1 + 1 : ℤ) = k + 2 by omega]
      exact norm_second_diff_cpow_le hk u
    calc mellinRamp ((k : ℝ) / N) * ‖Δ k - Δ (k + 1)‖
        ≤ 1 * ((6 * u ^ 2 + |u|) / (k : ℝ) ^ 2) :=
          mul_le_mul (mellinRamp_le_one _) hsd (norm_nonneg _) zero_le_one
      _ = (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := one_mul _
  have hterm1 :
      ‖((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) * Δ (k + 1)‖ ≤
        if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
          2 * |u| / ((N : ℝ) * (k : ℝ)) else 0 := by
    split_ifs with hwin
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hramp := abs_mellinRamp_sub_le ((k : ℝ) / N) (((k : ℝ) + 1) / N)
      rw [show (k : ℝ) / N - ((k : ℝ) + 1) / N = -(1 / (N : ℝ)) by field_simp [hNpos.ne']; ring,
        abs_neg, abs_of_pos (one_div_pos.mpr hNpos)] at hramp
      calc |mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N)| * ‖Δ (k + 1)‖
          ≤ (2 * (1 / (N : ℝ))) * (|u| / (k : ℝ)) :=
            mul_le_mul hramp hΔ1 (norm_nonneg _) (by positivity)
        _ = 2 * |u| / ((N : ℝ) * (k : ℝ)) := by ring
    · push Not at hwin
      have hdiff0 : mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) = 0 := by
        rcases le_or_gt (N : ℝ) (k : ℝ) with hge | hlt
        · rw [mellinRamp_eq_zero_of_ge ((one_le_div hNpos).mpr hge),
            mellinRamp_eq_zero_of_ge ((one_le_div hNpos).mpr (by linarith)), sub_self]
        · have hle := hwin hN hlt
          rw [mellinRamp_eq_one_of_le ((div_le_div_iff₀ hNpos zero_lt_two).mpr (by linarith)),
            mellinRamp_eq_one_of_le ((div_le_div_iff₀ hNpos zero_lt_two).mpr (by linarith)),
            sub_self]
      simp [hdiff0]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-! ### 3. Discrete Convolution and Uniform Fourier Symbol Bound -/

/-- Discrete convolution with the smoothly truncated Mellin difference kernel on $\mathbb{Z}$. -/
def mellinDiffConv (u : ℝ) (N : ℕ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinDiffRampKernel u N k * f (m - k)

/-- Definitional unfolding of `MeasureTheory.mellinDiffConv`. -/
theorem mellinDiffConv_def (u : ℝ) (N : ℕ) (f : ℤ → ℂ) (m : ℤ) :
    mellinDiffConv u N f m =
      ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinDiffRampKernel u N k * f (m - k) :=
  rfl

/-- Discrete convolution with the total Mellin difference kernel `mellinTotalKernel u N`. -/
def mellinTotalConv (u : ℝ) (N : ℕ) (f : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinTotalKernel u N k * f (m - k)

/-- Definitional unfolding of `MeasureTheory.mellinTotalConv`. -/
theorem mellinTotalConv_def (u : ℝ) (N : ℕ) (f : ℤ → ℂ) (m : ℤ) :
    mellinTotalConv u N f m =
      ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinTotalKernel u N k * f (m - k) :=
  rfl

/-- Additivity of `mellinDiffConv u N`. -/
lemma mellinDiffConv_add (u : ℝ) (N : ℕ) (f g : ℤ → ℂ) (m : ℤ) :
    mellinDiffConv u N (f + g) m = mellinDiffConv u N f m + mellinDiffConv u N g m := by
  simp only [mellinDiffConv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Finite-sum linearity of `mellinDiffConv u N`. -/
lemma mellinDiffConv_sum {ι : Type*} (s : Finset ι) (u : ℝ) (N : ℕ) (f : ι → ℤ → ℂ) (m : ℤ) :
    mellinDiffConv u N (∑ i ∈ s, f i) m = ∑ i ∈ s, mellinDiffConv u N (f i) m := by
  simp only [mellinDiffConv, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Scalar homogeneity of `mellinDiffConv u N`. -/
lemma mellinDiffConv_smul (u : ℝ) (N : ℕ) (c : ℂ) (f : ℤ → ℂ) (m : ℤ) :
    mellinDiffConv u N (c • f) m = c * mellinDiffConv u N f m := by
  simp only [mellinDiffConv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Universal quadratic-in-$|u|$ constant controlling the $\ell^2$ symbol of
`mellinDiffRampKernel u N`. -/
def mellinDiffSymbolBound (u : ℝ) : ℝ :=
  3 + 10 * |u| + 14 * |u| ^ 2

/-- Definitional unfolding of `MeasureTheory.mellinDiffSymbolBound`. -/
theorem mellinDiffSymbolBound_def (u : ℝ) :
    mellinDiffSymbolBound u = 3 + 10 * |u| + 14 * |u| ^ 2 :=
  rfl

/-- Strict positivity of `mellinDiffSymbolBound u`. -/
lemma mellinDiffSymbolBound_pos (u : ℝ) : 0 < mellinDiffSymbolBound u := by
  dsimp [mellinDiffSymbolBound]; positivity

private lemma norm_geom_sum_Icc_le {θ : ℝ} (hθ0 : θ ≠ 0) (hθpi : |θ| ≤ Real.pi) (n : ℕ) :
    ‖∑ j ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ≤
      Real.pi / |θ| := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz1 : z ≠ 1 := by
    intro h
    have hcos : Real.cos θ = 1 := by
      have hre := congrArg Complex.re h
      rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm],
        Complex.exp_ofReal_mul_I_re] at hre
      simpa using hre
    have hθ_eq : θ = 0 := by
      have hsin_le := Real.mul_le_sin (abs_nonneg (θ / 2)) (by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right hθpi zero_le_two)
      have hsin_sq : Real.sin (|θ| / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
        rw [Real.sin_sq_eq_half_sub, show 2 * (|θ| / 2) = |θ| by ring, Real.cos_abs]; ring_nf
      rw [hcos, sub_self, zero_div] at hsin_sq
      have hsin0 : Real.sin (|θ| / 2) = 0 := sq_eq_zero_iff.mp hsin_sq
      rw [abs_div, abs_two, hsin0] at hsin_le
      have h0 : |θ| / 2 ≤ 0 := by nlinarith [div_pos zero_lt_two Real.pi_pos]
      have : |θ| = 0 := by linarith [abs_nonneg θ]
      exact abs_eq_zero.mp this
    exact hθ0 hθ_eq
  have hsum : (∑ j ∈ Finset.Icc (1 : ℤ) n, Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) =
      ∑ j ∈ Finset.range n, z ^ (j + 1) := by
    have hIcc : Finset.Icc (1 : ℤ) n = (Finset.range n).image (fun j : ℕ ↦ (j : ℤ) + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk; exact ⟨(k - 1).toNat, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [z, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hznorm : ‖z‖ = 1 := by
    rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  rw [hsum, show (∑ j ∈ Finset.range n, z ^ (j + 1)) = z * ∑ j ∈ Finset.range n, z ^ j by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ'],
    geom_sum_eq hz1, norm_mul, hznorm, one_mul, norm_div]
  have hnum : ‖z ^ n - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hzn : ‖z ^ n‖ = 1 := by
      rw [norm_pow, hznorm, one_pow]
    rw [hzn, norm_one]; norm_num
  have hden : 2 * |θ| / Real.pi ≤ ‖z - 1‖ := by
    have hsub : z - 1 = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * Complex.sin ((θ / 2 : ℝ) : ℂ)) := by
      have h1 : z = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
        dsimp [z]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : 1 = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; simp
      rw [h1, h2, ← mul_sub, Complex.sin]
      have h3 : -Complex.I * ((θ / 2 : ℝ) : ℂ) = -(((θ / 2 : ℝ) : ℂ) * Complex.I) := by ring
      rw [h3]
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hsub, norm_mul, show Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    have hsin_lb := Real.mul_le_sin (abs_nonneg (θ / 2)) (by
      rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at hsin_lb
    have hsin_abs : Real.sin (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
      rcases le_or_gt 0 θ with hθ_nn | hθ_neg
      · rw [abs_of_nonneg hθ_nn]; exact le_abs_self _
      · rw [abs_of_neg hθ_neg, neg_div, Real.sin_neg]; exact neg_le_abs _
    calc 2 * |θ| / Real.pi = 2 * ((2 / Real.pi) * (|θ| / 2)) := by ring
      _ ≤ 2 * Real.sin (|θ| / 2) := by gcongr
      _ ≤ 2 * |Real.sin (θ / 2)| := by gcongr
  have hden_pos : 0 < 2 * |θ| / Real.pi := by positivity
  calc ‖z ^ n - 1‖ / ‖z - 1‖
      ≤ 2 / (2 * |θ| / Real.pi) := div_le_div₀ zero_le_two hnum hden_pos hden
    _ = Real.pi / |θ| := by field_simp [Real.pi_pos.ne', abs_ne_zero.mpr hθ0]

private lemma sum_by_parts_Icc (a e : ℤ → ℂ) (K N : ℕ) (hKN : K < N) :
    (∑ k ∈ Finset.Icc ((K : ℤ) + 1) N, a k * e k) =
      a N * (∑ j ∈ Finset.Icc (1 : ℤ) N, e j) -
        a (K + 1) * (∑ j ∈ Finset.Icc (1 : ℤ) K, e j) +
        ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
          (a k - a (k + 1)) * (∑ j ∈ Finset.Icc (1 : ℤ) k, e j) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    rw [show ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 by push_cast; rfl, Finset.Icc_self,
      Finset.sum_singleton, show (K + 1 - 1 : ℕ) = K by omega,
      Finset.Icc_eq_empty (by omega : ¬((K : ℤ) + 1 ≤ K)), Finset.sum_empty, add_zero]
    rw [show Finset.Icc (1 : ℤ) ((K : ℤ) + 1) = insert ((K : ℤ) + 1) (Finset.Icc (1 : ℤ) (K : ℤ)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  | succ m hm ih =>
    have hsplit : Finset.Icc ((K : ℤ) + 1) ((m + 1 : ℕ) : ℤ) =
        insert ((m : ℤ) + 1) (Finset.Icc ((K : ℤ) + 1) m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hsplit2 : Finset.Icc ((K : ℤ) + 1) ((m + 1 - 1 : ℕ) : ℤ) =
        insert (m : ℤ) (Finset.Icc ((K : ℤ) + 1) (m - 1 : ℕ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hS : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert ((m : ℤ) + 1) (Finset.Icc (1 : ℤ) m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hS, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    push_cast
    ring

/-- Telescoping bound $\sum_{k = K + 1}^M \frac{1}{k^2} \le 2 / (K + 1)$ (or $2$ when $K = 0$)
on integer intervals. -/
theorem sum_inv_sq_Icc_le (K M : ℕ) :
    (∑ k ∈ Finset.Icc ((K : ℤ) + 1) M, (1 : ℝ) / (k : ℝ) ^ 2) ≤
      if K = 0 then 2 else 2 / ((K : ℝ) + 1) := by
  have htele : ∀ n : ℕ, K < n →
      (∑ k ∈ Finset.Icc ((K : ℤ) + 1) n, (1 : ℝ) / (k : ℝ) ^ 2) ≤
        if K = 0 then 2 - 1 / (n : ℝ) else 1 / (K : ℝ) - 1 / (n : ℝ) := by
    intro n hlt
    have hbase : ∀ k : ℤ, 2 ≤ k → (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by exact_mod_cast (by omega : 0 < k - 1)
      rw [div_sub_div _ _ hkm1.ne' hkpos.ne']
      rw [div_le_div_iff₀ (sq_pos_of_pos hkpos) (mul_pos hkm1 hkpos)]
      nlinarith
    clear M
    induction n, hlt using Nat.le_induction with
    | base =>
      rw [Nat.succ_eq_add_one]
      push_cast
      rw [Finset.Icc_self, Finset.sum_singleton]
      split_ifs with hK0
      · subst hK0; norm_num
      · have h1 := hbase ((K : ℤ) + 1) (by omega)
        push_cast at h1
        simpa [add_sub_cancel_right] using h1
    | succ m hm ih =>
      have hsplit : Finset.Icc ((K : ℤ) + 1) ((m + 1 : ℕ) : ℤ) =
          insert ((m : ℤ) + 1) (Finset.Icc ((K : ℤ) + 1) m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hm2 : (2 : ℤ) ≤ (m : ℤ) + 1 := by omega
      have hstep := hbase ((m : ℤ) + 1) hm2
      push_cast at hstep ⊢
      rw [add_sub_cancel_right] at hstep
      split_ifs at ih ⊢ <;> linarith
  rcases le_or_gt M K with hMK | hKM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    split_ifs <;> positivity
  · have h := htele M hKM
    split_ifs at h ⊢ with hK0
    · linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
    · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero hK0
      have h2 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
      calc (∑ k ∈ Finset.Icc ((K : ℤ) + 1) M, (1 : ℝ) / (k : ℝ) ^ 2)
          ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := h
        _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
        _ ≤ 2 / ((K : ℝ) + 1) := by
          rw [div_le_div_iff₀ hKpos (by positivity)]; linarith

private lemma norm_sum_mellinDiffRampKernel_Icc_le (u : ℝ) (N M : ℕ) :
    ‖∑ k ∈ Finset.Icc (1 : ℤ) M, mellinDiffRampKernel u N k‖ ≤ 2 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  by_cases hN0 : N = 0
  · have hz : ∀ k ∈ Finset.Icc (1 : ℤ) M, mellinDiffRampKernel u N k = 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [mellinDiffRampKernel, show k ≠ 0 by omega, hN0]
    rw [Finset.sum_eq_zero hz, norm_zero]
    norm_num
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc (1 : ℤ) n, mellinDiffRampKernel u N k =
        (mellinRamp ((n : ℝ) / N) : ℂ) * (((n + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1) +
          ∑ k ∈ Finset.Icc (1 : ℤ) (n - 1 : ℕ),
            ((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) *
              (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, tsub_self]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      simp [mellinDiffRampKernel, hN0]
    | succ m hm ih =>
      have hs : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
          insert ((m : ℤ) + 1) (Finset.Icc (1 : ℤ) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
      have hs2 : Finset.Icc (1 : ℤ) ((m + 1 - 1 : ℕ) : ℤ) =
          insert (m : ℤ) (Finset.Icc (1 : ℤ) (m - 1 : ℕ)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        hs2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hm0 : (m : ℤ) + 1 ≠ 0 := by omega
      have hm1 : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
      simp only [mellinDiffRampKernel, hm0, ↓reduceIte]
      split_ifs with h
      · push_cast; ring
      · exact absurd ⟨hm1, hN0⟩ h
  rw [htele M hM1]
  have hbd : ∀ j : ℕ, ‖(((j + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖ ≤ 2 := fun j ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_int_cpow_neg_I (by omega : 0 < (j : ℤ) + 1) u, norm_one]
    norm_num
  have hterm1 : ‖(mellinRamp ((M : ℝ) / N) : ℂ) *
      (((M + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖ ≤ 2 * mellinRamp ((M : ℝ) / N) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mellinRamp_nonneg _)]
    calc mellinRamp ((M : ℝ) / N) * ‖(((M + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖
        ≤ mellinRamp ((M : ℝ) / N) * 2 :=
          mul_le_mul_of_nonneg_left (hbd M) (mellinRamp_nonneg _)
      _ = 2 * mellinRamp ((M : ℝ) / N) := by ring
  have hsum2 : ‖∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
      ((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) *
        (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖ ≤
      2 * (mellinRamp (1 / (N : ℝ)) - mellinRamp ((M : ℝ) / N)) := by
    refine (norm_sum_le _ _).trans ?_
    have htele2 : ∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
        (mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N)) =
          mellinRamp (1 / (N : ℝ)) - mellinRamp ((M : ℝ) / N) := by
      clear hbd hterm1 htele hM0
      induction M, hM1 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hs : Finset.Icc (1 : ℤ) ((m + 1 - 1 : ℕ) : ℤ) =
            insert (m : ℤ) (Finset.Icc (1 : ℤ) (m - 1 : ℕ)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        push_cast
        ring
    calc ∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
          ‖((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) *
            (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖
        ≤ ∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
            2 * (mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hanti : mellinRamp (((k : ℝ) + 1) / N) ≤ mellinRamp ((k : ℝ) / N) :=
            mellinRamp_antitone (div_le_div_of_nonneg_right (by linarith) hNpos.le)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hanti)]
          have hkpos : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hkpos
          subst hj
          calc (mellinRamp ((j : ℝ) / N) - mellinRamp (((j : ℝ) + 1) / N)) *
                ‖(((j + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖
              ≤ (mellinRamp ((j : ℝ) / N) - mellinRamp (((j : ℝ) + 1) / N)) * 2 :=
                mul_le_mul_of_nonneg_left (by simpa using hbd j) (sub_nonneg.mpr hanti)
            _ = 2 * (mellinRamp ((j : ℝ) / N) - mellinRamp (((j : ℝ) + 1) / N)) := by ring
      _ = 2 * ∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
            (mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N)) := by
          rw [Finset.mul_sum]
      _ = 2 * (mellinRamp (1 / (N : ℝ)) - mellinRamp ((M : ℝ) / N)) := by rw [htele2]
  calc ‖(mellinRamp ((M : ℝ) / N) : ℂ) * (((M + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1) +
        ∑ k ∈ Finset.Icc (1 : ℤ) (M - 1 : ℕ),
          ((mellinRamp ((k : ℝ) / N) - mellinRamp (((k : ℝ) + 1) / N) : ℝ) : ℂ) *
            (((k + 1 : ℤ) : ℂ) ^ (-Complex.I * (u : ℂ)) - 1)‖
      ≤ 2 * mellinRamp ((M : ℝ) / N) +
          2 * (mellinRamp (1 / (N : ℝ)) - mellinRamp ((M : ℝ) / N)) :=
        (norm_add_le _ _).trans (add_le_add hterm1 hsum2)
    _ = 2 * mellinRamp (1 / (N : ℝ)) := by ring
    _ ≤ 2 * 1 := by gcongr; exact mellinRamp_le_one _
    _ = 2 := mul_one 2

/-- Uniform $O((1 + |u|)^2)$ Fourier symbol bound on $[-\pi, \pi]$ for
`mellinDiffRampKernel u N`. -/
theorem norm_mellinDiffRampKernel_fourier_le (u : ℝ) (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖∑ k ∈ Finset.Icc (0 : ℤ) N, mellinDiffRampKernel u N k *
        Complex.exp (Complex.I * (k : ℂ) * θ)‖ ≤
      mellinDiffSymbolBound u := by
  have hsplit0 : (∑ k ∈ Finset.Icc (0 : ℤ) N,
      mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ)) =
      1 + ∑ k ∈ Finset.Icc (1 : ℤ) N,
        mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ) := by
    rw [show Finset.Icc (0 : ℤ) N = insert (0 : ℤ) (Finset.Icc (1 : ℤ) N) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp
  rw [hsplit0]
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    calc ‖1 + ∑ k ∈ Finset.Icc (1 : ℤ) N, mellinDiffRampKernel u N k‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc (1 : ℤ) N, mellinDiffRampKernel u N k‖ :=
          norm_add_le _ _
      _ ≤ 1 + 2 := add_le_add (by norm_num) (norm_sum_mellinDiffRampKernel_Icc_le u N N)
      _ ≤ mellinDiffSymbolBound u := by
          dsimp [mellinDiffSymbolBound]
          nlinarith [abs_nonneg u, sq_nonneg |u|]
  have hθabs : 0 < |θ| := abs_pos.mpr hθ0
  set K : ℕ := Nat.floor (Real.pi / |θ|)
  have hK1 : 1 ≤ K := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [Nat.cast_one]; exact (one_le_div hθabs).mpr hθ)
  have hK_lt : Real.pi / |θ| < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhead : ∀ M : ℕ, M ≤ K →
      ‖∑ k ∈ Finset.Icc (1 : ℤ) M,
        mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ)‖ ≤
        2 + 4 * |u| := fun M hMK ↦ by
    have hsplit_e : (∑ k ∈ Finset.Icc (1 : ℤ) M,
        mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ)) =
        (∑ k ∈ Finset.Icc (1 : ℤ) M, mellinDiffRampKernel u N k) +
          ∑ k ∈ Finset.Icc (1 : ℤ) M,
            mellinDiffRampKernel u N k * (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit_e]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_mellinDiffRampKernel_Icc_le u N M) ?_)
    have hterm_le : ∀ k ∈ Finset.Icc (1 : ℤ) M,
        ‖mellinDiffRampKernel u N k * (Complex.exp (Complex.I * (k : ℂ) * θ) - 1)‖ ≤
          |u| * |θ| := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [norm_mul, mul_assoc]
      have he : ‖Complex.exp (Complex.I * ((k : ℝ) * θ : ℝ) : ℂ) - 1‖ ≤ |(k : ℝ) * θ| := by
        simpa [Complex.ofReal_mul] using norm_exp_I_mul_sub_one_le ((k : ℝ) * θ)
      have he' : ‖Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) - 1‖ ≤ (k : ℝ) * |θ| := by
        calc ‖Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) - 1‖
            = ‖Complex.exp (Complex.I * (((k : ℝ) * θ : ℝ) : ℂ)) - 1‖ := by
              congr 3; push_cast; ring
          _ ≤ |(k : ℝ) * θ| := he
          _ = (k : ℝ) * |θ| := by rw [abs_mul, abs_of_pos hkpos]
      calc ‖mellinDiffRampKernel u N k‖ * ‖Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) - 1‖
          ≤ (|u| / (k : ℝ)) * ((k : ℝ) * |θ|) :=
            mul_le_mul (norm_mellinDiffRampKernel_le hk1) he' (norm_nonneg _) (by positivity)
        _ = |u| * |θ| := by field_simp [hkpos.ne']
    calc ‖∑ k ∈ Finset.Icc (1 : ℤ) M,
          mellinDiffRampKernel u N k * (Complex.exp (Complex.I * (k : ℂ) * θ) - 1)‖
        ≤ ∑ _k ∈ Finset.Icc (1 : ℤ) M, |u| * |θ| :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = (Finset.Icc (1 : ℤ) M).card • (|u| * |θ|) := Finset.sum_const _
      _ ≤ (M : ℝ) * (|u| * |θ|) := by
          rw [nsmul_eq_mul, Int.card_Icc]
          have hcard : ((M : ℤ) + 1 - 1).toNat = M := by omega
          rw [hcard]
      _ ≤ (K : ℝ) * (|u| * |θ|) := by gcongr
      _ ≤ (Real.pi / |θ|) * (|u| * |θ|) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = Real.pi * |u| := by field_simp [hθabs.ne']
      _ ≤ 4 * |u| := by gcongr; exact Real.pi_le_four
  rcases le_or_gt N K with hNK | hKN
  · calc ‖1 + ∑ k ∈ Finset.Icc (1 : ℤ) N,
          mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc (1 : ℤ) N,
            mellinDiffRampKernel u N k * Complex.exp (Complex.I * (k : ℂ) * θ)‖ :=
          norm_add_le _ _
      _ ≤ 1 + (2 + 4 * |u|) := add_le_add (by norm_num) (hhead N hNK)
      _ ≤ mellinDiffSymbolBound u := by
          dsimp [mellinDiffSymbolBound]
          nlinarith [abs_nonneg u, sq_nonneg |u|]
  · have hsplit_tail : Finset.Icc (1 : ℤ) N =
        Finset.Icc (1 : ℤ) K ∪ Finset.Icc ((K : ℤ) + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) K) (Finset.Icc ((K : ℤ) + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit_tail, Finset.sum_union hdisj]
    set e : ℤ → ℂ := fun k ↦ Complex.exp (Complex.I * (k : ℂ) * θ)
    have hS : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc (1 : ℤ) n, e j‖ ≤ Real.pi / |θ| :=
      fun n ↦ norm_geom_sum_Icc_le hθ0 hθ n
    have htail_eq := sum_by_parts_Icc (mellinDiffRampKernel u N) e K N hKN
    have hbd_N : ‖mellinDiffRampKernel u N N * ∑ j ∈ Finset.Icc (1 : ℤ) N, e j‖ ≤ |u| := by
      rw [norm_mul]
      have hN1 : (1 : ℤ) ≤ N := by omega
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      calc ‖mellinDiffRampKernel u N N‖ * ‖∑ j ∈ Finset.Icc (1 : ℤ) N, e j‖
          ≤ (|u| / (N : ℝ)) * (Real.pi / |θ|) :=
            mul_le_mul (norm_mellinDiffRampKernel_le hN1) (hS N) (norm_nonneg _) (by positivity)
        _ ≤ (|u| / (N : ℝ)) * (N : ℝ) := by
            gcongr
            exact hK_lt.le.trans (by exact_mod_cast hKN)
        _ = |u| := div_mul_cancel₀ _ hNpos.ne'
    have hbd_K1 :
        ‖mellinDiffRampKernel u N (K + 1) * ∑ j ∈ Finset.Icc (1 : ℤ) K, e j‖ ≤ |u| := by
      rw [norm_mul]
      have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      calc ‖mellinDiffRampKernel u N ((K : ℤ) + 1)‖ * ‖∑ j ∈ Finset.Icc (1 : ℤ) K, e j‖
          ≤ (|u| / ((K : ℤ) + 1 : ℤ)) * (Real.pi / |θ|) :=
            mul_le_mul (norm_mellinDiffRampKernel_le (by omega)) (hS K) (norm_nonneg _)
              (by positivity)
        _ ≤ (|u| / ((K : ℝ) + 1)) * ((K : ℝ) + 1) := by
            have hcast : (((K : ℤ) + 1 : ℤ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
            rw [hcast]
            gcongr
        _ = |u| := div_mul_cancel₀ _ hK1_pos.ne'
    have hbd_sum : ‖∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
        (mellinDiffRampKernel u N k - mellinDiffRampKernel u N (k + 1)) *
          ∑ j ∈ Finset.Icc (1 : ℤ) k, e j‖ ≤
        12 * u ^ 2 + 4 * |u| := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hKN)
      have hramp_sum : (Real.pi / |θ|) * ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
          (if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
            2 * |u| / ((N : ℝ) * (k : ℝ)) else 0) ≤ 2 * |u| := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
              (Real.pi / |θ|) *
                (if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
                  2 * |u| / ((N : ℝ) * (k : ℝ)) else 0)
            ≤ ∑ _k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ), 2 * |u| / (N : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hklo : (K : ℤ) + 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              split_ifs
              · calc (Real.pi / |θ|) * (2 * |u| / ((N : ℝ) * (k : ℝ)))
                    = ((Real.pi / |θ|) / (k : ℝ)) * (2 * |u| / (N : ℝ)) := by ring
                  _ ≤ 1 * (2 * |u| / (N : ℝ)) := by
                      gcongr
                      rw [div_le_one hkpos]
                      exact hK_lt.le.trans (by exact_mod_cast hklo)
                  _ = 2 * |u| / (N : ℝ) := one_mul _
              · rw [mul_zero]; positivity
          _ = (Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ)).card • (2 * |u| / (N : ℝ)) :=
              Finset.sum_const _
          _ ≤ (N : ℝ) * (2 * |u| / (N : ℝ)) := by
              rw [nsmul_eq_mul]
              gcongr
              have hcard : (Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ)).card ≤ N := by
                rw [Int.card_Icc]; omega
              exact_mod_cast hcard
          _ = 2 * |u| := mul_div_cancel₀ _ hNpos.ne'
      have hsq_sum : (Real.pi / |θ|) * ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
          (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 ≤ 12 * u ^ 2 + 2 * |u| := by
        have hfac : ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
            (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 =
            (∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ), (1 : ℝ) / (k : ℝ) ^ 2) *
              (6 * u ^ 2 + |u|) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hfac]
        have hinv := sum_inv_sq_Icc_le K (N - 1)
        simp only [Nat.pos_iff_ne_zero.mp hK1, ↓reduceIte] at hinv
        have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        calc (Real.pi / |θ|) *
              ((∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ), (1 : ℝ) / (k : ℝ) ^ 2) *
                (6 * u ^ 2 + |u|))
            ≤ ((K : ℝ) + 1) * ((2 / ((K : ℝ) + 1)) * (6 * u ^ 2 + |u|)) := by
              gcongr
          _ = 12 * u ^ 2 + 2 * |u| := by field_simp [hK1_pos.ne']; ring
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
            ‖(mellinDiffRampKernel u N k - mellinDiffRampKernel u N (k + 1)) *
              ∑ j ∈ Finset.Icc (1 : ℤ) k, e j‖
          ≤ ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
              (Real.pi / |θ|) *
                ((if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
                  2 * |u| / ((N : ℝ) * (k : ℝ)) else 0) + (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkpos : 0 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hkpos
            subst hm
            rw [norm_mul, mul_comm]
            exact mul_le_mul (hS m) (norm_mellinDiffRampKernel_sub_succ_le (by
              have := (Finset.mem_Icc.mp hk).1; omega)) (norm_nonneg _) (by positivity)
        _ = (Real.pi / |θ|) * ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
              (if N ≠ 0 ∧ (k : ℝ) < N ∧ (N : ℝ) / 2 < (k : ℝ) + 1 then
                2 * |u| / ((N : ℝ) * (k : ℝ)) else 0) +
            (Real.pi / |θ|) * ∑ k ∈ Finset.Icc ((K : ℤ) + 1) (N - 1 : ℕ),
              (6 * u ^ 2 + |u|) / (k : ℝ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 * |u| + (12 * u ^ 2 + 2 * |u|) := add_le_add hramp_sum hsq_sum
        _ = 12 * u ^ 2 + 4 * |u| := by ring
    have htail_bd : ‖∑ k ∈ Finset.Icc ((K : ℤ) + 1) N,
        mellinDiffRampKernel u N k * e k‖ ≤ 12 * u ^ 2 + 6 * |u| := by
      rw [htail_eq]
      refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) hbd_sum)).trans ?_
      linarith [hbd_N, hbd_K1]
    calc ‖1 + (∑ k ∈ Finset.Icc (1 : ℤ) K, mellinDiffRampKernel u N k * e k +
          ∑ k ∈ Finset.Icc ((K : ℤ) + 1) N, mellinDiffRampKernel u N k * e k)‖
        ≤ ‖(1 : ℂ)‖ +
            ‖∑ k ∈ Finset.Icc (1 : ℤ) K, mellinDiffRampKernel u N k * e k +
              ∑ k ∈ Finset.Icc ((K : ℤ) + 1) N, mellinDiffRampKernel u N k * e k‖ :=
          norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ +
            (‖∑ k ∈ Finset.Icc (1 : ℤ) K, mellinDiffRampKernel u N k * e k‖ +
              ‖∑ k ∈ Finset.Icc ((K : ℤ) + 1) N, mellinDiffRampKernel u N k * e k‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ ≤ 1 + ((2 + 4 * |u|) + (12 * u ^ 2 + 6 * |u|)) := by
          gcongr
          · norm_num
          · exact hhead K le_rfl
      _ = 3 + 10 * |u| + 12 * u ^ 2 := by ring
      _ ≤ mellinDiffSymbolBound u := by
          dsimp [mellinDiffSymbolBound]
          rw [sq_abs]
          nlinarith [sq_nonneg u]

/-! ### 4. Finite Parseval and Uniform $\ell^2(\mathbb{Z})$ Convolution Bound -/

private lemma intervalIntegral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  · set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have heq : (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ Complex.exp (c * (θ : ℂ)) := funext fun θ ↦ by simp [c]
    rw [heq, integral_exp_mul_complex hc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

private lemma parseval_trigPoly (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ θ in (-Real.pi)..Real.pi,
      ‖∑ n ∈ S, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2 =
      2 * Real.pi * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  set F : ℝ → ℂ := fun θ ↦ ∑ n ∈ S, c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))
  have hF_sq : ∀ θ : ℝ, ((‖F θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, c n * starRingEnd ℂ (c m) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
    have hmul : ((‖F θ‖ ^ 2 : ℝ) : ℂ) = F θ * starRingEnd ℂ (F θ) := by
      rw [mul_comm, Complex.conj_mul']
      norm_cast
    rw [hmul]
    have hconj : starRingEnd ℂ (F θ) =
        ∑ m ∈ S, starRingEnd ℂ (c m) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
      dsimp [F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal]
    rw [hconj]
    dsimp [F]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) *
          (starRingEnd ℂ (c m) * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)))
        = c n * starRingEnd ℂ (c m) *
            (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
              Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by ring
      _ = c n * starRingEnd ℂ (c m) * Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [hexp]
  have hint_c : (∫ θ in (-Real.pi)..Real.pi, ((‖F θ‖ ^ 2 : ℝ) : ℂ)) =
      ((2 * Real.pi * ∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hF_sq]
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
    have hinner : ∀ n ∈ S,
        (∫ θ in (-Real.pi)..Real.pi, ∑ m ∈ S, c n * starRingEnd ℂ (c m) *
          Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ))) =
          ((2 * Real.pi : ℝ) : ℂ) * (c n * starRingEnd ℂ (c n)) := fun n hn ↦ by
      rw [intervalIntegral.integral_finsetSum fun m _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _]
      have hterm : ∀ m ∈ S,
          (∫ θ in (-Real.pi)..Real.pi, c n * starRingEnd ℂ (c m) *
            Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (θ : ℂ))) =
            if m = n then ((2 * Real.pi : ℝ) : ℂ) * (c n * starRingEnd ℂ (c n)) else 0 :=
        fun m _ ↦ by
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_int_mul (n - m)]
          split_ifs with hmn h0
          · subst h0; ring
          · exact absurd (by omega : m = n) h0
          · exact absurd (by omega : n - m = 0) hmn
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs
      rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_comm (c n), Complex.conj_mul']
  have hre := congrArg Complex.re hint_c
  rw [intervalIntegral.integral_ofReal] at hre
  simp only [Complex.ofReal_re] at hre
  exact hre

/-- Finite-interval $\ell^2$ bound for `mellinDiffConv u N g` via trigonometric polynomial
Parseval on $[-\pi, \pi]$. -/
theorem sum_sq_mellinDiffConv_le_of_finset (u : ℝ) (N M : ℕ) (g : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖mellinDiffConv u N g m‖ ^ 2 ≤
      mellinDiffSymbolBound u ^ 2 *
        ∑ n ∈ Finset.Icc (-(M : ℤ) - N) M, ‖g n‖ ^ 2 := by
  set S_in : Finset ℤ := Finset.Icc (-(M : ℤ) - N) M
  set S_out : Finset ℤ := Finset.Icc (-(M : ℤ) - N) (M + N)
  set g₁ : ℤ → ℂ := fun n ↦ if n ∈ S_in then g n else 0
  have hconv_eq : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
      mellinDiffConv u N g m = mellinDiffConv u N g₁ m := fun m hm ↦ by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hmem : m - k ∈ S_in := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [g₁, hmem]
  have hprod : ∀ θ : ℝ,
      (∑ k ∈ Finset.Icc (0 : ℤ) N, mellinDiffRampKernel u N k *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) *
        (∑ n ∈ S_in, g n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) =
        ∑ m ∈ S_out, mellinDiffConv u N g₁ m *
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := fun θ ↦ by
    set e : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hbij : ∀ k ∈ Finset.Icc (0 : ℤ) N,
        ∑ n ∈ S_in, mellinDiffRampKernel u N k * e k * (g n * e n) =
          ∑ m ∈ S_out, mellinDiffRampKernel u N k * g₁ (m - k) * e m := fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have himg : S_out = S_in.image (· + k) ∪ (S_out \ S_in.image (· + k)) := by
        rw [Finset.union_sdiff_of_subset]
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_Icc] at hn ⊢
        omega
      rw [himg, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_image (by
        intro a _ b _ hab; exact add_right_cancel hab)]
      have hzero : ∑ m ∈ S_out \ S_in.image (· + k),
          mellinDiffRampKernel u N k * g₁ (m - k) * e m = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hnot : m - k ∉ S_in := by
          intro hmk
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨m - k, hmk, by omega⟩)
        simp [g₁, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hsub : n + k - k = n := by omega
      have hexp : e k * e n = e (n + k) := by
        dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [g₁, hsub, hn, ↓reduceIte]
      calc (mellinDiffRampKernel u N k * e k) * (g n * e n)
          = mellinDiffRampKernel u N k * g n * (e k * e n) := by ring
        _ = mellinDiffRampKernel u N k * g n * e (n + k) := by rw [hexp]
    rw [Finset.sum_congr rfl hbij, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [mellinDiffConv, Finset.sum_mul, e]
  have hint_bd : ∫ θ in (-Real.pi)..Real.pi,
      ‖∑ m ∈ S_out, mellinDiffConv u N g₁ m *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ^ 2 ≤
      mellinDiffSymbolBound u ^ 2 *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖∑ n ∈ S_in, g n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ ↦ ?_
    rw [← hprod θ, norm_mul, mul_pow]
    have hθabs : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ.1, hθ.2⟩
    have hK := norm_mellinDiffRampKernel_fourier_le u N hθabs
    have hK_sq : ‖∑ k ∈ Finset.Icc (0 : ℤ) N, mellinDiffRampKernel u N k *
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ ^ 2 ≤
        mellinDiffSymbolBound u ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hK 2
    exact mul_le_mul_of_nonneg_right hK_sq (sq_nonneg _)
  rw [parseval_trigPoly S_out (mellinDiffConv u N g₁),
    parseval_trigPoly S_in g] at hint_bd
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsum_out : ∑ m ∈ S_out, ‖mellinDiffConv u N g₁ m‖ ^ 2 ≤
      mellinDiffSymbolBound u ^ 2 * ∑ n ∈ S_in, ‖g n‖ ^ 2 := by
    nlinarith
  calc ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖mellinDiffConv u N g m‖ ^ 2
      = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖mellinDiffConv u N g₁ m‖ ^ 2 :=
        Finset.sum_congr rfl fun m hm ↦ by rw [hconv_eq m hm]
    _ ≤ ∑ m ∈ S_out, ‖mellinDiffConv u N g₁ m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ mellinDiffSymbolBound u ^ 2 * ∑ n ∈ S_in, ‖g n‖ ^ 2 := hsum_out

/-- Uniform $\ell^2(\mathbb{Z})$ convolution bound for `mellinDiffConv u N`. -/
theorem eLpNorm_mellinDiffConv_two_le (u : ℝ) (N : ℕ) (g : ℤ → ℂ) :
    eLpNorm (mellinDiffConv u N g) 2 (Measure.count : Measure ℤ) ≤
      ENNReal.ofReal (mellinDiffSymbolBound u) * eLpNorm g 2 (Measure.count : Measure ℤ) := by
  have hm_conv : AEStronglyMeasurable (mellinDiffConv u N g) (Measure.count : Measure ℤ) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hm_g : AEStronglyMeasurable g (Measure.count : Measure ℤ) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm_conv,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm_g]
  simp only [ENNReal.toReal_ofNat, lintegral_count]
  have hpow : ∀ B x : ℝ≥0∞,
      B * x ^ ((1 : ℝ) / 2) = (B ^ (2 : ℝ) * x) ^ ((1 : ℝ) / 2) := fun B x ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  rw [hpow]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  set M : ℕ := S.sup Int.natAbs
  have hSM : S ⊆ Finset.Icc (-(M : ℤ)) M := fun m hm ↦ by
    have hle : m.natAbs ≤ M := Finset.le_sup hm
    rw [Finset.mem_Icc]
    omega
  have hfin := sum_sq_mellinDiffConv_le_of_finset u N M g
  have hB : 0 ≤ mellinDiffSymbolBound u := (mellinDiffSymbolBound_pos u).le
  calc ∑ m ∈ S, ‖mellinDiffConv u N g m‖ₑ ^ (2 : ℝ)
      ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖mellinDiffConv u N g m‖ₑ ^ (2 : ℝ) :=
        Finset.sum_le_sum_of_subset hSM
    _ = ENNReal.ofReal (∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖mellinDiffConv u N g m‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (mellinDiffSymbolBound u ^ 2 *
          ∑ n ∈ Finset.Icc (-(M : ℤ) - N) M, ‖g n‖ ^ 2) := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal (mellinDiffSymbolBound u) ^ (2 : ℝ) *
          ∑ n ∈ Finset.Icc (-(M : ℤ) - N) M, ‖g n‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hB,
          ← ENNReal.rpow_two (ENNReal.ofReal (mellinDiffSymbolBound u)),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        refine congrArg (ENNReal.ofReal (mellinDiffSymbolBound u) ^ (2 : ℝ) * ·)
          (Finset.sum_congr rfl fun n _ ↦ ?_)
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (mellinDiffSymbolBound u) ^ (2 : ℝ) * ∑' n : ℤ, ‖g n‖ₑ ^ (2 : ℝ) := by
        gcongr
        exact sum_le_tsum _

/-- Contraction bound on $\ell^q(\mathbb{Z})$ ($1 \le q \le \infty$) for convolution with
`mellinRampDiffKernel u N`. -/
theorem eLpNorm_mellinRampDiffConv_le (u : ℝ) (N : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) (g : ℤ → ℂ) :
    eLpNorm (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinRampDiffKernel u N k * g (m - k))
        q (Measure.count : Measure ℤ) ≤
      eLpNorm g q (Measure.count : Measure ℤ) := by
  have hzero0 : mellinRampDiffKernel u N 0 = 0 :=
    mellinRampDiffKernel_of_not_mem (by omega)
  have hsplit : (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (0 : ℤ) N, mellinRampDiffKernel u N k * g (m - k)) =
      fun m : ℤ ↦ ∑ k ∈ Finset.Icc (1 : ℤ) N, mellinRampDiffKernel u N k * g (m - k) := by
    ext m
    rw [show Finset.Icc (0 : ℤ) N = insert (0 : ℤ) (Finset.Icc (1 : ℤ) N) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), hzero0, zero_mul, zero_add]
  rw [hsplit]
  have hsum_fn : (fun m : ℤ ↦ ∑ k ∈ Finset.Icc (1 : ℤ) N, mellinRampDiffKernel u N k * g (m - k)) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, fun m : ℤ ↦ mellinRampDiffKernel u N k * g (m - k) := by
    ext m; simp
  rw [hsum_fn]
  refine (eLpNorm_sum_le hq).trans ?_
  have hshift : ∀ k : ℤ,
      eLpNorm (fun m : ℤ ↦ mellinRampDiffKernel u N k * g (m - k)) q (Measure.count : Measure ℤ) =
        ENNReal.ofReal ‖mellinRampDiffKernel u N k‖ * eLpNorm g q (Measure.count : Measure ℤ) := by
    intro k
    rw [show (fun m : ℤ ↦ mellinRampDiffKernel u N k * g (m - k)) =
        mellinRampDiffKernel u N k • (fun m : ℤ ↦ g (m - k)) by ext; simp,
      eLpNorm_const_smul, ← ofReal_norm]
    congr 1
    have hmp : MeasurePreserving (fun m : ℤ ↦ m - k) Measure.count Measure.count := by
      refine ⟨measurable_of_countable _, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_of_countable _) hs]
      have himg : (fun m : ℤ ↦ m - k) ⁻¹' s = (fun m : ℤ ↦ m + k) '' s := by
        ext x
        constructor
        · intro hx; exact ⟨x - k, hx, by dsimp; omega⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [himg, Measure.count_injective_image (fun a b h ↦ by omega)]
    exact eLpNorm_comp_measurePreserving (measurable_of_countable g).aestronglyMeasurable hmp
  simp_rw [hshift, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  calc ENNReal.ofReal (∑ k ∈ Finset.Icc (1 : ℤ) N, ‖mellinRampDiffKernel u N k‖) *
        eLpNorm g q Measure.count
      ≤ ENNReal.ofReal 1 * eLpNorm g q Measure.count := by
        gcongr
        exact sum_norm_mellinRampDiffKernel_le u N
    _ = eLpNorm g q Measure.count := by simp

end MeasureTheory
