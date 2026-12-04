/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.GaussSum.LandsbergSchaar

/-!
# Cauchy–Kronecker Gauss Sum Reciprocity and Signed Odd Quadratic Gauss Sums

This module derives the Cauchy–Kronecker Gauss sum reciprocity formula (both on $\{1, \dots, d\}$
and $\{0, \dots, d - 1\}$) from half-period Landsberg–Schaar reciprocity
`GaussSum.halfPeriodGaussSum_landsberg_schaar` and evaluates the signed odd quadratic Gauss sum
$\sum_{l=0}^{n-1} (-e^{\pm \pi i / n})^{l^2} = (\mp i)^{(n-1)/2} \sqrt{n}$.

## Main results

- `GaussSum.cauchy_kronecker_reciprocity`, `GaussSum.cauchy_kronecker_reciprocity_range`:
  Cauchy–Kronecker reciprocity for positive integers $c, d > 0$ and $w \in \mathbb{Q}$ satisfying
  $c d + 2 c w \in 2 \mathbb{Z}$, on both `Finset.Icc 1` and `Finset.range`.
- `GaussSum.sum_neg_exp_sq_of_odd`, `GaussSum.sum_neg_exp_neg_sq_of_odd`: closed-form evaluation
  of $\sum_{l=0}^{n-1} (-e^{\pi i / n})^{l^2} = (-i)^{(n-1)/2} \sqrt{n}$ and its complex conjugate
  for odd $n \in \mathbb{N}$.

## References

- Bruce C. Berndt, Ronald J. Evans, and Kenneth S. Williams, *Gauss and Jacobi Sums*, Canadian
  Mathematical Society Series of Monographs and Advanced Texts, John Wiley & Sons, New York, 1998.
- Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 84, Springer, New York, 1990,
  `doi:10.1007/978-1-4757-2103-4`.

## Tags

quadratic Gauss sum, Cauchy-Kronecker reciprocity, Landsberg-Schaar reciprocity
-/

public section

namespace GaussSum

open Complex Finset
open scoped Real

/-! ### Auxiliary periodicity and sign lemmas -/

private lemma sum_Icc_one_eq_sum_range {n : ℕ} (hn : 0 < n) (f : ℕ → ℂ) (hf : f n = f 0) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, Order.succ_eq_add_one, Nat.add_sub_cancel]
  simp_rw [Nat.add_comm 1]
  rw [sum_range_succ, sum_range_succ', hf]

private lemma neg_one_pow_sq (l : ℕ) : (-1 : ℂ) ^ (l ^ 2) = (-1 : ℂ) ^ l := by
  rcases Nat.even_or_odd l with hl | hl
  · rw [hl.neg_one_pow, (hl.pow_of_ne_zero two_ne_zero).neg_one_pow]
  · rw [hl.neg_one_pow, (hl.pow).neg_one_pow]

private lemma ratCast_eq_of_parity {c d : ℕ} (hc : 0 < c) {w : ℚ} {k₀ : ℤ}
    (hk₀ : (c * d : ℚ) + 2 * (c : ℚ) * w = 2 * (k₀ : ℚ)) :
    (w : ℂ) = (2 * (k₀ : ℂ) - (c : ℂ) * (d : ℂ)) / (2 * (c : ℂ)) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h := congrArg ((↑) : ℚ → ℂ) hk₀
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_intCast] at h
  have h2cw : 2 * (c : ℂ) * (w : ℂ) = 2 * (k₀ : ℂ) - (c : ℂ) * (d : ℂ) := by
    linear_combination h
  rw [← h2cw]
  field_simp

private lemma cauchy_kronecker_lhs_periodic {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {w : ℚ}
    {k₀ : ℤ} (hk₀ : (c * d : ℚ) + 2 * (c : ℚ) * w = 2 * (k₀ : ℚ)) :
    exp (((c : ℂ) / (d : ℂ)) * ((d : ℂ) + (w : ℂ)) ^ 2 * π * I) =
      exp (((c : ℂ) / (d : ℂ)) * (((0 : ℕ) : ℂ) + (w : ℂ)) ^ 2 * π * I) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hwC := ratCast_eq_of_parity hc hk₀
  rw [show ((c : ℂ) / (d : ℂ)) * ((d : ℂ) + (w : ℂ)) ^ 2 * π * I =
        ((c : ℂ) / (d : ℂ)) * (((0 : ℕ) : ℂ) + (w : ℂ)) ^ 2 * π * I +
          (k₀ : ℂ) * (2 * π * I) by
      rw [hwC]; push_cast; field_simp; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Cauchy–Kronecker Gauss sum reciprocity -/

/-- **Cauchy–Kronecker Gauss sum reciprocity** on $\{1, \dots, d\}$ and $\{1, \dots, c\}$: for
positive integers $c, d > 0$ and a rational number $w \in \mathbb{Q}$ satisfying
$c d + 2 c w \in 2 \mathbb{Z}$,
$\frac{1}{\sqrt{d}} \sum_{k=1}^{d} \exp\!\left(\frac{c}{d}(k + w)^2 \pi i\right) =
\frac{e^{\pi i / 4}}{\sqrt{c}} \sum_{l=1}^{c}
\exp\!\left(-\frac{d}{c} l^2 \pi i + 2 l w \pi i\right)$. -/
theorem cauchy_kronecker_reciprocity {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {w : ℚ}
    (hpar : ∃ k : ℤ, (c * d : ℚ) + 2 * (c : ℚ) * w = 2 * (k : ℚ)) :
    (1 / (Real.sqrt d : ℂ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) d,
          Complex.exp (((c : ℂ) / (d : ℂ)) * ((k : ℂ) + (w : ℂ)) ^ 2 * Real.pi * Complex.I) =
      (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt c : ℂ)) *
        ∑ l ∈ Finset.Icc (1 : ℕ) c,
          Complex.exp (-((d : ℂ) / (c : ℂ)) * (l : ℂ) ^ 2 * Real.pi * Complex.I +
            2 * (l : ℂ) * (w : ℂ) * Real.pi * Complex.I) := by
  -- Step 1: Set `B := 2 * k₀ - c * d`, so `2 ∣ c * d + B` and `w = B / (2 * c)` in `ℂ`.
  obtain ⟨k₀, hk₀⟩ := hpar
  set B : ℤ := 2 * k₀ - (c : ℤ) * (d : ℤ)
  have hparity : 2 ∣ (c : ℤ) * (d : ℤ) + B := ⟨k₀, by dsimp only [B]; ring⟩
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsqrt_c : (Real.sqrt c : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hc))
  have hsqrt_d : (Real.sqrt d : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hd))
  have hwC : (w : ℂ) = (B : ℂ) / (2 * (c : ℂ)) := by
    rw [ratCast_eq_of_parity hc hk₀]
    dsimp only [B]
    push_cast
    rfl
  -- Step 2: Factor the left-hand sum into `exp (π i B^2 / (4 c d)) * halfPeriodGaussSum c B d`.
  have hLHS : ∑ k ∈ Icc (1 : ℕ) d,
        exp (((c : ℂ) / (d : ℂ)) * ((k : ℂ) + (w : ℂ)) ^ 2 * π * I) =
      exp (π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ))) *
        halfPeriodGaussSum (c : ℤ) B d := by
    rw [sum_Icc_one_eq_sum_range hd _ (cauchy_kronecker_lhs_periodic hc hd hk₀),
      halfPeriodGaussSum_def, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← exp_add, hwC]
    congr 1
    push_cast
    field_simp
    ring
  -- Step 3: Reindex `halfPeriodGaussSum (-d) (-B) c` onto `{1, ..., c}` via `l ↦ c - l`.
  have hRHS_sum : halfPeriodGaussSum (-(d : ℤ)) (-B) c =
      ∑ l ∈ Icc (1 : ℕ) c,
        exp (-((d : ℂ) / (c : ℂ)) * (l : ℂ) ^ 2 * π * I + 2 * (l : ℂ) * (w : ℂ) * π * I) := by
    rw [halfPeriodGaussSum_def]
    refine sum_bij (fun l _ ↦ c - l) ?_ ?_ ?_ ?_
    · intro l hl; rw [mem_range] at hl; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l₁ hl₁ l₂ hl₂ h; rw [mem_range] at hl₁ hl₂; omega
    · intro m hm; rw [mem_Icc] at hm; exact ⟨c - m, mem_range.mpr (by omega), by omega⟩
    · intro l hl
      rw [mem_range] at hl
      have hsub : ((c - l : ℕ) : ℂ) = (c : ℂ) - (l : ℂ) := Nat.cast_sub hl.le
      rw [show π * I * ((-(d : ℤ) * (l : ℤ) ^ 2 + (-B) * (l : ℤ) : ℤ) : ℂ) / (c : ℂ) =
            (-((d : ℂ) / (c : ℂ)) * ((c - l : ℕ) : ℂ) ^ 2 * π * I +
              2 * ((c - l : ℕ) : ℂ) * (w : ℂ) * π * I) +
              (((c : ℤ) * (d : ℤ) - (d : ℤ) * (l : ℤ) - k₀ : ℤ) : ℂ) * (2 * π * I) by
          rw [hsub, hwC]
          dsimp only [B]
          push_cast
          field_simp
          ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  -- Step 4: Apply half-period Landsberg–Schaar reciprocity and cancel the phase and square roots.
  have hsqrt_cancel :
      (1 / (Real.sqrt d : ℂ)) * (Real.sqrt ((d : ℝ) / (c : ℝ)) : ℂ) = 1 / (Real.sqrt c : ℂ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg d), ofReal_div]
    field_simp
  have hexp_cancel :
      exp (π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ))) *
        exp (-(π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ)))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [hLHS, halfPeriodGaussSum_landsberg_schaar hc hd hparity, hRHS_sum]
  set S : ℂ := ∑ l ∈ Icc (1 : ℕ) c,
    exp (-((d : ℂ) / (c : ℂ)) * (l : ℂ) ^ 2 * π * I + 2 * (l : ℂ) * (w : ℂ) * π * I)
  calc
    (1 / (Real.sqrt d : ℂ)) *
        (exp (π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ))) *
          ((Real.sqrt ((d : ℝ) / (c : ℝ)) : ℂ) * exp (π * I / 4) *
            exp (-(π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ)))) * S))
      = ((1 / (Real.sqrt d : ℂ)) * (Real.sqrt ((d : ℝ) / (c : ℝ)) : ℂ)) *
          (exp (π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ))) *
            exp (-(π * I * (B : ℂ) ^ 2 / (4 * (c : ℂ) * (d : ℂ))))) *
          exp (π * I / 4) * S := by ring
    _ = (1 / (Real.sqrt c : ℂ)) * 1 * exp (π * I / 4) * S := by
          rw [hsqrt_cancel, hexp_cancel]
    _ = (exp (π * I / 4) / (Real.sqrt c : ℂ)) * S := by ring

/-- **Cauchy–Kronecker Gauss sum reciprocity** on $\{0, \dots, d - 1\}$ and $\{0, \dots, c - 1\}$:
for positive integers $c, d > 0$ and a rational number $w \in \mathbb{Q}$ satisfying
$c d + 2 c w \in 2 \mathbb{Z}$,
$\frac{1}{\sqrt{d}} \sum_{k=0}^{d-1} \exp\!\left(\frac{c}{d}(k + w)^2 \pi i\right) =
\frac{e^{\pi i / 4}}{\sqrt{c}} \sum_{l=0}^{c-1}
\exp\!\left(-\frac{d}{c} l^2 \pi i + 2 l w \pi i\right)$. -/
theorem cauchy_kronecker_reciprocity_range {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {w : ℚ}
    (hpar : ∃ k : ℤ, (c * d : ℚ) + 2 * (c : ℚ) * w = 2 * (k : ℚ)) :
    (1 / (Real.sqrt d : ℂ)) *
        ∑ k ∈ Finset.range d,
          Complex.exp (((c : ℂ) / (d : ℂ)) * ((k : ℂ) + (w : ℂ)) ^ 2 * Real.pi * Complex.I) =
      (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt c : ℂ)) *
        ∑ l ∈ Finset.range c,
          Complex.exp (-((d : ℂ) / (c : ℂ)) * (l : ℂ) ^ 2 * Real.pi * Complex.I +
            2 * (l : ℂ) * (w : ℂ) * Real.pi * Complex.I) := by
  obtain ⟨k₀, hk₀⟩ := hpar
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hwC := ratCast_eq_of_parity hc hk₀
  have hperR :
      exp (-((d : ℂ) / (c : ℂ)) * (c : ℂ) ^ 2 * π * I + 2 * (c : ℂ) * (w : ℂ) * π * I) =
        exp (-((d : ℂ) / (c : ℂ)) * (((0 : ℕ) : ℂ)) ^ 2 * π * I +
          2 * (((0 : ℕ) : ℂ)) * (w : ℂ) * π * I) := by
    rw [show -((d : ℂ) / (c : ℂ)) * (c : ℂ) ^ 2 * π * I + 2 * (c : ℂ) * (w : ℂ) * π * I =
          ((k₀ - (c : ℤ) * (d : ℤ) : ℤ) : ℂ) * (2 * π * I) by
        rw [hwC]; push_cast; field_simp; ring,
      exp_int_mul_two_pi_mul_I]
    simp
  rw [← sum_Icc_one_eq_sum_range hd _ (cauchy_kronecker_lhs_periodic hc hd hk₀),
    ← sum_Icc_one_eq_sum_range hc _ hperR]
  exact cauchy_kronecker_reciprocity hc hd ⟨k₀, hk₀⟩

/-! ### Signed odd quadratic Gauss sums -/

/-- **Signed odd quadratic Gauss sum**: for every odd natural number $n$,
$\sum_{l=0}^{n-1} \left(-e^{\pi i / n}\right)^{l^2} = (-i)^{(n - 1) / 2} \sqrt{n}$. -/
theorem sum_neg_exp_sq_of_odd {n : ℕ} (hn : Odd n) :
    ∑ l ∈ Finset.range n, (-Complex.exp (Real.pi * Complex.I / (n : ℂ))) ^ (l ^ 2) =
      (-Complex.I) ^ ((n - 1) / 2) * (Real.sqrt n : ℂ) := by
  -- Step 1: Rewrite the signed odd sum as the half-period Gauss sum `halfPeriodGaussSum 1 n n`.
  have hn_pos : 0 < n := hn.pos
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsum : ∑ l ∈ range n, (-exp (π * I / (n : ℂ))) ^ (l ^ 2) =
      halfPeriodGaussSum ((1 : ℕ) : ℤ) (n : ℤ) n := by
    rw [halfPeriodGaussSum_def]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [show -exp (π * I / (n : ℂ)) = (-1 : ℂ) * exp (π * I / (n : ℂ)) by ring,
      mul_pow, neg_one_pow_sq, ← exp_pi_mul_I, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  -- Step 2: Apply half-period Landsberg–Schaar reciprocity and simplify the phase at `n = 2m + 1`.
  rw [hsum, halfPeriodGaussSum_landsberg_schaar Nat.one_pos hn_pos ⟨(n : ℤ), by push_cast; ring⟩,
    halfPeriodGaussSum_one_right, mul_one, Nat.cast_one, div_one]
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 - 1) / 2 = m by omega, mul_assoc, ← exp_add, Nat.cast_one,
    show π * I / 4 + -(π * I * (((2 * m + 1 : ℕ) : ℤ) : ℂ) ^ 2 /
          (4 * (1 : ℂ) * ((2 * m + 1 : ℕ) : ℂ))) = (m : ℂ) * (-(π / 2 * I)) by
        push_cast; field_simp; ring,
    exp_nat_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  ring

/-- **Conjugate signed odd quadratic Gauss sum**: for every odd natural number $n$,
$\sum_{l=0}^{n-1} \left(-e^{-\pi i / n}\right)^{l^2} = i^{(n - 1) / 2} \sqrt{n}$. -/
theorem sum_neg_exp_neg_sq_of_odd {n : ℕ} (hn : Odd n) :
    ∑ l ∈ Finset.range n, (-Complex.exp (-(Real.pi * Complex.I / (n : ℂ)))) ^ (l ^ 2) =
      Complex.I ^ ((n - 1) / 2) * (Real.sqrt n : ℂ) := by
  have hconj := congrArg (starRingEnd ℂ) (sum_neg_exp_sq_of_odd hn)
  rw [map_sum, map_mul, map_pow, map_neg, conj_I, neg_neg, conj_ofReal] at hconj
  rw [← hconj]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [map_pow, map_neg, ← exp_conj]
  congr 3
  simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_natCast]
  ring

end GaussSum
