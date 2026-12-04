module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# $\ell^{3/5}$ Coupling and Single-Prime Valuation-Split Bounds

This module develops the $\ell^{3/5}$ bilinear coupling, the concavity bound
$(1 - \varepsilon)^{3/5} \le 1 - \frac{3}{5}\varepsilon$, geometric tail estimates for
$p^{-7d/20}$, and the single-prime valuation-split estimates `single_prime_split_tiny_bound`
and `single_prime_split_spread_bound` used in the Koukoulopoulos–Maynard proof of the
Duffin–Schaeffer conjecture.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with $\ell^{3/5}$ single-prime split bounds.

## Main results

- `GCDGraphCore.sum_rpow_three_fifths_mul_le`
- `GCDGraphCore.one_sub_rpow_three_fifths_le`
- `GCDGraphCore.sum_rpow_neg_seven_twentieths_tail_le`
- `GCDGraphCore.sum_rpow_neg_seven_twentieths_tail_large_le`
- `GCDGraphCore.single_prime_split_tiny_bound`
- `GCDGraphCore.single_prime_split_spread_bound`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
-/

public section

open Finset

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 1: Elementary $\ell^{3/5}$ and Single-Prime Split Bounds -/

section SinglePrimeSplits

/-- For nonnegative weights on a finite index set, the $\ell^{3/5}$-bilinear sum satisfies
$\sum_{i \in s} (x_i y_i)^{3/5} \le (\sum_{i \in s} x_i)^{3/5} (\sum_{i \in s} y_i)^{3/5}$. -/
theorem sum_rpow_three_fifths_mul_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, (x i * y i) ^ (3 / 5 : ℝ) ≤
      (∑ i ∈ s, x i) ^ (3 / 5 : ℝ) * (∑ i ∈ s, y i) ^ (3 / 5 : ℝ) := by
  let X : ℝ := ∑ i ∈ s, x i
  let Y : ℝ := ∑ i ∈ s, y i
  have hX0 : 0 ≤ X := Finset.sum_nonneg hx
  have hY0 : 0 ≤ Y := Finset.sum_nonneg hy
  rcases hX0.eq_or_lt with hXe | hXpos
  · have hzero : ∀ i ∈ s, x i = 0 := by
      intro i hi
      have hle : x i ≤ X := Finset.single_le_sum hx hi
      linarith [hx i hi]
    have hsum0 : ∑ i ∈ s, (x i * y i) ^ (3 / 5 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
    rw [hsum0]
    exact mul_nonneg (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hY0 _)
  rcases hY0.eq_or_lt with hYe | hYpos
  · have hzero : ∀ i ∈ s, y i = 0 := by
      intro i hi
      have hle : y i ≤ Y := Finset.single_le_sum hy hi
      linarith [hy i hi]
    have hsum0 : ∑ i ∈ s, (x i * y i) ^ (3 / 5 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
    rw [hsum0]
    exact mul_nonneg (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hY0 _)
  have hterm : ∀ i ∈ s, (x i * y i) ^ (3 / 5 : ℝ) ≤
      (X * Y) ^ (3 / 5 : ℝ) * (Real.sqrt (x i / X) * Real.sqrt (y i / Y)) := by
    intro i hi
    have hxi : 0 ≤ x i := hx i hi
    have hyi : 0 ≤ y i := hy i hi
    have hui_nn : 0 ≤ x i / X := div_nonneg hxi hXpos.le
    have hvi_nn : 0 ≤ y i / Y := div_nonneg hyi hYpos.le
    have hui_le : x i / X ≤ 1 := (div_le_one hXpos).mpr (Finset.single_le_sum hx hi)
    have hvi_le : y i / Y ≤ 1 := (div_le_one hYpos).mpr (Finset.single_le_sum hy hi)
    have hur : (x i / X) ^ (3 / 5 : ℝ) ≤ Real.sqrt (x i / X) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hui_nn hui_le (by norm_num) (by norm_num)
    have hvr : (y i / Y) ^ (3 / 5 : ℝ) ≤ Real.sqrt (y i / Y) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge' hvi_nn hvi_le (by norm_num) (by norm_num)
    have hprod_eq : x i * y i = (X * Y) * ((x i / X) * (y i / Y)) := by
      field_simp [hXpos.ne', hYpos.ne']
    rw [hprod_eq, Real.mul_rpow (mul_nonneg hXpos.le hYpos.le) (mul_nonneg hui_nn hvi_nn),
      Real.mul_rpow hui_nn hvi_nn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hur hvr (Real.rpow_nonneg hvi_nn _)
      (Real.sqrt_nonneg _)) (Real.rpow_nonneg (mul_nonneg hXpos.le hYpos.le) _)
  have hcs_sq : (∑ i ∈ s, Real.sqrt (x i / X) * Real.sqrt (y i / Y)) ^ 2 ≤
      (∑ i ∈ s, x i / X) * (∑ i ∈ s, y i / Y) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (x i / X))
      (fun i ↦ Real.sqrt (y i / Y))
    refine h.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Real.sq_sqrt (div_nonneg (hx i hi) hXpos.le)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Real.sq_sqrt (div_nonneg (hy i hi) hYpos.le)
  have hsum_u : ∑ i ∈ s, x i / X = 1 := by
    rw [← Finset.sum_div]
    exact div_self hXpos.ne'
  have hsum_v : ∑ i ∈ s, y i / Y = 1 := by
    rw [← Finset.sum_div]
    exact div_self hYpos.ne'
  have hcs : ∑ i ∈ s, Real.sqrt (x i / X) * Real.sqrt (y i / Y) ≤ 1 := by
    rw [hsum_u, hsum_v, one_mul] at hcs_sq
    nlinarith [Finset.sum_nonneg (s := s) fun i _ ↦
      mul_nonneg (Real.sqrt_nonneg (x i / X)) (Real.sqrt_nonneg (y i / Y))]
  calc
    ∑ i ∈ s, (x i * y i) ^ (3 / 5 : ℝ)
        ≤ ∑ i ∈ s, (X * Y) ^ (3 / 5 : ℝ) * (Real.sqrt (x i / X) * Real.sqrt (y i / Y)) :=
          Finset.sum_le_sum hterm
    _ = (X * Y) ^ (3 / 5 : ℝ) * ∑ i ∈ s, Real.sqrt (x i / X) * Real.sqrt (y i / Y) := by
          rw [← Finset.mul_sum]
    _ ≤ (X * Y) ^ (3 / 5 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg (mul_nonneg hXpos.le hYpos.le) _)
    _ = X ^ (3 / 5 : ℝ) * Y ^ (3 / 5 : ℝ) := by
          rw [mul_one, Real.mul_rpow hXpos.le hYpos.le]

/-- Concavity tangent upper bound $(1 - \varepsilon)^{3/5} \le 1 - \frac{3}{5}\varepsilon$ for
$\varepsilon \le 1$. -/
theorem one_sub_rpow_three_fifths_le {ε : ℝ} (hε1 : ε ≤ 1) :
    (1 - ε) ^ (3 / 5 : ℝ) ≤ 1 - (3 / 5 : ℝ) * ε := by
  let t : ℝ := 1 - ε
  have ht0 : 0 ≤ t := sub_nonneg.mpr hε1
  have hpoly : (2 + 3 * t) ^ 5 - 3125 * t ^ 3 =
      (1 - t) ^ 2 * (32 + 304 * t + 1296 * t ^ 2 + 243 * t ^ 3) := by
    ring
  have hpow5 : t ^ 3 ≤ ((2 + 3 * t) / 5) ^ 5 := by
    have hdiff : 0 ≤ (2 + 3 * t) ^ 5 - 3125 * t ^ 3 := by
      rw [hpoly]
      positivity
    linarith [show ((2 + 3 * t) / 5) ^ 5 = (2 + 3 * t) ^ 5 / 3125 by ring]
  have hbase_nn : 0 ≤ (2 + 3 * t) / 5 := by positivity
  have hrpow : (t ^ 3) ^ (1 / 5 : ℝ) ≤ (((2 + 3 * t) / 5) ^ 5) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow (pow_nonneg ht0 3) hpow5 (by norm_num)
  have hleft : (t ^ 3) ^ (1 / 5 : ℝ) = t ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht0]
    norm_num
  have hright : (((2 + 3 * t) / 5) ^ 5) ^ (1 / 5 : ℝ) = (2 + 3 * t) / 5 := by
    rw [← Real.rpow_natCast ((2 + 3 * t) / 5) 5, ← Real.rpow_mul hbase_nn]
    norm_num
  have hlin : (2 + 3 * t) / 5 = 1 - (3 / 5 : ℝ) * ε := by
    dsimp only [t]
    ring
  rw [hleft, hright, hlin] at hrpow
  exact hrpow

private lemma rpow_neg_le_of_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs)

private lemma geom_Icc_one_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, r ^ d ≤ r / (1 - r) := by
  rcases D with _ | D'
  · rw [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
    exact div_nonneg hr0 (by linarith)
  · have hIcc : Finset.Icc 1 (D' + 1) = (Finset.range (D' + 1)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.add_right_cancel h)]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
    have hgeom : (r ^ (D' + 1) - 1) / (r - 1) = (1 - r ^ (D' + 1)) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [hgeom, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have hpow_nn : 0 ≤ r ^ (D' + 1) := pow_nonneg hr0 _
    nlinarith

/-- For `p ≥ 2` and `D : ℕ`, the geometric tail of `2 * p ^ (-7d/20)` over `1 ≤ d ≤ D` is at
most `10 * p ^ (-7/20)`. -/
theorem sum_rpow_neg_seven_twentieths_tail_le {p : ℕ} (hp : 2 ≤ p) (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) ≤
      10 * (p : ℝ) ^ (-(7 / 20 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let r : ℝ := (p : ℝ) ^ (-(7 / 20 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_le : r ≤ 4 / 5 := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpow2 : (2 : ℝ) ^ (-(7 / 20 : ℝ)) < 4 / 5 := by
      have h54 : ((5 / 4 : ℝ) ^ 20) < (2 : ℝ) ^ 7 := by norm_num
      have hpow54 : ((5 / 4 : ℝ) ^ 20) ^ (1 / 20 : ℝ) < ((2 : ℝ) ^ 7) ^ (1 / 20 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) h54 (by norm_num)
      have hl : ((5 / 4 : ℝ) ^ 20) ^ (1 / 20 : ℝ) = 5 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr' : ((2 : ℝ) ^ 7) ^ (1 / 20 : ℝ) = (2 : ℝ) ^ (7 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl, hr'] at hpow54
      rw [Real.rpow_neg (by norm_num)]
      have hinv := (inv_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (by norm_num : (0 : ℝ) < 5 / 4)).mpr hpow54
      linarith
    exact (rpow_neg_le_of_le (by norm_num) h2 (by norm_num)).trans hpow2.le
  have h1r : 1 / 5 ≤ 1 - r := by linarith
  have hterm : ∀ d : ℕ, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) = 2 * r ^ d := fun d ↦ by
    congr 1; rw [← Real.rpow_natCast r d]; dsimp only [r]; rw [← Real.rpow_mul hp_pos.le]
  calc
    ∑ d ∈ Finset.Icc 1 D, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))
        = 2 * ∑ d ∈ Finset.Icc 1 D, r ^ d := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ hterm d
    _ ≤ 2 * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_Icc_one_sum_le hr_pos.le (by linarith) D) (by norm_num)
    _ ≤ 10 * r := by
          have hdiv : r / (1 - r) ≤ r / (1 / 5) :=
            div_le_div_of_nonneg_left hr_pos.le (by norm_num) h1r
          linarith

/-- Stronger tail bound for primes `10^200 ≤ p`: the geometric tail is at most `4 * p ^ (-7/20)`. -/
theorem sum_rpow_neg_seven_twentieths_tail_large_le {p : ℕ} (hp : 10 ^ 200 ≤ p) (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) ≤
      4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let r : ℝ := (p : ℝ) ^ (-(7 / 20 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hp_pos _
  have hr_le : r ≤ 1 / 2 := by
    have hp_ge : (16 : ℝ) ≤ (p : ℝ) := by
      have : 16 ≤ 10 ^ 200 := by norm_num
      exact_mod_cast this.trans hp
    have h16 : (16 : ℝ) ^ (-(7 / 20 : ℝ)) ≤ 1 / 2 := by
      have h16_4 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hle : (16 : ℝ) ^ (-(7 / 20 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact hle.trans_eq h16_4
    exact (rpow_neg_le_of_le (by norm_num) hp_ge (by norm_num)).trans h16
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  have hterm : ∀ d : ℕ, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) = 2 * r ^ d := fun d ↦ by
    congr 1; rw [← Real.rpow_natCast r d]; dsimp only [r]; rw [← Real.rpow_mul hp_pos.le]
  calc
    ∑ d ∈ Finset.Icc 1 D, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))
        = 2 * ∑ d ∈ Finset.Icc 1 D, r ^ d := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ hterm d
    _ ≤ 2 * (r / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_Icc_one_sum_le hr_pos.le (by linarith) D) (by norm_num)
    _ ≤ 4 * r := by
          have hdiv : r / (1 - r) ≤ r / (1 / 2) :=
            div_le_div_of_nonneg_left hr_pos.le (by norm_num) h1r
          linarith

private lemma diag_offdiag_decomp {p : ℕ} (A B : Finset ℕ) (u v : ℕ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, (u a * v b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) =
      (∑ a ∈ A ∩ B, (u a * v a) ^ (3 / 5 : ℝ)) +
        ∑ a ∈ A, ∑ b ∈ B, if a = b then 0 else
          (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) := by
  have h1 : ∀ a ∈ A,
      ∑ b ∈ B, (u a * v b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) =
      (if a ∈ B then (u a * v a) ^ (3 / 5 : ℝ) else 0) +
        ∑ b ∈ B, if a = b then 0 else
          (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) := by
    intro a _
    by_cases haB : a ∈ B
    · simp only [haB, ↓reduceIte]
      rw [← Finset.add_sum_erase B _ haB]
      have hself : (u a * v a) ^ (3 / 5 : ℝ) *
          (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (a : ℤ)|) = (u a * v a) ^ (3 / 5 : ℝ) := by
        simp
      rw [hself]
      conv_rhs => rw [← Finset.add_sum_erase B _ haB]
      simp only [↓reduceIte, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp [hne]
    · simp only [haB, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : a ≠ b := fun h ↦ haB (h ▸ hb)
      simp [hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]

private lemma sum_offdiag_shift_rpow_le {p : ℕ} (_hp : 2 ≤ p) (A B : Finset ℕ)
    {u v : ℕ → ℝ} (hu : ∀ a ∈ A, 0 ≤ u a) (hv : ∀ b ∈ B, 0 ≤ v b) :
    ∑ a ∈ A, ∑ b ∈ B, (if a = b then 0 else
      (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) ≤
      (∑ d ∈ Finset.Icc 1 (A.sup id + B.sup id),
        (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))) *
          (∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ) := by
  let D : ℕ := A.sup id + B.sup id
  have hU0 : 0 ≤ ∑ a ∈ A, u a := Finset.sum_nonneg hu
  have hpart :
      ∑ a ∈ A, ∑ b ∈ B, (if a = b then 0 else
        (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) =
      ∑ d ∈ Finset.Icc 1 D, (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) *
        ((∑ a ∈ A.filter (fun a ↦ a + d ∈ B), (u a * v (a + d)) ^ (3 / 5 : ℝ)) +
         (∑ b ∈ B.filter (fun b ↦ b + d ∈ A), (u (b + d) * v b) ^ (3 / 5 : ℝ))) := by
    rw [← Finset.sum_product']
    let f : ℕ × ℕ → ℝ := fun e ↦ if e.1 = e.2 then 0 else
      (u e.1 * v e.2) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(e.1 : ℤ) - (e.2 : ℤ)|)
    have hsplit : ∑ e ∈ A ×ˢ B, f e =
        ∑ d ∈ Finset.Icc 1 D, ∑ e ∈ (A ×ˢ B).filter
          (fun e ↦ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) = d), f e := by
      have hne : ∑ e ∈ A ×ˢ B, f e =
          ∑ e ∈ (A ×ˢ B).filter (fun e ↦ e.1 ≠ e.2), f e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases h : e.1 = e.2
        · simp [f, h]
        · simp [h]
      rw [hne]
      refine (Finset.sum_fiberwise_of_maps_to (s := (A ×ˢ B).filter (fun e ↦ e.1 ≠ e.2))
        (t := Finset.Icc 1 D) (g := fun e ↦ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ))) ?_ f).symm.trans ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_product] at he
        have hd1 : 1 ≤ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) :=
          Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he.2))
        have ha_le : e.1 ≤ A.sup id := Finset.le_sup (f := id) he.1.1
        have hb_le : e.2 ≤ B.sup id := Finset.le_sup (f := id) he.1.2
        have hd_le : Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ D := by dsimp only [D]; omega
        exact Finset.mem_Icc.mpr ⟨hd1, hd_le⟩
      · refine Finset.sum_congr rfl fun d hd ↦ ?_
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd ⊢
        constructor
        · rintro ⟨⟨⟨ha, hb⟩, _⟩, hnat⟩; exact ⟨⟨ha, hb⟩, hnat⟩
        · rintro ⟨⟨ha, hb⟩, hnat⟩
          have hne : e.1 ≠ e.2 := by
            intro heq; rw [heq, sub_self, Int.natAbs_zero] at hnat; omega
          exact ⟨⟨⟨ha, hb⟩, hne⟩, hnat⟩
    rw [hsplit]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    let e₁ : ℕ ↪ ℕ × ℕ := ⟨fun a ↦ (a, a + d), fun a b h ↦ (Prod.ext_iff.mp h).1⟩
    let e₂ : ℕ ↪ ℕ × ℕ := ⟨fun b ↦ (b + d, b), fun a b h ↦ (Prod.ext_iff.mp h).2⟩
    have he₁ : ∀ a : ℕ, e₁ a = (a, a + d) := fun _ ↦ rfl
    have he₂ : ∀ b : ℕ, e₂ b = (b + d, b) := fun _ ↦ rfl
    have hfilt : ((A ×ˢ B).filter (fun e ↦ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) = d)) =
        ((A.filter (fun a ↦ a + d ∈ B)).map e₁) ∪ ((B.filter (fun b ↦ b + d ∈ A)).map e₂) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_map, he₁, he₂]
      constructor
      · rintro ⟨⟨ha, hb⟩, hnat⟩
        rcases lt_trichotomy e.1 e.2 with hlt | heq | hgt
        · refine Or.inl ⟨e.1, ⟨ha, ?_⟩, ?_⟩
          · have : e.1 + d = e.2 := by omega
            rwa [this]
          · ext <;> [rfl; omega]
        · rw [heq, sub_self, Int.natAbs_zero] at hnat; omega
        · refine Or.inr ⟨e.2, ⟨hb, ?_⟩, ?_⟩
          · have : e.2 + d = e.1 := by omega
            rwa [this]
          · ext <;> [omega; rfl]
      · rintro (⟨a, ⟨ha, hab⟩, rfl⟩ | ⟨b, ⟨hb, hba⟩, rfl⟩)
        · exact ⟨⟨ha, hab⟩, by omega⟩
        · exact ⟨⟨hba, hb⟩, by omega⟩
    have hdisj : Disjoint ((A.filter (fun a ↦ a + d ∈ B)).map e₁)
        ((B.filter (fun b ↦ b + d ∈ A)).map e₂) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_map, he₁, he₂] at he1 he2
      rcases he1 with ⟨a, _, rfl⟩
      rcases he2 with ⟨b, _, heq⟩
      have h1 := (Prod.ext_iff.mp heq).1
      have h2 := (Prod.ext_iff.mp heq).2
      omega
    rw [hfilt, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hterm1 : ∑ a ∈ A.filter (fun a ↦ a + d ∈ B), f (e₁ a) =
        (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) *
          ∑ a ∈ A.filter (fun a ↦ a + d ∈ B), (u a * v (a + d)) ^ (3 / 5 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [he₁]; dsimp only [f]
      have hne : a ≠ a + d := by omega
      have habs : ((|(a : ℤ) - ((a + d : ℕ) : ℤ)| : ℤ) : ℝ) = (d : ℝ) := by
        have : ((a : ℤ) - ((a + d : ℕ) : ℤ)) = -(d : ℤ) := by push_cast; ring
        rw [this, abs_neg]; simp
      simp only [hne, ↓reduceIte, habs, mul_comm]
    have hterm2 : ∑ b ∈ B.filter (fun b ↦ b + d ∈ A), f (e₂ b) =
        (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) *
          ∑ b ∈ B.filter (fun b ↦ b + d ∈ A), (u (b + d) * v b) ^ (3 / 5 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [he₂]; dsimp only [f]
      have hne : b + d ≠ b := by omega
      have habs : ((|((b + d : ℕ) : ℤ) - (b : ℤ)| : ℤ) : ℝ) = (d : ℝ) := by
        have : (((b + d : ℕ) : ℤ) - (b : ℤ)) = (d : ℤ) := by push_cast; ring
        rw [this]; simp
      simp only [hne, ↓reduceIte, habs, mul_comm]
    rw [hterm1, hterm2, mul_add]
  rw [hpart]
  have hshift_bd : ∀ d ∈ Finset.Icc 1 D,
      (∑ a ∈ A.filter (fun a ↦ a + d ∈ B), (u a * v (a + d)) ^ (3 / 5 : ℝ)) +
        (∑ b ∈ B.filter (fun b ↦ b + d ∈ A), (u (b + d) * v b) ^ (3 / 5 : ℝ)) ≤
      2 * ((∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ)) := by
    intro d _
    let A₁ := A.filter (fun a ↦ a + d ∈ B)
    let B₁ := B.filter (fun b ↦ b + d ∈ A)
    have h1 : ∑ a ∈ A₁, (u a * v (a + d)) ^ (3 / 5 : ℝ) ≤
        (∑ a ∈ A₁, u a) ^ (3 / 5 : ℝ) * (∑ a ∈ A₁, v (a + d)) ^ (3 / 5 : ℝ) :=
      sum_rpow_three_fifths_mul_le A₁ (fun a ha ↦ hu a (Finset.mem_filter.mp ha).1)
        (fun a ha ↦ hv (a + d) (Finset.mem_filter.mp ha).2)
    have h1_u : ∑ a ∈ A₁, u a ≤ ∑ a ∈ A, u a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a ha _ ↦ hu a ha
    have h1_v : ∑ a ∈ A₁, v (a + d) ≤ ∑ b ∈ B, v b := by
      rw [← Finset.sum_image (f := v) (g := (· + d)) (fun a _ b _ h ↦ Nat.add_right_cancel h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro b hb; rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.mp ha).2) fun b hb _ ↦ hv b hb
    have h1' : ∑ a ∈ A₁, (u a * v (a + d)) ^ (3 / 5 : ℝ) ≤
        (∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ) :=
      h1.trans (mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦ hu a (Finset.mem_filter.mp ha).1)
          h1_u (by norm_num))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦ hv (a + d) (Finset.mem_filter.mp ha).2)
          h1_v (by norm_num))
        (Real.rpow_nonneg (Finset.sum_nonneg fun a ha ↦ hv (a + d) (Finset.mem_filter.mp ha).2) _)
        (Real.rpow_nonneg hU0 _))
    have h2 : ∑ b ∈ B₁, (u (b + d) * v b) ^ (3 / 5 : ℝ) ≤
        (∑ b ∈ B₁, u (b + d)) ^ (3 / 5 : ℝ) * (∑ b ∈ B₁, v b) ^ (3 / 5 : ℝ) :=
      sum_rpow_three_fifths_mul_le B₁ (fun b hb ↦ hu (b + d) (Finset.mem_filter.mp hb).2)
        (fun b hb ↦ hv b (Finset.mem_filter.mp hb).1)
    have h2_u : ∑ b ∈ B₁, u (b + d) ≤ ∑ a ∈ A, u a := by
      rw [← Finset.sum_image (f := u) (g := (· + d)) (fun a _ b _ h ↦ Nat.add_right_cancel h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
        exact (Finset.mem_filter.mp hb).2) fun a ha _ ↦ hu a ha
    have h2_v : ∑ b ∈ B₁, v b ≤ ∑ b ∈ B, v b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b hb _ ↦ hv b hb
    have h2' : ∑ b ∈ B₁, (u (b + d) * v b) ^ (3 / 5 : ℝ) ≤
        (∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ) :=
      h2.trans (mul_le_mul
        (Real.rpow_le_rpow (Finset.sum_nonneg fun b hb ↦ hu (b + d) (Finset.mem_filter.mp hb).2)
          h2_u (by norm_num))
        (Real.rpow_le_rpow (Finset.sum_nonneg fun b hb ↦ hv b (Finset.mem_filter.mp hb).1)
          h2_v (by norm_num))
        (Real.rpow_nonneg (Finset.sum_nonneg fun b hb ↦ hv b (Finset.mem_filter.mp hb).1) _)
        (Real.rpow_nonneg hU0 _))
    linarith
  have hsum_le :
      ∑ d ∈ Finset.Icc 1 D, (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) *
        ((∑ a ∈ A.filter (fun a ↦ a + d ∈ B), (u a * v (a + d)) ^ (3 / 5 : ℝ)) +
         (∑ b ∈ B.filter (fun b ↦ b + d ∈ A), (u (b + d) * v b) ^ (3 / 5 : ℝ))) ≤
      ∑ d ∈ Finset.Icc 1 D, (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ)) *
        (2 * ((∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ))) :=
    Finset.sum_le_sum fun d hd ↦
      mul_le_mul_of_nonneg_left (hshift_bd d hd) (Real.rpow_nonneg (by positivity) _)
  refine hsum_le.trans_eq ?_
  rw [← Finset.sum_mul]
  calc
    (∑ d ∈ Finset.Icc 1 D, (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))) *
        (2 * ((∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ)))
        = (∑ d ∈ Finset.Icc 1 D, (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))) *
            (∑ a ∈ A, u a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, v b) ^ (3 / 5 : ℝ) := by
          rw [← Finset.mul_sum]; ring

/-- Single-prime step bound for a general prime `p ≥ 2` (`P_tiny` regime):
$\sum_{a, b} (x_a y_b)^{3/5} p^{-7|a-b|/20} \le
(1 + 10 p^{-7/20}) (\sum x_a)^{3/5} (\sum y_b)^{3/5}$. -/
theorem single_prime_split_tiny_bound {p : ℕ} (hp : 2 ≤ p) (A B : Finset ℕ) {x y : ℕ → ℝ}
    (hx : ∀ a ∈ A, 0 ≤ x a) (hy : ∀ b ∈ B, 0 ≤ y b) :
    ∑ a ∈ A, ∑ b ∈ B, (x a * y b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) ≤
      (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) *
        ((∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ)) := by
  let Sdiag := ∑ a ∈ A ∩ B, (x a * y a) ^ (3 / 5 : ℝ)
  let Soff := ∑ a ∈ A, ∑ b ∈ B, if a = b then 0 else
    (x a * y b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)
  have hdecomp :
      ∑ a ∈ A, ∑ b ∈ B, (x a * y b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) = Sdiag + Soff :=
    diag_offdiag_decomp A B x y
  have hdiag : Sdiag ≤ (∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ) := by
    have h0 := sum_rpow_three_fifths_mul_le (A ∩ B)
      (fun a ha ↦ hx a (Finset.mem_inter.mp ha).1)
      (fun a ha ↦ hy a (Finset.mem_inter.mp ha).2)
    have hx_le : ∑ a ∈ A ∩ B, x a ≤ ∑ a ∈ A, x a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun a ha _ ↦ hx a ha
    have hy_le : ∑ a ∈ A ∩ B, y a ≤ ∑ b ∈ B, y b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun b hb _ ↦ hy b hb
    exact h0.trans (mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦ hx a (Finset.mem_inter.mp ha).1)
        hx_le (by norm_num))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦ hy a (Finset.mem_inter.mp ha).2)
        hy_le (by norm_num))
      (Real.rpow_nonneg (Finset.sum_nonneg fun a ha ↦ hy a (Finset.mem_inter.mp ha).2) _)
      (Real.rpow_nonneg (Finset.sum_nonneg hx) _))
  have hoff : Soff ≤ 10 * (p : ℝ) ^ (-(7 / 20 : ℝ)) *
      ((∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ)) := by
    have h1 := sum_offdiag_shift_rpow_le hp A B hx hy
    have h2 := sum_rpow_neg_seven_twentieths_tail_le hp (A.sup id + B.sup id)
    have hXY : 0 ≤ (∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg hx) _)
        (Real.rpow_nonneg (Finset.sum_nonneg hy) _)
    calc
      Soff ≤ (∑ d ∈ Finset.Icc 1 (A.sup id + B.sup id),
          (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))) *
          (∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ) := h1
      _ = (∑ d ∈ Finset.Icc 1 (A.sup id + B.sup id),
          (2 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * (d : ℝ))) *
          ((∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ)) := by ring
      _ ≤ (10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) *
          ((∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hXY
  rw [hdecomp]
  linarith

private lemma diag_rpow_three_fifths_le_of_mul_le (A B : Finset ℕ) {u v : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hu_nn : ∀ a ∈ A, 0 ≤ u a) (hv_nn : ∀ b ∈ B, 0 ≤ v b)
    (hu_sum : ∑ a ∈ A, u a = 1) (hv_sum : ∑ b ∈ B, v b = 1)
    (hmul : ∀ a ∈ A ∩ B, u a * v a ≤ c) :
    ∑ a ∈ A ∩ B, (u a * v a) ^ (3 / 5 : ℝ) ≤ c ^ (1 / 10 : ℝ) := by
  have hterm : ∀ a ∈ A ∩ B,
      (u a * v a) ^ (3 / 5 : ℝ) ≤ c ^ (1 / 10 : ℝ) * (Real.sqrt (u a) * Real.sqrt (v a)) := by
    intro a ha
    have hua := hu_nn a (Finset.mem_inter.mp ha).1
    have hva := hv_nn a (Finset.mem_inter.mp ha).2
    have huv_nn : 0 ≤ u a * v a := mul_nonneg hua hva
    have hexp : (u a * v a) ^ (3 / 5 : ℝ) =
        (u a * v a) ^ (1 / 10 : ℝ) * (Real.sqrt (u a) * Real.sqrt (v a)) := by
      rw [← Real.sqrt_mul hua, Real.sqrt_eq_rpow,
        ← Real.rpow_add_of_nonneg huv_nn (by norm_num) (by norm_num)]
      norm_num
    rw [hexp]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow huv_nn (hmul a ha) (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcs_sq : (∑ a ∈ A ∩ B, Real.sqrt (u a) * Real.sqrt (v a)) ^ 2 ≤
      (∑ a ∈ A ∩ B, u a) * (∑ a ∈ A ∩ B, v a) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (A ∩ B)
      (fun a ↦ Real.sqrt (u a)) (fun a ↦ Real.sqrt (v a))
    refine h.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt (hu_nn a (Finset.mem_inter.mp ha).1)
    · exact Finset.sum_congr rfl fun a ha ↦ Real.sq_sqrt (hv_nn a (Finset.mem_inter.mp ha).2)
  have hsumAB_u : ∑ a ∈ A ∩ B, u a ≤ 1 := by
    rw [← hu_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun a ha _ ↦ hu_nn a ha
  have hsumAB_v : ∑ a ∈ A ∩ B, v a ≤ 1 := by
    rw [← hv_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun b hb _ ↦ hv_nn b hb
  have hcs : ∑ a ∈ A ∩ B, Real.sqrt (u a) * Real.sqrt (v a) ≤ 1 := by
    nlinarith [mul_le_mul hsumAB_u hsumAB_v
      (Finset.sum_nonneg fun a ha ↦ hv_nn a (Finset.mem_inter.mp ha).2) zero_le_one,
      Finset.sum_nonneg (s := A ∩ B) fun a _ ↦
        mul_nonneg (Real.sqrt_nonneg (u a)) (Real.sqrt_nonneg (v a))]
  calc
    ∑ a ∈ A ∩ B, (u a * v a) ^ (3 / 5 : ℝ)
        ≤ ∑ a ∈ A ∩ B, c ^ (1 / 10 : ℝ) * (Real.sqrt (u a) * Real.sqrt (v a)) :=
          Finset.sum_le_sum hterm
    _ = c ^ (1 / 10 : ℝ) * ∑ a ∈ A ∩ B, Real.sqrt (u a) * Real.sqrt (v a) := by
          rw [← Finset.mul_sum]
    _ ≤ c ^ (1 / 10 : ℝ) := mul_le_of_le_one_right (Real.rpow_nonneg hc _) hcs

/-- Single-prime step bound for a spread prime `p ≥ 10^200` (`P_spread` regime): if no single
exponent `r₀` simultaneously captures more than `1 - p^(-3/5)` of both the `x`-mass and the
`y`-mass, then the `p^{-7|a-b|/20}`-weighted $\ell^{3/5}$ sum is at most `(X * Y)^{3/5}`. -/
theorem single_prime_split_spread_bound {p : ℕ} (hp : 10 ^ 200 ≤ p) (A B : Finset ℕ)
    {x y : ℕ → ℝ} (hx : ∀ a ∈ A, 0 ≤ x a) (hy : ∀ b ∈ B, 0 ≤ y b)
    (hX : 0 < ∑ a ∈ A, x a) (hY : 0 < ∑ b ∈ B, y b)
    (hspread : ∀ r₀ : ℕ,
      ¬ (1 - (if r₀ ∈ A then x r₀ else 0) / (∑ a ∈ A, x a) < (p : ℝ) ^ (-(3 / 5 : ℝ)) ∧
         1 - (if r₀ ∈ B then y r₀ else 0) / (∑ b ∈ B, y b) < (p : ℝ) ^ (-(3 / 5 : ℝ)))) :
    ∑ a ∈ A, ∑ b ∈ B, (x a * y b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) ≤
      (∑ a ∈ A, x a) ^ (3 / 5 : ℝ) * (∑ b ∈ B, y b) ^ (3 / 5 : ℝ) := by
  let X : ℝ := ∑ a ∈ A, x a
  let Y : ℝ := ∑ b ∈ B, y b
  let u : ℕ → ℝ := fun a ↦ (if a ∈ A then x a else 0) / X
  let v : ℕ → ℝ := fun b ↦ (if b ∈ B then y b else 0) / Y
  have hu_nn : ∀ a ∈ A, 0 ≤ u a := fun a ha ↦ div_nonneg (by simp [ha, hx a ha]) hX.le
  have hv_nn : ∀ b ∈ B, 0 ≤ v b := fun b hb ↦ div_nonneg (by simp [hb, hy b hb]) hY.le
  have hu_sum : ∑ a ∈ A, u a = 1 := by
    have : ∑ a ∈ A, u a = ∑ a ∈ A, x a / X := Finset.sum_congr rfl fun a ha ↦ by simp [u, ha]
    rw [this, ← Finset.sum_div]
    exact div_self hX.ne'
  have hv_sum : ∑ b ∈ B, v b = 1 := by
    have : ∑ b ∈ B, v b = ∑ b ∈ B, y b / Y := Finset.sum_congr rfl fun b hb ↦ by simp [v, hb]
    rw [this, ← Finset.sum_div]
    exact div_self hY.ne'
  have hu_le_one : ∀ a ∈ A, u a ≤ 1 := fun a ha ↦ by
    have hle : u a ≤ ∑ a' ∈ A, u a' := Finset.single_le_sum hu_nn ha
    rwa [hu_sum] at hle
  have hv_le_one : ∀ b ∈ B, v b ≤ 1 := fun b hb ↦ by
    have hle : v b ≤ ∑ b' ∈ B, v b' := Finset.single_le_sum hv_nn hb
    rwa [hv_sum] at hle
  have hnorm :
      ∑ a ∈ A, ∑ b ∈ B, (x a * y b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) =
      (X ^ (3 / 5 : ℝ) * Y ^ (3 / 5 : ℝ)) *
        ∑ a ∈ A, ∑ b ∈ B, (u a * v b) ^ (3 / 5 : ℝ) *
          (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hxy : x a * y b = (X * Y) * (u a * v b) := by
      dsimp only [u, v]
      simp only [ha, hb, ↓reduceIte]
      calc
        x a * y b = (X * (x a / X)) * (Y * (y b / Y)) := by
          rw [mul_div_cancel₀ _ hX.ne', mul_div_cancel₀ _ hY.ne']
        _ = (X * Y) * (x a / X * (y b / Y)) := by ring
    rw [hxy, Real.mul_rpow (mul_nonneg hX.le hY.le) (mul_nonneg (hu_nn a ha) (hv_nn b hb)),
      Real.mul_rpow hX.le hY.le]
    ring
  rw [hnorm]
  suffices hunit :
      ∑ a ∈ A, ∑ b ∈ B, (u a * v b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) ≤ 1 by
    have hXY_nn : 0 ≤ X ^ (3 / 5 : ℝ) * Y ^ (3 / 5 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hY.le _)
    simpa [mul_one] using mul_le_mul_of_nonneg_left hunit hXY_nn
  have hp2 : 2 ≤ p := (by norm_num : 2 ≤ 10 ^ 200).trans hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let Sdiag := ∑ a ∈ A ∩ B, (u a * v a) ^ (3 / 5 : ℝ)
  let Soff := ∑ a ∈ A, ∑ b ∈ B, if a = b then 0 else
    (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)
  have hdecomp :
      ∑ a ∈ A, ∑ b ∈ B, (u a * v b) ^ (3 / 5 : ℝ) *
        (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) = Sdiag + Soff :=
    diag_offdiag_decomp A B u v
  rw [hdecomp]
  have hoff_uncond : Soff ≤ 4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) := by
    have h1 := sum_offdiag_shift_rpow_le hp2 A B hu_nn hv_nn
    have h2 := sum_rpow_neg_seven_twentieths_tail_large_le hp (A.sup id + B.sup id)
    rw [hu_sum, hv_sum, Real.one_rpow, mul_one, mul_one] at h1
    exact h1.trans h2
  have hp_7_20_le : (p : ℝ) ^ (-(7 / 20 : ℝ)) ≤ 1 / 10 ^ 6 := by
    have h10 : (10 : ℝ) ^ (200 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hmono : (p : ℝ) ^ (-(7 / 20 : ℝ)) ≤ ((10 : ℝ) ^ (200 : ℕ)) ^ (-(7 / 20 : ℝ)) :=
      rpow_neg_le_of_le (by positivity) h10 (by norm_num)
    have heq : ((10 : ℝ) ^ (200 : ℕ)) ^ (-(7 / 20 : ℝ)) = (10 : ℝ) ^ (-70 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 200, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h10_le : (10 : ℝ) ^ (-70 : ℝ) ≤ 1 / 10 ^ 6 := by
      rw [show (-70 : ℝ) = ((-70 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    exact hmono.trans (heq ▸ h10_le)
  have h999_le : (999 / 1000 : ℝ) ^ (1 / 10 : ℝ) ≤ 1 - 1 / 20000 := by
    have hpow : (999 / 1000 : ℝ) ≤ (1 - 1 / 20000 : ℝ) ^ (10 : ℕ) := by norm_num
    have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hr : ((1 - 1 / 20000 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 1 - 1 / 20000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hr] at h
  by_cases hA : ∃ r₀ ∈ A, 999 / 1000 < u r₀
  · by_cases hB : ∃ s₀ ∈ B, 999 / 1000 < v s₀
    · obtain ⟨r₀, hr₀A, hr₀_gt⟩ := hA
      obtain ⟨s₀, hs₀B, hs₀_gt⟩ := hB
      by_cases hrs : r₀ = s₀
      · subst hrs
        have hnot := hspread r₀
        have hu_eq : (if r₀ ∈ A then x r₀ else 0) / X = u r₀ := rfl
        have hv_eq : (if r₀ ∈ B then y r₀ else 0) / Y = v r₀ := rfl
        rw [hu_eq, hv_eq] at hnot
        let ε : ℝ := 1 - u r₀
        let η : ℝ := 1 - v r₀
        have hε0 : 0 ≤ ε := sub_nonneg.mpr (hu_le_one r₀ hr₀A)
        have hη0 : 0 ≤ η := sub_nonneg.mpr (hv_le_one r₀ hs₀B)
        have hε_lt : ε < 1 / 1000 := by dsimp only [ε]; linarith
        have hη_lt : η < 1 / 1000 := by dsimp only [η]; linarith
        have hmax_ge : (p : ℝ) ^ (-(3 / 5 : ℝ)) ≤ max ε η := by
          by_contra hlt
          push Not at hlt
          exact hnot ⟨lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (le_max_right _ _) hlt⟩
        let m : ℝ := max ε η
        have hm0 : 0 ≤ m := le_max_of_le_left hε0
        have hm_lt : m < 1 / 1000 := max_lt hε_lt hη_lt
        have hm_ge : (p : ℝ) ^ (-(3 / 5 : ℝ)) ≤ m := hmax_ge
        have hr₀_mem : r₀ ∈ A ∩ B := Finset.mem_inter.mpr ⟨hr₀A, hs₀B⟩
        have hdiag_split : Sdiag = (u r₀ * v r₀) ^ (3 / 5 : ℝ) +
            ∑ a ∈ (A ∩ B).erase r₀, (u a * v a) ^ (3 / 5 : ℝ) :=
          (Finset.add_sum_erase (A ∩ B) (fun a ↦ (u a * v a) ^ (3 / 5 : ℝ)) hr₀_mem).symm
        have hu_rest : ∑ a ∈ A.erase r₀, u a = ε := by
          have := Finset.add_sum_erase A u hr₀A
          dsimp only [ε]; linarith [hu_sum]
        have hv_rest : ∑ b ∈ B.erase r₀, v b = η := by
          have := Finset.add_sum_erase B v hs₀B
          dsimp only [η]; linarith [hv_sum]
        have hrest_diag : ∑ a ∈ (A ∩ B).erase r₀, (u a * v a) ^ (3 / 5 : ℝ) ≤
            ε ^ (3 / 5 : ℝ) * η ^ (3 / 5 : ℝ) := by
          have h0 := sum_rpow_three_fifths_mul_le ((A ∩ B).erase r₀)
            (fun a ha ↦ hu_nn a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).1)
            (fun a ha ↦ hv_nn a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).2)
          have hsubA : (A ∩ B).erase r₀ ⊆ A.erase r₀ := fun a ha ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).1⟩
          have hsubB : (A ∩ B).erase r₀ ⊆ B.erase r₀ := fun a ha ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).2⟩
          have hsumA : ∑ a ∈ (A ∩ B).erase r₀, u a ≤ ε := by
            rw [← hu_rest]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsubA
              fun a ha _ ↦ hu_nn a (Finset.mem_erase.mp ha).2
          have hsumB : ∑ a ∈ (A ∩ B).erase r₀, v a ≤ η := by
            rw [← hv_rest]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsubB
              fun b hb _ ↦ hv_nn b (Finset.mem_erase.mp hb).2
          exact h0.trans (mul_le_mul
            (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦
              hu_nn a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).1) hsumA (by norm_num))
            (Real.rpow_le_rpow (Finset.sum_nonneg fun a ha ↦
              hv_nn a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).2) hsumB (by norm_num))
            (Real.rpow_nonneg (Finset.sum_nonneg fun a ha ↦
              hv_nn a (Finset.mem_inter.mp (Finset.mem_erase.mp ha).2).2) _)
            (Real.rpow_nonneg hε0 _))
        have hdiag_le : Sdiag ≤ 1 - (3 / 10 : ℝ) * m := by
          rw [hdiag_split]
          have hlead : (u r₀ * v r₀) ^ (3 / 5 : ℝ) ≤ 1 - (3 / 5 : ℝ) * m := by
            rw [Real.mul_rpow (hu_nn r₀ hr₀A) (hv_nn r₀ hs₀B)]
            have h1u : (u r₀) ^ (3 / 5 : ℝ) ≤ 1 - (3 / 5 : ℝ) * ε := by
              simpa [ε] using one_sub_rpow_three_fifths_le (ε := ε) (by linarith [hu_nn r₀ hr₀A])
            have h1v : (v r₀) ^ (3 / 5 : ℝ) ≤ 1 - (3 / 5 : ℝ) * η := by
              simpa [η] using one_sub_rpow_three_fifths_le (ε := η) (by linarith [hv_nn r₀ hs₀B])
            have h1u_le : (u r₀) ^ (3 / 5 : ℝ) ≤ 1 :=
              Real.rpow_le_one (hu_nn r₀ hr₀A) (hu_le_one r₀ hr₀A) (by norm_num)
            have h1v_le : (v r₀) ^ (3 / 5 : ℝ) ≤ 1 :=
              Real.rpow_le_one (hv_nn r₀ hs₀B) (hv_le_one r₀ hs₀B) (by norm_num)
            dsimp only [m]
            rcases le_total ε η with hεη | hηε
            · rw [max_eq_right hεη]
              exact (mul_le_of_le_one_left (Real.rpow_nonneg (hv_nn r₀ hs₀B) _) h1u_le).trans h1v
            · rw [max_eq_left hηε]
              exact (mul_le_of_le_one_right (Real.rpow_nonneg (hu_nn r₀ hr₀A) _) h1v_le).trans h1u
          have htail : ε ^ (3 / 5 : ℝ) * η ^ (3 / 5 : ℝ) ≤ (3 / 10 : ℝ) * m := by
            have hm_ε : ε ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow hε0 (le_max_left _ _) (by norm_num)
            have hm_η : η ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) :=
              Real.rpow_le_rpow hη0 (le_max_right _ _) (by norm_num)
            have hmul : ε ^ (3 / 5 : ℝ) * η ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) * m ^ (3 / 5 : ℝ) :=
              mul_le_mul hm_ε hm_η (Real.rpow_nonneg hη0 _) (Real.rpow_nonneg hm0 _)
            have hm65 : m ^ (3 / 5 : ℝ) * m ^ (3 / 5 : ℝ) = m ^ (1 / 5 : ℝ) * m := by
              rcases hm0.eq_or_lt with h0 | hm_pos
              · rw [← h0]; norm_num
              · calc
                  m ^ (3 / 5 : ℝ) * m ^ (3 / 5 : ℝ)
                      = m ^ ((3 / 5 : ℝ) + (3 / 5 : ℝ)) := (Real.rpow_add hm_pos _ _).symm
                  _ = m ^ ((1 / 5 : ℝ) + (1 : ℝ)) := by norm_num
                  _ = m ^ (1 / 5 : ℝ) * m := by rw [Real.rpow_add hm_pos, Real.rpow_one]
            have hm15 : m ^ (1 / 5 : ℝ) ≤ 3 / 10 := by
              have hm_pow : m ≤ (3 / 10 : ℝ) ^ (5 : ℕ) := hm_lt.le.trans (by norm_num)
              have h := Real.rpow_le_rpow hm0 hm_pow (by norm_num : (0 : ℝ) ≤ 1 / 5)
              have hr : ((3 / 10 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 3 / 10 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              rwa [hr] at h
            calc
              ε ^ (3 / 5 : ℝ) * η ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) * m ^ (3 / 5 : ℝ) := hmul
              _ = m ^ (1 / 5 : ℝ) * m := hm65
              _ ≤ (3 / 10 : ℝ) * m := mul_le_mul_of_nonneg_right hm15 hm0
          linarith [hrest_diag]
        have hoff_split : Soff ≤ 8 * m ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ)) := by
          have hsub : Soff ≤
              (∑ a ∈ A.erase r₀, ∑ b ∈ B, if a = b then 0 else
                (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) +
              (∑ a ∈ A, ∑ b ∈ B.erase r₀, if a = b then 0 else
                (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) := by
            dsimp only [Soff]
            rw [← Finset.add_sum_erase A _ hr₀A]
            have hr₀_term :
                ∑ b ∈ B, (if r₀ = b then 0 else
                  (u r₀ * v b) ^ (3 / 5 : ℝ) *
                    (p : ℝ) ^ (-(7 / 20 : ℝ) * |(r₀ : ℤ) - (b : ℤ)|)) =
                ∑ b ∈ B.erase r₀, (if r₀ = b then 0 else
                  (u r₀ * v b) ^ (3 / 5 : ℝ) *
                    (p : ℝ) ^ (-(7 / 20 : ℝ) * |(r₀ : ℤ) - (b : ℤ)|)) := by
              rw [← Finset.add_sum_erase B _ hs₀B]
              simp
            rw [hr₀_term]
            have hA_le :
                ∑ b ∈ B.erase r₀, (if r₀ = b then 0 else
                  (u r₀ * v b) ^ (3 / 5 : ℝ) *
                    (p : ℝ) ^ (-(7 / 20 : ℝ) * |(r₀ : ℤ) - (b : ℤ)|)) ≤
                ∑ a ∈ A, ∑ b ∈ B.erase r₀, if a = b then 0 else
                  (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) :=
              Finset.single_le_sum (f := fun a ↦ ∑ b ∈ B.erase r₀, if a = b then 0 else
                (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|))
                (fun a ha ↦ Finset.sum_nonneg fun b hb ↦ by
                  by_cases hab : a = b
                  · simp [hab]
                  · simp only [hab, ↓reduceIte]
                    exact mul_nonneg (Real.rpow_nonneg
                      (mul_nonneg (hu_nn a ha) (hv_nn b (Finset.mem_erase.mp hb).2)) _)
                      (Real.rpow_nonneg (Nat.cast_nonneg p) _)) hr₀A
            linarith
          have h1 := sum_offdiag_shift_rpow_le hp2 (A.erase r₀) B
            (fun a ha ↦ hu_nn a (Finset.mem_erase.mp ha).2) hv_nn
          have h2 := sum_offdiag_shift_rpow_le hp2 A (B.erase r₀)
            hu_nn (fun b hb ↦ hv_nn b (Finset.mem_erase.mp hb).2)
          have ht1 := sum_rpow_neg_seven_twentieths_tail_large_le hp
            ((A.erase r₀).sup id + B.sup id)
          have ht2 := sum_rpow_neg_seven_twentieths_tail_large_le hp
            (A.sup id + (B.erase r₀).sup id)
          have h1' :
              (∑ a ∈ A.erase r₀, ∑ b ∈ B, if a = b then 0 else
                (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) ≤
              4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * ε ^ (3 / 5 : ℝ) := by
            rw [hu_rest, hv_sum, Real.one_rpow] at h1
            have h1b := h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ht1 (Real.rpow_nonneg hε0 _)) zero_le_one)
            linarith
          have h2' :
              (∑ a ∈ A, ∑ b ∈ B.erase r₀, if a = b then 0 else
                (u a * v b) ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|)) ≤
              4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * η ^ (3 / 5 : ℝ) := by
            rw [hu_sum, hv_rest, Real.one_rpow, mul_one] at h2
            exact h2.trans (mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg hη0 _))
          have hεm : ε ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow hε0 (le_max_left _ _) (by norm_num)
          have hηm : η ^ (3 / 5 : ℝ) ≤ m ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow hη0 (le_max_right _ _) (by norm_num)
          calc
            Soff ≤ 4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * ε ^ (3 / 5 : ℝ) +
                4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * η ^ (3 / 5 : ℝ) := by linarith
            _ ≤ 4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * m ^ (3 / 5 : ℝ) +
                4 * (p : ℝ) ^ (-(7 / 20 : ℝ)) * m ^ (3 / 5 : ℝ) := by gcongr
            _ = 8 * m ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ)) := by ring
        have hoff_le : Soff ≤ (3 / 10 : ℝ) * m := by
          have hm25 : (p : ℝ) ^ (-(6 / 25 : ℝ)) ≤ m ^ (2 / 5 : ℝ) := by
            have h := Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hm_ge
              (by norm_num : (0 : ℝ) ≤ 2 / 5)
            have hl : ((p : ℝ) ^ (-(3 / 5 : ℝ))) ^ (2 / 5 : ℝ) = (p : ℝ) ^ (-(6 / 25 : ℝ)) := by
              rw [← Real.rpow_mul hp_pos.le]; norm_num
            rwa [hl] at h
          have hp_gap :
              8 * (p : ℝ) ^ (-(7 / 20 : ℝ)) ≤ (3 / 10 : ℝ) * (p : ℝ) ^ (-(6 / 25 : ℝ)) := by
            have h11 : 8 * (p : ℝ) ^ (-(11 / 100 : ℝ)) ≤ 3 / 10 := by
              have h10 : (10 : ℝ) ^ (200 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hp
              have hmono :
                  (p : ℝ) ^ (-(11 / 100 : ℝ)) ≤ ((10 : ℝ) ^ (200 : ℕ)) ^ (-(11 / 100 : ℝ)) :=
                rpow_neg_le_of_le (by positivity) h10 (by norm_num)
              have heq : ((10 : ℝ) ^ (200 : ℕ)) ^ (-(11 / 100 : ℝ)) = (10 : ℝ) ^ (-22 : ℝ) := by
                rw [← Real.rpow_natCast (10 : ℝ) 200, ← Real.rpow_mul (by norm_num)]
                norm_num
              have h10_le : (10 : ℝ) ^ (-22 : ℝ) ≤ 3 / 80 := by
                rw [show (-22 : ℝ) = ((-22 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
                norm_num
              linarith [hmono.trans (heq ▸ h10_le)]
            have hmul : (p : ℝ) ^ (-(7 / 20 : ℝ)) =
                (p : ℝ) ^ (-(11 / 100 : ℝ)) * (p : ℝ) ^ (-(6 / 25 : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; norm_num
            rw [hmul]
            have := mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg hp_pos.le (-(6 / 25 : ℝ)))
            linarith
          have hm_id : m ^ (3 / 5 : ℝ) * m ^ (2 / 5 : ℝ) = m := by
            rcases hm0.eq_or_lt with h0 | hm_pos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hm_pos]; norm_num
          calc
            Soff ≤ 8 * m ^ (3 / 5 : ℝ) * (p : ℝ) ^ (-(7 / 20 : ℝ)) := hoff_split
            _ = m ^ (3 / 5 : ℝ) * (8 * (p : ℝ) ^ (-(7 / 20 : ℝ))) := by ring
            _ ≤ m ^ (3 / 5 : ℝ) * ((3 / 10 : ℝ) * (p : ℝ) ^ (-(6 / 25 : ℝ))) :=
                mul_le_mul_of_nonneg_left hp_gap (Real.rpow_nonneg hm0 _)
            _ ≤ m ^ (3 / 5 : ℝ) * ((3 / 10 : ℝ) * m ^ (2 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hm25 (by norm_num)) (Real.rpow_nonneg hm0 _)
            _ = (3 / 10 : ℝ) * (m ^ (3 / 5 : ℝ) * m ^ (2 / 5 : ℝ)) := by ring
            _ = (3 / 10 : ℝ) * m := by rw [hm_id]
        linarith
      · have hdiag_le : Sdiag ≤ (1 / 1000 : ℝ) ^ (1 / 10 : ℝ) := by
          refine diag_rpow_three_fifths_le_of_mul_le A B (by norm_num) hu_nn hv_nn hu_sum hv_sum ?_
          intro a ha
          have haA := (Finset.mem_inter.mp ha).1
          have haB := (Finset.mem_inter.mp ha).2
          by_cases har : a = r₀
          · subst har
            have hva_le : v a ≤ 1 - v s₀ := by
              have := Finset.add_sum_erase B v hs₀B
              have hle : v a ≤ ∑ b ∈ B.erase s₀, v b :=
                Finset.single_le_sum (fun b hb ↦ hv_nn b (Finset.mem_erase.mp hb).2)
                  (Finset.mem_erase.mpr ⟨hrs, haB⟩)
              linarith [hv_sum]
            exact (mul_le_mul_of_nonneg_right (hu_le_one a haA) (hv_nn a haB)).trans (by linarith)
          · have hua_le : u a ≤ 1 - u r₀ := by
              have := Finset.add_sum_erase A u hr₀A
              have hle : u a ≤ ∑ a' ∈ A.erase r₀, u a' :=
                Finset.single_le_sum (fun a' ha' ↦ hu_nn a' (Finset.mem_erase.mp ha').2)
                  (Finset.mem_erase.mpr ⟨har, haA⟩)
              linarith [hu_sum]
            exact (mul_le_mul_of_nonneg_left (hv_le_one a haB) (hu_nn a haA)).trans (by linarith)
        have h1000 : (1 / 1000 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 / 5 := by
          have hpow : (1 / 1000 : ℝ) ≤ (3 / 5 : ℝ) ^ (10 : ℕ) := by norm_num
          have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
          have hr : ((3 / 5 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 3 / 5 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          rwa [hr] at h
        linarith [hp_7_20_le]
    · push Not at hB
      have hdiag_le : Sdiag ≤ (999 / 1000 : ℝ) ^ (1 / 10 : ℝ) :=
        diag_rpow_three_fifths_le_of_mul_le A B (by norm_num) hu_nn hv_nn hu_sum hv_sum
          fun a ha ↦
            (mul_le_mul (hu_le_one a (Finset.mem_inter.mp ha).1)
              (hB a (Finset.mem_inter.mp ha).2) (hv_nn a (Finset.mem_inter.mp ha).2)
              zero_le_one).trans (by norm_num)
      linarith [hp_7_20_le, h999_le]
  · push Not at hA
    have hdiag_le : Sdiag ≤ (999 / 1000 : ℝ) ^ (1 / 10 : ℝ) :=
      diag_rpow_three_fifths_le_of_mul_le A B (by norm_num) hu_nn hv_nn hu_sum hv_sum
        fun a ha ↦ (mul_le_mul (hA a (Finset.mem_inter.mp ha).1)
          (hv_le_one a (Finset.mem_inter.mp ha).2) (hv_nn a (Finset.mem_inter.mp ha).2)
          (by norm_num)).trans (by norm_num)
    linarith [hp_7_20_le, h999_le]

end SinglePrimeSplits

/-! ### Section 2: Non-Degenerate Witnesses -/

section Witnesses

example : ∑ _i ∈ ({0, 1} : Finset ℕ), ((2 : ℝ) * (3 : ℝ)) ^ (3 / 5 : ℝ) ≤
    (∑ _i ∈ ({0, 1} : Finset ℕ), (2 : ℝ)) ^ (3 / 5 : ℝ) *
      (∑ _i ∈ ({0, 1} : Finset ℕ), (3 : ℝ)) ^ (3 / 5 : ℝ) :=
  sum_rpow_three_fifths_mul_le {0, 1} (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)

example : ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ),
    ((1 : ℝ) * (1 : ℝ)) ^ (3 / 5 : ℝ) *
      ((10 ^ 200 : ℕ) : ℝ) ^ (-(7 / 20 : ℝ) * |(a : ℤ) - (b : ℤ)|) ≤
    (∑ _a ∈ ({0, 1} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ) *
      (∑ _b ∈ ({0, 1} : Finset ℕ), (1 : ℝ)) ^ (3 / 5 : ℝ) := by
  refine single_prime_split_spread_bound le_rfl {0, 1} {0, 1}
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) (by norm_num) (by norm_num) fun r₀ ⟨h1, _⟩ ↦ ?_
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (if r₀ ∈ ({0, 1} : Finset ℕ) then (1 : ℝ) else 0) /
      (∑ _a ∈ ({0, 1} : Finset ℕ), (1 : ℝ)) := by
    by_cases hr : r₀ ∈ ({0, 1} : Finset ℕ) <;> simp [hr] <;> norm_num
  have hp32 : (32 : ℝ) ≤ ((10 ^ 200 : ℕ) : ℝ) := by norm_num
  have hle : ((10 ^ 200 : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) ≤ (32 : ℝ) ^ (-(3 / 5 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hp32 (by norm_num))
  have h32 : (32 : ℝ) ^ (-(3 / 5 : ℝ)) = 1 / 8 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (1 / 2 : ℝ) ≤ 1 / 8 := hhalf.trans (lt_of_lt_of_le h1 (hle.trans_eq h32)).le
  norm_num at hlt

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
