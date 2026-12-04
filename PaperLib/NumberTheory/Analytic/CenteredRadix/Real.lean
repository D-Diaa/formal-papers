/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.CenteredRadix.Int
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Real Centered Base-b Digits, Truncation, and Analytic Weight Equivalence

This module develops real centered base-$b$ expansions for $\alpha \in \mathbb{R}$ ($b \ge 3$):
the analytic digit weight $\tilde{w}_n(\alpha) = \sum_{i < n} \|\alpha b^i\|^2$, the shift
$c_b = \lfloor (b - 1) / 2 \rfloor / (b - 1)$, centered digits `Real.centeredDigit`, finite
truncation $\psi_n(\alpha)$ (`Real.centeredTrunc`), the real digit weight $w_n(\alpha)$
(`Real.centeredDigitWeight`), the equivalence between $w_n$ and $\tilde{w}_n$ (including the
sharpness counterexample $b = 3, n = 1, \alpha = 1/9$ showing that $\tilde{w}_n(\alpha) \le
w_n(\alpha)$ fails without a vanishing-tail hypothesis, together with the vanishing-tail lower
bound), and the $49$-element almost-homomorphism defect set for $\psi_n$. All definitions and
theorems in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Real.analyticDigitWeight`: analytic base-$b$ digit weight
  $\tilde{w}_n(\alpha) = \sum_{i < n} \|\alpha b^i\|^2$.
- `Real.centeredShift`: centered-expansion shift $c_b = \lfloor (b - 1) / 2 \rfloor / (b - 1)$.
- `Real.centeredDigit`: $j$-th centered base-$b$ digit $d_j(\alpha) \in (-b/2, b/2]$ after the
  radix point.
- `Real.centeredTrunc`: finite $n$-digit integer truncation
  $\psi_n(\alpha) = \sum_{j < n} d_j(\alpha) b^{n - 1 - j}$.
- `Real.centeredDigitWeight`: number $w_n(\alpha)$ of nonzero digits among the first $n$
  centered base-$b$ digits of $\alpha$.
- `Real.centeredTruncAlmostHomSet`: finite set of at most $49$ integers capturing the
  almost-homomorphism defect of `Real.centeredTrunc b n`.

## Main results

- `Real.analyticDigitWeight_sum_le`, `Real.analyticDigitWeight_mul_pow_le`: Cauchy--Schwarz
  subadditivity and multisection upper bound for `Real.analyticDigitWeight`.
- `Real.one_third_le_centeredShift`, `Real.centeredShift_le_half`,
  `Real.two_mul_centeredDigit_gt_neg`, `Real.two_mul_centeredDigit_le`,
  `Real.fract_add_centeredShift_eq`: bounds on $c_b$ and $d_j(\alpha)$, and exact finite radix
  expansion of `Int.fract (α + Real.centeredShift b)`.
- `Real.int_centeredDigitWeight_centeredTrunc`, `Real.abs_centeredTrunc_le_sub_one`,
  `Real.distInt_sub_centeredTrunc_div_le`: identification $d_b(\psi_n(\alpha)) = w_n(\alpha)$,
  sharp truncation magnitude bound, and Diophantine proximity
  $\|\alpha - \psi_n(\alpha)/b^n\| \le \frac{3}{4} b^{-n}$.
- `Real.centeredDigitWeight_le_mul_analyticDigitWeight`,
  `Real.not_analyticDigitWeight_le_centeredDigitWeight`,
  `Real.analyticDigitWeight_le_centeredDigitWeight_of_tail_zero`: upper comparison
  $w_n(\alpha) \le 16 b^2 \tilde{w}_n(\alpha)$, counterexample $b = 3, n = 1, \alpha = 1/9$, and
  vanishing-tail lower bound $\tilde{w}_n(\alpha) \le w_n(\alpha)$.
- `Real.card_centeredTruncAlmostHomSet_le`, `Real.centeredTrunc_quad_mem_almostHomSet`:
  cardinality bound $|\Lambda_{b,n}| \le 49$ and almost-homomorphism defect membership for
  `Real.centeredTrunc b n`.

## References

- J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127--218,
  `doi:10.1007/s00222-019-00865-6`.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics 1651, Springer, Berlin, 1997, `doi:10.1007/bfb0093404`.
-/

public section

namespace Real

/-! ### Analytic digit weight $\tilde{w}_n(\alpha)$ -/

/-- Analytic digit weight $\tilde{w}_n(\alpha) = \sum_{i < n} \|\alpha b^i\|^2$. -/
@[expose] noncomputable def analyticDigitWeight (b n : ℕ) (α : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (distInt (α * (b : ℝ) ^ i)) ^ 2

/-- Definitional equality for `Real.analyticDigitWeight`. -/
theorem analyticDigitWeight_def (b n : ℕ) (α : ℝ) :
    analyticDigitWeight b n α = ∑ i ∈ Finset.range n, (distInt (α * (b : ℝ) ^ i)) ^ 2 := rfl

/-- The zero-length analytic digit weight vanishes. -/
@[simp, grind =] theorem analyticDigitWeight_zero (b : ℕ) (α : ℝ) :
    analyticDigitWeight b 0 α = 0 := by simp [analyticDigitWeight]

/-- Nonnegativity of `Real.analyticDigitWeight b n α`. -/
theorem analyticDigitWeight_nonneg (b n : ℕ) (α : ℝ) : 0 ≤ analyticDigitWeight b n α :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Negation invariance of `Real.analyticDigitWeight`. -/
@[simp, grind =] theorem analyticDigitWeight_neg (b n : ℕ) (α : ℝ) :
    analyticDigitWeight b n (-α) = analyticDigitWeight b n α := by
  simp [analyticDigitWeight, neg_mul]

/-- Integer-addition invariance of `Real.analyticDigitWeight`. -/
@[simp, grind =] theorem analyticDigitWeight_add_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    analyticDigitWeight b n (α + m) = analyticDigitWeight b n α :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [show (α + m) * (b : ℝ) ^ i = α * (b : ℝ) ^ i + ((m * (b : ℤ) ^ i : ℤ) : ℝ) by
      push_cast; ring, distInt_add_intCast]

/-- Integer-subtraction invariance of `Real.analyticDigitWeight`. -/
@[simp, grind =] theorem analyticDigitWeight_sub_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    analyticDigitWeight b n (α - m) = analyticDigitWeight b n α := by
  simpa [sub_eq_add_neg] using analyticDigitWeight_add_intCast b n α (-m)

private theorem distInt_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    distInt (∑ j ∈ s, f j) ≤ ∑ j ∈ s, distInt (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (distInt_add_le _ _).trans (add_le_add le_rfl ih)

/-- Subadditivity of `Real.analyticDigitWeight` over finite sums via Cauchy--Schwarz. -/
theorem analyticDigitWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b n : ℕ) :
    analyticDigitWeight b n (∑ j ∈ s, f j) ≤
      (s.card : ℝ) * ∑ j ∈ s, analyticDigitWeight b n (f j) := by
  simp only [analyticDigitWeight_def]
  calc ∑ i ∈ Finset.range n, (distInt ((∑ j ∈ s, f j) * (b : ℝ) ^ i)) ^ 2
      ≤ ∑ i ∈ Finset.range n, (s.card : ℝ) * ∑ j ∈ s, (distInt (f j * (b : ℝ) ^ i)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Finset.sum_mul]
          exact (pow_le_pow_left₀ (distInt_nonneg _) (distInt_sum_le s _) 2).trans
            sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ) * ∑ j ∈ s, ∑ i ∈ Finset.range n, (distInt (f j * (b : ℝ) ^ i)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

private theorem distInt_mul_pow_le (β : ℝ) (b j : ℕ) :
    distInt (β * (b : ℝ) ^ j) ≤ (b : ℝ) ^ j * distInt β := by
  obtain ⟨m, hm⟩ := exists_int_distInt_eq β
  calc distInt (β * (b : ℝ) ^ j)
      ≤ |β * (b : ℝ) ^ j - ((m * (b : ℤ) ^ j : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |β - m| * (b : ℝ) ^ j := by
        rw [show β * (b : ℝ) ^ j - ((m * (b : ℤ) ^ j : ℤ) : ℝ) = (β - m) * (b : ℝ) ^ j by
          push_cast; ring, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    _ = (b : ℝ) ^ j * distInt β := by rw [← hm, mul_comm]

/-- Multisection upper bound on `Real.analyticDigitWeight` along multiples of `k`. -/
theorem analyticDigitWeight_mul_pow_le {b n k : ℕ} (hb : 2 ≤ b) (hkn : k ∣ n) (α : ℝ) :
    analyticDigitWeight b n α ≤
      (b : ℝ) ^ (2 * k) *
        ∑ i ∈ Finset.range (n / k), (distInt (α * (b : ℝ) ^ (i * k))) ^ 2 := by
  have hsplit : analyticDigitWeight b n α =
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (n / k),
        (distInt (α * (b : ℝ) ^ (i * k + j))) ^ 2 := by
    rw [analyticDigitWeight_def]
    nth_rw 1 [← Nat.div_mul_cancel hkn]
    induction (n / k) with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_range_succ _ _).symm
  have hgeom : ∑ j ∈ Finset.range k, ((b : ℝ) ^ 2) ^ j ≤ (b : ℝ) ^ (2 * k) := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hpos : (0 : ℝ) < (b : ℝ) ^ 2 - 1 := by nlinarith
    have h3 : (3 : ℝ) ≤ (b : ℝ) ^ 2 - 1 := by nlinarith
    have hk_pos : 0 ≤ ((b : ℝ) ^ 2) ^ k := by positivity
    have hle : ∑ j ∈ Finset.range k, ((b : ℝ) ^ 2) ^ j ≤ ((b : ℝ) ^ 2) ^ k := by
      refine le_of_mul_le_mul_right ?_ hpos
      rw [geom_sum_mul ((b : ℝ) ^ 2) k]
      nlinarith
    exact hle.trans_eq (by rw [← pow_mul])
  calc analyticDigitWeight b n α
      = ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (n / k),
          (distInt (α * (b : ℝ) ^ (i * k + j))) ^ 2 := hsplit
    _ ≤ ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (n / k),
          (b : ℝ) ^ (2 * j) * (distInt (α * (b : ℝ) ^ (i * k))) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
          rw [pow_add, ← mul_assoc]
          have h2 := pow_le_pow_left₀ (distInt_nonneg _)
            (distInt_mul_pow_le (α * (b : ℝ) ^ (i * k)) b j) 2
          rwa [mul_pow, ← pow_mul, mul_comm j 2] at h2
    _ = (∑ j ∈ Finset.range k, ((b : ℝ) ^ 2) ^ j) *
          ∑ i ∈ Finset.range (n / k), (distInt (α * (b : ℝ) ^ (i * k))) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← pow_mul, mul_comm 2 j]
    _ ≤ (b : ℝ) ^ (2 * k) * ∑ i ∈ Finset.range (n / k), (distInt (α * (b : ℝ) ^ (i * k))) ^ 2 :=
        mul_le_mul_of_nonneg_right hgeom (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### Real centered base-$b$ digits, finite truncation, and weight comparison -/

/-- Centered-expansion shift $c_b = \lfloor (b - 1) / 2 \rfloor / (b - 1)$. -/
@[expose] noncomputable def centeredShift (b : ℕ) : ℝ :=
  (((b - 1) / 2 : ℕ) : ℝ) / ((b : ℝ) - 1)

/-- Definitional equality for `Real.centeredShift`. -/
theorem centeredShift_def (b : ℕ) :
    centeredShift b = (((b - 1) / 2 : ℕ) : ℝ) / ((b : ℝ) - 1) := rfl

/-- Lower bound `1 / 3 ≤ Real.centeredShift b` for `3 ≤ b`. -/
theorem one_third_le_centeredShift {b : ℕ} (hb : 3 ≤ b) : 1 / 3 ≤ centeredShift b := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [centeredShift_def, le_div_iff₀ (by linarith)]
  have hcast : ((b - 1 : ℕ) : ℝ) ≤ 3 * (((b - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : b - 1 ≤ 3 * ((b - 1) / 2))
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
  linarith

/-- Upper bound `Real.centeredShift b ≤ 1 / 2` for `2 ≤ b`. -/
theorem centeredShift_le_half {b : ℕ} (hb : 2 ≤ b) : centeredShift b ≤ 1 / 2 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  rw [centeredShift_def, div_le_iff₀ (by linarith)]
  have hcast : 2 * (((b - 1) / 2 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * ((b - 1) / 2) ≤ b - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hcast
  linarith

private theorem centeredShift_eq_sum_add {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    centeredShift b = (((b - 1) / 2 : ℕ) : ℝ) *
      (∑ j ∈ Finset.range n, (b : ℝ) ^ (-(j + 1 : ℤ))) + centeredShift b / (b : ℝ) ^ n := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hmul : centeredShift b * ((b : ℝ) - 1) = (((b - 1) / 2 : ℕ) : ℝ) := by
    rw [centeredShift_def, div_mul_cancel₀ _ (by linarith)]
  let f : ℕ → ℝ := fun j ↦ centeredShift b * (b : ℝ) ^ (-(j : ℤ))
  have hstep : ∀ j : ℕ, (((b - 1) / 2 : ℕ) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
      f j - f (j + 1) := fun j ↦ by
    have h1 : (b : ℝ) ^ (-(j : ℤ)) = (b : ℝ) * (b : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [show (-(j : ℤ)) = 1 + -((j + 1 : ℕ) : ℤ) by omega, zpow_add₀ hb0, zpow_one]
    simp only [f, Nat.cast_add, Nat.cast_one] at h1 ⊢
    rw [← hmul, h1]
    ring
  rw [Finset.mul_sum]
  simp_rw [hstep, Finset.sum_range_sub' f n]
  simp [f, zpow_neg, zpow_natCast, div_eq_mul_inv]

private theorem pow_mul_centeredShift_eq_intCast_add {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    ∃ m : ℤ, (b : ℝ) ^ j * centeredShift b = m + centeredShift b := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  refine ⟨(((b - 1) / 2 : ℕ) : ℤ) * ∑ i ∈ Finset.range j, (b : ℤ) ^ (j - 1 - i), ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_sum]
  conv_lhs => rw [centeredShift_eq_sum_add hb j, mul_add]
  rw [mul_left_comm, Finset.mul_sum, mul_div_cancel₀ _ (by positivity)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Int.cast_pow, Int.cast_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hb0,
    show (j : ℤ) + -(i + 1 : ℤ) = ((j - 1 - i : ℕ) : ℤ) by omega, zpow_natCast]

private theorem fract_sub_centeredShift_bounds {b : ℕ} (hb : 3 ≤ b) (z : ℝ) :
    -(1 / 2 : ℝ) ≤ Int.fract z - centeredShift b ∧ Int.fract z - centeredShift b < 2 / 3 :=
  ⟨by linarith [Int.fract_nonneg z, centeredShift_le_half (by omega : 2 ≤ b)],
   by linarith [Int.fract_lt_one z, one_third_le_centeredShift hb]⟩

/-- The `j`-th centered base-`b` digit of `α : ℝ` after the radix point. -/
@[expose] noncomputable def centeredDigit (b : ℕ) (α : ℝ) (j : ℕ) : ℤ :=
  (⌊(b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b)⌋ % (b : ℤ)) - (((b - 1) / 2 : ℕ) : ℤ)

/-- Definitional equality for `Real.centeredDigit`. -/
theorem centeredDigit_def (b : ℕ) (α : ℝ) (j : ℕ) :
    centeredDigit b α j =
      (⌊(b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b)⌋ % (b : ℤ)) -
        (((b - 1) / 2 : ℕ) : ℤ) := rfl

/-- Integer-addition invariance of `Real.centeredDigit`. -/
@[simp, grind =] theorem centeredDigit_add_intCast (b : ℕ) (α : ℝ) (m : ℤ) (j : ℕ) :
    centeredDigit b (α + m) j = centeredDigit b α j := by
  simp only [centeredDigit_def, add_right_comm α (m : ℝ) (centeredShift b), Int.fract_add_intCast]

/-- Integer-subtraction invariance of `Real.centeredDigit`. -/
@[simp, grind =] theorem centeredDigit_sub_intCast (b : ℕ) (α : ℝ) (m : ℤ) (j : ℕ) :
    centeredDigit b (α - m) j = centeredDigit b α j := by
  simpa [sub_eq_add_neg] using centeredDigit_add_intCast b α (-m) j

/-- Strict lower bound `-(b : ℤ) < 2 * Real.centeredDigit b α j` for `1 ≤ b`. -/
theorem two_mul_centeredDigit_gt_neg {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (j : ℕ) :
    -(b : ℤ) < 2 * centeredDigit b α j := by
  rw [centeredDigit_def]
  have := Int.emod_nonneg ⌊(b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b)⌋
    (by omega : (b : ℤ) ≠ 0)
  omega

/-- Upper bound `2 * Real.centeredDigit b α j ≤ (b : ℤ)` for `1 ≤ b`. -/
theorem two_mul_centeredDigit_le {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (j : ℕ) :
    2 * centeredDigit b α j ≤ (b : ℤ) := by
  rw [centeredDigit_def]
  have := Int.emod_lt_of_pos ⌊(b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b)⌋
    (by omega : (0 : ℤ) < b)
  omega

private theorem abs_centeredDigit_le {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (j : ℕ) :
    |(centeredDigit b α j : ℝ)| ≤ (b : ℝ) / 2 := by
  have : -(b : ℝ) < 2 * (centeredDigit b α j : ℝ) := by
    exact_mod_cast two_mul_centeredDigit_gt_neg hb α j
  have : 2 * (centeredDigit b α j : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast two_mul_centeredDigit_le hb α j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem fract_step {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (n : ℕ) :
    Int.fract ((b : ℝ) ^ n * x) / (b : ℝ) ^ n =
      ((⌊(b : ℝ) ^ (n + 1) * x⌋ % (b : ℤ) : ℤ) : ℝ) * (b : ℝ) ^ (-(n + 1 : ℤ)) +
      Int.fract ((b : ℝ) ^ (n + 1) * x) / (b : ℝ) ^ (n + 1) := by
  have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set y := (b : ℝ) ^ n * x
  have hy : (b : ℝ) ^ n * x = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
  have hy1 : (b : ℝ) ^ (n + 1) * x = ((b : ℤ) * ⌊y⌋ : ℤ) + (b : ℝ) * Int.fract y := by
    rw [pow_succ', mul_assoc, hy]
    push_cast
    ring
  have hfr : Int.fract ((b : ℝ) ^ (n + 1) * x) = Int.fract ((b : ℝ) * Int.fract y) := by
    rw [hy1, Int.fract_intCast_add]
  have hmod : ⌊(b : ℝ) ^ (n + 1) * x⌋ % (b : ℤ) = ⌊(b : ℝ) * Int.fract y⌋ := by
    rw [hy1, Int.floor_intCast_add, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (Int.floor_nonneg.mpr (mul_nonneg hbp.le (Int.fract_nonneg y)))
      (Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one y) hbp))
  have hne : (b : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [hfr, hmod, show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
    div_eq_mul_inv]
  calc Int.fract y / (b : ℝ) ^ n = (b : ℝ) * Int.fract y / (b : ℝ) ^ (n + 1) := by
          rw [pow_succ']
          field_simp [hne, hbp.ne']
    _ = ((⌊(b : ℝ) * Int.fract y⌋ : ℝ) + Int.fract ((b : ℝ) * Int.fract y)) /
          (b : ℝ) ^ (n + 1) := by rw [Int.floor_add_fract]
    _ = _ := by rw [add_div, div_eq_mul_inv]

/-- Exact finite radix expansion of `Int.fract (α + Real.centeredShift b)` to `n` digits. -/
theorem fract_add_centeredShift_eq {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (n : ℕ) :
    Int.fract (α + centeredShift b) =
      (∑ j ∈ Finset.range n,
        ((centeredDigit b α j : ℝ) + (((b - 1) / 2 : ℕ) : ℝ)) * (b : ℝ) ^ (-(j + 1 : ℤ))) +
      Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) / (b : ℝ) ^ n := by
  induction n with
  | zero => simp [Int.fract_fract]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hdigR : (centeredDigit b α n : ℝ) + (((b - 1) / 2 : ℕ) : ℝ) =
        ((⌊(b : ℝ) ^ (n + 1) * Int.fract (α + centeredShift b)⌋ % (b : ℤ) : ℤ) : ℝ) := by
      rw [centeredDigit_def, Int.cast_sub, Int.cast_natCast, sub_add_cancel]
    rw [hdigR, ← fract_step hb (Int.fract (α + centeredShift b)) n]
    exact ih

/-- Finite `n`-digit integer truncation $\psi_n(\alpha) = \sum_{j < n} d_j b^{n - 1 - j}$. -/
@[expose] noncomputable def centeredTrunc (b n : ℕ) (α : ℝ) : ℤ :=
  ∑ j ∈ Finset.range n, centeredDigit b α j * (b : ℤ) ^ (n - 1 - j)

/-- Definitional equality for `Real.centeredTrunc`. -/
theorem centeredTrunc_def (b n : ℕ) (α : ℝ) :
    centeredTrunc b n α = ∑ j ∈ Finset.range n, centeredDigit b α j * (b : ℤ) ^ (n - 1 - j) :=
  rfl

/-- Zero-length finite truncation vanishes. -/
@[simp, grind =] theorem centeredTrunc_zero_len (b : ℕ) (α : ℝ) :
    centeredTrunc b 0 α = 0 := by simp [centeredTrunc]

/-- Integer-addition invariance of `Real.centeredTrunc`. -/
@[simp, grind =] theorem centeredTrunc_add_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    centeredTrunc b n (α + m) = centeredTrunc b n α := by simp [centeredTrunc]

/-- Integer-subtraction invariance of `Real.centeredTrunc`. -/
@[simp, grind =] theorem centeredTrunc_sub_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    centeredTrunc b n (α - m) = centeredTrunc b n α := by simp [centeredTrunc]

/-- Number of nonzero digits $w_n(\alpha)$ among the first `n` centered base-`b` digits of
`α : ℝ`. -/
@[expose] noncomputable def centeredDigitWeight (b n : ℕ) (α : ℝ) : ℕ :=
  ((Finset.range n).filter fun j ↦ centeredDigit b α j ≠ 0).card

/-- Definitional equality for `Real.centeredDigitWeight`. -/
theorem centeredDigitWeight_def (b n : ℕ) (α : ℝ) :
    centeredDigitWeight b n α = ((Finset.range n).filter fun j ↦ centeredDigit b α j ≠ 0).card :=
  rfl

/-- Zero-length real digit weight vanishes. -/
@[simp, grind =] theorem centeredDigitWeight_zero_len (b : ℕ) (α : ℝ) :
    centeredDigitWeight b 0 α = 0 := by simp [centeredDigitWeight]

/-- Integer-addition invariance of `Real.centeredDigitWeight`. -/
@[simp, grind =] theorem centeredDigitWeight_add_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    centeredDigitWeight b n (α + m) = centeredDigitWeight b n α := by simp [centeredDigitWeight]

/-- Integer-subtraction invariance of `Real.centeredDigitWeight`. -/
@[simp, grind =] theorem centeredDigitWeight_sub_intCast (b n : ℕ) (α : ℝ) (m : ℤ) :
    centeredDigitWeight b n (α - m) = centeredDigitWeight b n α := by simp [centeredDigitWeight]

/-- Trivial upper bound `Real.centeredDigitWeight b n α ≤ n`. -/
theorem centeredDigitWeight_le (b n : ℕ) (α : ℝ) : centeredDigitWeight b n α ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

/-- The integer digit weight of $\psi_n(\alpha)$ equals $w_n(\alpha)$. -/
theorem int_centeredDigitWeight_centeredTrunc {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (α : ℝ) :
    Int.centeredDigitWeight b (centeredTrunc b n α) = centeredDigitWeight b n α := by
  let d : Fin n → ℤ := fun k ↦ centeredDigit b α (n - 1 - k.val)
  have hd : ∀ k : Fin n, -(b : ℤ) < 2 * d k ∧ 2 * d k ≤ (b : ℤ) := fun k ↦
    ⟨two_mul_centeredDigit_gt_neg (by omega) α _, two_mul_centeredDigit_le (by omega) α _⟩
  have htrunc : centeredTrunc b n α = ∑ k : Fin n, d k * (b : ℤ) ^ k.val := by
    rw [centeredTrunc_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_equiv Fin.revPerm (by simp) fun j _ ↦ ?_
    simp only [d, Fin.revPerm_apply, Fin.val_rev]
    congr 2 <;> omega
  rw [htrunc, Int.centeredDigitWeight_sum_fin hb hd, centeredDigitWeight_def]
  have h1 : (Finset.univ.filter fun k : Fin n ↦ d k ≠ 0).card =
      (Finset.univ.filter fun j : Fin n ↦ centeredDigit b α j.val ≠ 0).card :=
    Finset.card_bij (fun k _ ↦ Fin.rev k) (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, d, Fin.val_rev] at hk ⊢
      rwa [show n - 1 - k.val = n - (k.val + 1) by omega] at hk)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) fun j hj ↦ ⟨Fin.rev j, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, d, Fin.val_rev] at hj ⊢
        rwa [show n - 1 - (n - (j.val + 1)) = j.val by omega], Fin.rev_rev j⟩
  rw [h1, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i ↦ if centeredDigit b α i ≠ 0 then 1 else 0) n]

/-- Sharp bound `|(centeredTrunc b n α : ℝ)| ≤ (3 / 4) * (b ^ n - 1)` for `3 ≤ b`. -/
theorem abs_centeredTrunc_le_sub_one {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (α : ℝ) :
    |(centeredTrunc b n α : ℝ)| ≤ (3 / 4 : ℝ) * ((b : ℝ) ^ n - 1) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hsum : ∑ j ∈ Finset.range n, (b : ℝ) ^ (n - 1 - j) = ∑ k ∈ Finset.range n, (b : ℝ) ^ k :=
    by simpa using Finset.sum_range_reflect (fun k ↦ (b : ℝ) ^ k) n
  have hgeom : (∑ k ∈ Finset.range n, (b : ℝ) ^ k) = ((b : ℝ) ^ n - 1) / ((b : ℝ) - 1) :=
    eq_div_of_mul_eq (by linarith) (geom_sum_mul (b : ℝ) n)
  calc |(centeredTrunc b n α : ℝ)|
      = |∑ j ∈ Finset.range n, (centeredDigit b α j : ℝ) * (b : ℝ) ^ (n - 1 - j)| := by
          rw [centeredTrunc_def]
          push_cast
          rfl
    _ ≤ ∑ j ∈ Finset.range n, ((b : ℝ) / 2) * (b : ℝ) ^ (n - 1 - j) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
            exact mul_le_mul_of_nonneg_right (abs_centeredDigit_le (by omega) α j)
              (pow_nonneg (Nat.cast_nonneg b) _))
    _ = ((b : ℝ) / 2 / ((b : ℝ) - 1)) * ((b : ℝ) ^ n - 1) := by
          rw [← Finset.mul_sum, hsum, hgeom]
          ring
    _ ≤ (3 / 4 : ℝ) * ((b : ℝ) ^ n - 1) :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith)
            (sub_nonneg.mpr (one_le_pow₀ (by linarith)))

/-- Bound `|(centeredTrunc b n α : ℝ)| ≤ (3 / 4) * b ^ n` for `3 ≤ b`. -/
theorem abs_centeredTrunc_le {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (α : ℝ) :
    |(centeredTrunc b n α : ℝ)| ≤ (3 / 4 : ℝ) * (b : ℝ) ^ n :=
  (abs_centeredTrunc_le_sub_one hb n α).trans (by linarith)

private theorem centeredTrunc_div_pow_eq {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (α : ℝ) :
    (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n =
      ∑ j ∈ Finset.range n, (centeredDigit b α j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  rw [centeredTrunc_def]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hb0]
  congr 2
  omega

private theorem sub_centeredTrunc_div_pow_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (α : ℝ) :
    α - (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n = (⌊α + centeredShift b⌋ : ℝ) +
      (Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) - centeredShift b) /
        (b : ℝ) ^ n := by
  have h1 := fract_add_centeredShift_eq (by omega : 1 ≤ b) α n
  have hsum_eq : ∑ j ∈ Finset.range n,
        ((centeredDigit b α j : ℝ) + (((b - 1) / 2 : ℕ) : ℝ)) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
      (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n +
        (((b - 1) / 2 : ℕ) : ℝ) * ∑ j ∈ Finset.range n, (b : ℝ) ^ (-(j + 1 : ℤ)) := by
    rw [centeredTrunc_div_pow_eq (by omega) n α]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq] at h1
  have h2 := centeredShift_eq_sum_add hb n
  have hfl := (Int.floor_add_fract (α + centeredShift b)).symm
  rw [sub_div]
  linarith

/-- Diophantine proximity of `Real.centeredTrunc b n α / b ^ n` to `α` modulo `1`. -/
theorem distInt_sub_centeredTrunc_div_le {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (α : ℝ) :
    distInt (α - (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n) ≤ (3 / 4 : ℝ) / (b : ℝ) ^ n := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by linarith) n
  have hdiff : α - (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n - (⌊α + centeredShift b⌋ : ℝ) =
      (Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) - centeredShift b) /
        (b : ℝ) ^ n := by
    linarith [sub_centeredTrunc_div_pow_eq (by omega : 2 ≤ b) n α]
  obtain ⟨hr_lo, hr_hi⟩ :=
    fract_sub_centeredShift_bounds hb ((b : ℝ) ^ n * Int.fract (α + centeredShift b))
  have habs : |Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) - centeredShift b| ≤
      3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc distInt (α - (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n)
      ≤ |α - (centeredTrunc b n α : ℝ) / (b : ℝ) ^ n - (⌊α + centeredShift b⌋ : ℝ)| :=
          distInt_le_abs_sub_int _ _
    _ = |Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) - centeredShift b| /
          (b : ℝ) ^ n := by rw [hdiff, abs_div, abs_of_pos hbn_pos]
    _ ≤ (3 / 4 : ℝ) / (b : ℝ) ^ n := div_le_div_of_nonneg_right habs hbn_pos.le

private theorem distInt_mul_pow_eq_digit_add_rem {b : ℕ} (hb : 2 ≤ b) (α : ℝ) (j : ℕ) :
    distInt (α * (b : ℝ) ^ j) =
      distInt (((centeredDigit b α j : ℝ) +
        (Int.fract ((b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b)) - centeredShift b)) /
          (b : ℝ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  set x := Int.fract (α + centeredShift b)
  set y := (b : ℝ) ^ j * x
  -- Step 1: Express `{y}` in terms of the j-th centered digit and the (j + 1)-st remainder.
  have hstep : Int.fract y = ((centeredDigit b α j : ℝ) + (((b - 1) / 2 : ℕ) : ℝ) +
        Int.fract ((b : ℝ) ^ (j + 1) * x)) / (b : ℝ) := by
    have hs := congr_arg ((b : ℝ) ^ j * ·) (fract_step (by omega : 1 ≤ b) x j)
    have hd : ((⌊(b : ℝ) ^ (j + 1) * x⌋ % (b : ℤ) : ℤ) : ℝ) =
        (centeredDigit b α j : ℝ) + (((b - 1) / 2 : ℕ) : ℝ) := by
      rw [centeredDigit_def, Int.cast_sub, Int.cast_natCast, sub_add_cancel]
    have hz : (b : ℝ) ^ j * (b : ℝ) ^ (-(j + 1 : ℤ)) = 1 / (b : ℝ) := by
      rw [← zpow_natCast, ← zpow_add₀ hb0, show (j : ℤ) + -(j + 1 : ℤ) = -1 by omega,
        zpow_neg_one, one_div]
    rw [hd, mul_div_cancel₀ _ (by positivity), mul_add, mul_left_comm, hz] at hs
    rw [hs]
    field_simp
    rw [pow_succ']
    ring
  -- Step 2: Separate an integer part from `α * b ^ j` to match `{y} - c_b`.
  obtain ⟨m₁, hm₁⟩ := pow_mul_centeredShift_eq_intCast_add hb j
  have hcs : centeredShift b = ((((b - 1) / 2 : ℕ) : ℝ) + centeredShift b) / (b : ℝ) := by
    have h1 := centeredShift_eq_sum_add hb 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      zpow_neg_one, pow_one] at h1
    field_simp at h1 ⊢
    linarith
  set m : ℤ := ⌊y⌋ + ⌊α + centeredShift b⌋ * (b : ℤ) ^ j - m₁
  have hm : α * (b : ℝ) ^ j =
      ((centeredDigit b α j : ℝ) + (Int.fract ((b : ℝ) ^ (j + 1) * x) - centeredShift b)) /
        (b : ℝ) + m := by
    have hx_eq : α + centeredShift b = (⌊α + centeredShift b⌋ : ℝ) + x :=
      (Int.floor_add_fract _).symm
    have hy_eq : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    have hmul : (b : ℝ) ^ j * (α + centeredShift b) =
        (b : ℝ) ^ j * (⌊α + centeredShift b⌋ : ℝ) + y := by conv_lhs => rw [hx_eq, mul_add]
    have hm_cast : (m : ℝ) = (⌊y⌋ : ℝ) + (⌊α + centeredShift b⌋ : ℝ) * (b : ℝ) ^ j - m₁ := by
      simp only [m]
      push_cast
      rfl
    have h1 : α * (b : ℝ) ^ j - m = Int.fract y - centeredShift b := by linarith
    rw [sub_eq_iff_eq_add.mp h1, hstep]
    conv_lhs => rw [hcs]
    ring
  rw [hm, distInt_add_intCast]

private theorem distInt_digit_add_rem_ge {b : ℕ} (hb : 3 ≤ b) {d : ℤ} (hd0 : d ≠ 0)
    (hd_lo : -(b : ℤ) < 2 * d) (hd_hi : 2 * d ≤ (b : ℤ)) {r : ℝ}
    (hr_lo : -(1 / 2 : ℝ) ≤ r) (hr_hi : r < 2 / 3) :
    1 / (4 * (b : ℝ)) ≤ distInt (((d : ℝ) + r) / (b : ℝ)) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hd_loR : -(b : ℝ) + 1 ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : -(b : ℤ) + 1 ≤ 2 * d)
  have hd_hiR : 2 * (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast hd_hi
  have h4b_pos : (0 : ℝ) < 1 / (4 * (b : ℝ)) := by positivity
  have h4b : 1 / (4 * (b : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  set u : ℝ := ((d : ℝ) + r) / (b : ℝ)
  obtain ⟨k, hk⟩ := exists_int_distInt_eq u
  rw [hk]
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have hd1 : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hu_hi : u < -(1 / (4 * (b : ℝ))) := by
      rw [show u = ((d : ℝ) + r) / (b : ℝ) from rfl, div_lt_iff₀ (by positivity),
        show -(1 / (4 * (b : ℝ))) * (b : ℝ) = -(1 / 4) by field_simp]
      linarith
    have hu_lo : -(1 / 2 : ℝ) ≤ u := by
      rw [show u = ((d : ℝ) + r) / (b : ℝ) from rfl, le_div_iff₀ (by positivity)]
      linarith
    rcases le_or_gt 0 k with hk0 | hk1
    · have hk_nonneg : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      have hneg_uk : u - (k : ℝ) < 0 := by linarith
      rw [abs_of_neg hneg_uk]
      linarith
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk1
      have hnonneg_uk : 0 ≤ u - (k : ℝ) := by linarith
      rw [abs_of_nonneg hnonneg_uk]
      linarith
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hpos
    have hu_lo : 1 / (4 * (b : ℝ)) ≤ u := by
      rw [show u = ((d : ℝ) + r) / (b : ℝ) from rfl, le_div_iff₀ (by positivity),
        show 1 / (4 * (b : ℝ)) * (b : ℝ) = 1 / 4 by field_simp]
      linarith
    have hu_hi : u < 3 / 4 := by
      rw [show u = ((d : ℝ) + r) / (b : ℝ) from rfl, div_lt_iff₀ (by positivity)]
      nlinarith
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk_le : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have hnonneg_uk : 0 ≤ u - (k : ℝ) := by linarith
      rw [abs_of_nonneg hnonneg_uk]
      linarith
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hneg_uk : u - (k : ℝ) < 0 := by linarith
      rw [abs_of_neg hneg_uk]
      linarith

private theorem distInt_mul_pow_ge_of_centeredDigit_ne_zero {b : ℕ} (hb : 3 ≤ b) (α : ℝ)
    (j : ℕ) (hj : centeredDigit b α j ≠ 0) : 1 / (4 * (b : ℝ)) ≤ distInt (α * (b : ℝ) ^ j) := by
  rw [distInt_mul_pow_eq_digit_add_rem (by omega : 2 ≤ b) α j]
  obtain ⟨hr_lo, hr_hi⟩ :=
    fract_sub_centeredShift_bounds hb ((b : ℝ) ^ (j + 1) * Int.fract (α + centeredShift b))
  exact distInt_digit_add_rem_ge hb hj (two_mul_centeredDigit_gt_neg (by omega) α j)
    (two_mul_centeredDigit_le (by omega) α j) hr_lo hr_hi

/-- Upper bound comparing centered digit weight $w_n(\alpha)$ with the analytic weight
$\tilde{w}_n(\alpha)$: $w_n(\alpha) \le 16 b^2 \tilde{w}_n(\alpha)$ for $b \ge 3$. -/
theorem centeredDigitWeight_le_mul_analyticDigitWeight {b : ℕ} (hb : 3 ≤ b) (n : ℕ) (α : ℝ) :
    (centeredDigitWeight b n α : ℝ) ≤ 16 * (b : ℝ) ^ 2 * analyticDigitWeight b n α := by
  let S := (Finset.range n).filter fun j ↦ centeredDigit b α j ≠ 0
  have hsum : (S.card : ℝ) * (1 / (16 * (b : ℝ) ^ 2)) ≤ analyticDigitWeight b n α := by
    calc (S.card : ℝ) * (1 / (16 * (b : ℝ) ^ 2))
        = ∑ _j ∈ S, (1 / (16 * (b : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (distInt (α * (b : ℝ) ^ j)) ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          have h1 := distInt_mul_pow_ge_of_centeredDigit_ne_zero hb α j (Finset.mem_filter.mp hj).2
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          linarith [show (1 / (4 * (b : ℝ))) ^ 2 = 1 / (16 * (b : ℝ) ^ 2) by ring]
      _ ≤ analyticDigitWeight b n α :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [centeredDigitWeight_def]
  calc (S.card : ℝ) = 16 * (b : ℝ) ^ 2 * ((S.card : ℝ) * (1 / (16 * (b : ℝ) ^ 2))) := by field_simp
    _ ≤ 16 * (b : ℝ) ^ 2 * analyticDigitWeight b n α :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Counterexample showing that the unconditional lower bound $\tilde{w}_n(\alpha) \le w_n(\alpha)$
fails without a vanishing-tail hypothesis: at $b = 3$, $n = 1$, $\alpha = 1/9$, $w_1(1/9) = 0$
while $\tilde{w}_1(1/9) > 0$. -/
theorem not_analyticDigitWeight_le_centeredDigitWeight :
    centeredDigitWeight 3 1 (1 / 9 : ℝ) = 0 ∧ 0 < analyticDigitWeight 3 1 (1 / 9 : ℝ) := by
  constructor
  · have hfr : Int.fract ((1 / 9 : ℝ) + centeredShift 3) = 11 / 18 := by
      rw [show (1 / 9 : ℝ) + centeredShift 3 = 11 / 18 by norm_num [centeredShift_def]]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    have hfl : ⌊(3 : ℝ) ^ (0 + 1) * (11 / 18 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num)
    have hdig : centeredDigit 3 (1 / 9 : ℝ) 0 = 0 := by rw [centeredDigit_def, hfr]; norm_num [hfl]
    simp only [centeredDigitWeight_def, Finset.range_one, Finset.filter_singleton, one_div]
    rw [show centeredDigit 3 (9⁻¹ : ℝ) 0 = 0 by simpa only [one_div] using hdig]
    simp
  · rw [analyticDigitWeight_def, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    have hr : round (1 / 9 : ℝ) = 0 := round_eq_zero_iff.mpr (by norm_num)
    rw [distInt_def, hr]
    norm_num

private theorem sum_inv_pow_le {r : ℝ} (hr : 1 < r) (m : ℕ) :
    ∑ s ∈ Finset.range m, (r⁻¹) ^ s ≤ r / (r - 1) := by
  have h1inv : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have hle : (1 - r⁻¹) * ∑ s ∈ Finset.range m, (r⁻¹) ^ s ≤ 1 := by
    linarith [mul_geom_sum r⁻¹ m, pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ r)) m]
  exact ((le_div_iff₀' h1inv).mpr hle).trans_eq (by field_simp)

private theorem fract_pow_eq_centeredShift_of_tail_zero {b : ℕ} (hb : 3 ≤ b) {n : ℕ} {α : ℝ}
    (htail : ∀ j ≥ n, centeredDigit b α j = 0) :
    Int.fract ((b : ℝ) ^ n * Int.fract (α + centeredShift b)) = centeredShift b := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  set x := Int.fract (α + centeredShift b)
  -- Step 1: Bound `|{b^n x} - c_b| ≤ b^(-m)` for every `m : ℕ` using vanishing tail digits.
  have hbound : ∀ m : ℕ, |Int.fract ((b : ℝ) ^ n * x) - centeredShift b| ≤ 1 / (b : ℝ) ^ m := by
    intro m
    have hcomb := (fract_add_centeredShift_eq (by omega : 1 ≤ b) α n).symm.trans
      (fract_add_centeredShift_eq (by omega : 1 ≤ b) α (n + m))
    rw [Finset.sum_range_add] at hcomb
    have htail_sum : ∑ k ∈ Finset.range m, ((centeredDigit b α (n + k) : ℝ) +
          (((b - 1) / 2 : ℕ) : ℝ)) * (b : ℝ) ^ (-((n + k : ℕ) + 1 : ℤ)) =
        (centeredShift b - centeredShift b / (b : ℝ) ^ m) / (b : ℝ) ^ n := by
      have hcs := centeredShift_eq_sum_add (by omega : 2 ≤ b) m
      rw [Finset.mul_sum] at hcs
      rw [show (∑ k ∈ Finset.range m, ((centeredDigit b α (n + k) : ℝ) +
          (((b - 1) / 2 : ℕ) : ℝ)) * (b : ℝ) ^ (-((n + k : ℕ) + 1 : ℤ))) =
          (∑ k ∈ Finset.range m, (((b - 1) / 2 : ℕ) : ℝ) * (b : ℝ) ^ (-(k + 1 : ℤ))) /
            (b : ℝ) ^ n by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [htail (n + k) (Nat.le_add_right n k), Int.cast_zero, zero_add,
          show (-((n + k : ℕ) + 1 : ℤ)) = -(k + 1 : ℤ) - (n : ℕ) by omega,
          zpow_sub₀ hb0, zpow_natCast]
        ring]
      congr 1
      linarith
    have hn0 : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0
    have hmul := congr_arg ((b : ℝ) ^ n * ·)
      (show Int.fract ((b : ℝ) ^ n * x) / (b : ℝ) ^ n =
        (centeredShift b - centeredShift b / (b : ℝ) ^ m) / (b : ℝ) ^ n +
        Int.fract ((b : ℝ) ^ (n + m) * x) / (b : ℝ) ^ (n + m) by linarith)
    rw [mul_div_cancel₀ _ hn0, mul_add, mul_div_cancel₀ _ hn0,
      show (b : ℝ) ^ n * (Int.fract ((b : ℝ) ^ (n + m) * x) / (b : ℝ) ^ (n + m)) =
        Int.fract ((b : ℝ) ^ (n + m) * x) / (b : ℝ) ^ m by rw [pow_add]; field_simp] at hmul
    have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
    rw [show Int.fract ((b : ℝ) ^ n * x) - centeredShift b =
        (Int.fract ((b : ℝ) ^ (n + m) * x) - centeredShift b) / (b : ℝ) ^ m by
        rw [sub_div]; linarith, abs_div, abs_of_pos hbm_pos]
    obtain ⟨hr_lo, hr_hi⟩ := fract_sub_centeredShift_bounds hb ((b : ℝ) ^ (n + m) * x)
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hbm_pos.le
  -- Step 2: Deduce `{b^n x} = c_b` by Archimedean unboundedness of `b^m`.
  by_contra hne
  have hpos : 0 < |Int.fract ((b : ℝ) ^ n * x) - centeredShift b| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (1 / |Int.fract ((b : ℝ) ^ n * x) - centeredShift b| : ℝ) (by linarith : (1 : ℝ) < b)
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (by linarith) m
  have : 1 / (b : ℝ) ^ m < |Int.fract ((b : ℝ) ^ n * x) - centeredShift b| := by
    rw [div_lt_iff₀ hbm_pos]
    rw [div_lt_iff₀ hpos] at hm
    linarith
  linarith [hbound m]

private theorem mul_pow_eq_int_add_tail_of_expansion {b n : ℕ} (hb : 2 ≤ b) {α : ℝ}
    (hM : α = (⌊α + centeredShift b⌋ : ℝ) +
      ∑ j ∈ Finset.range n, (centeredDigit b α j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)))
    {i : ℕ} (hi : i < n) :
    ∃ Mᵢ : ℤ, α * (b : ℝ) ^ i = (Mᵢ : ℝ) +
      ∑ j ∈ Finset.range (n - i),
        (centeredDigit b α (i + j) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  refine ⟨⌊α + centeredShift b⌋ * (b : ℤ) ^ i +
      ∑ j ∈ Finset.range i, centeredDigit b α j * (b : ℤ) ^ (i - 1 - j), ?_⟩
  conv_lhs => rw [hM, add_mul, show n = i + (n - i) by omega, Finset.sum_range_add, add_mul]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hb0,
        show (-(j + 1 : ℤ) + (i : ℤ)) = ((i - 1 - j : ℕ) : ℤ) by omega] :
      ∀ j ∈ Finset.range i, (centeredDigit b α j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) *
        (b : ℝ) ^ i = (centeredDigit b α j : ℝ) * (b : ℝ) ^ (i - 1 - j)),
    Finset.sum_congr rfl (fun j _ ↦ by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hb0,
        show (-((i : ℤ) + (j : ℤ) + 1) + (i : ℤ)) = -(j + 1 : ℤ) by omega] :
      ∀ j ∈ Finset.range (n - i), (centeredDigit b α (i + j) : ℝ) *
        (b : ℝ) ^ (-((i : ℤ) + (j : ℤ) + 1)) * (b : ℝ) ^ i =
        (centeredDigit b α (i + j) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)))]
  ring

private theorem distInt_mul_pow_le_of_zero_window {b n : ℕ} (hb : 3 ≤ b) {α : ℝ}
    {Mᵢ : ℤ} {i m : ℕ} (hm : m ≤ n - i)
    (hα_split : α * (b : ℝ) ^ i = (Mᵢ : ℝ) +
      ∑ j ∈ Finset.range (n - i), (centeredDigit b α (i + j) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)))
    (hzero : ∀ j < m, centeredDigit b α (i + j) = 0) :
    distInt (α * (b : ℝ) ^ i) ≤ ((b : ℝ) / (2 * ((b : ℝ) - 1))) * (b : ℝ) ^ (-(m : ℤ)) := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hrem : ∑ j ∈ Finset.range (n - i),
        (centeredDigit b α (i + j) : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
      ∑ s ∈ Finset.range (n - i - m),
        (centeredDigit b α (i + (m + s)) : ℝ) * (b : ℝ) ^ (-((m + s : ℕ) + 1 : ℤ)) := by
    conv_lhs => rw [show n - i = m + (n - i - m) by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun j hj ↦ by simp [hzero j (Finset.mem_range.mp hj)]), zero_add]
  calc distInt (α * (b : ℝ) ^ i)
      = distInt (∑ s ∈ Finset.range (n - i - m),
          (centeredDigit b α (i + (m + s)) : ℝ) * (b : ℝ) ^ (-((m + s : ℕ) + 1 : ℤ))) := by
          rw [hα_split, add_comm, distInt_add_intCast, hrem]
    _ ≤ |∑ s ∈ Finset.range (n - i - m),
          (centeredDigit b α (i + (m + s)) : ℝ) * (b : ℝ) ^ (-((m + s : ℕ) + 1 : ℤ))| := by
          simpa using distInt_le_abs_sub_int _ 0
    _ ≤ ∑ s ∈ Finset.range (n - i - m),
          ((b : ℝ) / 2) * (b : ℝ) ^ (-(m + 1 : ℤ)) * ((b : ℝ)⁻¹) ^ s :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg (zpow_nonneg (Nat.cast_nonneg b) _ :
              0 ≤ (b : ℝ) ^ (-((m + s : ℕ) + 1 : ℤ))),
              show (-((m + s : ℕ) + 1 : ℤ)) = -(m + 1 : ℤ) - (s : ℕ) by omega,
              zpow_sub₀ hb0, zpow_natCast, div_eq_mul_inv, inv_pow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_centeredDigit_le (by omega) α _) (by positivity))
              (by positivity))
    _ ≤ ((b : ℝ) / 2) * (b : ℝ) ^ (-(m + 1 : ℤ)) * ((b : ℝ) / ((b : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_pow_le (by linarith) _) (by positivity)
    _ = ((b : ℝ) / (2 * ((b : ℝ) - 1))) * (b : ℝ) ^ (-(m : ℤ)) := by
          rw [show (-(m : ℤ)) = -(m + 1 : ℤ) + 1 by omega, zpow_add₀ hb0, zpow_one]
          field_simp

private theorem sum_centered_tail_sq_fiber_le_one {b : ℕ} (hb : 3 ≤ b) (j₀ : ℕ) :
    ∑ i ∈ Finset.range (j₀ + 1),
      ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ))) ≤ 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← Finset.mul_sum]
  have hsum_t : ∑ i ∈ Finset.range (j₀ + 1), (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ))) =
      ∑ t ∈ Finset.range (j₀ + 1), (((b : ℝ) ^ 2)⁻¹) ^ t := by
    rw [← Finset.sum_range_reflect (fun t ↦ (((b : ℝ) ^ 2)⁻¹) ^ t) (j₀ + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show j₀ + 1 - 1 - i = j₀ - i by omega,
      show -(2 * ((j₀ - i : ℕ) : ℤ)) = -((2 * (j₀ - i) : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
  have hden : 0 < 4 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) ^ 2 - 1) := by
    have : 0 < (b : ℝ) - 1 := by linarith
    have : 0 < (b : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  calc ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 *
        ∑ i ∈ Finset.range (j₀ + 1), (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ)))
      ≤ ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 * ((b : ℝ) ^ 2 / ((b : ℝ) ^ 2 - 1)) := by
          rw [hsum_t]
          exact mul_le_mul_of_nonneg_left (sum_inv_pow_le (by nlinarith) _) (by positivity)
    _ = (b : ℝ) ^ 4 / (4 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) ^ 2 - 1)) := by field_simp; ring
    _ ≤ 1 := (div_le_one hden).mpr (by nlinarith [sq_nonneg ((b : ℝ) - 3)])

/-- Vanishing-tail comparison between analytic and centered digit weights: if the centered
base-`b` digits of `α` vanish from index `n` onward, then $\tilde{w}_n(\alpha) \le w_n(\alpha)$. -/
theorem analyticDigitWeight_le_centeredDigitWeight_of_tail_zero {b : ℕ} (hb : 3 ≤ b) {n : ℕ}
    {α : ℝ} (htail : ∀ j ≥ n, centeredDigit b α j = 0) :
    analyticDigitWeight b n α ≤ (centeredDigitWeight b n α : ℝ) := by
  -- Step 1: Deduce the exact finite base-`b` expansion of `α` from the vanishing tail.
  have hfr := fract_pow_eq_centeredShift_of_tail_zero hb htail
  have hM : α = (⌊α + centeredShift b⌋ : ℝ) +
      ∑ j ∈ Finset.range n, (centeredDigit b α j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
    have hsub := sub_centeredTrunc_div_pow_eq (by omega : 2 ≤ b) n α
    rw [hfr, sub_self, zero_div, add_zero, centeredTrunc_div_pow_eq (by omega) n α] at hsub
    linarith
  -- Step 2: Bound each term `‖α b^i‖^2` by the gap to the next nonzero digit `j₀ ≥ i`.
  let I : Finset ℕ := (Finset.range n).filter fun j ↦ centeredDigit b α j ≠ 0
  have hterm : ∀ i ∈ Finset.range n, (distInt (α * (b : ℝ) ^ i)) ^ 2 ≤
      if h : (I.filter (i ≤ ·)).Nonempty then
        ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 *
          (b : ℝ) ^ (-(2 * ((I.filter (i ≤ ·)).min' h - i : ℕ) : ℤ))
      else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨Mᵢ, hα_split⟩ := mul_pow_eq_int_add_tail_of_expansion (by omega : 2 ≤ b) hM hi
    split_ifs with hne
    · set j₀ := (I.filter (i ≤ ·)).min' hne
      have hj₀_lt : j₀ < n := Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).1
      have h0 : ∀ j < j₀ - i, centeredDigit b α (i + j) = 0 := fun j hj ↦ by
        by_contra hne0
        have hle : j₀ ≤ i + j := Finset.min'_le _ (i + j) (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩, Nat.le_add_right i j⟩)
        omega
      have hsq := pow_le_pow_left₀ (distInt_nonneg _)
        (distInt_mul_pow_le_of_zero_window hb (by omega) hα_split h0) 2
      have hpow2 : ((b : ℝ) ^ (-((j₀ - i : ℕ) : ℤ))) ^ 2 =
          (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul]
        ring_nf
      rwa [mul_pow, hpow2] at hsq
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      have h0 : ∀ j < n - i, centeredDigit b α (i + j) = 0 := fun j hj ↦ by
        by_contra hne0
        have hmem : i + j ∈ I.filter (i ≤ ·) := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne0⟩, by omega⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      have hd0 : distInt (α * (b : ℝ) ^ i) = 0 := by
        rw [hα_split, Finset.sum_eq_zero (fun j hj ↦ by simp [h0 j (Finset.mem_range.mp hj)]),
          add_zero, distInt_intCast]
      simp [hd0]
  -- Step 3: Group indices `i < n` by `j₀ = min(I ∩ [i, n))` and bound each fiber sum by `1`.
  let f : ℕ → ℕ := fun i ↦ if h : (I.filter (i ≤ ·)).Nonempty then (I.filter (i ≤ ·)).min' h else n
  have hmaps : Set.MapsTo f ↑((Finset.range n).filter fun i ↦ (I.filter (i ≤ ·)).Nonempty) ↑I := by
    intro i hi
    have hne := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    simpa [f, hne] using (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  calc analyticDigitWeight b n α
      ≤ ∑ i ∈ (Finset.range n).filter (fun i ↦ (I.filter (i ≤ ·)).Nonempty),
          ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (-(2 * ((f i - i : ℕ) : ℤ))) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp [f, h]
    _ = ∑ j₀ ∈ I, ∑ i ∈ ((Finset.range n).filter (fun i ↦ (I.filter (i ≤ ·)).Nonempty)).filter
            (fun i ↦ f i = j₀),
          ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ))) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          exact Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ j₀ ∈ I, ∑ i ∈ Finset.range (j₀ + 1),
          ((b : ℝ) / (2 * ((b : ℝ) - 1))) ^ 2 * (b : ℝ) ^ (-(2 * ((j₀ - i : ℕ) : ℤ))) :=
          Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hi
            have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hi.1.2)).2
            exact Finset.mem_range.mpr (by simp only [f, hi.1.2, ↓reduceDIte] at hi; omega))
            (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ _j₀ ∈ I, (1 : ℝ) :=
          Finset.sum_le_sum fun j₀ _ ↦ sum_centered_tail_sq_fiber_le_one hb j₀
    _ = (centeredDigitWeight b n α : ℝ) := by simp [I, centeredDigitWeight_def]

/-- Finite set of `≤ 49` integers `lam * b ^ n + lam'` (`|lam|, |lam'| ≤ 3`) capturing the
almost-homomorphism defect of `Real.centeredTrunc b n`. -/
@[expose] def centeredTruncAlmostHomSet (b n : ℕ) : Finset ℤ :=
  (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).image fun p ↦ p.1 * (b : ℤ) ^ n + p.2

/-- Definitional equality for `Real.centeredTruncAlmostHomSet`. -/
theorem centeredTruncAlmostHomSet_def (b n : ℕ) :
    centeredTruncAlmostHomSet b n =
      (Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3).image fun p ↦ p.1 * (b : ℤ) ^ n + p.2 :=
  rfl

/-- Membership characterization for `Real.centeredTruncAlmostHomSet`. -/
@[simp, grind =] theorem mem_centeredTruncAlmostHomSet_iff {b n : ℕ} {x : ℤ} :
    x ∈ centeredTruncAlmostHomSet b n ↔
      ∃ lam ∈ Finset.Icc (-3 : ℤ) 3, ∃ lam' ∈ Finset.Icc (-3 : ℤ) 3,
        x = lam * (b : ℤ) ^ n + lam' := by
  simp only [centeredTruncAlmostHomSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, c, ⟨ha, hc⟩, h⟩ ↦ ⟨a, ha, c, hc, h.symm⟩,
    fun ⟨a, ha, c, hc, h⟩ ↦ ⟨a, c, ⟨ha, hc⟩, h.symm⟩⟩

/-- `Real.centeredTruncAlmostHomSet b n` has cardinality at most `49`. -/
theorem card_centeredTruncAlmostHomSet_le (b n : ℕ) :
    (centeredTruncAlmostHomSet b n).card ≤ 49 := by
  rw [centeredTruncAlmostHomSet_def]
  exact Finset.card_image_le.trans (by rw [Finset.card_product]; decide)

/-- Almost-homomorphism property of `Real.centeredTrunc b n`: if `α₁ + α₂ = α₃ + α₄`, then
`centeredTrunc b n α₁ + centeredTrunc b n α₂ - centeredTrunc b n α₃ - centeredTrunc b n α₄`
lies in `centeredTruncAlmostHomSet b n` (at most `49` values). -/
theorem centeredTrunc_quad_mem_almostHomSet {b : ℕ} (hb : 3 ≤ b) (n : ℕ) {α₁ α₂ α₃ α₄ : ℝ}
    (hsum : α₁ + α₂ = α₃ + α₄) :
    centeredTrunc b n α₁ + centeredTrunc b n α₂ -
        centeredTrunc b n α₃ - centeredTrunc b n α₄ ∈
      centeredTruncAlmostHomSet b n := by
  rw [mem_centeredTruncAlmostHomSet_iff]
  set x : ℤ := centeredTrunc b n α₁ + centeredTrunc b n α₂ -
      centeredTrunc b n α₃ - centeredTrunc b n α₄
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (by linarith) n
  -- Step 1: Bound `‖x / b^n‖ ≤ 3 / b^n` using `α₁ + α₂ = α₃ + α₄` and `‖αᵢ - ψ_n(αᵢ)/b^n‖`.
  have hdist : distInt ((x : ℝ) / (b : ℝ) ^ n) ≤ 3 / (b : ℝ) ^ n := by
    have hx_eq : (x : ℝ) / (b : ℝ) ^ n = -(α₁ - (centeredTrunc b n α₁ : ℝ) / (b : ℝ) ^ n) +
          -(α₂ - (centeredTrunc b n α₂ : ℝ) / (b : ℝ) ^ n) +
          ((α₃ - (centeredTrunc b n α₃ : ℝ) / (b : ℝ) ^ n) +
            (α₄ - (centeredTrunc b n α₄ : ℝ) / (b : ℝ) ^ n)) := by
      have hx : (x : ℝ) = (centeredTrunc b n α₁ : ℝ) + (centeredTrunc b n α₂ : ℝ) -
          (centeredTrunc b n α₃ : ℝ) - (centeredTrunc b n α₄ : ℝ) := by simp [x]
      rw [show (x : ℝ) / (b : ℝ) ^ n = (x : ℝ) / (b : ℝ) ^ n - (α₁ + α₂ - α₃ - α₄) by
        rw [show α₁ + α₂ - α₃ - α₄ = 0 by linarith, sub_zero], hx]
      ring
    rw [hx_eq]
    calc distInt _
        ≤ distInt (-(α₁ - (centeredTrunc b n α₁ : ℝ) / (b : ℝ) ^ n)) +
            distInt (-(α₂ - (centeredTrunc b n α₂ : ℝ) / (b : ℝ) ^ n)) +
            (distInt (α₃ - (centeredTrunc b n α₃ : ℝ) / (b : ℝ) ^ n) +
              distInt (α₄ - (centeredTrunc b n α₄ : ℝ) / (b : ℝ) ^ n)) :=
          (distInt_add_le _ _).trans (add_le_add (distInt_add_le _ _) (distInt_add_le _ _))
      _ ≤ ((3 / 4 : ℝ) / (b : ℝ) ^ n + (3 / 4 : ℝ) / (b : ℝ) ^ n) +
            ((3 / 4 : ℝ) / (b : ℝ) ^ n + (3 / 4 : ℝ) / (b : ℝ) ^ n) := by
          rw [distInt_neg, distInt_neg]
          exact add_le_add
            (add_le_add (distInt_sub_centeredTrunc_div_le hb n α₁)
              (distInt_sub_centeredTrunc_div_le hb n α₂))
            (add_le_add (distInt_sub_centeredTrunc_div_le hb n α₃)
              (distInt_sub_centeredTrunc_div_le hb n α₄))
      _ = 3 / (b : ℝ) ^ n := by ring
  -- Step 2: Choose the nearest integer `lam` to `x / b^n` so `|x - lam * b^n| ≤ 3`.
  obtain ⟨lam, hlam⟩ := exists_int_distInt_eq ((x : ℝ) / (b : ℝ) ^ n)
  set lam' : ℤ := x - lam * (b : ℤ) ^ n
  have hlam'_abs : |(lam' : ℝ)| ≤ 3 := by
    calc |(lam' : ℝ)| = |(b : ℝ) ^ n * ((x : ℝ) / (b : ℝ) ^ n - (lam : ℝ))| := by
          congr 1; simp only [lam']; push_cast; field_simp
      _ = (b : ℝ) ^ n * distInt ((x : ℝ) / (b : ℝ) ^ n) := by
          rw [abs_mul, abs_of_pos hbn_pos, hlam]
      _ ≤ (b : ℝ) ^ n * (3 / (b : ℝ) ^ n) := mul_le_mul_of_nonneg_left hdist hbn_pos.le
      _ = 3 := by field_simp
  -- Step 3: Bound `|lam| ≤ 3` using `|x| ≤ 3(b^n - 1)` from `abs_centeredTrunc_le_sub_one`.
  have hx_abs : |(x : ℝ)| ≤ 3 * ((b : ℝ) ^ n - 1) := by
    have htri : |(x : ℝ)| ≤ |(centeredTrunc b n α₁ : ℝ)| + |(centeredTrunc b n α₂ : ℝ)| +
        (|(centeredTrunc b n α₃ : ℝ)| + |(centeredTrunc b n α₄ : ℝ)|) := by
      simp only [x]
      push_cast
      have h1 := abs_add_le (centeredTrunc b n α₁ : ℝ) (centeredTrunc b n α₂ : ℝ)
      have h2 : |-(centeredTrunc b n α₃ : ℝ) + -(centeredTrunc b n α₄ : ℝ)| ≤
          |(centeredTrunc b n α₃ : ℝ)| + |(centeredTrunc b n α₄ : ℝ)| := by
        simpa [abs_neg] using
          abs_add_le (-(centeredTrunc b n α₃ : ℝ)) (-(centeredTrunc b n α₄ : ℝ))
      simpa [sub_eq_add_neg, add_assoc] using (abs_add_le _ _).trans (add_le_add h1 h2)
    linarith [abs_centeredTrunc_le_sub_one hb n α₁, abs_centeredTrunc_le_sub_one hb n α₂,
      abs_centeredTrunc_le_sub_one hb n α₃, abs_centeredTrunc_le_sub_one hb n α₄]
  have hlam_abs : |(lam : ℝ)| ≤ 3 := le_of_mul_le_mul_right (by
    calc |(lam : ℝ)| * (b : ℝ) ^ n = |(x : ℝ) - (lam' : ℝ)| := by
          rw [← abs_of_pos hbn_pos, ← abs_mul]; congr 1; simp only [lam']; push_cast; ring
      _ ≤ |(x : ℝ)| + |(lam' : ℝ)| := abs_sub _ _
      _ ≤ 3 * (b : ℝ) ^ n := by linarith) hbn_pos
  exact ⟨lam, Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hlam_abs)),
    lam', Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hlam'_abs)), by simp [lam']⟩

end Real
