module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Odd Chebyshev Polynomial Coefficient Bounds and Odd-Multiplicity Tuple Support

This module develops two complementary quantitative tools used in polynomial-approximation and
multilinear-expansion estimates:

1. Exact parity and linear-term formulas, $\ell^1$-coefficient exponential bounds, and weighted
   odd-coefficient series bounds for odd-degree Chebyshev polynomials of the first kind
   `T ℝ (2 * l + 1)`, built on `Polynomial.Chebyshev.T_eq_sum_chebyshevPowerCoeff`.
2. The odd-multiplicity support `Finset.oddMultFinset σ` of a finite tuple `σ : α → β`, its parity
   invariance and involution-cancellation identity, and combinatorial upper bounds on tuples with
   empty or singleton odd-multiplicity support.

## Main declarations

* Odd Chebyshev coefficient bounds:
  `Polynomial.Chebyshev.coeff_T_two_mul_add_one_two_mul`,
  `Polynomial.Chebyshev.coeff_T_two_mul_add_one_two_mul_add_one`,
  `Polynomial.Chebyshev.coeff_T_two_mul_add_one_one`,
  `Polynomial.Chebyshev.sum_abs_coeff_T_le_exp`,
  `Polynomial.Chebyshev.sum_abs_coeff_T_two_mul_add_one_le_exp`,
  `Polynomial.Chebyshev.sum_abs_coeff_T_odd_mul_le`,
  `Polynomial.Chebyshev.coeff_T_three`.
* Odd-multiplicity support of finite tuples: `Finset.oddMultFinset`,
  `Finset.oddMultFinset_def`, `Finset.mem_oddMultFinset`,
  `Finset.oddMultFinset_subset_image`, `Finset.card_oddMultFinset_le`,
  `Finset.card_oddMultFinset_mod_two`, `Finset.odd_card_oddMultFinset_iff`,
  `Finset.odd_card_oddMultFinset`, `Finset.prod_comp_eq_prod_oddMultFinset`,
  `Finset.sum_comp_eq_sum_oddMultFinset`,
  `Finset.card_filter_oddMultFinset_empty_fin_le`,
  `Finset.card_filter_card_oddMultFinset_fin_le`,
  `Finset.oddMultFinset_fin3_fin2_witness`, `Finset.oddMultFinset_fin3_id_card`.
-/

@[expose] public section

/-! ### Section 1: Odd Chebyshev Polynomial Coefficient and Evaluation Bounds -/

namespace Polynomial.Chebyshev

open scoped Polynomial

/-- Every even-degree monomial coefficient of an odd-index real Chebyshev polynomial
`T ℝ (2 * l + 1)` vanishes. -/
theorem coeff_T_two_mul_add_one_two_mul (l k : ℕ) :
    (T ℝ (2 * l + 1)).coeff (2 * k) = 0 := by
  have hT := T_eq_sum_chebyshevPowerCoeff (d := 2 * l + 1) (by omega)
  push_cast at hT
  rw [hT, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_lt : i < l + 1 := by
    have := Finset.mem_range.mp hi
    omega
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp [show 2 * k ≠ 2 * l + 1 - 2 * i by omega]

/-- For `k ≤ l`, the coefficient of `X ^ (2 * k + 1)` in `T ℝ (2 * l + 1)` equals
`chebyshevPowerCoeff (2 * l + 1) (l - k)`. -/
theorem coeff_T_two_mul_add_one_two_mul_add_one {l k : ℕ} (hkl : k ≤ l) :
    (T ℝ (2 * l + 1)).coeff (2 * k + 1) = chebyshevPowerCoeff (2 * l + 1) (l - k) := by
  have hT := T_eq_sum_chebyshevPowerCoeff (d := 2 * l + 1) (by omega)
  push_cast at hT
  rw [hT, ← Polynomial.lcoeff_apply, map_sum]
  have hmem : l - k ∈ Finset.range ((2 * l + 1) / 2 + 1) := by
    rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (l - k)]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show 2 * l + 1 - 2 * (l - k) = 2 * k + 1 by omega]
  · intro i hi hne
    have hi_lt : i < l + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show 2 * k + 1 ≠ 2 * l + 1 - 2 * i by omega]
  · intro hnot
    exact absurd hmem hnot

/-- The linear coefficient of `T ℝ (2 * l + 1)` equals `(-1) ^ l * (2 * l + 1)`. -/
theorem coeff_T_two_mul_add_one_one (l : ℕ) :
    (T ℝ (2 * l + 1)).coeff 1 = (-1 : ℝ) ^ l * (2 * l + 1 : ℝ) := by
  have h := coeff_T_two_mul_add_one_two_mul_add_one (l := l) (k := 0) (Nat.zero_le l)
  rw [mul_zero, zero_add, Nat.sub_zero, chebyshevPowerCoeff_def] at h
  rw [h, show 2 * l + 1 - l - 1 = l by omega, show 2 * l + 1 - 2 * l = 1 by omega]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
  push_cast
  field_simp [hfac]

/-- The sum of the absolute values of the monomial coefficients of `T ℝ n` is at most
`Real.exp n`. -/
theorem sum_abs_coeff_T_le_exp (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), |(T ℝ n).coeff i| ≤ Real.exp (n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [T_one, Polynomial.coeff_X_zero, abs_zero, Polynomial.coeff_X_one, abs_one, zero_add,
      Nat.cast_one]
    linarith [Real.exp_one_gt_d9]
  | more k ih1 ih2 =>
    have hrec : T ℝ (k + 2 : ℕ) = 2 * Polynomial.X * T ℝ (k + 1 : ℕ) - T ℝ (k : ℕ) := by
      have h := T_add_two ℝ (k : ℕ)
      norm_cast at h ⊢
    have hterm : ∀ i : ℕ,
        |(T ℝ (k + 2 : ℕ)).coeff i| ≤
          2 * |(Polynomial.X * T ℝ (k + 1 : ℕ)).coeff i| + |(T ℝ (k : ℕ)).coeff i| := fun i ↦ by
      rw [hrec, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_ofNat_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum_le :
        (∑ i ∈ Finset.range (k + 3), |(T ℝ (k + 2 : ℕ)).coeff i|) ≤
          2 * (∑ i ∈ Finset.range (k + 3), |(Polynomial.X * T ℝ (k + 1 : ℕ)).coeff i|) +
            ∑ i ∈ Finset.range (k + 3), |(T ℝ (k : ℕ)).coeff i| := by
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift :
        ∑ i ∈ Finset.range (k + 3), |(Polynomial.X * T ℝ (k + 1 : ℕ)).coeff i| =
          ∑ i ∈ Finset.range (k + 2), |(T ℝ (k + 1 : ℕ)).coeff i| := by
      rw [Finset.sum_range_succ']
      simp [Polynomial.coeff_X_mul]
    have htrunc :
        ∑ i ∈ Finset.range (k + 3), |(T ℝ (k : ℕ)).coeff i| =
          ∑ i ∈ Finset.range (k + 1), |(T ℝ (k : ℕ)).coeff i| := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (T ℝ (k : ℕ)).coeff (k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_T]; simp)
      have h2 : (T ℝ (k : ℕ)).coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_T]; simp)
      simp [h1, h2]
    have hexp_step : 2 * Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by
      nlinarith [Real.exp_one_gt_d9]
    have hexp_k : 0 ≤ Real.exp (k : ℝ) := (Real.exp_pos _).le
    calc ∑ i ∈ Finset.range (k + 2 + 1), |(T ℝ (k + 2 : ℕ)).coeff i|
        ≤ 2 * Real.exp ((k + 1 : ℕ) : ℝ) + Real.exp (k : ℝ) := by
          linarith [hsum_le, hshift, htrunc, ih1, ih2]
      _ = (2 * Real.exp 1 + 1) * Real.exp (k : ℝ) := by
          push_cast; rw [Real.exp_add]; ring
      _ ≤ (Real.exp 1 * Real.exp 1) * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_step hexp_k
      _ = Real.exp ((k + 2 : ℕ) : ℝ) := by
          push_cast; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The sum of the absolute values of the monomial coefficients of `T ℝ (2 * l + 1)` is at most
`Real.exp (2 * l + 1)`. -/
theorem sum_abs_coeff_T_two_mul_add_one_le_exp (l : ℕ) :
    ∑ i ∈ Finset.range (2 * l + 2), |(T ℝ (2 * l + 1)).coeff i| ≤ Real.exp (2 * l + 1 : ℝ) := by
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    sum_abs_coeff_T_le_exp (2 * l + 1)

private lemma factorial_add_le_mul_pow (a j : ℕ) :
    (a + j).factorial ≤ a.factorial * (a + j) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a + (j + 1) = (a + j) + 1 by omega, Nat.factorial_succ, pow_succ']
    calc (a + j + 1) * (a + j).factorial
        ≤ (a + j + 1) * (a.factorial * (a + j) ^ j) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + j + 1) * (a.factorial * (a + j + 1) ^ j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) j))
      _ = a.factorial * ((a + j + 1) * (a + j + 1) ^ j) := by ring

private lemma factorial_mul_pow_le_factorial_add (a j : ℕ) :
    a.factorial * a ^ j ≤ (a + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a + (j + 1) = (a + j) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc a.factorial * (a ^ j * a)
        = (a.factorial * a ^ j) * a := by ring
      _ ≤ (a + j).factorial * (a + j + 1) := Nat.mul_le_mul ih (by omega)
      _ = (a + j + 1) * (a + j).factorial := Nat.mul_comm _ _

private lemma abs_coeff_T_odd_mul_term_le {l k m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    |(T ℝ (2 * l + 1)).coeff (2 * k + 1)| * (2 * k + 1 : ℝ) * (2 * k : ℝ) ^ k * ((m : ℝ) ^ k)⁻¹ ≤
      (3 * (l : ℝ)) * ((32 * (l : ℝ) ^ 2 / (m : ℝ)) ^ k / (k.factorial : ℝ)) := by
  rw [coeff_T_two_mul_add_one_two_mul_add_one hkl, chebyshevPowerCoeff_def]
  rw [show 2 * l + 1 - (l - k) - 1 = l + k by omega,
    show 2 * l + 1 - 2 * (l - k) = 2 * k + 1 by omega]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_lk_pos : (0 : ℝ) < ((l - k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_2k_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hfac_2k1 : ((2 * k + 1).factorial : ℝ) = (2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have habs :
      |((2 * l + 1 : ℕ) : ℝ) / 2 * (-1 : ℝ) ^ (l - k) *
          (((l + k).factorial : ℝ) /
            (((l - k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))) *
          (2 : ℝ) ^ (2 * k + 1)| =
        (2 * (l : ℝ) + 1) * ((l + k).factorial : ℝ) * (4 : ℝ) ^ k /
          (((l - k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hnonneg1 : (0 : ℝ) ≤ ((2 * l + 1 : ℕ) : ℝ) / 2 := by positivity
    have hnonneg2 :
        (0 : ℝ) ≤ ((l + k).factorial : ℝ) /
          (((l - k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by positivity
    have hnonneg3 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by positivity
    rw [abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2, abs_of_nonneg hnonneg3]
    have hpow2 : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by
      rw [pow_succ', pow_mul]; norm_num
    rw [hpow2]
    push_cast
    ring
  rw [habs, hfac_2k1]
  have hnum_bound :
      ((l + k).factorial : ℝ) ≤ ((l - k).factorial : ℝ) * (2 * (l : ℝ)) ^ (2 * k) := by
    have hnat : (l + k).factorial ≤ (l - k).factorial * (2 * l) ^ (2 * k) := by
      calc (l + k).factorial
          = ((l - k) + 2 * k).factorial := by congr 1; omega
        _ ≤ (l - k).factorial * ((l - k) + 2 * k) ^ (2 * k) :=
            factorial_add_le_mul_pow (l - k) (2 * k)
        _ ≤ (l - k).factorial * (2 * l) ^ (2 * k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  have hden_bound : (k.factorial : ℝ) * (k : ℝ) ^ k ≤ ((2 * k).factorial : ℝ) := by
    have hnat : k.factorial * k ^ k ≤ (2 * k).factorial := by
      simpa [two_mul] using factorial_mul_pow_le_factorial_add k k
    exact_mod_cast hnat
  have hratio_l :
      ((l + k).factorial : ℝ) / ((l - k).factorial : ℝ) ≤ (4 * (l : ℝ) ^ 2) ^ k := by
    rw [div_le_iff₀ hfac_lk_pos]
    calc ((l + k).factorial : ℝ)
        ≤ ((l - k).factorial : ℝ) * (2 * (l : ℝ)) ^ (2 * k) := hnum_bound
      _ = (4 * (l : ℝ) ^ 2) ^ k * ((l - k).factorial : ℝ) := by
          rw [pow_mul, mul_pow]; norm_num; ring
  have hratio_k : (k : ℝ) ^ k / ((2 * k).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) := by
    rw [div_le_div_iff₀ hfac_2k_pos hfac_k_pos, one_mul, mul_comm]
    exact hden_bound
  have hlin : (2 * (l : ℝ) + 1) ≤ 3 * (l : ℝ) := by
    have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hsimp :
      (2 * (l : ℝ) + 1) * ((l + k).factorial : ℝ) * (4 : ℝ) ^ k /
          (((l - k).factorial : ℝ) * ((2 * k + 1 : ℝ) * ((2 * k).factorial : ℝ))) *
          (2 * k + 1 : ℝ) * (2 * k : ℝ) ^ k * ((m : ℝ) ^ k)⁻¹ =
        (2 * (l : ℝ) + 1) * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
          ((k : ℝ) ^ k / ((2 * k).factorial : ℝ)) * ((8 : ℝ) / (m : ℝ)) ^ k := by
    have hpow2k : (2 * (k : ℝ)) ^ k = (2 : ℝ) ^ k * (k : ℝ) ^ k := mul_pow 2 (k : ℝ) k
    have hpow8 : (8 : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [hpow2k, div_pow, hpow8]
    field_simp [h2k1_pos.ne', hfac_lk_pos.ne', hfac_2k_pos.ne', hm_pos.ne']
  rw [hsimp]
  have hstep1 :
      (2 * (l : ℝ) + 1) * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
          ((k : ℝ) ^ k / ((2 * k).factorial : ℝ)) * ((8 : ℝ) / (m : ℝ)) ^ k ≤
        (3 * (l : ℝ)) * (4 * (l : ℝ) ^ 2) ^ k * (1 / (k.factorial : ℝ)) *
          ((8 : ℝ) / (m : ℝ)) ^ k := by
    have h1 :
        (2 * (l : ℝ) + 1) * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) ≤
          (3 * (l : ℝ)) * (4 * (l : ℝ) ^ 2) ^ k :=
      mul_le_mul hlin hratio_l (by positivity) (by positivity)
    have h2 :
        (2 * (l : ℝ) + 1) * (((l + k).factorial : ℝ) / ((l - k).factorial : ℝ)) *
            ((k : ℝ) ^ k / ((2 * k).factorial : ℝ)) ≤
          (3 * (l : ℝ)) * (4 * (l : ℝ) ^ 2) ^ k * (1 / (k.factorial : ℝ)) :=
      mul_le_mul h1 hratio_k (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine hstep1.trans_eq ?_
  have hcomb :
      (4 * (l : ℝ) ^ 2) ^ k * ((8 : ℝ) / (m : ℝ)) ^ k = (32 * (l : ℝ) ^ 2 / (m : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  calc (3 * (l : ℝ)) * (4 * (l : ℝ) ^ 2) ^ k * (1 / (k.factorial : ℝ)) *
          ((8 : ℝ) / (m : ℝ)) ^ k
      = (3 * (l : ℝ)) *
          (((4 * (l : ℝ) ^ 2) ^ k * ((8 : ℝ) / (m : ℝ)) ^ k) / (k.factorial : ℝ)) := by
        ring
    _ = (3 * (l : ℝ)) * ((32 * (l : ℝ) ^ 2 / (m : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [hcomb]

/-- Weighted exponential upper bound on the higher-order (`k ≥ 1`) odd monomial coefficients of
`T ℝ (2 * l + 1)` weighted by `(2 * k + 1) * (2 * k) ^ k / m ^ k`. -/
theorem sum_abs_coeff_T_odd_mul_le {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 l,
      |(T ℝ (2 * l + 1)).coeff (2 * k + 1)| * (2 * k + 1 : ℝ) * (2 * k : ℝ) ^ k *
        ((m : ℝ) ^ k)⁻¹ ≤
      432 * ((l : ℝ) ^ 3 / (m : ℝ)) * Real.exp (72 * (l : ℝ) ^ 2 / (m : ℝ)) := by
  set x : ℝ := 32 * (l : ℝ) ^ 2 / (m : ℝ)
  have hx : 0 ≤ x := by positivity
  have h1 :
      ∑ k ∈ Finset.Icc 1 l,
        |(T ℝ (2 * l + 1)).coeff (2 * k + 1)| * (2 * k + 1 : ℝ) * (2 * k : ℝ) ^ k *
          ((m : ℝ) ^ k)⁻¹ ≤
        (3 * (l : ℝ)) * ∑ k ∈ Finset.Icc 1 l, x ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
    exact abs_coeff_T_odd_mul_term_le hl hm hk1 hkl
  have hreindex :
      ∑ k ∈ Finset.Icc 1 l, x ^ k / (k.factorial : ℝ) =
        ∑ j ∈ Finset.range l, x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkl⟩
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩
      omega
    · intro j hj
      refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, ?_⟩
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      rw [Nat.sub_add_cancel hk1]
  have hshift :
      ∑ j ∈ Finset.range l, x ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
        x * ∑ j ∈ Finset.range l, x ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx
    refine div_le_div_of_nonneg_left (pow_nonneg hx j) (Nat.cast_pos.mpr (Nat.factorial_pos j)) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  have hexp_sum : ∑ j ∈ Finset.range l, x ^ j / (j.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx l
  have h96 :
      (3 * (l : ℝ)) * (x * Real.exp x) =
        96 * ((l : ℝ) ^ 3 / (m : ℝ)) * Real.exp (32 * (l : ℝ) ^ 2 / (m : ℝ)) := by
    simp only [x]; ring
  have hexp_mono :
      Real.exp (32 * (l : ℝ) ^ 2 / (m : ℝ)) ≤ Real.exp (72 * (l : ℝ) ^ 2 / (m : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    gcongr
    norm_num
  calc ∑ k ∈ Finset.Icc 1 l,
          |(T ℝ (2 * l + 1)).coeff (2 * k + 1)| * (2 * k + 1 : ℝ) * (2 * k : ℝ) ^ k *
            ((m : ℝ) ^ k)⁻¹
      ≤ (3 * (l : ℝ)) * (x * Real.exp x) := by
        refine h1.trans ?_
        rw [hreindex]
        exact mul_le_mul_of_nonneg_left
          (hshift.trans (mul_le_mul_of_nonneg_left hexp_sum hx)) (by positivity)
    _ = 96 * ((l : ℝ) ^ 3 / (m : ℝ)) * Real.exp (32 * (l : ℝ) ^ 2 / (m : ℝ)) := h96
    _ ≤ 432 * ((l : ℝ) ^ 3 / (m : ℝ)) * Real.exp (72 * (l : ℝ) ^ 2 / (m : ℝ)) := by
        have hcoef : 96 * ((l : ℝ) ^ 3 / (m : ℝ)) ≤ 432 * ((l : ℝ) ^ 3 / (m : ℝ)) := by
          have hlm : (0 : ℝ) ≤ (l : ℝ) ^ 3 / (m : ℝ) := by positivity
          linarith
        exact mul_le_mul hcoef hexp_mono (Real.exp_pos _).le (by positivity)

/-- Concrete nontrivial witness for `T ℝ 3 = 4 * X ^ 3 - 3 * X`: even coefficients vanish, while
the linear and cubic coefficients are `-3` and `4`. -/
theorem coeff_T_three :
    (T ℝ 3).coeff 0 = 0 ∧ (T ℝ 3).coeff 1 = -3 ∧ (T ℝ 3).coeff 2 = 0 ∧ (T ℝ 3).coeff 3 = 4 := by
  have h0 : (T ℝ 3).coeff 0 = 0 := by
    simpa using coeff_T_two_mul_add_one_two_mul 1 0
  have h1 : (T ℝ 3).coeff 1 = -3 := by
    have := coeff_T_two_mul_add_one_one 1
    norm_num at this
    exact this
  have h2 : (T ℝ 3).coeff 2 = 0 := by
    simpa using coeff_T_two_mul_add_one_two_mul 1 1
  have h3 : (T ℝ 3).coeff 3 = 4 := by
    have := coeff_T_two_mul_add_one_two_mul_add_one (l := 1) (k := 1) le_rfl
    rw [Nat.sub_self, chebyshevPowerCoeff_zero_eq (by omega)] at this
    norm_num at this
    exact this
  exact ⟨h0, h1, h2, h3⟩

end Polynomial.Chebyshev

/-! ### Section 2: Odd-Multiplicity Support of Finite Tuples -/

namespace Finset

section OddMultiplicity

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The finite set of codomain elements appearing with odd multiplicity in a tuple `σ : α → β`. -/
def oddMultFinset (σ : α → β) : Finset β :=
  (Finset.univ.image σ).filter fun b ↦ Odd #{a : α | σ a = b}

theorem oddMultFinset_def (σ : α → β) :
    oddMultFinset σ = (Finset.univ.image σ).filter fun b ↦ Odd #{a : α | σ a = b} :=
  rfl

@[simp, grind =]
theorem mem_oddMultFinset {σ : α → β} {b : β} :
    b ∈ oddMultFinset σ ↔ Odd #{a : α | σ a = b} := by
  rw [oddMultFinset_def, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  intro hodd
  have hne : #{a : α | σ a = b} ≠ 0 := by
    rcases hodd with ⟨r, hr⟩
    omega
  obtain ⟨a, ha⟩ := Finset.card_ne_zero.mp hne
  exact ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩

/-- The odd-multiplicity support is contained in the image of `σ`. -/
theorem oddMultFinset_subset_image (σ : α → β) :
    oddMultFinset σ ⊆ Finset.univ.image σ :=
  Finset.filter_subset _ _

/-- The cardinality of `oddMultFinset σ` is at most `Fintype.card α`. -/
theorem card_oddMultFinset_le (σ : α → β) :
    #(oddMultFinset σ) ≤ Fintype.card α :=
  (Finset.card_le_card (oddMultFinset_subset_image σ)).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ))

/-- The cardinality of `oddMultFinset σ` has the same parity as `Fintype.card α`. -/
theorem card_oddMultFinset_mod_two (σ : α → β) :
    #(oddMultFinset σ) % 2 = Fintype.card α % 2 := by
  have hpart :
      Fintype.card α = ∑ b ∈ Finset.univ.image σ, #{a : α | σ a = b} := by
    simpa [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := σ) (s := (Finset.univ : Finset α))
        (t := Finset.univ.image σ) fun a _ ↦ Finset.mem_image_of_mem σ (Finset.mem_univ a))
  have hsum_mod :
      (∑ b ∈ Finset.univ.image σ, #{a : α | σ a = b}) % 2 =
        (∑ b ∈ Finset.univ.image σ, #{a : α | σ a = b} % 2) % 2 := by
    rw [Finset.sum_nat_mod]
  have hcount :
      ∑ b ∈ Finset.univ.image σ, #{a : α | σ a = b} % 2 = #(oddMultFinset σ) := by
    rw [oddMultFinset_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : Odd #{a : α | σ a = b}
    · simp [h, Nat.odd_iff.mp h]
    · simp [h, Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)]
  rw [hpart, hsum_mod, hcount]

/-- The odd-multiplicity support has odd cardinality if and only if `Fintype.card α` is odd. -/
theorem odd_card_oddMultFinset_iff (σ : α → β) :
    Odd #(oddMultFinset σ) ↔ Odd (Fintype.card α) := by
  rw [Nat.odd_iff, Nat.odd_iff, card_oddMultFinset_mod_two]

/-- If `Fintype.card α` is odd, then `oddMultFinset σ` has odd cardinality. -/
theorem odd_card_oddMultFinset (σ : α → β) (h : Odd (Fintype.card α)) :
    Odd #(oddMultFinset σ) :=
  (odd_card_oddMultFinset_iff σ).mpr h

/-- For any family `f : β → M` of involutions (`f b * f b = 1`) in a commutative monoid `M`, the
product `∏ a, f (σ a)` collapses to the product over `oddMultFinset σ`. -/
@[to_additive
/-- For any family `f : β → M` of order-two elements (`f b + f b = 0`) in an additive commutative
monoid `M`, the sum `∑ a, f (σ a)` collapses to the sum over `oddMultFinset σ`. -/]
theorem prod_comp_eq_prod_oddMultFinset {M : Type*} [CommMonoid M]
    (σ : α → β) (f : β → M) (hf : ∀ b, f b * f b = 1) :
    ∏ a : α, f (σ a) = ∏ b ∈ oddMultFinset σ, f b := by
  have hpow : ∀ (b : β) (n : ℕ), f b ^ n = if Odd n then f b else 1 := fun b n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      by_cases h : Odd n
      · have hnot : ¬ Odd (n + 1) := by simpa [Nat.odd_add_one] using h
        simp [h, hnot, hf b]
      · have hodd : Odd (n + 1) := Nat.odd_add_one.mpr h
        simp [h, hodd]
  calc ∏ a : α, f (σ a)
      = ∏ b ∈ Finset.univ.image σ, ∏ a ∈ {a : α | σ a = b}, f (σ a) := by
        symm
        exact Finset.prod_fiberwise_of_maps_to
          (fun a _ ↦ Finset.mem_image_of_mem σ (Finset.mem_univ a)) _
    _ = ∏ b ∈ Finset.univ.image σ, f b ^ #{a : α | σ a = b} := by
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        calc ∏ a ∈ {a : α | σ a = b}, f (σ a)
            = ∏ _a ∈ {a : α | σ a = b}, f b :=
              Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
          _ = f b ^ #{a : α | σ a = b} := Finset.prod_const _
    _ = ∏ b ∈ Finset.univ.image σ, if Odd #{a : α | σ a = b} then f b else 1 :=
        Finset.prod_congr rfl fun b _ ↦ hpow b _
    _ = ∏ b ∈ oddMultFinset σ, f b := by
        rw [oddMultFinset_def, Finset.prod_filter]

end OddMultiplicity

section TupleBounds

private lemma card_filter_insertNth {n : ℕ} {β : Type*} [DecidableEq β]
    (j : Fin (n + 1)) (b c : β) (τ : Fin n → β) :
    #{a : Fin (n + 1) | Fin.insertNth (α := fun _ ↦ β) j b τ a = c} =
      #{i : Fin n | τ i = c} + if b = c then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact Nat.add_comm _ _

private lemma oddMultFinset_insertPair {n : ℕ} {β : Type*} [DecidableEq β]
    (j : Fin (n + 1)) (b : β) (τ : Fin n → β) :
    oddMultFinset
        (Fin.insertNth (α := fun _ ↦ β) 0 b (Fin.insertNth (α := fun _ ↦ β) j b τ)) =
      oddMultFinset τ := by
  ext c
  rw [mem_oddMultFinset, mem_oddMultFinset, card_filter_insertNth, card_filter_insertNth]
  by_cases hbc : b = c
  · simp only [hbc, ↓reduceIte, Nat.odd_iff]
    omega
  · simp [hbc]

/-- The number of `2 * k`-tuples in `Fin m` in which every value occurs with even multiplicity
(`oddMultFinset σ = ∅`) is at most `(2 * k) ^ k * m ^ k`. -/
theorem card_filter_oddMultFinset_empty_fin_le (k m : ℕ) :
    #((Finset.univ : Finset (Fin (2 * k) → Fin m)).filter (fun σ ↦ oddMultFinset σ = ∅)) ≤
      (2 * k) ^ k * m ^ k := by
  induction k with
  | zero =>
    calc #((Finset.univ : Finset (Fin 0 → Fin m)).filter (fun σ ↦ oddMultFinset σ = ∅))
        ≤ #(Finset.univ : Finset (Fin 0 → Fin m)) := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = (2 * 0) ^ 0 * m ^ 0 := by simp
  | succ k ih =>
    let S : Finset (Fin (2 * k) → Fin m) :=
      Finset.univ.filter fun τ ↦ oddMultFinset τ = ∅
    let T : Finset (Fin (2 * (k + 1)) → Fin m) :=
      Finset.univ.filter fun σ ↦ oddMultFinset σ = ∅
    let pairMap :
        Fin (2 * k + 1) × Fin m × (Fin (2 * k) → Fin m) → (Fin (2 * (k + 1)) → Fin m) :=
      fun p ↦
        Fin.insertNth (α := fun _ ↦ Fin m) 0 p.2.1
          (Fin.insertNth (α := fun _ ↦ Fin m) p.1 p.2.1 p.2.2)
    have hsub :
        T ⊆ ((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
              ((Finset.univ : Finset (Fin m)) ×ˢ S)).image pairMap := by
      intro σ hσ
      have hemp : oddMultFinset σ = ∅ := (Finset.mem_filter.mp hσ).2
      let b : Fin m := σ 0
      have heven : Even #{a : Fin (2 * (k + 1)) | σ a = b} := by
        have hnot : b ∉ oddMultFinset σ := by simp [hemp]
        rw [mem_oddMultFinset, Nat.not_odd_iff_even] at hnot
        exact hnot
      have hpos : 0 < #{a : Fin (2 * (k + 1)) | σ a = b} :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
      have hge2 : 2 ≤ #{a : Fin (2 * (k + 1)) | σ a = b} := by
        rcases heven with ⟨r, hr⟩
        omega
      have hother : ∃ i : Fin (2 * (k + 1)), i ≠ 0 ∧ σ i = b := by
        obtain ⟨i, hi, j, hj, hij⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < #{a : Fin (2 * (k + 1)) | σ a = b})
        by_cases hi0 : i = 0
        · exact ⟨j, by rintro rfl; exact hij hi0, (Finset.mem_filter.mp hj).2⟩
        · exact ⟨i, hi0, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨i, hi0, hσi⟩ := hother
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
      let σ' : Fin (2 * k + 1) → Fin m := Fin.removeNth 0 σ
      let τ : Fin (2 * k) → Fin m := Fin.removeNth j σ'
      have hσ'j : σ' j = b := hσi
      have hins1 : Fin.insertNth (α := fun _ ↦ Fin m) j b τ = σ' :=
        Fin.insertNth_eq_iff.mpr ⟨hσ'j.symm, rfl⟩
      have hins0 : Fin.insertNth (α := fun _ ↦ Fin m) 0 b σ' = σ :=
        Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
      have hpair : pairMap (j, b, τ) = σ := by
        simp only [pairMap, hins1, hins0]
      have hτ_mem : τ ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ?_⟩
        rw [← oddMultFinset_insertPair j b τ]
        change oddMultFinset (pairMap (j, b, τ)) = ∅
        rw [hpair, hemp]
      exact Finset.mem_image.mpr
        ⟨(j, b, τ), Finset.mem_product.mpr ⟨Finset.mem_univ j,
          Finset.mem_product.mpr ⟨Finset.mem_univ b, hτ_mem⟩⟩, hpair⟩
    have hcard : #T ≤ (2 * k + 1) * (m * #S) := by
      calc #T
          ≤ #(((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
                ((Finset.univ : Finset (Fin m)) ×ˢ S)).image pairMap) :=
            Finset.card_le_card hsub
        _ ≤ #((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
              ((Finset.univ : Finset (Fin m)) ×ˢ S)) := Finset.card_image_le
        _ = (2 * k + 1) * (m * #S) := by simp [Finset.card_product]
    calc #T
        ≤ (2 * k + 1) * (m * ((2 * k) ^ k * m ^ k)) :=
          hcard.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih))
      _ = ((2 * k + 1) * (2 * k) ^ k) * m ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ ((2 * (k + 1)) * (2 * (k + 1)) ^ k) * m ^ (k + 1) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) ?_)
          exact Nat.pow_le_pow_left (by omega) k
      _ = (2 * (k + 1)) ^ (k + 1) * m ^ (k + 1) := by ring

/-- The number of `(2 * k + 1)`-tuples in `Fin m` with at most one odd-multiplicity entry
(`#(oddMultFinset σ) ≤ 1`) is at most `(2 * k + 1) * (2 * k) ^ k * m ^ (k + 1)`. -/
theorem card_filter_card_oddMultFinset_fin_le (k m : ℕ) :
    #((Finset.univ : Finset (Fin (2 * k + 1) → Fin m)).filter
      (fun σ ↦ #(oddMultFinset σ) ≤ 1)) ≤
      (2 * k + 1) * (2 * k) ^ k * m ^ (k + 1) := by
  let S : Finset (Fin (2 * k) → Fin m) :=
    Finset.univ.filter fun τ ↦ oddMultFinset τ = ∅
  let T : Finset (Fin (2 * k + 1) → Fin m) :=
    Finset.univ.filter fun σ ↦ #(oddMultFinset σ) ≤ 1
  let insMap :
      Fin (2 * k + 1) × Fin m × (Fin (2 * k) → Fin m) → (Fin (2 * k + 1) → Fin m) :=
    fun p ↦ Fin.insertNth (α := fun _ ↦ Fin m) p.1 p.2.1 p.2.2
  have hsub :
      T ⊆ ((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
            ((Finset.univ : Finset (Fin m)) ×ˢ S)).image insMap := by
    intro σ hσ
    have hle1 : #(oddMultFinset σ) ≤ 1 := (Finset.mem_filter.mp hσ).2
    have hodd_card : Odd #(oddMultFinset σ) :=
      odd_card_oddMultFinset σ (by rw [Fintype.card_fin]; exact ⟨k, rfl⟩)
    have hcard_eq1 : #(oddMultFinset σ) = 1 := by
      rcases hodd_card with ⟨r, hr⟩
      omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hcard_eq1
    have hb_mem : b ∈ oddMultFinset σ := by rw [hb_eq]; exact Finset.mem_singleton_self b
    have hb_odd : Odd #{a : Fin (2 * k + 1) | σ a = b} := mem_oddMultFinset.mp hb_mem
    have hpos : 0 < #{a : Fin (2 * k + 1) | σ a = b} := by
      rcases hb_odd with ⟨r, hr⟩
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hσj : σ j = b := (Finset.mem_filter.mp hj).2
    let τ : Fin (2 * k) → Fin m := Fin.removeNth j σ
    have hins : insMap (j, b, τ) = σ :=
      Fin.insertNth_eq_iff.mpr ⟨hσj.symm, rfl⟩
    have hτ_mem : τ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ?_⟩
      ext c
      simp only [Finset.notMem_empty, iff_false, mem_oddMultFinset]
      have hcnt :
          #{a : Fin (2 * k + 1) | σ a = c} =
            #{i : Fin (2 * k) | τ i = c} + if b = c then 1 else 0 := by
        simpa [hins, insMap] using card_filter_insertNth j b c τ
      by_cases hbc : b = c
      · subst hbc
        simp only [↓reduceIte] at hcnt
        intro hodd_τ
        have heven_σ : Even #{a : Fin (2 * k + 1) | σ a = b} := by
          rw [hcnt]
          exact hodd_τ.add_one
        exact (Nat.not_odd_iff_even.mpr heven_σ) hb_odd
      · simp only [hbc, ↓reduceIte, add_zero] at hcnt
        rw [← hcnt, ← mem_oddMultFinset, hb_eq, Finset.mem_singleton]
        exact Ne.symm hbc
    exact Finset.mem_image.mpr
      ⟨(j, b, τ), Finset.mem_product.mpr ⟨Finset.mem_univ j,
        Finset.mem_product.mpr ⟨Finset.mem_univ b, hτ_mem⟩⟩, hins⟩
  have hcard : #T ≤ (2 * k + 1) * (m * #S) := by
    calc #T
        ≤ #(((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
              ((Finset.univ : Finset (Fin m)) ×ˢ S)).image insMap) :=
          Finset.card_le_card hsub
      _ ≤ #((Finset.univ : Finset (Fin (2 * k + 1))) ×ˢ
            ((Finset.univ : Finset (Fin m)) ×ˢ S)) := Finset.card_image_le
      _ = (2 * k + 1) * (m * #S) := by simp [Finset.card_product]
  calc #T
      ≤ (2 * k + 1) * (m * ((2 * k) ^ k * m ^ k)) :=
        hcard.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (card_filter_oddMultFinset_empty_fin_le k m)))
    _ = (2 * k + 1) * (2 * k) ^ k * m ^ (k + 1) := by rw [pow_succ']; ring

/-- Concrete nontrivial witness: the tuple `(0, 1, 0) : Fin 3 → Fin 2` has singleton
odd-multiplicity support `{1}`. -/
theorem oddMultFinset_fin3_fin2_witness :
    oddMultFinset (![(0 : Fin 2), 1, 0]) = {1} := by
  decide

/-- Concrete non-tautology witness: `id : Fin 3 → Fin 3` has odd-multiplicity support of
cardinality `3 > 1`. -/
theorem oddMultFinset_fin3_id_card :
    #(oddMultFinset (id : Fin 3 → Fin 3)) = 3 := by
  decide

end TupleBounds

end Finset
