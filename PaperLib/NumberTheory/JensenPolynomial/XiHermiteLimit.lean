module

public import PaperLib.NumberTheory.JensenPolynomial.HermiteLimit
public import PaperLib.NumberTheory.JensenPolynomial.XiAsymptotics

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# Hermite Convergence and Eventual Hyperbolicity for Riemann Xi Jensen Polynomials

This module establishes the all-orders cumulant expansion of
$\log\bigl(\mathrm{riemannXiGamma}(n + j) / \mathrm{riemannXiGamma}(n)\bigr)$ for every shift
order $d \ge 1$, proves an affine-perturbation invariance principle for
`Polynomial.renormalizedJensenPoly`, and deduces both uniform convergence on compact sets to
`Polynomial.jensenHermite d` (under the explicit normalization parameters `riemannXiShiftA` and
`riemannXiDelta`) and eventual hyperbolicity of `Polynomial.jensenPoly riemannXiGamma d n` for
every degree $d \ge 1$.

## Main Results

* `Polynomial.tendsto_coeff_renormalizedJensenPoly_of_perturbation`: coefficientwise convergence of
  `renormalizedJensenPoly` is preserved under $o(\delta)$ perturbations of $A$ and $1 + o(1)$
  multiplicative perturbations of $\delta$.
* `tendsto_coeff_renormalizedJensenPoly_riemannXiGamma`: coefficientwise convergence of the
  renormalized Jensen polynomials of `riemannXiGamma` to `Polynomial.jensenHermite d` for all
  $d \ge 1$.
* `tendstoUniformlyOn_renormalizedJensenPoly_riemannXiGamma`: uniform convergence on compact
  subsets of $\mathbb{R}$ to `Polynomial.jensenHermite d` for all $d \ge 1$.
* `eventually_isHyperbolic_jensenPoly_riemannXiGamma`: eventual hyperbolicity of
  `Polynomial.jensenPoly riemannXiGamma d n` as $n \to \infty$ for every $d \ge 1$.
-/

@[expose] public section

open Asymptotics Filter Set Topology
open scoped Polynomial

/-! ### 1. Shifted Bernoulli Cumulants for Factorial Ratios -/

private noncomputable def bShiftCoeff (k i : ℕ) : ℝ :=
  if i ∈ Finset.Icc 1 (k + 1) then
    (-1 : ℝ) ^ (k + 1) * (((k + 1).choose (k + 1 - i) : ℝ) * bernoulliFun (k + 1 - i) 1) /
      ((k : ℝ) * ((k : ℝ) + 1))
  else 0

private lemma bernoulliFun_shift_one_sub (k : ℕ) (x u : ℝ) :
    (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) (1 + u) / ((k : ℝ) * (k + 1) * x ^ k) -
      (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 / ((k : ℝ) * (k + 1) * x ^ k) =
      ∑ i ∈ Finset.Icc 1 (k + 1), (bShiftCoeff k i / x ^ k) * u ^ i := by
  rw [bernoulliFun_add (k + 1) 1 u, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    pow_zero, mul_one, Nat.cast_one, one_mul]
  have hsub : (-1 : ℝ) ^ (k + 1) *
        ((∑ r ∈ Finset.range (k + 1),
            ((k + 1).choose r : ℝ) * u ^ (k + 1 - r) * bernoulliFun r 1) +
          bernoulliFun (k + 1) 1) / ((k : ℝ) * (k + 1) * x ^ k) -
      (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 / ((k : ℝ) * (k + 1) * x ^ k) =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k + 1) * (((k + 1).choose r : ℝ) * bernoulliFun r 1) /
          ((k : ℝ) * ((k : ℝ) + 1)) / x ^ k * u ^ (k + 1 - r) := by
    rw [mul_add, add_div, add_sub_cancel_right, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [div_div]; ring
  rw [hsub]
  refine Finset.sum_bij (fun r _ ↦ k + 1 - r)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩)
    (fun r₁ hr₁ r₂ hr₂ _ ↦ by
      have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
    (fun i hi ↦ ⟨k + 1 - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    (fun r hr ↦ ?_)
  have hr' := Finset.mem_range.mp hr
  have hmem : k + 1 - r ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  dsimp only [bShiftCoeff]
  simp only [hmem, ↓reduceIte, show k + 1 - (k + 1 - r) = r by omega]

private lemma bShiftCoeff_one_one : bShiftCoeff 1 1 = 1 / 2 := by
  dsimp [bShiftCoeff]; rw [bernoulliFun_eq_aeval, Polynomial.bernoulli_one]; simp; norm_num

private lemma bShiftCoeff_one_two : bShiftCoeff 1 2 = 1 / 2 := by
  dsimp [bShiftCoeff]; rw [bernoulliFun_eq_aeval, Polynomial.bernoulli_zero]; simp; norm_num

private noncomputable def xiStirlingCumulant (D i n : ℕ) : ℝ :=
  let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  ∑ k ∈ Finset.Icc 1 D,
    (bShiftCoeff k i / (n : ℝ) ^ k - bShiftCoeff k i * (2 : ℝ) ^ i / tn ^ k)

private lemma two_mul_sub_two_ge_cast {n : ℕ} (hn4 : 4 ≤ n) :
    (1 : ℝ) ≤ n ∧ (0 : ℝ) < n ∧
      (n : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) ∧ 0 < ((2 * n - 2 : ℕ) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega)
  have hn_pos : (0 : ℝ) < n := by linarith
  have htn_ge_n : (n : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
  exact ⟨hn1, hn_pos, htn_ge_n, lt_of_lt_of_le hn_pos htn_ge_n⟩

private lemma isBigO_xiStirlingCumulant_one {D : ℕ} (hD : 1 ≤ D) :
    xiStirlingCumulant D 1 =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
  let C_sum : ℝ := 2 + ∑ k ∈ Finset.Icc 2 D, (|bShiftCoeff k 1| + |bShiftCoeff k 1| * 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_sum, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn4
  obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have htn_eq : tn = 2 * ((n : ℝ) - 1) := by
    dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsplit : xiStirlingCumulant D 1 n =
      (-1 / ((n : ℝ) * tn)) + ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 1 / (n : ℝ) ^ k - bShiftCoeff k 1 * 2 / tn ^ k) := by
    dsimp [xiStirlingCumulant]
    have hu : Finset.Icc 1 D = {1} ∪ Finset.Icc 2 D := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hu, Finset.sum_union (by simp), Finset.sum_singleton, bShiftCoeff_one_one, pow_one,
      pow_one]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
    rw [show ((2 * n - 2 : ℕ) : ℝ) ^ 1 = tn from pow_one tn]
    have h1 : (1 / 2 : ℝ) / (n : ℝ) - (1 / 2 : ℝ) * 2 / tn = -1 / ((n : ℝ) * tn) := by
      rw [htn_eq]; field_simp [hn_ne, hn1_ne]; ring
    have hs_eq : ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 1 / (n : ℝ) ^ k - bShiftCoeff k 1 * (2 : ℝ) ^ 1 / tn ^ k) =
      ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 1 / (n : ℝ) ^ k - bShiftCoeff k 1 * 2 / tn ^ k) :=
      Finset.sum_congr rfl fun _ _ ↦ by norm_num
    linarith
  rw [hsplit, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h0 : |-1 / ((n : ℝ) * tn)| ≤ 2 / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hn_pos htn_pos)]
    exact div_le_div₀ zero_le_two (by norm_num) (by positivity) (by nlinarith)
  have hs : |∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 1 / (n : ℝ) ^ k - bShiftCoeff k 1 * 2 / tn ^ k)| ≤
      (∑ k ∈ Finset.Icc 2 D, (|bShiftCoeff k 1| + |bShiftCoeff k 1| * 2)) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hn_pos k),
      abs_of_pos (pow_pos htn_pos k), abs_of_pos (by norm_num : (0 : ℝ) < 2), add_div]
    exact add_le_add
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_right₀ hn1 hk2))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((pow_le_pow_right₀ hn1 hk2).trans (pow_le_pow_left₀ hn_pos.le htn_ge_n k)))
  exact (abs_add_le _ _).trans ((add_le_add h0 hs).trans_eq (by dsimp [C_sum]; ring))

private lemma isBigO_xiStirlingCumulant_two {D : ℕ} (hD : 1 ≤ D) :
    (fun n : ℕ ↦ xiStirlingCumulant D 2 n + 1 / ((2 * n - 2 : ℕ) : ℝ)) =O[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
  let C_st2 : ℝ := 2 + ∑ k ∈ Finset.Icc 2 D, (|bShiftCoeff k 2| + |bShiftCoeff k 2| * 4)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_st2, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn4
  obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have htn_eq : tn = 2 * ((n : ℝ) - 1) := by
    dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsplit : xiStirlingCumulant D 2 n + 1 / tn =
      (-1 / ((n : ℝ) * tn)) + ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 2 / (n : ℝ) ^ k - bShiftCoeff k 2 * 4 / tn ^ k) := by
    dsimp [xiStirlingCumulant]
    have hu : Finset.Icc 1 D = {1} ∪ Finset.Icc 2 D := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hu, Finset.sum_union (by simp), Finset.sum_singleton, bShiftCoeff_one_two, pow_one,
      pow_one]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
    have h1 : (1 / 2 : ℝ) / (n : ℝ) - (1 / 2 : ℝ) * 2 ^ 2 / tn + 1 / tn =
        -1 / ((n : ℝ) * tn) := by
      rw [htn_eq]; field_simp [hn_ne, hn1_ne]; ring
    have hs_eq : ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 2 / (n : ℝ) ^ k - bShiftCoeff k 2 * (2 : ℝ) ^ 2 / tn ^ k) =
      ∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 2 / (n : ℝ) ^ k - bShiftCoeff k 2 * 4 / tn ^ k) :=
      Finset.sum_congr rfl fun _ _ ↦ by norm_num
    linarith
  rw [hsplit, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h0 : |-1 / ((n : ℝ) * tn)| ≤ 2 / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (mul_pos hn_pos htn_pos)]
    exact div_le_div₀ zero_le_two (by norm_num) (by positivity) (by nlinarith)
  have hs : |∑ k ∈ Finset.Icc 2 D,
        (bShiftCoeff k 2 / (n : ℝ) ^ k - bShiftCoeff k 2 * 4 / tn ^ k)| ≤
      (∑ k ∈ Finset.Icc 2 D, (|bShiftCoeff k 2| + |bShiftCoeff k 2| * 4)) / (n : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hn_pos k),
      abs_of_pos (pow_pos htn_pos k), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      add_div]
    exact add_le_add
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_right₀ hn1 hk2))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((pow_le_pow_right₀ hn1 hk2).trans (pow_le_pow_left₀ hn_pos.le htn_ge_n k)))
  exact (abs_add_le _ _).trans ((add_le_add h0 hs).trans_eq (by dsimp [C_st2]; ring))

private lemma isBigO_xiStirlingCumulant_ge_three (D : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    xiStirlingCumulant D i =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ (i - 1) := by
  let C_st : ℝ := ∑ k ∈ Finset.Icc 1 D, (|bShiftCoeff k i| + |bShiftCoeff k i| * (2 : ℝ) ^ i)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_st, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn4
  obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  dsimp [xiStirlingCumulant, C_st]
  rw [mul_one_div, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hik : i ≤ k + 1
  · have hki : i - 1 ≤ k := by omega
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos hn_pos k),
      abs_of_pos (pow_pos htn_pos k),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i), add_div]
    exact add_le_add
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_right₀ hn1 hki))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((pow_le_pow_right₀ hn1 hki).trans (pow_le_pow_left₀ hn_pos.le htn_ge_n k)))
  · have hmem : i ∉ Finset.Icc 1 (k + 1) := fun hm ↦ hik (Finset.mem_Icc.mp hm).2
    have hz : bShiftCoeff k i = 0 := by simp [bShiftCoeff, hmem]
    rw [hz]; simp

private lemma stirlingAppellApprox_xi_diff_eq {D : ℕ} (hD : 1 ≤ D) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    (Real.stirlingAppellApprox D (n : ℝ) ((j : ℝ) + 1) - Real.stirlingAppellApprox D (n : ℝ) 1) -
      (Real.stirlingAppellApprox D tn (2 * (j : ℝ) + 1) - Real.stirlingAppellApprox D tn 1) -
      2 * (j : ℝ) * Real.log 2 =
      Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
        (∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i) +
        (bShiftCoeff D (D + 1) / (n : ℝ) ^ D -
          bShiftCoeff D (D + 1) * (2 : ℝ) ^ (D + 1) / tn ^ D) * (j : ℝ) ^ (D + 1) := by
  intro tn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
  have htn_pos : 0 < tn := by dsimp [tn]; exact_mod_cast (by omega)
  rw [Real.stirlingAppellApprox_def, Real.stirlingAppellApprox_def,
    Real.stirlingAppellApprox_def, Real.stirlingAppellApprox_def]
  have hln_part : ((n : ℝ) + ((j : ℝ) + 1) - 1 / 2) * Real.log (n : ℝ) -
      ((n : ℝ) + 1 - 1 / 2) * Real.log (n : ℝ) -
      ((tn + (2 * (j : ℝ) + 1) - 1 / 2) * Real.log tn - (tn + 1 - 1 / 2) * Real.log tn) -
      2 * (j : ℝ) * Real.log 2 =
      Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) := by
    rw [Real.log_div hn_pos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hsum_part : (∑ k ∈ Finset.Icc 1 D,
        ((-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) ((j : ℝ) + 1) /
            ((k : ℝ) * (k + 1) * (n : ℝ) ^ k) -
          (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 /
            ((k : ℝ) * (k + 1) * (n : ℝ) ^ k))) -
      (∑ k ∈ Finset.Icc 1 D,
        ((-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) (2 * (j : ℝ) + 1) /
            ((k : ℝ) * (k + 1) * tn ^ k) -
          (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 /
            ((k : ℝ) * (k + 1) * tn ^ k))) =
      (∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i) +
        (bShiftCoeff D (D + 1) / (n : ℝ) ^ D -
          bShiftCoeff D (D + 1) * (2 : ℝ) ^ (D + 1) / tn ^ D) * (j : ℝ) ^ (D + 1) := by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ k ∈ Finset.Icc 1 D,
        ((-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) ((j : ℝ) + 1) /
            ((k : ℝ) * (k + 1) * (n : ℝ) ^ k) -
          (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 /
            ((k : ℝ) * (k + 1) * (n : ℝ) ^ k)) -
        ((-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) (2 * (j : ℝ) + 1) /
            ((k : ℝ) * (k + 1) * tn ^ k) -
          (-1 : ℝ) ^ (k + 1) * bernoulliFun (k + 1) 1 /
            ((k : ℝ) * (k + 1) * tn ^ k)) =
        ∑ i ∈ Finset.Icc 1 (D + 1),
          (bShiftCoeff k i / (n : ℝ) ^ k - bShiftCoeff k i * (2 : ℝ) ^ i / tn ^ k) *
            (j : ℝ) ^ i := by
      intro k hk
      have hkd := (Finset.mem_Icc.mp hk).2
      rw [add_comm (j : ℝ) 1, bernoulliFun_shift_one_sub k (n : ℝ) (j : ℝ),
        add_comm (2 * (j : ℝ)) 1, bernoulliFun_shift_one_sub k tn (2 * (j : ℝ))]
      have hsub_s : Finset.Icc 1 (k + 1) ⊆ Finset.Icc 1 (D + 1) :=
        Finset.Icc_subset_Icc_right (Nat.succ_le_succ hkd)
      have hex1 : ∑ i ∈ Finset.Icc 1 (k + 1), (bShiftCoeff k i / (n : ℝ) ^ k) * (j : ℝ) ^ i =
          ∑ i ∈ Finset.Icc 1 (D + 1), (bShiftCoeff k i / (n : ℝ) ^ k) * (j : ℝ) ^ i :=
        Finset.sum_subset hsub_s fun i _ hni ↦ by simp [bShiftCoeff, hni]
      have hex2 : ∑ i ∈ Finset.Icc 1 (k + 1),
            (bShiftCoeff k i / tn ^ k) * (2 * (j : ℝ)) ^ i =
          ∑ i ∈ Finset.Icc 1 (D + 1),
            (bShiftCoeff k i * (2 : ℝ) ^ i / tn ^ k) * (j : ℝ) ^ i := by
        rw [Finset.sum_subset hsub_s fun i _ hni ↦ by simp [bShiftCoeff, hni]]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
      rw [hex1, hex2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hu_d1 : Finset.Icc 1 (D + 1) = Finset.Icc 1 D ∪ {D + 1} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hu_d1, Finset.sum_union (by simp), Finset.sum_singleton]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [xiStirlingCumulant]; rw [Finset.sum_mul]
    · rw [← Finset.sum_mul]
      congr 1
      have hu_k : Finset.Icc 1 D = Finset.Icc 1 (D - 1) ∪ {D} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hu_k, Finset.sum_union (by simp; omega), Finset.sum_singleton,
        Finset.sum_eq_zero (fun k hk ↦ ?_), zero_add]
      have hk' := Finset.mem_Icc.mp hk
      have hni : D + 1 ∉ Finset.Icc 1 (k + 1) := by simp only [Finset.mem_Icc]; omega
      simp [bShiftCoeff, hni]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_part
  linarith

/-! ### 2. All-Orders Log-Ratio Cumulants of `riemannXiGamma` -/

private lemma tendsto_two_mul_sub_two_atTop :
    Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil B + 2)] with n hn
  have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have h2 : ((Nat.ceil B : ℕ) : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  linarith

private noncomputable def xiSaddleCumulant (M i n : ℕ) : ℝ :=
  let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  (((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn / (i.factorial : ℝ)) +
    ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn / (i.factorial : ℝ))) * (2 : ℝ) ^ i

private lemma isBigO_log_xiSaddleRatio_rem (M : ℕ) (j : ℕ) :
    let S_comb : ℝ → ℝ := fun x ↦
      riemannThetaMoment x / riemannThetaPrefactor x -
        xiPrefactorRatioTwo x * (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))
    (fun n : ℕ ↦
      Real.log (S_comb (((2 * n - 2 : ℕ) : ℝ) + 2 * (j : ℝ)) /
          xiCombSmooth M (((2 * n - 2 : ℕ) : ℝ) + 2 * (j : ℝ))) -
        Real.log (S_comb ((2 * n - 2 : ℕ) : ℝ) /
          xiCombSmooth M ((2 * n - 2 : ℕ) : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ (M + 1) /
        (n : ℝ) ^ (M + 1)) := by
  intro S_comb
  have hrem := isBigO_xiSaddleRatioComb_sub_xiCombSmooth M
  obtain ⟨C_rm, hC_rm⟩ := Asymptotics.isBigO_iff.mp hrem
  have hcomb_gt := (tendsto_order.mp (tendsto_xiCombSmooth_one M)).1 (1 / 2) (by norm_num)
  have hrm_small : ∀ᶠ x : ℝ in atTop, |S_comb x - xiCombSmooth M x| ≤ 1 / 8 := by
    have hlit : (fun x : ℝ ↦ (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)) =o[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have hsq : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (M + 1) * x ^ (-(((M + 1 : ℕ) : ℝ) / 2)))
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < ((M + 1 : ℕ) : ℝ) / 2 by positivity))
          |>.const_mul ((2 : ℝ) ^ (M + 1))
      refine squeeze_zero_norm' ?_ hsq
      have hlog_h := isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)
      filter_upwards [eventually_ge_atTop 4, hlog_h.bound one_pos] with x hx4 hln
      have hx_pos : 0 < x := by linarith
      have hx1 : 1 ≤ x := by linarith
      have hL_pos := riemannThetaSaddleL_pos hx_pos
      have hL_lt := riemannThetaSaddleL_lt_log hx4
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hln
      have hL1 : riemannThetaSaddleL x + 1 ≤ 2 * x ^ (1 / 2 : ℝ) := by
        have := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        (riemannThetaSaddleL x + 1) ^ (M + 1) / x ^ (M + 1)
          ≤ (2 * x ^ (1 / 2 : ℝ)) ^ (M + 1) / x ^ (M + 1) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hL1 _) (by positivity)
        _ = (2 : ℝ) ^ (M + 1) * x ^ (-(((M + 1 : ℕ) : ℝ) / 2)) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le, mul_div_assoc,
              ← Real.rpow_natCast x (M + 1), ← Real.rpow_sub hx_pos]
            congr 2; ring
    filter_upwards [(hrem.trans_isLittleO hlit).bound (by norm_num : (0 : ℝ) < 1 / 8)] with x hx
    simpa using hx
  have hcast0 := tendsto_two_mul_sub_two_atTop
  have hcastj : Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ) + 2 * (j : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 * (j : ℝ)) hcast0
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * |C_rm| * (1 + (2 : ℝ) ^ (M + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * j + 4),
    hcast0.eventually hC_rm, hcastj.eventually hC_rm,
    hcast0.eventually hcomb_gt, hcastj.eventually hcomb_gt,
    hcast0.eventually hrm_small, hcastj.eventually hrm_small]
    with n hn_j hrm0 hrmj hc0 hcj hs0 hsj
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
  have htn_ge_n : (n : ℝ) ≤ tn := by
    dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast
    linarith [show (4 : ℝ) ≤ n by exact_mod_cast (show 4 ≤ n by omega)]
  have htn_pos : 0 < tn := by linarith
  have h2j_le : tn + 2 * (j : ℝ) ≤ 2 * tn := by
    dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 * j + 4 : ℝ) ≤ n := by exact_mod_cast hn_j
    linarith
  have hL_pos := riemannThetaSaddleL_pos htn_pos
  have hLj_pos := riemannThetaSaddleL_pos (by positivity : 0 < tn + 2 * (j : ℝ))
  have hLj_le : riemannThetaSaddleL (tn + 2 * (j : ℝ)) + 1 ≤ 2 * (riemannThetaSaddleL tn + 1) := by
    have := riemannThetaSaddleL_lt_add_one_of_le_two_mul htn_pos (by positivity) h2j_le
    linarith
  -- Bound `|log(1 + u)| ≤ 2 |u|` for `|u| ≤ 1 / 2`
  have hlog_one_add : ∀ {u : ℝ}, |u| ≤ 1 / 2 → |Real.log (1 + u)| ≤ 2 * |u| := fun {u} hu ↦ by
    have h0 := Real.abs_log_one_add_sub_logTaylorPoly_le 0 hu
    rw [Real.logTaylorPoly_zero, sub_zero] at h0
    simpa [pow_one] using h0
  set u₀ : ℝ := (S_comb tn - xiCombSmooth M tn) / xiCombSmooth M tn
  set uⱼ : ℝ := (S_comb (tn + 2 * (j : ℝ)) - xiCombSmooth M (tn + 2 * (j : ℝ))) /
    xiCombSmooth M (tn + 2 * (j : ℝ))
  have hu₀_eq : S_comb tn / xiCombSmooth M tn = 1 + u₀ := by
    dsimp [u₀]; field_simp [(by linarith : xiCombSmooth M tn ≠ 0)]; ring
  have huⱼ_eq : S_comb (tn + 2 * (j : ℝ)) / xiCombSmooth M (tn + 2 * (j : ℝ)) = 1 + uⱼ := by
    dsimp [uⱼ]; field_simp [(by linarith : xiCombSmooth M (tn + 2 * (j : ℝ)) ≠ 0)]; ring
  have hu₀_le : |u₀| ≤ 2 * |S_comb tn - xiCombSmooth M tn| := by
    dsimp [u₀]; rw [abs_div, abs_of_pos (by linarith : 0 < xiCombSmooth M tn)]
    rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg (S_comb tn - xiCombSmooth M tn)]
  have huⱼ_le : |uⱼ| ≤ 2 * |S_comb (tn + 2 * (j : ℝ)) - xiCombSmooth M (tn + 2 * (j : ℝ))| := by
    dsimp [uⱼ]; rw [abs_div, abs_of_pos (by linarith : 0 < xiCombSmooth M (tn + 2 * (j : ℝ)))]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (S_comb (tn + 2 * (j : ℝ)) - xiCombSmooth M (tn + 2 * (j : ℝ)))]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hu₀_eq, huⱼ_eq]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (pow_nonneg (by linarith) _)
    (pow_nonneg htn_pos.le _))] at hrm0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (pow_nonneg (by linarith) _)
    (pow_nonneg (by positivity) _))] at hrmj
  have hl0 : |Real.log (1 + u₀)| ≤
      4 * |C_rm| * ((riemannThetaSaddleL tn + 1) ^ (M + 1) / (n : ℝ) ^ (M + 1)) := by
    have hb := (hlog_one_add (by linarith)).trans (mul_le_mul_of_nonneg_left hu₀_le zero_le_two)
    have hrm0' := hrm0.trans (mul_le_mul_of_nonneg_right (le_abs_self C_rm)
      (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg htn_pos.le _)))
    have htn_p : (n : ℝ) ^ (M + 1) ≤ tn ^ (M + 1) := pow_le_pow_left₀ hn_pos.le htn_ge_n _
    calc
      |Real.log (1 + u₀)|
        ≤ 4 * (|C_rm| * ((riemannThetaSaddleL tn + 1) ^ (M + 1) / tn ^ (M + 1))) :=
        by linarith
      _ ≤ 4 * |C_rm| * ((riemannThetaSaddleL tn + 1) ^ (M + 1) / (n : ℝ) ^ (M + 1)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left
              (pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL tn + 1) _)
              (pow_pos hn_pos _) htn_p)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg C_rm))
  have hlj : |Real.log (1 + uⱼ)| ≤
      4 * |C_rm| * (2 : ℝ) ^ (M + 1) *
        ((riemannThetaSaddleL tn + 1) ^ (M + 1) / (n : ℝ) ^ (M + 1)) := by
    have hb := (hlog_one_add (by linarith)).trans (mul_le_mul_of_nonneg_left huⱼ_le zero_le_two)
    have hrmj' := hrmj.trans (mul_le_mul_of_nonneg_right (le_abs_self C_rm)
      (div_nonneg (pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL (tn + 2 * (j : ℝ)) + 1) _)
        (pow_nonneg (by positivity) _)))
    have hLp : (riemannThetaSaddleL (tn + 2 * (j : ℝ)) + 1) ^ (M + 1) ≤
        (2 : ℝ) ^ (M + 1) * (riemannThetaSaddleL tn + 1) ^ (M + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith : 0 ≤ riemannThetaSaddleL (tn + 2 * (j : ℝ)) + 1) hLj_le _
    have htn_p : (n : ℝ) ^ (M + 1) ≤ (tn + 2 * (j : ℝ)) ^ (M + 1) :=
      pow_le_pow_left₀ hn_pos.le (by linarith) _
    calc
      |Real.log (1 + uⱼ)|
        ≤ 4 * (|C_rm| * ((riemannThetaSaddleL (tn + 2 * (j : ℝ)) + 1) ^ (M + 1) /
            (tn + 2 * (j : ℝ)) ^ (M + 1))) := by linarith
      _ ≤ 4 * (|C_rm| * (((2 : ℝ) ^ (M + 1) * (riemannThetaSaddleL tn + 1) ^ (M + 1)) /
            (n : ℝ) ^ (M + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div₀
              (mul_nonneg (by positivity)
                (pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL tn + 1) _))
              hLp (pow_pos hn_pos _) htn_p) (abs_nonneg _)) (by norm_num)
      _ = 4 * |C_rm| * (2 : ℝ) ^ (M + 1) *
            ((riemannThetaSaddleL tn + 1) ^ (M + 1) / (n : ℝ) ^ (M + 1)) := by ring
  refine (abs_sub _ _).trans ((add_le_add hlj hl0).trans ?_)
  have hnn : 0 ≤ |C_rm| * ((riemannThetaSaddleL tn + 1) ^ (M + 1) / (n : ℝ) ^ (M + 1)) :=
    by positivity
  nlinarith [ (show (1 : ℝ) ≤ (2 : ℝ) ^ (M + 1) from one_le_pow₀ (by norm_num)) ]

private noncomputable def xiCumulantA (d n : ℕ) : ℝ :=
  Real.log ((n : ℝ) / (4 * ((2 * n - 2 : ℕ) : ℝ) ^ 2)) +
    xiStirlingCumulant (max d 2) 1 n + xiSaddleCumulant (max d 2 + 1) 1 n

private noncomputable def xiCumulantQ (d n : ℕ) : ℝ :=
  -(xiStirlingCumulant (max d 2) 2 n + xiSaddleCumulant (max d 2 + 1) 2 n)

private noncomputable def xiCumulantG (d i n : ℕ) : ℝ :=
  xiStirlingCumulant (max d 2) i n + xiSaddleCumulant (max d 2 + 1) i n

private lemma riemannXiGamma_log_ratio_decomp (d : ℕ) {n j : ℕ} (hn4 : 4 ≤ n)
    (hc0 : 1 / 2 < xiCombSmooth (max d 2 + 1) ((2 * n - 2 : ℕ) : ℝ))
    (hcj : 1 / 2 < xiCombSmooth (max d 2 + 1) (((2 * n - 2 : ℕ) : ℝ) + 2 * (j : ℝ))) :
    let D : ℕ := max d 2
    let M : ℕ := D + 1
    let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    let S_comb : ℝ → ℝ := fun x ↦
      riemannThetaMoment x / riemannThetaPrefactor x -
        xiPrefactorRatioTwo x * (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))
    Real.log (riemannXiGamma (n + j) / riemannXiGamma n) -
        (xiCumulantA d n * (j : ℝ) - xiCumulantQ d n * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, xiCumulantG d i n * (j : ℝ) ^ i) =
      (((Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) - Real.log (Real.Gamma ((n : ℝ) + 1)) -
          (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) - Real.log (Real.Gamma (tn + 1))) -
          2 * (j : ℝ) * Real.log 2) -
        (Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
          ∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i)) +
      (Real.log (riemannThetaPrefactor (tn + 2 * (j : ℝ))) -
        Real.log (riemannThetaPrefactor tn) -
        ∑ i ∈ Finset.Icc 1 D,
          ((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn / (i.factorial : ℝ)) *
            (2 * (j : ℝ)) ^ i) +
      (Real.log (xiCombSmooth M (tn + 2 * (j : ℝ))) - Real.log (xiCombSmooth M tn) -
        ∑ i ∈ Finset.Icc 1 D,
          ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn / (i.factorial : ℝ)) *
            (2 * (j : ℝ)) ^ i) +
      (Real.log (S_comb (tn + 2 * (j : ℝ)) / xiCombSmooth M (tn + 2 * (j : ℝ))) -
        Real.log (S_comb tn / xiCombSmooth M tn))) := by
  intro D M tn S_comb
  have htnj_eq : ((2 * (n + j) - 2 : ℕ) : ℝ) = tn + 2 * (j : ℝ) := by
    dsimp [tn]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have htn_pos : 0 < tn := by dsimp [tn]; exact_mod_cast (by omega)
  have hS0_pos : 0 < S_comb tn := by
    have hg0 := riemannXiGamma_eq_comb_mul_prefactor (m := n) (by omega)
    have hgn := riemannXiGamma_pos n
    dsimp only at hg0
    have hp : 0 < (Real.Gamma ((n : ℝ) + 1) / (Real.Gamma (tn + 1) * (2 : ℝ) ^ (tn - 3))) *
        riemannThetaPrefactor tn :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos two_pos _)))
        (riemannThetaPrefactor_pos htn_pos)
    exact pos_of_mul_pos_right (hg0 ▸ hgn) hp.le
  have hSj_pos : 0 < S_comb (tn + 2 * (j : ℝ)) := by
    have hgj := riemannXiGamma_eq_comb_mul_prefactor (m := n + j) (by omega)
    have hgnj := riemannXiGamma_pos (n + j)
    dsimp only at hgj; rw [htnj_eq] at hgj
    have hp : 0 < (Real.Gamma (((n + j : ℕ) : ℝ) + 1) /
        (Real.Gamma (tn + 2 * (j : ℝ) + 1) * (2 : ℝ) ^ (tn + 2 * (j : ℝ) - 3))) *
        riemannThetaPrefactor (tn + 2 * (j : ℝ)) :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos two_pos _)))
        (riemannThetaPrefactor_pos (by positivity))
    exact pos_of_mul_pos_right (hgj ▸ hgnj) hp.le
  have hdecomp : Real.log (riemannXiGamma (n + j) / riemannXiGamma n) =
      (Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
        Real.log (Real.Gamma ((n : ℝ) + 1))) -
      (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) - Real.log (Real.Gamma (tn + 1))) -
      2 * (j : ℝ) * Real.log 2 +
      (Real.log (riemannThetaPrefactor (tn + 2 * (j : ℝ))) -
        Real.log (riemannThetaPrefactor tn)) +
      (Real.log (xiCombSmooth M (tn + 2 * (j : ℝ))) - Real.log (xiCombSmooth M tn)) +
      (Real.log (S_comb (tn + 2 * (j : ℝ)) / xiCombSmooth M (tn + 2 * (j : ℝ))) -
        Real.log (S_comb tn / xiCombSmooth M tn)) := by
    have hg0 := riemannXiGamma_eq_comb_mul_prefactor (m := n) (by omega)
    have hgj := riemannXiGamma_eq_comb_mul_prefactor (m := n + j) (by omega)
    dsimp only at hg0 hgj; rw [htnj_eq] at hgj
    have hGn : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hGnj : 0 < Real.Gamma (((n + j : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hGtn : 0 < Real.Gamma (tn + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hGtnj : 0 < Real.Gamma (tn + 2 * (j : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have h2tn : 0 < (2 : ℝ) ^ (tn - 3) := Real.rpow_pos_of_pos two_pos _
    have h2tnj : 0 < (2 : ℝ) ^ (tn + 2 * (j : ℝ) - 3) := Real.rpow_pos_of_pos two_pos _
    have hpre0 := riemannThetaPrefactor_pos htn_pos
    have hprej := riemannThetaPrefactor_pos (by positivity : 0 < tn + 2 * (j : ℝ))
    rw [Real.log_div (riemannXiGamma_pos (n + j)).ne' (riemannXiGamma_pos n).ne', hg0, hgj,
      Real.log_mul (mul_pos (div_pos hGnj (mul_pos hGtnj h2tnj)) hprej).ne' hSj_pos.ne',
      Real.log_mul (div_pos hGnj (mul_pos hGtnj h2tnj)).ne' hprej.ne',
      Real.log_div hGnj.ne' (mul_pos hGtnj h2tnj).ne', Real.log_mul hGtnj.ne' h2tnj.ne',
      Real.log_mul (mul_pos (div_pos hGn (mul_pos hGtn h2tn)) hpre0).ne' hS0_pos.ne',
      Real.log_mul (div_pos hGn (mul_pos hGtn h2tn)).ne' hpre0.ne',
      Real.log_div hGn.ne' (mul_pos hGtn h2tn).ne', Real.log_mul hGtn.ne' h2tn.ne',
      Real.log_rpow two_pos, Real.log_rpow two_pos,
      Real.log_div hSj_pos.ne' (by linarith), Real.log_div hS0_pos.ne' (by linarith),
      show ((n + j : ℕ) : ℝ) + 1 = (n : ℝ) + ((j : ℝ) + 1) by push_cast; ring,
      show tn + 2 * (j : ℝ) + 1 = tn + (2 * (j : ℝ) + 1) by ring]
    ring
  have hIcc_3D : Finset.Icc 3 D = Finset.Icc 3 d := by
    ext i; simp only [Finset.mem_Icc]; dsimp [D]; omega
  have hpoly_eq : Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
      (∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i) +
      (∑ i ∈ Finset.Icc 1 D,
        ((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn / (i.factorial : ℝ)) *
          (2 * (j : ℝ)) ^ i) +
      (∑ i ∈ Finset.Icc 1 D,
        ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn / (i.factorial : ℝ)) *
          (2 * (j : ℝ)) ^ i) =
      xiCumulantA d n * (j : ℝ) - xiCumulantQ d n * (j : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 3 d, xiCumulantG d i n * (j : ℝ) ^ i := by
    have hsad_sum : (∑ i ∈ Finset.Icc 1 D,
          ((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn / (i.factorial : ℝ)) *
            (2 * (j : ℝ)) ^ i) +
        (∑ i ∈ Finset.Icc 1 D,
          ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn / (i.factorial : ℝ)) *
            (2 * (j : ℝ)) ^ i) =
        ∑ i ∈ Finset.Icc 1 D, xiSaddleCumulant M i n * (j : ℝ) ^ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [xiSaddleCumulant]; rw [mul_pow]; ring
    rw [add_assoc (Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
        ∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i),
      hsad_sum, add_assoc (Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ)),
      ← Finset.sum_add_distrib]
    have hu12 : Finset.Icc 1 D = {1} ∪ ({2} ∪ Finset.Icc 3 D) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hu12, Finset.sum_union (by simp), Finset.sum_singleton,
      Finset.sum_union (by simp), Finset.sum_singleton, hIcc_3D]
    have hsum3 : ∑ i ∈ Finset.Icc 3 d,
          (xiStirlingCumulant D i n * (j : ℝ) ^ i + xiSaddleCumulant M i n * (j : ℝ) ^ i) =
        ∑ i ∈ Finset.Icc 3 d, xiCumulantG d i n * (j : ℝ) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [xiCumulantG]; ring
    rw [hsum3]
    dsimp only [xiCumulantA, xiCumulantQ]
    rw [show ((2 * n - 2 : ℕ) : ℝ) = tn from rfl]; ring
  rw [hdecomp, ← hpoly_eq]; ring

private lemma xiStirlingCumulant_remainder_le {D A_rem n j : ℕ} (hD2 : 2 ≤ D) (hj : j ≤ D)
    (hn4 : 4 ≤ n) {w_st C_st : ℝ} (hC_st : 0 ≤ C_st) (hnw : w_st ≤ (n : ℝ))
    (hst_app : ∀ w : ℝ, w_st ≤ w → ∀ a ∈ Set.Icc (1 : ℝ) (2 * (D : ℝ) + 1),
      0 < w + a ∧
        |Real.log (Real.Gamma (w + a)) - Real.stirlingAppellApprox D w a| ≤ C_st / w ^ (D + 1)) :
    let tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    let C_hd : ℝ := (|bShiftCoeff D (D + 1)| + |bShiftCoeff D (D + 1)| *
      (2 : ℝ) ^ (D + 1)) * (j : ℝ) ^ (D + 1)
    |(Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) - Real.log (Real.Gamma ((n : ℝ) + 1)) -
      (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) - Real.log (Real.Gamma (tn + 1))) -
      2 * (j : ℝ) * Real.log 2) -
      (Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
        ∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i)| ≤
      (4 * C_st + C_hd) * ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) := by
  intro tn C_hd
  obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
  have hL_pos := riemannThetaSaddleL_pos htn_pos
  have hDd : j ≤ D := hj
  have hst_id := stirlingAppellApprox_xi_diff_eq (D := D) (by omega) (n := n) (by omega) j
  dsimp only at hst_id
  -- Bound the four remainders
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hjD : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDd
  have hst_b1 := (hst_app (n : ℝ) hnw ((j : ℝ) + 1) ⟨by linarith, by linarith⟩).2
  have hst_b2 := (hst_app (n : ℝ) hnw 1 ⟨le_rfl, by linarith⟩).2
  have hst_b3 := (hst_app tn (hnw.trans htn_ge_n) (2 * (j : ℝ) + 1)
    ⟨by linarith, by linarith⟩).2
  have hst_b4 := (hst_app tn (hnw.trans htn_ge_n) 1 ⟨le_rfl, by linarith⟩).2
  have htn_powD : (n : ℝ) ^ D ≤ tn ^ D := pow_le_pow_left₀ hn_pos.le htn_ge_n D
  have htn_powD1 : (n : ℝ) ^ (D + 1) ≤ tn ^ (D + 1) :=
    pow_le_pow_left₀ hn_pos.le htn_ge_n (D + 1)
  have hpow_DD1 : (n : ℝ) ^ D ≤ (n : ℝ) ^ (D + 1) := pow_le_pow_right₀ hn1 (by omega)
  have hst_tot : |(Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
        Real.log (Real.Gamma ((n : ℝ) + 1)) -
        (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) - Real.log (Real.Gamma (tn + 1))) -
        2 * (j : ℝ) * Real.log 2) -
      (Real.log ((n : ℝ) / (4 * tn ^ 2)) * (j : ℝ) +
        ∑ i ∈ Finset.Icc 1 D, xiStirlingCumulant D i n * (j : ℝ) ^ i)| ≤
      (4 * C_st + C_hd) * ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) := by
    rw [← sub_eq_iff_eq_add.mpr hst_id]
    have h4 : |(Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
          Real.stirlingAppellApprox D (n : ℝ) ((j : ℝ) + 1)) -
        (Real.log (Real.Gamma ((n : ℝ) + 1)) - Real.stirlingAppellApprox D (n : ℝ) 1) -
        ((Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) -
            Real.stirlingAppellApprox D tn (2 * (j : ℝ) + 1)) -
          (Real.log (Real.Gamma (tn + 1)) - Real.stirlingAppellApprox D tn 1))| ≤
        4 * C_st / (n : ℝ) ^ D := by
      have h34 : C_st / tn ^ (D + 1) ≤ C_st / (n : ℝ) ^ D :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (hpow_DD1.trans htn_powD1)
      have h12 : C_st / (n : ℝ) ^ (D + 1) ≤ C_st / (n : ℝ) ^ D :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_DD1
      rw [mul_div_assoc]
      refine (abs_sub _ _).trans ?_
      linarith [abs_sub (Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
          Real.stirlingAppellApprox D (n : ℝ) ((j : ℝ) + 1))
        (Real.log (Real.Gamma ((n : ℝ) + 1)) - Real.stirlingAppellApprox D (n : ℝ) 1),
        abs_sub (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) -
          Real.stirlingAppellApprox D tn (2 * (j : ℝ) + 1))
        (Real.log (Real.Gamma (tn + 1)) - Real.stirlingAppellApprox D tn 1)]
    have hhd_b : |(bShiftCoeff D (D + 1) / (n : ℝ) ^ D -
          bShiftCoeff D (D + 1) * (2 : ℝ) ^ (D + 1) / tn ^ D) * (j : ℝ) ^ (D + 1)| ≤
        C_hd / (n : ℝ) ^ D := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) ^ (D + 1)),
        show C_hd / (n : ℝ) ^ D = ((|bShiftCoeff D (D + 1)| +
          |bShiftCoeff D (D + 1)| * (2 : ℝ) ^ (D + 1)) / (n : ℝ) ^ D) *
          (j : ℝ) ^ (D + 1) by dsimp [C_hd]; ring]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
      rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ D),
        abs_of_pos (by positivity : (0 : ℝ) < tn ^ D),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (D + 1)), add_div]
      exact add_le_add le_rfl
        (div_le_div_of_nonneg_left (by positivity) (by positivity) htn_powD)
    have hsplit_eq : (Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
          Real.log (Real.Gamma ((n : ℝ) + 1)) -
          (Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) - Real.log (Real.Gamma (tn + 1))) -
          2 * (j : ℝ) * Real.log 2) -
        ((Real.stirlingAppellApprox D (n : ℝ) ((j : ℝ) + 1) -
            Real.stirlingAppellApprox D (n : ℝ) 1 -
            (Real.stirlingAppellApprox D tn (2 * (j : ℝ) + 1) -
              Real.stirlingAppellApprox D tn 1) -
            2 * (j : ℝ) * Real.log 2) -
          (bShiftCoeff D (D + 1) / (n : ℝ) ^ D -
            bShiftCoeff D (D + 1) * (2 : ℝ) ^ (D + 1) / tn ^ D) * (j : ℝ) ^ (D + 1)) =
        ((Real.log (Real.Gamma ((n : ℝ) + ((j : ℝ) + 1))) -
            Real.stirlingAppellApprox D (n : ℝ) ((j : ℝ) + 1)) -
          (Real.log (Real.Gamma ((n : ℝ) + 1)) - Real.stirlingAppellApprox D (n : ℝ) 1) -
          ((Real.log (Real.Gamma (tn + (2 * (j : ℝ) + 1))) -
              Real.stirlingAppellApprox D tn (2 * (j : ℝ) + 1)) -
            (Real.log (Real.Gamma (tn + 1)) - Real.stirlingAppellApprox D tn 1))) +
        (bShiftCoeff D (D + 1) / (n : ℝ) ^ D -
          bShiftCoeff D (D + 1) * (2 : ℝ) ^ (D + 1) / tn ^ D) * (j : ℝ) ^ (D + 1) := by ring
    rw [hsplit_eq]
    have h1L : 1 ≤ (riemannThetaSaddleL tn + 1) ^ A_rem := one_le_pow₀ (by linarith)
    calc
      _ ≤ 4 * C_st / (n : ℝ) ^ D + C_hd / (n : ℝ) ^ D :=
          (abs_add_le _ _).trans (add_le_add h4 hhd_b)
      _ = (4 * C_st + C_hd) * (1 / (n : ℝ) ^ D) := by ring
      _ ≤ (4 * C_st + C_hd) * ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right h1L (by positivity))
            (by dsimp [C_hd]; positivity)
  exact hst_tot

private lemma isBigO_xiCumulantQ_sub_riemannXiDeltaSq (d : ℕ)
    {A_d2 A_c2 A_deg : ℕ} {C_c2 : ℝ} (hC_c2 : 0 ≤ C_c2)
    (hAd2 : A_d2 ≤ A_deg) (hAc2 : A_c2 ≤ A_deg)
    (hd2_O : (fun t : ℝ ↦ (deriv^[2] (fun u ↦ Real.log (riemannThetaPrefactor u))) t -
      1 / ((riemannThetaSaddleL t) ^ 2 * riemannThetaSaddleK t)) =O[atTop]
      (fun t : ℝ ↦ (riemannThetaSaddleL t + 1) ^ A_d2 / t ^ 2))
    (hc2_bd : ∀ᶠ t : ℝ in atTop,
      |(deriv^[2] (fun u ↦ Real.log (xiCombSmooth (max d 2 + 1) u))) t| ≤
        C_c2 * (riemannThetaSaddleL t + 1) ^ A_c2 * t ^ ((-1 : ℤ) - (2 : ℕ))) :
    (fun n : ℕ ↦ xiCumulantQ d n - riemannXiDeltaSq n) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2) := by
  let D : ℕ := max d 2
  have hD2 : 2 ≤ D := le_max_right d 2
  let M : ℕ := D + 1
  have hcast := tendsto_two_mul_sub_two_atTop
  obtain ⟨C_st2, hC_st2⟩ := Asymptotics.isBigO_iff.mp
    (isBigO_xiStirlingCumulant_two (D := D) (by omega))
  obtain ⟨C_d2, hC_d2⟩ := Asymptotics.isBigO_iff.mp hd2_O
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C_st2| + 2 * |C_d2| + 2 * C_c2, ?_⟩
  filter_upwards [eventually_ge_atTop 4, hC_st2, hcast.eventually hC_d2, hcast.eventually hc2_bd]
    with n hn4 hstx hd2x hc2x
  obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have hL_pos := riemannThetaSaddleL_pos htn_pos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hstx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg htn_pos.le 2))] at hd2x
  rw [show (-1 : ℤ) - ((2 : ℕ) : ℤ) = -(3 : ℤ) by omega, zpow_neg, zpow_ofNat] at hc2x
  have hb_st : |xiStirlingCumulant D 2 n + 1 / tn| ≤
      |C_st2| * ((riemannThetaSaddleL tn + 1) ^ A_deg / (n : ℝ) ^ 2) := by
    have h1 := hstx.trans (mul_le_mul_of_nonneg_right (le_abs_self C_st2) (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (one_le_pow₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1)) (by positivity))
      (abs_nonneg _))
  have hb_d2 : |2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
        2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)| ≤
      2 * |C_d2| * ((riemannThetaSaddleL tn + 1) ^ A_deg / (n : ℝ) ^ 2) := by
    rw [show 2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
        2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn) =
      2 * ((deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
        1 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hd2x.trans (mul_le_mul_of_nonneg_right (le_abs_self C_d2)
      (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg htn_pos.le 2)))
    have hLA : (riemannThetaSaddleL tn + 1) ^ A_d2 ≤ (riemannThetaSaddleL tn + 1) ^ A_deg :=
      pow_le_pow_right₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1)
        hAd2
    have hdiv := div_le_div₀ (pow_nonneg (by linarith) _) hLA (pow_pos hn_pos 2)
      (pow_le_pow_left₀ hn_pos.le htn_ge_n 2)
    nlinarith [abs_nonneg C_d2]
  have hb_c2 : |2 * (deriv^[2] (fun t ↦ Real.log (xiCombSmooth M t))) tn| ≤
      2 * C_c2 * ((riemannThetaSaddleL tn + 1) ^ A_deg / (n : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hLA : (riemannThetaSaddleL tn + 1) ^ A_c2 ≤ (riemannThetaSaddleL tn + 1) ^ A_deg :=
      pow_le_pow_right₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1)
        hAc2
    have htn3 : (n : ℝ) ^ 2 ≤ tn ^ 3 :=
      (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 3)).trans (pow_le_pow_left₀ hn_pos.le htn_ge_n 3)
    have hdiv : (riemannThetaSaddleL tn + 1) ^ A_c2 * (tn ^ 3)⁻¹ ≤
        (riemannThetaSaddleL tn + 1) ^ A_deg / (n : ℝ) ^ 2 := by
      rw [← div_eq_mul_inv]
      exact div_le_div₀ (pow_nonneg (by linarith) _) hLA (pow_pos hn_pos 2) htn3
    nlinarith
  have hq_id : xiCumulantQ d n - riemannXiDeltaSq n =
      -(xiStirlingCumulant D 2 n + 1 / tn) -
        (2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
          2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)) -
        2 * (deriv^[2] (fun t ↦ Real.log (xiCombSmooth M t))) tn := by
    dsimp only [xiCumulantQ, xiSaddleCumulant, tn]
    rw [riemannXiDeltaSq_def, show (2 : ℕ).factorial = 2 by rfl]
    dsimp only
    push_cast; ring
  rw [hq_id, Real.norm_eq_abs, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hn_pos.le 2))]
  have habs3 : |-(xiStirlingCumulant D 2 n + 1 / tn) -
        (2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
          2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)) -
        2 * (deriv^[2] (fun t ↦ Real.log (xiCombSmooth M t))) tn| ≤
      |xiStirlingCumulant D 2 n + 1 / tn| +
        |2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
          2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)| +
        |2 * (deriv^[2] (fun t ↦ Real.log (xiCombSmooth M t))) tn| := by
    refine (abs_sub _ _).trans ?_
    linarith [abs_sub (-(xiStirlingCumulant D 2 n + 1 / tn))
      (2 * (deriv^[2] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn -
        2 / ((riemannThetaSaddleL tn) ^ 2 * riemannThetaSaddleK tn)),
      abs_neg (xiStirlingCumulant D 2 n + 1 / tn)]
  linarith

private lemma isLittleO_xiCumulantG_ge_three (d : ℕ) :
    ∀ i ∈ Finset.Icc 3 d, xiCumulantG d i =o[atTop] fun n ↦ (riemannXiDelta n) ^ i := by
  let D : ℕ := max d 2
  have hDd : d ≤ D := le_max_left d 2
  let M : ℕ := D + 1
  obtain ⟨hpre_der, _, _, _, _⟩ := exists_taylor_log_riemannThetaPrefactor D (2 * (D : ℝ))
  obtain ⟨hcomb_der, _, _, _, _⟩ := exists_taylor_log_xiCombSmooth M D (2 * (D : ℝ))
  have hcast := tendsto_two_mul_sub_two_atTop
  intro i hi
  have hi3 := (Finset.mem_Icc.mp hi).1
  have hiD : i ≤ D := (Finset.mem_Icc.mp hi).2.trans hDd
  obtain ⟨A_pi, C_pi, hC_pi, hpi_bd⟩ := hpre_der i (Finset.mem_Icc.mpr ⟨by omega, hiD⟩)
  obtain ⟨A_ci, C_ci, hC_ci, hci_bd⟩ := hcomb_der i (Finset.mem_Icc.mpr ⟨by omega, hiD⟩)
  obtain ⟨C_sti, hC_sti⟩ := Asymptotics.isBigO_iff.mp (isBigO_xiStirlingCumulant_ge_three D hi3)
  set A_gi : ℕ := max A_pi A_ci
  have hgi_O : xiCumulantG d i =O[atTop]
      fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_gi /
        (n : ℝ) ^ (i - 1) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|C_sti| + (C_pi + C_ci) * (2 : ℝ) ^ i, ?_⟩
    filter_upwards [eventually_ge_atTop 4, hC_sti, hcast.eventually hpi_bd,
      hcast.eventually hci_bd] with n hn4 hstx hpix hcix
    obtain ⟨hn1, hn_pos, htn_ge_n, htn_pos⟩ := two_mul_sub_two_ge_cast hn4
    set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    have hL := riemannThetaSaddleL_pos htn_pos
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hstx
    rw [show (1 : ℤ) - (i : ℤ) = -(((i - 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast] at hpix
    rw [show (-1 : ℤ) - (i : ℤ) = -(((i + 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast] at hcix
    have hfac1 : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have hst_n : |xiStirlingCumulant D i n| ≤
        |C_sti| * ((riemannThetaSaddleL tn + 1) ^ A_gi / (n : ℝ) ^ (i - 1)) := by
      have h1 := hstx.trans (mul_le_mul_of_nonneg_right (le_abs_self C_sti) (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (one_le_pow₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1)) (by positivity))
        (abs_nonneg _))
    have hpi_n : |(deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn /
          (i.factorial : ℝ)| ≤
        C_pi * ((riemannThetaSaddleL tn + 1) ^ A_gi / (n : ℝ) ^ (i - 1)) := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (i.factorial : ℝ))]
      refine (div_le_self (abs_nonneg _) hfac1).trans (hpix.trans ?_)
      rw [← div_eq_mul_inv, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL tn + 1) _)
          (pow_le_pow_right₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1) (le_max_left _ _))
          (pow_pos hn_pos (i - 1)) (pow_le_pow_left₀ hn_pos.le htn_ge_n (i - 1))) hC_pi
    have hci_n : |(deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn / (i.factorial : ℝ)| ≤
        C_ci * ((riemannThetaSaddleL tn + 1) ^ A_gi / (n : ℝ) ^ (i - 1)) := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (i.factorial : ℝ))]
      refine (div_le_self (abs_nonneg _) hfac1).trans (hcix.trans ?_)
      rw [← div_eq_mul_inv, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (pow_nonneg (by linarith : 0 ≤ riemannThetaSaddleL tn + 1) _)
          (pow_le_pow_right₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1) (le_max_right _ _))
          (pow_pos hn_pos (i - 1)) ((pow_le_pow_right₀ hn1 (by omega : i - 1 ≤ i + 1)).trans
            (pow_le_pow_left₀ hn_pos.le htn_ge_n (i + 1)))) hC_ci
    have hsad_n : |xiSaddleCumulant M i n| ≤
        (C_pi + C_ci) * (2 : ℝ) ^ i *
          ((riemannThetaSaddleL tn + 1) ^ A_gi / (n : ℝ) ^ (i - 1)) := by
      dsimp [xiSaddleCumulant]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
      exact (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hpi_n hci_n))
        (by positivity)).trans_eq (by ring)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]
    exact (abs_add_le _ _).trans ((add_le_add hst_n hsad_n).trans_eq (by ring))
  exact hgi_O.trans_isLittleO
    (polylog_div_pow_isLittleO_riemannXiDelta_pow A_gi (i - 1) i (by omega))

private lemma isBigO_xiCumulantA_sub_riemannXiShiftA (d : ℕ)
    {A_c1 A_deg : ℕ} {C_c1 : ℝ} (hC_c1 : 0 ≤ C_c1) (hAc1 : A_c1 ≤ A_deg)
    (hc1_bd : ∀ᶠ t : ℝ in atTop,
      |(deriv^[1] (fun u ↦ Real.log (xiCombSmooth (max d 2 + 1) u))) t| ≤
        C_c1 * (riemannThetaSaddleL t + 1) ^ A_c1 * t ^ ((-1 : ℤ) - (1 : ℕ))) :
    (fun n : ℕ ↦ xiCumulantA d n - riemannXiShiftA n) =O[atTop]
      (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2) := by
  let D : ℕ := max d 2
  let M : ℕ := D + 1
  have hcast := tendsto_two_mul_sub_two_atTop
  have hst1 : xiStirlingCumulant D 1 =O[atTop]
      fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2 := by
    refine (isBigO_xiStirlingCumulant_one (by omega)).trans ?_
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hL := riemannThetaSaddleL_pos (show (0 : ℝ) < ((2 * n - 2 : ℕ) : ℝ) by
      exact_mod_cast (by omega))
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by linarith)) (by positivity)
  have hcm1 : (fun n : ℕ ↦ (deriv^[1] (fun t ↦ Real.log (xiCombSmooth M t)))
        ((2 * n - 2 : ℕ) : ℝ) * 2) =O[atTop]
      fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2 := by
    rw [Asymptotics.isBigO_iff]; refine ⟨2 * C_c1, ?_⟩
    filter_upwards [eventually_ge_atTop 4, hcast.eventually hc1_bd] with n hn4 hbx
    set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
    have htn_ge_n : (n : ℝ) ≤ tn := by
      dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast
      linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]
    have hL := riemannThetaSaddleL_pos (by linarith : 0 < tn)
    rw [show (-1 : ℤ) - ((1 : ℕ) : ℤ) = -(2 : ℤ) by omega, zpow_neg, zpow_ofNat] at hbx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]
    calc
      |(deriv^[1] (fun t ↦ Real.log (xiCombSmooth M t))) tn| * 2
        ≤ 2 * C_c1 * ((riemannThetaSaddleL tn + 1) ^ A_c1 / tn ^ 2) := by
          linarith [mul_le_mul_of_nonneg_right hbx zero_le_two,
            show (C_c1 * (riemannThetaSaddleL tn + 1) ^ A_c1 * (tn ^ 2)⁻¹) * 2 =
              2 * C_c1 * ((riemannThetaSaddleL tn + 1) ^ A_c1 / tn ^ 2) by ring]
      _ ≤ 2 * C_c1 * ((riemannThetaSaddleL tn + 1) ^ A_deg / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div₀ (pow_nonneg (by linarith) _)
              (pow_le_pow_right₀ (by linarith : 1 ≤ riemannThetaSaddleL tn + 1)
                hAc1)
              (by positivity) (pow_le_pow_left₀ hn_pos.le htn_ge_n 2)) (by positivity)
  refine (hst1.add hcm1).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 4] with n hn4
  set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
  have htn_pos : 0 < tn := by dsimp [tn]; exact_mod_cast (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega)
  have hL_pos := riemannThetaSaddleL_pos htn_pos
  dsimp only [xiCumulantA, xiSaddleCumulant]
  rw [Nat.factorial_one, Nat.cast_one, div_one, div_one, Function.iterate_one,
    (hasDerivAt_log_riemannThetaPrefactor htn_pos).deriv, xiLogPrefactorSlope_def,
    riemannXiShiftA_def]
  dsimp only [tn] at hL_pos ⊢
  rw [mul_div_right_comm (n : ℝ), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  ring

private lemma isLittleO_riemannXiGamma_log_shift_rem (d : ℕ) :
    ∀ j ≤ d,
      (fun n : ℕ ↦ Real.log (riemannXiGamma (n + j) / riemannXiGamma n) -
        (xiCumulantA d n * (j : ℝ) - xiCumulantQ d n * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, xiCumulantG d i n * (j : ℝ) ^ i)) =o[atTop]
        fun n ↦ (riemannXiDelta n) ^ d := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | _
  · refine Asymptotics.isLittleO_of_tendsto' (by
      filter_upwards [eventually_ge_atTop 7] with n hn7 h0
      exact absurd h0 (pow_pos (riemannXiDelta_pos hn7) d).ne') ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    rw [add_zero, div_self (riemannXiGamma_pos n).ne', Real.log_one, Nat.cast_zero, mul_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero, Finset.sum_eq_zero fun i hi ↦ by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), mul_zero]]
    simp
  · let D : ℕ := max d 2
    have hD2 : 2 ≤ D := le_max_right d 2
    have hDd : d ≤ D := le_max_left d 2
    let M : ℕ := D + 1
    obtain ⟨_, A_pre_rem, C_pre_rem, hC_pre_nn, hpre_rem⟩ :=
      exists_taylor_log_riemannThetaPrefactor D (2 * (D : ℝ))
    obtain ⟨_, A_comb_rem, C_comb_rem, hC_comb_nn, hcomb_rem⟩ :=
      exists_taylor_log_xiCombSmooth M D (2 * (D : ℝ))
    have hcast := tendsto_two_mul_sub_two_atTop
    obtain ⟨w_st, C_st, _, hC_st, hst_app⟩ :=
      Real.exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le D
        (isCompact_Icc (a := (1 : ℝ)) (b := 2 * (D : ℝ) + 1))
    obtain ⟨C_lrm, hC_lrm⟩ := Asymptotics.isBigO_iff.mp (isBigO_log_xiSaddleRatio_rem M j)
    have hcomb_gt := (tendsto_order.mp (tendsto_xiCombSmooth_one M)).1 (1 / 2) (by norm_num)
    have hcastj : Tendsto (fun n : ℕ ↦ ((2 * n - 2 : ℕ) : ℝ) + 2 * (j : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 * (j : ℝ)) hcast
    set A_rem : ℕ := max (max A_pre_rem A_comb_rem) (M + 1)
    have hO_tot : (fun n : ℕ ↦ Real.log (riemannXiGamma (n + j) / riemannXiGamma n) -
        (xiCumulantA d n * (j : ℝ) - xiCumulantQ d n * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, xiCumulantG d i n * (j : ℝ) ^ i)) =O[atTop]
        fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_rem / (n : ℝ) ^ D := by
      let C_hd : ℝ := (|bShiftCoeff D (D + 1)| + |bShiftCoeff D (D + 1)| *
        (2 : ℝ) ^ (D + 1)) * (j : ℝ) ^ (D + 1)
      let C_tay : ℝ := (C_pre_rem + C_comb_rem) * (2 * (j : ℝ)) ^ (D + 1)
      rw [Asymptotics.isBigO_iff]
      refine ⟨4 * C_st + C_hd + C_tay + |C_lrm|, ?_⟩
      filter_upwards [eventually_ge_atTop (Nat.ceil w_st + 4),
        hcast.eventually hpre_rem, hcast.eventually hcomb_rem, hC_lrm,
        hcast.eventually hcomb_gt, hcastj.eventually hcomb_gt]
        with n hn_w hpre_t hcomb_t hlrm_n hc0 hcj
      set tn : ℝ := ((2 * n - 2 : ℕ) : ℝ)
      have htnj_eq : ((2 * (n + j) - 2 : ℕ) : ℝ) = tn + 2 * (j : ℝ) := by
        dsimp [tn]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega)
      have hn_pos : (0 : ℝ) < n := by linarith
      have hnw : w_st ≤ (n : ℝ) := by
        have h1 : w_st ≤ (Nat.ceil w_st : ℝ) := Nat.le_ceil w_st
        have h2 : ((Nat.ceil w_st + 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn_w
        push_cast at h2; linarith
      have htn_ge_n : (n : ℝ) ≤ tn := by
        dsimp [tn]; rw [Nat.cast_sub (by omega)]; push_cast
        linarith [show (4 : ℝ) ≤ n by exact_mod_cast (show 4 ≤ n by omega)]
      have htn_pos : 0 < tn := by linarith
      have hL_pos := riemannThetaSaddleL_pos htn_pos
      set S_comb : ℝ → ℝ := fun x ↦
        riemannThetaMoment x / riemannThetaPrefactor x -
          xiPrefactorRatioTwo x * (riemannThetaMoment (x + 2) / riemannThetaPrefactor (x + 2))
      have hn4 : 4 ≤ n := by omega
      have hdecomp_eq := riemannXiGamma_log_ratio_decomp d hn4 hc0 hcj
      have htn_powD : (n : ℝ) ^ D ≤ tn ^ D := pow_le_pow_left₀ hn_pos.le htn_ge_n D
      have hst_tot := xiStirlingCumulant_remainder_le (A_rem := A_rem) hD2 (hj.trans hDd) hn4
        hC_st hnw hst_app
      have hjD : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast (hj.trans hDd)
      have htay_pre := hpre_t (2 * (j : ℝ)) ⟨by positivity, by linarith⟩
      have htay_comb := hcomb_t (2 * (j : ℝ)) ⟨by positivity, by linarith⟩
      rw [zpow_neg, zpow_natCast] at htay_pre
      rw [show (-2 : ℤ) - (D : ℤ) = -(((D + 2 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast]
        at htay_comb
      have htay_pre' : |Real.log (riemannThetaPrefactor (tn + 2 * (j : ℝ))) -
            Real.log (riemannThetaPrefactor tn) -
            ∑ i ∈ Finset.Icc 1 D,
              ((deriv^[i] (fun t ↦ Real.log (riemannThetaPrefactor t))) tn /
                (i.factorial : ℝ)) * (2 * (j : ℝ)) ^ i| ≤
          C_pre_rem * (2 * (j : ℝ)) ^ (D + 1) *
            ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) := by
        refine htay_pre.trans ?_
        rw [show C_pre_rem * (riemannThetaSaddleL tn + 1) ^ A_pre_rem * (tn ^ D)⁻¹ *
            (2 * (j : ℝ)) ^ (D + 1) =
          C_pre_rem * (2 * (j : ℝ)) ^ (D + 1) *
            ((riemannThetaSaddleL tn + 1) ^ A_pre_rem / tn ^ D) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity)
            (pow_le_pow_right₀ (by linarith) ((le_max_left _ _).trans (le_max_left _ _)))
            (by positivity) htn_powD) (by positivity)
      have htay_comb' : |Real.log (xiCombSmooth M (tn + 2 * (j : ℝ))) -
            Real.log (xiCombSmooth M tn) -
            ∑ i ∈ Finset.Icc 1 D,
              ((deriv^[i] (fun t ↦ Real.log (xiCombSmooth M t))) tn /
                (i.factorial : ℝ)) * (2 * (j : ℝ)) ^ i| ≤
          C_comb_rem * (2 * (j : ℝ)) ^ (D + 1) *
            ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) := by
        refine htay_comb.trans ?_
        rw [show C_comb_rem * (riemannThetaSaddleL tn + 1) ^ A_comb_rem * (tn ^ (D + 2))⁻¹ *
            (2 * (j : ℝ)) ^ (D + 1) =
          C_comb_rem * (2 * (j : ℝ)) ^ (D + 1) *
            ((riemannThetaSaddleL tn + 1) ^ A_comb_rem / tn ^ (D + 2)) by ring]
        have hpow_le : (n : ℝ) ^ D ≤ tn ^ (D + 2) :=
          (pow_le_pow_right₀ hn1 (by omega : D ≤ D + 2)).trans
            (pow_le_pow_left₀ hn_pos.le htn_ge_n (D + 2))
        exact mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity)
            (pow_le_pow_right₀ (by linarith) ((le_max_right _ _).trans (le_max_left _ _)))
            (by positivity) hpow_le) (by positivity)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hlrm_n
      have hlrm' : |Real.log (S_comb (tn + 2 * (j : ℝ)) / xiCombSmooth M (tn + 2 * (j : ℝ))) -
            Real.log (S_comb tn / xiCombSmooth M tn)| ≤
          |C_lrm| * ((riemannThetaSaddleL tn + 1) ^ A_rem / (n : ℝ) ^ D) := by
        have h1 := hlrm_n.trans (mul_le_mul_of_nonneg_right (le_abs_self C_lrm) (by positivity))
        have hpow_M : (n : ℝ) ^ D ≤ (n : ℝ) ^ (M + 1) :=
          pow_le_pow_right₀ hn1 (by dsimp [M]; omega)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity)
            (pow_le_pow_right₀ (by linarith) (le_max_right _ _)) (by positivity) hpow_M)
          (abs_nonneg _))
      rw [hdecomp_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      refine ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
        (add_le_add_left (abs_add_le _ _) _)) _)).trans ?_
      have hC_tay_eq : C_pre_rem * (2 * (j : ℝ)) ^ (D + 1) +
          C_comb_rem * (2 * (j : ℝ)) ^ (D + 1) = C_tay := by dsimp [C_tay]; ring
      linarith
    exact hO_tot.trans_isLittleO
      (polylog_div_pow_isLittleO_riemannXiDelta_pow A_rem D d (by omega))

private lemma exists_log_shift_riemannXiGamma_cumulants (d : ℕ) :
    ∃ (A_ex q_ex : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (A_deg : ℕ),
      (fun n : ℕ ↦ A_ex n - riemannXiShiftA n) =O[atTop]
        (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2) ∧
      (fun n : ℕ ↦ q_ex n - riemannXiDeltaSq n) =O[atTop]
        (fun n : ℕ ↦ (riemannThetaSaddleL ((2 * n - 2 : ℕ) : ℝ) + 1) ^ A_deg / (n : ℝ) ^ 2) ∧
      (∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (riemannXiDelta n) ^ i) ∧
      (∀ j ≤ d,
        (fun n : ℕ ↦ Real.log (riemannXiGamma (n + j) / riemannXiGamma n) -
          (A_ex n * (j : ℝ) - q_ex n * (j : ℝ) ^ 2 +
            ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i)) =o[atTop]
          fun n ↦ (riemannXiDelta n) ^ d) := by
  let D : ℕ := max d 2
  have hD2 : 2 ≤ D := le_max_right d 2
  have hDd : d ≤ D := le_max_left d 2
  let M : ℕ := D + 1
  obtain ⟨hcomb_der, _, _, _, _⟩ := exists_taylor_log_xiCombSmooth M D (2 * (D : ℝ))
  obtain ⟨A_d2, hd2_O⟩ := exists_isBigO_deriv2_log_riemannThetaPrefactor
  obtain ⟨A_c1, C_c1, hC_c1, hc1_bd⟩ := hcomb_der 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨A_c2, C_c2, hC_c2, hc2_bd⟩ := hcomb_der 2 (Finset.mem_Icc.mpr ⟨by omega, hD2⟩)
  set A_deg : ℕ := max A_c1 (max A_d2 A_c2)
  refine ⟨xiCumulantA d, xiCumulantQ d, xiCumulantG d, A_deg,
    isBigO_xiCumulantA_sub_riemannXiShiftA d hC_c1 (le_max_left _ _) hc1_bd,
    isBigO_xiCumulantQ_sub_riemannXiDeltaSq d hC_c2
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hd2_O hc2_bd,
    isLittleO_xiCumulantG_ge_three d,
    isLittleO_riemannXiGamma_log_shift_rem d⟩
/-! ### 3. Affine Perturbation Invariance for `Polynomial.renormalizedJensenPoly` -/

namespace Polynomial

private lemma tendsto_sum_range_real {ι : Type*} {l : Filter ι} (m : ℕ)
    {f : ℕ → ι → ℝ} {c : ℕ → ℝ}
    (h : ∀ i ∈ Finset.range m, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range m, f i n) l (𝓝 (∑ i ∈ Finset.range m, c i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    refine (ih fun i hi ↦ h i ?_).add (h m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
    exact Finset.mem_range_succ_iff.mpr (le_of_lt (Finset.mem_range.mp hi))

private lemma coeff_linear_pow (a b : ℝ) (m k : ℕ) :
    ((C a * X + C b) ^ m).coeff k =
      if k ∈ Finset.range (m + 1) then a ^ k * b ^ (m - k) * (m.choose k : ℝ) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      (((C a * X) ^ r * (C b) ^ (m - r) * (m.choose r : ℝ[X])).coeff k) =
        if r = k then a ^ r * b ^ (m - r) * (m.choose r : ℝ) else 0 := by
    intro r _
    rw [mul_pow, ← map_pow, ← map_pow, show (m.choose r : ℝ[X]) = C (m.choose r : ℝ) by simp]
    have hmon : C (a ^ r) * X ^ r * C (b ^ (m - r)) * C (m.choose r : ℝ) =
        monomial r (a ^ r * b ^ (m - r) * (m.choose r : ℝ)) := by
      rw [mul_right_comm (C (a ^ r)) (X ^ r), ← map_mul, mul_right_comm _ (X ^ r), ← map_mul,
        C_mul_X_pow_eq_monomial]
    rw [hmon, coeff_monomial_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma renormalizedJensenPoly_eq_scale_comp
    {α A₁ A₂ δ₁ δ₂ : ℕ → ℝ} (d n : ℕ)
    (hα : α n ≠ 0) (hδ₁ : δ₁ n ≠ 0) (hδ₂ : δ₂ n ≠ 0) :
    renormalizedJensenPoly α (fun m ↦ Real.exp (A₁ m)) δ₁ d n =
      C ((δ₂ n / δ₁ n) ^ d) *
        (renormalizedJensenPoly α (fun m ↦ Real.exp (A₂ m)) δ₂ d n).comp
          (C ((δ₁ n / δ₂ n) * Real.exp (A₂ n - A₁ n)) * X +
            C ((1 - Real.exp (A₂ n - A₁ n)) / δ₂ n)) := by
  set E₁ : ℝ := Real.exp (A₁ n)
  set E₂ : ℝ := Real.exp (A₂ n)
  have hE₁ : E₁ ≠ 0 := (Real.exp_pos _).ne'
  have hE₂ : E₂ ≠ 0 := (Real.exp_pos _).ne'
  have hexp_div : Real.exp (A₂ n - A₁ n) = E₂ / E₁ := Real.exp_sub (A₂ n) (A₁ n)
  set a : ℝ := (δ₁ n / δ₂ n) * Real.exp (A₂ n - A₁ n)
  set b : ℝ := (1 - Real.exp (A₂ n - A₁ n)) / δ₂ n
  rw [renormalizedJensenPoly_def, renormalizedJensenPoly_def, mul_comp, C_comp, ← mul_assoc,
    ← C_mul, comp_assoc]
  congr 1
  · congr 1
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow]
    field_simp [hα, hδ₁, hδ₂]
  · congr 1
    rw [sub_comp, mul_comp, C_comp, X_comp, C_comp]
    have ha : δ₂ n / E₂ * a = δ₁ n / E₁ := by
      dsimp [a]; rw [hexp_div]; field_simp [hE₁, hE₂, hδ₂]
    have hb : δ₂ n / E₂ * b - 1 / E₂ = -(1 / E₁) := by
      dsimp [b]; rw [hexp_div]; field_simp [hE₁, hE₂, hδ₂]; ring
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul, add_sub_assoc, ← map_sub, ha, hb, map_neg,
      ← sub_eq_add_neg]

/-- **Affine-Perturbation Invariance for `renormalizedJensenPoly`**:
If `renormalizedJensenPoly α (exp ∘ A₂) δ₂ d n` converges coefficientwise to a polynomial `Q` of
degree `≤ d`, with `δ₂ / δ₁ → 1`, `δ₁ → 0`, and `A₂ - A₁ = o(δ₁)`, then
`renormalizedJensenPoly α (exp ∘ A₁) δ₁ d n` also converges coefficientwise to `Q`. -/
theorem tendsto_coeff_renormalizedJensenPoly_of_perturbation
    {α A₁ A₂ δ₁ δ₂ : ℕ → ℝ} {Q : ℝ[X]} {d : ℕ}
    (hQ : Q.natDegree ≤ d)
    (hα : ∀ᶠ n in atTop, α n ≠ 0)
    (hδ₁ : ∀ᶠ n in atTop, δ₁ n ≠ 0)
    (hδ₂ : ∀ᶠ n in atTop, δ₂ n ≠ 0)
    (hδ₁_lim : Tendsto δ₁ atTop (𝓝 0))
    (hδ_rat : Tendsto (fun n ↦ δ₂ n / δ₁ n) atTop (𝓝 1))
    (hA_diff : (fun n ↦ A₂ n - A₁ n) =o[atTop] δ₁)
    (hcoeff : ∀ k : ℕ,
      Tendsto (fun n ↦ (renormalizedJensenPoly α (fun m ↦ Real.exp (A₂ m)) δ₂ d n).coeff k)
        atTop (𝓝 (Q.coeff k))) (k : ℕ) :
    Tendsto (fun n ↦ (renormalizedJensenPoly α (fun m ↦ Real.exp (A₁ m)) δ₁ d n).coeff k)
      atTop (𝓝 (Q.coeff k)) := by
  have hA_zero : Tendsto (fun n ↦ A₂ n - A₁ n) atTop (𝓝 0) := by
    have h1 := hA_diff.tendsto_div_nhds_zero
    have hm := h1.mul hδ₁_lim
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [hδ₁] with n hn
    exact div_mul_cancel₀ _ hn
  have hexp_one : Tendsto (fun n ↦ Real.exp (A₂ n - A₁ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hA_zero
  have hrat_inv : Tendsto (fun n ↦ δ₁ n / δ₂ n) atTop (𝓝 1) := by
    have hi := hδ_rat.inv₀ one_ne_zero
    rw [inv_one] at hi
    exact hi.congr (fun n ↦ inv_div (δ₂ n) (δ₁ n))
  set a : ℕ → ℝ := fun n ↦ (δ₁ n / δ₂ n) * Real.exp (A₂ n - A₁ n)
  set b : ℕ → ℝ := fun n ↦ (1 - Real.exp (A₂ n - A₁ n)) / δ₂ n
  have ha_lim : Tendsto a atTop (𝓝 1) := by simpa using hrat_inv.mul hexp_one
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hAd1 := hA_diff.tendsto_div_nhds_zero
    have hmul0 : Tendsto (fun n ↦ (A₂ n - A₁ n) / δ₁ n * (δ₁ n / δ₂ n)) atTop (𝓝 0) := by
      simpa using hAd1.mul hrat_inv
    have hAd2_raw : Tendsto (fun n ↦ (A₂ n - A₁ n) / δ₂ n) atTop (𝓝 0) := by
      refine hmul0.congr' ?_
      filter_upwards [hδ₁] with n hn
      field_simp [hn]
    have hAd2 : Tendsto (fun n ↦ |(A₂ n - A₁ n) / δ₂ n|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp hAd2_raw
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hAd2.const_mul (2 : ℝ)))
    have hA_abs : Tendsto (fun n ↦ |A₂ n - A₁ n|) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.comp hA_zero
    have hA_le1 : ∀ᶠ n in atTop, |A₂ n - A₁ n| ≤ 1 := by
      filter_upwards [(tendsto_order.mp hA_abs).2 1 one_pos] with n hn
      exact hn.le
    filter_upwards [hA_le1] with n hn1
    rw [Real.norm_eq_abs]
    dsimp only [b]
    rw [abs_div, abs_sub_comm, abs_div]
    exact (div_le_div_of_nonneg_right (Real.abs_exp_sub_one_le hn1) (abs_nonneg _)).trans_eq
      (mul_div_assoc 2 _ _)
  set P₂ : ℕ → ℝ[X] := fun n ↦ renormalizedJensenPoly α (fun m ↦ Real.exp (A₂ m)) δ₂ d n
  have hlin_lim : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ ((C (a n) * (X : ℝ[X]) + C (b n)) ^ m).coeff k) atTop
        (𝓝 (if m = k then (1 : ℝ) else 0)) := by
    intro m
    have heq : (fun n : ℕ ↦ ((C (a n) * (X : ℝ[X]) + C (b n)) ^ m).coeff k) =
        fun n : ℕ ↦ if k ∈ Finset.range (m + 1) then
          (a n) ^ k * (b n) ^ (m - k) * (m.choose k : ℝ) else 0 :=
      _root_.funext fun n ↦ coeff_linear_pow (a n) (b n) m k
    rw [heq]
    by_cases hkm : k ≤ m
    · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte]
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        simpa using ha_lim.pow k
      · have hne : m ≠ k := hlt.ne'
        simp only [hne, ↓reduceIte]
        have hb_pow : Tendsto (fun n ↦ (b n) ^ (m - k)) atTop (𝓝 0) := by
          simpa [zero_pow (by omega : m - k ≠ 0)] using hb_lim.pow (m - k)
        simpa using ((ha_lim.pow k).mul hb_pow).mul_const (m.choose k : ℝ)
    · have hnmem : k ∉ Finset.range (m + 1) := by simp only [Finset.mem_range]; omega
      have hne : m ≠ k := by omega
      simp only [hnmem, hne, ↓reduceIte]
      exact tendsto_const_nhds
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ (δ₂ n / δ₁ n) ^ d *
        ∑ m ∈ Finset.range (d + 1),
          (P₂ n).coeff m * ((C (a n) * (X : ℝ[X]) + C (b n)) ^ m).coeff k) atTop
      (𝓝 ((1 : ℝ) ^ d * ∑ m ∈ Finset.range (d + 1),
        Q.coeff m * (if m = k then (1 : ℝ) else 0))) :=
    (hδ_rat.pow d).mul (tendsto_sum_range_real (d + 1) fun m _ ↦ (hcoeff m).mul (hlin_lim m))
  have hrhs : (1 : ℝ) ^ d * ∑ m ∈ Finset.range (d + 1),
      Q.coeff m * (if m = k then (1 : ℝ) else 0) = Q.coeff k := by
    rw [one_pow, one_mul]
    have hite : ∀ m ∈ Finset.range (d + 1),
        Q.coeff m * (if m = k then (1 : ℝ) else 0) = if m = k then Q.coeff m else 0 :=
      fun _ _ ↦ by split_ifs <;> ring
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · symm
      exact coeff_eq_zero_of_natDegree_lt
        (hQ.trans_lt (by simp only [Finset.mem_range] at hk; omega))
  rw [hrhs] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [hα, hδ₁, hδ₂] with n hαn hδ₁n hδ₂n
  rw [renormalizedJensenPoly_eq_scale_comp (A₂ := A₂) (δ₂ := δ₂) d n hαn hδ₁n hδ₂n, coeff_C_mul]
  congr 1
  change (∑ m ∈ Finset.range (d + 1), (P₂ n).coeff m * ((C (a n) * X + C (b n)) ^ m).coeff k) =
    ((P₂ n).comp (C (a n) * X + C (b n))).coeff k
  have hdeg : (P₂ n).natDegree < d + 1 :=
    Nat.lt_succ_of_le (natDegree_renormalizedJensenPoly_le α (fun m ↦ Real.exp (A₂ m)) δ₂ d n)
  conv_rhs => rw [as_sum_range' (P₂ n) (d + 1) hdeg]
  rw [sum_comp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]

end Polynomial

/-! ### 4. Hermite Limit and Eventual Hyperbolicity for `riemannXiGamma` -/

/-- **Coefficientwise Hermite Convergence for Riemann Xi Jensen Polynomials**:
For every degree $d \ge 1$ and every $k \in \mathbb{N}$, the $k$-th coefficient of the renormalized
Jensen polynomial of `riemannXiGamma` (normalized by `riemannXiShiftA` and `riemannXiDelta`)
converges to `(Polynomial.jensenHermite d).coeff k` as $n \to \infty$. -/
theorem tendsto_coeff_renormalizedJensenPoly_riemannXiGamma {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.renormalizedJensenPoly riemannXiGamma
          (fun m ↦ Real.exp (riemannXiShiftA m)) riemannXiDelta d n).coeff k)
      atTop (𝓝 ((Polynomial.jensenHermite d).coeff k)) := by
  obtain ⟨A_ex, q_ex, g, A_deg, hA_O, hq_O, hg_o, hlog_o⟩ :=
    exists_log_shift_riemannXiGamma_cumulants d
  let δ_ex : ℕ → ℝ := fun n ↦ Real.sqrt (q_ex n)
  have hq_diff_o : (fun n ↦ q_ex n - riemannXiDeltaSq n) =o[atTop]
      fun n ↦ (riemannXiDelta n) ^ 2 :=
    hq_O.trans_isLittleO (polylog_div_pow_isLittleO_riemannXiDelta_pow A_deg 2 2 (by omega))
  have hq_rat : Tendsto (fun n ↦ q_ex n / (riemannXiDelta n) ^ 2) atTop (𝓝 1) := by
    have h0 := hq_diff_o.tendsto_div_nhds_zero
    have h1 := h0.add_const (1 : ℝ)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 7] with n hn7
    have hpos := riemannXiDeltaSq_pos hn7
    have hd_pos := riemannXiDelta_pos hn7
    rw [div_add_one (pow_ne_zero 2 hd_pos.ne'), riemannXiDelta_def, Real.sq_sqrt hpos.le]
    ring_nf
  have hδ_rat : Tendsto (fun n ↦ δ_ex n / riemannXiDelta n) atTop (𝓝 1) := by
    have hs := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hq_rat
    rw [Function.comp_def, Real.sqrt_one] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 7] with n hn7
    have hd_pos := riemannXiDelta_pos hn7
    dsimp [δ_ex]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hd_pos.le]
  have hδ_ex_pos : ∀ᶠ n in atTop, 0 < δ_ex n := by
    filter_upwards [eventually_ge_atTop 7, (tendsto_order.mp hδ_rat).1 (1 / 2) (by norm_num)]
      with n hn7 hgt
    have hd_pos := riemannXiDelta_pos hn7
    have hdiv := (lt_div_iff₀ hd_pos).mp hgt
    linarith
  have hδ_ex_lim : Tendsto δ_ex atTop (𝓝 0) := by
    have hm := hδ_rat.mul tendsto_riemannXiDelta_zero
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 7] with n hn7
    exact div_mul_cancel₀ _ (riemannXiDelta_pos hn7).ne'
  have hδ_inv_bdd : (fun n ↦ riemannXiDelta n / δ_ex n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hi := hδ_rat.inv₀ one_ne_zero
    rw [inv_one] at hi
    have hi' := hi.congr (fun n ↦ inv_div (δ_ex n) (riemannXiDelta n))
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [(tendsto_order.mp hi').1 0 one_pos,
      (tendsto_order.mp hi').2 2 (by norm_num)] with n hlo hhi
    rw [Real.norm_of_nonneg hlo.le, norm_one, mul_one]
    exact hhi.le
  have hg_ex : ∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ_ex n) ^ i := by
    intro i hi
    have hpow_O : (fun n ↦ (riemannXiDelta n) ^ i) =O[atTop] fun n ↦ (δ_ex n) ^ i := by
      have hp := hδ_inv_bdd.pow i
      simp only [one_pow] at hp
      have hm := hp.mul (Asymptotics.isBigO_refl (fun n ↦ (δ_ex n) ^ i) atTop)
      simp only [one_mul] at hm
      refine hm.congr' ?_ EventuallyEq.rfl
      filter_upwards [hδ_ex_pos] with n hpos
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hpos.ne')]
    exact (hg_o i hi).trans_isBigO hpow_O
  have hlog_ex : ∀ j ≤ d,
      (fun n ↦ Real.log (riemannXiGamma (n + j) / riemannXiGamma n) -
        (A_ex n * (j : ℝ) - (δ_ex n) ^ 2 * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        fun n ↦ (δ_ex n) ^ d := by
    intro j hj
    have hpow_O : (fun n ↦ (riemannXiDelta n) ^ d) =O[atTop] fun n ↦ (δ_ex n) ^ d := by
      have hp := hδ_inv_bdd.pow d
      simp only [one_pow] at hp
      have hm := hp.mul (Asymptotics.isBigO_refl (fun n ↦ (δ_ex n) ^ d) atTop)
      simp only [one_mul] at hm
      refine hm.congr' ?_ EventuallyEq.rfl
      filter_upwards [hδ_ex_pos] with n hpos
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hpos.ne')]
    refine ((hlog_o j hj).trans_isBigO hpow_O).congr' ?_ EventuallyEq.rfl
    filter_upwards [hδ_ex_pos] with n hpos
    have hq_nn : 0 ≤ q_ex n := by
      by_contra hlt
      have hneg : q_ex n < 0 := not_le.mp hlt
      have : δ_ex n = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith
    dsimp [δ_ex]; rw [Real.sq_sqrt hq_nn]
  have hcoeff_ex := Polynomial.tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift
    hd (Eventually.of_forall riemannXiGamma_pos) hδ_ex_pos hδ_ex_lim hg_ex hlog_ex
  have hA_o : (fun n ↦ A_ex n - riemannXiShiftA n) =o[atTop] riemannXiDelta := by
    simpa [pow_one] using hA_O.trans_isLittleO
      (polylog_div_pow_isLittleO_riemannXiDelta_pow A_deg 2 1 (by omega))
  exact Polynomial.tendsto_coeff_renormalizedJensenPoly_of_perturbation
    (Polynomial.natDegree_jensenHermite d).le
    (Eventually.of_forall fun n ↦ (riemannXiGamma_pos n).ne')
    ((eventually_ge_atTop 7).mono fun _ hn7 ↦ (riemannXiDelta_pos hn7).ne')
    (hδ_ex_pos.mono fun _ hp ↦ hp.ne')
    tendsto_riemannXiDelta_zero hδ_rat hA_o hcoeff_ex k

/-- **Uniform Hermite Convergence on Compacts for Riemann Xi Jensen Polynomials**:
For every degree $d \ge 1$ and every compact subset $K \subseteq \mathbb{R}$, the renormalized
Jensen polynomials of `riemannXiGamma` converge uniformly on $K$ to `Polynomial.jensenHermite d`. -/
theorem tendstoUniformlyOn_renormalizedJensenPoly_riemannXiGamma {d : ℕ} (hd : 1 ≤ d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (Polynomial.renormalizedJensenPoly riemannXiGamma
          (fun m ↦ Real.exp (riemannXiShiftA m)) riemannXiDelta d n).eval x)
      (fun x : ℝ ↦ (Polynomial.jensenHermite d).eval x) atTop K :=
  Polynomial.tendstoUniformlyOn_eval_of_tendsto_coeff_real
    (fun n ↦ Polynomial.natDegree_renormalizedJensenPoly_le riemannXiGamma
      (fun m ↦ Real.exp (riemannXiShiftA m)) riemannXiDelta d n)
    (Polynomial.natDegree_jensenHermite d).le
    (fun k _ ↦ tendsto_coeff_renormalizedJensenPoly_riemannXiGamma hd k) hK

/-- **Eventual Hyperbolicity of Riemann Xi Jensen Polynomials**:
For every degree $d \ge 1$, the Jensen polynomials `Polynomial.jensenPoly riemannXiGamma d n` are
hyperbolic for all sufficiently large shifts $n$. -/
theorem eventually_isHyperbolic_jensenPoly_riemannXiGamma {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (Polynomial.jensenPoly riemannXiGamma d n).IsHyperbolic := by
  have hev_ren := Polynomial.eventually_isHyperbolic_of_tendsto_coeff
    (Polynomial.isHyperbolic_jensenHermite d) (Polynomial.natDegree_jensenHermite d)
    (Polynomial.separable_jensenHermite d)
    (Eventually.of_forall fun n ↦
      Polynomial.natDegree_renormalizedJensenPoly_le riemannXiGamma
        (fun m ↦ Real.exp (riemannXiShiftA m)) riemannXiDelta d n)
    (fun k _ ↦ tendsto_coeff_renormalizedJensenPoly_riemannXiGamma hd k)
  filter_upwards [hev_ren, eventually_ge_atTop 7] with n hn hn7
  exact (Polynomial.isHyperbolic_renormalizedJensenPoly_iff
    (riemannXiGamma_pos n).ne' (Real.exp_pos (riemannXiShiftA n)).ne'
    (riemannXiDelta_pos hn7).ne').mp hn.1

end
