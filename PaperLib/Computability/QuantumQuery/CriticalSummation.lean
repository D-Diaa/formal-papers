module

public import PaperLib.Computability.QuantumQuery.SummationUpper

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Critical $L_2$ Discrete Quantum Summation Upper Bound

This module proves Heinrich's critical $p = 2$ quantum query error upper bound for normalized
arithmetic mean summation `meanSum` on the discrete $L_2$ unit ball `discreteLpBall 2`
(Heinrich 2003), complementing the $2 < p \le \infty$ bound in
`PaperLib.Computability.QuantumQuery.SummationUpper` and the $1 \le p < 2$ bound in
`PaperLib.Computability.QuantumQuery.SubquadraticSummation`.

## Main declarations

- `QuantumQuery.minQueryErrorStd_meanSum_discreteLpBall_two_le`:
  $O(n^{-1} \lambda(n, |\iota|)^{3/2} \log_2 \lambda(n, |\iota|))$ quantum summation upper bound
  for $p = 2$ and $2 < n \le |\iota|$.
-/

section

open scoped ENNReal

namespace QuantumQuery

/-! ### Elementary analytic helpers -/

section AnalyticHelpers

private lemma exp_neg_24_div_8_le : Real.exp (-(24 : ℝ) / 8) ≤ 1 / 16 := by
  rw [show -(24 : ℝ) / 8 = -3 by norm_num, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  nlinarith

private lemma sum_Icc_one_sub_eq_sum_range (K : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, g (K - k) = ∑ d ∈ Finset.range K, g d :=
  Finset.sum_bij (fun k _ ↦ K - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
    (fun d hd ↦ ⟨K - d,
      Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hd; omega, by omega⟩,
      by have := Finset.mem_range.mp hd; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ j ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := by linarith
  rw [geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
  calc (1 - q ^ m) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 m]) (le_of_lt h1q)
    _ = (1 - q)⁻¹ := one_div _

private lemma logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  rw [Real.logb]
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases le_or_gt (Real.log x) 0 with hle | hgt
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hle (by linarith)) (le_of_lt hx)
  · calc Real.log x / Real.log 2 ≤ Real.log x / (1 / 2) :=
          div_le_div_of_nonneg_left (le_of_lt hgt) (by norm_num) hln2
      _ = 2 * Real.log x := by ring
      _ ≤ x := by
          have hy := Real.log_le_sub_one_of_pos (half_pos hx)
          rw [Real.log_div (ne_of_gt hx) (by norm_num)] at hy
          have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
          linarith

end AnalyticHelpers

/-! ### Critical $L_2$ upper bound -/

section RegimeTwo

/-- Lower bounds on `summationLambda n N` when `2 < n ≤ N`:
`3 ≤ summationLambda n N`, `1 ≤ Real.logb 2 (summationLambda n N)`, and
`1 ≤ Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ))`. -/
private lemma three_le_summationLambda {n N : ℕ} (hn : 2 < n) (hnN : n ≤ N) :
    3 ≤ summationLambda n N ∧ 1 ≤ Real.logb 2 (summationLambda n N) ∧
      1 ≤ Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiv_ge1 : (1 : ℝ) ≤ (N : ℝ) / n :=
    (one_le_div hn_pos).mpr (by exact_mod_cast hnN)
  have hlog1 : 0 ≤ Real.logb 2 ((N : ℝ) / n) := Real.logb_nonneg (by norm_num) hdiv_ge1
  have hn1_ge4 : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ n + 1 by omega)
  have hlog_n1 : 2 ≤ Real.logb 2 ((n + 1 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4).trans_le hn1_ge4
  have hloglog : 1 ≤ Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    exact (Real.rpow_one 2).trans_le hlog_n1
  have hlam : 3 ≤ summationLambda n N := by rw [summationLambda_def]; linarith
  refine ⟨hlam, ?_, hloglog⟩
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  norm_num; linarith

/-- Dyadic shell ceiling `K = max 1 ⌈log₂ B⌉₊` for `2 ≤ B`:
`1 ≤ K`, `B ≤ 2^K`, `2^K ≤ 2 * B`, and `(K : ℝ) ≤ log₂ B + 1`. -/
private lemma dyadic_ceil_bounds {B : ℝ} (hB2 : 2 ≤ B) :
    let K := max 1 (Nat.ceil (Real.logb 2 B))
    1 ≤ K ∧ B ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 2 * B ∧ (K : ℝ) ≤ Real.logb 2 B + 1 := by
  intro K
  have hlog1 : 1 ≤ Real.logb 2 B := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; exact hB2
  have hK_eq : K = Nat.ceil (Real.logb 2 B) := max_eq_right (Nat.ceil_pos.mpr (by linarith))
  have hK_ge : Real.logb 2 B ≤ K := hK_eq ▸ Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ Real.logb 2 B + 1 := hK_eq ▸ (Nat.ceil_lt_add_one (by linarith)).le
  have hB_le : B ≤ (2 : ℝ) ^ K := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]; exact hK_ge
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * B := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 B + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hK_le
      _ = 2 * B := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm,
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  exact ⟨le_max_left _ _, hB_le, h2K_le, hK_le⟩

/-- Uniform Chernoff repetition schedule `ν = 40 + 8 * ⌈log₂ K⌉₊` across shells `1..K`:
`1 ≤ ν`, `2 * ∑ k ∈ Icc 1 K, exp (-ν / 8) ≤ 1 / 16`, and `(ν : ℝ) ≤ 56 * K`. -/
private lemma uniform_shell_chernoff_le {K : ℕ} (hK1 : 1 ≤ K) :
    let ν := 40 + 8 * Nat.ceil (Real.logb 2 (K : ℝ))
    1 ≤ ν ∧
    (ν : ℝ) ≤ 56 * (K : ℝ) ∧
    Real.exp (-(24 : ℝ) / 8) + Real.exp (-(24 : ℝ) / 8) +
      2 * ∑ _ ∈ Finset.Icc 1 K, Real.exp (-(ν : ℝ) / 8) ≤ 1 / 4 := by
  intro ν
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hν_ge1 : 1 ≤ ν := by dsimp [ν]; omega
  have hlog_le_K : Real.logb 2 (K : ℝ) ≤ K := logb_two_le_self hK_pos
  have hlogK_nn : 0 ≤ Real.logb 2 (K : ℝ) := Real.logb_nonneg (by norm_num) hK_ge1
  have hceil_lt : (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) ≤ Real.logb 2 (K : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hlogK_nn).le
  have hν_le_56K : (ν : ℝ) ≤ 56 * (K : ℝ) := by
    have hνR : (ν : ℝ) = 40 + 8 * (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) := by
      dsimp [ν]; push_cast; ring
    linarith
  have hK_le_2ceil : (K : ℝ) ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 (K : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hK_pos]
    exact Nat.le_ceil _
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2_le_exp : (K : ℝ) ≤ Real.exp (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) := by
    rw [show (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) = (Nat.ceil (Real.logb 2 (K : ℝ)) : ℕ) * (1 : ℝ)
      by ring, Real.exp_nat_mul]
    exact hK_le_2ceil.trans (pow_le_pow_left₀ (by norm_num) he1 _)
  have he5 : Real.exp (-5 : ℝ) ≤ 1 / 32 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
    have he1' : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have he4 : (49 : ℝ) ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    have h5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h32 : (1 / 32 : ℝ)⁻¹ = 32 := by norm_num
    rw [h32]; nlinarith
  have hexp_ν : (K : ℝ) * Real.exp (-(ν : ℝ) / 8) ≤ 1 / 32 := by
    have hrew : -(ν : ℝ) / 8 = -5 + -(Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) := by
      dsimp [ν]; push_cast; ring
    rw [hrew, Real.exp_add, Real.exp_neg (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ)]
    calc (K : ℝ) * (Real.exp (-5 : ℝ) * (Real.exp (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ))⁻¹)
        = Real.exp (-5 : ℝ) *
            ((K : ℝ) * (Real.exp (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ))⁻¹) := by ring
      _ ≤ Real.exp (-5 : ℝ) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact h2_le_exp
      _ = Real.exp (-5 : ℝ) := mul_one _
      _ ≤ 1 / 32 := he5
  have hcard : ((Finset.Icc 1 K).card : ℝ) ≤ K := by
    have hc : (Finset.Icc 1 K).card ≤ K := by simp
    exact_mod_cast hc
  have hsum : 2 * ∑ _ ∈ Finset.Icc 1 K, Real.exp (-(ν : ℝ) / 8) ≤ 1 / 16 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hle := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg (-(ν : ℝ) / 8))
    linarith
  exact ⟨hν_ge1, hν_le_56K, by linarith [exp_neg_24_div_8_le]⟩

/-- Cauchy–Schwarz bound across `K` shells for $L_2$:
`∑ k ∈ Icc 1 K, (√(2^k meanSum(shellPos k ∘ g)) + √(2^k meanSum(shellNeg k ∘ g))) ≤ 8 √K`. -/
private lemma l2_cauchy_schwarz_shells {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℕ) (g : ι → ℝ) (hmom : (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |g x| ^ 2 ≤ 4) :
    ∑ k ∈ Finset.Icc 1 K,
        (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (g x))) +
         Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (g x)))) ≤
      8 * Real.sqrt K := by
  have hpos_nn : ∀ k, 0 ≤ meanSum (fun x : ι ↦ shellPos k (g x)) := fun k ↦ by
    rw [meanSum_def]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ ↦ (shellPos_mem (g x)).1)
  have hneg_nn : ∀ k, 0 ≤ meanSum (fun x : ι ↦ shellNeg k (g x)) := fun k ↦ by
    rw [meanSum_def]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun x _ ↦ (shellNeg_mem (g x)).1)
  have hcs_pos := Real.sum_sqrt_mul_sqrt_le (Finset.Icc 1 K) (f := fun _ ↦ (1 : ℝ))
    (g := fun k ↦ (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (g x)))
    (fun _ ↦ zero_le_one) (fun k ↦ mul_nonneg (by positivity) (hpos_nn k))
  have hcs_neg := Real.sum_sqrt_mul_sqrt_le (Finset.Icc 1 K) (f := fun _ ↦ (1 : ℝ))
    (g := fun k ↦ (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (g x)))
    (fun _ ↦ zero_le_one) (fun k ↦ mul_nonneg (by positivity) (hneg_nn k))
  simp only [Real.sqrt_one, one_mul] at hcs_pos hcs_neg
  have hsum1 : ∑ _ ∈ Finset.Icc 1 K, (1 : ℝ) = K := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : (Finset.Icc 1 K).card = K := by simp
    exact_mod_cast hc
  rw [hsum1] at hcs_pos hcs_neg
  have hl2_tot : ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * (meanSum (fun x ↦ shellPos k (g x)) + meanSum (fun x ↦ shellNeg k (g x))) ≤
      16 :=
    (sum_two_pow_mul_meanSum_shells_l2_le_of_sum_le K hmom).trans_eq (by norm_num)
  have hpos_le16 : ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (g x)) ≤ 16 := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hl2_tot
    rw [mul_add]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (hneg_nn k)]
  have hneg_le16 : ∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (g x)) ≤ 16 := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hl2_tot
    rw [mul_add]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) (hpos_nn k)]
  have hsq16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsp4 : Real.sqrt (∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (g x))) ≤ 4 :=
    (Real.sqrt_le_sqrt hpos_le16).trans_eq hsq16
  have hsn4 : Real.sqrt (∑ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (g x))) ≤ 4 :=
    (Real.sqrt_le_sqrt hneg_le16).trans_eq hsq16
  rw [Finset.sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left hsp4 (Real.sqrt_nonneg K),
    mul_le_mul_of_nonneg_left hsn4 (Real.sqrt_nonneg K)]

/-- Quadratic BHMT shell sum bound in the $L_2$ schedule. -/
private lemma l2_quad_shells_le {n K ν : ℕ} {lam : ℝ} {M_k : ℕ → ℕ}
    (hn_pos : (0 : ℝ) < n) (hν_pos : (0 : ℝ) < ν) (hlam_pos : 0 < lam)
    (hlam32_ge_lam : lam ≤ lam ^ ((3 : ℝ) / 2)) (hν_le_log : (ν : ℝ) ≤ 104 * Real.logb 2 lam)
    (h2K_n : (2 : ℝ) ^ K ≤ (2 ^ 25 : ℝ) * n)
    (hM_lo : ∀ k ∈ Finset.Icc 1 K,
      (2 ^ 11 : ℝ)⁻¹ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (2 * ν) ≤
        M_k k) :
    2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
      (2 ^ 71 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
  obtain ⟨q₂, hq₂_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hq₂_pos : 0 < q₂ := hq₂_def ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hq₂_lt1 : q₂ < 1 :=
    hq₂_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq₂_le : q₂ ≤ 3 / 4 := by
    rw [hq₂_def]
    have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) ≤ (3 / 4 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hinv_q₂ : (1 - q₂)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  let c₂ : ℝ := (2 ^ 11 : ℝ)⁻¹
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  have hpt : ∀ k ∈ Finset.Icc 1 K,
      Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
        Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ * (ν : ℝ) ^ 2 *
          q₂ ^ (K - k) := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have h2k_split :
        (2 : ℝ) ^ k / ((2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ))) ^ 2 =
          (2 : ℝ) ^ K * q₂ ^ (K - k) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) K,
        sq ((2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ))),
        ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num),
        hq₂_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; rw [Nat.cast_sub hkK]; ring
    have h2K_n2 : (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ := by
      calc (2 : ℝ) ^ K / (n : ℝ) ^ 2 ≤ (2 ^ 25 : ℝ) * n / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h2K_n (by positivity)
        _ = (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
    calc Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
        ≤ Real.pi ^ 2 * (2 : ℝ) ^ k /
            (c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (2 * ν)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) (hM_lo k hk) 2)
      _ = Real.pi ^ 2 * (2 / c₂) ^ 2 * ((2 : ℝ) ^ K / (n : ℝ) ^ 2) * (ν : ℝ) ^ 2 *
            q₂ ^ (K - k) := by
          have hrew : Real.pi ^ 2 * (2 : ℝ) ^ k /
              (c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (2 * ν)) ^ 2 =
              Real.pi ^ 2 * (2 / c₂) ^ 2 * ((n : ℝ) ^ 2)⁻¹ * (ν : ℝ) ^ 2 *
                ((2 : ℝ) ^ k / ((2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ))) ^ 2) := by
            field_simp [ne_of_gt hc₂_pos, ne_of_gt hn_pos, ne_of_gt hν_pos]
          rw [hrew, h2k_split]; ring
      _ ≤ Real.pi ^ 2 * (2 / c₂) ^ 2 * ((2 ^ 25 : ℝ) * (n : ℝ)⁻¹) * (ν : ℝ) ^ 2 *
            q₂ ^ (K - k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2K_n2 (by positivity)) (by positivity))
            (by positivity)
      _ = Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ * (ν : ℝ) ^ 2 *
            q₂ ^ (K - k) := by ring
  have hν_sq : (ν : ℝ) ^ 2 ≤ 104 ^ 2 * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
    have hν_lam32 : (ν : ℝ) ≤ 104 * lam ^ ((3 : ℝ) / 2) := by
      have h1 : Real.logb 2 lam ≤ lam ^ ((3 : ℝ) / 2) :=
        (logb_two_le_self hlam_pos).trans hlam32_ge_lam
      nlinarith
    calc (ν : ℝ) ^ 2 = (ν : ℝ) * (ν : ℝ) := sq _
      _ ≤ (104 * lam ^ ((3 : ℝ) / 2)) * (104 * Real.logb 2 lam) :=
          mul_le_mul hν_lam32 hν_le_log (by positivity) (by positivity)
      _ = 104 ^ 2 * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
  have hq_coeff : 2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4 * 104 ^ 2 ≤ 2 ^ 71 := by
    have hpi_sq : Real.pi ^ 2 ≤ 16 := by
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      nlinarith [Real.pi_pos]
    calc 2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4 * 104 ^ 2
        ≤ 2 * 16 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4 * 104 ^ 2 := by
          gcongr
      _ ≤ 2 ^ 71 := by dsimp [c₂]; norm_num
  calc 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2
      ≤ 2 * ∑ k ∈ Finset.Icc 1 K,
          (Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ * (ν : ℝ) ^ 2 *
            q₂ ^ (K - k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
    _ = 2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ * (ν : ℝ) ^ 2 *
          ∑ d ∈ Finset.range K, q₂ ^ d := by
        rw [← Finset.mul_sum, sum_Icc_one_sub_eq_sum_range K (fun d ↦ q₂ ^ d)]; ring
    _ ≤ 2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * (n : ℝ)⁻¹ * (ν : ℝ) ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left
          ((sum_geom_lt_one_le (le_of_lt hq₂_pos) hq₂_lt1 K).trans hinv_q₂) (by positivity)
    _ ≤ (2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4) * (n : ℝ)⁻¹ *
          (104 ^ 2 * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) := by
        have := mul_le_mul_of_nonneg_left hν_sq
          (show 0 ≤ (2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4) * (n : ℝ)⁻¹ by
            positivity)
        linarith
    _ = (2 * Real.pi ^ 2 * (2 / c₂) ^ 2 * (2 ^ 25 : ℝ) * 4 * 104 ^ 2) *
          ((n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) := by ring
    _ ≤ (2 ^ 71 : ℝ) * ((n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
        mul_le_mul_of_nonneg_right hq_coeff
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith))
    _ = (2 ^ 71 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring

/-- Reusable multi-shell $L_2$ BHMT error bound with uniform Chernoff repetitions across shells
and Cauchy–Schwarz across shell variances. -/
private lemma l2_shells_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {n K n_H : ℕ} (hn_big : 2 ^ 48 ≤ n) (hK1 : 1 ≤ K)
    (hK_lam : (K : ℝ) ≤ 64 * summationLambda n (Fintype.card ι))
    (h2K_n : (2 : ℝ) ^ K ≤ (2 ^ 25 : ℝ) * n)
    (hn_le_N : n ≤ Fintype.card ι)
    (φ : ℝ → ℝ) (S_H : (ι → ℝ) → ℝ) (A_H : QuantumAlgorithm ι ℝ ℝ)
    (hAH_n : A_H.numQueries ≤ n_H) (hnH_le : 48 * n_H ≤ n / 2)
    (hAH_prob : ∀ f ∈ discreteLpBall (ι := ι) 2, (3 / 4 : ℝ) ≤ A_H.prob f {S_H f})
    (hmom : ∀ f ∈ discreteLpBall (ι := ι) 2,
      (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |φ (f x)| ^ 2 ≤ 4) :
    minQueryErrorStd n
      (fun f : ι → ℝ ↦ S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x))))
      (discreteLpBall 2) ≤
      ENNReal.ofReal ((2 ^ 72 : ℝ) * (n : ℝ)⁻¹ *
        (summationLambda n (Fintype.card ι)) ^ ((3 : ℝ) / 2) *
        Real.logb 2 (summationLambda n (Fintype.card ι))) := by
  have hn2 : 2 < n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hK_pos : (0 : ℝ) < K := by positivity
  obtain ⟨hlam_ge3, hlog_lam_ge1, -⟩ := three_le_summationLambda hn2 hn_le_N
  let lam := summationLambda n (Fintype.card ι)
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam32_ge_lam : lam ≤ lam ^ ((3 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one lam]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlam32_ge1 : 1 ≤ lam ^ ((3 : ℝ) / 2) := by linarith
  obtain ⟨ν, hν_def⟩ : ∃ v : ℕ, v = 40 + 8 * Nat.ceil (Real.logb 2 (K : ℝ)) := ⟨_, rfl⟩
  obtain ⟨hν_ge1_raw, hν_le_56K_raw, hchern_raw⟩ := uniform_shell_chernoff_le hK1
  have hν_ge1 : 1 ≤ ν := hν_def ▸ hν_ge1_raw
  have hν_le_56K : (ν : ℝ) ≤ 56 * (K : ℝ) := hν_def ▸ hν_le_56K_raw
  have hchern : Real.exp (-(24 : ℝ) / 8) + Real.exp (-(24 : ℝ) / 8) +
      2 * ∑ _ ∈ Finset.Icc 1 K, Real.exp (-(ν : ℝ) / 8) ≤ 1 / 4 := hν_def ▸ hchern_raw
  have hlogK_nn : 0 ≤ Real.logb 2 (K : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hK1)
  have hceil_lt : (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) ≤ Real.logb 2 (K : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hlogK_nn).le
  have hν_le_log : (ν : ℝ) ≤ 104 * Real.logb 2 lam := by
    have hlogK_le : Real.logb 2 (K : ℝ) ≤ 6 + Real.logb 2 lam := by
      calc Real.logb 2 (K : ℝ) ≤ Real.logb 2 (64 * lam) :=
            Real.logb_le_logb_of_le (by norm_num) hK_pos hK_lam
        _ = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) + Real.logb 2 lam := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
              Real.logb_mul (by positivity) (ne_of_gt hlam_pos)]
        _ = 6 + Real.logb 2 lam := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    have hνR : (ν : ℝ) = 40 + 8 * (Nat.ceil (Real.logb 2 (K : ℝ)) : ℝ) := by
      rw [hν_def]; push_cast; ring
    rw [hνR]; linarith
  -- Bound `K` and `K * ν` sublinearly in `n` via `logb_two_le_self` on `n^(1/4)`:
  have hK_le_n14 : (K : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) + 25 := by
    have h1 : (K : ℝ) ≤ Real.logb 2 ((2 ^ 25 : ℝ) * n) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact h2K_n
    have h2 : Real.logb 2 (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hrew : (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
      conv_lhs => rw [hrew]
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (logb_two_le_self (by positivity)) (by norm_num)
    have h3 : Real.logb 2 ((2 ^ 25 : ℝ) * n) = 25 + Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul (by positivity) (ne_of_gt hn_pos),
        show (2 ^ 25 : ℝ) = (2 : ℝ) ^ (25 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    linarith
  have hn14_ge : (2 ^ 12 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((2 : ℝ) ^ (48 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_big) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1 ⊢; exact h1
  have hK_le_5n14 : (K : ℝ) ≤ 5 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hKν_le_n : (K : ℝ) * (ν : ℝ) ≤ (n : ℝ) / 2 ^ 13 := by
    have hprod : (K : ℝ) * (ν : ℝ) ≤ 1400 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (K : ℝ) * (ν : ℝ) ≤ (K : ℝ) * (56 * (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hν_le_56K (by positivity)
        _ = 56 * ((K : ℝ) * (K : ℝ)) := by ring
        _ ≤ 56 * ((5 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (5 * (n : ℝ) ^ ((1 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hK_le_5n14 hK_le_5n14 (by positivity) (by positivity)) (by norm_num)
        _ = 1400 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 1400 * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hn12_ge : (2 ^ 24 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (2 ^ 24 : ℝ) = (2 ^ 12 : ℝ) * (2 ^ 12 : ℝ) := by norm_num
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hn14_ge hn14_ge (by norm_num) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hn_eq : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1400_le : 1400 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) / 2 ^ 13 := by
      rw [le_div_iff₀ (by positivity)]
      have hc : (1400 : ℝ) * 2 ^ 13 ≤ 2 ^ 24 := by norm_num
      calc 1400 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ 13
          = (1400 * 2 ^ 13) * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ (2 ^ 24 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hn12_ge (by positivity)
        _ = (n : ℝ) := hn_eq.symm
    exact hprod.trans h1400_le
  -- Schedule `M_0` and `M_k`:
  obtain ⟨c₂, hc₂_def⟩ : ∃ x : ℝ, x = (2 ^ 11 : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc₂_pos : 0 < c₂ := hc₂_def ▸ by positivity
  obtain ⟨M_0, hM0_def⟩ : ∃ m : ℕ, m = Nat.floor (c₂ * n) := ⟨_, rfl⟩
  have hc₂n_ge4 : 4 ≤ c₂ * (n : ℝ) := by
    rw [hc₂_def]
    have h : (2 ^ 48 : ℝ) ≤ n := by exact_mod_cast hn_big
    linarith
  have hM0_ge1 : 1 ≤ M_0 :=
    hM0_def ▸ Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ c₂ * n))
  have hM0_ge_real : c₂ * (n : ℝ) / 2 ≤ M_0 := by
    have := Nat.lt_floor_add_one (c₂ * (n : ℝ)); rw [hM0_def]; linarith
  have hM0_le : (M_0 : ℝ) ≤ c₂ * n := hM0_def ▸ Nat.floor_le (by positivity)
  let w₂ (k : ℕ) : ℝ :=
    c₂ * (n : ℝ) / ((K : ℝ) * (ν : ℝ)) +
      c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (ν : ℝ)
  let M_k (k : ℕ) : ℕ := Nat.floor (w₂ k)
  have hw₂_ge4 : ∀ k, 4 ≤ w₂ k := fun k ↦ by
    have h1 : 4 ≤ c₂ * (n : ℝ) / ((K : ℝ) * (ν : ℝ)) := by
      rw [le_div_iff₀ (by positivity), hc₂_def]
      linarith [hKν_le_n]
    have h2 : 0 ≤ c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (ν : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc₂_pos) (le_of_lt hn_pos))
        (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg ν)
    dsimp [w₂]; linarith
  have hMk_ge1 : ∀ k ∈ Finset.Icc 1 K, 1 ≤ M_k k := fun k _ ↦
    Nat.le_floor (by exact_mod_cast (by linarith [hw₂_ge4 k] : (1 : ℝ) ≤ w₂ k))
  have hMk_ge_real : ∀ k, w₂ k / 2 ≤ M_k k := fun k ↦ by
    have := Nat.lt_floor_add_one (w₂ k); have := hw₂_ge4 k; dsimp [M_k]; linarith
  have hMk_le_real : ∀ k, (M_k k : ℝ) ≤ w₂ k := fun k ↦
    Nat.floor_le (by linarith [hw₂_ge4 k])
  -- Query budget `N_alg ≤ n`:
  let N_alg : ℕ :=
    2 * (24 * n_H + 24 * (4 * M_0) + 2 * ∑ k ∈ Finset.Icc 1 K, ν * (4 * M_k k))
  have hN_alg_le : N_alg ≤ n := by
    suffices hR : (N_alg : ℝ) ≤ n by exact_mod_cast hR
    obtain ⟨q_w, hqw_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
    have hqw_pos : 0 < q_w := hqw_def ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hqw_lt1 : q_w < 1 :=
      hqw_def ▸ Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hqw_le : q_w ≤ 7 / 8 := by
      rw [hqw_def]
      have hpow : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (7 / 8 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
    have hinv_qw : (1 - q_w)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsum_shell : ∑ k ∈ Finset.Icc 1 K, (ν : ℝ) * (M_k k : ℝ) ≤ 9 * c₂ * (n : ℝ) := by
      have hpt : ∀ k ∈ Finset.Icc 1 K,
          (ν : ℝ) * (M_k k : ℝ) ≤ c₂ * (n : ℝ) / (K : ℝ) + c₂ * (n : ℝ) * q_w ^ (K - k) := by
        intro k _
        have hν_pos : (0 : ℝ) < ν := by positivity
        have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) = q_w ^ (K - k) := by
          rw [hqw_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        calc (ν : ℝ) * (M_k k : ℝ) ≤ (ν : ℝ) * w₂ k :=
              mul_le_mul_of_nonneg_left (hMk_le_real k) (by positivity)
          _ = c₂ * (n : ℝ) / (K : ℝ) +
                c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) := by
              dsimp [w₂]; field_simp [ne_of_gt hK_pos, ne_of_gt hν_pos]
          _ = c₂ * (n : ℝ) / (K : ℝ) + c₂ * (n : ℝ) * q_w ^ (K - k) := by rw [h1]
      have hcard_Icc : ((Finset.Icc 1 K).card : ℝ) = K := by
        have hc : (Finset.Icc 1 K).card = K := by simp
        exact_mod_cast hc
      calc ∑ k ∈ Finset.Icc 1 K, (ν : ℝ) * (M_k k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 K, (c₂ * (n : ℝ) / (K : ℝ) + c₂ * (n : ℝ) * q_w ^ (K - k)) :=
            Finset.sum_le_sum hpt
        _ = c₂ * (n : ℝ) + c₂ * (n : ℝ) * ∑ d ∈ Finset.range K, q_w ^ d := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Icc,
              mul_div_cancel₀ _ (ne_of_gt hK_pos), ← Finset.mul_sum,
              sum_Icc_one_sub_eq_sum_range K (fun d ↦ q_w ^ d)]
        _ ≤ c₂ * (n : ℝ) + c₂ * (n : ℝ) * 8 := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact (sum_geom_lt_one_le (le_of_lt hqw_pos) hqw_lt1 K).trans hinv_qw
        _ = 9 * c₂ * (n : ℝ) := by ring
    have hnH_real : (48 * n_H : ℝ) ≤ (n : ℝ) / 2 := by
      have : (48 * n_H : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnH_le
      have hdiv : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 2
      linarith
    have hcast : (N_alg : ℝ) =
        (48 * n_H : ℝ) + 192 * (M_0 : ℝ) + 16 * ∑ k ∈ Finset.Icc 1 K, (ν : ℝ) * (M_k k : ℝ) := by
      dsimp [N_alg]; push_cast
      have hs : ∑ x ∈ Finset.Icc 1 K, (ν : ℝ) * (4 * (M_k x : ℝ)) =
          4 * ∑ x ∈ Finset.Icc 1 K, (ν : ℝ) * (M_k x : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    rw [hcast]
    have hterm1 : 192 * (M_0 : ℝ) ≤ 192 * (c₂ * n) :=
      mul_le_mul_of_nonneg_left hM0_le (by norm_num)
    have hterm2 : 16 * ∑ k ∈ Finset.Icc 1 K, (ν : ℝ) * (M_k k : ℝ) ≤ 144 * c₂ * (n : ℝ) := by
      linarith
    rw [hc₂_def] at hterm1 hterm2
    linarith
  -- Pointwise BHMT error bound via Cauchy–Schwarz across shells:
  let E_sup : ℝ := (2 ^ 72 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam
  have hcomb : minQueryErrorStd N_alg
      (fun f : ι → ℝ ↦ S_H f + meanSum (fun x ↦ φ (f x) - shellTail K (φ (f x))))
      (discreteLpBall 2) ≤ ENNReal.ofReal E_sup := by
    refine minQueryErrorStd_heavy_plus_shellTrunc_pointwise_le (ι := ι) φ (discreteLpBall 2) K
      S_H A_H n_H 24 M_0 24 (3 * n) M_k (fun _ ↦ ν) E_sup
      hAH_n hAH_prob (by norm_num) hM0_ge1 (by norm_num) hMk_ge1 (fun _ _ ↦ hν_ge1) hchern
      (by dsimp [E_sup]; positivity) fun f hf ↦ ?_
    have hge1 : 1 ≤ lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam :=
      one_le_mul_of_one_le_of_one_le hlam32_ge1 hlog_lam_ge1
    -- 1. Core error `(262 : ℝ) / (4 * M_0)`:
    have hcore_le : (262 : ℝ) / (4 * M_0) ≤
        (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
      have h1 : (262 : ℝ) / (4 * M_0) ≤ (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ := by
        calc (262 : ℝ) / (4 * M_0) ≤ 262 / (4 * (c₂ * (n : ℝ) / 2)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ = (262 / (2 * c₂)) * (n : ℝ)⁻¹ := by
              field_simp [ne_of_gt hc₂_pos, ne_of_gt hn_pos]; ring
          _ ≤ (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [hc₂_def]; norm_num
      calc (262 : ℝ) / (4 * M_0) ≤ (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ * 1 := by linarith
        _ ≤ (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ * (lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (2 ^ 20 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
    -- 2. Linear shell sum bound via Cauchy–Schwarz:
    have hcs_shells := l2_cauchy_schwarz_shells K (fun x ↦ φ (f x)) (hmom f hf)
    have hlin_le : ∑ k ∈ Finset.Icc 1 K,
        (2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
         2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M_k k) ≤
        (2 ^ 35 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
      have hν_pos : (0 : ℝ) < ν := by positivity
      have hM_lo_unif : ∀ k, c₂ * (n : ℝ) / (2 * (K : ℝ) * (ν : ℝ)) ≤ M_k k := fun k ↦ by
        have h1 : c₂ * (n : ℝ) / ((K : ℝ) * (ν : ℝ)) ≤ w₂ k := by
          have hnn : 0 ≤ c₂ * (n : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (ν : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc₂_pos) (le_of_lt hn_pos))
              (Real.rpow_nonneg (by norm_num) _)) (le_of_lt hν_pos)
          dsimp [w₂]; linarith
        have h2 := hMk_ge_real k
        have hrew : (c₂ * (n : ℝ) / ((K : ℝ) * (ν : ℝ))) / 2 =
            c₂ * (n : ℝ) / (2 * (K : ℝ) * (ν : ℝ)) := by ring
        linarith
      have hpt : ∀ k ∈ Finset.Icc 1 K,
          2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
          2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M_k k ≤
          (4 * Real.pi / c₂) * (n : ℝ)⁻¹ * (K : ℝ) * (ν : ℝ) *
            (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) +
             Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))))) := by
        intro k _
        rw [← add_div, ← mul_add]
        calc 2 * Real.pi *
              (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) +
               Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))))) / M_k k
            ≤ 2 * Real.pi *
                (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) +
                 Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))))) /
                (c₂ * (n : ℝ) / (2 * (K : ℝ) * (ν : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (hM_lo_unif k)
          _ = (4 * Real.pi / c₂) * (n : ℝ)⁻¹ * (K : ℝ) * (ν : ℝ) *
                (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) +
                 Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))))) := by
              field_simp [ne_of_gt hc₂_pos, ne_of_gt hn_pos, ne_of_gt hK_pos, ne_of_gt hν_pos]
              ring
      have hK32 : (K : ℝ) * Real.sqrt K ≤ 512 * lam ^ ((3 : ℝ) / 2) := by
        have hsqK : Real.sqrt K ≤ 8 * lam ^ ((1 : ℝ) / 2) := by
          calc Real.sqrt K ≤ Real.sqrt (64 * lam) := Real.sqrt_le_sqrt hK_lam
            _ = Real.sqrt (8 ^ 2) * Real.sqrt lam := by
                rw [Real.sqrt_mul (by norm_num)]; norm_num
            _ = 8 * lam ^ ((1 : ℝ) / 2) := by
                rw [Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
        calc (K : ℝ) * Real.sqrt K ≤ (64 * lam) * (8 * lam ^ ((1 : ℝ) / 2)) :=
              mul_le_mul hK_lam hsqK (Real.sqrt_nonneg _) (by positivity)
          _ = 512 * (lam ^ (1 : ℝ) * lam ^ ((1 : ℝ) / 2)) := by rw [Real.rpow_one]; ring
          _ = 512 * lam ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hlam_pos]; norm_num
      have hc_coeff : (4 * Real.pi / c₂) * 8 * 512 * 104 ≤ 2 ^ 35 := by
        have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
        calc (4 * Real.pi / c₂) * 8 * 512 * 104
            ≤ (4 * 4 / c₂) * 8 * 512 * 104 := by gcongr
          _ ≤ 2 ^ 35 := by rw [hc₂_def]; norm_num
      calc ∑ k ∈ Finset.Icc 1 K,
            (2 * Real.pi *
               Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
             2 * Real.pi *
               Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M_k k)
          ≤ (4 * Real.pi / c₂) * (n : ℝ)⁻¹ * (K : ℝ) * (ν : ℝ) *
              ∑ k ∈ Finset.Icc 1 K,
                (Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) +
                 Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x))))) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ (4 * Real.pi / c₂) * (n : ℝ)⁻¹ * (K : ℝ) * (ν : ℝ) * (8 * Real.sqrt K) :=
            mul_le_mul_of_nonneg_left hcs_shells (by positivity)
        _ = (4 * Real.pi / c₂) * 8 * (n : ℝ)⁻¹ * ((K : ℝ) * Real.sqrt K) * (ν : ℝ) := by ring
        _ ≤ (4 * Real.pi / c₂) * 8 * (n : ℝ)⁻¹ * (512 * lam ^ ((3 : ℝ) / 2)) *
              (104 * Real.logb 2 lam) := by
            refine mul_le_mul ?_ hν_le_log (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hK32 (by positivity)
        _ = ((4 * Real.pi / c₂) * 8 * 512 * 104) *
              ((n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) := by ring
        _ ≤ (2 ^ 35 : ℝ) * ((n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
            mul_le_mul_of_nonneg_right hc_coeff (by positivity)
        _ = (2 ^ 35 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
    -- 3. Quadratic shell sum bound:
    have hquad_le : 2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 ≤
        (2 ^ 71 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam :=
      l2_quad_shells_le hn_pos (by positivity) hlam_pos hlam32_ge_lam hν_le_log h2K_n
        (fun k _ ↦ by
          have h1 : (2 ^ 11 : ℝ)⁻¹ * (n : ℝ) *
              (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / ν ≤ w₂ k := by
            have hnn : 0 ≤ c₂ * (n : ℝ) / ((K : ℝ) * (ν : ℝ)) := by positivity
            dsimp [w₂]; rw [hc₂_def] at hnn ⊢; linarith
          have h2 := hMk_ge_real k
          have hrew :
              ((2 ^ 11 : ℝ)⁻¹ * (n : ℝ) *
                (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (ν : ℝ)) / 2 =
              (2 ^ 11 : ℝ)⁻¹ * (n : ℝ) *
                (2 : ℝ) ^ (-(1 / 4 : ℝ) * ((K - k : ℕ) : ℝ)) / (2 * ν) := by ring
          linarith)
    -- 4. Discretization shell sum bound (`m_star = 3 * n`):
    have hdisc_le : 2 * ∑ k ∈ Finset.Icc 1 K,
        (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤
        (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
      have hn_lt_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
      have h2neg3n : (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤ ((n : ℝ)⁻¹) ^ 3 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_comm 3 n, pow_mul, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hn_pos hn_lt_2n) 3
      have hK_le_n : (K : ℝ) ≤ n := by
        have h5n14 : 5 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) =
              (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [h1]; nlinarith [hn14_ge]
        have hn12_le_n : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
        rw [Real.rpow_one] at hn12_le_n
        linarith [hK_le_5n14]
      have hcard_Icc : ((Finset.Icc 1 K).card : ℝ) ≤ n := by
        have hc : (Finset.Icc 1 K).card ≤ K := by simp
        exact (by exact_mod_cast hc : ((Finset.Icc 1 K).card : ℝ) ≤ K).trans hK_le_n
      have hpt : ∀ k ∈ Finset.Icc 1 K,
          (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤
            ((2 ^ 25 : ℝ) * n) * ((n : ℝ)⁻¹) ^ 3 := by
        intro k hk
        have h2k : (2 : ℝ) ^ k ≤ (2 ^ 25 : ℝ) * n :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).2).trans h2K_n
        exact mul_le_mul h2k h2neg3n (by positivity) (by positivity)
      have h1 : 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)) ≤
          (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ := by
        calc 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))
            ≤ 2 * ∑ _ ∈ Finset.Icc 1 K, ((2 ^ 25 : ℝ) * n) * ((n : ℝ)⁻¹) ^ 3 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num)
          _ = 2 * (((Finset.Icc 1 K).card : ℝ) * (((2 ^ 25 : ℝ) * n) * ((n : ℝ)⁻¹) ^ 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((n : ℝ) * (((2 ^ 25 : ℝ) * n) * ((n : ℝ)⁻¹) ^ 3)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_Icc (by positivity)) (by norm_num)
          _ = (2 ^ 26 : ℝ) * (n : ℝ)⁻¹ := by field_simp [ne_of_gt hn_pos]
          _ ≤ (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      calc 2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))
          ≤ (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ * 1 := by linarith
        _ ≤ (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ * (lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (2 ^ 30 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
    -- Combine all 4 pieces:
    have hsplit : ∑ k ∈ Finset.Icc 1 K,
          ((2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) +
           (2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M_k k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ)))) =
        (∑ k ∈ Finset.Icc 1 K,
          (2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
           2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) /
             M_k k)) +
        (2 * ∑ k ∈ Finset.Icc 1 K, Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2) +
        (2 * ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) := by
      have hterm : ∀ k,
          (2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) +
          (2 * Real.pi *
              Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) / M_k k +
            Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2 +
            (2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) =
          (2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellPos k (φ (f x)))) / M_k k +
           2 * Real.pi * Real.sqrt ((2 : ℝ) ^ k * meanSum (fun x ↦ shellNeg k (φ (f x)))) /
             M_k k) +
          2 * (Real.pi ^ 2 * (2 : ℝ) ^ k / (M_k k : ℝ) ^ 2) +
          2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-((3 * n : ℕ) : ℝ))) := fun k ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    dsimp only [E_sup]
    let Z : ℝ := (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam
    have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
    have hsum_coeff : (2 ^ 20 : ℝ) + 2 ^ 35 + 2 ^ 71 + 2 ^ 30 ≤ 2 ^ 72 := by norm_num
    have hsum_Z : ((2 ^ 20 : ℝ) + 2 ^ 35 + 2 ^ 71 + 2 ^ 30) * Z ≤ (2 ^ 72 : ℝ) * Z :=
      mul_le_mul_of_nonneg_right hsum_coeff hZ_nn
    dsimp [Z] at hsum_Z
    linarith [hcore_le, hlin_le, hquad_le, hdisc_le, hsum_Z]
  rw [minQueryErrorStd_def]
  refine (minQueryError_antitone_queries hN_alg_le _ _ _).trans ?_
  rwa [← minQueryErrorStd_def]

/-- Perturbation assembly combining `l2_shells_bound` with an `n⁻¹` approximation guarantee. -/
private lemma l2_perturbation_bound {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (hn2 : 2 < n) (hn_le_N : n ≤ Fintype.card ι) (g : (ι → ℝ) → ℝ)
    (hshells : minQueryErrorStd n g (discreteLpBall 2) ≤
      ENNReal.ofReal ((2 ^ 72 : ℝ) * (n : ℝ)⁻¹ *
        (summationLambda n (Fintype.card ι)) ^ ((3 : ℝ) / 2) *
        Real.logb 2 (summationLambda n (Fintype.card ι))))
    (hpert_in : ∀ f ∈ discreteLpBall (ι := ι) 2, dist (meanSum f) (g f) ≤ (n : ℝ)⁻¹) :
    minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall 2) ≤
      ENNReal.ofReal ((2 ^ 73 : ℝ) * (n : ℝ)⁻¹ *
        (summationLambda n (Fintype.card ι)) ^ ((3 : ℝ) / 2) *
        Real.logb 2 (summationLambda n (Fintype.card ι))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hlam_ge3, hlog_lam_ge1, -⟩ := three_le_summationLambda hn2 hn_le_N
  let lam := summationLambda n (Fintype.card ι)
  have hge1 : 1 ≤ lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by dsimp [lam]; linarith) (by norm_num)) hlog_lam_ge1
  have hpert := minQueryError_perturbation n (meanSum (ι := ι)) g
    (discreteLpBall 2) (1 / 4) (le_of_lt (inv_pos.mpr hn_pos)) hpert_in
  rw [← minQueryErrorStd_def, ← minQueryErrorStd_def] at hpert
  calc minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall 2)
      ≤ ENNReal.ofReal ((2 ^ 72 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) +
          ENNReal.ofReal (n : ℝ)⁻¹ := hpert.trans (add_le_add hshells le_rfl)
    _ ≤ ENNReal.ofReal ((2 ^ 73 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        let Z : ℝ := (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam
        have hZ_nn : 0 ≤ Z := by dsimp [Z]; positivity
        have hn_le_Z : (n : ℝ)⁻¹ ≤ Z := by
          dsimp [Z]
          calc (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * 1 := (mul_one _).symm
            _ ≤ (n : ℝ)⁻¹ * (lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
                mul_le_mul_of_nonneg_left hge1 (by positivity)
            _ = (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
        have hcoeff : ((2 ^ 72 : ℝ) + 1) * Z ≤ (2 ^ 73 : ℝ) * Z :=
          mul_le_mul_of_nonneg_right (by norm_num) hZ_nn
        dsimp [Z] at hn_le_Z hcoeff
        linarith

/-- Critical $L_2$ quantum query error upper bound for normalized mean summation `meanSum` on
`discreteLpBall 2`: there exists a universal constant $C > 0$ such that for every finite nonempty
index type `ι : Type u` and every query count `n` with `2 < n ≤ Fintype.card ι`,
`minQueryErrorStd n meanSum (discreteLpBall 2) ≤ ENNReal.ofReal (C * n⁻¹ * λ(n, |ι|)^(3/2) *
log₂ λ(n, |ι|))`, where `λ(n, |ι|) = summationLambda n (Fintype.card ι)`. -/
public theorem minQueryErrorStd_meanSum_discreteLpBall_two_le.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [Nonempty ι] {n : ℕ},
      2 < n → n ≤ Fintype.card ι →
      minQueryErrorStd n (meanSum (ι := ι)) (discreteLpBall 2) ≤
        ENNReal.ofReal (C * (n : ℝ)⁻¹ *
          (summationLambda n (Fintype.card ι)) ^ ((3 : ℝ) / 2) *
          Real.logb 2 (summationLambda n (Fintype.card ι))) := by
  refine ⟨(2 ^ 73 : ℝ), by positivity, fun ι _ _ {n} hn2 hn_le_N ↦ ?_⟩
  let N := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hlam_ge3, hlog_lam_ge1, hloglog⟩ := three_le_summationLambda hn2 hn_le_N
  let lam := summationLambda n N
  have hlam32_ge1 : 1 ≤ lam ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by dsimp [lam]; linarith) (by norm_num)
  have hge1 : 1 ≤ lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam :=
    one_le_mul_of_one_le_of_one_le hlam32_ge1 hlog_lam_ge1
  by_cases hn_big : n < 2 ^ 48
  · -- Small `n < 2^48`: zero-query fallback `≤ 1`
    have hn_le : (n : ℝ) ≤ 2 ^ 48 := by exact_mod_cast le_of_lt hn_big
    have h1 : (1 : ℝ) ≤
        (2 ^ 73 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by
      have hn_inv : (2 ^ 48 : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn_pos hn_le
      calc (1 : ℝ) ≤ (2 ^ 73 : ℝ) * (2 ^ 48 : ℝ)⁻¹ * 1 := by norm_num
        _ ≤ (2 ^ 73 : ℝ) * (n : ℝ)⁻¹ * (lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hn_inv (by positivity)) hge1
              zero_le_one (by positivity)
        _ = (2 ^ 73 : ℝ) * (n : ℝ)⁻¹ * lam ^ ((3 : ℝ) / 2) * Real.logb 2 lam := by ring
    exact (minQueryErrorStd_meanSum_discreteLpBall_le_one (by norm_num) n).trans
      ((ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_le_ofReal h1))
  · -- Large `n ≥ 2^48`:
    push Not at hn_big
    let c₀ : ℝ := (2 ^ 36 : ℝ)⁻¹
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    let r : ℕ := Nat.floor (c₀ * (n : ℝ) ^ 2 / (N : ℝ))
    by_cases hr0 : r = 0
    · -- Subcase `r = 0`: `c₀ * n^2 < N`, no heavy elements needed (`φ = id`, `A_H = zeroMeanAlg`)
      have hc₀_lt : c₀ * (n : ℝ) ^ 2 < N :=
        (div_lt_one hN_pos).mp (Nat.floor_eq_zero.mp hr0)
      have hdiv_gt : c₀ * (n : ℝ) < (N : ℝ) / n := by rw [lt_div_iff₀ hn_pos]; nlinarith
      let K : ℕ := max 1 (Nat.ceil (Real.logb 2 (n : ℝ)))
      obtain ⟨hK1, h2K_ge, h2K_2n, hK_le⟩ :=
        dyadic_ceil_bounds (B := (n : ℝ)) (by exact_mod_cast (show 2 ≤ n by omega))
      have hlogn_lam : Real.logb 2 (n : ℝ) ≤ 36 + Real.logb 2 ((N : ℝ) / n) := by
        have h1 : Real.logb 2 (c₀ * (n : ℝ)) ≤ Real.logb 2 ((N : ℝ) / n) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (le_of_lt hdiv_gt)
        have h2 : Real.logb 2 (c₀ * (n : ℝ)) = -36 + Real.logb 2 (n : ℝ) := by
          have hc₀_eq : c₀ = (2 : ℝ) ^ (-36 : ℝ) := by
            dsimp [c₀]; rw [Real.rpow_neg (by norm_num)]; norm_num
          rw [Real.logb_mul (ne_of_gt hc₀_pos) (ne_of_gt hn_pos), hc₀_eq,
            Real.logb_rpow (by norm_num) (by norm_num)]
        have h3 : -36 + Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((N : ℝ) / n) := h2 ▸ h1
        linarith
      have hK_lam : (K : ℝ) ≤ 64 * lam := by
        have hlam_eq := summationLambda_def n N
        change (K : ℝ) ≤ 64 * summationLambda n N
        linarith [hlam_ge3]
      have h2K_n : (2 : ℝ) ^ K ≤ (2 ^ 25 : ℝ) * n := by linarith
      have hmom : ∀ f ∈ discreteLpBall (ι := ι) 2,
          (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |f x| ^ 2 ≤ 4 := fun f hf ↦ by
        have h := meanSum_abs_rpow_le_one (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hf
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; linarith
      have hshells := l2_shells_bound (ι := ι) hn_big hK1 hK_lam h2K_n hn_le_N id
        (fun _ ↦ 0) (zeroMeanAlg ι) (zeroMeanAlg_numQueries ι) (by omega)
        (fun f _ ↦ zeroMeanAlg_prob ι f) hmom
      have htail : ∀ f ∈ discreteLpBall (ι := ι) 2,
          dist (meanSum f) (0 + meanSum (fun x ↦ f x - shellTail K (f x))) ≤ (n : ℝ)⁻¹ := by
        intro f hf; rw [Real.dist_eq, zero_add]
        have hdiff : meanSum f - meanSum (fun x ↦ f x - shellTail K (f x)) =
            meanSum (fun x ↦ shellTail K (f x)) := by
          change meanSum f - meanSum (f - fun x ↦ shellTail K (f x)) = _; rw [meanSum_sub]; ring
        rw [hdiff]
        have ht := abs_meanSum_shellTail_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) K hf
        norm_num at ht
        exact ht.trans ((Real.rpow_neg_one _).trans_le (inv_anti₀ hn_pos h2K_ge))
      exact l2_perturbation_bound hn2 hn_le_N
        (fun f ↦ (0 : ℝ) + meanSum (fun x ↦ f x - shellTail K (f x))) hshells htail
    · -- Subcase `1 ≤ r`: Grover heavy-light split at `B_high = 2 * √(N / r)`
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_pos : (0 : ℝ) < r := by positivity
      have hr_le : (r : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) := Nat.floor_le (by positivity)
      have hc₀_ge1 : 1 ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) :=
        (by exact_mod_cast hr1 : (1 : ℝ) ≤ r).trans hr_le
      have hr_ge : c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ)) ≤ r := by
        have hlt := Nat.lt_floor_add_one (c₀ * (n : ℝ) ^ 2 / (N : ℝ))
        have hr_def : r = Nat.floor (c₀ * (n : ℝ) ^ 2 / (N : ℝ)) := rfl
        rw [← hr_def] at hlt
        have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        have hhalf : c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ)) =
            (c₀ * (n : ℝ) ^ 2 / (N : ℝ)) / 2 := by ring
        rw [hhalf]; linarith
      let B_high : ℝ := 2 * Real.sqrt ((N : ℝ) / r)
      have hNr_ge1 : 1 ≤ (N : ℝ) / r := by
        rw [one_le_div hr_pos]
        have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
        calc (r : ℝ) ≤ c₀ * (n : ℝ) ^ 2 / (N : ℝ) := hr_le
          _ ≤ c₀ * (N : ℝ) ^ 2 / (N : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_le_NR 2)
                  (le_of_lt hc₀_pos)) (by positivity)
          _ = c₀ * (N : ℝ) := by field_simp [ne_of_gt hN_pos]
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [c₀]; norm_num) (by positivity)
          _ = N := one_mul _
      have hB_ge2 : 2 ≤ B_high := by
        dsimp [B_high]
        have hsq : 1 ≤ Real.sqrt ((N : ℝ) / r) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hNr_ge1
        linarith
      have hr_markov : (N : ℝ) * (B_high / 2) ^ (-(2 : ℝ≥0∞).toReal) ≤ r := by
        have hB2 : B_high / 2 = Real.sqrt ((N : ℝ) / r) := by dsimp [B_high]; ring
        rw [ENNReal.toReal_ofNat, hB2, Real.rpow_neg (Real.sqrt_nonneg _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hN_pos, ne_of_gt hr_pos]
        exact le_rfl
      have hNr_le : (N : ℝ) / r ≤ (2 ^ 37 : ℝ) * ((N : ℝ) / n) ^ 2 := by
        rw [div_le_iff₀ hr_pos]
        have hmul := mul_le_mul_of_nonneg_left hr_ge
          (show (0 : ℝ) ≤ (2 ^ 37 : ℝ) * ((N : ℝ) / n) ^ 2 by positivity)
        have hrew : (2 ^ 37 : ℝ) * ((N : ℝ) / n) ^ 2 * (c₀ * (n : ℝ) ^ 2 / (2 * (N : ℝ))) =
            (N : ℝ) := by
          dsimp [c₀]; field_simp [ne_of_gt hn_pos, ne_of_gt hN_pos]
        linarith
      have hB_le_Nn : B_high ≤ (2 ^ 20 : ℝ) * ((N : ℝ) / n) := by
        have hNn_nn : 0 ≤ (N : ℝ) / n := by positivity
        dsimp [B_high]
        calc 2 * Real.sqrt ((N : ℝ) / r)
            ≤ 2 * Real.sqrt ((2 ^ 37 : ℝ) * ((N : ℝ) / n) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNr_le) (by norm_num)
          _ = 2 * Real.sqrt (2 ^ 37) * ((N : ℝ) / n) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hNn_nn, mul_assoc]
          _ ≤ (2 ^ 20 : ℝ) * ((N : ℝ) / n) := by
              refine mul_le_mul_of_nonneg_right ?_ hNn_nn
              have hsq : Real.sqrt (2 ^ 37) ≤ 2 ^ 19 := by
                rw [Real.sqrt_le_iff]; exact ⟨by positivity, by norm_num⟩
              linarith
      have hNn_le_n : (N : ℝ) / n ≤ c₀ * (n : ℝ) := by
        have h1 : (N : ℝ) ≤ c₀ * (n : ℝ) ^ 2 := (one_le_div hN_pos).mp hc₀_ge1
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hB_le_n : B_high ≤ (2 ^ 20 : ℝ) * n := by
        calc B_high ≤ (2 ^ 20 : ℝ) * ((N : ℝ) / n) := hB_le_Nn
          _ ≤ (2 ^ 20 : ℝ) * (c₀ * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hNn_le_n (by positivity)
          _ ≤ (2 ^ 20 : ℝ) * n := by dsimp [c₀]; linarith
      let K : ℕ := max 1 (Nat.ceil (Real.logb 2 B_high))
      obtain ⟨hK1, h2K_ge_B, h2K_2B, hK_le⟩ := dyadic_ceil_bounds hB_ge2
      have h2K_n : (2 : ℝ) ^ K ≤ (2 ^ 25 : ℝ) * n := by linarith
      have hK_lam : (K : ℝ) ≤ 64 * lam := by
        have hlogB_le : Real.logb 2 B_high ≤ 20 + Real.logb 2 ((N : ℝ) / n) := by
          calc Real.logb 2 B_high ≤ Real.logb 2 ((2 ^ 20 : ℝ) * ((N : ℝ) / n)) :=
                Real.logb_le_logb_of_le (by norm_num) (by linarith) hB_le_Nn
            _ = 20 + Real.logb 2 ((N : ℝ) / n) := by
                rw [Real.logb_mul (by positivity) (by positivity),
                  show (2 ^ 20 : ℝ) = (2 : ℝ) ^ (20 : ℕ) by norm_num,
                  Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
                ring
        have hlam_eq := summationLambda_def n N
        change (K : ℝ) ≤ 64 * summationLambda n N
        linarith [hlam_ge3]
      rcases heavy_light_discretized_split (ι := ι) (p := 2) (by norm_num) (by norm_num)
        hB_ge2 (inv_pos.mpr hn_pos) r hr_markov with
        ⟨S_H, A_H, φ_L, hAH_n, hAH_prob, hdisc, hφ_le, hφ_mom⟩
      let n_H : ℕ := 2048 * Nat.ceil (Real.sqrt ((max r 1 : ℝ) * N)) + r
      have hnH_le : 48 * n_H ≤ n / 2 := by
        suffices hR : (48 * n_H : ℝ) ≤ (n : ℝ) / 2 - 1 by
          have hdiv : (n : ℝ) / 2 - 1 < ((n / 2 : ℕ) + 1 : ℕ) := by
            push_cast
            have : n ≤ 2 * (n / 2) + 1 := by omega
            have hR2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hlt : (48 * n_H : ℝ) < ((n / 2 : ℕ) + 1 : ℕ) := lt_of_le_of_lt hR hdiv
          have hnat : 48 * n_H < n / 2 + 1 := by exact_mod_cast hlt
          omega
        have hmax : (max r 1 : ℝ) = r := by exact_mod_cast max_eq_left hr1
        have hrN : (r : ℝ) * N ≤ c₀ * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hr_le (le_of_lt hN_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hN_pos)] at this
        have hsq : Real.sqrt ((max r 1 : ℝ) * N) ≤ (2 ^ 18 : ℝ)⁻¹ * n := by
          rw [hmax]
          calc Real.sqrt ((r : ℝ) * N) ≤ Real.sqrt (c₀ * (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hrN
            _ = Real.sqrt c₀ * n := by
                rw [Real.sqrt_mul (le_of_lt hc₀_pos), Real.sqrt_sq (le_of_lt hn_pos)]
            _ = (2 ^ 18 : ℝ)⁻¹ * n := by
                congr 1; dsimp [c₀]
                rw [show (2 ^ 36 : ℝ)⁻¹ = ((2 ^ 18 : ℝ)⁻¹) ^ 2 by norm_num,
                  Real.sqrt_sq (by positivity)]
        have hceil_sq : (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * N)) : ℝ) ≤
            (2 ^ 18 : ℝ)⁻¹ * n + 1 :=
          (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
        have hr_le_c₀n : (r : ℝ) ≤ c₀ * n := by
          have hn_le_NR : (n : ℝ) ≤ N := by exact_mod_cast hn_le_N
          have hn_div_N : (n : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr hn_le_NR
          calc (r : ℝ) = c₀ * (n : ℝ) * ((n : ℝ) / N) + ((r : ℝ) - c₀ * (n : ℝ) ^ 2 / N) := by
                field_simp [ne_of_gt hN_pos]; ring
            _ ≤ c₀ * (n : ℝ) * 1 + 0 := add_le_add
                (mul_le_mul_of_nonneg_left hn_div_N (by positivity)) (by linarith)
            _ = c₀ * n := by ring
        have hn_ge_real : (2 ^ 48 : ℝ) ≤ n := by exact_mod_cast hn_big
        have hnH_cast : (48 * n_H : ℝ) =
            48 * (2048 * (Nat.ceil (Real.sqrt ((max r 1 : ℝ) * N)) : ℝ) + (r : ℝ)) := by
          dsimp [n_H]; push_cast; ring
        rw [hnH_cast]
        dsimp [c₀] at hr_le_c₀n
        linarith
      have hmom : ∀ f ∈ discreteLpBall (ι := ι) 2,
          (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, |φ_L (f x)| ^ 2 ≤ 4 := fun f hf ↦ by
        have h := hφ_mom f hf
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs] at h ⊢
        norm_num at h
        exact h
      have hshells := l2_shells_bound (ι := ι) hn_big hK1 hK_lam h2K_n hn_le_N φ_L S_H A_H
        hAH_n hnH_le hAH_prob hmom
      have htail_zero : ∀ z : ℝ, shellTail K (φ_L z) = 0 := fun z ↦
        shellTail_eq_zero_of_abs_le ((hφ_le z).trans h2K_ge_B)
      have hpert_in : ∀ f ∈ discreteLpBall (ι := ι) 2,
          dist (meanSum f)
            (S_H f + meanSum (fun x ↦ φ_L (f x) - shellTail K (φ_L (f x)))) ≤ (n : ℝ)⁻¹ := by
        intro f hf
        simp_rw [htail_zero, sub_zero]
        rw [Real.dist_eq]
        exact hdisc f hf
      exact l2_perturbation_bound hn2 hn_le_N
        (fun f ↦ S_H f + meanSum (fun x ↦ φ_L (f x) - shellTail K (φ_L (f x))))
        hshells hpert_in

end RegimeTwo

end QuantumQuery

end
