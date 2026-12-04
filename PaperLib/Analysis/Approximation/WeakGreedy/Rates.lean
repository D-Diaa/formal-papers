module

public import PaperLib.Analysis.Approximation.WeakGreedy.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weak Greedy Algorithms: Abstract Rate Transfer and Decay Bounds

This module develops abstract convergence-rate transfer theorems for sequences `(σ n)` and `(d n)`
of worst-case subspace approximation errors and Kolmogorov $n$-widths satisfying the weak-greedy
block product inequalities established in `PaperLib.Analysis.Approximation.WeakGreedy.Basic`:

1. **Direct and halving comparison bounds** (`Metric.weakGreedy_direct_bound_sigma0`,
   `Metric.weakGreedy_direct_bound`, `Metric.weakGreedy_quad_bound`,
   `Metric.weakGreedy_halving_bound`, `Metric.weakGreedy_banach_direct_bound`,
   `Metric.weakGreedy_banach_halving_bound`): extracting individual error bounds at $n$, $2n$, and
   $4s$ from consecutive $K$-block squared-error product bounds.
2. **Hilbert-type polynomial and stretched-exponential rate transfer**
   (`Metric.weakGreedy_poly_rate_transfer`, `Metric.weakGreedy_exp_rate_transfer`): transferring
   $d_n \le C_0 n^{-\alpha}$ and $d_n \le C_0 e^{-c_0 n^\alpha}$ ($\alpha \ge 0$) to matching
   asymptotic rates for $\sigma_n$.
3. **Banach-type polynomial and stretched-exponential rate transfer**
   (`Metric.weakGreedy_banach_poly_rate_transfer`, `Metric.weakGreedy_banach_exp_rate_transfer`):
   transferring $d_n \le C_0 n^{-\alpha}$ ($\alpha > 0$) to $\sigma_n \le C_1 n^{-\alpha + 1/2 +
   \beta}$ for every $0 < \beta < \min\{\alpha, 1/2\}$, and $d_n \le C_0 e^{-c_0 n^\alpha}$ to
   $\sigma_n \le C_1 \sqrt{n} e^{-c_1 n^\alpha}$.
4. **Prefix-span specializations** (`Metric.worstApproxError_prefixSpan_*`): applications of the
   abstract transfer bounds to `Metric.worstApproxError`, `Metric.prefixSpan`, and
   `Metric.kolmogorovWidth`.

## Main declarations

* `Metric.weakGreedy_direct_bound_sigma0`, `Metric.weakGreedy_direct_bound`: Hilbert-type direct
  comparison bounds with $(n - m) / n$ exponent.
* `Metric.weakGreedy_quad_bound`, `Metric.weakGreedy_halving_bound`: $4s$ and $2n$ halving bounds.
* `Metric.weakGreedy_poly_rate_transfer`, `Metric.weakGreedy_exp_rate_transfer`: Hilbert-type
  polynomial and stretched-exponential rate transfers.
* `Metric.weakGreedy_banach_direct_bound`, `Metric.weakGreedy_banach_halving_bound`,
  `Metric.weakGreedy_banach_poly_rate_transfer`, `Metric.weakGreedy_banach_exp_rate_transfer`:
  Banach-type direct, halving, polynomial, and stretched-exponential rate transfers.
* `Metric.worstApproxError_prefixSpan_antitone`, `Metric.worstApproxError_prefixSpan_zero_le_one`,
  `Metric.worstApproxError_prefixSpan_hilbert_poly_transfer`,
  `Metric.worstApproxError_prefixSpan_hilbert_exp_transfer`,
  `Metric.worstApproxError_prefixSpan_banach_poly_transfer`,
  `Metric.worstApproxError_prefixSpan_banach_exp_transfer`: prefix-span error transfer bounds.
-/

public section

namespace Metric

/-! ### Helper Lemmas for Roots of Block Product Bounds -/

section ProductRootHelpers

private lemma prod_fin_le_prod {K : ℕ} {a b : Fin K → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hle : ∀ i, a i ≤ b i) : ∏ i, a i ≤ ∏ i, b i := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hle 0) (ih (fun i ↦ ha i.succ) (fun i ↦ hle i.succ))
      (Finset.prod_nonneg fun i _ ↦ ha i.succ) ((ha 0).trans (hle 0))

private lemma pow_two_mul_le_prod_of_antitone {σ : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (N K : ℕ) :
    σ (N + K) ^ (2 * K) ≤ ∏ i : Fin K, σ (N + 1 + i) ^ 2 := by
  have hterm : ∀ i : Fin K, σ (N + K) ^ 2 ≤ σ (N + 1 + i) ^ 2 := fun i ↦
    pow_le_pow_left₀ (hσ_nonneg _) (hσ_anti (by omega : N + 1 + (i : ℕ) ≤ N + K)) 2
  calc
    σ (N + K) ^ (2 * K) = (σ (N + K) ^ 2) ^ K := by rw [← pow_mul, mul_comm]
    _ = ∏ _i : Fin K, σ (N + K) ^ 2 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin K, σ (N + 1 + i) ^ 2 :=
        prod_fin_le_prod (fun _ ↦ sq_nonneg _) hterm

private lemma rpow_inv_two_mul_nat {x : ℝ} (hx : 0 ≤ x) {K : ℕ} (hK : 0 < K) :
    (x ^ (2 * K)) ^ (1 / (2 * (K : ℝ))) = x := by
  have h2K : (2 * (K : ℝ)) ≠ 0 := by positivity
  rw [← Real.rpow_natCast x (2 * K), ← Real.rpow_mul hx, Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel h2K, Real.rpow_one]

private lemma rpow_two_mul_div_two_mul {x : ℝ} (hx : 0 ≤ x) (a : ℕ) {K : ℕ} (hK : 0 < K) :
    (x ^ (2 * a)) ^ (1 / (2 * (K : ℝ))) = x ^ ((a : ℝ) / K) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [← Real.rpow_natCast x (2 * a), ← Real.rpow_mul hx]
  congr 1
  push_cast
  field_simp [hK_ne]

private lemma prod_root_extract {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n) (hd_nonneg : ∀ n, 0 ≤ d n)
    {κ F C : ℝ} (hκ : 0 < κ) (hF : 0 ≤ F) (N K m : ℕ) (hm : 1 ≤ m) (hmK : m < K)
    (hprod_le : σ (N + K) ^ (2 * K) ≤
      (κ⁻¹ ^ (2 * K) * F) * σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    (hFC : F ^ (1 / (2 * (K : ℝ))) = C) :
    σ (N + K) ≤ C * κ⁻¹ * σ (N + 1) ^ ((m : ℝ) / K) * d m ^ (((K - m : ℕ) : ℝ) / K) := by
  have hK_pos : 0 < K := by omega
  set e : ℝ := 1 / (2 * (K : ℝ))
  have hσ_pow : 0 ≤ σ (N + 1) ^ (2 * m) := pow_nonneg (hσ_nonneg _) _
  have hd_pow : 0 ≤ d m ^ (2 * (K - m)) := pow_nonneg (hd_nonneg _) _
  have hrpow := Real.rpow_le_rpow (pow_nonneg (hσ_nonneg _) _) hprod_le (by positivity : 0 ≤ e)
  rw [rpow_inv_two_mul_nat (hσ_nonneg _) hK_pos] at hrpow
  have hsplit :
      ((κ⁻¹ ^ (2 * K) * F) * σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m))) ^ e =
        ((κ⁻¹ ^ (2 * K)) ^ e * F ^ e) *
          (σ (N + 1) ^ (2 * m)) ^ e * (d m ^ (2 * (K - m))) ^ e := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) hσ_pow) hd_pow,
      Real.mul_rpow (by positivity) hσ_pow, Real.mul_rpow (by positivity) hF]
  rw [hsplit, rpow_inv_two_mul_nat (inv_nonneg.mpr hκ.le) hK_pos, hFC,
    rpow_two_mul_div_two_mul (hσ_nonneg _) m hK_pos,
    rpow_two_mul_div_two_mul (hd_nonneg _) (K - m) hK_pos] at hrpow
  exact hrpow.trans_eq (by ring)

private lemma hilbert_root_step {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n) (hσ_anti : Antitone σ)
    (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ) (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    (N : ℕ) {K m : ℕ} (hm : 1 ≤ m) (hmK : m < K) :
    σ (N + K) ≤
      Real.sqrt 2 * κ⁻¹ * B ^ (((K : ℝ) + m) / (2 * K)) *
        σ (N + 1) ^ ((m : ℝ) / K) * d m ^ (((K - m : ℕ) : ℝ) / K) := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hprod_le :
      σ (N + K) ^ (2 * K) ≤
        (κ⁻¹ ^ (2 * K) * (B ^ (K + m) * (2 : ℝ) ^ K)) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := by
    have h1 := (pow_two_mul_le_prod_of_antitone hσ_nonneg hσ_anti N K).trans (hprod N K m hm hmK)
    have hmid :
        κ⁻¹ ^ (2 * K) * B ^ (K + m) * ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) ≤
          κ⁻¹ ^ (2 * K) * (B ^ (K + m) * (2 : ℝ) ^ K) := by
      have hb := mul_le_mul_of_nonneg_left (Real.div_pow_mul_div_sub_pow_le_two_pow hm hmK)
        (by positivity : 0 ≤ κ⁻¹ ^ (2 * K) * B ^ (K + m))
      rw [mul_assoc (κ⁻¹ ^ (2 * K) * B ^ (K + m))]
      exact hb.trans_eq (mul_assoc (κ⁻¹ ^ (2 * K)) (B ^ (K + m)) ((2 : ℝ) ^ K))
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmid (pow_nonneg (hσ_nonneg _) _)) (pow_nonneg (hd_nonneg _) _))
  have hFC :
      (B ^ (K + m) * (2 : ℝ) ^ K) ^ (1 / (2 * (K : ℝ))) =
        Real.sqrt 2 * B ^ (((K : ℝ) + m) / (2 * K)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast B (K + m), ← Real.rpow_mul hB_pos.le,
      ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
    rw [mul_comm (B ^ _)]
    congr 2
    · field_simp [hK_real.ne']
    · push_cast; ring
  exact (prod_root_extract hσ_nonneg hd_nonneg hκ (by positivity) N K m hm hmK hprod_le
    hFC).trans_eq (by ring)

private lemma banach_root_step {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n) (hσ_anti : Antitone σ)
    (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    (N : ℕ) {K m : ℕ} (hm : 1 ≤ m) (hmK : m < K) :
    σ (N + K) ≤
      Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
        σ (N + 1) ^ ((m : ℝ) / K) * d m ^ (((K - m : ℕ) : ℝ) / K) := by
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hprod_le :
      σ (N + K) ^ (2 * K) ≤
        (κ⁻¹ ^ (2 * K) * (2 * (K : ℝ)) ^ K) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := by
    have h1 := (pow_two_mul_le_prod_of_antitone hσ_nonneg hσ_anti N K).trans (hprod N K m hm hmK)
    have hmid :
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K * ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) ≤
          κ⁻¹ ^ (2 * K) * (2 * (K : ℝ)) ^ K := by
      have hb := mul_le_mul_of_nonneg_left (Real.div_pow_mul_div_sub_pow_le_two_pow hm hmK)
        (by positivity : 0 ≤ κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K)
      calc
        _ = κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
              (((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m)) := by ring
        _ ≤ κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K * (2 : ℝ) ^ K := hb
        _ = κ⁻¹ ^ (2 * K) * (2 * (K : ℝ)) ^ K := by rw [mul_pow]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmid (pow_nonneg (hσ_nonneg _) _)) (pow_nonneg (hd_nonneg _) _))
  have hFC : ((2 * (K : ℝ)) ^ K) ^ (1 / (2 * (K : ℝ))) = Real.sqrt (2 * (K : ℝ)) := by
    rw [← Real.rpow_natCast (2 * (K : ℝ)) K, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
    congr 1; field_simp [hK_real.ne']
  exact prod_root_extract hσ_nonneg hd_nonneg hκ (by positivity) N K m hm hmK hprod_le hFC

end ProductRootHelpers

/-! ### Hilbert-Type Direct Comparison and Rate-Transfer Theorems -/

section HilbertRateTransfer

/-- **Abstract Hilbert weak-greedy direct comparison bound** (retaining `σ 0`):
under the consecutive block squared-error product hypothesis, for all `2 ≤ n` and `1 ≤ m < n`,
`σ n ≤ √2 * κ⁻¹ * B ^ ((n + m) / (2 * n)) * σ 0 ^ (m / n) * d m ^ ((n - m) / n)`. -/
theorem weakGreedy_direct_bound_sigma0 {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ) (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    σ n ≤
      Real.sqrt 2 * κ⁻¹ * B ^ (((n : ℝ) + m) / (2 * n)) *
        σ 0 ^ ((m : ℝ) / n) * d m ^ (((n - m : ℕ) : ℝ) / n) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hstep := hilbert_root_step hσ_nonneg hσ_anti hd_nonneg hκ hB hprod 0 hm hmn
  simp only [zero_add] at hstep
  have hσ1 : σ 1 ^ ((m : ℝ) / n) ≤ σ 0 ^ ((m : ℝ) / n) :=
    Real.rpow_le_rpow (hσ_nonneg 1) (hσ_anti zero_le_one) (by positivity)
  have hd_pow : 0 ≤ d m ^ (((n - m : ℕ) : ℝ) / n) := Real.rpow_nonneg (hd_nonneg _) _
  refine hstep.trans ?_
  gcongr

/-- **Abstract Hilbert weak-greedy direct comparison bound** (when `σ 0 ≤ 1`):
for all `2 ≤ n` and `1 ≤ m < n`,
`σ n ≤ √2 * κ⁻¹ * B ^ ((n + m) / (2 * n)) * d m ^ ((n - m) / n)`. -/
theorem weakGreedy_direct_bound {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ)
    (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    σ n ≤
      Real.sqrt 2 * κ⁻¹ * B ^ (((n : ℝ) + m) / (2 * n)) *
        d m ^ (((n - m : ℕ) : ℝ) / n) := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have h1 := weakGreedy_direct_bound_sigma0 hσ_nonneg hσ_anti hd_nonneg hκ hB hprod hm hmn
  have hσ0_pow : σ 0 ^ ((m : ℝ) / n) ≤ 1 :=
    Real.rpow_le_one (hσ_nonneg 0) hσ0 (by positivity)
  have hd_pow : 0 ≤ d m ^ (((n - m : ℕ) : ℝ) / n) := Real.rpow_nonneg (hd_nonneg _) _
  refine h1.trans ?_
  calc
    Real.sqrt 2 * κ⁻¹ * B ^ (((n : ℝ) + m) / (2 * n)) *
        σ 0 ^ ((m : ℝ) / n) * d m ^ (((n - m : ℕ) : ℝ) / n)
        ≤ Real.sqrt 2 * κ⁻¹ * B ^ (((n : ℝ) + m) / (2 * n)) *
            1 * d m ^ (((n - m : ℕ) : ℝ) / n) := by gcongr
    _ = Real.sqrt 2 * κ⁻¹ * B ^ (((n : ℝ) + m) / (2 * n)) *
            d m ^ (((n - m : ℕ) : ℝ) / n) := by rw [mul_one]

/-- **Abstract Hilbert weak-greedy `4 * s` inductive halving step**:
for every `s ≥ 1`, `σ (4 * s) ≤ √2 * κ⁻¹ * B ^ (3 / 4) * √(σ (2 * s) * d s)`. -/
theorem weakGreedy_quad_bound {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ) (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {s : ℕ} (hs : 1 ≤ s) :
    σ (4 * s) ≤ Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (σ (2 * s) * d s) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hstep := hilbert_root_step hσ_nonneg hσ_anti hd_nonneg hκ hB hprod (2 * s) hs
    (by omega : s < 2 * s)
  have hsum_eq : 2 * s + 2 * s = 4 * s := by omega
  have hsub_eq : 2 * s - s = s := by omega
  rw [hsum_eq, hsub_eq] at hstep
  have hB_exp : (((2 * s : ℕ) : ℝ) + s) / (2 * (2 * s : ℕ)) = (3 : ℝ) / 4 := by
    push_cast
    field_simp [hs_pos.ne']
    ring
  have hhalf : (s : ℝ) / (2 * s : ℕ) = 1 / 2 := by
    push_cast
    field_simp [hs_pos.ne']
  rw [hB_exp, hhalf] at hstep
  have hσ_le : σ (2 * s + 1) ^ ((1 : ℝ) / 2) ≤ σ (2 * s) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (hσ_nonneg _) (hσ_anti (by omega : 2 * s ≤ 2 * s + 1)) (by norm_num)
  have hsqrt_eq :
      σ (2 * s) ^ ((1 : ℝ) / 2) * d s ^ ((1 : ℝ) / 2) = Real.sqrt (σ (2 * s) * d s) := by
    rw [← Real.mul_rpow (hσ_nonneg _) (hd_nonneg _), ← Real.sqrt_eq_rpow]
  refine hstep.trans ?_
  calc
    Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) *
        σ (2 * s + 1) ^ ((1 : ℝ) / 2) * d s ^ ((1 : ℝ) / 2)
        ≤ Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) *
            (σ (2 * s) ^ ((1 : ℝ) / 2) * d s ^ ((1 : ℝ) / 2)) := by
          rw [mul_assoc (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hσ_le (Real.rpow_nonneg (hd_nonneg _) _))
            (by positivity)
    _ = Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (σ (2 * s) * d s) := by
          rw [hsqrt_eq]

/-- **Abstract Hilbert weak-greedy `2 * n` halving bound** (when `σ 0 ≤ 1`):
for every `n ≥ 1`, `σ (2 * n) ≤ √2 * κ⁻¹ * B ^ (3 / 4) * √(d n)`. -/
theorem weakGreedy_halving_bound {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ)
    (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {n : ℕ} (hn : 1 ≤ n) :
    σ (2 * n) ≤ Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (d n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdir := weakGreedy_direct_bound hσ_nonneg hσ_anti hσ0 hd_nonneg hκ hB hprod hn
    (by omega : n < 2 * n)
  have hB_exp : (((2 * n : ℕ) : ℝ) + n) / (2 * (2 * n : ℕ)) = (3 : ℝ) / 4 := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  have hsub_eq : 2 * n - n = n := by omega
  have hd_exp : (((n : ℕ) : ℝ) / (2 * n : ℕ)) = 1 / 2 := by
    push_cast
    field_simp [hn_pos.ne']
  rw [hB_exp, hsub_eq, hd_exp, ← Real.sqrt_eq_rpow] at hdir
  exact hdir

/-- **Abstract Hilbert weak-greedy polynomial rate transfer**:
if `d n ≤ C₀ * n ^ (-α)` for all `n ≥ 1` (`α ≥ 0`, `C₀ ≥ 0`), then for all `n ≥ 1`,
`σ n ≤ max (2 ^ (5 * α + 1) * κ⁻¹ ^ 2 * B ^ (3 / 2) * C₀) (3 ^ α) * n ^ (-α)`. -/
theorem weakGreedy_poly_rate_transfer {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ)
    (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {α C₀ : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * (n : ℝ) ^ (-α)) :
    let C₁ : ℝ := max ((2 : ℝ) ^ (5 * α + 1) * κ⁻¹ ^ 2 * B ^ ((3 : ℝ) / 2) * C₀) ((3 : ℝ) ^ α)
    ∀ n : ℕ, 1 ≤ n → σ n ≤ C₁ * (n : ℝ) ^ (-α) := by
  intro C₁ n
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hC₁_nonneg : 0 ≤ C₁ := le_trans (by positivity) (le_max_right _ _)
    by_cases hn4 : n ≤ 3
    · have hbase : (n : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn4) hα
      have h3_le : (3 : ℝ) ^ α ≤ C₁ := le_max_right _ _
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1_le : 1 ≤ C₁ * (n : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn_pos _)]
        exact hbase.trans h3_le
      exact (hσ_anti (Nat.zero_le n)).trans (hσ0.trans h1_le)
    · have hn_ge4 : 4 ≤ n := by omega
      set s : ℕ := n / 4
      have hs : 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      have h2s_lt : 2 * s < n := by omega
      have h4s_le : 4 * s ≤ n := by omega
      have hn_lt_8s : (n : ℝ) < 8 * s := by
        have hlt : n < 8 * s := by omega
        exact_mod_cast hlt
      have hσ_2s := ih (2 * s) h2s_lt (by omega)
      have hquad := weakGreedy_quad_bound hσ_nonneg hσ_anti hd_nonneg hκ hB hprod hs
      have hd_s := hd s hs
      have hmul_inside :
          σ (2 * s) * d s ≤
            (C₁ * (2 : ℝ) ^ (-α) * C₀) * ((s : ℝ) ^ (-α)) ^ 2 := by
        have h2s_pow : ((2 * s : ℕ) : ℝ) ^ (-α) = (2 : ℝ) ^ (-α) * (s : ℝ) ^ (-α) := by
          push_cast
          exact Real.mul_rpow (by norm_num) hs_pos.le
        have h1 : σ (2 * s) * d s ≤
            (C₁ * ((2 * s : ℕ) : ℝ) ^ (-α)) * (C₀ * (s : ℝ) ^ (-α)) :=
          mul_le_mul hσ_2s hd_s (hd_nonneg s) (by positivity)
        rw [h2s_pow] at h1
        exact h1.trans_eq (by ring)
      have hsqrt_le :
          Real.sqrt (σ (2 * s) * d s) ≤
            Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) * (s : ℝ) ^ (-α) := by
        have h1 := Real.sqrt_le_sqrt hmul_inside
        calc
          Real.sqrt (σ (2 * s) * d s)
              ≤ Real.sqrt ((C₁ * (2 : ℝ) ^ (-α) * C₀) * ((s : ℝ) ^ (-α)) ^ 2) := h1
          _ = Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) * Real.sqrt (((s : ℝ) ^ (-α)) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) * (s : ℝ) ^ (-α) := by
              rw [Real.sqrt_sq (Real.rpow_nonneg hs_pos.le _)]
      have hσ_n_4s : σ n ≤ σ (4 * s) := hσ_anti h4s_le
      have h4s_bound :
          σ (4 * s) ≤
            (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) *
              Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀)) * (s : ℝ) ^ (-α) := by
        calc
          σ (4 * s) ≤ Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (σ (2 * s) * d s) :=
              hquad
          _ ≤ Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) *
                (Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) * (s : ℝ) ^ (-α)) := by gcongr
          _ = (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) *
                Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀)) * (s : ℝ) ^ (-α) := by ring
      have hs_pow_le : (s : ℝ) ^ (-α) ≤ (8 : ℝ) ^ α * (n : ℝ) ^ (-α) := by
        have h8s : (8 : ℝ) ^ (-α) * (s : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α) := by
          rw [← Real.mul_rpow (by norm_num) hs_pos.le]
          exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hn) hn_lt_8s.le (neg_nonpos.mpr hα)
        have h8_inv : (8 : ℝ) ^ α * (8 : ℝ) ^ (-α) = 1 := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
        calc
          (s : ℝ) ^ (-α) = (8 : ℝ) ^ α * ((8 : ℝ) ^ (-α) * (s : ℝ) ^ (-α)) := by
              rw [← mul_assoc, h8_inv, one_mul]
          _ ≤ (8 : ℝ) ^ α * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left h8s (by positivity)
      have hcoeff :
          Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) *
              (8 : ℝ) ^ α ≤ C₁ := by
        have h8_eq : ((8 : ℝ) ^ α) ^ 2 = (2 : ℝ) ^ (6 * α) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hB_sq : (B ^ ((3 : ℝ) / 4)) ^ 2 = B ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (zero_le_one.trans hB)]
          congr 1; norm_num
        have h2pow_eq : (2 : ℝ) ^ (6 * α) * (2 : ℝ) ^ (-α) * 2 = (2 : ℝ) ^ (5 * α + 1) := by
          conv_lhs => rhs; rw [← Real.rpow_one 2]
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
        have hsq :
            (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) *
                (8 : ℝ) ^ α) ^ 2 ≤ C₁ ^ 2 := by
          calc
            _ = (Real.sqrt 2) ^ 2 * κ⁻¹ ^ 2 * (B ^ ((3 : ℝ) / 4)) ^ 2 *
                  (Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀)) ^ 2 * ((8 : ℝ) ^ α) ^ 2 := by ring
            _ = C₁ * (((2 : ℝ) ^ (6 * α) * (2 : ℝ) ^ (-α) * 2) * κ⁻¹ ^ 2 *
                  B ^ ((3 : ℝ) / 2) * C₀) := by
                rw [Real.sq_sqrt (by norm_num), hB_sq, Real.sq_sqrt (by positivity), h8_eq]; ring
            _ = C₁ * ((2 : ℝ) ^ (5 * α + 1) * κ⁻¹ ^ 2 * B ^ ((3 : ℝ) / 2) * C₀) := by rw [h2pow_eq]
            _ ≤ C₁ * C₁ := mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁_nonneg
            _ = C₁ ^ 2 := (sq C₁).symm
        exact le_of_sq_le_sq hsq hC₁_nonneg
      calc
        σ n ≤ σ (4 * s) := hσ_n_4s
        _ ≤ (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀)) *
              (s : ℝ) ^ (-α) := h4s_bound
        _ ≤ (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4) * Real.sqrt (C₁ * (2 : ℝ) ^ (-α) * C₀) *
              (8 : ℝ) ^ α) * (n : ℝ) ^ (-α) := by
            refine (mul_le_mul_of_nonneg_left hs_pow_le (by positivity)).trans_eq (by ring)
        _ ≤ C₁ * (n : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma exp_rate_transfer_core {σ d g : ℕ → ℝ} (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1)
    (hg_ge1 : ∀ n, 1 ≤ n → 1 ≤ g n) (hg_mono : Monotone g)
    {M α C₀ c₀ C₁ c₁ : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hC₁_gt : 1 < C₁) (hC₁_left : M * Real.sqrt C₀ ≤ C₁)
    (hc₁_le_log : c₁ ≤ Real.log C₁) (hc₁_le_rate : c₁ ≤ (2 : ℝ) ^ (-1 - 2 * α) * c₀)
    (hc₁_nonneg : 0 ≤ c₁)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α))
    (hhalv : ∀ s : ℕ, 1 ≤ s → σ (2 * s) ≤ M * g (2 * s) * Real.sqrt (d s)) :
    ∀ n : ℕ, 1 ≤ n → σ n ≤ C₁ * g n * Real.exp (-c₁ * (n : ℝ) ^ α) := by
  intro n hn
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁_gt
  rcases Nat.eq_or_lt_of_le hn with rfl | hn_ge2
  · have h1 : (1 : ℝ) ≤ C₁ * g 1 * Real.exp (-c₁ * ((1 : ℕ) : ℝ) ^ α) := by
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      have hg1 : 1 ≤ g 1 := hg_ge1 1 le_rfl
      calc
        (1 : ℝ) = C₁ * Real.exp (-Real.log C₁) := by
            rw [Real.exp_neg, Real.exp_log hC₁_pos, mul_inv_cancel₀ hC₁_pos.ne']
        _ ≤ C₁ * g 1 * Real.exp (-c₁) := by
            have hC₁g : C₁ ≤ C₁ * g 1 := le_mul_of_one_le_right hC₁_pos.le hg1
            exact mul_le_mul hC₁g (Real.exp_le_exp.mpr (neg_le_neg hc₁_le_log))
              (Real.exp_pos _).le (mul_nonneg hC₁_pos.le (zero_le_one.trans hg1))
    exact (hσ_anti zero_le_one).trans (hσ0.trans h1)
  · set s : ℕ := n / 2
    have hs : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have h2s_le : 2 * s ≤ n := by omega
    have hn_le_4s : (n : ℝ) ≤ 4 * s := by
      have hle : n ≤ 4 * s := by omega
      exact_mod_cast hle
    have hds := hd s hs
    have hsqrt_ds :
        Real.sqrt (d s) ≤ Real.sqrt C₀ * Real.exp (-(c₀ / 2) * (s : ℝ) ^ α) := by
      have h1 := Real.sqrt_le_sqrt hds
      rw [Real.sqrt_mul hC₀] at h1
      refine h1.trans_eq ?_
      congr 1
      have h2 :
          Real.exp (-c₀ * (s : ℝ) ^ α) =
            Real.exp (-(c₀ / 2) * (s : ℝ) ^ α) * Real.exp (-(c₀ / 2) * (s : ℝ) ^ α) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hexp_cmp : c₁ * (n : ℝ) ^ α ≤ (c₀ / 2) * (s : ℝ) ^ α := by
      have hpow_le : (n : ℝ) ^ α ≤ (4 : ℝ) ^ α * (s : ℝ) ^ α := by
        have h1 : (n : ℝ) ^ α ≤ (4 * (s : ℝ)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_4s hα
        rwa [Real.mul_rpow (by norm_num) hs_pos.le] at h1
      have h4_eq : (2 : ℝ) ^ (-1 - 2 * α) * (4 : ℝ) ^ α = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        have hsum : -1 - 2 * α + 2 * α = (-1 : ℝ) := by ring
        rw [hsum, Real.rpow_neg_one]
        norm_num
      calc
        c₁ * (n : ℝ) ^ α ≤ c₁ * ((4 : ℝ) ^ α * (s : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_left hpow_le hc₁_nonneg
        _ ≤ ((2 : ℝ) ^ (-1 - 2 * α) * c₀) * ((4 : ℝ) ^ α * (s : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_right hc₁_le_rate (by positivity)
        _ = ((2 : ℝ) ^ (-1 - 2 * α) * (4 : ℝ) ^ α) * c₀ * (s : ℝ) ^ α := by ring
        _ = (c₀ / 2) * (s : ℝ) ^ α := by rw [h4_eq]; ring
    have hg_2s : g (2 * s) ≤ g n := hg_mono h2s_le
    have hg_nonneg : 0 ≤ g (2 * s) := zero_le_one.trans (hg_ge1 (2 * s) (by omega))
    calc
      σ n ≤ σ (2 * s) := hσ_anti h2s_le
      _ ≤ M * g (2 * s) * Real.sqrt (d s) := hhalv s hs
      _ ≤ M * g (2 * s) * (Real.sqrt C₀ * Real.exp (-(c₀ / 2) * (s : ℝ) ^ α)) :=
          mul_le_mul_of_nonneg_left hsqrt_ds (mul_nonneg hM hg_nonneg)
      _ = (M * Real.sqrt C₀) * g (2 * s) * Real.exp (-(c₀ / 2) * (s : ℝ) ^ α) := by ring
      _ ≤ C₁ * g n * Real.exp (-c₁ * (n : ℝ) ^ α) := by
          refine mul_le_mul (mul_le_mul hC₁_left hg_2s hg_nonneg hC₁_pos.le)
            (Real.exp_le_exp.mpr (by linarith only [hexp_cmp])) (Real.exp_pos _).le
            (mul_nonneg hC₁_pos.le (hg_nonneg.trans hg_2s))

/-- **Abstract Hilbert weak-greedy stretched-exponential rate transfer**:
if `d n ≤ C₀ * exp (-c₀ * n ^ α)` for all `n ≥ 1` (`α ≥ 0`, `C₀ ≥ 0`, `c₀ ≥ 0`, `ε > 0`),
then setting `C₁ := max (√(2 * C₀) * κ⁻¹ * B ^ (3 / 4)) (1 + ε)` and
`c₁ := min (2 ^ (-1 - 2 * α) * c₀) (log C₁)`, we have `σ n ≤ C₁ * exp (-c₁ * n ^ α)`
for all `n ≥ 1`. -/
theorem weakGreedy_exp_rate_transfer {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ B : ℝ} (hκ : 0 < κ)
    (hB : 1 ≤ B)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * B ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {α C₀ c₀ ε : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α)) :
    let C₁ : ℝ := max (Real.sqrt (2 * C₀) * κ⁻¹ * B ^ ((3 : ℝ) / 4)) (1 + ε)
    let c₁ : ℝ := min ((2 : ℝ) ^ (-1 - 2 * α) * c₀) (Real.log C₁)
    ∀ n : ℕ, 1 ≤ n → σ n ≤ C₁ * Real.exp (-c₁ * (n : ℝ) ^ α) := by
  intro C₁ c₁ n hn
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  have hC₁_gt : 1 < C₁ := (lt_add_of_pos_right 1 hε).trans_le (le_max_right _ _)
  have hfront :
      (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4)) * Real.sqrt C₀ ≤ C₁ := by
    calc
      (Real.sqrt 2 * κ⁻¹ * B ^ ((3 : ℝ) / 4)) * Real.sqrt C₀
          = (Real.sqrt 2 * Real.sqrt C₀) * κ⁻¹ * B ^ ((3 : ℝ) / 4) := by ring
      _ = Real.sqrt (2 * C₀) * κ⁻¹ * B ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_mul (by norm_num) C₀]
      _ ≤ C₁ := le_max_left _ _
  have hcore := exp_rate_transfer_core (g := fun _ ↦ (1 : ℝ)) hσ_anti hσ0 (fun _ _ ↦ le_rfl)
    monotone_const (by positivity) hα hC₀ hC₁_gt hfront (min_le_right _ _) (min_le_left _ _)
    (le_min (by positivity) (Real.log_nonneg hC₁_gt.le)) hd (fun s hs ↦ by
      simpa only [mul_one] using
        weakGreedy_halving_bound hσ_nonneg hσ_anti hσ0 hd_nonneg hκ hB hprod hs)
  simpa only [mul_one] using hcore n hn

end HilbertRateTransfer

/-! ### Banach-Type Direct Comparison and Rate-Transfer Theorems -/

section BanachRateTransfer

/-- **Abstract Banach weak-greedy direct comparison bound** (when `σ 0 ≤ 1`):
under the consecutive block squared-error product hypothesis with the dual factor `K ^ K`,
for all `2 ≤ n` and `1 ≤ m < n`,
`σ n ≤ √(2 * n) * κ⁻¹ * d m ^ ((n - m) / n)`. -/
theorem weakGreedy_banach_direct_bound {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    σ n ≤ Real.sqrt (2 * (n : ℝ)) * κ⁻¹ * d m ^ (((n - m : ℕ) : ℝ) / n) := by
  have hstep := banach_root_step hσ_nonneg hσ_anti hd_nonneg hκ hprod 0 hm hmn
  simp only [zero_add] at hstep
  have hσ1 : σ 1 ^ ((m : ℝ) / n) ≤ 1 :=
    Real.rpow_le_one (hσ_nonneg 1) ((hσ_anti zero_le_one).trans hσ0) (by positivity)
  have hd_pow : 0 ≤ d m ^ (((n - m : ℕ) : ℝ) / n) := Real.rpow_nonneg (hd_nonneg _) _
  refine hstep.trans ?_
  calc
    Real.sqrt (2 * (n : ℝ)) * κ⁻¹ * σ 1 ^ ((m : ℝ) / n) * d m ^ (((n - m : ℕ) : ℝ) / n)
        ≤ Real.sqrt (2 * (n : ℝ)) * κ⁻¹ * 1 * d m ^ (((n - m : ℕ) : ℝ) / n) := by gcongr
    _ = Real.sqrt (2 * (n : ℝ)) * κ⁻¹ * d m ^ (((n - m : ℕ) : ℝ) / n) := by rw [mul_one]

/-- **Abstract Banach weak-greedy `2 * n` halving bound** (when `σ 0 ≤ 1`):
for every `n ≥ 1`, `σ (2 * n) ≤ √(4 * n) * κ⁻¹ * √(d n)`. -/
theorem weakGreedy_banach_halving_bound {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {n : ℕ} (hn : 1 ≤ n) :
    σ (2 * n) ≤ Real.sqrt (4 * (n : ℝ)) * κ⁻¹ * Real.sqrt (d n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdir := weakGreedy_banach_direct_bound hσ_nonneg hσ_anti hσ0 hd_nonneg hκ hprod hn
    (by omega : n < 2 * n)
  have h2_eq : 2 * ((2 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
  have hsub_eq : 2 * n - n = n := by omega
  have hd_exp : (((n : ℕ) : ℝ) / (2 * n : ℕ)) = 1 / 2 := by
    push_cast
    field_simp [hn_pos.ne']
  rw [h2_eq, hsub_eq, hd_exp, ← Real.sqrt_eq_rpow] at hdir
  exact hdir

private lemma two_mul_add_one_le_two_pow {K : ℕ} (hK : 4 ≤ K) : 2 * K + 1 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2 : 2 ≤ 2 ^ k := by
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    calc
      2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h2
      _ = 2 ^ (k + 1) := by ring

private lemma banach_poly_rpow_step_le {K n : ℕ} (hK : 4 ≤ K) (h2K : 2 * K ≤ n)
    (hn : n ≤ 2 * K + 1) {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2 + β))) ≤ Real.sqrt 2 := by
  have hn_nat_pos : 0 < n := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat_pos
  have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt_le : Real.sqrt (2 * (K : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2K) (by norm_num)
  have hexp_le : -((1 - (1 : ℝ) / K) * (1 / 2 + β)) ≤ -((1 - (1 : ℝ) / K) * (1 / 2)) := by
    have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hnonneg : 0 ≤ 1 - (1 : ℝ) / K := sub_nonneg.mpr (div_le_one_of_le₀ hK_ge1 hK_pos.le)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ 1 / 2 + β) hnonneg]
  have hrpow_cmp :
      (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2 + β))) ≤
        (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2))) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_n hexp_le
  have hsum_exp : -((1 - (1 : ℝ) / K) * (1 / 2)) + (1 / 2 : ℝ) = 1 / (2 * (K : ℝ)) := by
    field_simp [hK_pos.ne']
    ring
  have hcomb :
      Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2 + β))) ≤
        (n : ℝ) ^ (1 / (2 * (K : ℝ))) := by
    calc
      Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2 + β)))
          ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-((1 - (1 : ℝ) / K) * (1 / 2))) :=
            mul_le_mul hsqrt_le hrpow_cmp (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ = (n : ℝ) ^ (1 / (2 * (K : ℝ))) := by
            rw [← Real.rpow_add hn_pos, add_comm, hsum_exp]
  have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast hn.trans (two_mul_add_one_le_two_pow hK)
  have h2K_rpow : ((n : ℝ) ^ (1 / (2 * (K : ℝ)))) ≤ Real.sqrt 2 := by
    have h := Real.rpow_le_rpow hn_pos.le hn_pow (by positivity : 0 ≤ 1 / (2 * (K : ℝ)))
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num)] at h
    rw [Real.sqrt_eq_rpow]
    refine h.trans_eq ?_
    congr 1
    field_simp [hK_pos.ne']
  exact hcomb.trans h2K_rpow

private lemma banach_poly_sqrt_n_factor {K n m : ℕ} (hK : 4 ≤ K) (h2K : 2 * K ≤ n)
    (hn : n ≤ 2 * K + 1) {β : ℝ} (hβ : 0 < β)
    (hm_def : m = max 1 (Nat.floor ((K : ℝ) * (2 * β / (2 * β + 1))))) :
    let θ : ℝ := (m : ℝ) / K
    Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) ≤ Real.sqrt 2 := by
  intro θ
  set q : ℝ := 2 * β / (2 * β + 1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hq_pos : 0 < q := by positivity
  rcases le_or_gt ((K : ℝ) * q) 1 with hKq | hKq
  · have hfl : Nat.floor ((K : ℝ) * q) ≤ 1 := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans hKq
    have hm_eq1 : m = 1 := hm_def.trans (max_eq_left hfl)
    have hθ_eq : 1 - θ = 1 - 1 / (K : ℝ) := by simp [θ, hm_eq1]
    rw [hθ_eq]
    exact banach_poly_rpow_step_le hK h2K hn hβ
  · have h1_fl : 1 ≤ Nat.floor ((K : ℝ) * q) :=
      (Nat.le_floor_iff (by positivity)).mpr (by simpa using hKq.le)
    have hm_eq : m = Nat.floor ((K : ℝ) * q) := hm_def.trans (max_eq_right h1_fl)
    have hm_le_Kq : (m : ℝ) ≤ (K : ℝ) * q := by
      rw [hm_eq]; exact Nat.floor_le (by positivity)
    have hθ_le_q : θ ≤ q := (div_le_iff₀ hK_pos).mpr (hm_le_Kq.trans_eq (mul_comm _ _))
    have h1mθ_ge : 1 / (2 * β + 1) ≤ 1 - θ := by
      have h1q : 1 - q = 1 / (2 * β + 1) := by
        simp only [q]
        field_simp [(by positivity : 2 * β + 1 ≠ 0)]
        ring
      linarith only [h1q, hθ_le_q]
    have hexp_ge : 1 / 2 ≤ (1 - θ) * (1 / 2 + β) := by
      have hprod_eq : (1 / (2 * β + 1)) * (1 / 2 + β) = 1 / 2 := by
        field_simp [(by positivity : 2 * β + 1 ≠ 0)]
        ring
      calc
        1 / 2 = (1 / (2 * β + 1)) * (1 / 2 + β) := hprod_eq.symm
        _ ≤ (1 - θ) * (1 / 2 + β) := mul_le_mul_of_nonneg_right h1mθ_ge (by positivity)
    have h1_le_n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hrpow_le : (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_n (by linarith only [hexp_ge])
    have hsqrt2K_le : Real.sqrt (2 * (K : ℝ)) ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2K) (by norm_num)
    have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    calc
      Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β)))
          ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hsqrt2K_le hrpow_le (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ Real.sqrt 2 := h1_le_sqrt2

private lemma banach_poly_ind_step {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {α β C₀ C₁ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ_half : β < 1 / 2) (hC₀ : 0 ≤ C₀)
    (hC₁_pos : 0 < C₁)
    (hC₁_left : C₀ * (4 : ℝ) ^ (4 * α + 1) * κ⁻¹ ^ 4 * (((2 * β + 1) / (2 * β)) ^ α) ≤ C₁)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * (n : ℝ) ^ (-α))
    {n : ℕ} (hn_ge8 : 8 ≤ n)
    (ih : ∀ k < n, 1 ≤ k → σ k ≤ C₁ * (k : ℝ) ^ (-α + 1 / 2 + β)) :
    σ n ≤ C₁ * (n : ℝ) ^ (-α + 1 / 2 + β) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set K : ℕ := n / 2
  set N : ℕ := n - K
  have hK_ge4 : 4 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  have hNK : N + K = n := by omega
  have h2K_le_n : 2 * K ≤ n := by omega
  have hn_le_2K1 : n ≤ 2 * K + 1 := by omega
  have hn_le_2N1 : (n : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
    have hlt : n ≤ 2 * (N + 1) := by omega
    exact_mod_cast hlt
  have hN1_lt_n : N + 1 < n := by omega
  have hN1_pos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  set q : ℝ := 2 * β / (2 * β + 1)
  have hq_pos : 0 < q := by positivity
  have hq_lt_half : q < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hβ_half]
  set m : ℕ := max 1 (Nat.floor ((K : ℝ) * q))
  have hm_ge1 : 1 ≤ m := le_max_left _ _
  have hm_lt_K : m < K := by
    rcases le_total (Nat.floor ((K : ℝ) * q)) 1 with hm1 | hm1
    · have : m = 1 := max_eq_left hm1
      omega
    · have : m = Nat.floor ((K : ℝ) * q) := max_eq_right hm1
      rw [this]
      have hm_real : (Nat.floor ((K : ℝ) * q) : ℝ) ≤ (K : ℝ) * q := Nat.floor_le (by positivity)
      have hKq_lt : (K : ℝ) * q < (K : ℝ) := by nlinarith only [hq_lt_half, hK_pos]
      exact_mod_cast hm_real.trans_lt hKq_lt
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  set θ : ℝ := (m : ℝ) / K
  have hθ_pos : 0 < θ := div_pos hm_pos hK_pos
  have hθ_lt_half : θ < 1 / 2 := by
    have hm_le_half : (m : ℝ) < (K : ℝ) / 2 := by
      rcases le_or_gt ((K : ℝ) * q) 1 with hKq | hKq
      · have hfl : Nat.floor ((K : ℝ) * q) ≤ 1 := by
          exact_mod_cast (Nat.floor_le (by positivity)).trans hKq
        have hm_eq1 : m = 1 := max_eq_left hfl
        rw [hm_eq1, Nat.cast_one]
        linarith only [show (4 : ℝ) ≤ K from by exact_mod_cast hK_ge4]
      · have hfl_le : (Nat.floor ((K : ℝ) * q) : ℝ) ≤ (K : ℝ) * q := Nat.floor_le (by positivity)
        have h1_fl : 1 ≤ Nat.floor ((K : ℝ) * q) :=
          (Nat.le_floor_iff (by positivity)).mpr (by simpa using hKq.le)
        have hm_eq : m = Nat.floor ((K : ℝ) * q) := max_eq_right h1_fl
        rw [hm_eq]
        exact hfl_le.trans_lt (by nlinarith only [hq_lt_half, hK_pos])
    exact (div_lt_div_iff₀ hK_pos (by norm_num)).mpr (by linarith only [hm_le_half])
  have h1mθ_eq : 1 - θ = (((K - m : ℕ) : ℝ) / K) := by
    rw [Nat.cast_sub hm_lt_K.le]
    simp only [θ]
    field_simp [hK_pos.ne']
  have h1mθ_pos : 0 < 1 - θ := by linarith only [hθ_lt_half]
  have hroot := banach_root_step hσ_nonneg hσ_anti hd_nonneg hκ hprod N hm_ge1 hm_lt_K
  rw [hNK, ← h1mθ_eq] at hroot
  have hσ_N1 := ih (N + 1) hN1_lt_n (by omega)
  have hd_m := hd m hm_ge1
  have hq_div_m : q / m ≤ 2 / K := by
    rcases le_or_gt ((K : ℝ) * q) 1 with hKq | hKq
    · have hfl : Nat.floor ((K : ℝ) * q) ≤ 1 := by
        exact_mod_cast (Nat.floor_le (by positivity)).trans hKq
      have hm_eq1 : m = 1 := max_eq_left hfl
      rw [hm_eq1, Nat.cast_one, div_one]
      have hq_lt_invK : q ≤ 1 / K := (le_div_iff₀' hK_pos).mpr hKq
      exact hq_lt_invK.trans (by gcongr; norm_num)
    · have h1_fl : 1 ≤ Nat.floor ((K : ℝ) * q) :=
        (Nat.le_floor_iff (by positivity)).mpr (by simpa using hKq.le)
      have hm_eq : m = Nat.floor ((K : ℝ) * q) := max_eq_right h1_fl
      have hfl_ge : (K : ℝ) * q / 2 ≤ (m : ℝ) := by
        rw [hm_eq]
        rcases lt_or_ge ((K : ℝ) * q) 2 with hKq2 | hKq2
        · have h1m : (1 : ℝ) ≤ Nat.floor ((K : ℝ) * q) := by exact_mod_cast h1_fl
          linarith only [hKq2, h1m]
        · have hgt : (K : ℝ) * q - 1 < Nat.floor ((K : ℝ) * q) := by
            linarith only [Nat.lt_floor_add_one ((K : ℝ) * q)]
          linarith only [hKq2, hgt]
      rw [div_le_div_iff₀ hm_pos hK_pos]
      linarith only [hfl_ge]
  have hC0_le : C₀ ≤ C₁ * (4 : ℝ) ^ (-(4 * α + 1)) * κ ^ 4 * q ^ α := by
    have hq_inv : (2 * β + 1) / (2 * β) = q⁻¹ := by simp [q]
    have hA : C₀ * (4 : ℝ) ^ (4 * α + 1) * κ⁻¹ ^ 4 * (q ^ α)⁻¹ ≤ C₁ := by
      rwa [hq_inv, Real.inv_rpow hq_pos.le] at hC₁_left
    have h4_inv : ((4 : ℝ) ^ (4 * α + 1))⁻¹ = (4 : ℝ) ^ (-(4 * α + 1)) :=
      (Real.rpow_neg (by norm_num) _).symm
    calc
      C₀ = (C₀ * (4 : ℝ) ^ (4 * α + 1) * κ⁻¹ ^ 4 * (q ^ α)⁻¹) *
            ((4 : ℝ) ^ (4 * α + 1))⁻¹ * κ ^ 4 * q ^ α := by
          have hqα : q ^ α ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
          have h4α : (4 : ℝ) ^ (4 * α + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          field_simp [hqα, h4α, hκ.ne']
      _ ≤ C₁ * (4 : ℝ) ^ (-(4 * α + 1)) * κ ^ 4 * q ^ α := by
          rw [h4_inv]
          gcongr
  have hC0_1mθ :
      C₁ ^ θ * C₀ ^ (1 - θ) ≤
        C₁ * ((4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * κ ^ (4 * (1 - θ)) * q ^ (α * (1 - θ))) := by
    have h1 := Real.rpow_le_rpow hC₀ hC0_le h1mθ_pos.le
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow (by positivity) (pow_nonneg hκ.le _),
      Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast κ 4, ← Real.rpow_mul hκ.le,
      ← Real.rpow_mul hq_pos.le] at h1
    have hC₁_split : C₁ ^ θ * C₁ ^ (1 - θ) = C₁ := by
      rw [← Real.rpow_add hC₁_pos, add_sub_cancel, Real.rpow_one]
    calc
      C₁ ^ θ * C₀ ^ (1 - θ)
          ≤ C₁ ^ θ * (C₁ ^ (1 - θ) * (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) *
              κ ^ (4 * (1 - θ)) * q ^ (α * (1 - θ))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC₁_pos.le _)
      _ = (C₁ ^ θ * C₁ ^ (1 - θ)) * ((4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) *
            κ ^ (4 * (1 - θ)) * q ^ (α * (1 - θ))) := by ring
      _ = C₁ * ((4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * κ ^ (4 * (1 - θ)) *
            q ^ (α * (1 - θ))) := by rw [hC₁_split]
  have hκ_factor : κ⁻¹ * κ ^ (4 * (1 - θ)) ≤ 1 := by
    have hpow : κ ^ (4 * (1 - θ)) ≤ κ := by
      have hexp : (1 : ℝ) ≤ 4 * (1 - θ) := by linarith only [hθ_lt_half]
      calc
        κ ^ (4 * (1 - θ)) ≤ κ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hκ hκ1 hexp
        _ = κ := Real.rpow_one κ
    calc
      κ⁻¹ * κ ^ (4 * (1 - θ)) ≤ κ⁻¹ * κ := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hκ.le)
      _ = 1 := inv_mul_cancel₀ hκ.ne'
  have h4_factor : (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) := by
    have hexp : -(4 * α + 1) * (1 - θ) ≤ -(4 * α + 1) / 2 := by
      have h4a : 0 ≤ 4 * α + 1 := by positivity
      nlinarith only [h4a, hθ_lt_half]
    calc
      (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ))
          ≤ (4 : ℝ) ^ (-(4 * α + 1) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (-(4 * α + 1) / 2) := by norm_num
      _ = (2 : ℝ) ^ (-(4 * α + 1)) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; ring
      _ = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-4 * α) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) := by rw [Real.rpow_neg_one]; norm_num
  have hq_m_pow : q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ)) ≤
      ((2 : ℝ) / K) ^ (α * (1 - θ)) := by
    have h0 : q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ)) = (q / m) ^ (α * (1 - θ)) := by
      have hneg : (-α * (1 - θ) : ℝ) = -(α * (1 - θ)) := by ring
      rw [hneg, Real.rpow_neg hm_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hq_pos.le hm_pos.le]
    rw [h0]
    exact Real.rpow_le_rpow (by positivity) hq_div_m (by positivity)
  have hN1_bound :
      ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) ≤
        (2 : ℝ) ^ (α * θ) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by
    by_cases he : -α + 1 / 2 + β ≤ 0
    · have he_nonpos : (-α + 1 / 2 + β) * θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg he hθ_pos.le
      have h1 : ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) ≤
          ((n : ℝ) / 2) ^ ((-α + 1 / 2 + β) * θ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hn_le_2N1]) he_nonpos
      have hdiv : ((n : ℝ) / 2) ^ ((-α + 1 / 2 + β) * θ) =
          (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (2 : ℝ) ^ (-((-α + 1 / 2 + β) * θ)) := by
        rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      rw [hdiv] at h1
      have h2exp : -((-α + 1 / 2 + β) * θ) ≤ α * θ := by
        have hneg_prod : -(1 / 2 + β) * θ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith only [hβ]) hθ_pos.le
        linarith only [hneg_prod]
      have h2pow : (2 : ℝ) ^ (-((-α + 1 / 2 + β) * θ)) ≤ (2 : ℝ) ^ (α * θ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2exp
      calc
        ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ)
            ≤ (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (2 : ℝ) ^ (-((-α + 1 / 2 + β) * θ)) := h1
        _ ≤ (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (2 : ℝ) ^ (α * θ) :=
            mul_le_mul_of_nonneg_left h2pow (Real.rpow_nonneg hn_pos.le _)
        _ = (2 : ℝ) ^ (α * θ) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by ring
    · push Not at he
      have hN1_le_n : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN1_lt_n.le
      have h1 : ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) ≤
          (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) :=
        Real.rpow_le_rpow hN1_pos.le hN1_le_n (mul_pos he hθ_pos).le
      have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (α * θ) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      calc
        ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ)
            ≤ 1 * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by simpa using h1
        _ ≤ (2 : ℝ) ^ (α * θ) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) :=
            mul_le_mul_of_nonneg_right h1_le_2 (Real.rpow_nonneg hn_pos.le _)
  have hK_ratio : ((2 : ℝ) / K) ^ (α * (1 - θ)) ≤
      (2 : ℝ) ^ (3 * α * (1 - θ)) * (n : ℝ) ^ (-α * (1 - θ)) := by
    have h_n_le_4K : (n : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * K)
    have h_invK : (2 : ℝ) / K ≤ 8 / (n : ℝ) := by
      rw [div_le_div_iff₀ hK_pos hn_pos]
      linarith only [h_n_le_4K]
    have h1 := Real.rpow_le_rpow (by positivity) h_invK (by positivity : 0 ≤ α * (1 - θ))
    have h8div : ((8 : ℝ) / (n : ℝ)) ^ (α * (1 - θ)) =
        (8 : ℝ) ^ (α * (1 - θ)) * (n : ℝ) ^ (-α * (1 - θ)) := by
      rw [Real.div_rpow (by norm_num) hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      have hexp : -(α * (1 - θ)) = -α * (1 - θ) := by ring
      rw [hexp]
    have h8_eq : (8 : ℝ) ^ (α * (1 - θ)) = (2 : ℝ) ^ (3 * α * (1 - θ)) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    exact h1.trans_eq (by rw [h8div, h8_eq])
  have h2_total :
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) * (2 : ℝ) ^ (3 * α * (1 - θ)) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) := by
    have hsum : -4 * α + α * θ + 3 * α * (1 - θ) ≤ -α := by
      nlinarith only [hα.le, hθ_pos.le]
    have hcomb : (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) * (2 : ℝ) ^ (3 * α * (1 - θ)) =
        (2 : ℝ) ^ (-4 * α + α * θ + 3 * α * (1 - θ)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), hcomb]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum) (by norm_num)
  have hsqrt_n_factor :
      Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) ≤ Real.sqrt 2 :=
    banach_poly_sqrt_n_factor hK_ge4 h2K_le_n hn_le_2K1 hβ rfl
  have h_half_sqrt2_le : (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) * Real.sqrt 2 ≤ 1 := by
    have h2_neg : (2 : ℝ) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hα])
    have hsqrt2_lt2 : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have h2pos : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [h2_neg, hsqrt2_lt2, h2pos]
  have hσ_rpow :
      σ (N + 1) ^ θ ≤ C₁ ^ θ * ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by
    have h1 := Real.rpow_le_rpow (hσ_nonneg _) hσ_N1 hθ_pos.le
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hN1_pos.le _),
      ← Real.rpow_mul hN1_pos.le] at h1
    exact h1
  have hd_rpow :
      d m ^ (1 - θ) ≤ C₀ ^ (1 - θ) * (m : ℝ) ^ (-α * (1 - θ)) := by
    have h1 := Real.rpow_le_rpow (hd_nonneg _) hd_m h1mθ_pos.le
    rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hm_pos.le _),
      ← Real.rpow_mul hm_pos.le] at h1
    exact h1
  have hn_exp_split :
      (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (n : ℝ) ^ (-α * (1 - θ)) *
          (n : ℝ) ^ ((1 - θ) * (1 / 2 + β)) =
        (n : ℝ) ^ (-α + 1 / 2 + β) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hqm_bound :
      q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ)) ≤
        (2 : ℝ) ^ (3 * α * (1 - θ)) * (n : ℝ) ^ (-α * (1 - θ)) :=
    hq_m_pow.trans hK_ratio
  have hcancel : (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) * (n : ℝ) ^ ((1 - θ) * (1 / 2 + β)) = 1 := by
    rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
  have hstep1 :
      Real.sqrt (2 * (K : ℝ)) * κ⁻¹ * σ (N + 1) ^ θ * d m ^ (1 - θ) ≤
        (C₁ ^ θ * C₀ ^ (1 - θ)) *
          (Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
            ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (m : ℝ) ^ (-α * (1 - θ))) := by
    have hmul :
        Real.sqrt (2 * (K : ℝ)) * κ⁻¹ * σ (N + 1) ^ θ * d m ^ (1 - θ) ≤
          Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
              (C₁ ^ θ * ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ)) *
            (C₀ ^ (1 - θ) * (m : ℝ) ^ (-α * (1 - θ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hσ_rpow (by positivity))
        hd_rpow (Real.rpow_nonneg (hd_nonneg _) _) (by positivity)
    exact hmul.trans_eq (by ring)
  have hstep2 :
      (C₁ ^ θ * C₀ ^ (1 - θ)) *
          (Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
            ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (m : ℝ) ^ (-α * (1 - θ))) ≤
        C₁ * (Real.sqrt (2 * (K : ℝ)) * (κ⁻¹ * κ ^ (4 * (1 - θ))) *
          (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * (2 : ℝ) ^ (α * θ) *
          (q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ))) *
          (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) := by
    have hmul :
        (C₁ ^ θ * C₀ ^ (1 - θ)) *
            (Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
              ((N + 1 : ℕ) : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (m : ℝ) ^ (-α * (1 - θ))) ≤
          (C₁ * ((4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * κ ^ (4 * (1 - θ)) * q ^ (α * (1 - θ)))) *
            (Real.sqrt (2 * (K : ℝ)) * κ⁻¹ *
              ((2 : ℝ) ^ (α * θ) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) *
              (m : ℝ) ^ (-α * (1 - θ))) := by gcongr
    exact hmul.trans_eq (by ring)
  have hstep3 :
      C₁ * (Real.sqrt (2 * (K : ℝ)) * (κ⁻¹ * κ ^ (4 * (1 - θ))) *
          (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * (2 : ℝ) ^ (α * θ) *
          (q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ))) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) ≤
        C₁ * (((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) *
            (2 : ℝ) ^ (3 * α * (1 - θ))) *
          (Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β)))) *
          (n : ℝ) ^ (-α + 1 / 2 + β)) := by
    have hmul :
        C₁ * (Real.sqrt (2 * (K : ℝ)) * (κ⁻¹ * κ ^ (4 * (1 - θ))) *
            (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * (2 : ℝ) ^ (α * θ) *
            (q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ))) *
            (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) ≤
          C₁ * (Real.sqrt (2 * (K : ℝ)) * 1 * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α)) *
            (2 : ℝ) ^ (α * θ) * ((2 : ℝ) ^ (3 * α * (1 - θ)) * (n : ℝ) ^ (-α * (1 - θ))) *
            (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) := by gcongr
    have hsqrt_rearr :
        Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) *
            ((n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (n : ℝ) ^ (-α * (1 - θ)) *
              (n : ℝ) ^ ((1 - θ) * (1 / 2 + β))) =
          Real.sqrt (2 * (K : ℝ)) *
            (n : ℝ) ^ (-α * (1 - θ)) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by
      calc
        Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) *
            ((n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (n : ℝ) ^ (-α * (1 - θ)) *
              (n : ℝ) ^ ((1 - θ) * (1 / 2 + β)))
            = Real.sqrt (2 * (K : ℝ)) *
                ((n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) * (n : ℝ) ^ ((1 - θ) * (1 / 2 + β))) *
                (n : ℝ) ^ (-α * (1 - θ)) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by ring
        _ = Real.sqrt (2 * (K : ℝ)) * 1 * (n : ℝ) ^ (-α * (1 - θ)) *
              (n : ℝ) ^ ((-α + 1 / 2 + β) * θ) := by rw [hcancel]
        _ = _ := by ring
    calc
      C₁ * (Real.sqrt (2 * (K : ℝ)) * (κ⁻¹ * κ ^ (4 * (1 - θ))) *
            (4 : ℝ) ^ (-(4 * α + 1) * (1 - θ)) * (2 : ℝ) ^ (α * θ) *
            (q ^ (α * (1 - θ)) * (m : ℝ) ^ (-α * (1 - θ))) * (n : ℝ) ^ ((-α + 1 / 2 + β) * θ))
          ≤ C₁ * (Real.sqrt (2 * (K : ℝ)) * 1 * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α)) *
              (2 : ℝ) ^ (α * θ) * ((2 : ℝ) ^ (3 * α * (1 - θ)) * (n : ℝ) ^ (-α * (1 - θ))) *
              (n : ℝ) ^ ((-α + 1 / 2 + β) * θ)) := hmul
      _ = C₁ * (((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) *
              (2 : ℝ) ^ (3 * α * (1 - θ))) *
            (Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-α * (1 - θ)) *
              (n : ℝ) ^ ((-α + 1 / 2 + β) * θ))) := by ring
      _ = C₁ * (((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) *
              (2 : ℝ) ^ (3 * α * (1 - θ))) *
            (Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β))) *
              ((n : ℝ) ^ ((-α + 1 / 2 + β) * θ) * (n : ℝ) ^ (-α * (1 - θ)) *
                (n : ℝ) ^ ((1 - θ) * (1 / 2 + β))))) := by rw [← hsqrt_rearr]
      _ = _ := by rw [hn_exp_split]; ring
  calc
    σ n ≤ Real.sqrt (2 * (K : ℝ)) * κ⁻¹ * σ (N + 1) ^ θ * d m ^ (1 - θ) := hroot
    _ ≤ C₁ * (((1 / 2 : ℝ) * (2 : ℝ) ^ (-4 * α) * (2 : ℝ) ^ (α * θ) *
            (2 : ℝ) ^ (3 * α * (1 - θ))) *
          (Real.sqrt (2 * (K : ℝ)) * (n : ℝ) ^ (-((1 - θ) * (1 / 2 + β)))) *
          (n : ℝ) ^ (-α + 1 / 2 + β)) := hstep1.trans (hstep2.trans hstep3)
    _ ≤ C₁ * (((1 / 2 : ℝ) * (2 : ℝ) ^ (-α)) * Real.sqrt 2 * (n : ℝ) ^ (-α + 1 / 2 + β)) := by
        gcongr
    _ ≤ C₁ * (1 * (n : ℝ) ^ (-α + 1 / 2 + β)) := by gcongr
    _ = C₁ * (n : ℝ) ^ (-α + 1 / 2 + β) := by rw [one_mul]

/-- **Abstract Banach weak-greedy polynomial rate transfer**:
under the Banach block product inequality (`0 < κ ≤ 1`), if `d n ≤ C₀ * n ^ (-α)` for all
`n ≥ 1` (`α > 0`, `C₀ ≥ 0`), then for every `0 < β < min α (1 / 2)` and all `n ≥ 1`,
`σ n ≤ C₁ * n ^ (-α + 1 / 2 + β)`, where
`C₁ := max (C₀ * 4 ^ (4 * α + 1) * κ⁻¹ ^ 4 * ((2 * β + 1) / (2 * β)) ^ α)`
`(sup_{1 ≤ j ≤ 7} j ^ (α - β - 1 / 2))`. -/
theorem weakGreedy_banach_poly_rate_transfer {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {α β C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ_lt : β < min α (1 / 2)) (hC₀ : 0 ≤ C₀)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * (n : ℝ) ^ (-α)) :
    let C₁ : ℝ :=
      max (C₀ * (4 : ℝ) ^ (4 * α + 1) * κ⁻¹ ^ 4 * (((2 * β + 1) / (2 * β)) ^ α))
        ((Finset.Icc 1 7).sup' ⟨1, by simp⟩ (fun j : ℕ ↦ (j : ℝ) ^ (α - β - 1 / 2)))
    ∀ n : ℕ, 1 ≤ n → σ n ≤ C₁ * (n : ℝ) ^ (-α + 1 / 2 + β) := by
  intro C₁ n
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 7 := by simp
  have hC₁_ge1 : 1 ≤ C₁ := by
    have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) ^ (α - β - 1 / 2) := by simp
    exact h1.trans_le
      ((Finset.le_sup' (fun j : ℕ ↦ (j : ℝ) ^ (α - β - 1 / 2)) h1_mem).trans (le_max_right _ _))
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hn8 : n ≤ 7
    · have hmem : n ∈ Finset.Icc 1 7 := Finset.mem_Icc.mpr ⟨hn, hn8⟩
      have hsup : (n : ℝ) ^ (α - β - 1 / 2) ≤ C₁ :=
        (Finset.le_sup' (fun j : ℕ ↦ (j : ℝ) ^ (α - β - 1 / 2)) hmem).trans (le_max_right _ _)
      have h1_le : (1 : ℝ) ≤ C₁ * (n : ℝ) ^ (-α + 1 / 2 + β) := by
        have hneg : -α + 1 / 2 + β = -(α - β - 1 / 2) := by ring
        rw [hneg, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos hn_pos _)]
        exact hsup
      exact (hσ_anti (Nat.zero_le n)).trans (hσ0.trans h1_le)
    · exact banach_poly_ind_step hσ_nonneg hσ_anti hd_nonneg hκ hκ1 hprod hα hβ
        (hβ_lt.trans_le (min_le_right _ _)) hC₀ hC₁_pos (le_max_left _ _) hd (by omega) ih

/-- **Abstract Banach weak-greedy stretched-exponential rate transfer**:
if `d n ≤ C₀ * exp (-c₀ * n ^ α)` for all `n ≥ 1` (`α ≥ 0`, `C₀ ≥ 0`, `c₀ ≥ 0`, `ε > 0`),
then setting `C₁ := max (√(2 * C₀) * κ⁻¹) (1 + ε)` and
`c₁ := min (2 ^ (-1 - 2 * α) * c₀) (log C₁)`, we have
`σ n ≤ C₁ * √n * exp (-c₁ * n ^ α)` for all `n ≥ 1`. -/
theorem weakGreedy_banach_exp_rate_transfer {σ d : ℕ → ℝ} (hσ_nonneg : ∀ n, 0 ≤ σ n)
    (hσ_anti : Antitone σ) (hσ0 : σ 0 ≤ 1) (hd_nonneg : ∀ n, 0 ≤ d n) {κ : ℝ} (hκ : 0 < κ)
    (hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        κ⁻¹ ^ (2 * K) * (K : ℝ) ^ K *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)))
    {α C₀ c₀ ε : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hd : ∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α)) :
    let C₁ : ℝ := max (Real.sqrt (2 * C₀) * κ⁻¹) (1 + ε)
    let c₁ : ℝ := min ((2 : ℝ) ^ (-1 - 2 * α) * c₀) (Real.log C₁)
    ∀ n : ℕ, 1 ≤ n → σ n ≤ C₁ * Real.sqrt n * Real.exp (-c₁ * (n : ℝ) ^ α) := by
  intro C₁ c₁ n hn
  have hC₁_gt : 1 < C₁ := (lt_add_of_pos_right 1 hε).trans_le (le_max_right _ _)
  have hfront : (Real.sqrt 2 * κ⁻¹) * Real.sqrt C₀ ≤ C₁ := by
    calc
      (Real.sqrt 2 * κ⁻¹) * Real.sqrt C₀
          = (Real.sqrt 2 * Real.sqrt C₀) * κ⁻¹ := by ring
      _ = Real.sqrt (2 * C₀) * κ⁻¹ := by rw [Real.sqrt_mul (by norm_num) C₀]
      _ ≤ C₁ := le_max_left _ _
  have hg_ge1 : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ Real.sqrt k := fun k hk ↦
    Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hg_mono : Monotone (fun k : ℕ ↦ Real.sqrt k) := fun a b hab ↦
    Real.sqrt_le_sqrt (by exact_mod_cast hab)
  have hhalv : ∀ s : ℕ, 1 ≤ s →
      σ (2 * s) ≤ (Real.sqrt 2 * κ⁻¹) * Real.sqrt ((2 * s : ℕ) : ℝ) * Real.sqrt (d s) := by
    intro s hs
    have h4s_sqrt : Real.sqrt (4 * (s : ℝ)) = Real.sqrt 2 * Real.sqrt ((2 * s : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1; push_cast; ring
    have hb := weakGreedy_banach_halving_bound hσ_nonneg hσ_anti hσ0 hd_nonneg hκ hprod hs
    rw [h4s_sqrt] at hb
    exact hb.trans_eq (by ring)
  exact exp_rate_transfer_core hσ_anti hσ0 hg_ge1 hg_mono (by positivity) hα hC₀ hC₁_gt hfront
    (min_le_right _ _) (min_le_left _ _) (le_min (by positivity) (Real.log_nonneg hC₁_gt.le))
    hd hhalv n hn

end BanachRateTransfer

/-! ### Prefix-Span Specializations on Bounded Subsets -/

section PrefixSpanRateTransfer

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Worst-case approximation error by `Metric.prefixSpan ℝ f n` is antitone in `n` for any
bounded set `S : Set E`. -/
theorem worstApproxError_prefixSpan_antitone {S : Set E} (hS_bdd : Bornology.IsBounded S)
    (f : ℕ → E) :
    Antitone (fun n ↦ worstApproxError S (prefixSpan ℝ f n)) := fun _ _ hmn ↦
  worstApproxError_anti_subspace (prefixSpan_mono ℝ f hmn)
    (bddAbove_image_infDist_of_isBounded hS_bdd _)

/-- If `S ⊆ Metric.closedBall 0 1`, then `worstApproxError S (prefixSpan ℝ f 0) ≤ 1`. -/
theorem worstApproxError_prefixSpan_zero_le_one {S : Set E} (hS : ∀ x ∈ S, ‖x‖ ≤ 1)
    (f : ℕ → E) :
    worstApproxError S (prefixSpan ℝ f 0) ≤ 1 := by
  refine worstApproxError_le zero_le_one fun x hx ↦ ?_
  have h0 : (0 : E) ∈ (prefixSpan ℝ f 0 : Set E) := (prefixSpan ℝ f 0).zero_mem
  exact (Metric.infDist_le_dist_of_mem h0).trans_eq (by rw [dist_zero_right]) |>.trans (hS x hx)

private lemma prefixSpan_hilbert_block_prod
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set F}
    (hS_bdd : Bornology.IsBounded S) (f y : ℕ → F)
    {γ_diag c_proj c_err B : ℝ} (hγ_pos : 0 < γ_diag) (hcp : 0 ≤ c_proj) (hce : 0 ≤ c_err)
    (hB_proj : ∀ m K : ℕ, 1 ≤ m → m < K →
      c_proj ^ (2 * m) * c_err ^ (2 * (K - m)) ≤ B ^ (K + m))
    (hy_sub : ∀ n : ℕ, y n - f n ∈ prefixSpan ℝ f n)
    (hdiag : ∀ n : ℕ, γ_diag * worstApproxError S (prefixSpan ℝ f n) ≤
      Metric.infDist (f n) (prefixSpan ℝ f n : Set F))
    (hrow : ∀ M K : ℕ, 1 ≤ K → ∀ i : Fin K,
      Metric.infDist (y (M + i)) (prefixSpan ℝ f M : Set F) ≤
        c_proj * worstApproxError S (prefixSpan ℝ f M))
    (hdist : ∀ X_m : Submodule ℝ F, ∀ m : ℕ, Module.rank ℝ X_m ≤ m →
      ∀ n : ℕ, Metric.infDist (y n) (X_m : Set F) ≤ c_err * worstApproxError S X_m)
    (N K m : ℕ) (hm : 1 ≤ m) (hmK : m < K) :
    (∏ i : Fin K, worstApproxError S (prefixSpan ℝ f (N + 1 + i)) ^ 2) ≤
      γ_diag⁻¹ ^ (2 * K) * B ^ (K + m) * ((K : ℝ) / m) ^ m *
        ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f (N + 1)) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
  have hprod := prod_worstApproxError_prefixSpan_sq_le_hilbert hS_bdd f y hγ_pos hcp hce hm hmK
    (fun i ↦ hy_sub (N + 1 + i)) (fun i ↦ hdiag (N + 1 + i))
    (fun i ↦ hrow (N + 1) K (le_trans hm hmK.le) i)
    (fun X_m hXm i ↦ hdist X_m m hXm (N + 1 + i))
  have hc := hB_proj m K hm hmK
  refine hprod.trans ?_
  calc
    (γ_diag⁻¹ ^ (2 * K) * c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
        ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
        worstApproxError S (prefixSpan ℝ f (N + 1)) ^ (2 * m) *
        kolmogorovWidth ℝ S m ^ (2 * (K - m))
        = (γ_diag⁻¹ ^ (2 * K) * (c_proj ^ (2 * m) * c_err ^ (2 * (K - m))) *
            ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m)) *
            worstApproxError S (prefixSpan ℝ f (N + 1)) ^ (2 * m) *
            kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by ring
    _ ≤ (γ_diag⁻¹ ^ (2 * K) * B ^ (K + m) *
            ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m)) *
            worstApproxError S (prefixSpan ℝ f (N + 1)) ^ (2 * m) *
            kolmogorovWidth ℝ S m ^ (2 * (K - m)) := by
        have h1 : 0 ≤ worstApproxError S (prefixSpan ℝ f (N + 1)) ^ (2 * m) :=
          pow_nonneg (worstApproxError_nonneg S _) _
        have h2 : 0 ≤ kolmogorovWidth ℝ S m ^ (2 * (K - m)) :=
          pow_nonneg (kolmogorovWidth_nonneg ℝ S m) _
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hsub_pos : (0 : ℝ) < (K - m : ℕ) := Nat.cast_pos.mpr (by omega)
        gcongr
    _ = _ := by ring

/-- **Prefix-span Hilbert polynomial rate transfer**: combining
`prod_worstApproxError_prefixSpan_sq_le_hilbert` with `weakGreedy_poly_rate_transfer` for
shifted-representative sequences on bounded subsets of real inner product spaces in the unit ball.
-/
theorem worstApproxError_prefixSpan_hilbert_poly_transfer
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set F}
    (hS_bdd : Bornology.IsBounded S) (hS_unit : ∀ x ∈ S, ‖x‖ ≤ 1) (f y : ℕ → F)
    {γ_diag c_proj c_err B : ℝ} (hγ_pos : 0 < γ_diag) (hcp : 0 ≤ c_proj) (hce : 0 ≤ c_err)
    (hB : 1 ≤ B)
    (hB_proj : ∀ m K : ℕ, 1 ≤ m → m < K →
      c_proj ^ (2 * m) * c_err ^ (2 * (K - m)) ≤ B ^ (K + m))
    (hy_sub : ∀ n : ℕ, y n - f n ∈ prefixSpan ℝ f n)
    (hdiag : ∀ n : ℕ, γ_diag * worstApproxError S (prefixSpan ℝ f n) ≤
      Metric.infDist (f n) (prefixSpan ℝ f n : Set F))
    (hrow : ∀ M K : ℕ, 1 ≤ K → ∀ i : Fin K,
      Metric.infDist (y (M + i)) (prefixSpan ℝ f M : Set F) ≤
        c_proj * worstApproxError S (prefixSpan ℝ f M))
    (hdist : ∀ X_m : Submodule ℝ F, ∀ m : ℕ, Module.rank ℝ X_m ≤ m →
      ∀ n : ℕ, Metric.infDist (y n) (X_m : Set F) ≤ c_err * worstApproxError S X_m)
    {α C₀ : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hd : ∀ n : ℕ, 1 ≤ n → kolmogorovWidth ℝ S n ≤ C₀ * (n : ℝ) ^ (-α)) :
    let C₁ : ℝ :=
      max ((2 : ℝ) ^ (5 * α + 1) * γ_diag⁻¹ ^ 2 * B ^ ((3 : ℝ) / 2) * C₀) ((3 : ℝ) ^ α)
    ∀ n : ℕ, 1 ≤ n → worstApproxError S (prefixSpan ℝ f n) ≤ C₁ * (n : ℝ) ^ (-α) :=
  weakGreedy_poly_rate_transfer (fun _ ↦ worstApproxError_nonneg _ _)
    (worstApproxError_prefixSpan_antitone hS_bdd f)
    (worstApproxError_prefixSpan_zero_le_one hS_unit f)
    (fun _ ↦ kolmogorovWidth_nonneg ℝ S _) hγ_pos hB
    (prefixSpan_hilbert_block_prod hS_bdd f y hγ_pos hcp hce hB_proj hy_sub hdiag hrow hdist)
    hα hC₀ hd

/-- **Prefix-span Hilbert stretched-exponential rate transfer**. -/
theorem worstApproxError_prefixSpan_hilbert_exp_transfer
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set F}
    (hS_bdd : Bornology.IsBounded S) (hS_unit : ∀ x ∈ S, ‖x‖ ≤ 1) (f y : ℕ → F)
    {γ_diag c_proj c_err B : ℝ} (hγ_pos : 0 < γ_diag) (hcp : 0 ≤ c_proj) (hce : 0 ≤ c_err)
    (hB : 1 ≤ B)
    (hB_proj : ∀ m K : ℕ, 1 ≤ m → m < K →
      c_proj ^ (2 * m) * c_err ^ (2 * (K - m)) ≤ B ^ (K + m))
    (hy_sub : ∀ n : ℕ, y n - f n ∈ prefixSpan ℝ f n)
    (hdiag : ∀ n : ℕ, γ_diag * worstApproxError S (prefixSpan ℝ f n) ≤
      Metric.infDist (f n) (prefixSpan ℝ f n : Set F))
    (hrow : ∀ M K : ℕ, 1 ≤ K → ∀ i : Fin K,
      Metric.infDist (y (M + i)) (prefixSpan ℝ f M : Set F) ≤
        c_proj * worstApproxError S (prefixSpan ℝ f M))
    (hdist : ∀ X_m : Submodule ℝ F, ∀ m : ℕ, Module.rank ℝ X_m ≤ m →
      ∀ n : ℕ, Metric.infDist (y n) (X_m : Set F) ≤ c_err * worstApproxError S X_m)
    {α C₀ c₀ ε : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hd : ∀ n : ℕ, 1 ≤ n → kolmogorovWidth ℝ S n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α)) :
    let C₁ : ℝ := max (Real.sqrt (2 * C₀) * γ_diag⁻¹ * B ^ ((3 : ℝ) / 4)) (1 + ε)
    let c₁ : ℝ := min ((2 : ℝ) ^ (-1 - 2 * α) * c₀) (Real.log C₁)
    ∀ n : ℕ, 1 ≤ n →
      worstApproxError S (prefixSpan ℝ f n) ≤ C₁ * Real.exp (-c₁ * (n : ℝ) ^ α) :=
  weakGreedy_exp_rate_transfer (fun _ ↦ worstApproxError_nonneg _ _)
    (worstApproxError_prefixSpan_antitone hS_bdd f)
    (worstApproxError_prefixSpan_zero_le_one hS_unit f)
    (fun _ ↦ kolmogorovWidth_nonneg ℝ S _) hγ_pos hB
    (prefixSpan_hilbert_block_prod hS_bdd f y hγ_pos hcp hce hB_proj hy_sub hdiag hrow hdist)
    hα hC₀ hc₀ hε hd

/-- **Prefix-span Banach polynomial rate transfer**. -/
theorem worstApproxError_prefixSpan_banach_poly_transfer {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (hS_unit : ∀ x ∈ S, ‖x‖ ≤ 1) (f : ℕ → E)
    {γ_diag : ℝ} (hγ_pos : 0 < γ_diag) (hγ1 : γ_diag ≤ 1) (hf : ∀ n : ℕ, f n ∈ S)
    (hdiag : ∀ n : ℕ, γ_diag * worstApproxError S (prefixSpan ℝ f n) ≤
      Metric.infDist (f n) (prefixSpan ℝ f n : Set E))
    {α β C₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ_lt : β < min α (1 / 2)) (hC₀ : 0 ≤ C₀)
    (hd : ∀ n : ℕ, 1 ≤ n → kolmogorovWidth ℝ S n ≤ C₀ * (n : ℝ) ^ (-α)) :
    let C₁ : ℝ :=
      max (C₀ * (4 : ℝ) ^ (4 * α + 1) * γ_diag⁻¹ ^ 4 * (((2 * β + 1) / (2 * β)) ^ α))
        ((Finset.Icc 1 7).sup' ⟨1, by simp⟩ (fun j : ℕ ↦ (j : ℝ) ^ (α - β - 1 / 2)))
    ∀ n : ℕ, 1 ≤ n →
      worstApproxError S (prefixSpan ℝ f n) ≤ C₁ * (n : ℝ) ^ (-α + 1 / 2 + β) := by
  refine weakGreedy_banach_poly_rate_transfer (fun _ ↦ worstApproxError_nonneg _ _)
    (worstApproxError_prefixSpan_antitone hS_bdd f)
    (worstApproxError_prefixSpan_zero_le_one hS_unit f)
    (fun _ ↦ kolmogorovWidth_nonneg ℝ S _) hγ_pos hγ1 ?_ hα hβ hβ_lt hC₀ hd
  intro N K m hm hmK
  exact (prod_worstApproxError_prefixSpan_sq_le_banach_self hS_bdd f hγ_pos hm hmK
    (fun i ↦ hf (N + 1 + i)) (fun i ↦ hdiag (N + 1 + i))).trans_eq (by ring)

/-- **Prefix-span Banach stretched-exponential rate transfer**. -/
theorem worstApproxError_prefixSpan_banach_exp_transfer {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (hS_unit : ∀ x ∈ S, ‖x‖ ≤ 1) (f : ℕ → E)
    {γ_diag : ℝ} (hγ_pos : 0 < γ_diag) (hf : ∀ n : ℕ, f n ∈ S)
    (hdiag : ∀ n : ℕ, γ_diag * worstApproxError S (prefixSpan ℝ f n) ≤
      Metric.infDist (f n) (prefixSpan ℝ f n : Set E))
    {α C₀ c₀ ε : ℝ} (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (hd : ∀ n : ℕ, 1 ≤ n → kolmogorovWidth ℝ S n ≤ C₀ * Real.exp (-c₀ * (n : ℝ) ^ α)) :
    let C₁ : ℝ := max (Real.sqrt (2 * C₀) * γ_diag⁻¹) (1 + ε)
    let c₁ : ℝ := min ((2 : ℝ) ^ (-1 - 2 * α) * c₀) (Real.log C₁)
    ∀ n : ℕ, 1 ≤ n →
      worstApproxError S (prefixSpan ℝ f n) ≤ C₁ * Real.sqrt n * Real.exp (-c₁ * (n : ℝ) ^ α) := by
  refine weakGreedy_banach_exp_rate_transfer (fun _ ↦ worstApproxError_nonneg _ _)
    (worstApproxError_prefixSpan_antitone hS_bdd f)
    (worstApproxError_prefixSpan_zero_le_one hS_unit f)
    (fun _ ↦ kolmogorovWidth_nonneg ℝ S _) hγ_pos ?_ hα hC₀ hc₀ hε hd
  intro N K m hm hmK
  exact (prod_worstApproxError_prefixSpan_sq_le_banach_self hS_bdd f hγ_pos hm hmK
    (fun i ↦ hf (N + 1 + i)) (fun i ↦ hdiag (N + 1 + i))).trans_eq (by ring)

end PrefixSpanRateTransfer

/-! ### Concrete `[Nontrivial]` Witnesses -/

section WeakGreedyRateWitnesses

private lemma prod_fin_zpow {a : ℝ} (ha : a ≠ 0) {K : ℕ} (e : Fin K → ℤ) :
    ∏ i : Fin K, a ^ (e i) = a ^ (∑ i : Fin K, e i) := by
  induction K with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, zpow_add₀ ha]

/-- Concrete geometric witness for abstract weak-greedy rate transfer: `σ n = 2 ^ (-n)` and
`d n = 2 ^ (-n)` satisfy `σ 0 = 1`, `σ n > 0`, and all Hilbert stretched-exponential rate
transfer conclusions (`κ = 1`, `B = 1`, `α = 1`, `c₀ = log 2`). -/
theorem weakGreedy_geometric_rate_transfer_witness :
    let σ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
    (∀ n, 0 < σ n) ∧ Antitone σ ∧ σ 0 ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        σ n ≤
          max (Real.sqrt (2 * 1) * 1⁻¹ * (1 : ℝ) ^ ((3 : ℝ) / 4)) (1 + (1 : ℝ)) *
            Real.exp (-min ((2 : ℝ) ^ (-1 - 2 * (1 : ℝ)) * Real.log 2)
              (Real.log (max (Real.sqrt (2 * 1) * 1⁻¹ * (1 : ℝ) ^ ((3 : ℝ) / 4)) (1 + (1 : ℝ)))) *
              (n : ℝ) ^ (1 : ℝ)) := by
  intro σ
  set d : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℤ))
  have hσ_pos : ∀ n, 0 < σ n := fun n ↦ by positivity
  have hσ_anti : Antitone σ := fun a b hab ↦
    zpow_le_zpow_right₀ (by norm_num) (by omega : -(b : ℤ) ≤ -(a : ℤ))
  have hσ0 : σ 0 ≤ 1 := by simp [σ]
  have hd_le : ∀ n : ℕ, 1 ≤ n → d n ≤ 1 * Real.exp (-Real.log 2 * (n : ℝ) ^ (1 : ℝ)) := by
    intro n _
    rw [Real.rpow_one, one_mul, neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log (by norm_num)]
    simp only [d, zpow_neg, zpow_natCast, Real.rpow_natCast]
    exact le_rfl
  have hprod : ∀ N K m : ℕ, 1 ≤ m → m < K →
      (∏ i : Fin K, σ (N + 1 + i) ^ 2) ≤
        (1 : ℝ)⁻¹ ^ (2 * K) * (1 : ℝ) ^ (K + m) *
          ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) *
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := by
    intro N K m hm hmK
    have hbin : (1 : ℝ) ≤ ((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hsub_pos : (0 : ℝ) < (K - m : ℕ) := by exact_mod_cast (by omega : 1 ≤ K - m)
      have h1 : (1 : ℝ) ≤ (K : ℝ) / m := (one_le_div hm_pos).mpr (by exact_mod_cast hmK.le)
      have h2 : (1 : ℝ) ≤ (K : ℝ) / (K - m : ℕ) :=
        (one_le_div hsub_pos).mpr (by exact_mod_cast (by omega : K - m ≤ K))
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    have hsig_prod :
        (∏ i : Fin K, σ (N + 1 + i) ^ 2) =
          (2 : ℝ) ^ (-(2 * (K : ℤ) * (N + 1) + (K : ℤ) * ((K : ℤ) - 1))) := by
      have hterm : ∀ i : Fin K,
          σ (N + 1 + i) ^ 2 = (2 : ℝ) ^ (-((2 : ℤ) * ↑(N + 1 + (i : ℕ)))) := fun i ↦ by
        simp only [σ, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      simp_rw [hterm]
      rw [prod_fin_zpow (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have hsum : (∑ i : Fin K, (2 : ℤ) * ↑(N + 1 + (i : ℕ))) =
          2 * (K : ℤ) * (N + 1) + (K : ℤ) * ((K : ℤ) - 1) := by
        have hid2 : 2 * ∑ i : Fin K, (i : ℤ) = (K : ℤ) * ((K : ℤ) - 1) := by
          have hn2 : 2 * ∑ i ∈ Finset.range K, i = K * (K - 1) := by
            rw [Finset.sum_range_id, Nat.mul_div_cancel' (Nat.even_mul_pred_self K).two_dvd]
          rw [Fin.sum_univ_eq_sum_range]
          zify [hm.trans_lt hmK] at hn2 ⊢
          exact hn2
        have hsum_cast : (∑ i : Fin K, (2 : ℤ) * ↑(N + 1 + (i : ℕ))) =
            ∑ i : Fin K, ((2 : ℤ) * (N + 1) + 2 * (i : ℤ)) :=
          Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
        rw [hsum_cast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hid2]
        ring
      rw [Finset.sum_neg_distrib, hsum]
    have hpow_le :
        (2 : ℝ) ^ (-(2 * (K : ℤ) * (N + 1) + (K : ℤ) * ((K : ℤ) - 1))) ≤
          σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := by
      have hrhs : σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) =
          (2 : ℝ) ^ (-(2 * (m : ℤ) * (N + 1) + 2 * (m : ℤ) * ((K : ℤ) - m))) := by
        simp only [σ, d, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; zify [hmK.le]; ring
      rw [hrhs]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have hK_ge2 : (2 : ℤ) ≤ K := by omega
      have hquad : 2 * (m : ℤ) * ((K : ℤ) - m) ≤ (K : ℤ) * ((K : ℤ) - 1) := by
        nlinarith [sq_nonneg ((K : ℤ) - 2 * m),
          mul_nonneg (sub_nonneg.mpr hK_ge2) (by omega : (0 : ℤ) ≤ K)]
      have hN1 : 2 * (m : ℤ) * ((N : ℤ) + 1) ≤ 2 * (K : ℤ) * ((N : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hmK.le) (by norm_num)) (by omega)
      linarith
    rw [hsig_prod]
    calc
      (2 : ℝ) ^ (-(2 * (K : ℤ) * (N + 1) + (K : ℤ) * ((K : ℤ) - 1)))
          ≤ σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := hpow_le
      _ ≤ (((K : ℝ) / m) ^ m * ((K : ℝ) / (K - m : ℕ)) ^ (K - m)) *
            (σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m))) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hbin
            (mul_nonneg (pow_nonneg (hσ_pos _).le _) (by positivity))
      _ = (1 : ℝ)⁻¹ ^ (2 * K) * (1 : ℝ) ^ (K + m) * ((K : ℝ) / m) ^ m *
            ((K : ℝ) / (K - m : ℕ)) ^ (K - m) * σ (N + 1) ^ (2 * m) * d m ^ (2 * (K - m)) := by
          simp only [inv_one, one_pow, mul_one, one_mul]; ring
  exact ⟨hσ_pos, hσ_anti, hσ0,
    weakGreedy_exp_rate_transfer (fun n ↦ (hσ_pos n).le) hσ_anti hσ0 (fun n ↦ by positivity)
      one_pos le_rfl hprod zero_le_one zero_le_one (Real.log_nonneg (by norm_num)) one_pos hd_le⟩

/-- Concrete nontrivial Euclidean witness on `EuclideanSpace ℝ (Fin 3)` for prefix-span error
monotonicity, unit-ball initialization `worstApproxError ≤ 1`, and strict decay after picking `e₀`.
-/
theorem euclideanThree_weakGreedy_rate_transfer_witness :
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)}
    let f : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun k ↦ if k = 0 then EuclideanSpace.single (0 : Fin 3) (1 : ℝ) else 0
    Bornology.IsBounded S ∧
      Antitone (fun n ↦ worstApproxError S (prefixSpan ℝ f n)) ∧
      worstApproxError S (prefixSpan ℝ f 0) = 1 ∧
      worstApproxError S (prefixSpan ℝ f 1) ≤ 1 / 2 := by
  intro S f
  have hS_bdd : Bornology.IsBounded S :=
    ((Set.finite_singleton _).union (Set.finite_singleton _)).isBounded
  have hanti := worstApproxError_prefixSpan_antitone hS_bdd f
  have hS_unit : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    rintro x (rfl | rfl)
    · simp
    · simp [norm_smul]; norm_num
  have h0_le := worstApproxError_prefixSpan_zero_le_one hS_unit f
  have h0_ge : 1 ≤ worstApproxError S (prefixSpan ℝ f 0) := by
    have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ S := by simp [S]
    have hinf : 1 ≤ Metric.infDist (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (prefixSpan ℝ f 0 : Set (EuclideanSpace ℝ (Fin 3))) := by
      simp [Metric.infDist_singleton]
    exact hinf.trans
      (infDist_le_worstApproxError (bddAbove_image_infDist_of_isBounded hS_bdd _) he0)
  have h1_le : worstApproxError S (prefixSpan ℝ f 1) ≤ 1 / 2 := by
    refine worstApproxError_le (by norm_num) fun x hx ↦ ?_
    rcases hx with rfl | rfl
    · have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ prefixSpan ℝ f 1 := by
        simpa [f] using apply_mem_prefixSpan ℝ (f := f) (by omega : 0 < 1)
      rw [Metric.infDist_zero_of_mem hmem]
      norm_num
    · have h0mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (prefixSpan ℝ f 1 : Set _) :=
        (prefixSpan ℝ f 1).zero_mem
      refine (Metric.infDist_le_dist_of_mem h0mem).trans_eq ?_
      simp [dist_zero_right, norm_smul]
  exact ⟨hS_bdd, hanti, le_antisymm h0_le h0_ge, h1_le⟩

end WeakGreedyRateWitnesses

end Metric
