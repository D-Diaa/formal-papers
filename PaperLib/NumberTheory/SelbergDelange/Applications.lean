module

public import PaperLib.NumberTheory.SelbergDelange.PrimeFactorWeights

import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import PaperLib.NumberTheory.SelbergDelange.DivisorAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Unconditional Selberg--Delange Theorems, Sathe--Selberg Moments, and Divisor Powers

This module combines the Selberg--Delange co-factor Euler product theory with unconditional
divisor-power asymptotics and Dirichlet convolution transfer to establish the unconditional
Selberg--Delange summatory package at positive real orders $r > 0$ (and quantitative
$O(x (\log x)^{k - 2})$ remainders at integer orders $k \ge 1$), together with classical
applications to Sathe--Selberg prime-factor moments and Ramanujan--Wilson moments of real powers of
the divisor function.

## Main declarations

- `ArithmeticFunction.selbergDelangeConst`,
  `ArithmeticFunction.selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one`,
  `ArithmeticFunction.exists_norm_sum_Icc_div_sub_selbergDelangeConst_le`,
  `ArithmeticFunction.tendsto_sum_Icc_selbergDelangeConst`,
  `ArithmeticFunction.exists_norm_sum_Icc_natCast_sub_selbergDelangeConst_le`
- `ArithmeticFunction.tendsto_sum_Icc_rpow_omega`,
  `ArithmeticFunction.exists_abs_sum_Icc_pow_omega_sub_le`,
  `ArithmeticFunction.exists_abs_sum_Icc_two_pow_omega_sub_le`,
  `ArithmeticFunction.tendsto_sum_Icc_moebius_sq_mul_pow_omega`,
  `ArithmeticFunction.exists_abs_sum_Icc_moebius_sq_sub_le`,
  `ArithmeticFunction.tendsto_sum_Icc_pow_bigOmega`
- `ArithmeticFunction.tendsto_sum_Icc_cardDivisors_rpow`,
  `ArithmeticFunction.tendsto_sum_Icc_inv_cardDivisors`,
  `ArithmeticFunction.exists_abs_sum_Icc_cardDivisors_sq_sub_le`
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
  ArithmeticFunction.Omega Topology
open Filter

namespace ArithmeticFunction

/-! ### Leading Euler-Product Constant and Unconditional Selberg--Delange Theorems -/

/-- The leading Selberg--Delange Euler-product constant
$\mathcal{C}_z(f) := \prod_p (1 - p^{-1})^z \sum_{k = 0}^\infty f(p^k) / p^k$. -/
noncomputable def selbergDelangeConst (z : ℂ) (f : ArithmeticFunction ℂ) : ℂ :=
  ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k)

/-- Defining Euler-product formula for `ArithmeticFunction.selbergDelangeConst`. -/
theorem selbergDelangeConst_def (z : ℂ) (f : ArithmeticFunction ℂ) :
    selbergDelangeConst z f =
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k) :=
  rfl

/-- At order $0$ for the Dirichlet identity $1$, `selbergDelangeConst 0 1 = 1`. -/
@[simp, grind =] theorem selbergDelangeConst_zero_one :
    selbergDelangeConst 0 1 = 1 := by
  rw [selbergDelangeConst_def]
  refine (tprod_congr fun p ↦ ?_).trans tprod_one
  rw [Complex.cpow_zero, one_mul, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [one_apply_ne (Nat.one_lt_pow hk p.prop.one_lt).ne', zero_div]

section CofactorConst
variable {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) {z : ℂ} {σ₀ : ℝ}
  (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ ≤ 1)
  (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - z‖ * (p : ℝ) ^ (-σ₀)))
  (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
    ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))

include hσ₁ hpow in
/-- Local prime-power summability guard for the inner series in `selbergDelangeConst`. -/
theorem summable_prime_pow_div_of_tail (p : Nat.Primes) :
    Summable (fun k : ℕ ↦ f ((p : ℕ) ^ k) / (p : ℂ) ^ k) :=
  (summable_prime_pow_mul_cpow_of_tail hpow (s := 1) (by simpa using hσ₁) p).congr fun _ ↦ by
    rw [Complex.cpow_neg_one, ← one_div, one_div_pow, mul_one_div]

include hf hσ₀ hσ₁ hprime hpow in
/-- Identification $\mathcal{C}_z(f) = L(g_z(f), 1)$ under the Selberg--Delange hypotheses. -/
theorem selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one :
    selbergDelangeConst z f = LSeries (selbergDelangeCofactor z f ·) 1 :=
  (LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd hf hσ₀ hprime hpow hσ₁).tprod_eq

include hf hσ₀ hσ₁ hprime hpow in
/-- Convergence `HasProd` guard for the Euler product defining `selbergDelangeConst z f`. -/
theorem hasProd_selbergDelangeConst :
    HasProd (fun p : Nat.Primes ↦ (1 - 1 / (p : ℂ)) ^ z * ∑' k : ℕ, f ((p : ℕ) ^ k) / (p : ℂ) ^ k)
      (selbergDelangeConst z f) := by
  rw [selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one hf hσ₀ hσ₁ hprime hpow]
  exact LSeries_selbergDelangeCofactor_one_eulerProduct_hasProd hf hσ₀ hprime hpow hσ₁

end CofactorConst

/-- Identification $\mathcal{C}_z(\omega_z) = L(g_z(\omega_z), 1)$ for every $z \in \mathbb{C}$. -/
@[simp, grind =] theorem selbergDelangeConst_omegaPow (z : ℂ) :
    selbergDelangeConst z (omegaPow z) = LSeries (selbergDelangeCofactor z (omegaPow z) ·) 1 :=
  selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one (isMultiplicative_omegaPow z)
    (σ₀ := 3 / 4) (by norm_num) (by norm_num)
    (summable_zero.congr fun p ↦ by rw [omegaPow_prime z p.prop, sub_self, norm_zero, zero_mul])
    (summable_prime_pow_tail_of_norm_le_mul_pow (by norm_num) (norm_nonneg z) zero_le_one
      (Real.one_lt_rpow one_lt_two (by norm_num)) fun _ hp _ hk ↦ by
        rw [omegaPow_prime_pow z hp (by omega), one_pow, mul_one])

/-- Evaluation $\mathcal{C}_2(\omega_2) = 6 / \pi^2$. -/
theorem selbergDelangeConst_two_omegaPow_two :
    selbergDelangeConst 2 (omegaPow 2) = 6 / (Real.pi : ℂ) ^ 2 := by
  rw [selbergDelangeConst_omegaPow, LSeries_selbergDelangeCofactor_omegaPow_two_one]

/-- Non-vacuity witness: $\mathcal{C}_0(1) \ne \mathcal{C}_2(\omega_2)$. -/
theorem selbergDelangeConst_zero_one_ne_two_omegaPow_two :
    selbergDelangeConst 0 1 ≠ selbergDelangeConst 2 (omegaPow 2) := by
  rw [selbergDelangeConst_zero_one, selbergDelangeConst_two_omegaPow_two]
  intro h
  have hre : (1 : ℝ) = 6 / Real.pi ^ 2 := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re h
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [eq_div_iff (by positivity)] at hre
  nlinarith

section PositiveOrder
variable {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) {r σ₀ : ℝ}
  (hr : 0 < r) (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ < 1)
  (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - r‖ * (p : ℝ) ^ (-σ₀)))
  (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
    ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
include hf hr hσ₀ hσ₁ hprime hpow

/-- **Unconditional Selberg--Delange logarithmic summatory theorem**:
$\sum_{1 \le n \le x} f(n) / n = \frac{\mathcal{C}_r(f)}{\Gamma(r + 1)} (\log x)^r +
O((\log x)^{r - 1})$ for all $x \ge 2$. -/
theorem exists_norm_sum_Icc_div_sub_selbergDelangeConst_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)) -
          selbergDelangeConst r f / (Real.Gamma (r + 1) : ℂ) * (Real.log x : ℂ) ^ (r : ℂ)‖ ≤
        C * Real.log x ^ (r - 1) := by
  have hg : LSeriesSummable (selbergDelangeCofactor (r : ℂ) f ·) (σ₀ : ℂ) :=
    LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (by simp)
  obtain ⟨K, _, ha⟩ := exists_norm_sum_Icc_divisorPow_ofReal_div_sub_le hr
  have ha' : ∀ y : ℝ, 2 ≤ y →
      ‖(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (r : ℂ) m / (m : ℂ)) -
          (((Real.Gamma (r + 1))⁻¹ : ℝ) : ℂ) * (Real.log y : ℂ) ^ (r : ℂ)‖ ≤
        K * Real.log y ^ ((r : ℂ).re - 1) := by simpa using ha
  obtain ⟨C, hC, h⟩ := exists_norm_sum_Icc_mul_div_sub_le hσ₁ hg ha'
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := h x hx
  rwa [selbergDelangeCofactor_mul_divisorPow,
    ← selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one hf hσ₀ hσ₁.le hprime hpow,
    Complex.ofReal_inv, ← div_eq_mul_inv, Complex.ofReal_re] at h1

/-- **Unconditional Selberg--Delange natural summatory asymptotic** (inverse-multiplier form):
$\lim_{x \to \infty} (x (\log x)^{r - 1})^{-1} \sum_{1 \le n \le x} f(n) =
\mathcal{C}_r(f) / \Gamma(r)$. -/
theorem tendsto_sum_Icc_selbergDelangeConst :
    Tendsto (fun x : ℝ ↦
        ((x : ℂ) * (Real.log x : ℂ) ^ ((r : ℂ) - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
      atTop (𝓝 (selbergDelangeConst r f / (Real.Gamma r : ℂ))) := by
  have hg : LSeriesSummable (selbergDelangeCofactor (r : ℂ) f ·) (σ₀ : ℂ) :=
    LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (by simp)
  obtain ⟨K, _, hab⟩ := exists_norm_sum_Icc_divisorPow_ofReal_le hr
  have h := tendsto_sum_Icc_mul hσ₁ hg hab (tendsto_sum_Icc_divisorPow_ofReal hr)
  rwa [selbergDelangeCofactor_mul_divisorPow,
    ← selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one hf hσ₀ hσ₁.le hprime hpow,
    Complex.ofReal_inv, ← div_eq_mul_inv] at h

/-- Division-form spelling of `ArithmeticFunction.tendsto_sum_Icc_selbergDelangeConst`. -/
theorem tendsto_sum_Icc_div_selbergDelangeConst :
    Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) / ((x : ℂ) * (Real.log x : ℂ) ^ ((r : ℂ) - 1)))
      atTop (𝓝 (selbergDelangeConst r f / (Real.Gamma r : ℂ))) := by
  simpa only [div_eq_inv_mul] using tendsto_sum_Icc_selbergDelangeConst hf hr hσ₀ hσ₁ hprime hpow

end PositiveOrder

/-- Iterated-summability form of `ArithmeticFunction.tendsto_sum_Icc_selbergDelangeConst`. -/
theorem tendsto_sum_Icc_selbergDelangeConst_of_iterated {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) {r σ₀ : ℝ} (hr : 0 < r) (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ < 1)
    (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - r‖ * (p : ℝ) ^ (-σ₀)))
    (hloc : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀)))
    (hpow : Summable (fun p : Nat.Primes ↦ ∑' k : ℕ,
      ‖f ((p : ℕ) ^ (k + 2))‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ₀))) :
    Tendsto (fun x : ℝ ↦
        ((x : ℂ) * (Real.log x : ℂ) ^ ((r : ℂ) - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n)
      atTop (𝓝 (selbergDelangeConst r f / (Real.Gamma r : ℂ))) :=
  tendsto_sum_Icc_selbergDelangeConst hf hr hσ₀ hσ₁ hprime
    ((summable_prime_pow_tail_prod_iff _ σ₀).mpr ⟨hloc, hpow⟩)

section IntegerOrder
variable {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) {k : ℕ} (hk : 1 ≤ k) {σ₀ : ℝ}
  (hσ₀ : 1 / 2 < σ₀) (hσ₁ : σ₀ < 1)
  (hprime : Summable (fun p : Nat.Primes ↦ ‖f (p : ℕ) - k‖ * (p : ℝ) ^ (-σ₀)))
  (hpow : Summable (fun pk : Nat.Primes × ℕ ↦
    ‖f ((pk.1 : ℕ) ^ (pk.2 + 2))‖ * (pk.1 : ℝ) ^ (-((pk.2 + 2 : ℕ) : ℝ) * σ₀)))
include hf hk hσ₀ hσ₁ hprime hpow

/-- **Quantitative Selberg--Delange summatory theorem at positive integer orders**:
$\sum_{1 \le n \le x} f(n) = \frac{\mathcal{C}_k(f)}{(k - 1)!} x (\log x)^{k - 1} +
O(x (\log x)^{k - 2})$ for all $x \ge 2$ (`cpow` form). -/
theorem exists_norm_sum_Icc_natCast_sub_selbergDelangeConst_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          selbergDelangeConst k f / ((k - 1).factorial : ℂ) *
            (x : ℂ) * (Real.log x : ℂ) ^ ((k : ℂ) - 1)‖ ≤
        C * x * Real.log x ^ ((k : ℝ) - 2) := by
  have hg : LSeriesSummable (selbergDelangeCofactor (k : ℂ) f ·) (σ₀ : ℂ) :=
    LSeriesSummable_selbergDelangeCofactor hf hσ₀ hprime hpow (by simp)
  obtain ⟨K, _, ha⟩ := exists_norm_sum_Icc_divisorPow_natCast_complex_sub_le hk
  have ha' : ∀ y : ℝ, 2 ≤ y →
      ‖(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (k : ℂ) m) -
          (((k - 1).factorial : ℂ)⁻¹) * (y : ℂ) * (Real.log y : ℂ) ^ ((k : ℂ) - 1)‖ ≤
        K * y * Real.log y ^ ((k : ℂ).re - 2) := by simpa using ha
  obtain ⟨C, hC, h⟩ := exists_norm_sum_Icc_mul_sub_le hσ₁ hg ha'
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := h x hx
  rwa [selbergDelangeCofactor_mul_divisorPow,
    ← selbergDelangeConst_eq_LSeries_selbergDelangeCofactor_one hf hσ₀ hσ₁.le hprime hpow,
    ← div_eq_mul_inv, Complex.natCast_re] at h1

/-- Natural-power `(Real.log x : ℂ) ^ (k - 1)` form of
`ArithmeticFunction.exists_norm_sum_Icc_natCast_sub_selbergDelangeConst_le`. -/
theorem exists_norm_sum_Icc_natCast_sub_selbergDelangeConst_pow_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) -
          selbergDelangeConst k f / ((k - 1).factorial : ℂ) *
            (x : ℂ) * (Real.log x : ℂ) ^ (k - 1)‖ ≤
        C * x * Real.log x ^ ((k : ℝ) - 2) := by
  obtain ⟨C, hC, h⟩ :=
    exists_norm_sum_Icc_natCast_sub_selbergDelangeConst_le hf hk hσ₀ hσ₁ hprime hpow
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hpow_eq : (Real.log x : ℂ) ^ ((k : ℂ) - 1) = (Real.log x : ℂ) ^ (k - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hk, Complex.cpow_natCast]
  simpa only [hpow_eq] using h x hx

end IntegerOrder

/-! ### Internal Real-Projection Helpers -/

private lemma tendsto_re_sum_Icc_of_LSeriesSummable {f : ArithmeticFunction ℂ} {F : ℕ → ℝ}
    {r σ₀ : ℝ} (hr : 0 < r) (hσ₁ : σ₀ < 1)
    (hg : LSeriesSummable (selbergDelangeCofactor (r : ℂ) f ·) (σ₀ : ℂ))
    (hF : ∀ {n : ℕ}, n ≠ 0 → (f n).re = F n) {P : Nat.Primes → ℝ}
    (hprod : HasProd P (LSeries (selbergDelangeCofactor (r : ℂ) f ·) 1).re) :
    Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n)
      atTop (𝓝 ((Real.Gamma r)⁻¹ * ∏' p : Nat.Primes, P p)) := by
  obtain ⟨K, _, hab⟩ := exists_norm_sum_Icc_divisorPow_ofReal_le hr
  have hc := tendsto_sum_Icc_mul hσ₁ hg hab (tendsto_sum_Icc_divisorPow_ofReal hr)
  rw [selbergDelangeCofactor_mul_divisorPow] at hc
  have hre := (Complex.continuous_re.tendsto _).comp hc
  have hlim_eq :
      (LSeries (selbergDelangeCofactor (r : ℂ) f ·) 1 * (((Real.Gamma r)⁻¹ : ℝ) : ℂ)).re =
      (Real.Gamma r)⁻¹ * ∏' p : Nat.Primes, P p := by
    rw [mul_comm, Complex.re_ofReal_mul, hprod.tprod_eq]
  rw [hlim_eq] at hre
  refine hre.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hscale : ((x : ℂ) * (Real.log x : ℂ) ^ ((r : ℂ) - 1))⁻¹ =
      (((x * Real.log x ^ (r - 1))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hlog_pos.le,
      ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  simp only [Function.comp_apply, hscale, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun n hn ↦ hF (by linarith [(Finset.mem_Icc.mp hn).1])

private lemma exists_abs_re_sum_Icc_natCast_sub_le {f : ArithmeticFunction ℂ} {F : ℕ → ℝ}
    {k : ℕ} (hk : 1 ≤ k) {σ₀ : ℝ} (hσ₁ : σ₀ < 1)
    (hg : LSeriesSummable (selbergDelangeCofactor (k : ℂ) f ·) (σ₀ : ℂ))
    (hF : ∀ {n : ℕ}, n ≠ 0 → (f n).re = F n) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n) -
          (LSeries (selbergDelangeCofactor (k : ℂ) f ·) 1).re /
            (k - 1).factorial * x * Real.log x ^ (k - 1)| ≤
        C * x * Real.log x ^ ((k : ℝ) - 2) := by
  obtain ⟨K, _, ha⟩ := exists_norm_sum_Icc_divisorPow_natCast_complex_sub_le hk
  have ha' : ∀ y : ℝ, 2 ≤ y →
      ‖(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, divisorPow (k : ℂ) m) -
          (((k - 1).factorial : ℂ)⁻¹) * (y : ℂ) * (Real.log y : ℂ) ^ ((k : ℂ) - 1)‖ ≤
        K * y * Real.log y ^ ((k : ℂ).re - 2) := by simpa using ha
  obtain ⟨C, hC, h⟩ := exists_norm_sum_Icc_mul_sub_le hσ₁ hg ha'
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hnorm := h x hx
  rw [selbergDelangeCofactor_mul_divisorPow, Complex.natCast_re] at hnorm
  refine (le_of_eq ?_).trans ((Complex.abs_re_le_norm _).trans hnorm)
  congr 1
  have hpow_eq : (Real.log x : ℂ) ^ ((k : ℂ) - 1) = ((Real.log x ^ (k - 1) : ℝ) : ℂ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hk, Complex.cpow_natCast, Complex.ofReal_pow]
  have hmain_re :
      (LSeries (selbergDelangeCofactor (k : ℂ) f ·) 1 * (((k - 1).factorial : ℂ)⁻¹) *
          (x : ℂ) * (Real.log x : ℂ) ^ ((k : ℂ) - 1)).re =
        (LSeries (selbergDelangeCofactor (k : ℂ) f ·) 1).re /
          (k - 1).factorial * x * Real.log x ^ (k - 1) := by
    rw [hpow_eq, ← Complex.ofReal_natCast (k - 1).factorial, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      div_eq_mul_inv]
  rw [Complex.sub_re, Complex.re_sum, hmain_re]
  congr 1; exact (Finset.sum_congr rfl fun n hn ↦ hF (by linarith [(Finset.mem_Icc.mp hn).1])).symm

/-! ### Sathe--Selberg Exponential Prime-Factor Moments -/

/-- **Sathe--Selberg asymptotic for $\sum_{n \le x} r^{\omega(n)}$** for all real $r > 0$. -/
theorem tendsto_sum_Icc_rpow_omega {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ ω n)
      atTop (𝓝 ((Real.Gamma r)⁻¹ *
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ (r - 1) * (1 + (r - 1) / (p : ℝ))))) :=
  tendsto_re_sum_Icc_of_LSeriesSummable hr (σ₀ := 3 / 4) (by norm_num)
    (LSeriesSummable_selbergDelangeCofactor_omegaPow (r : ℂ) (by norm_num))
    (fun hn ↦ by rw [← ofReal_omegaPow, Complex.ofReal_re, omegaPow_apply_of_ne_zero r hn])
    (LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_hasProd_re hr)

/-- Strict positivity of the Sathe--Selberg leading constant for $r^{\omega(n)}$ ($r > 0$). -/
theorem satheSelberg_omegaPow_const_pos {r : ℝ} (hr : 0 < r) :
    0 < (Real.Gamma r)⁻¹ *
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ (r - 1) * (1 + (r - 1) / (p : ℝ))) := by
  rw [(LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_hasProd_re hr).tprod_eq]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hr))
    (re_LSeries_selbergDelangeCofactor_omegaPow_ofReal_one_pos hr)

/-- **Quantitative Sathe--Selberg formula for $\sum_{n \le x} k^{\omega(n)}$** at integer orders
$k \ge 1$. -/
theorem exists_abs_sum_Icc_pow_omega_sub_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((k ^ ω n : ℕ) : ℝ)) -
          (LSeries (selbergDelangeCofactor (k : ℂ) (omegaPow (k : ℂ)) ·) 1).re /
            (k - 1).factorial * x * Real.log x ^ (k - 1)| ≤
        C * x * Real.log x ^ ((k : ℝ) - 2) :=
  exists_abs_re_sum_Icc_natCast_sub_le hk (σ₀ := 3 / 4) (by norm_num)
    (LSeriesSummable_selbergDelangeCofactor_omegaPow (k : ℂ) (by norm_num))
    fun hn ↦ by
      rw [← Complex.ofReal_natCast k, ← ofReal_omegaPow, Complex.ofReal_re,
        omegaPow_apply_of_ne_zero (k : ℝ) hn, Nat.cast_pow]

/-- **Quantitative formula for $\sum_{n \le x} 2^{\omega(n)}$**:
$\sum_{1 \le n \le x} 2^{\omega(n)} = \frac{6}{\pi^2} x \log x + O(x)$ for $x \ge 2$. -/
theorem exists_abs_sum_Icc_two_pow_omega_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((2 ^ ω n : ℕ) : ℝ)) -
          6 / Real.pi ^ 2 * x * Real.log x| ≤ C * x := by
  obtain ⟨C, hC, h⟩ := exists_abs_sum_Icc_pow_omega_sub_le (k := 2) (by omega)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h2 := h x hx
  have hL : (LSeries (selbergDelangeCofactor ((2 : ℕ) : ℂ) (omegaPow ((2 : ℕ) : ℂ)) ·) 1).re =
      6 / Real.pi ^ 2 := by
    rw [Nat.cast_ofNat, LSeries_selbergDelangeCofactor_omegaPow_two_one]
    simp [← Complex.ofReal_pow]
  rwa [hL, show (2 - 1 : ℕ).factorial = 1 from rfl, Nat.cast_one, div_one,
    show (2 - 1 : ℕ) = 1 from rfl, pow_one, show ((2 : ℕ) : ℝ) - 2 = 0 by norm_num,
    Real.rpow_zero, mul_one] at h2

/-- **Sathe--Selberg asymptotic for squarefree weights $\sum_{n \le x} \mu(n)^2 r^{\omega(n)}$**
($r > 0$). -/
theorem tendsto_sum_Icc_moebius_sq_mul_pow_omega {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦
        (x * Real.log x ^ (r - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2 * r ^ ω n)
      atTop (𝓝 ((Real.Gamma r)⁻¹ *
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ r * (1 + r / (p : ℝ))))) :=
  tendsto_re_sum_Icc_of_LSeriesSummable hr (σ₀ := 3 / 4) (by norm_num)
    (LSeriesSummable_selbergDelangeCofactor_squarefreeOmegaPow (r : ℂ) (by norm_num))
    (fun hn ↦ by
      rw [← ofReal_squarefreeOmegaPow, Complex.ofReal_re,
        squarefreeOmegaPow_apply_of_ne_zero r hn])
    (LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_hasProd_re hr)

/-- Strict positivity of the Sathe--Selberg leading constant for $\mu(n)^2 r^{\omega(n)}$
($r > 0$). -/
theorem satheSelberg_squarefreeOmegaPow_const_pos {r : ℝ} (hr : 0 < r) :
    0 < (Real.Gamma r)⁻¹ *
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ r * (1 + r / (p : ℝ))) := by
  rw [(LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_hasProd_re hr).tprod_eq]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hr))
    (re_LSeries_selbergDelangeCofactor_squarefreeOmegaPow_ofReal_one_pos hr)

/-- **Quantitative squarefree counting theorem**:
$\sum_{1 \le n \le x} \mu(n)^2 = \frac{6}{\pi^2} x + O(x / \log x)$ for all $x \ge 2$. -/
theorem exists_abs_sum_Icc_moebius_sq_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2) - 6 / Real.pi ^ 2 * x| ≤
        C * x / Real.log x := by
  have hg : LSeriesSummable (selbergDelangeCofactor ((1 : ℕ) : ℂ) (squarefreeOmegaPow 1) ·)
      ((3 / 4 : ℝ) : ℂ) := by
    simpa using LSeriesSummable_selbergDelangeCofactor_squarefreeOmegaPow 1
      (s := ((3 / 4 : ℝ) : ℂ)) (by norm_num)
  obtain ⟨C, hC, h⟩ := exists_abs_re_sum_Icc_natCast_sub_le (f := squarefreeOmegaPow 1)
    (F := fun n ↦ (μ n : ℝ) ^ 2) (k := 1) le_rfl (σ₀ := 3 / 4) (by norm_num) hg
    (fun _ ↦ by
      rw [← Complex.ofReal_one, ← ofReal_squarefreeOmegaPow, Complex.ofReal_re,
        squarefreeOmegaPow_one_left_apply])
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := h x hx
  have hL : (LSeries (selbergDelangeCofactor ((1 : ℕ) : ℂ) (squarefreeOmegaPow 1) ·) 1).re =
      6 / Real.pi ^ 2 := by
    rw [Nat.cast_one, LSeries_selbergDelangeCofactor_squarefreeOmegaPow_one_one]
    simp [← Complex.ofReal_pow]
  rwa [hL, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
    show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv] at h1

/-- **Sathe--Selberg asymptotic for $\sum_{n \le x} r^{\Omega(n)}$** for all real $r \in (0, 2)$. -/
theorem tendsto_sum_Icc_pow_bigOmega {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    Tendsto (fun x : ℝ ↦ (x * Real.log x ^ (r - 1))⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, r ^ Ω n)
      atTop (𝓝 ((Real.Gamma r)⁻¹ *
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ r * (1 - r / (p : ℝ))⁻¹))) := by
  have hzr : ‖(r : ℂ)‖ < 2 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  obtain ⟨σ₀, ⟨_, hσ₁⟩, hsum⟩ := exists_sigma_Ioo_LSeriesSummable_bigOmegaPow hzr
  exact tendsto_re_sum_Icc_of_LSeriesSummable hr₀ hσ₁ (hsum (by simp))
    (fun hn ↦ by rw [← ofReal_bigOmegaPow, Complex.ofReal_re, bigOmegaPow_apply_of_ne_zero r hn])
    (LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_hasProd_re hr₀ hr₂)

/-- Strict positivity of the Sathe--Selberg leading constant for $r^{\Omega(n)}$
($r \in (0, 2)$). -/
theorem satheSelberg_bigOmegaPow_const_pos {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    0 < (Real.Gamma r)⁻¹ *
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ r * (1 - r / (p : ℝ))⁻¹) := by
  rw [(LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_hasProd_re hr₀ hr₂).tprod_eq]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hr₀))
    (re_LSeries_selbergDelangeCofactor_bigOmegaPow_ofReal_one_pos hr₀ hr₂)

/-! ### Ramanujan--Wilson Moments of Real Powers of the Divisor Function -/

/-- **Ramanujan--Wilson asymptotic for $\sum_{n \le x} d(n)^\alpha$** for every $\alpha \in
\mathbb{R}$. -/
theorem tendsto_sum_Icc_cardDivisors_rpow (α : ℝ) :
    Tendsto (fun x : ℝ ↦
        (x * Real.log x ^ ((2 : ℝ) ^ α - 1))⁻¹ *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ α)
      atTop (𝓝 ((Real.Gamma ((2 : ℝ) ^ α))⁻¹ *
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ ((2 : ℝ) ^ α) *
          ∑' k : ℕ, ((k + 1 : ℝ) ^ α) / (p : ℝ) ^ k))) :=
  tendsto_re_sum_Icc_of_LSeriesSummable (by positivity : (0 : ℝ) < (2 : ℝ) ^ α)
    (σ₀ := 3 / 4) (by norm_num)
    (LSeriesSummable_selbergDelangeCofactor_cardDivisorsRpow α (by norm_num))
    (fun hn ↦ re_cardDivisorsRpow_of_ne_zero α hn)
    (LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd_re α)

/-- Strict positivity of the Ramanujan--Wilson leading constant for $d(n)^\alpha$ for all
$\alpha \in \mathbb{R}$. -/
theorem ramanujanWilson_cardDivisorsRpow_const_pos (α : ℝ) :
    0 < (Real.Gamma ((2 : ℝ) ^ α))⁻¹ *
      ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ ((2 : ℝ) ^ α) *
        ∑' k : ℕ, ((k + 1 : ℝ) ^ α) / (p : ℝ) ^ k) := by
  rw [(LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_hasProd_re α).tprod_eq]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
    (re_LSeries_selbergDelangeCofactor_cardDivisorsRpow_one_pos α)

private lemma ramanujanWilson_inv_cardDivisors_const_eq :
    (Real.Gamma ((2 : ℝ) ^ (-1 : ℝ)))⁻¹ *
        ∏' p : Nat.Primes, ((1 - 1 / (p : ℝ)) ^ ((2 : ℝ) ^ (-1 : ℝ)) *
          ∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 : ℝ)) / (p : ℝ) ^ k) =
      (Real.sqrt Real.pi)⁻¹ *
        ∏' p : Nat.Primes, (Real.sqrt (1 - 1 / (p : ℝ)) *
          ∑' k : ℕ, 1 / ((k + 1 : ℝ) * (p : ℝ) ^ k)) := by
  have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  rw [h2, Real.Gamma_one_half_eq]
  refine congrArg ((Real.sqrt Real.pi)⁻¹ * ·) (tprod_congr fun p ↦ ?_)
  rw [← Real.sqrt_eq_rpow]
  exact congrArg _ (tsum_congr fun k ↦ by rw [Real.rpow_neg_one, ← one_div, div_div])

/-- **Reciprocal divisor-sum asymptotic ($\alpha = -1$)**:
$\lim_{x \to \infty} \frac{\sqrt{\log x}}{x} \sum_{1 \le n \le x} \frac{1}{d(n)} =
\frac{1}{\sqrt{\pi}} \prod_p \sqrt{1 - 1 / p} \sum_{k = 0}^\infty \frac{1}{(k + 1) p^k}$. -/
theorem tendsto_sum_Icc_inv_cardDivisors :
    Tendsto (fun x : ℝ ↦
        Real.sqrt (Real.log x) / x * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 1 / (n.divisors.card : ℝ))
      atTop (𝓝 ((Real.sqrt Real.pi)⁻¹ *
        ∏' p : Nat.Primes, (Real.sqrt (1 - 1 / (p : ℝ)) *
          ∑' k : ℕ, 1 / ((k + 1 : ℝ) * (p : ℝ) ^ k)))) := by
  have h := tendsto_sum_Icc_cardDivisors_rpow (-1)
  rw [ramanujanWilson_inv_cardDivisors_const_eq] at h
  refine h.congr' ((eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ ?_)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hexp : (2 : ℝ) ^ (-1 : ℝ) - 1 = -(1 / 2 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
  have hscale : (x * Real.log x ^ ((2 : ℝ) ^ (-1 : ℝ) - 1))⁻¹ = Real.sqrt (Real.log x) / x := by
    rw [hexp, Real.rpow_neg hlog_pos.le, ← Real.sqrt_eq_rpow, mul_inv, inv_inv, div_eq_inv_mul]
  dsimp only; rw [hscale]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_neg_one, one_div]

/-- Strict positivity of the reciprocal divisor-sum constant ($\alpha = -1$). -/
theorem ramanujanWilson_inv_cardDivisors_const_pos :
    0 < (Real.sqrt Real.pi)⁻¹ *
      ∏' p : Nat.Primes, (Real.sqrt (1 - 1 / (p : ℝ)) *
        ∑' k : ℕ, 1 / ((k + 1 : ℝ) * (p : ℝ) ^ k)) := by
  rw [← ramanujanWilson_inv_cardDivisors_const_eq]
  exact ramanujanWilson_cardDivisorsRpow_const_pos (-1)

/-- **Ramanujan's second-moment theorem for the divisor function ($\alpha = 2$)**:
$\sum_{1 \le n \le x} d(n)^2 = \frac{1}{\pi^2} x (\log x)^3 + O(x (\log x)^2)$ for all $x \ge 2$. -/
theorem exists_abs_sum_Icc_cardDivisors_sq_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n.divisors.card ^ 2 : ℕ) : ℝ)) -
          1 / Real.pi ^ 2 * x * Real.log x ^ 3| ≤ C * x * Real.log x ^ 2 := by
  have hg : LSeriesSummable (selbergDelangeCofactor ((4 : ℕ) : ℂ) (cardDivisorsRpow 2) ·)
      ((3 / 4 : ℝ) : ℂ) := by
    have hsum := LSeriesSummable_selbergDelangeCofactor_cardDivisorsRpow 2
      (s := ((3 / 4 : ℝ) : ℂ)) (by norm_num)
    have h4 : (((2 : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
    rwa [h4] at hsum
  obtain ⟨C, hC, h⟩ := exists_abs_re_sum_Icc_natCast_sub_le (f := cardDivisorsRpow 2)
    (F := fun n ↦ ((n.divisors.card ^ 2 : ℕ) : ℝ)) (k := 4) (by omega) (σ₀ := 3 / 4) (by norm_num)
    hg fun hn ↦ by
      rw [re_cardDivisorsRpow_of_ne_zero 2 hn, Real.rpow_two, Nat.cast_pow]
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h4 := h x hx
  have hL : (LSeries (selbergDelangeCofactor ((4 : ℕ) : ℂ) (cardDivisorsRpow 2) ·) 1).re /
      (4 - 1).factorial = 1 / Real.pi ^ 2 := by
    rw [Nat.cast_ofNat, LSeries_selbergDelangeCofactor_cardDivisorsRpow_two_one,
      show (4 - 1 : ℕ).factorial = 6 from rfl, Nat.cast_ofNat]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      Complex.ofReal_re]
    ring
  rwa [hL, show (4 - 1 : ℕ) = 3 from rfl, show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num,
    Real.rpow_two] at h4

end ArithmeticFunction
