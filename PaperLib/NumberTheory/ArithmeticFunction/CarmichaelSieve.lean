module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.PrimeCounting
public import PaperLib.NumberTheory.ArithmeticFunction.Carmichael

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.ArithmeticFunction.BonferroniSieve
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

/-!
# Windowed Sieve Bounds for Prime Divisors of Carmichael's Function

This module builds on the elementary Bonferroni inclusion-exclusion sieve and the uniform
Halberstam–Richert upper bound in `PaperLib.NumberTheory.ArithmeticFunction.BonferroniSieve` to
prove the two main sieve estimates for the Erdős–Pomerance–Schmutz (1991) second-order asymptotic
of $\log(n / \lambda(n))$:

1. **$L^1$ bound on small primes** ($q \le y_1 = L_2 / (4 \log L_3)$): the average of
   $W_{\le y_1}(n) = \sum_{q \le y_1} \mathbf{1}_{q \nmid \lambda(n)} \log q$ over $n \in [1, N]$
   is $O(L_2 / L_3^4)$.
2. **Windowed sifted surrogate and $L^2$ variance bound** ($y_1 < q \le y_2 = L_2 L_3$):
   approximating $W_0(n) = \sum_{y_1 < q \le y_2} \mathbf{1}_{q \nmid \lambda(n)} \log q$ from
   above by the small-prime sifted surrogate $\widetilde{W}(n)$ yields $L^1$ truncation error
   $O(L_3^3)$, mean error $|\Pi - M_0| = O(L_3^3)$, and $L^2$ variance
   $O(L_2 L_3^4 + L_2^2 / L_3^{38})$.

## References

- P. Erdős, C. Pomerance, and E. Schmutz (1991), *Carmichael's lambda function*, *Acta Arith.*
  **58**, no. 4, 363–385, `doi:10.4064/aa-58-4-363-385` (`MR1121092`).
-/

public section

open Filter Finset
open scoped Topology

namespace PaperLib.ArithmeticFunction

open _root_.ArithmeticFunction

private lemma floor_natCast_div (N d : ℕ) : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    refine (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg N) hd0.le)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self N d
    · rw [div_lt_iff₀ hd0]
      have h : N < (N / d + 1) * d := by
        have h1 := Nat.div_add_mod N d
        have h2 := Nat.mod_lt N (Nat.pos_of_ne_zero hd)
        nlinarith
      exact_mod_cast h

/-! ### Part 3: Small-Prime $L^1$ Bound and Windowed Sieve Variance -/

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma sum_primesLE_log_le_two_mul {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) ≤ 2 * x := by
  have h1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Nat.mem_primesLE, mem_filter, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.zero_le p, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [h1]
  exact (Chebyshev.theta_le_log4_mul_x hx).trans
    (mul_le_mul_of_nonneg_right log_four_le_two hx)

private lemma sum_Icc_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ k _ =>
    cases k with
    | zero => norm_num
    | succ r =>
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ u ihu =>
          cases u with
          | zero => norm_num
          | succ v =>
            rw [sum_Icc_succ_top (by omega : 1 ≤ v + 2)]
            have hstep := ihu (by omega)
            have hv1 : (0 : ℝ) < (v + 1 : ℕ) := by positivity
            have hv2 : (0 : ℝ) < (v + 2 : ℕ) := by positivity
            have hdiff : (1 : ℝ) / ((v + 2 : ℕ) : ℝ) ^ 2 ≤
                1 / ((v + 1 : ℕ) : ℝ) - 1 / ((v + 2 : ℕ) : ℝ) := by
              rw [show 1 / ((v + 1 : ℕ) : ℝ) - 1 / ((v + 2 : ℕ) : ℝ) =
                1 / (((v + 1 : ℕ) : ℝ) * ((v + 2 : ℕ) : ℝ)) by
                  field_simp [hv1.ne', hv2.ne']; push_cast; ring]
              refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
              push_cast; nlinarith
            linarith
      have h := htele (r + 2) (by omega)
      linarith [show (0 : ℝ) ≤ 1 / ((r + 2 : ℕ) : ℝ) by positivity]

private lemma sum_inv_sq_primesCongrOne_le {q : ℕ} (hq : 2 ≤ q) (z : ℝ) :
    ∑ p ∈ Nat.primesCongrOne q z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (q : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmem_div : ∀ p ∈ Nat.primesCongrOne q z,
      1 ≤ (p - 1) / q ∧ (p - 1) / q ≤ ⌊z⌋₊ ∧ (p - 1) / q * q + 1 = p := by
    intro p hp
    rcases Nat.mem_primesCongrOne_iff_le_floor.mp hp with ⟨hpr, hle, hmod⟩
    have hqp : q ∣ p - 1 :=
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2
    have hp2 : 2 ≤ p := hpr.two_le
    have hmul : (p - 1) / q * q = p - 1 := Nat.div_mul_cancel hqp
    have h1 : 1 ≤ (p - 1) / q := by
      by_contra h0; push Not at h0
      have : (p - 1) / q = 0 := Nat.lt_one_iff.mp h0
      rw [this, zero_mul] at hmul; omega
    have h2 : (p - 1) / q ≤ ⌊z⌋₊ := (Nat.div_le_self (p - 1) q).trans (by omega)
    exact ⟨h1, h2, by omega⟩
  have hinj : Set.InjOn (fun p ↦ (p - 1) / q) (Nat.primesCongrOne q z : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 := (hmem_div p₁ hp₁).2.2
    have h2 := (hmem_div p₂ hp₂).2.2
    rw [heq] at h1; omega
  have hterm : ∀ p ∈ Nat.primesCongrOne q z,
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ (1 / (q : ℝ) ^ 2) * (1 / (((p - 1) / q : ℕ) : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hm1, _, hpeq⟩ := hmem_div p hp
    have hm_pos : (0 : ℝ) < (((p - 1) / q : ℕ) : ℝ) := by exact_mod_cast hm1
    have hle : (((p - 1) / q : ℕ) : ℝ) * (q : ℝ) ≤ (p : ℝ) := by
      have : (p - 1) / q * q ≤ p := by omega
      exact_mod_cast this
    rw [show (1 / (q : ℝ) ^ 2) * (1 / (((p - 1) / q : ℕ) : ℝ) ^ 2) =
      1 / ((((p - 1) / q : ℕ) : ℝ) * (q : ℝ)) ^ 2 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) hle 2)
  calc ∑ p ∈ Nat.primesCongrOne q z, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Nat.primesCongrOne q z,
          (1 / (q : ℝ) ^ 2) * (1 / (((p - 1) / q : ℕ) : ℝ) ^ 2) := sum_le_sum hterm
    _ = (1 / (q : ℝ) ^ 2) * ∑ p ∈ Nat.primesCongrOne q z,
          (1 : ℝ) / (((p - 1) / q : ℕ) : ℝ) ^ 2 := (mul_sum _ _ _).symm
    _ = (1 / (q : ℝ) ^ 2) * ∑ m ∈ (Nat.primesCongrOne q z).image (fun p ↦ (p - 1) / q),
          (1 : ℝ) / (m : ℝ) ^ 2 := by
        congr 1
        exact (sum_image (f := fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2)
          (fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h)).symm
    _ ≤ (1 / (q : ℝ) ^ 2) * ∑ m ∈ Icc 1 ⌊z⌋₊, (1 : ℝ) / (m : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro m hm
        rcases mem_image.mp hm with ⟨p, hp, rfl⟩
        exact mem_Icc.mpr ⟨(hmem_div p hp).1, (hmem_div p hp).2.1⟩
    _ ≤ (1 / (q : ℝ) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two ⌊z⌋₊) (by positivity)
    _ = 2 / (q : ℝ) ^ 2 := by ring

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have hle1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hdiff : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac]
    have hnn : 0 ≤ 1 - Real.exp (-(b - a)) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -(b - a) ≤ 0)]
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ 1 * (1 - Real.exp (-(b - a))) := mul_le_mul_of_nonneg_right hle1 hnn
      _ ≤ b - a := by linarith
  rcases le_total u v with huv | hvu
  · have hnn : 0 ≤ Real.exp (-u) - Real.exp (-v) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -v ≤ -u)]
    rw [abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1 u v hu huv
  · have hnn : 0 ≤ Real.exp (-v) - Real.exp (-u) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ -v)]
    rw [abs_sub_comm, abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
    exact h1 v u hv hvu

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_le : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hsub : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [show 1 / (1 - t) - 1 = t / (1 - t) by field_simp [(by linarith : 1 - t ≠ 0)]; ring,
      div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma primesCongrOne_inter_eq_mul {q₁ q₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) (z : ℝ) :
    Nat.primesCongrOne q₁ z ∩ Nat.primesCongrOne q₂ z = Nat.primesCongrOne (q₁ * q₂) z := by
  ext p
  simp only [mem_inter, Nat.mem_primesCongrOne_iff]
  constructor
  · rintro ⟨⟨hpr, hle, hmod₁⟩, ⟨_, _, hmod₂⟩⟩
    have h1 : q₁ ∣ p - 1 :=
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod₁⟩)).2
    have h2 : q₂ ∣ p - 1 :=
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod₂⟩)).2
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
    have h12 : q₁ * q₂ ∣ p - 1 := hcop.mul_dvd_of_dvd_of_dvd h1 h2
    exact ⟨hpr, hle,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, h12⟩).modEq⟩
  · rintro ⟨hpr, hle, hmod⟩
    have h12 : q₁ * q₂ ∣ p - 1 :=
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2
    have h1 : q₁ ∣ p - 1 := dvd_trans (dvd_mul_right q₁ q₂) h12
    have h2 : q₂ ∣ p - 1 := dvd_trans (dvd_mul_left q₂ q₁) h12
    exact ⟨⟨hpr, hle, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, h1⟩).modEq⟩,
      ⟨hpr, hle, (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hpr, h2⟩).modEq⟩⟩

/-- $L^1$ bound on the small-prime missing-divisor sum
$W_{\le y_1}(n) = \sum_{q \le y_1} \mathbf{1}_{q \nmid \lambda(n)} \log q$:
for sufficiently large $N$, its average over $n \in [1, N]$ is $O(L_2 / L_3^4)$. -/
theorem exists_sum_Icc_not_dvd_carmichael_small_le :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L₂ := Real.log (Real.log (N : ℝ))
      let L₃ := Real.log L₂
      let y₁ := L₂ / (4 * Real.log L₃)
      ∑ n ∈ Icc 1 N, ∑ q ∈ Nat.primesLE ⌊y₁⌋₊,
          (if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤
        C * (N : ℝ) * (L₂ / L₃ ^ 4) := by
  obtain ⟨C₁, hC₁, hHR⟩ := exists_card_Icc_not_dvd_carmichael_le
  have hL2_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hL3_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL2_top
  have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.exp (Real.exp 1) < (N : ℝ) ∧
      (16 : ℕ) ≤ N ∧
      10 ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      Real.log (N : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 8) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.exp (Real.exp 1))),
      eventually_ge_atTop 16, hL3_top.eventually_ge_atTop 10,
      hlog_o.tendsto_div_nhds_zero.eventually_lt_const one_pos] with N h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    simpa [Function.comp_def, div_lt_one (Real.rpow_pos_of_pos hN_pos _)] using h4
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨2 * (1 + C₁), by positivity, N₀, fun N hN ↦ ?_⟩
  dsimp only
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  set y₁ : ℝ := L₂ / (4 * Real.log L₃)
  obtain ⟨hNee, hN16, hL3_10, hlog_lt⟩ := hN₀ N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have he1 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he1.trans hNee.le)
  have hL2_pos : 0 < L₂ := by
    have : (1 : ℝ) < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])) hNee)
    exact Real.log_pos this
  have hL3_pos : 0 < L₃ := by linarith
  have hlogL3_ge1 : 1 ≤ Real.log L₃ := by
    have he1 : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he1.trans hL3_10)
  have hy₁_nn : 0 ≤ y₁ := by dsimp [y₁]; positivity
  have hy₁_le_L2 : y₁ ≤ L₂ := by
    dsimp [y₁]; exact div_le_self hL2_pos.le (by linarith)
  have hL2_le_logN : L₂ ≤ Real.log (N : ℝ) := Real.log_le_self (by linarith)
  have hL3_le_logN : L₃ ≤ Real.log (N : ℝ) := (Real.log_le_self hL2_pos.le).trans hL2_le_logN
  have hinv_sqrt : 1 / Real.sqrt (N : ℝ) ≤ 1 / L₃ ^ 4 := by
    have h4 : L₃ ^ 4 ≤ Real.sqrt (N : ℝ) :=
      calc L₃ ^ 4 ≤ (Real.log (N : ℝ)) ^ 4 := pow_le_pow_left₀ hL3_pos.le hL3_le_logN 4
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 :=
            pow_le_pow_left₀ (by linarith) hlog_lt.le 4
        _ = Real.sqrt (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Real.sqrt_eq_rpow]
            norm_num
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hL3_pos 4) h4
  rw [sum_comm]
  have hq_bd : ∀ q ∈ Nat.primesLE ⌊y₁⌋₊,
      (∑ n ∈ Icc 1 N, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) ≤
        ((1 + C₁) * (N : ℝ) / L₃ ^ 4) * Real.log (q : ℝ) := by
    intro q hq
    have hpr := (Nat.mem_primesLE.mp hq).2
    have hq_le_y1 : (q : ℝ) ≤ y₁ :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp hq).1).trans (Nat.floor_le hy₁_nn)
    have hq_le_logN : (q : ℝ) ≤ Real.log (N : ℝ) :=
      hq_le_y1.trans (hy₁_le_L2.trans hL2_le_logN)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hcard_eq : (∑ n ∈ Icc 1 N, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0) =
        (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ) * Real.log (q : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hcard_eq]
    have hhr := (div_le_iff₀ hN_pos).mp (hHR N hNee q hpr hq_le_logN)
    have hexp_le : Real.exp (-L₂ / ((q : ℝ) - 1)) ≤ 1 / L₃ ^ 4 := by
      have hrat : 4 * Real.log L₃ ≤ L₂ / ((q : ℝ) - 1) := by
        rw [le_div_iff₀ hq1_pos]
        have : (q : ℝ) - 1 ≤ y₁ := by linarith
        calc 4 * Real.log L₃ * ((q : ℝ) - 1) ≤ 4 * Real.log L₃ * y₁ :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = L₂ := by dsimp [y₁]; field_simp [(by positivity : 4 * Real.log L₃ ≠ 0)]
      calc Real.exp (-L₂ / ((q : ℝ) - 1))
          ≤ Real.exp (-(4 * Real.log L₃)) := by
            rw [neg_div]; exact Real.exp_le_exp.mpr (by linarith)
        _ = 1 / L₃ ^ 4 := by
            rw [Real.exp_neg, show 4 * Real.log L₃ = Real.log (L₃ ^ 4) by
              rw [Real.log_pow, Nat.cast_ofNat], Real.exp_log (pow_pos hL3_pos 4), one_div]
    have hcard_le : (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ) ≤
        (1 + C₁) * (N : ℝ) / L₃ ^ 4 := by
      have h1 : 1 / Real.sqrt (N : ℝ) + C₁ * Real.exp (-L₂ / ((q : ℝ) - 1)) ≤
          (1 + C₁) / L₃ ^ 4 := by
        have := mul_le_mul_of_nonneg_left hexp_le hC₁.le
        linarith [show (1 + C₁) / L₃ ^ 4 = 1 / L₃ ^ 4 + C₁ * (1 / L₃ ^ 4) by ring]
      calc (((Icc 1 N).filter (fun n ↦ ¬ q ∣ carmichael n)).card : ℝ)
          ≤ (1 / Real.sqrt (N : ℝ) + C₁ * Real.exp (-L₂ / ((q : ℝ) - 1))) * (N : ℝ) := hhr
        _ ≤ ((1 + C₁) / L₃ ^ 4) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_pos.le
        _ = (1 + C₁) * (N : ℝ) / L₃ ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hcard_le (Real.log_nonneg (by linarith))
  calc ∑ q ∈ Nat.primesLE ⌊y₁⌋₊, ∑ n ∈ Icc 1 N,
          (if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0)
      ≤ ∑ q ∈ Nat.primesLE ⌊y₁⌋₊, ((1 + C₁) * (N : ℝ) / L₃ ^ 4) * Real.log (q : ℝ) :=
        sum_le_sum hq_bd
    _ = ((1 + C₁) * (N : ℝ) / L₃ ^ 4) * ∑ q ∈ Nat.primesLE ⌊y₁⌋₊, Real.log (q : ℝ) :=
        (mul_sum _ _ _).symm
    _ ≤ ((1 + C₁) * (N : ℝ) / L₃ ^ 4) * (2 * y₁) :=
        mul_le_mul_of_nonneg_left (sum_primesLE_log_le_two_mul hy₁_nn) (by positivity)
    _ ≤ ((1 + C₁) * (N : ℝ) / L₃ ^ 4) * (2 * L₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (1 + C₁) * (N : ℝ) * (L₂ / L₃ ^ 4) := by ring

/-- **Windowed sifted surrogate and $L^2$-variance bound** helper (Parts 1–2):
pointwise dominance $W_0 \le \widetilde{W}$ and $L^1$ truncation bound
$\sum_{n=1}^N (\widetilde{W}(n) - W_0(n)) \le (160 + 128 C_{\mathrm{sw}}) N L_3^3$. -/
private lemma carmichael_sieve_surrogate_l1 {C_sw : ℝ} (hC_sw : 0 < C_sw)
    (hSW : ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      |(∑ p ∈ Nat.primesCongrOne d x, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) / (d.totient : ℝ)| ≤
        C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {N : ℕ} {z : ℝ} (hNee : Real.exp (Real.exp 1) < (N : ℝ)) (hN_pos : (0 : ℝ) < (N : ℝ))
    (hL3_100 : 100 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (h4logL3_le : 4 * Real.log (Real.log (Real.log (Real.log (N : ℝ)))) ≤
      Real.log (Real.log (Real.log (N : ℝ))))
    (hz_ge_ee : Real.exp (Real.exp 1) ≤ z) (hz_le_N : z ≤ (N : ℝ))
    (hL2_sub_llz : Real.log (Real.log (N : ℝ)) - Real.log (Real.log z) ≤
      2 * Real.log (Real.log (Real.log (Real.log (N : ℝ)))))
    {Q₀ : Finset ℕ}
    (hQ0_props : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ Real.log z ∧ (q : ℝ) ≤ Real.log (N : ℝ) ∧
      1 + Real.log (q : ℝ) ≤ 4 * Real.log (Real.log (Real.log (N : ℝ))))
    (hsum_Q0_log_div : ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤
      16 * (Real.log (Real.log (Real.log (N : ℝ)))) ^ 2) :
    let L₃ := Real.log (Real.log (Real.log (N : ℝ)))
    let W₀ := fun n ↦ ∑ q ∈ Q₀, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0
    let Wt := fun n ↦ ∑ q ∈ Q₀,
      if ∀ p ∈ Nat.primesCongrOne q z, ¬ p ∣ n then Real.log (q : ℝ) else 0
    (∀ n ∈ Icc 1 N, W₀ n ≤ Wt n) ∧
    (∑ n ∈ Icc 1 N, (Wt n - W₀ n)) ≤ (160 + 128 * C_sw) * (N : ℝ) * L₃ ^ 3 := by
  dsimp only
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  let Pq : ℕ → Finset ℕ := fun q ↦ Nat.primesCongrOne q z
  let W₀ : ℕ → ℝ := fun n ↦ ∑ q ∈ Q₀, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0
  let Wt : ℕ → ℝ := fun n ↦ ∑ q ∈ Q₀, if ∀ p ∈ Pq q, ¬ p ∣ n then Real.log (q : ℝ) else 0
  have hL3_pos : 0 < L₃ := by linarith
  have hdiv_imp : ∀ {n q : ℕ}, n ≠ 0 → q.Prime → ¬ (∀ p ∈ Pq q, ¬ p ∣ n) → q ∣ carmichael n := by
    intro n q hn0 hpr hnot
    push Not at hnot
    rcases hnot with ⟨p, hp, hpn⟩
    have hp_pr := (Nat.mem_primesCongrOne_iff.mp hp).1
    have hqp : q ∣ p - 1 :=
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hp_pr, (Nat.mem_primesCongrOne_iff.mp hp).2.2⟩)).2
    have hiff := prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hn0 hpr (Or.inr rfl) le_rfl
    rw [pow_one] at hiff
    exact hiff.mpr (Or.inr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hpn, hn0⟩, hqp⟩)
  constructor
  · intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    refine sum_le_sum fun q hq ↦ ?_
    have hpr := (hQ0_props q hq).1
    by_cases h1 : q ∣ carmichael n <;> by_cases h2 : ∀ p ∈ Pq q, ¬ p ∣ n
    · dsimp only [Pq] at h2 ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      exact Real.log_natCast_nonneg q
    · dsimp only [Pq] at h2 ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    · dsimp only [Pq] at h2 ⊢
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
    · exact absurd (hdiv_imp hn0 hpr h2) h1
  · have hdiff_swap : ∑ n ∈ Icc 1 N, (Wt n - W₀ n) =
        ∑ q ∈ Q₀, Real.log (q : ℝ) *
          (((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card : ℝ) := by
      simp_rw [Wt, W₀, ← sum_sub_distrib]
      rw [sum_comm]
      refine sum_congr rfl fun q hq ↦ ?_
      have hpr := (hQ0_props q hq).1
      have hpt : ∀ n ∈ Icc 1 N,
          ((if ∀ p ∈ Pq q, ¬ p ∣ n then Real.log (q : ℝ) else 0) -
            (if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0)) =
          if (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n then Real.log (q : ℝ) else 0 := by
        intro n hn
        have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
        by_cases h1 : ∀ p ∈ Pq q, ¬ p ∣ n <;> by_cases h2 : q ∣ carmichael n
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h), sub_zero]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2), sub_self]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1), sub_self]
        · exact absurd (hdiv_imp hn0 hpr h1) h2
      rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hdiff_swap]
    have hcard_dvd : ∀ d : ℕ, 1 ≤ d →
        (((Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      intro d hd1
      have hbi : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
        ext m; simp only [mem_filter, mem_Icc, mem_image]
        constructor
        · rintro ⟨⟨hm1, hmN⟩, ⟨t, rfl⟩⟩
          refine ⟨t, ⟨?_, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact hmN)⟩, rfl⟩
          by_contra ht0; simp only [not_le, Nat.lt_one_iff] at ht0; subst ht0; omega
        · rintro ⟨t, ⟨ht1, htdiv⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hd1 ht1, mul_comm t d ▸ (Nat.le_div_iff_mul_le hd1).mp htdiv⟩,
            dvd_mul_right d t⟩
      rw [hbi, card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
        Nat.card_Icc, Nat.add_sub_cancel, ← floor_natCast_div]
      exact Nat.floor_le (by positivity)
    have hcard_q : ∀ q ∈ Q₀,
        (((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card : ℝ) ≤
          (N : ℝ) * ((10 + 8 * C_sw) * L₃ / ((q : ℝ) - 1)) := by
      intro q hq
      obtain ⟨hpr, hq_logz, hq_logN, hlogq⟩ := hQ0_props q hq
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hsub : (Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n) ⊆
          ((Icc 1 N).filter (q ^ 2 ∣ ·)) ∪
            (Nat.primesCongrOne q (N : ℝ) \ Pq q).biUnion (fun p ↦ (Icc 1 N).filter (p ∣ ·)) := by
        intro n hn
        rcases mem_filter.mp hn with ⟨hnIcc, hnoP, hql⟩
        have hn0 : n ≠ 0 := by have := (mem_Icc.mp hnIcc).1; omega
        have hiff := prime_pow_dvd_carmichael_iff_of_ne_two_or_eq_one hn0 hpr (Or.inr rfl) le_rfl
        rw [pow_one] at hiff
        rcases hiff.mp hql with hq2n | ⟨p, hp_fac, hqp⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hnIcc, hq2n⟩)
        · refine mem_union_right _ (mem_biUnion.mpr ⟨p, ?_, mem_filter.mpr ⟨hnIcc,
            Nat.dvd_of_mem_primeFactors hp_fac⟩⟩)
          have hp_pr := Nat.prime_of_mem_primeFactors hp_fac
          have hp_le_N : p ≤ N :=
            (Nat.le_of_dvd (mem_Icc.mp hnIcc).1 (Nat.dvd_of_mem_primeFactors hp_fac)).trans
              (mem_Icc.mp hnIcc).2
          have hp_memN : p ∈ Nat.primesCongrOne q (N : ℝ) :=
            Nat.mem_primesCongrOne_iff_le_floor.mpr ⟨hp_pr, by rwa [Nat.floor_natCast],
              (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mpr ⟨hp_pr, hqp⟩).modEq⟩
          exact mem_sdiff.mpr ⟨hp_memN, fun hmem ↦ hnoP p hmem (Nat.dvd_of_mem_primeFactors hp_fac)⟩
      have hcard_le :
          (((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card : ℝ) ≤
            (N : ℝ) * (1 / (q : ℝ) ^ 2 +
              ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, 1 / (p : ℝ)) := by
        have h1 : ((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card ≤
            ((Icc 1 N).filter (q ^ 2 ∣ ·)).card +
              ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, ((Icc 1 N).filter (p ∣ ·)).card :=
          (card_le_card hsub).trans
            ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
        have h1r :
            (((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card : ℝ) ≤
              (((Icc 1 N).filter (q ^ 2 ∣ ·)).card : ℝ) +
                ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q,
                  (((Icc 1 N).filter (p ∣ ·)).card : ℝ) := by
          exact_mod_cast h1
        have h2 : (((Icc 1 N).filter (q ^ 2 ∣ ·)).card : ℝ) ≤ (N : ℝ) / ((q ^ 2 : ℕ) : ℝ) :=
          hcard_dvd (q ^ 2) (by have := hpr.two_le; nlinarith)
        have h3 : ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q,
              (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤
            ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, (N : ℝ) / (p : ℝ) :=
          sum_le_sum fun p hp ↦
            hcard_dvd p (Nat.mem_primesCongrOne_iff.mp (mem_sdiff.mp hp).1).1.pos
        push_cast at h2
        rw [mul_add, mul_sum]
        have h4 : (N : ℝ) * (1 / (q : ℝ) ^ 2) = (N : ℝ) / (q : ℝ) ^ 2 := by ring
        have h5 : ∀ p : ℕ, (N : ℝ) * (1 / (p : ℝ)) = (N : ℝ) / (p : ℝ) := fun p ↦ by ring
        simp_rw [h5]; linarith
      have hsub_P : Nat.primesCongrOne q z ⊆ Nat.primesCongrOne q (N : ℝ) := fun p hp ↦ by
        rcases Nat.mem_primesCongrOne_iff.mp hp with ⟨hpr', hle', hmod'⟩
        exact Nat.mem_primesCongrOne_iff.mpr ⟨hpr', hle'.trans hz_le_N, hmod'⟩
      have hsdiff_sum : ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ Nat.primesCongrOne q (N : ℝ), (1 : ℝ) / (p : ℝ)) -
            ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) := by
        dsimp only [Pq]
        have h := sum_sdiff (f := fun (p : ℕ) ↦ (1 : ℝ) / (p : ℝ)) hsub_P
        linarith
      have hswN := hSW q hpr.pos (N : ℝ) hNee.le (by simpa [Real.rpow_one] using hq_logN)
      have hswz := hSW q hpr.pos z hz_ge_ee (by simpa [Real.rpow_one] using hq_logz)
      rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one] at hswN hswz
      have htail_le : ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, (1 : ℝ) / (p : ℝ) ≤
          (2 * Real.log L₃ + 8 * C_sw * L₃) / ((q : ℝ) - 1) := by
        rw [hsdiff_sum]
        have h1 := (abs_le.mp hswN).2
        have h2 := (abs_le.mp hswz).1
        have h3 : (L₂ - Real.log (Real.log z)) / ((q : ℝ) - 1) ≤
            2 * Real.log L₃ / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right hL2_sub_llz hq1_pos.le
        have h4 : C_sw * (1 + Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤
            4 * C_sw * L₃ / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by nlinarith only [hC_sw, hlogq]) hq1_pos.le
        have hsplit : (2 * Real.log L₃ + 8 * C_sw * L₃) / ((q : ℝ) - 1) =
            2 * Real.log L₃ / ((q : ℝ) - 1) + 2 * (4 * C_sw * L₃ / ((q : ℝ) - 1)) := by ring
        have hsub_eq : L₂ / ((q : ℝ) - 1) - Real.log (Real.log z) / ((q : ℝ) - 1) =
            (L₂ - Real.log (Real.log z)) / ((q : ℝ) - 1) := by ring
        linarith
      have hq2_le : 1 / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_left zero_le_one hq1_pos (by nlinarith only [hq2])
      have htot : 1 / (q : ℝ) ^ 2 +
            ∑ p ∈ Nat.primesCongrOne q (N : ℝ) \ Pq q, (1 : ℝ) / (p : ℝ) ≤
          (10 + 8 * C_sw) * L₃ / ((q : ℝ) - 1) := by
        have hle_num : 1 + 2 * Real.log L₃ + 8 * C_sw * L₃ ≤ (10 + 8 * C_sw) * L₃ := by linarith
        have hdiv := div_le_div_of_nonneg_right hle_num hq1_pos.le
        have heq : (1 + 2 * Real.log L₃ + 8 * C_sw * L₃) / ((q : ℝ) - 1) =
            1 / ((q : ℝ) - 1) + (2 * Real.log L₃ + 8 * C_sw * L₃) / ((q : ℝ) - 1) := by ring
        linarith
      exact hcard_le.trans (mul_le_mul_of_nonneg_left htot hN_pos.le)
    calc ∑ q ∈ Q₀, Real.log (q : ℝ) *
            (((Icc 1 N).filter (fun n ↦ (∀ p ∈ Pq q, ¬ p ∣ n) ∧ q ∣ carmichael n)).card : ℝ)
        ≤ ∑ q ∈ Q₀, Real.log (q : ℝ) * ((N : ℝ) * ((10 + 8 * C_sw) * L₃ / ((q : ℝ) - 1))) :=
          sum_le_sum fun q hq ↦
            mul_le_mul_of_nonneg_left (hcard_q q hq) (Real.log_natCast_nonneg q)
      _ = (N : ℝ) * ((10 + 8 * C_sw) * L₃) * ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) := by
          rw [mul_sum]; refine sum_congr rfl fun q _ ↦ by ring
      _ ≤ (N : ℝ) * ((10 + 8 * C_sw) * L₃) * (16 * L₃ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_Q0_log_div (by positivity)
      _ = (160 + 128 * C_sw) * (N : ℝ) * L₃ ^ 3 := by ring

private lemma carmichael_sieve_mean_approx {C_sw : ℝ} (hC_sw : 0 < C_sw)
    (hSW : ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      |(∑ p ∈ Nat.primesCongrOne d x, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) / (d.totient : ℝ)| ≤
        C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {L₂ L₃ z : ℝ} (hL2_pos : 0 < L₂) (hL3_100 : 100 ≤ L₃)
    (h4logL3_le : 4 * Real.log L₃ ≤ L₃) (hz_ge_ee : Real.exp (Real.exp 1) ≤ z)
    (hL2_sub_llz : 0 ≤ L₂ - Real.log (Real.log z) ∧
      L₂ - Real.log (Real.log z) ≤ 2 * Real.log L₃)
    {Q₀ : Finset ℕ}
    (hQ0_props : ∀ q ∈ Q₀, q.Prime ∧ (q : ℝ) ≤ Real.log z ∧ 1 + Real.log (q : ℝ) ≤ 4 * L₃)
    (hsum_Q0_log_div : ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ 16 * L₃ ^ 2) :
    |(∑ q ∈ Q₀, (∏ p ∈ Nat.primesCongrOne q z, (1 - (1 : ℝ) / (p : ℝ))) * Real.log (q : ℝ)) -
        (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ))| ≤
      (160 + 64 * C_sw) * L₃ ^ 3 := by
  have hL3_pos : 0 < L₃ := by linarith
  let Pq : ℕ → Finset ℕ := fun q ↦ Nat.primesCongrOne q z
  let Pprodq : ℕ → ℝ := fun q ↦ ∏ p ∈ Pq q, (1 - (1 : ℝ) / (p : ℝ))
  have hpt : ∀ q ∈ Q₀,
      |Pprodq q - Real.exp (-L₂ / ((q : ℝ) - 1))| ≤ (10 + 4 * C_sw) * L₃ / ((q : ℝ) - 1) := by
    intro q hq
    obtain ⟨hpr, hq_logz, hlogq⟩ := hQ0_props q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpr.two_le
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    let Aq : ℝ := ∑ p ∈ Pq q, -Real.log (1 - 1 / (p : ℝ))
    have hPprodq_eq : Pprodq q = Real.exp (-Aq) := by
      dsimp [Pprodq, Aq]
      rw [← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
        linarith
      rw [neg_neg, Real.exp_log hpos]
    have hAq_nn : 0 ≤ Aq := sum_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
        linarith
      have hp_inv_nn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog_err : 0 ≤ Aq - ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) ∧
        Aq - ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) ≤ 4 / (q : ℝ) ^ 2 := by
      rw [show Aq - ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ Pq q, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)) by
          dsimp [Aq]; rw [← sum_sub_distrib]]
      constructor
      · refine sum_nonneg fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
        have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
          linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
      · have hpt2 : ∀ p ∈ Pq q,
            -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
            linarith
          have hinv : -Real.log (1 - 1 / (p : ℝ)) = Real.log ((1 - 1 / (p : ℝ))⁻¹) := by
            rw [Real.log_inv]
          rw [hinv]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          have h2 : (1 - 1 / (p : ℝ))⁻¹ - 1 - 1 / (p : ℝ) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
            have heq : (1 - 1 / (p : ℝ))⁻¹ - 1 - 1 / (p : ℝ) =
                1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
            have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) :=
              mul_pos (by linarith) (by linarith)
            rw [heq, show 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 by ring,
              div_le_div_iff₀ hden (by positivity)]
            nlinarith only [hp2]
          linarith
        calc ∑ p ∈ Pq q, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
            ≤ 2 * ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) ^ 2 :=
              (sum_le_sum hpt2).trans_eq (mul_sum _ _ _).symm
          _ ≤ 2 * (2 / (q : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_primesCongrOne_le hpr.two_le z) zero_le_two
          _ = 4 / (q : ℝ) ^ 2 := by ring
    have hswz := hSW q hpr.pos z hz_ge_ee (by simpa [Real.rpow_one] using hq_logz)
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one] at hswz
    have hAq_sub : |Aq - L₂ / ((q : ℝ) - 1)| ≤ (10 + 4 * C_sw) * L₃ / ((q : ℝ) - 1) := by
      have hid : Aq - L₂ / ((q : ℝ) - 1) =
          (Aq - ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ)) +
          ((∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log z) / ((q : ℝ) - 1)) -
          (L₂ - Real.log (Real.log z)) / ((q : ℝ) - 1) := by ring
      rw [hid]
      have h1 : |Aq - ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ)| ≤ 4 / ((q : ℝ) - 1) := by
        rw [abs_of_nonneg hlog_err.1]
        exact hlog_err.2.trans (div_le_div_of_nonneg_left (by norm_num) hq1_pos
          (by nlinarith only [hq2]))
      have h2 : |(∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log z) / ((q : ℝ) - 1)| ≤
          4 * C_sw * L₃ / ((q : ℝ) - 1) :=
        hswz.trans (div_le_div_of_nonneg_right (by nlinarith only [hC_sw, hlogq]) hq1_pos.le)
      have h3 : |(L₂ - Real.log (Real.log z)) / ((q : ℝ) - 1)| ≤
          2 * Real.log L₃ / ((q : ℝ) - 1) := by
        rw [abs_of_nonneg (div_nonneg hL2_sub_llz.1 hq1_pos.le)]
        exact div_le_div_of_nonneg_right hL2_sub_llz.2 hq1_pos.le
      have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
        calc |a + b - c| ≤ |a + b| + |c| := abs_sub _ _
          _ ≤ |a| + |b| + |c| := by linarith [abs_add_le a b]
      have hsum_num : 4 / ((q : ℝ) - 1) + 4 * C_sw * L₃ / ((q : ℝ) - 1) +
          2 * Real.log L₃ / ((q : ℝ) - 1) ≤ (10 + 4 * C_sw) * L₃ / ((q : ℝ) - 1) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq1_pos.le
      exact (htri _ _ _).trans (by linarith)
    rw [hPprodq_eq, neg_div]
    exact (abs_exp_neg_sub_exp_neg_le hAq_nn (by positivity)).trans hAq_sub
  calc |(∑ q ∈ Q₀, Pprodq q * Real.log (q : ℝ)) -
          (∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ))|
      = |∑ q ∈ Q₀, (Pprodq q - Real.exp (-L₂ / ((q : ℝ) - 1))) * Real.log (q : ℝ)| := by
        rw [← sum_sub_distrib]; congr 1; refine sum_congr rfl fun q _ ↦ by ring
    _ ≤ ∑ q ∈ Q₀, |Pprodq q - Real.exp (-L₂ / ((q : ℝ) - 1))| * Real.log (q : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
    _ ≤ ∑ q ∈ Q₀, ((10 + 4 * C_sw) * L₃ / ((q : ℝ) - 1)) * Real.log (q : ℝ) :=
        sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right (hpt q hq) (Real.log_natCast_nonneg q)
    _ = (10 + 4 * C_sw) * L₃ * ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) := by
        rw [mul_sum]; refine sum_congr rfl fun q _ ↦ by ring
    _ ≤ (10 + 4 * C_sw) * L₃ * (16 * L₃ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_Q0_log_div (by positivity)
    _ = (160 + 64 * C_sw) * L₃ ^ 3 := by ring

private lemma carmichael_sieve_pair_cov_le {C_sw : ℝ} (hC_sw : 0 < C_sw)
    (hSW : ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      |(∑ p ∈ Nat.primesCongrOne d x, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) / (d.totient : ℝ)| ≤
        C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {N k : ℕ} {L₂ L₃ y₁ y₂ z δ : ℝ}
    (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < (N : ℝ)) (hL2_pos : 0 < L₂)
    (hL3_100 : 100 ≤ L₃) (hL3_Csw : 32 * C_sw + 1000 ≤ L₃)
    (hlogL3_pos : 0 < Real.log L₃) (h4logL3_le : 4 * Real.log L₃ ≤ L₃)
    (hL2_ge : L₃ ^ 3 ≤ L₂) (hy₁_eq : y₁ = L₂ / (4 * Real.log L₃)) (hy₁_ge : L₃ ^ 2 ≤ y₁)
    (_hy₂_pos : 0 < y₂) (hk_ge : 35 * Real.log L₃ ≤ (k : ℝ))
    (hz_ge_ee : Real.exp (Real.exp 1) ≤ z) (hz_ge1 : 1 ≤ z)
    (hloglogz_le : Real.log (Real.log z) ≤ L₂) (hy2_sq_le_logz : y₂ ^ 2 ≤ Real.log z)
    (hδ_eq : δ = (1 / 2 : ℝ) ^ (2 * k) + z ^ (2 * k + 1) / (N : ℝ))
    (hδ_le : δ ≤ 2 / L₃ ^ 40)
    {Q₀ : Finset ℕ}
    (hQ0_props : ∀ q ∈ Q₀, q.Prime ∧ (4 / 5 : ℝ) * y₁ ≤ (q : ℝ) - 1 ∧
      (q : ℝ) ≤ y₂ ∧ 1 + Real.log (q : ℝ) ≤ 4 * L₃)
    (hsum_Pq_le : ∀ q ∈ Q₀, ∑ p ∈ Nat.primesCongrOne q z, (1 : ℝ) / (p : ℝ) ≤
      5 * Real.log L₃ + 1)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ Q₀) (hq₂ : q₂ ∈ Q₀) :
    let Pq := fun q ↦ Nat.primesCongrOne q z
    let Pprodq := fun q ↦ ∏ p ∈ Pq q, (1 - (1 : ℝ) / (p : ℝ))
    let Ptil := fun q ↦ (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
    let Ptil2 := fun q₁ q₂ ↦
      (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
    Ptil2 q₁ q₂ - Ptil q₁ * Pprodq q₂ - Pprodq q₁ * Ptil q₂ + Pprodq q₁ * Pprodq q₂ ≤
      (if q₁ = q₂ then (2 : ℝ) else
        8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) + 6 / L₃ ^ 40) := by
  dsimp only
  let Pq : ℕ → Finset ℕ := fun q ↦ Nat.primesCongrOne q z
  let Pprodq : ℕ → ℝ := fun q ↦ ∏ p ∈ Pq q, (1 - (1 : ℝ) / (p : ℝ))
  let Ptil : ℕ → ℝ := fun q ↦
    (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
  let Ptil2 : ℕ → ℕ → ℝ := fun q₁ q₂ ↦
    (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
  have hL3_pos : 0 < L₃ := by linarith
  have hL3_sq_ge : 10000 ≤ L₃ ^ 2 := by nlinarith only [hL3_100]
  have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_ge, hL3_sq_ge]
  have hlogL3_ge2 : 2 ≤ Real.log L₃ := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 ≤ L₃ := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_nonneg 1]
      linarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hPprodq_bounds : ∀ q ∈ Q₀, 0 ≤ Pprodq q ∧ Pprodq q ≤ 1 := fun q _ ↦ by
    refine ⟨prod_nonneg fun p hp ↦ ?_, Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)⟩
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
      have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp_pos : (0 : ℝ) < (p : ℝ) := by
        exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.pos
      linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity]
  have hPtil_bounds : ∀ q ∈ Q₀, 0 ≤ Ptil q ∧ Ptil q ≤ 1 := fun q _ ↦ by
    dsimp [Ptil]
    refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩
    have hle : ((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q, ¬ p ∣ n)).card ≤ N :=
      (card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact_mod_cast hle
  have hPtil_err : ∀ q ∈ Q₀, |Ptil q - Pprodq q| ≤ δ := by
    intro q hq
    rw [hδ_eq]
    refine PaperLib.Nat.abs_card_Icc_no_prime_dvd_div_sub_prod_le hN1 hz_ge1 ?_ ?_
    · intro p hp
      rcases Nat.mem_primesCongrOne_iff.mp hp with ⟨hpr, hle, _⟩
      exact ⟨hpr, hle⟩
    · have hs := hsum_Pq_le q hq
      push_cast; linarith
  by_cases heq : q₁ = q₂
  · subst heq; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hP2_le : Ptil2 q₁ q₁ ≤ 1 := by
      dsimp [Ptil2]
      refine (div_le_one hN_pos).mpr ?_
      have hle : ((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q₁ ∪ Pq q₁, ¬ p ∣ n)).card ≤ N :=
        (card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact_mod_cast hle
    obtain ⟨hPprod0, hPprod1⟩ := hPprodq_bounds q₁ hq₁
    obtain ⟨hP0, _⟩ := hPtil_bounds q₁ hq₁
    nlinarith only [hP2_le, hPprod0, hPprod1, hP0]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
    obtain ⟨hpr₁, hq1₁, hle₁, _⟩ := hQ0_props q₁ hq₁
    obtain ⟨hpr₂, hq1₂, hle₂, _⟩ := hQ0_props q₂ hq₂
    have hq1₁_pos : (0 : ℝ) < (q₁ : ℝ) - 1 := by linarith
    have hq1₂_pos : (0 : ℝ) < (q₂ : ℝ) - 1 := by linarith
    let Pprod12 : ℝ := ∏ p ∈ Pq q₁ ∪ Pq q₂, (1 - (1 : ℝ) / (p : ℝ))
    have hPtil2_err : |Ptil2 q₁ q₂ - Pprod12| ≤ δ := by
      rw [hδ_eq]
      refine PaperLib.Nat.abs_card_Icc_no_prime_dvd_div_sub_prod_le hN1 hz_ge1 ?_ ?_
      · intro p hp
        rcases mem_union.mp hp with hp1 | hp2
        · exact ⟨(Nat.mem_primesCongrOne_iff.mp hp1).1, (Nat.mem_primesCongrOne_iff.mp hp1).2.1⟩
        · exact ⟨(Nat.mem_primesCongrOne_iff.mp hp2).1, (Nat.mem_primesCongrOne_iff.mp hp2).2.1⟩
      · have hsu : ∑ p ∈ Pq q₁ ∪ Pq q₂, (1 : ℝ) / (p : ℝ) ≤
            (∑ p ∈ Pq q₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Pq q₂, (1 : ℝ) / (p : ℝ) := by
          have hui := sum_union_inter (s₁ := Pq q₁) (s₂ := Pq q₂)
            (f := fun (p : ℕ) ↦ (1 : ℝ) / (p : ℝ))
          have hnn : 0 ≤ ∑ p ∈ Pq q₁ ∩ Pq q₂, (1 : ℝ) / (p : ℝ) :=
            sum_nonneg fun _ _ ↦ by positivity
          linarith
        have hs1 := hsum_Pq_le q₁ hq₁
        have hs2 := hsum_Pq_le q₂ hq₂
        push_cast; linarith
    have hdiff_Pprod : Pprod12 - Pprodq q₁ * Pprodq q₂ ≤
        8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
      let Pprodint : ℝ := ∏ p ∈ Nat.primesCongrOne (q₁ * q₂) z, (1 - (1 : ℝ) / (p : ℝ))
      have hPprodint_pos : 0 < Pprodint := prod_pos fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
        linarith
      have hprod_id : Pprod12 * Pprodint = Pprodq q₁ * Pprodq q₂ := by
        dsimp [Pprod12, Pprodint, Pprodq]
        rw [← primesCongrOne_inter_eq_mul hpr₁ hpr₂ heq z]
        exact prod_union_inter (f := fun (p : ℕ) ↦ 1 - (1 : ℝ) / (p : ℝ))
      have hPprod12_eq : Pprod12 = Pprodq q₁ * Pprodq q₂ * Pprodint⁻¹ := by
        rw [← hprod_id, mul_inv_cancel_right₀ hPprodint_pos.ne']
      have hinv_le : Pprodint⁻¹ ≤ Real.exp (2 * ∑ p ∈ Nat.primesCongrOne (q₁ * q₂) z,
          (1 : ℝ) / (p : ℝ)) := by
        dsimp [Pprodint]
        rw [← prod_inv_distrib, mul_sum, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two hp2
            linarith
          exact inv_nonneg.mpr hpos.le
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
          have h1 : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
            field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
          have h2 : 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ)) := by
            rw [show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring,
              div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          rw [h1]
          exact (by linarith : 1 + 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ)) + 1).trans
            (Real.add_one_le_exp _)
      have hsw12 := hSW (q₁ * q₂) (Nat.mul_pos hpr₁.pos hpr₂.pos) z hz_ge_ee (by
        simpa [Real.rpow_one] using
          (show ((q₁ * q₂ : ℕ) : ℝ) ≤ y₂ ^ 2 by
            push_cast; nlinarith only [hle₁, hle₂, hq1₁_pos, hq1₂_pos]).trans hy2_sq_le_logz)
      have htot12 : ((q₁ * q₂).totient : ℝ) = ((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1) := by
        have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hpr₁ hpr₂).mpr heq
        rw [Nat.totient_mul hcop, Nat.totient_prime hpr₁, Nat.totient_prime hpr₂]
        push_cast [hpr₁.one_le, hpr₂.one_le]; rfl
      rw [htot12] at hsw12
      have hlog12 : 1 + Real.log ((q₁ * q₂ : ℕ) : ℝ) ≤ 8 * L₃ := by
        have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hpr₁.pos
        have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hpr₂.pos
        rw [Nat.cast_mul, Real.log_mul hq1_pos.ne' hq2_pos.ne']
        have h1 := (hQ0_props q₁ hq₁).2.2.2
        have h2 := (hQ0_props q₂ hq₂).2.2.2
        linarith
      have hsum12_le : ∑ p ∈ Nat.primesCongrOne (q₁ * q₂) z, (1 : ℝ) / (p : ℝ) ≤
          2 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
        have h1 := (abs_le.mp hsw12).2
        have h2 : Real.log (Real.log z) +
            C_sw * (1 + Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤ 2 * L₂ := by
          have hC : C_sw * (1 + Real.log ((q₁ * q₂ : ℕ) : ℝ)) ≤ 8 * C_sw * L₃ := by
            nlinarith only [hC_sw, hlog12]
          have hC_L2 : 8 * C_sw * L₃ ≤ L₂ := by
            have : 8 * C_sw * L₃ ≤ L₃ ^ 2 := by nlinarith only [hL3_Csw, hL3_pos]
            nlinarith only [this, hL2_ge, hL3_100, hL3_sq_ge]
          linarith
        have hdiv := div_le_div_of_nonneg_right h2 (mul_pos hq1₁_pos hq1₂_pos).le
        rw [add_div] at hdiv; linarith
      set t : ℝ := 2 * ∑ p ∈ Nat.primesCongrOne (q₁ * q₂) z, (1 : ℝ) / (p : ℝ)
      have ht_nn : 0 ≤ t := by dsimp [t]; positivity
      have ht_le : t ≤ 4 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
        dsimp [t]; linarith [show 2 * (2 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1))) =
          4 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) by ring]
      have ht_half : t ≤ 1 / 2 := by
        have hden : (y₁ / 2) ^ 2 ≤ ((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1) := by
          have ha : y₁ / 2 ≤ (q₁ : ℝ) - 1 := by linarith
          have hb : y₁ / 2 ≤ (q₂ : ℝ) - 1 := by linarith
          rw [sq]; exact mul_le_mul ha hb (by positivity) hq1₁_pos.le
        have h1 : 4 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) ≤ 4 * L₂ / (y₁ / 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have h2 : 4 * L₂ / (y₁ / 2) ^ 2 = 256 * (Real.log L₃) ^ 2 / L₂ := by
          rw [hy₁_eq]; field_simp [hL2_pos.ne', hlogL3_pos.ne']; ring
        have h3 : 256 * (Real.log L₃) ^ 2 / L₂ ≤ 1 / 2 := by
          rw [div_le_iff₀ hL2_pos]
          have : 512 * (Real.log L₃) ^ 2 ≤ 32 * L₃ ^ 2 := by
            nlinarith only [h4logL3_le, hlogL3_pos]
          nlinarith only [this, hL2_ge, hL3_100, hL3_sq_ge]
        linarith
      have hinv_sub : Pprodint⁻¹ - 1 ≤ 8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
        have h1 := exp_sub_one_le_two_mul ht_nn ht_half
        have h2 : 2 * t ≤ 8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
          linarith [show 2 * (4 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1))) =
            8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) by ring]
        linarith
      have hPprod_prod_le : Pprodq q₁ * Pprodq q₂ ≤ 1 := by
        obtain ⟨h01, h11⟩ := hPprodq_bounds q₁ hq₁
        obtain ⟨h02, h12⟩ := hPprodq_bounds q₂ hq₂
        nlinarith only [h01, h11, h02, h12]
      have hinv_ge1 : 0 ≤ Pprodint⁻¹ - 1 := by
        have hPprodint_le1 : Pprodint ≤ 1 := Finset.prod_le_one₀ (fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.two_le
          have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith)
          (fun p hp ↦ by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Nat.mem_primesCongrOne_iff.mp hp).1.pos
            linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity])
        have : 1 ≤ Pprodint⁻¹ := one_le_inv₀ hPprodint_pos |>.mpr hPprodint_le1
        linarith
      rw [hPprod12_eq, show Pprodq q₁ * Pprodq q₂ * Pprodint⁻¹ - Pprodq q₁ * Pprodq q₂ =
        (Pprodq q₁ * Pprodq q₂) * (Pprodint⁻¹ - 1) by ring]
      calc (Pprodq q₁ * Pprodq q₂) * (Pprodint⁻¹ - 1)
          ≤ 1 * (Pprodint⁻¹ - 1) := mul_le_mul_of_nonneg_right hPprod_prod_le hinv_ge1
        _ = Pprodint⁻¹ - 1 := one_mul _
        _ ≤ 8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := hinv_sub
    have h1 := (abs_le.mp hPtil2_err).2
    have h2 := (abs_le.mp (hPtil_err q₁ hq₁)).1
    have h3 := (abs_le.mp (hPtil_err q₂ hq₂)).1
    obtain ⟨hPprod1_0, hPprod1_1⟩ := hPprodq_bounds q₁ hq₁
    obtain ⟨hPprod2_0, hPprod2_1⟩ := hPprodq_bounds q₂ hq₂
    have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
    have hb1 : -(Ptil q₁ - Pprodq q₁) * Pprodq q₂ ≤ δ := by
      have : -(Ptil q₁ - Pprodq q₁) ≤ δ := by linarith
      nlinarith only [this, hPprod2_0, hPprod2_1, hδ_nn]
    have hb2 : -Pprodq q₁ * (Ptil q₂ - Pprodq q₂) ≤ δ := by
      have : -(Ptil q₂ - Pprodq q₂) ≤ δ := by linarith
      nlinarith only [this, hPprod1_0, hPprod1_1, hδ_nn]
    have hid : Ptil2 q₁ q₂ - Ptil q₁ * Pprodq q₂ - Pprodq q₁ * Ptil q₂ +
        Pprodq q₁ * Pprodq q₂ =
        (Ptil2 q₁ q₂ - Pprod12) + (Pprod12 - Pprodq q₁ * Pprodq q₂) +
        (-(Ptil q₁ - Pprodq q₁) * Pprodq q₂) + (-Pprodq q₁ * (Ptil q₂ - Pprodq q₂)) := by ring
    rw [hid]
    linarith [show 3 * (2 / L₃ ^ 40) = 6 / L₃ ^ 40 by ring]

private lemma carmichael_sieve_l2_variance {C_sw : ℝ} (hC_sw : 0 < C_sw)
    (hSW : ∀ d : ℕ, 1 ≤ d → ∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → (d : ℝ) ≤ (Real.log x) ^ (1 : ℝ) →
      |(∑ p ∈ Nat.primesCongrOne d x, (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) / (d.totient : ℝ)| ≤
        C_sw * (1 + Real.log (d : ℝ)) / (d.totient : ℝ))
    {N k : ℕ} {L₂ L₃ y₁ y₂ z : ℝ}
    (hN1 : 1 ≤ N) (hN_pos : (0 : ℝ) < (N : ℝ)) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlogN_rpow : Real.log (N : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 160))
    (hL2_pos : 0 < L₂) (hL2_le_logN : L₂ ≤ Real.log (N : ℝ))
    (hL3_100 : 100 ≤ L₃) (hL3_Csw : 32 * C_sw + 1000 ≤ L₃)
    (hL3_le_L2 : L₃ ≤ L₂) (hlogL3_pos : 0 < Real.log L₃) (h4logL3_le : 4 * Real.log L₃ ≤ L₃)
    (hL2_ge : L₃ ^ 3 ≤ L₂) (hy₁_eq : y₁ = L₂ / (4 * Real.log L₃)) (hy₁_ge : L₃ ^ 2 ≤ y₁)
    (hy₂_eq : y₂ = L₂ * L₃) (hy₂_pos : 0 < y₂) (hk_ge : 35 * Real.log L₃ ≤ (k : ℝ))
    (hz_eq : z = (N : ℝ) ^ (1 / (4 * ((2 * k + 1 : ℕ) : ℝ))))
    (hz_ge_ee : Real.exp (Real.exp 1) ≤ z) (hz_ge1 : 1 ≤ z)
    (hloglogz_le : Real.log (Real.log z) ≤ L₂) (hy2_sq_le_logz : y₂ ^ 2 ≤ Real.log z)
    (hy2_le_logz : y₂ ≤ Real.log z)
    {Q₀ : Finset ℕ} (hQ₀_sub : Q₀ ⊆ Nat.primesLE ⌊y₂⌋₊)
    (hQ0_props : ∀ q ∈ Q₀, q.Prime ∧ (4 / 5 : ℝ) * y₁ ≤ (q : ℝ) - 1 ∧
      (q : ℝ) ≤ y₂ ∧ 1 + Real.log (q : ℝ) ≤ 4 * L₃)
    (hsum_Q0_log_div : ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ 16 * L₃ ^ 2) :
    let Pq := fun q ↦ Nat.primesCongrOne q z
    let Pprodq := fun q ↦ ∏ p ∈ Pq q, (1 - (1 : ℝ) / (p : ℝ))
    let Wt := fun n ↦ ∑ q ∈ Q₀, if ∀ p ∈ Pq q, ¬ p ∣ n then Real.log (q : ℝ) else 0
    let μs := ∑ q ∈ Q₀, Pprodq q * Real.log (q : ℝ)
    (∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2) ≤ 2064 * (N : ℝ) * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) := by
  dsimp only
  let Pq : ℕ → Finset ℕ := fun q ↦ Nat.primesCongrOne q z
  let Pprodq : ℕ → ℝ := fun q ↦ ∏ p ∈ Pq q, (1 - (1 : ℝ) / (p : ℝ))
  let Wt : ℕ → ℝ := fun n ↦ ∑ q ∈ Q₀, if ∀ p ∈ Pq q, ¬ p ∣ n then Real.log (q : ℝ) else 0
  let μs : ℝ := ∑ q ∈ Q₀, Pprodq q * Real.log (q : ℝ)
  let ind : ℕ → ℕ → ℝ := fun q n ↦ if ∀ p ∈ Pq q, ¬ p ∣ n then 1 else 0
  let Ptil : ℕ → ℝ := fun q ↦
    (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
  let Ptil2 : ℕ → ℕ → ℝ := fun q₁ q₂ ↦
    (((Icc 1 N).filter (fun n ↦ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n)).card : ℝ) / (N : ℝ)
  have hL3_pos : 0 < L₃ := by linarith
  have hL3_sq_ge : 10000 ≤ L₃ ^ 2 := by nlinarith only [hL3_100]
  have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_ge, hL3_sq_ge]
  have hexpand : (∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2) / (N : ℝ) =
      ∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
        (Ptil2 q₁ q₂ - Ptil q₁ * Pprodq q₂ - Pprodq q₁ * Ptil q₂ + Pprodq q₁ * Pprodq q₂) := by
    have hterm : ∀ n ∈ Icc 1 N,
        (Wt n - μs) ^ 2 = ∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀,
          Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
            (ind q₁ n * ind q₂ n - ind q₁ n * Pprodq q₂ -
              Pprodq q₁ * ind q₂ n + Pprodq q₁ * Pprodq q₂) := by
      intro n _
      have hW : Wt n - μs = ∑ q ∈ Q₀, Real.log (q : ℝ) * (ind q n - Pprodq q) := by
        dsimp [Wt, μs, ind]; rw [← sum_sub_distrib]
        refine sum_congr rfl fun q _ ↦ by split_ifs <;> ring
      rw [hW, sq, sum_mul_sum]
      refine sum_congr rfl fun q₁ _ ↦ sum_congr rfl fun q₂ _ ↦ by ring
    rw [sum_congr rfl hterm, sum_comm, sum_div]
    refine sum_congr rfl fun q₁ _ ↦ ?_
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q₂ _ ↦ ?_
    rw [← mul_sum, mul_div_assoc]
    congr 1
    have hs1 : (∑ n ∈ Icc 1 N, ind q₁ n) / (N : ℝ) = Ptil q₁ := by
      dsimp [ind, Ptil]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hs2 : (∑ n ∈ Icc 1 N, ind q₂ n) / (N : ℝ) = Ptil q₂ := by
      dsimp [ind, Ptil]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hs12 : (∑ n ∈ Icc 1 N, ind q₁ n * ind q₂ n) / (N : ℝ) = Ptil2 q₁ q₂ := by
      dsimp [ind, Ptil2]
      have hpt : ∀ n ∈ Icc 1 N,
          (if ∀ p ∈ Pq q₁, ¬ p ∣ n then (1 : ℝ) else 0) *
            (if ∀ p ∈ Pq q₂, ¬ p ∣ n then (1 : ℝ) else 0) =
          if ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n then 1 else 0 := by
        intro n _
        by_cases h1 : ∀ p ∈ Pq q₁, ¬ p ∣ n <;> by_cases h2 : ∀ p ∈ Pq q₂, ¬ p ∣ n
        · have h12 : ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n := fun p hp ↦
            (mem_union.mp hp).elim (h1 p) (h2 p)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h12 h), mul_one]
        · have h12 : ¬ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n :=
            fun h ↦ h2 fun p hp ↦ h p (mem_union_right _ hp)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h12), mul_zero]
        · have h12 : ¬ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n :=
            fun h ↦ h1 fun p hp ↦ h p (mem_union_left _ hp)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h12), zero_mul]
        · have h12 : ¬ ∀ p ∈ Pq q₁ ∪ Pq q₂, ¬ p ∣ n :=
            fun h ↦ h1 fun p hp ↦ h p (mem_union_left _ hp)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h12), zero_mul]
      rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [add_div, sub_div, sub_div, hs12, mul_div_right_comm, hs1, mul_div_assoc, hs2,
      mul_assoc (N : ℝ), mul_div_cancel_left₀ _ hN_pos.ne']
  have hsum_Pq_le : ∀ q ∈ Q₀, ∑ p ∈ Pq q, (1 : ℝ) / (p : ℝ) ≤ 5 * Real.log L₃ + 1 := by
    intro q hq
    obtain ⟨hpr, hq1_ge, hq_le, hlogq⟩ := hQ0_props q hq
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hswz := hSW q hpr.pos z hz_ge_ee
      (by simpa [Real.rpow_one] using hq_le.trans hy2_le_logz)
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one] at hswz
    have h1 : Real.log (Real.log z) / ((q : ℝ) - 1) ≤ 5 * Real.log L₃ := by
      calc Real.log (Real.log z) / ((q : ℝ) - 1)
          ≤ L₂ / ((4 / 5 : ℝ) * y₁) :=
            div_le_div₀ hL2_pos.le hloglogz_le (by positivity) hq1_ge
        _ = 5 * Real.log L₃ := by rw [hy₁_eq]; field_simp [hL2_pos.ne', hlogL3_pos.ne']
    have h2 : C_sw * (1 + Real.log (q : ℝ)) / ((q : ℝ) - 1) ≤ 1 := by
      have hq1_ge_half : y₁ / 2 ≤ (q : ℝ) - 1 := by linarith
      have hnum : C_sw * (1 + Real.log (q : ℝ)) ≤ 4 * C_sw * L₃ := by
        nlinarith only [hC_sw, hlogq]
      have hle_y1 : 4 * C_sw * L₃ ≤ y₁ / 2 := by
        have : 32 * C_sw * L₃ ≤ L₃ ^ 2 := by nlinarith only [hL3_Csw, hL3_pos]
        nlinarith only [this, hy₁_ge]
      exact (div_le_one hq1_pos).mpr (by linarith)
    linarith [(abs_le.mp hswz).2]
  let δ : ℝ := (1 / 2 : ℝ) ^ (2 * k) + z ^ (2 * k + 1) / (N : ℝ)
  have hδ_le : δ ≤ 2 / L₃ ^ 40 := by
    have h1 : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 / L₃ ^ 40 := by
      have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by
        have he3 : Real.exp 3 < 32 := by
          have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have h1 : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
            pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by norm_num)
          linarith [show (2.72 : ℝ) ^ 3 < 32 by norm_num]
        have h32 : 3 ≤ 5 * Real.log 2 := by
          have := Real.log_le_log (Real.exp_pos 3) he3.le
          rw [Real.log_exp, show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow,
            Nat.cast_ofNat] at this
          exact this
        linarith
      have h40 : 40 * Real.log L₃ ≤ ((2 * k : ℕ) : ℝ) * Real.log 2 := by
        push_cast; nlinarith only [hk_ge, hlog2, hlogL3_pos]
      have hpow : (1 / 2 : ℝ) ^ (2 * k) = Real.exp (-(((2 * k : ℕ) : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
      rw [hpow]
      calc Real.exp (-(((2 * k : ℕ) : ℝ) * Real.log 2))
          ≤ Real.exp (-(40 * Real.log L₃)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / L₃ ^ 40 := by
            rw [Real.exp_neg, show 40 * Real.log L₃ = Real.log (L₃ ^ 40) by
              rw [Real.log_pow, Nat.cast_ofNat], Real.exp_log (pow_pos hL3_pos 40), one_div]
    have h2 : z ^ (2 * k + 1) / (N : ℝ) ≤ 1 / L₃ ^ 40 := by
      have hz_pow : z ^ (2 * k + 1) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [hz_eq, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        congr 1; field_simp [(by positivity : ((2 * k + 1 : ℕ) : ℝ) ≠ 0)]
      have hdiv : z ^ (2 * k + 1) / (N : ℝ) = ((N : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
        rw [hz_pow, ← Real.rpow_neg hN_pos.le]
        calc (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ)
            = (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (((1 : ℝ) / 4) - 1) := (Real.rpow_sub hN_pos _ _).symm
          _ = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by norm_num
      rw [hdiv, inv_eq_one_div]
      refine div_le_div_of_nonneg_left zero_le_one (pow_pos hL3_pos 40) ?_
      have hL3_le_logN : L₃ ≤ Real.log (N : ℝ) := hL3_le_L2.trans hL2_le_logN
      calc L₃ ^ 40 ≤ (Real.log (N : ℝ)) ^ 40 := pow_le_pow_left₀ hL3_pos.le hL3_le_logN 40
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 160)) ^ 40 :=
            pow_le_pow_left₀ hlogN_pos.le hlogN_rpow.le 40
        _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
        _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    dsimp [δ]; linarith [show 2 / L₃ ^ 40 = 1 / L₃ ^ 40 + 1 / L₃ ^ 40 by ring]
  have hvar_div : (∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2) / (N : ℝ) ≤
      2064 * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) := by
    rw [hexpand]
    have hstep : ∀ q₁ ∈ Q₀, ∀ q₂ ∈ Q₀,
        Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
          (Ptil2 q₁ q₂ - Ptil q₁ * Pprodq q₂ - Pprodq q₁ * Ptil q₂ + Pprodq q₁ * Pprodq q₂) ≤
        (if q₁ = q₂ then 2 * (Real.log (q₁ : ℝ)) ^ 2 else 0) +
        8 * L₂ * ((Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) * (Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1))) +
        (6 / L₃ ^ 40) * (Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ)) := by
      intro q₁ hq₁ q₂ hq₂
      have hlog_nn : 0 ≤ Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) :=
        mul_nonneg (Real.log_natCast_nonneg q₁) (Real.log_natCast_nonneg q₂)
      have hcov := carmichael_sieve_pair_cov_le hC_sw hSW hN1 hN_pos hL2_pos hL3_100 hL3_Csw
        hlogL3_pos h4logL3_le hL2_ge hy₁_eq hy₁_ge hy₂_pos hk_ge hz_ge_ee hz_ge1 hloglogz_le
        hy2_sq_le_logz rfl hδ_le hQ0_props hsum_Pq_le hq₁ hq₂
      have hp := mul_le_mul_of_nonneg_left hcov hlog_nn
      by_cases heq : q₁ = q₂
      · subst heq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        obtain ⟨_, hq1₁, _, _⟩ := hQ0_props q₁ hq₁
        have hq1_pos : (0 : ℝ) < (q₁ : ℝ) - 1 := by linarith
        have hnn1 : 0 ≤ 8 * L₂ *
            ((Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) * (Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1))) := by
          have := Real.log_natCast_nonneg q₁; positivity
        have hnn2 : 0 ≤ (6 / L₃ ^ 40) * (Real.log (q₁ : ℝ) * Real.log (q₁ : ℝ)) := by
          have := Real.log_natCast_nonneg q₁; positivity
        linarith [show Real.log (q₁ : ℝ) * Real.log (q₁ : ℝ) * 2 =
          2 * (Real.log (q₁ : ℝ)) ^ 2 by ring]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)] at hp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), zero_add]
        have halg : Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
            (8 * L₂ / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) + 6 / L₃ ^ 40) =
          8 * L₂ * ((Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) *
            (Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1))) +
          (6 / L₃ ^ 40) * (Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ)) := by
          rw [div_mul_div_comm]; ring
        linarith
    have hle_sum :
        ∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀, Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
          (Ptil2 q₁ q₂ - Ptil q₁ * Pprodq q₂ - Pprodq q₁ * Ptil q₂ + Pprodq q₁ * Pprodq q₂) ≤
        (∑ q ∈ Q₀, 2 * (Real.log (q : ℝ)) ^ 2) +
        (8 * L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) ^ 2) +
        ((6 / L₃ ^ 40) * (∑ q ∈ Q₀, Real.log (q : ℝ)) ^ 2) := by
      calc _ ≤ ∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀,
            ((if q₁ = q₂ then 2 * (Real.log (q₁ : ℝ)) ^ 2 else 0) +
            8 * L₂ * ((Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) *
              (Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1))) +
            (6 / L₃ ^ 40) * (Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))) :=
          sum_le_sum fun q₁ hq₁ ↦ sum_le_sum fun q₂ hq₂ ↦ hstep q₁ hq₁ q₂ hq₂
        _ = (∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀, if q₁ = q₂ then 2 * (Real.log (q₁ : ℝ)) ^ 2 else 0) +
            (∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀, 8 * L₂ * ((Real.log (q₁ : ℝ) / ((q₁ : ℝ) - 1)) *
              (Real.log (q₂ : ℝ) / ((q₂ : ℝ) - 1)))) +
            (∑ q₁ ∈ Q₀, ∑ q₂ ∈ Q₀,
              (6 / L₃ ^ 40) * (Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))) := by
          simp_rw [sum_add_distrib]
        _ = (∑ q ∈ Q₀, 2 * (Real.log (q : ℝ)) ^ 2) +
            (8 * L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) ^ 2) +
            ((6 / L₃ ^ 40) * (∑ q ∈ Q₀, Real.log (q : ℝ)) ^ 2) := by
          congr 1
          · congr 1
            · refine sum_congr rfl fun q₁ hq₁ ↦ ?_
              rw [sum_ite_eq Q₀ q₁, ite_eq_left_iff.mpr (fun h ↦ absurd hq₁ h)]
            · rw [sq, sum_mul_sum, mul_sum]
              refine sum_congr rfl fun q₁ _ ↦ by rw [mul_sum]
          · rw [sq, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun q₁ _ ↦ by rw [mul_sum]
    have hsum_log : ∑ q ∈ Q₀, Real.log (q : ℝ) ≤ 2 * L₂ * L₃ := by
      calc ∑ q ∈ Q₀, Real.log (q : ℝ)
          ≤ ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hQ₀_sub fun p _ _ ↦ Real.log_natCast_nonneg p
        _ ≤ 2 * y₂ := sum_primesLE_log_le_two_mul hy₂_pos.le
        _ = 2 * L₂ * L₃ := by rw [hy₂_eq]; ring
    have hdiag : ∑ q ∈ Q₀, 2 * (Real.log (q : ℝ)) ^ 2 ≤ 16 * L₂ * L₃ ^ 2 := by
      have hpt : ∀ q ∈ Q₀, 2 * (Real.log (q : ℝ)) ^ 2 ≤ (8 * L₃) * Real.log (q : ℝ) := by
        intro q hq
        have hlogq := (hQ0_props q hq).2.2.2
        have hnn := Real.log_natCast_nonneg q
        nlinarith only [hlogq, hnn]
      calc ∑ q ∈ Q₀, 2 * (Real.log (q : ℝ)) ^ 2
          ≤ (8 * L₃) * ∑ q ∈ Q₀, Real.log (q : ℝ) :=
            (sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm
        _ ≤ (8 * L₃) * (2 * L₂ * L₃) := mul_le_mul_of_nonneg_left hsum_log (by positivity)
        _ = 16 * L₂ * L₃ ^ 2 := by ring
    have hoff1 : 8 * L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) ^ 2 ≤
        2048 * L₂ * L₃ ^ 4 := by
      have hnn : 0 ≤ ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) :=
        sum_nonneg fun q hq ↦ by
          have := (hQ0_props q hq).2.1
          exact div_nonneg (Real.log_natCast_nonneg q) (by linarith)
      calc 8 * L₂ * (∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)) ^ 2
          ≤ 8 * L₂ * (16 * L₃ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hsum_Q0_log_div 2) (by positivity)
        _ = 2048 * L₂ * L₃ ^ 4 := by ring
    have hoff2 : (6 / L₃ ^ 40) * (∑ q ∈ Q₀, Real.log (q : ℝ)) ^ 2 ≤
        24 * (L₂ ^ 2 / L₃ ^ 38) := by
      have hnn : 0 ≤ ∑ q ∈ Q₀, Real.log (q : ℝ) :=
        sum_nonneg fun q _ ↦ Real.log_natCast_nonneg q
      calc (6 / L₃ ^ 40) * (∑ q ∈ Q₀, Real.log (q : ℝ)) ^ 2
          ≤ (6 / L₃ ^ 40) * (2 * L₂ * L₃) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hsum_log 2) (by positivity)
        _ = 24 * (L₂ ^ 2 / L₃ ^ 38) := by
            field_simp [hL3_pos.ne']; ring
    have hdiag2 : 16 * L₂ * L₃ ^ 2 ≤ 16 * L₂ * L₃ ^ 4 := by
      have h1 : L₃ ^ 2 ≤ L₃ ^ 4 := by nlinarith only [hL3_sq_ge, sq_nonneg L₃]
      nlinarith only [h1, hL2_pos]
    have hnn_term : 0 ≤ L₂ ^ 2 / L₃ ^ 38 := by positivity
    linarith
  calc ∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2
      = ((∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2) / (N : ℝ)) * (N : ℝ) := by
          field_simp [hN_pos.ne']
    _ ≤ (2064 * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hvar_div hN_pos.le
    _ = 2064 * (N : ℝ) * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) := by ring

/-- **Windowed sifted surrogate and $L^2$-variance bound** for the Erdős–Pomerance–Schmutz
missing-divisor sum $W_0(n) = \sum_{y_1 < q \le y_2} \mathbf{1}_{q \nmid \lambda(n)} \log q$:
for all sufficiently large $N$, there exist a small-prime sifted upper surrogate $\widetilde{W}$
and deterministic expectation $\mu_s$ approximating $M_0 = \sum_{y_1 < q \le y_2}
e^{-L_2 / (q - 1)} \log q$ such that:
1. $W_0(n) \le \widetilde{W}(n)$ for all $1 \le n \le N$;
2. $\sum_{n=1}^N (\widetilde{W}(n) - W_0(n)) \le C N L_3^3$;
3. $|\mu_s - M_0| \le C L_3^3$;
4. $\sum_{n=1}^N (\widetilde{W}(n) - \mu_s)^2 \le C N (L_2 L_3^4 + L_2^2 / L_3^{38})$. -/
theorem exists_carmichael_sieve_window_bounds :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L₂ := Real.log (Real.log (N : ℝ))
      let L₃ := Real.log L₂
      let y₁ := L₂ / (4 * Real.log L₃)
      let y₂ := L₂ * L₃
      let Q₀ := (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q)
      let W₀ := fun n ↦ ∑ q ∈ Q₀, if ¬ q ∣ carmichael n then Real.log (q : ℝ) else 0
      let M₀ := ∑ q ∈ Q₀, Real.exp (-L₂ / ((q : ℝ) - 1)) * Real.log (q : ℝ)
      ∃ Wt : ℕ → ℝ, ∃ μs : ℝ,
        (∀ n ∈ Icc 1 N, W₀ n ≤ Wt n) ∧
        (∑ n ∈ Icc 1 N, (Wt n - W₀ n)) ≤ C * (N : ℝ) * L₃ ^ 3 ∧
        |μs - M₀| ≤ C * L₃ ^ 3 ∧
        (∑ n ∈ Icc 1 N, (Wt n - μs) ^ 2) ≤ C * (N : ℝ) * (L₂ * L₃ ^ 4 + L₂ ^ 2 / L₃ ^ 38) := by
  obtain ⟨C_sw, hC_sw, hSW⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 one_pos
  have hL2_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hL3_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL2_top
  have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 160)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.exp (Real.exp 1) < (N : ℝ) ∧
      max 100 (32 * C_sw + 1000) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 160) := by
    have hL2_pow : ∀ᶠ N : ℕ in atTop,
        (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards
        [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1,
         ho.tendsto_div_nhds_zero.eventually_lt_const one_pos] with N hlog1 hlt
      dsimp only [Function.comp_def] at hlog1
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      have h1 : Real.log (Real.log (N : ℝ)) < (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
        simpa [Function.comp_def, div_lt_one (Real.rpow_pos_of_pos hlog_pos _)] using hlt
      have h2 := pow_le_pow_left₀ (Real.log_nonneg hlog1.le) h1.le 4
      calc (Real.log (Real.log (N : ℝ))) ^ 4
          ≤ ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4 := h2
        _ = Real.log (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (Real.exp (Real.exp 1)),
      hL3_top.eventually_ge_atTop (max 100 (32 * C_sw + 1000)), hL2_pow,
      hlog_o.tendsto_div_nhds_zero.eventually_lt_const one_pos] with N h1 h2 h3 h4
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) h1
    refine ⟨h1, h2, h3, ?_⟩
    simpa [Function.comp_def, div_lt_one (Real.rpow_pos_of_pos hN_pos _)] using h4
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let C : ℝ := max (3000 + 200 * C_sw) 1
  refine ⟨C, by dsimp [C]; positivity, N₀, fun N hN ↦ ?_⟩
  dsimp only
  set L₂ : ℝ := Real.log (Real.log (N : ℝ))
  set L₃ : ℝ := Real.log L₂
  set y₁ : ℝ := L₂ / (4 * Real.log L₃)
  set y₂ : ℝ := L₂ * L₃
  let Q₀ := (Nat.primesLE ⌊y₂⌋₊).filter (fun q ↦ ⌊y₁⌋₊ < q)
  obtain ⟨hNee, hL3_max, hL2_4_le, hlogN_rpow⟩ := hN₀ N hN
  have hL3_100 : 100 ≤ L₃ := (le_max_left _ _).trans hL3_max
  have hL3_Csw : 32 * C_sw + 1000 ≤ L₃ := (le_max_right _ _).trans hL3_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hNee
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) :=
      lt_of_le_of_lt (by linarith [Real.add_one_le_exp (Real.exp 1), Real.exp_pos 1]) hNee
    exact_mod_cast this.le
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have he1 : Real.exp 1 < Real.exp (Real.exp 1) :=
      Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)])
    have : 1 < Real.log (N : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (he1.trans hNee)
    linarith
  have hL2_pos : 0 < L₂ := by
    have : 1 < Real.log (N : ℝ) := by
      have he1 : Real.exp 1 < Real.exp (Real.exp 1) :=
        Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero' ℝ)])
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (he1.trans hNee)
    exact Real.log_pos this
  have hL3_pos : 0 < L₃ := by linarith
  have hlogL3_ge4 : 4 ≤ Real.log L₃ := by
    have he4 : Real.exp 4 ≤ 100 := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg 1) h1 4
        _ ≤ 100 := by norm_num
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans hL3_100)
  have hlogL3_pos : 0 < Real.log L₃ := by linarith
  have h4logL3_le : 4 * Real.log L₃ ≤ L₃ := by
    have hsq := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL3_pos)
    rw [Real.log_sqrt hL3_pos.le] at hsq
    have hsq10 : 10 ≤ Real.sqrt L₃ := by
      rw [Real.le_sqrt (by norm_num) hL3_pos.le]; norm_num; linarith
    have h8sq : 8 * Real.sqrt L₃ ≤ L₃ := by
      have := Real.mul_self_sqrt hL3_pos.le; nlinarith only [this, hsq10]
    linarith
  have hL2_ge : L₃ ^ 3 ≤ L₂ := by
    have h4 := Real.pow_div_factorial_le_exp L₃ hL3_pos.le 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hfac, Real.exp_log hL2_pos] at h4
    have h3 : 0 ≤ L₃ ^ 3 := by positivity
    nlinarith only [h4, hL3_100, h3]
  have hL3_sq_ge : 10000 ≤ L₃ ^ 2 := by nlinarith only [hL3_100]
  have hL2_ge_1000 : 1000 ≤ L₂ := by nlinarith only [hL2_ge, hL3_sq_ge, hL3_100]
  have hy₁_ge : L₃ ^ 2 ≤ y₁ := by
    dsimp [y₁]; rw [le_div_iff₀ (by positivity)]
    calc L₃ ^ 2 * (4 * Real.log L₃) ≤ L₃ ^ 2 * L₃ :=
          mul_le_mul_of_nonneg_left h4logL3_le (by positivity)
      _ = L₃ ^ 3 := by ring
      _ ≤ L₂ := hL2_ge
  have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_ge, hL3_100]
  have hy₂_pos : 0 < y₂ := by dsimp [y₂]; positivity
  let k : ℕ := ⌊35 * Real.log L₃⌋₊ + 1
  have hk_ge : 35 * Real.log L₃ ≤ (k : ℝ) := by
    dsimp [k]; push_cast; linarith [Nat.lt_floor_add_one (35 * Real.log L₃)]
  have hk_le : (k : ℝ) ≤ 36 * Real.log L₃ := by
    dsimp [k]; push_cast
    have := Nat.floor_le (show 0 ≤ 35 * Real.log L₃ by positivity)
    linarith
  have h2k1_le : ((2 * k + 1 : ℕ) : ℝ) ≤ 73 * Real.log L₃ := by push_cast; linarith
  have h4_2k1_pos : (0 : ℝ) < 4 * ((2 * k + 1 : ℕ) : ℝ) := by positivity
  let z : ℝ := (N : ℝ) ^ (1 / (4 * ((2 * k + 1 : ℕ) : ℝ)))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hN_pos _
  have hlogz_eq : Real.log z = Real.log (N : ℝ) / (4 * ((2 * k + 1 : ℕ) : ℝ)) := by
    dsimp [z]; rw [Real.log_rpow hN_pos]; ring
  have h4_2k1_le_L2 : 4 * ((2 * k + 1 : ℕ) : ℝ) ≤ L₂ := by
    have h1 : 4 * ((2 * k + 1 : ℕ) : ℝ) ≤ 292 * Real.log L₃ := by linarith
    have h2 : 292 * Real.log L₃ ≤ 73 * L₃ := by linarith
    have h3 : 73 * L₃ ≤ L₃ ^ 3 := by nlinarith only [hL3_sq_ge, hL3_100]
    linarith
  have hlogz_ge : L₂ ^ 3 ≤ Real.log z := by
    rw [hlogz_eq, le_div_iff₀ h4_2k1_pos]
    calc L₂ ^ 3 * (4 * ((2 * k + 1 : ℕ) : ℝ)) ≤ L₂ ^ 3 * L₂ :=
          mul_le_mul_of_nonneg_left h4_2k1_le_L2 (by positivity)
      _ = L₂ ^ 4 := by ring
      _ ≤ Real.log (N : ℝ) := hL2_4_le
  have hz_ge_ee : Real.exp (Real.exp 1) ≤ z := by
    have hlog_ee : Real.exp 1 ≤ Real.log z := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hL2_sq : 1000 ≤ L₂ ^ 2 := by nlinarith only [hL2_ge_1000]
      nlinarith only [h1, hlogz_ge, hL2_ge_1000, hL2_sq]
    simpa [Real.exp_log hz_pos] using Real.exp_le_exp.mpr hlog_ee
  have hz_ge1 : 1 ≤ z :=
    le_trans (by linarith [Real.add_one_le_exp (Real.exp 1), Real.exp_pos 1]) hz_ge_ee
  have hz_le_N : z ≤ (N : ℝ) := by
    have hlog_le : Real.log z ≤ Real.log (N : ℝ) := by
      rw [hlogz_eq]
      exact div_le_self hlogN_pos.le (by
        have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by norm_cast; omega
        linarith)
    simpa [Real.exp_log hz_pos, Real.exp_log hN_pos] using Real.exp_le_exp.mpr hlog_le
  have hloglogz_eq : Real.log (Real.log z) = L₂ - Real.log (4 * ((2 * k + 1 : ℕ) : ℝ)) := by
    rw [hlogz_eq, Real.log_div hlogN_pos.ne' h4_2k1_pos.ne']
  have hloglogz_le : Real.log (Real.log z) ≤ L₂ := by
    rw [hloglogz_eq]
    have hge1 : 1 ≤ 4 * ((2 * k + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by norm_cast; omega
      linarith
    linarith [Real.log_nonneg hge1]
  have hL2_sub_llz : 0 ≤ L₂ - Real.log (Real.log z) ∧
      L₂ - Real.log (Real.log z) ≤ 2 * Real.log L₃ := by
    rw [hloglogz_eq]
    have hge1 : 1 ≤ 4 * ((2 * k + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by norm_cast; omega
      linarith
    refine ⟨by linarith [Real.log_nonneg hge1], ?_⟩
    have hle : 4 * ((2 * k + 1 : ℕ) : ℝ) ≤ L₃ ^ 2 := by
      nlinarith only [h2k1_le, h4logL3_le, hL3_100]
    have hlog_le : Real.log (4 * ((2 * k + 1 : ℕ) : ℝ)) ≤ 2 * Real.log L₃ := by
      calc Real.log (4 * ((2 * k + 1 : ℕ) : ℝ)) ≤ Real.log (L₃ ^ 2) :=
            Real.log_le_log h4_2k1_pos hle
        _ = 2 * Real.log L₃ := by rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hy2_sq_le_logz : y₂ ^ 2 ≤ Real.log z := by
    dsimp [y₂]
    have h1 : L₃ ^ 2 ≤ L₂ := by nlinarith only [hL2_ge, hL3_100, hL3_sq_ge]
    have h2 : (L₂ * L₃) ^ 2 = L₂ ^ 2 * L₃ ^ 2 := by ring
    nlinarith only [h1, h2, hlogz_ge, hL2_pos]
  have hy2_le_logz : y₂ ≤ Real.log z := by
    have h1 : 1 ≤ y₂ := by dsimp [y₂]; nlinarith only [hL2_ge_1000, hL3_100]
    nlinarith only [h1, hy2_sq_le_logz]
  have hy2_le_logN : y₂ ≤ Real.log (N : ℝ) :=
    hy2_le_logz.trans (by
      rw [hlogz_eq]; exact div_le_self hlogN_pos.le (by
        have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by norm_cast; omega
        linarith))
  have hQ0_props : ∀ q ∈ Q₀, q.Prime ∧ (4 / 5 : ℝ) * y₁ ≤ (q : ℝ) - 1 ∧
      (q : ℝ) ≤ y₂ ∧ 1 + Real.log (q : ℝ) ≤ 4 * L₃ := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqY, hqgt⟩
    have hpr := (Nat.mem_primesLE.mp hqY).2
    have hq_le : (q : ℝ) ≤ y₂ :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp hqY).1).trans (Nat.floor_le hy₂_pos.le)
    have hq_gt_y1 : y₁ < (q : ℝ) := by
      have h1 : ⌊y₁⌋₊ + 1 ≤ q := hqgt
      have h2 : y₁ < (⌊y₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y₁
      have h3 : (⌊y₁⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
      linarith
    have hq1_ge : (4 / 5 : ℝ) * y₁ ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (1 / 5 : ℝ) * y₁ := by nlinarith only [hy₁_ge, hL3_100]
      linarith
    have hlogq : 1 + Real.log (q : ℝ) ≤ 4 * L₃ := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.pos
      have hle1 : Real.log (q : ℝ) ≤ Real.log y₂ := Real.log_le_log hq_pos hq_le
      have hlogy2 : Real.log y₂ = L₃ + Real.log L₃ := by
        dsimp [y₂]; rw [Real.log_mul hL2_pos.ne' hL3_pos.ne']
      linarith
    exact ⟨hpr, hq1_ge, hq_le, hlogq⟩
  have hsum_Q0_log_div : ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ 16 * L₃ ^ 2 := by
    have hpt : ∀ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1) ≤ (2 / y₁) * Real.log (q : ℝ) := by
      intro q hq
      obtain ⟨_, hq1_ge, _, _⟩ := hQ0_props q hq
      have hq1_ge_half : y₁ / 2 ≤ (q : ℝ) - 1 := by linarith
      calc Real.log (q : ℝ) / ((q : ℝ) - 1)
          ≤ Real.log (q : ℝ) / (y₁ / 2) :=
            div_le_div_of_nonneg_left (Real.log_natCast_nonneg q) (by positivity) hq1_ge_half
        _ = (2 / y₁) * Real.log (q : ℝ) := by ring
    calc ∑ q ∈ Q₀, Real.log (q : ℝ) / ((q : ℝ) - 1)
        ≤ (2 / y₁) * ∑ q ∈ Q₀, Real.log (q : ℝ) :=
          (sum_le_sum hpt).trans_eq (mul_sum _ _ _).symm
      _ ≤ (2 / y₁) * ∑ q ∈ Nat.primesLE ⌊y₂⌋₊, Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun p _ _ ↦ Real.log_natCast_nonneg p) (by positivity)
      _ ≤ (2 / y₁) * (2 * y₂) :=
          mul_le_mul_of_nonneg_left (sum_primesLE_log_le_two_mul hy₂_pos.le) (by positivity)
      _ = 16 * L₃ * Real.log L₃ := by
          dsimp [y₁, y₂]; field_simp [hL2_pos.ne', hlogL3_pos.ne']; ring
      _ ≤ 16 * L₃ ^ 2 := by nlinarith only [h4logL3_le, hL3_pos]
  let Wt : ℕ → ℝ := fun n ↦
    ∑ q ∈ Q₀, if ∀ p ∈ Nat.primesCongrOne q z, ¬ p ∣ n then Real.log (q : ℝ) else 0
  let μs : ℝ := ∑ q ∈ Q₀,
    (∏ p ∈ Nat.primesCongrOne q z, (1 - (1 : ℝ) / (p : ℝ))) * Real.log (q : ℝ)
  have h12 := carmichael_sieve_surrogate_l1 hC_sw hSW hNee hN_pos hL3_100 h4logL3_le hz_ge_ee
    hz_le_N hL2_sub_llz.2 (fun q hq ↦ let ⟨h1, _, h3, h4⟩ := hQ0_props q hq;
      ⟨h1, h3.trans hy2_le_logz, h3.trans hy2_le_logN, h4⟩) hsum_Q0_log_div
  have h3 := carmichael_sieve_mean_approx hC_sw hSW hL2_pos hL3_100 h4logL3_le hz_ge_ee
    hL2_sub_llz (fun q hq ↦ let ⟨h1, _, h3, h4⟩ := hQ0_props q hq;
      ⟨h1, h3.trans hy2_le_logz, h4⟩) hsum_Q0_log_div
  have h4 := carmichael_sieve_l2_variance hC_sw hSW hN1 hN_pos hlogN_pos hlogN_rpow hL2_pos
    (Real.log_le_self hlogN_pos.le) hL3_100 hL3_Csw (Real.log_le_self hL2_pos.le) hlogL3_pos
    h4logL3_le hL2_ge rfl hy₁_ge rfl hy₂_pos hk_ge rfl hz_ge_ee hz_ge1 hloglogz_le
    hy2_sq_le_logz hy2_le_logz (filter_subset _ _) hQ0_props hsum_Q0_log_div
  have hC1 : 160 + 128 * C_sw ≤ C := by dsimp [C]; linarith [le_max_left (3000 + 200 * C_sw) 1]
  have hC2 : 160 + 64 * C_sw ≤ C := by dsimp [C]; linarith [le_max_left (3000 + 200 * C_sw) 1]
  have hC3 : 2064 ≤ C := by dsimp [C]; linarith [le_max_left (3000 + 200 * C_sw) 1]
  refine ⟨Wt, μs, h12.1, ?_, ?_, ?_⟩
  · exact h12.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1 hN_pos.le) (by positivity))
  · exact h3.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · exact h4.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC3 hN_pos.le) (by positivity))

end PaperLib.ArithmeticFunction
