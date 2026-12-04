module

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Log-Sine, Log-Sine-Cosine, and Log-Sinh Integrals

This module defines the generalized log-sine integrals $\mathrm{Ls}_n^{(k)}(\sigma)$, basic
log-sine integrals $\mathrm{Ls}_n(\sigma)$, log-sine-cosine integrals $\mathrm{Lsc}_{j,k}(\sigma)$,
and log-sinh integrals $\mathrm{Lsh}_n^{(k)}(\sigma)$, proves global interval integrability of
their integrands and power singularities $|2 \sin(\theta / 2)|^\alpha$ ($\alpha > -1$), and
establishes reflection, quasiperiodicity, multiples-of-$2\pi$ harmonic reductions, and argument
reduction to $[0, \pi]$.

## Main declarations

* `Real.logSine`, `Real.logSine_def`, `Real.logSine_zero`, `Real.logSine_neg`,
  `Real.logSine_succ_self`, `Real.logSine_self_sub_one`: generalized log-sine integrals
  $\mathrm{Ls}_n^{(k)}(\sigma)$.
* `Real.logSineBasic`, `Real.logSineBasic_def`, `Real.logSineBasic_zero`,
  `Real.logSineBasic_neg`, `Real.logSineBasic_one`: basic log-sine integrals
  $\mathrm{Ls}_n(\sigma) = \mathrm{Ls}_n^{(0)}(\sigma)$.
* `Real.logSineCosine`, `Real.logSineCosine_def`, `Real.logSineCosine_zero`,
  `Real.logSineCosine_neg`, `Real.logSineCosine_one_right`, `Real.logSineCosine_one_one`,
  `Real.logSineCosine_comm_pi`: log-sine-cosine integrals $\mathrm{Lsc}_{j,k}(\sigma)$.
* `Real.logSinh`, `Real.logSinh_def`, `Real.logSinh_zero`, `Real.logSinh_neg`,
  `Real.logSinh_succ_self`, `Real.logSinh_self_sub_one`: log-sinh integrals
  $\mathrm{Lsh}_n^{(k)}(\sigma)$.
* `Real.intervalIntegrable_abs_two_mul_sin_half_rpow`,
  `Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow`,
  `Real.intervalIntegrable_log_sin_mul_log_cos`,
  `Real.intervalIntegrable_pow_mul_log_abs_two_mul_sinh_half_pow`: interval integrability on
  every bounded interval $[a, b]$.
* `Real.logSine_quasiperiodic`, `Real.logSine_zero_two_pi`, `Real.logSine_zero_two_pi_mul`,
  `Real.logSine_one_two_pi_mul`, `Real.logSine_one_two_pi`,
  `Real.two_mul_logSine_two_pi_mul_of_odd`, `Real.logSine_two_pi_mul_nat`: quasiperiodic
  relations and reductions at integer multiples of $2\pi$.
* `Real.exists_two_pi_mul_add_mul_Icc`, `Real.exists_two_pi_mul_nat_add_mul_Icc`,
  `Real.logSine_two_pi_mul_add`, `Real.logSine_two_pi_mul_sub`,
  `Real.logSine_two_pi_mul_add_sign`: argument reduction to $[0, \pi]$.
-/

@[expose] public section

open MeasureTheory Set
open scoped Nat

namespace Real

/-! ### Definitions -/

/-- The generalized log-sine integral
$\mathrm{Ls}_n^{(k)}(\sigma) = -\int_0^\sigma \theta^k \log^{n-1-k} |2 \sin(\theta / 2)|\,d\theta$.
-/
noncomputable def logSine (n k : ℕ) (σ : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sin (θ / 2)|) ^ (n - 1 - k)

/-- Definitional unfolding of `Real.logSine`. -/
theorem logSine_def (n k : ℕ) (σ : ℝ) :
    logSine n k σ = -∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sin (θ / 2)|) ^ (n - 1 - k) :=
  rfl

/-- The basic log-sine integral $\mathrm{Ls}_n(\sigma) = \mathrm{Ls}_n^{(0)}(\sigma)$. -/
noncomputable def logSineBasic (n : ℕ) (σ : ℝ) : ℝ :=
  logSine n 0 σ

/-- Definitional unfolding of `Real.logSineBasic`. -/
theorem logSineBasic_def (n : ℕ) (σ : ℝ) : logSineBasic n σ = logSine n 0 σ :=
  rfl

/-- The log-sine-cosine integral
$\mathrm{Lsc}_{j,k}(\sigma) = -\int_0^\sigma \log^{j-1} |2 \sin(\theta / 2)|
  \log^{k-1} |2 \cos(\theta / 2)|\,d\theta$. -/
noncomputable def logSineCosine (j k : ℕ) (σ : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..σ, (log |2 * sin (θ / 2)|) ^ (j - 1) * (log |2 * cos (θ / 2)|) ^ (k - 1)

/-- Definitional unfolding of `Real.logSineCosine`. -/
theorem logSineCosine_def (j k : ℕ) (σ : ℝ) :
    logSineCosine j k σ =
      -∫ θ in (0 : ℝ)..σ,
        (log |2 * sin (θ / 2)|) ^ (j - 1) * (log |2 * cos (θ / 2)|) ^ (k - 1) :=
  rfl

/-- The generalized log-sinh integral
$\mathrm{Lsh}_n^{(k)}(\sigma) = -\int_0^\sigma \theta^k
  \log^{n-1-k} |2 \sinh(\theta / 2)|\,d\theta$. -/
noncomputable def logSinh (n k : ℕ) (σ : ℝ) : ℝ :=
  -∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sinh (θ / 2)|) ^ (n - 1 - k)

/-- Definitional unfolding of `Real.logSinh`. -/
theorem logSinh_def (n k : ℕ) (σ : ℝ) :
    logSinh n k σ = -∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sinh (θ / 2)|) ^ (n - 1 - k) :=
  rfl

/-! ### Elementary identities -/

/-- For all $n, k \in \mathbb{N}$, $\mathrm{Ls}_n^{(k)}(0) = 0$. -/
@[simp, grind =]
theorem logSine_zero (n k : ℕ) : logSine n k 0 = 0 := by
  simp [logSine_def]

/-- Reflection symmetry
$\mathrm{Ls}_n^{(k)}(-\sigma) = (-1)^{k + 1} \mathrm{Ls}_n^{(k)}(\sigma)$. -/
theorem logSine_neg (n k : ℕ) (σ : ℝ) :
    logSine n k (-σ) = (-1 : ℝ) ^ (k + 1) * logSine n k σ := by
  rw [logSine_def, logSine_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ)
    (fun θ ↦ θ ^ k * (log |2 * sin (θ / 2)|) ^ (n - 1 - k))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-σ)] at hcomp
  have heq : ∫ θ in (0 : ℝ)..σ, (-θ) ^ k * (log |2 * sin ((-θ) / 2)|) ^ (n - 1 - k) =
      (-1 : ℝ) ^ k * ∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sin (θ / 2)|) ^ (n - 1 - k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_div, sin_neg, mul_neg, abs_neg, neg_pow]; ring
  rw [heq] at hcomp
  rw [← hcomp, pow_succ]; ring

/-- Diagonal evaluation $\mathrm{Ls}_{k+1}^{(k)}(\sigma) = -\sigma^{k+1} / (k + 1)$. -/
@[simp, grind =]
theorem logSine_succ_self (k : ℕ) (σ : ℝ) :
    logSine (k + 1) k σ = -σ ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [logSine_def, Nat.add_sub_cancel, Nat.sub_self]
  simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

/-- For $n \ge 1$, $\mathrm{Ls}_n^{(n-1)}(\sigma) = -\sigma^n / n$. -/
theorem logSine_self_sub_one {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    logSine n (n - 1) σ = -σ ^ n / (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.cast_add, Nat.cast_one]

/-- For all $n \in \mathbb{N}$, $\mathrm{Ls}_n(0) = 0$. -/
@[simp, grind =]
theorem logSineBasic_zero (n : ℕ) : logSineBasic n 0 = 0 := by
  simp [logSineBasic_def]

/-- Oddness of basic log-sine integrals: $\mathrm{Ls}_n(-\sigma) = -\mathrm{Ls}_n(\sigma)$. -/
theorem logSineBasic_neg (n : ℕ) (σ : ℝ) : logSineBasic n (-σ) = -logSineBasic n σ := by
  simp [logSineBasic_def, logSine_neg]

/-- Evaluation $\mathrm{Ls}_1(\sigma) = -\sigma$. -/
@[simp, grind =]
theorem logSineBasic_one (σ : ℝ) : logSineBasic 1 σ = -σ := by
  simp [logSineBasic_def]

/-- For all $j, k \in \mathbb{N}$, $\mathrm{Lsc}_{j,k}(0) = 0$. -/
@[simp, grind =]
theorem logSineCosine_zero (j k : ℕ) : logSineCosine j k 0 = 0 := by
  simp [logSineCosine_def]

/-- Oddness of log-sine-cosine integrals:
$\mathrm{Lsc}_{j,k}(-\sigma) = -\mathrm{Lsc}_{j,k}(\sigma)$. -/
theorem logSineCosine_neg (j k : ℕ) (σ : ℝ) :
    logSineCosine j k (-σ) = -logSineCosine j k σ := by
  rw [logSineCosine_def, logSineCosine_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ)
    (fun θ ↦ (log |2 * sin (θ / 2)|) ^ (j - 1) * (log |2 * cos (θ / 2)|) ^ (k - 1))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-σ)] at hcomp
  have heq : ∫ θ in (0 : ℝ)..σ,
      (log |2 * sin ((-θ) / 2)|) ^ (j - 1) * (log |2 * cos ((-θ) / 2)|) ^ (k - 1) =
      ∫ θ in (0 : ℝ)..σ,
        (log |2 * sin (θ / 2)|) ^ (j - 1) * (log |2 * cos (θ / 2)|) ^ (k - 1) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [neg_div, sin_neg, cos_neg, mul_neg, abs_neg]
  rw [heq] at hcomp
  rw [← hcomp]; ring

/-- For $k = 1$, $\mathrm{Lsc}_{j,1}(\sigma) = \mathrm{Ls}_j(\sigma)$. -/
@[simp, grind =]
theorem logSineCosine_one_right (j : ℕ) (σ : ℝ) :
    logSineCosine j 1 σ = logSineBasic j σ := by
  simp [logSineCosine_def, logSineBasic_def, logSine_def]

/-- Evaluation $\mathrm{Lsc}_{1,1}(\sigma) = -\sigma$. -/
theorem logSineCosine_one_one (σ : ℝ) : logSineCosine 1 1 σ = -σ := by
  rw [logSineCosine_one_right, logSineBasic_one]

/-- Symmetry at $\pi$: $\mathrm{Lsc}_{j,k}(\pi) = \mathrm{Lsc}_{k,j}(\pi)$. -/
theorem logSineCosine_comm_pi (j k : ℕ) :
    logSineCosine j k π = logSineCosine k j π := by
  rw [logSineCosine_def, logSineCosine_def]
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ (log |2 * sin (θ / 2)|) ^ (j - 1) * (log |2 * cos (θ / 2)|) ^ (k - 1)) π
    (a := (0 : ℝ)) (b := π)
  rw [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sub_div, sin_pi_div_two_sub, cos_pi_div_two_sub, mul_comm]

/-- For all $n, k \in \mathbb{N}$, $\mathrm{Lsh}_n^{(k)}(0) = 0$. -/
@[simp, grind =]
theorem logSinh_zero (n k : ℕ) : logSinh n k 0 = 0 := by
  simp [logSinh_def]

/-- Reflection symmetry
$\mathrm{Lsh}_n^{(k)}(-\sigma) = (-1)^{k + 1} \mathrm{Lsh}_n^{(k)}(\sigma)$. -/
theorem logSinh_neg (n k : ℕ) (σ : ℝ) :
    logSinh n k (-σ) = (-1 : ℝ) ^ (k + 1) * logSinh n k σ := by
  rw [logSinh_def, logSinh_def]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ)
    (fun θ ↦ θ ^ k * (log |2 * sinh (θ / 2)|) ^ (n - 1 - k))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-σ)] at hcomp
  have heq : ∫ θ in (0 : ℝ)..σ, (-θ) ^ k * (log |2 * sinh ((-θ) / 2)|) ^ (n - 1 - k) =
      (-1 : ℝ) ^ k * ∫ θ in (0 : ℝ)..σ, θ ^ k * (log |2 * sinh (θ / 2)|) ^ (n - 1 - k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_div, sinh_neg, mul_neg, abs_neg, neg_pow]; ring
  rw [heq] at hcomp
  rw [← hcomp, pow_succ]; ring

/-- Diagonal evaluation $\mathrm{Lsh}_{k+1}^{(k)}(\sigma) = -\sigma^{k+1} / (k + 1)$. -/
@[simp, grind =]
theorem logSinh_succ_self (k : ℕ) (σ : ℝ) :
    logSinh (k + 1) k σ = -σ ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [logSinh_def, Nat.add_sub_cancel, Nat.sub_self]
  simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

/-- For $n \ge 1$, $\mathrm{Lsh}_n^{(n-1)}(\sigma) = -\sigma^n / n$. -/
theorem logSinh_self_sub_one {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    logSinh n (n - 1) σ = -σ ^ n / (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.cast_add, Nat.cast_one]

/-! ### Interval integrability -/

private lemma abs_two_mul_sin_half_periodic (m : ℤ) (θ : ℝ) :
    |2 * sin ((2 * m * π + θ) / 2)| = |2 * sin (θ / 2)| := by
  rw [show (2 * (m : ℝ) * π + θ) / 2 = θ / 2 + m * π by ring, sin_add_int_mul_pi,
    abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, ← abs_mul]

private lemma abs_two_mul_sin_half_sub_two_pi_mul (m : ℤ) (θ : ℝ) :
    |2 * sin ((2 * m * π - θ) / 2)| = |2 * sin (θ / 2)| := by
  rw [sub_eq_add_neg, abs_two_mul_sin_half_periodic, neg_div, sin_neg, mul_neg, abs_neg]

private lemma neg_log_pow_le_rpow_neg_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (m : ℕ) :
    (-log t) ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
  have hlog : 0 ≤ -log t := neg_nonneg.mpr (log_nonpos ht0.le ht1)
  have hu : 0 ≤ (-log t) / 2 := by positivity
  have hexp : ((-log t) / 2) ^ m / (m.factorial : ℝ) ≤ exp ((-log t) / 2) := by
    have hsum := sum_le_exp_of_nonneg hu (m + 1)
    exact (Finset.single_le_sum (fun j _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
  have hrpow : exp ((-log t) / 2) = t ^ (-(1 / 2 : ℝ)) := by
    rw [rpow_def_of_pos ht0]; congr 1; ring
  rw [hrpow, div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
  linarith

private lemma abs_log_le_of_bounds {c M y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcy : c ≤ y)
    (hyM : y ≤ M) (hM : 1 ≤ M) : |log y| ≤ log M + (-log c) := by
  have hy : 0 < y := hc.trans_le hcy
  have hlogM : 0 ≤ log M := log_nonneg hM
  have hnegc : 0 ≤ -log c := neg_nonneg.mpr (log_nonpos hc.le hc1)
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [abs_of_nonneg (log_nonneg hy1)]
    linarith [log_le_log hy hyM]
  · rw [abs_of_nonpos (log_nonpos hy.le hy1.le)]
    linarith [log_le_log hc hcy]

private lemma add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (by positivity) h1 m
  have h3 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha m]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb m]
  calc
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (max a b) ^ m := by rwa [mul_pow] at h2
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by gcongr

private lemma intervalIntegrable_periodic_of_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x, f (x + T) = f x) (hint : IntervalIntegrable f volume 0 T) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have hshift : ∀ k : ℤ, IntervalIntegrable f volume (k * T) ((k + 1) * T) := fun k ↦ by
    have hcomp := hint.comp_sub_right (k * T)
    rw [zero_add, add_comm] at hcomp
    have hsub : (fun x ↦ f (x - k * T)) = f := by
      funext x
      have hiter : ∀ n : ℕ, ∀ y : ℝ, f (y + n * T) = f y := fun n ↦ by
        induction n with
        | zero => intro y; simp
        | succ n ih => intro y; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
      have hint_per : ∀ m : ℤ, ∀ y : ℝ, f (y + m * T) = f y := fun m y ↦ by
        cases m with
        | ofNat n => simpa using hiter n y
        | negSucc n =>
          have h1 := hiter (n + 1) (y + Int.negSucc n * T)
          rw [show y + (Int.negSucc n : ℝ) * T + ((n + 1 : ℕ) : ℝ) * T = y by
            simp only [Int.cast_negSucc]; push_cast; ring] at h1
          exact h1.symm
      simpa [sub_eq_add_neg, neg_mul] using hint_per (-k) x
    rw [hsub] at hcomp
    simpa [add_mul, one_mul, add_comm] using hcomp
  have hchain : ∀ (k : ℤ) (n : ℕ), IntervalIntegrable f volume (k * T) ((k + n) * T) := fun k n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hshift (k + n)
      rw [show ((k + (n : ℤ) : ℤ) : ℝ) * T = (k + n) * T by push_cast; ring,
        show (((k + (n : ℤ) : ℤ) : ℝ) + 1) * T = (k + (n + 1 : ℕ)) * T by push_cast; ring] at hstep
      exact ih.trans hstep
  let k₁ : ℤ := ⌊min a b / T⌋
  let k₂ : ℤ := ⌈max a b / T⌉
  have hk1 : (k₁ : ℝ) * T ≤ min a b := (le_div_iff₀ hT).mp (Int.floor_le _)
  have hk2 : max a b ≤ (k₂ : ℝ) * T := (div_le_iff₀ hT).mp (Int.le_ceil _)
  have hk12 : k₁ ≤ k₂ := by
    have hle : (k₁ : ℝ) * T ≤ (k₂ : ℝ) * T := hk1.trans ((min_le_max).trans hk2)
    exact_mod_cast le_of_mul_le_mul_right hle hT
  obtain ⟨n, hn⟩ := Int.exists_add_of_le hk12
  have hbig := hchain k₁ n
  have hcast : ((k₁ : ℝ) + (n : ℝ)) * T = (k₂ : ℝ) * T := by
    have : (k₁ : ℝ) + (n : ℝ) = (k₂ : ℝ) := by exact_mod_cast hn.symm
    rw [this]
  rw [hcast] at hbig
  refine hbig.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
    rw [uIcc_of_le (by exact_mod_cast mul_le_mul_of_nonneg_right (Int.cast_le.mpr hk12) hT.le)]
  · exact ⟨hk1.trans (min_le_left a b), (le_max_left a b).trans hk2⟩
  · exact ⟨hk1.trans (min_le_right a b), (le_max_right a b).trans hk2⟩

/-- For every $\alpha > -1$ and $a, b \in \mathbb{R}$, $|2 \sin(\theta / 2)|^\alpha$ is interval
integrable on $[a, b]$. -/
theorem intervalIntegrable_abs_two_mul_sin_half_rpow {α : ℝ} (hα : -1 < α) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α) volume a b := by
  have hpi : IntervalIntegrable (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α)
        (volume.restrict (Ioo 0 π)) := by
      have hcont : ContinuousOn (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α) (Ioo 0 π) := by
        refine ContinuousOn.rpow_const (by fun_prop) fun θ hθ ↦ Or.inl ?_
        have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
          (by linarith [hθ.2, pi_pos])
        positivity
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    rcases le_or_gt 0 α with hα0 | hα0
    · refine Integrable.mono' (integrableOn_const (C := (2 : ℝ) ^ α) (hs := measure_Ioo_lt_top.ne))
        hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      have hle : |2 * sin (θ / 2)| ≤ 2 := by
        rw [abs_mul, abs_of_pos two_pos]
        linarith [abs_sin_le_one (θ / 2)]
      exact rpow_le_rpow (abs_nonneg _) hle hα0
    · have hrpow : IntegrableOn (fun θ : ℝ ↦ (θ / π) ^ α) (Ioo 0 π) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
        have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' hα
        have h2 := h1.comp_mul_right (c := π⁻¹)
        simpa [div_eq_mul_inv, pi_ne_zero] using h2
      refine hrpow.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      have hsin_low : θ / π ≤ sin (θ / 2) := by
        have h := mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
        calc
          θ / π = 2 / π * (θ / 2) := by ring
          _ ≤ sin (θ / 2) := h
      have hlow : θ / π ≤ |2 * sin (θ / 2)| := by
        have hpos : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
          (by linarith [hθ.2, pi_pos])
        rw [abs_of_pos (by positivity)]
        linarith
      exact rpow_le_rpow_of_nonpos (div_pos hθ.1 pi_pos) hlow hα0.le
  have h2pi : IntervalIntegrable (fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α) volume 0 (2 * π) := by
    have hright := hpi.comp_sub_left (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at hright
    have heq : (fun θ : ℝ ↦ |2 * sin ((2 * π - θ) / 2)| ^ α) =
        fun θ : ℝ ↦ |2 * sin (θ / 2)| ^ α := by
      funext θ
      simpa using congrArg (· ^ α) (abs_two_mul_sin_half_sub_two_pi_mul 1 θ)
    rw [heq] at hright
    exact hpi.trans hright.symm
  refine intervalIntegrable_periodic_of_Icc (T := 2 * π) (by positivity) (fun θ ↦ ?_) h2pi a b
  rw [add_comm]
  simpa using congrArg (· ^ α) (abs_two_mul_sin_half_periodic 1 θ)

private lemma intervalIntegrable_log_abs_two_mul_sin_half_pow (m : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m) volume a b := by
  have hpi : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m)
        (volume.restrict (Ioo 0 π)) := by
      have hcont : ContinuousOn (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m) (Ioo 0 π) := by
        refine ContinuousOn.pow (ContinuousOn.log (by fun_prop) fun θ hθ ↦ ?_) m
        have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
          (by linarith [hθ.2, pi_pos])
        positivity
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    let C₁ : ℝ := (2 : ℝ) ^ m * (log 2) ^ m
    let C₂ : ℝ := (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ))
    have hrpow : IntegrableOn (fun θ : ℝ ↦ (θ / π) ^ (-(1 / 2 : ℝ))) (Ioo 0 π) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
      have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := h1.comp_mul_right (c := π⁻¹)
      simpa [div_eq_mul_inv, pi_ne_zero] using h2
    have hdom : IntegrableOn (fun θ : ℝ ↦ C₁ + C₂ * (θ / π) ^ (-(1 / 2 : ℝ))) (Ioo 0 π) volume :=
      (integrableOn_const (C := C₁) (hs := measure_Ioo_lt_top.ne)).add (hrpow.const_mul C₂)
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
    have hsin_low : θ / π ≤ sin (θ / 2) := by
      have h := mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
      calc
        θ / π = 2 / π * (θ / 2) := by ring
        _ ≤ sin (θ / 2) := h
    have hsin_pos : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have hlow : θ / π ≤ |2 * sin (θ / 2)| := by
      rw [abs_of_pos (by positivity)]; linarith
    have hup : |2 * sin (θ / 2)| ≤ 2 := by
      rw [abs_mul, abs_of_pos two_pos]; linarith [abs_sin_le_one (θ / 2)]
    have hdiv_le : θ / π ≤ 1 := (div_le_one pi_pos).mpr hθ.2.le
    have habs : |(log |2 * sin (θ / 2)|)| ≤ log 2 + (-log (θ / π)) :=
      abs_log_le_of_bounds (div_pos hθ.1 pi_pos) hdiv_le hlow hup (by norm_num)
    have hlog_nonneg : 0 ≤ -log (θ / π) :=
      neg_nonneg.mpr (log_nonpos (div_pos hθ.1 pi_pos).le hdiv_le)
    have hlog2_nonneg : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [Real.norm_eq_abs, abs_pow]
    calc
      |(log |2 * sin (θ / 2)|)| ^ m ≤ (log 2 + (-log (θ / π))) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) habs m
      _ ≤ (2 : ℝ) ^ m * ((log 2) ^ m + (-log (θ / π)) ^ m) :=
        add_pow_le_two_pow_mul_add hlog2_nonneg hlog_nonneg m
      _ ≤ (2 : ℝ) ^ m * ((log 2) ^ m + (2 : ℝ) ^ m * (m.factorial : ℝ) *
            (θ / π) ^ (-(1 / 2 : ℝ))) := by
        gcongr
        exact neg_log_pow_le_rpow_neg_half (div_pos hθ.1 pi_pos) hdiv_le m
      _ = C₁ + C₂ * (θ / π) ^ (-(1 / 2 : ℝ)) := by dsimp [C₁, C₂]; ring
  have h2pi : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m) volume 0 (2 * π) := by
    have hright := hpi.comp_sub_left (2 * π)
    rw [sub_zero, show 2 * π - π = π by ring] at hright
    have heq : (fun θ : ℝ ↦ (log |2 * sin ((2 * π - θ) / 2)|) ^ m) =
        fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ m := by
      funext θ
      simpa using congrArg (fun x ↦ (log x) ^ m) (abs_two_mul_sin_half_sub_two_pi_mul 1 θ)
    rw [heq] at hright
    exact hpi.trans hright.symm
  refine intervalIntegrable_periodic_of_Icc (T := 2 * π) (by positivity) (fun θ ↦ ?_) h2pi a b
  rw [add_comm]
  simpa using congrArg (fun x ↦ (log x) ^ m) (abs_two_mul_sin_half_periodic 1 θ)

/-- For all $m, k \in \mathbb{N}$ and $a, b \in \mathbb{R}$,
$\theta^k \log^m |2 \sin(\theta / 2)|$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow (m k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ k * (log |2 * sin (θ / 2)|) ^ m) volume a b :=
  (intervalIntegrable_log_abs_two_mul_sin_half_pow m a b).continuousOn_mul (by fun_prop)

/-- For all $j, k \in \mathbb{N}$ and $a, b \in \mathbb{R}$,
$\log^j |2 \sin(\theta / 2)| \log^k |2 \cos(\theta / 2)|$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_log_sin_mul_log_cos (j k : ℕ) (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ j * (log |2 * cos (θ / 2)|) ^ k) volume a b := by
  have hcos : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * cos (θ / 2)|) ^ (j + k)) volume a b := by
    have hshift := (intervalIntegrable_log_abs_two_mul_sin_half_pow (j + k) (a + π) (b + π))
    have hcomp := hshift.comp_add_right π
    rw [add_sub_cancel_right, add_sub_cancel_right] at hcomp
    convert hcomp using 1
    funext θ
    rw [add_div, sin_add_pi_div_two]
  have hsin := intervalIntegrable_log_abs_two_mul_sin_half_pow (j + k) a b
  have hdom : IntervalIntegrable
      (fun θ : ℝ ↦ |(log |2 * sin (θ / 2)|)| ^ (j + k) + |(log |2 * cos (θ / 2)|)| ^ (j + k))
      volume a b := by
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ |(log |2 * sin (θ / 2)|)| ^ (j + k)) volume a b := by
      simpa only [Real.norm_eq_abs, abs_pow] using hsin.norm
    have h2 : IntervalIntegrable (fun θ : ℝ ↦ |(log |2 * cos (θ / 2)|)| ^ (j + k)) volume a b := by
      simpa only [Real.norm_eq_abs, abs_pow] using hcos.norm
    exact h1.add h2
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ j * (log |2 * cos (θ / 2)|) ^ k)
      (volume.restrict (uIoc a b)) := by
    have h1 : Measurable (fun θ : ℝ ↦ (log |2 * sin (θ / 2)|) ^ j) := by fun_prop
    have h2 : Measurable (fun θ : ℝ ↦ (log |2 * cos (θ / 2)|) ^ k) := by fun_prop
    exact (h1.mul h2).aestronglyMeasurable
  have hbound : ∀ θ : ℝ,
      ‖(log |2 * sin (θ / 2)|) ^ j * (log |2 * cos (θ / 2)|) ^ k‖ ≤
        |(log |2 * sin (θ / 2)|)| ^ (j + k) + |(log |2 * cos (θ / 2)|)| ^ (j + k) := fun θ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    set u := |(log |2 * sin (θ / 2)|)|
    set v := |(log |2 * cos (θ / 2)|)|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    rcases le_total u v with huv | hvu
    · calc
        u ^ j * v ^ k ≤ v ^ j * v ^ k := by gcongr
        _ = v ^ (j + k) := (pow_add v j k).symm
        _ ≤ u ^ (j + k) + v ^ (j + k) := by linarith [pow_nonneg hu (j + k)]
    · calc
        u ^ j * v ^ k ≤ u ^ j * u ^ k := by gcongr
        _ = u ^ (j + k) := (pow_add u j k).symm
        _ ≤ u ^ (j + k) + v ^ (j + k) := by linarith [pow_nonneg hv (j + k)]
  rw [intervalIntegrable_iff] at hdom ⊢
  exact hdom.mono' hmeas (Filter.Eventually.of_forall hbound)

private lemma le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ exp x := by
    simpa [Finset.sum_range_succ, add_assoc] using sum_le_exp_of_nonneg hx 3
  have hp : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h2 : exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ hp h1
  have h3 : 2 * x * (1 + x + x ^ 2 / 2) ≤ (1 + x + x ^ 2 / 2) ^ 2 - 1 := by
    nlinarith [sq_nonneg x, pow_nonneg hx 3, sq_nonneg (x ^ 2)]
  have h4 : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 + x + x ^ 2 / 2 - 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hp]; nlinarith
  rw [sinh_eq]; linarith

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < sinh x :=
  hx.trans_le (le_sinh_of_nonneg hx.le)

private lemma sinh_mono_le {x y : ℝ} (hxy : x ≤ y) : sinh x ≤ sinh y := by
  rw [sinh_eq, sinh_eq]
  have h1 : exp x ≤ exp y := exp_le_exp.mpr hxy
  have h2 : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (neg_le_neg hxy)
  linarith

/-- For all $m, k \in \mathbb{N}$ and $a, b \in \mathbb{R}$,
$\theta^k \log^m |2 \sinh(\theta / 2)|$ is interval integrable on $[a, b]$. -/
theorem intervalIntegrable_pow_mul_log_abs_two_mul_sinh_half_pow (m k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ k * (log |2 * sinh (θ / 2)|) ^ m) volume a b := by
  suffices hbase : ∀ M : ℝ, 1 ≤ M →
      IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m) volume 0 M by
    let M : ℝ := max 1 (max |a| |b|)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hpos : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m) volume 0 M :=
      hbase M hM1
    have hneg : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m) volume (-M) 0 := by
      have hcomp := (IntervalIntegrable.iff_comp_neg (a := M) (b := 0)
        (f := fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m)).mp hpos.symm
      rw [neg_zero] at hcomp
      have heq : (fun θ : ℝ ↦ (log |2 * sinh ((-θ) / 2)|) ^ m) =
          fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m := by
        funext θ; rw [neg_div, sinh_neg, mul_neg, abs_neg]
      rwa [heq] at hcomp
    have hfull := hneg.trans hpos
    have hsub : IntervalIntegrable (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m) volume a b := by
      refine hfull.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
        rw [uIcc_of_le (by linarith)]
      · have ha : |a| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        exact ⟨by linarith [neg_abs_le a], (le_abs_self a).trans ha⟩
      · have hb : |b| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        exact ⟨by linarith [neg_abs_le b], (le_abs_self b).trans hb⟩
    exact hsub.continuousOn_mul (by fun_prop)
  intro M hM1
  have hM0 : 0 < M := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hM0.le]
  have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m)
      (volume.restrict (Ioo 0 M)) := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ (log |2 * sinh (θ / 2)|) ^ m) (Ioo 0 M) := by
      refine ContinuousOn.pow (ContinuousOn.log (by fun_prop) fun θ hθ ↦ ?_) m
      have hsh : 0 < sinh (θ / 2) := sinh_pos_of_pos (by linarith [hθ.1])
      positivity
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  let B : ℝ := max 1 (2 * sinh (M / 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  let C₁ : ℝ := (2 : ℝ) ^ m * (log B) ^ m
  let C₂ : ℝ := (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m.factorial : ℝ))
  have hrpow : IntegrableOn (fun θ : ℝ ↦ (θ / M) ^ (-(1 / 2 : ℝ))) (Ioo 0 M) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hM0.le]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_mul_right (c := M⁻¹)
    simpa [div_eq_mul_inv, hM0.ne'] using h2
  have hdom : IntegrableOn (fun θ : ℝ ↦ C₁ + C₂ * (θ / M) ^ (-(1 / 2 : ℝ))) (Ioo 0 M) volume :=
    (integrableOn_const (C := C₁) (hs := measure_Ioo_lt_top.ne)).add (hrpow.const_mul C₂)
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ ↦ ?_)
  have hsh_pos : 0 < sinh (θ / 2) := sinh_pos_of_pos (by linarith [hθ.1])
  have hlow : θ / M ≤ |2 * sinh (θ / 2)| := by
    rw [abs_of_pos (by positivity)]
    have h1 : θ / 2 ≤ sinh (θ / 2) := le_sinh_of_nonneg (by linarith [hθ.1])
    have h2 : θ / M ≤ θ := div_le_self hθ.1.le hM1
    linarith
  have hup : |2 * sinh (θ / 2)| ≤ B := by
    rw [abs_of_pos (by positivity)]
    have hmono : sinh (θ / 2) ≤ sinh (M / 2) := sinh_mono_le (by linarith [hθ.2])
    exact (by linarith : 2 * sinh (θ / 2) ≤ 2 * sinh (M / 2)).trans (le_max_right _ _)
  have hdiv_le : θ / M ≤ 1 := (div_le_one hM0).mpr hθ.2.le
  have habs : |(log |2 * sinh (θ / 2)|)| ≤ log B + (-log (θ / M)) :=
    abs_log_le_of_bounds (div_pos hθ.1 hM0) hdiv_le hlow hup hB1
  have hlog_nonneg : 0 ≤ -log (θ / M) :=
    neg_nonneg.mpr (log_nonpos (div_pos hθ.1 hM0).le hdiv_le)
  have hlogB_nonneg : 0 ≤ log B := log_nonneg hB1
  rw [Real.norm_eq_abs, abs_pow]
  calc
    |(log |2 * sinh (θ / 2)|)| ^ m ≤ (log B + (-log (θ / M))) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) habs m
    _ ≤ (2 : ℝ) ^ m * ((log B) ^ m + (-log (θ / M)) ^ m) :=
      add_pow_le_two_pow_mul_add hlogB_nonneg hlog_nonneg m
    _ ≤ (2 : ℝ) ^ m * ((log B) ^ m + (2 : ℝ) ^ m * (m.factorial : ℝ) *
          (θ / M) ^ (-(1 / 2 : ℝ))) := by
      gcongr
      exact neg_log_pow_le_rpow_neg_half (div_pos hθ.1 hM0) hdiv_le m
    _ = C₁ + C₂ * (θ / M) ^ (-(1 / 2 : ℝ)) := by dsimp [C₁, C₂]; ring

/-! ### Degenerate index and sign-free interval forms -/

/-- When $n \le k + 1$, the logarithmic exponent vanishes and
$\mathrm{Ls}_n^{(k)}(\sigma) = -\sigma^{k+1} / (k + 1)$. -/
theorem logSine_of_le {n k : ℕ} (h : n ≤ k + 1) (σ : ℝ) :
    logSine n k σ = -σ ^ (k + 1) / ((k : ℝ) + 1) := by
  rw [logSine_def, show n - 1 - k = 0 by omega]
  simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  ring

/-- For $\sigma \in [0, 2\pi]$, the absolute value inside $\mathrm{Ls}_n^{(k)}(\sigma)$ may be
omitted:
$\mathrm{Ls}_n^{(k)}(\sigma) = -\int_0^\sigma \theta^k \log^{n-1-k}(2\sin(\theta/2))\,d\theta$. -/
theorem logSine_eq_of_mem_Icc (n k : ℕ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) (2 * π)) :
    logSine n k σ = -∫ θ in (0 : ℝ)..σ, θ ^ k * (log (2 * sin (θ / 2))) ^ (n - 1 - k) := by
  rw [logSine_def]; congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hσ.1] at hθ
  have hnonneg : 0 ≤ 2 * sin (θ / 2) :=
    mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, hσ.2]))
  rw [abs_of_nonneg hnonneg]

/-! ### Quasiperiodic identities and multiples of $2\pi$ -/

/-- Quasiperiodic identity for generalized log-sine integrals: for all $n, k \in \mathbb{N}$ with
$k < n$, $m \in \mathbb{Z}$, and $\sigma \in \mathbb{R}$,
$$\mathrm{Ls}_n^{(k)}(2m\pi) - \mathrm{Ls}_n^{(k)}(2m\pi - \sigma)
  = \sum_{j=0}^k (-1)^{k-j} (2m\pi)^j \binom{k}{j} \mathrm{Ls}_{n-j}^{(k-j)}(\sigma).$$ -/
theorem logSine_quasiperiodic {n k : ℕ} (hkn : k < n) (m : ℤ) (σ : ℝ) :
    logSine n k (2 * m * π) - logSine n k (2 * m * π - σ) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (2 * m * π) ^ j * (k.choose j : ℝ) *
          logSine (n - j) (k - j) σ := by
  let p := n - 1 - k
  have hint (a b : ℝ) :
      IntervalIntegrable (fun θ : ℝ ↦ θ ^ k * (log |2 * sin (θ / 2)|) ^ p) volume a b :=
    intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow p k a b
  rw [logSine_def, logSine_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (2 * m * π - σ)) (hint (2 * m * π - σ) (2 * m * π))
  have hlhs :
      (-∫ θ in (0 : ℝ)..2 * m * π, θ ^ k * (log |2 * sin (θ / 2)|) ^ p) -
        (-∫ θ in (0 : ℝ)..2 * m * π - σ, θ ^ k * (log |2 * sin (θ / 2)|) ^ p) =
      -∫ θ in (2 * m * π - σ)..(2 * m * π), θ ^ k * (log |2 * sin (θ / 2)|) ^ p := by
    linarith
  rw [hlhs]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ θ ^ k * (log |2 * sin (θ / 2)|) ^ p) (2 * m * π) (a := (0 : ℝ)) (b := σ)
  rw [sub_zero] at hsub
  rw [← hsub]
  have hexpand : ∀ θ : ℝ,
      (2 * m * π - θ) ^ k * (log |2 * sin ((2 * m * π - θ) / 2)|) ^ p =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (2 * m * π) ^ j * (k.choose j : ℝ) *
            (θ ^ (k - j) * (log |2 * sin (θ / 2)|) ^ p) := fun θ ↦ by
    rw [abs_two_mul_sin_half_sub_two_pi_mul, sub_eq_add_neg, add_pow (2 * m * π) (-θ) k,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow]; ring
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hexpand θ),
    intervalIntegral.integral_finsetSum fun j _ ↦
      (intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow p (k - j) 0 σ).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : n - j - 1 - (k - j) = p := by dsimp [p]; omega
  rw [intervalIntegral.integral_const_mul, logSine_def, hexp]
  ring

/-- Basic log-sine doubling at $2\pi$: for all $n \in \mathbb{N}$,
$\mathrm{Ls}_n(2\pi) = 2\,\mathrm{Ls}_n(\pi)$. -/
theorem logSine_zero_two_pi (n : ℕ) : logSine n 0 (2 * π) = 2 * logSine n 0 π := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [logSine_of_le (Nat.zero_le 1)]
  · have h := logSine_quasiperiodic hn 1 π
    simp only [Int.cast_one, mul_one, show 2 * π - π = π by ring, zero_add, Finset.sum_range_one,
      tsub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at h
    linarith

/-- Multiples of $2\pi$ for basic log-sine integrals: for all $n \in \mathbb{N}$ and
$m \in \mathbb{Z}$, $\mathrm{Ls}_n(2m\pi) = 2m\,\mathrm{Ls}_n(\pi)$. -/
theorem logSine_zero_two_pi_mul (n : ℕ) (m : ℤ) :
    logSine n 0 (2 * m * π) = 2 * m * logSine n 0 π := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [logSine_of_le (Nat.zero_le 1)]
  · have hnat : ∀ r : ℕ, logSine n 0 (2 * r * π) = 2 * r * logSine n 0 π := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have h := logSine_quasiperiodic hn (r + 1 : ℤ) (2 * π)
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, zero_add, Finset.sum_range_one,
          tsub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
        rw [show 2 * ((r : ℝ) + 1) * π - 2 * π = 2 * r * π by ring, ih, logSine_zero_two_pi] at h
        push_cast; linarith
    cases m with
    | ofNat r => simpa using hnat r
    | negSucc r =>
      have hneg := logSine_neg n 0 (2 * ((r + 1 : ℕ) : ℝ) * π)
      rw [show -(2 * ((r + 1 : ℕ) : ℝ) * π) = 2 * (Int.negSucc r : ℝ) * π by
        simp only [Int.cast_negSucc]; push_cast; ring] at hneg
      rw [hneg, hnat (r + 1)]
      simp only [Int.cast_negSucc]; push_cast; ring

/-- For $k = 1$, every $n \ge 2$, and every $m \in \mathbb{Z}$,
$\mathrm{Ls}_n^{(1)}(2m\pi) = 2m^2 \pi\,\mathrm{Ls}_{n-1}(\pi)$. -/
theorem logSine_one_two_pi_mul {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    logSine n 1 (2 * m * π) = 2 * (m : ℝ) ^ 2 * π * logSine (n - 1) 0 π := by
  have h := logSine_quasiperiodic (by omega : 1 < n) m (2 * m * π)
  rw [sub_self, logSine_zero, sub_zero, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [tsub_zero, pow_one, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_self, Nat.choose_self, one_mul, logSine_zero_two_pi_mul] at h
  linarith

/-- At $k = 1$ and $\sigma = 2\pi$, for every $n \ge 2$,
$\mathrm{Ls}_n^{(1)}(2\pi) = 2\pi\,\mathrm{Ls}_{n-1}(\pi)$. -/
theorem logSine_one_two_pi {n : ℕ} (hn : 2 ≤ n) :
    logSine n 1 (2 * π) = 2 * π * logSine (n - 1) 0 π := by
  simpa using logSine_one_two_pi_mul hn 1

/-- Odd-$k$ reduction at multiples of $2\pi$: for every $n, k \in \mathbb{N}$ with $k < n$ and
$k$ odd, and every $m \in \mathbb{Z}$,
$$2\,\mathrm{Ls}_n^{(k)}(2m\pi) = \sum_{j=1}^k (-1)^{j-1} (2m\pi)^j \binom{k}{j}
  \mathrm{Ls}_{n-j}^{(k-j)}(2m\pi).$$ -/
theorem two_mul_logSine_two_pi_mul_of_odd {n k : ℕ} (hkn : k < n) (hk : Odd k) (m : ℤ) :
    2 * logSine n k (2 * m * π) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (2 * m * π) ^ j * (k.choose j : ℝ) *
          logSine (n - j) (k - j) (2 * m * π) := by
  have h := logSine_quasiperiodic hkn m (2 * m * π)
  rw [sub_self, logSine_zero, sub_zero, Finset.sum_range_succ'] at h
  simp only [tsub_zero, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one] at h
  rw [hk.neg_one_pow] at h
  have hsum :
      (∑ j ∈ Finset.range k,
        (-1 : ℝ) ^ (k - (j + 1)) * (2 * m * π) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
          logSine (n - (j + 1)) (k - (j + 1)) (2 * m * π)) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * (2 * m * π) ^ j * (k.choose j : ℝ) *
          logSine (n - j) (k - j) (2 * m * π) := by
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩
    · intro a _ b _ hab; dsimp only at hab; omega
    · intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro j hj
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hsign : (-1 : ℝ) ^ (k - (j + 1)) = (-1 : ℝ) ^ j := by
        obtain ⟨r, rfl⟩ := hk
        rw [show 2 * r + 1 - (j + 1) = 2 * r - j by omega]
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hev : Even (2 * r - (t + t)) := ⟨r - t, by omega⟩
          rw [hev.neg_one_pow, (show Even (t + t) from ⟨t, rfl⟩).neg_one_pow]
        · have hodd : Odd (2 * r - (2 * t + 1)) := ⟨r - t - 1, by omega⟩
          rw [hodd.neg_one_pow, (show Odd (2 * t + 1) from ⟨t, rfl⟩).neg_one_pow]
      rw [hsign, Nat.add_sub_cancel]
  rw [hsum] at h
  linarith

/-- Harmonic-sum reduction at nonnegative integer multiples of $2\pi$: for all
$n, k, m \in \mathbb{N}$ with $k < n$,
$$\mathrm{Ls}_n^{(k)}(2m\pi) = \sum_{j=0}^k (-1)^{k-j} (2\pi)^j \binom{k}{j} H_{m,-j}
  \mathrm{Ls}_{n-j}^{(k-j)}(2\pi).$$ -/
theorem logSine_two_pi_mul_nat {n k : ℕ} (hkn : k < n) (m : ℕ) :
    logSine n k (2 * m * π) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (2 * π) ^ j * (k.choose j : ℝ) *
          Harmonic.genHarmonic m (-(j : ℝ)) * logSine (n - j) (k - j) (2 * π) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := logSine_quasiperiodic hkn (m + 1 : ℤ) (2 * π)
    have harg : 2 * ((m + 1 : ℤ) : ℝ) * π - 2 * π = 2 * m * π := by push_cast; ring
    have harg' : 2 * ((m + 1 : ℤ) : ℝ) * π = 2 * ((m + 1 : ℕ) : ℝ) * π := by push_cast; ring
    rw [harg, harg'] at hstep
    have hsum :
        logSine n k (2 * ((m + 1 : ℕ) : ℝ) * π) =
          logSine n k (2 * m * π) +
            ∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ (k - j) * (2 * ((m + 1 : ℕ) : ℝ) * π) ^ j * (k.choose j : ℝ) *
                logSine (n - j) (k - j) (2 * π) := by
      linarith
    rw [hsum, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Harmonic.genHarmonic_succ, neg_neg, Real.rpow_natCast,
      show 2 * ((m + 1 : ℕ) : ℝ) * π = (2 * π) * ((m + 1 : ℕ) : ℝ) by ring, mul_pow]
    ring

/-! ### Argument reduction to $[0, \pi]$ -/

/-- Every real number $\sigma$ decomposes as $\sigma = 2m\pi + \varepsilon \sigma_0$ with
$m \in \mathbb{Z}$, $\varepsilon \in \{1, -1\}$, and $\sigma_0 \in [0, \pi]$. -/
theorem exists_two_pi_mul_add_mul_Icc (σ : ℝ) :
    ∃ (m : ℤ) (ε : ℤ) (σ₀ : ℝ),
      (ε = 1 ∨ ε = -1) ∧ σ₀ ∈ Icc (0 : ℝ) π ∧ σ = 2 * m * π + ε * σ₀ := by
  let q : ℤ := ⌊σ / (2 * π)⌋
  have h2pi : 0 < 2 * π := by positivity
  have hq_le : (q : ℝ) * (2 * π) ≤ σ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hq_lt : σ < ((q : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  set r : ℝ := σ - 2 * q * π
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr2 : r < 2 * π := by dsimp [r]; linarith
  by_cases hrpi : r ≤ π
  · refine ⟨q, 1, r, Or.inl rfl, ⟨hr0, hrpi⟩, ?_⟩
    push_cast; dsimp [r]; ring
  · push Not at hrpi
    refine ⟨q + 1, -1, 2 * π - r, Or.inr rfl, ⟨by linarith, by linarith⟩, ?_⟩
    push_cast; dsimp [r]; ring

/-- Every nonnegative real number $\sigma \ge 0$ decomposes as
$\sigma = 2m\pi + \varepsilon \sigma_0$ with $m \in \mathbb{N}$, $\varepsilon \in \{1, -1\}$,
and $\sigma_0 \in [0, \pi]$. -/
theorem exists_two_pi_mul_nat_add_mul_Icc {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ (m : ℕ) (ε : ℤ) (σ₀ : ℝ),
      (ε = 1 ∨ ε = -1) ∧ σ₀ ∈ Icc (0 : ℝ) π ∧ σ = 2 * m * π + ε * σ₀ := by
  let q : ℕ := ⌊σ / (2 * π)⌋₊
  have h2pi : 0 < 2 * π := by positivity
  have hq_le : (q : ℝ) * (2 * π) ≤ σ := (le_div_iff₀ h2pi).mp (Nat.floor_le (by positivity))
  have hq_lt : σ < ((q : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one _)
  set r : ℝ := σ - 2 * q * π
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr2 : r < 2 * π := by dsimp [r]; linarith
  by_cases hrpi : r ≤ π
  · refine ⟨q, 1, r, Or.inl rfl, ⟨hr0, hrpi⟩, ?_⟩
    push_cast; dsimp [r]; ring
  · push Not at hrpi
    refine ⟨q + 1, -1, 2 * π - r, Or.inr rfl, ⟨by linarith, by linarith⟩, ?_⟩
    push_cast; dsimp [r]; ring

/-- Quasiperiodic subtraction form for $k < n$:
$$\mathrm{Ls}_n^{(k)}(2m\pi - \sigma_0) = \mathrm{Ls}_n^{(k)}(2m\pi) -
  \sum_{j=0}^k (-1)^{k-j} (2m\pi)^j \binom{k}{j} \mathrm{Ls}_{n-j}^{(k-j)}(\sigma_0).$$ -/
theorem logSine_two_pi_mul_sub {n k : ℕ} (hkn : k < n) (m : ℤ) (σ₀ : ℝ) :
    logSine n k (2 * m * π - σ₀) =
      logSine n k (2 * m * π) -
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (2 * m * π) ^ j * (k.choose j : ℝ) *
            logSine (n - j) (k - j) σ₀ := by
  linarith [logSine_quasiperiodic hkn m σ₀]

/-- Quasiperiodic addition form for $k < n$:
$$\mathrm{Ls}_n^{(k)}(2m\pi + \sigma_0) = \mathrm{Ls}_n^{(k)}(2m\pi) +
  \sum_{j=0}^k (2m\pi)^j \binom{k}{j} \mathrm{Ls}_{n-j}^{(k-j)}(\sigma_0).$$ -/
theorem logSine_two_pi_mul_add {n k : ℕ} (hkn : k < n) (m : ℤ) (σ₀ : ℝ) :
    logSine n k (2 * m * π + σ₀) =
      logSine n k (2 * m * π) +
        ∑ j ∈ Finset.range (k + 1),
          (2 * m * π) ^ j * (k.choose j : ℝ) * logSine (n - j) (k - j) σ₀ := by
  have h := logSine_quasiperiodic hkn m (-σ₀)
  rw [sub_neg_eq_add] at h
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (2 * m * π) ^ j * (k.choose j : ℝ) *
          logSine (n - j) (k - j) (-σ₀)) =
      -∑ j ∈ Finset.range (k + 1),
        (2 * m * π) ^ j * (k.choose j : ℝ) * logSine (n - j) (k - j) σ₀ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logSine_neg, pow_succ]
    have hsq : (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ (k - j) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (2 * m * π) ^ j * (k.choose j : ℝ) * logSine (n - j) (k - j) σ₀ * (-hsq)
  rw [hsum] at h
  linarith

/-- Unified argument-reduction formula for $k < n$ and $\varepsilon \in \{1, -1\}$:
$$\mathrm{Ls}_n^{(k)}(2m\pi + \varepsilon\sigma_0) = \mathrm{Ls}_n^{(k)}(2m\pi) +
  \varepsilon \sum_{j=0}^k \varepsilon^{k-j} (2m\pi)^j \binom{k}{j}
    \mathrm{Ls}_{n-j}^{(k-j)}(\sigma_0).$$ -/
theorem logSine_two_pi_mul_add_sign {n k : ℕ} (hkn : k < n) (m : ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (σ₀ : ℝ) :
    logSine n k (2 * m * π + ε * σ₀) =
      logSine n k (2 * m * π) +
        (ε : ℝ) * ∑ j ∈ Finset.range (k + 1),
          (ε : ℝ) ^ (k - j) * (2 * m * π) ^ j * (k.choose j : ℝ) *
            logSine (n - j) (k - j) σ₀ := by
  rcases hε with rfl | rfl
  · simp [logSine_two_pi_mul_add hkn]
  · simp [← sub_eq_add_neg, logSine_two_pi_mul_sub hkn]

end Real
