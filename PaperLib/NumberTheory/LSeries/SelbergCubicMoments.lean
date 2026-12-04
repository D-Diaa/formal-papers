/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.SelbergS1Pointwise

import Mathlib.Algebra.BigOperators.Ring.Finset
import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.SumPrimePow
import all PaperLib.NumberTheory.LSeries.DirichletPolyMoments

/-!
# High Even Moments of Cubic-Smoothed Dirichlet and Cosine Polynomials

This module establishes uniform `2q`-th moment bounds on `[T, 2 * T]` (`T ≥ x ^ (3 * q)`) for
`selbergCubicTaylorPoly x k` across all `k : ℕ`, together with the `O_q(T / (Real.log x) ^ (2 * q))`
even-moment bound between the cubic-smoothed critical-strip + Euler-tail cosine approximant
`selbergCubicFullApprox x` and Selberg's raw prime-power cosine polynomial `selbergRawPoly ⌊x⌋₊`.

## Main definitions

- `PaperLib.LSeries.selbergCubicFullApprox`: combined critical-strip + Euler-tail cosine sum for
  `selbergCubicWeight` up to `⌊x ^ 3⌋₊`.

## Main results

- `PaperLib.LSeries.exists_selbergCubicTaylorPoly_moment_le`: uniform `2q`-th moment bound
  `O_q(T * (Real.log x) ^ (2 * q))` across all `k : ℕ`.
- `PaperLib.LSeries.exists_selbergCubicFullApprox_sub_raw_moment_le`: ramp + Euler-tail `2q`-th
  moment bound `O_q(T / (Real.log x) ^ (2 * q))`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, Lemmas 15–16 and Theorem 9.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §§14.22–14.24.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

/-! ### 1. Uniform High-Moment Bound for `selbergCubicTaylorPoly` -/

private lemma sum_primesLE_cube_log_div_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x ^ 3⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤ 20 * Real.log x := by
  have hx3 : 2 ≤ x ^ 3 :=
    le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 3) (pow_le_pow_left₀ zero_le_two hx 3)
  have h := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx3)).2
  have hlog_cb : Real.log (x ^ 3) = 3 * Real.log x := by rw [Real.log_pow]; push_cast; ring
  have hlogx : 1 / 2 ≤ Real.log x := half_le_log_two.trans (Real.log_le_log zero_lt_two hx)
  linarith

/-- `selbergCubicTaylorPoly x k` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_selbergCubicTaylorPoly (x : ℝ) (k : ℕ) :
    Continuous (selbergCubicTaylorPoly x k) := by
  rw [funext (selbergCubicTaylorPoly_def x k)]
  refine continuous_finsetSum _ fun n hn ↦ ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (continuous_natCast_cpow_neg_I_mul (by omega))

/-- **Uniform `2q`-th moment bound for `selbergCubicTaylorPoly`**: for every `q ≥ 1`, there exists
`C > 0` (independent of `k`, `x`, and `T`) such that for all `2 ≤ x`, all `T ≥ x ^ (3 * q)`, and
all `k : ℕ`,
`∫ t in T..(2 * T), ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q) ≤ C * T * (Real.log x) ^ (2 * q)`. -/
theorem exists_selbergCubicTaylorPoly_moment_le {q : ℕ} (_hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 2 ≤ x → x ^ (3 * q) ≤ T → ∀ k : ℕ,
      (∫ t in T..(2 * T), ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q)) ≤
        C * T * (Real.log x) ^ (2 * q) := by
  let C_q : ℝ :=
    (2 : ℝ) ^ (2 * q) * (9 * (q.factorial : ℝ) * (60 : ℝ) ^ q + (80 : ℝ) ^ (2 * q)) + 1
  refine ⟨C_q, by positivity, fun {x T} hx hxT k ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hxT
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  set N₃ : ℕ := ⌊x ^ 3⌋₊
  have hN₃_ge : 8 ≤ N₃ := Nat.le_floor
    (le_trans (by norm_num : ((8 : ℕ) : ℝ) ≤ 2 ^ 3) (pow_le_pow_left₀ zero_le_two hx 3))
  have hN₃_pos : 0 < N₃ := by omega
  have hN₃_le : (N₃ : ℝ) ≤ x ^ 3 := Nat.floor_le (by positivity)
  let c_fun : ℕ → ℝ := fun n ↦
    selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
      (Real.log (n : ℝ) / (3 * Real.log x)) ^ k / Real.sqrt (n : ℝ)
  have hc_bd : ∀ n ∈ Finset.Icc 2 N₃,
      0 ≤ c_fun n ∧ c_fun n ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ x ^ 3 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hN₃_le
    have hratio_nn : 0 ≤ Real.log (n : ℝ) / (3 * Real.log x) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
    have hratio_le : Real.log (n : ℝ) / (3 * Real.log x) ≤ 1 := by
      rw [div_le_one (by positivity), show 3 * Real.log x =
        Real.log (x ^ 3) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    have hw_nn := selbergCubicWeight_nonneg hx1 n
    have hw_le := selbergCubicWeight_le_one hx1 n
    refine ⟨by dsimp [c_fun]; positivity, ?_⟩
    dsimp [c_fun]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
          (Real.log (n : ℝ) / (3 * Real.log x)) ^ k
        ≤ 1 * ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw_le ArithmeticFunction.vonMangoldt_nonneg)
            (pow_le_one₀ hratio_nn hratio_le) (by positivity)
            (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
      _ = ArithmeticFunction.vonMangoldt n := by ring
  let S₁ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₃, (c_fun p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let S₂ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₃, ∑ m ∈ Finset.Icc 2 (p.log N₃),
      (c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hsplit_t : ∀ t : ℝ, selbergCubicTaylorPoly x k t = S₁ t + S₂ t := fun t ↦ by
    rw [selbergCubicTaylorPoly_def]
    exact primePow_sum_eq_primes_add_higher
      (by simp)
      (fun n hnp ↦ by simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) N₃
  have hS₁_int : (∫ t in T..(2 * T), ‖S₁ t‖ ^ (2 * q)) ≤
      9 * (q.factorial : ℝ) * (60 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE N₃) (q := q) (M := N₃)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hN₃_pos (fun p ↦ (c_fun p : ℂ))
      (a := T) (b := 2 * T) (by linarith)
    have hN₃q : (N₃ : ℝ) ^ q ≤ T := by
      calc (N₃ : ℝ) ^ q ≤ (x ^ 3) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hN₃_le q
        _ = x ^ (3 * q) := (pow_mul x 3 q).symm
        _ ≤ T := hxT
    have hcoef_sq : ∑ p ∈ Nat.primesLE N₃, ‖(c_fun p : ℂ)‖ ^ 2 ≤ 60 * (Real.log x) ^ 2 := by
      calc ∑ p ∈ Nat.primesLE N₃, ‖(c_fun p : ℂ)‖ ^ 2
          ≤ ∑ p ∈ Nat.primesLE N₃, (3 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_le := Nat.le_of_mem_primesLE hp
            have hp_mem : p ∈ Finset.Icc 2 N₃ := Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩
            obtain ⟨hc0, hcle⟩ := hc_bd p hp_mem
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr] at hcle
            rw [Complex.norm_real, Real.norm_of_nonneg hc0]
            have hsq : c_fun p ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
              calc c_fun p ^ 2 ≤ (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ hc0 hcle 2
                _ = (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := by
                    rw [div_pow, Real.sq_sqrt hp_pos.le]
            have hlogp : Real.log (p : ℝ) ≤ 3 * Real.log x := by
              rw [show 3 * Real.log x = Real.log (x ^ 3) by rw [Real.log_pow]; push_cast; ring]
              exact Real.log_le_log hp_pos ((Nat.cast_le.mpr hp_le).trans hN₃_le)
            calc c_fun p ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 / (p : ℝ) := hsq
              _ = Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
              _ ≤ (3 * Real.log x) * (Real.log (p : ℝ) / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlogp
                    (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)) hp_pos.le)
        _ = (3 * Real.log x) * ∑ p ∈ Nat.primesLE N₃, Real.log (p : ℝ) / (p : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * Real.log x) * (20 * Real.log x) :=
            mul_le_mul_of_nonneg_left (sum_primesLE_cube_log_div_le hx) (by positivity)
        _ = 60 * (Real.log x) ^ 2 := by ring
    calc (∫ t in T..(2 * T), ‖S₁ t‖ ^ (2 * q))
        ≤ (2 * T - T + 2 * Real.pi * (N₃ : ℝ) ^ q) * (q.factorial : ℝ) *
            (∑ p ∈ Nat.primesLE N₃, ‖(c_fun p : ℂ)‖ ^ 2) ^ q := hm
      _ ≤ (9 * T) * (q.factorial : ℝ) * (60 * (Real.log x) ^ 2) ^ q := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoef_sq q)
            (by positivity) (by positivity)
          have hpi_bd : 2 * Real.pi * (N₃ : ℝ) ^ q ≤ 8 * T :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hN₃q (by positivity) (by norm_num)
          linarith
      _ = 9 * (q.factorial : ℝ) * (60 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) := by
          rw [mul_pow, ← pow_mul]; ring
  have hS₂_pt : ∀ t : ℝ, ‖S₂ t‖ ≤ 80 * Real.log x := fun t ↦ by
    dsimp only [S₂]
    calc ‖∑ p ∈ Nat.primesLE N₃, ∑ m ∈ Finset.Icc 2 (p.log N₃),
            (c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
        ≤ ∑ p ∈ Nat.primesLE N₃, ∑ m ∈ Finset.Icc 2 (p.log N₃),
            ‖(c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ p ∈ Nat.primesLE N₃, 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primesLE hp
          have hpm_le : ∀ m ∈ Finset.Icc 2 (p.log N₃),
              ‖(c_fun (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
                Real.log (p : ℝ) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
            intro m hm
            obtain ⟨hm2, hmL⟩ := Finset.mem_Icc.mp hm
            have hpm_ge2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
              (Nat.le_self_pow (by omega : m ≠ 0) p)
            have hpm_N₃ : p ^ m ≤ N₃ := Nat.pow_le_of_le_log hN₃_pos.ne' hmL
            obtain ⟨hc0, hcle⟩ := hc_bd (p ^ m) (Finset.mem_Icc.mpr ⟨hpm_ge2, hpm_N₃⟩)
            rw [norm_mul, norm_natCast_cpow_neg_I_mul (by omega), mul_one,
              Complex.norm_real, Real.norm_of_nonneg hc0]
            have hvm : ArithmeticFunction.vonMangoldt (p ^ m) = Real.log (p : ℝ) :=
              ArithmeticFunction.vonMangoldt_apply_pow (by omega : m ≠ 0)
                |>.trans (ArithmeticFunction.vonMangoldt_apply_prime hp_pr)
            have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
              rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
            rw [hvm, hsqp] at hcle
            simpa [div_eq_mul_inv] using hcle
          calc ∑ m ∈ Finset.Icc 2 (p.log N₃), _
              ≤ ∑ m ∈ Finset.Icc 2 (p.log N₃),
                  Real.log (p : ℝ) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) :=
                Finset.sum_le_sum hpm_le
            _ = Real.log (p : ℝ) * ∑ m ∈ Finset.Icc 2 (p.log N₃),
                  (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m := (Finset.mul_sum _ _ _).symm
            _ ≤ Real.log (p : ℝ) * (4 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_Icc_two_inv_sqrt_pow_le hp_pr.two_le)
                  (Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le))
            _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ = 4 * ∑ p ∈ Nat.primesLE N₃, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (20 * Real.log x) := mul_le_mul_of_nonneg_left (sum_primesLE_cube_log_div_le hx)
          (by norm_num)
      _ = 80 * Real.log x := by ring
  have hcS₁ : Continuous S₁ :=
    continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul (Nat.prime_of_mem_primesLE hp).pos)
  have hcS₂ : Continuous S₂ :=
    continuous_finsetSum _ fun p hp ↦ continuous_finsetSum _ fun m _ ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (pow_pos (Nat.prime_of_mem_primesLE hp).pos m))
  have hcQ_pow : Continuous (fun t : ℝ ↦ ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q)) :=
    (continuous_selbergCubicTaylorPoly x k).norm.pow (2 * q)
  have hcS₁_pow : Continuous (fun t : ℝ ↦ ‖S₁ t‖ ^ (2 * q)) := hcS₁.norm.pow (2 * q)
  have hcS₂_pow : Continuous (fun t : ℝ ↦ ‖S₂ t‖ ^ (2 * q)) := hcS₂.norm.pow (2 * q)
  have hdom_int := intervalIntegral.integral_mono_on (μ := volume) (by linarith : T ≤ 2 * T)
    (hcQ_pow.intervalIntegrable (μ := volume) T (2 * T))
    (((hcS₁_pow.add hcS₂_pow).const_mul
      ((2 : ℝ) ^ (2 * q))).intervalIntegrable (μ := volume) T (2 * T))
    fun t _ ↦ by
      dsimp only [Pi.add_apply]
      rw [hsplit_t t]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) (2 * q)).trans
        (add_pow_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) (2 * q))
  rw [intervalIntegral.integral_const_mul] at hdom_int
  dsimp only [Pi.add_apply] at hdom_int
  rw [intervalIntegral.integral_add (hcS₁_pow.intervalIntegrable (μ := volume) T (2 * T))
      (hcS₂_pow.intervalIntegrable (μ := volume) T (2 * T))] at hdom_int
  have hS₂_int : (∫ t in T..(2 * T), ‖S₂ t‖ ^ (2 * q)) ≤
      (80 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q) := by
    calc (∫ t in T..(2 * T), ‖S₂ t‖ ^ (2 * q))
        ≤ ∫ _t in T..(2 * T), (80 * Real.log x) ^ (2 * q) :=
          intervalIntegral.integral_mono_on (μ := volume) (by linarith)
            (hcS₂_pow.intervalIntegrable (μ := volume) T (2 * T))
            intervalIntegrable_const
            fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hS₂_pt t) (2 * q)
      _ = (80 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow]; ring
  calc (∫ t in T..(2 * T), ‖selbergCubicTaylorPoly x k t‖ ^ (2 * q))
      ≤ (2 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * (60 : ℝ) ^ q * T * (Real.log x) ^ (2 * q) +
            (80 : ℝ) ^ (2 * q) * T * (Real.log x) ^ (2 * q)) :=
        hdom_int.trans (mul_le_mul_of_nonneg_left (add_le_add hS₁_int hS₂_int) (by positivity))
    _ ≤ C_q * T * (Real.log x) ^ (2 * q) := by
        dsimp [C_q]
        nlinarith [mul_pos hT_pos (pow_pos hlogx (2 * q))]

/-! ### 2. Cubic Full Smooth Cosine Approximant vs. `selbergRawPoly ⌊x⌋₊` -/

/-- Combined critical-strip and Euler-tail cosine approximant for `selbergCubicWeight`. -/
@[expose] noncomputable def selbergCubicFullApprox (x t : ℝ) : ℝ :=
  (1 / Real.pi) *
    (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
      selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
        (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
        Real.cos (t * Real.log (n : ℝ))) +
    (1 / Real.pi) * selbergTailSeries t

/-- Definitional unfolding of `selbergCubicFullApprox`. -/
theorem selbergCubicFullApprox_def (x t : ℝ) :
    selbergCubicFullApprox x t =
      (1 / Real.pi) *
        (∑ n ∈ Finset.Icc 2 ⌊x ^ 3⌋₊,
          selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
            (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
            Real.cos (t * Real.log (n : ℝ))) +
        (1 / Real.pi) * selbergTailSeries t :=
  rfl

/-- `selbergCubicFullApprox x` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_selbergCubicFullApprox (x : ℝ) :
    Continuous (selbergCubicFullApprox x) := by
  unfold selbergCubicFullApprox
  refine (continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_)).add
    (continuous_const.mul continuous_selbergTailSeries)
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

/-- **Even-moment bound for the cubic ramp and Euler-tail difference**: for every `q ≥ 1`, there
exists `C > 0` such that for all `4 ≤ x` and all `T ≥ x ^ (3 * q)`,
`∫ t in T..(2 * T), |selbergCubicFullApprox x t - selbergRawPoly ⌊x⌋₊ t| ^ (2 * q) ≤
  C * T / (Real.log x) ^ (2 * q)`. -/
theorem exists_selbergCubicFullApprox_sub_raw_moment_le {q : ℕ} (_hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 4 ≤ x → x ^ (3 * q) ≤ T →
      (∫ t in T..(2 * T), |selbergCubicFullApprox x t - selbergRawPoly ⌊x⌋₊ t| ^ (2 * q)) ≤
        C * T / (Real.log x) ^ (2 * q) := by
  have hhas32 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
      (riemannZeta (3 / 2)).re := by
    simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)
  let Z32 : ℝ := max 1 (riemannZeta (3 / 2)).re
  have hZ32_pos : 0 < Z32 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_pt : ℝ := 4 + 36 + 4 * Z32
  let C_q : ℝ := (4 : ℝ) ^ (2 * q) *
    (9 * (q.factorial : ℝ) * (36 : ℝ) ^ q + C_pt ^ (2 * q)) + 1
  refine ⟨C_q, by positivity, fun {x T} hx hxT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hxT
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hlog4 : 1 ≤ Real.log 4 := by rw [h4, Real.log_pow]; push_cast; linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) hx)
  have hlogx : 0 < Real.log x := by linarith
  set N₁ : ℕ := ⌊x⌋₊
  set N₃ : ℕ := ⌊x ^ 3⌋₊
  have hx_sq : 16 ≤ x ^ 2 := by nlinarith [hx]
  have hx3_ge_16x : 16 * x ≤ x ^ 3 :=
    calc 16 * x ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right hx_sq hx_pos.le
      _ = x ^ 3 := by ring
  have hx_le_x3 : x ≤ x ^ 3 := by linarith
  have hN₁_le_N₃ : N₁ ≤ N₃ := Nat.floor_mono hx_le_x3
  have hN₃_ge : 64 ≤ N₃ := Nat.le_floor (by push_cast; linarith)
  have hN₃_pos : 0 < N₃ := by omega
  have hN₃_le : (N₃ : ℝ) ≤ x ^ 3 := Nat.floor_le (by positivity)
  let γ_n : ℕ → ℝ := fun n ↦
    if N₁ < n ∧ n ≤ N₃ then
      (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
        (selbergCubicWeight x n * (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
          (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2))
    else 0
  have hγ_bd : ∀ n : ℕ, 0 ≤ γ_n n ∧
      (2 ≤ n → γ_n n ≤ (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
        ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) := by
    intro n
    dsimp only [γ_n]
    split_ifs with hcond
    · have hn2 : 2 ≤ n := by
        have hN₁_ge : 4 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hint_nn : 0 ≤ ∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
        exact setIntegral_nonneg measurableSet_Ioc fun σ hσ ↦
          mul_nonneg (by linarith [hσ.1]) (Real.rpow_nonneg hn_pos.le _)
      have hw_nn := selbergCubicWeight_nonneg hx1 n
      have hw_le := selbergCubicWeight_le_one hx1 n
      refine ⟨by positivity, fun _ ↦ ?_⟩
      calc (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
            (selbergCubicWeight x n * (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
              (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2))
          ≤ (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
              ((∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) +
                (n : ℝ) ^ (-2 : ℝ) * (3 / (2 * Real.log (n : ℝ)) +
                  1 / (Real.log (n : ℝ)) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_le_of_le_one_left hint_nn hw_le]
        _ = (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
              ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) := by
            rw [integral_weight_rpow_add_tail_coeff hn2, mul_one_div]
    · exact ⟨le_rfl, fun _ ↦ by positivity⟩
  let R_ramp : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 2 N₃, γ_n n * Real.cos (t * Real.log (n : ℝ))
  let R_tail : ℝ → ℝ := fun t ↦ selbergCubicFullApprox x t - selbergRawPoly N₁ t - R_ramp t
  have hR_tail_bd : ∀ t : ℝ, |R_tail t| ≤ 4 / Real.log x := fun t ↦ by
    have hsum_eq :
        (1 / Real.pi) *
            (∑ n ∈ Finset.Icc 2 N₃,
              selbergCubicWeight x n * ArithmeticFunction.vonMangoldt n *
                (∫ σ in (1 / 2 : ℝ)..2, (σ - 1 / 2) * (n : ℝ) ^ (-σ)) *
                Real.cos (t * Real.log (n : ℝ))) +
          (1 / Real.pi) *
            (∑ n ∈ Finset.Icc 2 N₃,
              ArithmeticFunction.vonMangoldt n *
                (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
                (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))) =
          selbergRawPoly N₁ t + R_ramp t := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, selbergRawPoly_def]
      have hraw_ext :
          ∑ n ∈ Finset.Icc 2 N₁,
              ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
                Real.cos (t * Real.log (n : ℝ)) =
            ∑ n ∈ Finset.Icc 2 N₃,
              if n ≤ N₁ then
                ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                  ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
                  Real.cos (t * Real.log (n : ℝ))
              else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hraw_ext]
      dsimp only [R_ramp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn2, hnN₃⟩ := Finset.mem_Icc.mp hn
      by_cases hn1 : n ≤ N₁
      · have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn1).trans (Nat.floor_le hx_pos.le)
        have hnot : ¬(N₁ < n ∧ n ≤ N₃) := by omega
        simp only [hn1, ↓reduceIte, γ_n, hnot, zero_mul, add_zero]
        rw [selbergCubicWeight_of_le hx1 (by omega) hnx]
        have hid := integral_weight_rpow_add_tail_coeff hn2
        linear_combination (1 / Real.pi) * ArithmeticFunction.vonMangoldt n *
          Real.cos (t * Real.log (n : ℝ)) * hid
      · have hgt : N₁ < n ∧ n ≤ N₃ := ⟨by omega, hnN₃⟩
        simp only [hn1, ↓reduceIte, zero_add, γ_n, hgt, and_self]
        ring
    have hdiff : R_tail t = (1 / Real.pi) *
        (selbergTailSeries t - ∑ n ∈ Finset.Icc 2 N₃,
          ArithmeticFunction.vonMangoldt n *
            (3 / (2 * Real.log (n : ℝ)) + 1 / (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-2 : ℝ) * Real.cos (t * Real.log (n : ℝ))) := by
      dsimp only [R_tail]
      rw [selbergCubicFullApprox_def]
      linarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    have htail_le := abs_selbergTailSeries_after_le (by omega : 4 ≤ N₃) t
    have hN₃_log : Real.log x ≤ (N₃ : ℝ) := by
      have h1 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
      have h2 : x ≤ (N₃ : ℝ) := by
        have := Nat.lt_floor_add_one (x ^ 3)
        have : x + 1 ≤ x ^ 3 := by linarith [hx, hx3_ge_16x]
        linarith
      exact h1.trans h2
    calc (1 / Real.pi) * |selbergTailSeries t - _|
        ≤ 1 * (4 / (N₃ : ℝ)) :=
          mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
            htail_le (abs_nonneg _) zero_le_one
      _ ≤ 4 / Real.log x := by
          rw [one_mul]; exact div_le_div_of_nonneg_left (by norm_num) hlogx hN₃_log
  let S_p1 : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₃, (γ_n p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let S_p2 : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE N₃, ∑ m ∈ Finset.Icc 2 (p.log N₃),
      (γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hR_ramp_le : ∀ t : ℝ, |R_ramp t| ≤ ‖S_p1 t + S_p2 t‖ := fun t ↦ by
    have hre_eq : R_ramp t =
        (∑ n ∈ Finset.Icc 2 N₃, (γ_n n : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
      dsimp only [R_ramp]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_natCast_cpow_neg_I_mul (by linarith [(Finset.mem_Icc.mp hn).1])]
    rw [hre_eq, primePow_sum_eq_primes_add_higher (by simp [γ_n])
      (fun n hnp ↦ by simp [γ_n, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) N₃]
    exact Complex.abs_re_le_norm _
  have hlog3_le : Real.log 3 ≤ 2 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
  have hSp1_int : (∫ t in T..(2 * T), ‖S_p1 t‖ ^ (2 * q)) ≤
      9 * (q.factorial : ℝ) * (36 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE N₃) (q := q) (M := N₃)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hN₃_pos (fun p ↦ (γ_n p : ℂ))
      (a := T) (b := 2 * T) (by linarith)
    have hN₃q : (N₃ : ℝ) ^ q ≤ T := by
      calc (N₃ : ℝ) ^ q ≤ (x ^ 3) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hN₃_le q
        _ = x ^ (3 * q) := (pow_mul x 3 q).symm
        _ ≤ T := hxT
    have hcoef_sq : ∑ p ∈ Nat.primesLE N₃, ‖(γ_n p : ℂ)‖ ^ 2 ≤ 36 / (Real.log x) ^ 2 := by
      let P_flt := (Nat.primesBelow (N₃ + 1)).filter (fun p : ℕ ↦ x < (p : ℝ))
      calc ∑ p ∈ Nat.primesLE N₃, ‖(γ_n p : ℂ)‖ ^ 2
          ≤ ∑ p ∈ P_flt, (1 / (Real.log x) ^ 2) * (1 / (p : ℝ)) := by
            have hsub_zero : ∑ p ∈ Nat.primesLE N₃, ‖(γ_n p : ℂ)‖ ^ 2 =
                ∑ p ∈ (Nat.primesLE N₃).filter (fun p ↦ N₁ < p), ‖(γ_n p : ℂ)‖ ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              split_ifs with hgt
              · rfl
              · simp [γ_n, hgt]
            rw [hsub_zero]
            have hset_eq : (Nat.primesLE N₃).filter (fun p ↦ N₁ < p) = P_flt := by
              ext p
              simp only [P_flt, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primesBelow,
                Nat.lt_succ_iff, Nat.floor_lt hx_pos.le, N₁]
            rw [hset_eq]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_flt := Finset.mem_filter.mp hp
            have hp_pr := (Nat.mem_primesBelow.mp hp_flt.1).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hlogp_gt : Real.log x < Real.log (p : ℝ) := Real.log_lt_log hx_pos hp_flt.2
            obtain ⟨h0, hle⟩ := hγ_bd p
            have h1 := hle hp_pr.two_le
            rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr] at h1
            have h2 : γ_n p ≤ 1 / (Real.log x * Real.sqrt (p : ℝ)) := by
              calc γ_n p ≤ (1 / Real.pi) * Real.log (p : ℝ) /
                      ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := h1
                _ ≤ 1 * Real.log (p : ℝ) / ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := by
                    gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
                _ = 1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
                    field_simp [(hlogx.trans hlogp_gt).ne', (Real.sqrt_pos.mpr hp_pos).ne']
                _ ≤ 1 / (Real.log x * Real.sqrt (p : ℝ)) :=
                    one_div_le_one_div_of_le (by positivity)
                      (mul_le_mul_of_nonneg_right hlogp_gt.le (by positivity))
            rw [Complex.norm_real, Real.norm_of_nonneg h0]
            calc γ_n p ^ 2 ≤ (1 / (Real.log x * Real.sqrt (p : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ h0 h2 2
              _ = (1 / (Real.log x) ^ 2) * (1 / (p : ℝ)) := by
                  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
        _ = (1 / (Real.log x) ^ 2) * ∑ p ∈ P_flt, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (Real.log x) ^ 2) * 36 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hioc := AnalyticNumberTheory.sum_inv_primes_Ioc_le (by linarith : 2 ≤ x)
              hx_le_x3
            have hl3 : Real.log (Real.log (x ^ 3) / Real.log x) = Real.log 3 := by
              rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlogx.ne']
            have h30 : 30 / Real.log x ≤ 30 := div_le_self (by norm_num) hlogx_ge1
            dsimp [P_flt, N₃]; linarith
        _ = 36 / (Real.log x) ^ 2 := by ring
    calc (∫ t in T..(2 * T), ‖S_p1 t‖ ^ (2 * q))
        ≤ (2 * T - T + 2 * Real.pi * (N₃ : ℝ) ^ q) * (q.factorial : ℝ) *
            (∑ p ∈ Nat.primesLE N₃, ‖(γ_n p : ℂ)‖ ^ 2) ^ q := hm
      _ ≤ (9 * T) * (q.factorial : ℝ) * (36 / (Real.log x) ^ 2) ^ q := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcoef_sq q)
            (by positivity) (by positivity)
          have hpi_bd : 2 * Real.pi * (N₃ : ℝ) ^ q ≤ 8 * T :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hN₃q (by positivity) (by norm_num)
          linarith
      _ = 9 * (q.factorial : ℝ) * (36 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) := by
          rw [div_pow, ← pow_mul]; ring
  have hSp2_pt : ∀ t : ℝ, ‖S_p2 t‖ ≤ (36 + 4 * Z32) / Real.log x := fun t ↦ by
    dsimp only [S_p2]
    have hsplit_23 : ∀ p ∈ Nat.primesLE N₃,
        ∑ m ∈ Finset.Icc 2 (p.log N₃),
            ‖(γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤
          γ_n (p ^ 2) + (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      by_cases hL2 : 2 ≤ p.log N₃
      · have hins : Finset.Icc 2 (p.log N₃) = insert 2 (Finset.Icc 3 (p.log N₃)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have h2_norm : ‖(γ_n (p ^ 2) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ =
            γ_n (p ^ 2) := by
          rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos 2), mul_one,
            Complex.norm_real, Real.norm_of_nonneg (hγ_bd (p ^ 2)).1]
        rw [h2_norm]
        refine add_le_add le_rfl ?_
        calc ∑ m ∈ Finset.Icc 3 (p.log N₃), _
            ≤ ∑ m ∈ Finset.Icc 3 (p.log N₃),
                (1 / Real.log x) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              obtain ⟨hm3, _⟩ := Finset.mem_Icc.mp hm
              rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos m), mul_one,
                Complex.norm_real, Real.norm_of_nonneg (hγ_bd (p ^ m)).1]
              by_cases hact : N₁ < p ^ m ∧ p ^ m ≤ N₃
              · have hpm_gt : x < ((p ^ m : ℕ) : ℝ) := (Nat.floor_lt hx_pos.le).mp hact.1
                have hlog_gt : Real.log x < Real.log ((p ^ m : ℕ) : ℝ) :=
                  Real.log_lt_log hx_pos hpm_gt
                have hpm_ge2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
                  (Nat.le_self_pow (by omega : m ≠ 0) p)
                have hbd := (hγ_bd (p ^ m)).2 hpm_ge2
                have hvm := ArithmeticFunction.vonMangoldt_le_log (n := p ^ m)
                have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
                  rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
                calc γ_n (p ^ m)
                    ≤ 1 * Real.log ((p ^ m : ℕ) : ℝ) /
                        ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m) := by
                      rw [← hsqp]
                      exact hbd.trans (div_le_div_of_nonneg_right
                        (mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                          hvm ArithmeticFunction.vonMangoldt_nonneg zero_le_one) (by positivity))
                  _ = (1 / Real.log ((p ^ m : ℕ) : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
                      field_simp [(hlogx.trans hlog_gt).ne',
                        (pow_pos (Real.sqrt_pos.mpr hp_pos) m).ne']
                  _ ≤ (1 / Real.log x) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) :=
                      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlogx hlog_gt.le)
                        (by positivity)
              · simp only [γ_n, hact, ↓reduceIte]; positivity
          _ = (1 / Real.log x) * ∑ m ∈ Finset.Icc 3 (p.log N₃),
                (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / Real.log x) * (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
              mul_le_mul_of_nonneg_left (sum_Icc_three_inv_sqrt_pow_le hp_pr.two_le) (by positivity)
          _ = (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      · have hemp : Finset.Icc 2 (p.log N₃) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        have := (hγ_bd (p ^ 2)).1
        positivity
    have hsum_p2 : ∑ p ∈ Nat.primesLE N₃, γ_n (p ^ 2) ≤ 36 / Real.log x := by
      set y_hi : ℝ := x ^ (3 / 2 : ℝ)
      have hy_hi_sq : y_hi ^ 2 = x ^ 3 := by
        dsimp [y_hi]
        rw [← Real.rpow_mul_natCast hx_pos.le, show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by
          push_cast; ring, Real.rpow_natCast]
      let P_sq := (Nat.primesBelow (⌊y_hi⌋₊ + 1)).filter (fun p : ℕ ↦ Real.sqrt x < (p : ℝ))
      have hsub_sq : ∑ p ∈ Nat.primesLE N₃, γ_n (p ^ 2) ≤
          ∑ p ∈ P_sq, (1 / (2 * Real.log x)) * (1 / (p : ℝ)) := by
        have hflt : ∑ p ∈ Nat.primesLE N₃, γ_n (p ^ 2) =
            ∑ p ∈ (Nat.primesLE N₃).filter (fun p ↦ N₁ < p ^ 2 ∧ p ^ 2 ≤ N₃), γ_n (p ^ 2) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs with h
          · rfl
          · simp [γ_n, h]
        rw [hflt]
        have hsub_set : (Nat.primesLE N₃).filter (fun p ↦ N₁ < p ^ 2 ∧ p ^ 2 ≤ N₃) ⊆ P_sq := by
          intro p hp
          obtain ⟨hp_mem, hp_gt, hp_le⟩ := Finset.mem_filter.mp hp
          have hp_pr := Nat.prime_of_mem_primesLE hp_mem
          have hx_lt_p2 : x < ((p ^ 2 : ℕ) : ℝ) := (Nat.floor_lt hx_pos.le).mp hp_gt
          have hp2_le_x3 : ((p ^ 2 : ℕ) : ℝ) ≤ y_hi ^ 2 :=
            ((Nat.cast_le.mpr hp_le).trans hN₃_le).trans_eq hy_hi_sq.symm
          have hp_gt_sq : Real.sqrt x < (p : ℝ) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg p)]
            exact Real.sqrt_lt_sqrt hx_pos.le (by simpa [Nat.cast_pow] using hx_lt_p2)
          have hp_le_y : (p : ℝ) ≤ y_hi := by
            have hy_pos : 0 ≤ y_hi := by dsimp [y_hi]; positivity
            nlinarith [show (p : ℝ) ^ 2 ≤ y_hi ^ 2 by simpa [Nat.cast_pow] using hp2_le_x3,
              Nat.cast_nonneg (α := ℝ) p, hy_pos]
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor hp_le_y), hp_pr⟩, hp_gt_sq⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_set
          (fun p _ _ ↦ (hγ_bd (p ^ 2)).1)).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        obtain ⟨hp_bel, hp_gt⟩ := Finset.mem_filter.mp hp
        have hp_pr := (Nat.mem_primesBelow.mp hp_bel).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hlogp_gt : Real.log x / 2 < Real.log (p : ℝ) := by
          have := Real.log_lt_log (Real.sqrt_pos.mpr hx_pos) hp_gt
          rwa [Real.log_sqrt hx_pos.le] at this
        have hbd := (hγ_bd (p ^ 2)).2 (by nlinarith [hp_pr.two_le])
        have hvm : ArithmeticFunction.vonMangoldt (p ^ 2) = Real.log (p : ℝ) :=
          (ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero).trans
            (ArithmeticFunction.vonMangoldt_apply_prime hp_pr)
        have hsq2 : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
          rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
        have hlogp2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; ring
        rw [hvm, hsq2, hlogp2] at hbd
        calc γ_n (p ^ 2)
            ≤ 1 * Real.log (p : ℝ) / ((2 * Real.log (p : ℝ)) ^ 2 * (p : ℝ)) := by
              refine hbd.trans (div_le_div_of_nonneg_right ?_ (by positivity))
              exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]) le_rfl
                (by positivity) zero_le_one
          _ = 1 / (4 * Real.log (p : ℝ) * (p : ℝ)) := by
              field_simp [(by linarith : 0 < Real.log (p : ℝ)).ne', hp_pos.ne']; ring
          _ ≤ (1 / (2 * Real.log x)) * (1 / (p : ℝ)) := by
              rw [one_div_mul_one_div]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc ∑ p ∈ Nat.primesLE N₃, γ_n (p ^ 2)
          ≤ (1 / (2 * Real.log x)) * ∑ p ∈ P_sq, (1 / (p : ℝ)) :=
            hsub_sq.trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (2 * Real.log x)) * 72 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq_ge2 : 2 ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.sqrt_le_sqrt (by linarith)
            have hsq_le_y : Real.sqrt x ≤ y_hi := by
              rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have hioc := AnalyticNumberTheory.sum_inv_primes_Ioc_le hsq_ge2 hsq_le_y
            have hl3 : Real.log (Real.log y_hi / Real.log (Real.sqrt x)) = Real.log 3 := by
              dsimp [y_hi]
              rw [Real.log_rpow hx_pos, Real.log_sqrt hx_pos.le]
              congr 1; field_simp [hlogx.ne']
            have h30 : 30 / Real.log (Real.sqrt x) ≤ 60 := by
              rw [Real.log_sqrt hx_pos.le, div_le_iff₀ (by linarith)]
              linarith
            dsimp [P_sq]; linarith
        _ = 36 / Real.log x := by ring
    have hsum_p3 : ∑ p ∈ Nat.primesLE N₃, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ Z32 := by
      have hterm_eq : ∀ p ∈ Nat.primesLE N₃,
          (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) = (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primesLE hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
          have : p - 1 + 1 = p := Nat.sub_add_cancel hp_pr.pos
          exact_mod_cast this
        rw [hp1, Real.rpow_neg hp_pos.le,
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow, one_div]
      rw [Finset.sum_congr rfl hterm_eq]
      have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE N₃) := by
        intro a ha b hb hab
        dsimp only at hab
        have := (Nat.prime_of_mem_primesLE ha).pos
        have := (Nat.prime_of_mem_primesLE hb).pos
        omega
      have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) hinj
      rw [← himg]
      exact (hhas32.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
        (hhas32.tsum_eq.le.trans (le_max_right _ _))
    calc ‖S_p2 t‖
        ≤ ∑ p ∈ Nat.primesLE N₃, ∑ m ∈ Finset.Icc 2 (p.log N₃),
            ‖(γ_n (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ p ∈ Nat.primesLE N₃,
            (γ_n (p ^ 2) + (4 / Real.log x) * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
          Finset.sum_le_sum hsplit_23
      _ = (∑ p ∈ Nat.primesLE N₃, γ_n (p ^ 2)) +
            (4 / Real.log x) * ∑ p ∈ Nat.primesLE N₃, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 36 / Real.log x + (4 / Real.log x) * Z32 :=
          add_le_add hsum_p2 (mul_le_mul_of_nonneg_left hsum_p3 (by positivity))
      _ = (36 + 4 * Z32) / Real.log x := by ring
  have hcSp1_pow : Continuous (fun t : ℝ ↦ ‖S_p1 t‖ ^ (2 * q)) :=
    ((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).norm).pow (2 * q)
  have hcLHS : Continuous (fun t : ℝ ↦
      |selbergCubicFullApprox x t - selbergRawPoly N₁ t| ^ (2 * q)) :=
    (((continuous_selbergCubicFullApprox x).sub (continuous_selbergRawPoly N₁)).abs).pow (2 * q)
  have hpt_pow : ∀ t : ℝ,
      |selbergCubicFullApprox x t - selbergRawPoly N₁ t| ^ (2 * q) ≤
        (4 : ℝ) ^ (2 * q) * (‖S_p1 t‖ ^ (2 * q) + (C_pt / Real.log x) ^ (2 * q)) := fun t ↦ by
    have h1 : |selbergCubicFullApprox x t - selbergRawPoly N₁ t| ≤
        ‖S_p1 t‖ + C_pt / Real.log x := by
      have hid : selbergCubicFullApprox x t - selbergRawPoly N₁ t = R_ramp t + R_tail t := by
        dsimp [R_tail]; ring
      rw [hid]
      have ha := abs_add_le (R_ramp t) (R_tail t)
      have hb := (hR_ramp_le t).trans (norm_add_le (S_p1 t) (S_p2 t))
      have hc := hSp2_pt t
      have hd := hR_tail_bd t
      have he : (36 + 4 * Z32) / Real.log x + 4 / Real.log x = C_pt / Real.log x := by
        dsimp [C_pt]; ring
      linarith
    have h2 := (pow_le_pow_left₀ (abs_nonneg _) h1 (2 * q)).trans
      (add_pow_le_two_pow_mul (norm_nonneg _) (by positivity) (2 * q))
    exact h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ zero_le_two (by norm_num) (2 * q)) (by positivity))
  have hcRHS : Continuous
      (fun t : ℝ ↦ ‖S_p1 t‖ ^ (2 * q) + (C_pt / Real.log x) ^ (2 * q)) :=
    hcSp1_pow.add continuous_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith : T ≤ 2 * T)
    (hcLHS.intervalIntegrable (μ := volume) T (2 * T))
    ((hcRHS.const_mul ((4 : ℝ) ^ (2 * q))).intervalIntegrable (μ := volume) T (2 * T))
    fun t _ ↦ hpt_pow t
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcSp1_pow.intervalIntegrable (μ := volume) T (2 * T))
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  calc (∫ t in T..(2 * T), |selbergCubicFullApprox x t - selbergRawPoly N₁ t| ^ (2 * q))
      ≤ (4 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * (36 : ℝ) ^ q * T / (Real.log x) ^ (2 * q) +
            (2 * T - T) * (C_pt / Real.log x) ^ (2 * q)) :=
        hint.trans (mul_le_mul_of_nonneg_left (add_le_add hSp1_int le_rfl) (by positivity))
    _ = (4 : ℝ) ^ (2 * q) * (9 * (q.factorial : ℝ) * (36 : ℝ) ^ q + C_pt ^ (2 * q)) *
          T / (Real.log x) ^ (2 * q) := by
        rw [div_pow]; field_simp [hlogx.ne']; ring
    _ ≤ C_q * T / (Real.log x) ^ (2 * q) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        dsimp [C_q]; linarith

end PaperLib.LSeries
