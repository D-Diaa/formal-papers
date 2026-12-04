module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.AdditiveTwist
import PaperLib.NumberTheory.Analytic.MoebiusDirichletSum.DavenportVaughan
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Davenport's Uniform Bound for Exponentially Twisted Möbius Sums

This module establishes Davenport's (1937) uniform estimate for the exponentially twisted
Möbius sum $\sum_{1 \le n \le x} \mu(n)\,e(n\alpha)$ over all real frequencies $\alpha \in
\mathbb{R}$ and all $x \ge 2$:

- **Davenport's uniform exponential-sum bound
  (`ArithmeticFunction.exists_norm_sum_moebius_stdExp_le`)**: for every $A > 0$, there exists a
  constant $C = C(A) > 0$ such that for all $x \ge 2$ and all $\alpha \in \mathbb{R}$,
  $\bigl\|\sum_{1 \le n \le x} \mu(n)\,e(n\alpha)\bigr\| \le C x (\log x)^{-A}$.
  The proof combines Dirichlet rational approximation at level $x / (\log x)^{B_0}$ with:
  - discrete Abel summation and `ArithmeticFunction.exists_norm_sum_moebius_stdExp_rat_le` when
    the denominator satisfies $q \le (\log x)^{B_0}$, and
  - Vaughan's bilinear dispersion estimate `ArithmeticFunction.norm_sum_moebius_stdExp_vaughan_le`
    when $(\log x)^{B_0} < q \le x / (\log x)^{B_0}$.

## Main declarations

- `ArithmeticFunction.exists_norm_sum_moebius_stdExp_le`
-/

open Complex Finset Real
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-! ### Elementary logarithmic and power utilities -/

private lemma log_rpow_le_rpow_of_ge {x K p : ℝ} (hK : 0 < K) (hp : 0 < p)
    (hx1 : 1 ≤ x) (hx : (2 * K / p) ^ (2 * K / p) ≤ x) :
    (Real.log x) ^ K ≤ x ^ p := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  set u : ℝ := p / (2 * K)
  have hu_pos : 0 < u := by positivity
  have hxu_pos : 0 < x ^ u := Real.rpow_pos_of_pos hx_pos u
  have hlog_xu : Real.log (x ^ u) ≤ x ^ u := by
    linarith [Real.log_le_sub_one_of_pos hxu_pos]
  rw [Real.log_rpow hx_pos] at hlog_xu
  have hlog_le : Real.log x ≤ (2 * K / p) * x ^ u := by
    have hmul := mul_le_mul_of_nonneg_left hlog_xu (by positivity : 0 ≤ 2 * K / p)
    have hid : (2 * K / p) * (u * Real.log x) = Real.log x := by
      dsimp [u]
      field_simp [hK.ne', hp.ne']
    linarith [mul_assoc (2 * K / p) u (Real.log x)]
  have hpow1 : (Real.log x) ^ K ≤ (2 * K / p) ^ K * x ^ (p / 2) := by
    have h1 := Real.rpow_le_rpow (Real.log_nonneg hx1) hlog_le hK.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx_pos.le] at h1
    have huk : u * K = p / 2 := by
      dsimp [u]
      field_simp [hK.ne']
    rwa [huk] at h1
  have hpow2 : (2 * K / p) ^ K ≤ x ^ (p / 2) := by
    have h1 := Real.rpow_le_rpow (by positivity) hx (by positivity : 0 ≤ p / 2)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hkp : (2 * K / p) * (p / 2) = K := by
      field_simp [hp.ne']
    rwa [hkp] at h1
  calc
    (Real.log x) ^ K ≤ (2 * K / p) ^ K * x ^ (p / 2) := hpow1
    _ ≤ x ^ (p / 2) * x ^ (p / 2) :=
        mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ p := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        ring

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [← Real.rpow_add hpos]
    norm_num


/-! ### Case 1: Major-arc regime via Abel summation and Siegel–Walfisz -/

private noncomputable def moebiusRatSum (n : ℕ) (a : ℤ) (q : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, (moebius m : ℂ) * CircleMethod.stdExp ((m : ℝ) * ((a : ℝ) / q))

private lemma moebiusRatSum_zero (a : ℤ) (q : ℕ) : moebiusRatSum 0 a q = 0 := by
  simp [moebiusRatSum]

private lemma moebiusRatSum_succ (n : ℕ) (a : ℤ) (q : ℕ) :
    moebiusRatSum (n + 1) a q - moebiusRatSum n a q =
      (moebius (n + 1) : ℂ) * CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * ((a : ℝ) / q)) := by
  simp only [moebiusRatSum]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

private lemma exp_one_bounds : (2.69 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2.72 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hb
  norm_num [Nat.factorial] at hb
  exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩

private lemma abel_summation_Icc (S : ℕ → ℂ) (hS0 : S 0 = 0) (g : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (S n - S (n - 1)) * g n =
      S M * g M + ∑ n ∈ Finset.Icc 1 (M - 1), S n * (g n - g (n + 1)) := by
  induction M with
  | zero => simp [hS0]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hS0]
    · have hIcc1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
      have hnot2 : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc1, Finset.sum_insert hnot1, ih, Nat.add_sub_cancel, hIcc2,
        Finset.sum_insert hnot2]
      ring

private lemma norm_moebiusRatSum_le_nat (n : ℕ) (a : ℤ) (q : ℕ) :
    ‖moebiusRatSum n a q‖ ≤ (n : ℝ) := by
  calc
    ‖moebiusRatSum n a q‖
      ≤ ∑ m ∈ Finset.Icc 1 n, ‖(moebius m : ℂ) * CircleMethod.stdExp ((m : ℝ) * ((a : ℝ) / q))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
        rw [norm_mul, Complex.norm_intCast, CircleMethod.norm_stdExp, mul_one]
        exact_mod_cast abs_moebius_le_one (n := m)
    _ = (n : ℝ) := by simp

private lemma norm_moebiusRatSum_eq_rat (n : ℕ) (a : ℤ) (q : ℕ) :
    ‖moebiusRatSum n a q‖ =
      ‖∑ m ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊,
        (moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (a : ℝ) / q))‖ := by
  rw [moebiusRatSum, Nat.floor_natCast]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [CircleMethod.stdExp_def, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_intCast, mul_div_assoc]

private lemma davenport_major_case_bound {A B₀ B₁ C_sw x α : ℝ} {q : ℕ} {a : ℤ}
    (hA : 0 < A) (hC_sw : 0 < C_sw) (hx16 : 16 ≤ x)
    (hlog_pow : (2 : ℝ) ^ B₀ ≤ (1 / 2 : ℝ) * Real.log x)
    (hB₀_pos : 0 < B₀) (hAB : A ≤ B₁ - B₀) (hQ_bd : (Real.log x) ^ (B₀ + A) ≤ x)
    (hSW : ∀ (y : ℝ), 2 ≤ y → ∀ (q' : ℕ), 1 ≤ q' → (q' : ℝ) ≤ (Real.log y) ^ (B₀ + 1) →
      ∀ (a' : ℤ), ‖∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
        (moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (a' : ℝ) / q'))‖ ≤
          C_sw * y * (Real.log y) ^ (-B₁))
    (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ (Real.log x) ^ B₀)
    (happrox : |α - (a : ℝ) / q| ≤ (Real.log x) ^ B₀ / ((q : ℝ) * x)) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      ((2 * Real.pi + 1) * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi) * x * (Real.log x) ^ (-A) := by
  set Q : ℝ := (Real.log x) ^ B₀
  set β : ℝ := α - (a : ℝ) / q
  set M : ℕ := ⌊x⌋₊
  set K : ℕ := ⌊Real.sqrt x⌋₊
  have hx_pos : 0 < x := by linarith
  have hB₁_pos : 0 < B₁ := by linarith
  have hlogx_gt2 : 2 ≤ Real.log x := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ B₀ := Real.one_le_rpow one_le_two hB₀_pos.le
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos hlogx_pos B₀
  have hβ_bd : |β| ≤ Q / x := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    refine happrox.trans ?_
    exact div_le_div_of_nonneg_left hQ_pos.le hx_pos (le_mul_of_one_le_left hx_pos.le hq1)
  have hrew : ∑ n ∈ Finset.Icc 1 M, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ n ∈ Finset.Icc 1 M,
        (moebiusRatSum n a q - moebiusRatSum (n - 1) a q) * CircleMethod.stdExp ((n : ℝ) * β) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.1
    rw [add_comm 1 m, Nat.add_sub_cancel, moebiusRatSum_succ, mul_assoc, ← CircleMethod.stdExp_add]
    congr 2
    dsimp [β]
    ring
  rw [hrew, abel_summation_Icc (fun n ↦ moebiusRatSum n a q) (moebiusRatSum_zero a q)
    (fun n ↦ CircleMethod.stdExp ((n : ℝ) * β)) M]
  have hsqrt4 : 4 ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_lt_M : Real.sqrt x < (M : ℝ) := by
    have h1 : Real.sqrt x * (Real.sqrt x - 1) ≥ 4 * 3 := by nlinarith
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have h2 : Real.sqrt x < x - 1 := by nlinarith
    exact h2.trans (Nat.sub_one_lt_floor x)
  have hK_lt_M : K < M := by
    exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg x)).trans_lt hsqrt_lt_M
  have hS_bd : ∀ n : ℕ, Real.sqrt x < (n : ℝ) → (n : ℝ) ≤ x →
      ‖moebiusRatSum n a q‖ ≤ C_sw * (2 : ℝ) ^ B₁ * (n : ℝ) * (Real.log x) ^ (-B₁) := by
    intro n hn_gt hn_le
    have hn2 : (2 : ℝ) ≤ n := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlogn_lo : (1 / 2 : ℝ) * Real.log x ≤ Real.log n := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.log n :=
        Real.log_le_log (by linarith) hn_gt.le
      rwa [Real.log_sqrt hx_pos.le, div_eq_mul_inv, mul_comm, inv_eq_one_div] at h1
    have hlogn_pos : 0 < Real.log n := by linarith
    have hq_n : (q : ℝ) ≤ (Real.log n) ^ (B₀ + 1) := by
      have h2B : (2 : ℝ) ^ B₀ ≤ Real.log n := hlog_pow.trans hlogn_lo
      have h1 : Q ≤ (2 * Real.log n) ^ B₀ :=
        Real.rpow_le_rpow hlogx_pos.le (by linarith) hB₀_pos.le
      rw [Real.mul_rpow zero_le_two hlogn_pos.le] at h1
      calc
        (q : ℝ) ≤ Q := hqQ
        _ ≤ (2 : ℝ) ^ B₀ * (Real.log n) ^ B₀ := h1
        _ ≤ Real.log n * (Real.log n) ^ B₀ :=
            mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hlogn_pos.le _)
        _ = (Real.log n) ^ (B₀ + 1) := by
            nth_rw 1 [← Real.rpow_one (Real.log n)]
            rw [← Real.rpow_add hlogn_pos, add_comm]
    have hsw := hSW (n : ℝ) hn2 q hq hq_n a
    rw [← norm_moebiusRatSum_eq_rat] at hsw
    have hlog_cmp : (Real.log n) ^ (-B₁) ≤ (2 : ℝ) ^ B₁ * (Real.log x) ^ (-B₁) := by
      rw [Real.rpow_neg hlogn_pos.le, Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos hlogn_pos _),
        ← Real.mul_rpow hlogn_pos.le zero_le_two]
      exact Real.rpow_le_rpow hlogx_pos.le (by linarith) hB₁_pos.le
    calc
      ‖moebiusRatSum n a q‖ ≤ C_sw * (n : ℝ) * (Real.log n) ^ (-B₁) := hsw
      _ ≤ C_sw * (n : ℝ) * ((2 : ℝ) ^ B₁ * (Real.log x) ^ (-B₁)) :=
          mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
      _ = C_sw * (2 : ℝ) ^ B₁ * (n : ℝ) * (Real.log x) ^ (-B₁) := by ring
  have hM_bd : ‖moebiusRatSum M a q * CircleMethod.stdExp ((M : ℝ) * β)‖ ≤
      C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-A) := by
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    have hM_le : (M : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have h1 := hS_bd M hsqrt_lt_M hM_le
    have hlog_cmp : (Real.log x) ^ (-B₁) ≤ (Real.log x) ^ (-A) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      linarith
    calc
      ‖moebiusRatSum M a q‖ ≤ C_sw * (2 : ℝ) ^ B₁ * (M : ℝ) * (Real.log x) ^ (-B₁) := h1
      _ ≤ C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-A) := by
          gcongr
  have hdiff_bd : ∀ n : ℕ, ‖CircleMethod.stdExp ((n : ℝ) * β) -
      CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * (Q / x) := fun n ↦ by
    refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
    have hsub : (n : ℝ) * β - ((n + 1 : ℕ) : ℝ) * β = -β := by push_cast; ring
    rw [hsub, abs_neg]
    exact mul_le_mul_of_nonneg_left hβ_bd (by positivity)
  have hsplit : Finset.Icc 1 (M - 1) = Finset.Icc 1 K ∪ Finset.Ioc K (M - 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Ioc K (M - 1)) := by
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_Icc] at hn₁
    rw [Finset.mem_Ioc] at hn₂
    omega
  have hsum_lo : ∑ n ∈ Finset.Icc 1 K, ‖moebiusRatSum n a q‖ ≤ x := by
    calc
      ∑ n ∈ Finset.Icc 1 K, ‖moebiusRatSum n a q‖
        ≤ ∑ n ∈ Finset.Icc 1 K, (n : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ norm_moebiusRatSum_le_nat n a q
      _ ≤ ∑ _n ∈ Finset.Icc 1 K, Real.sqrt x := Finset.sum_le_sum fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (Real.sqrt_nonneg x))
      _ = (K : ℝ) * Real.sqrt x := by simp
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg x)) (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hsum_hi : ∑ n ∈ Finset.Ioc K (M - 1), ‖moebiusRatSum n a q‖ ≤
      C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁) := by
    have hterm : ∀ n ∈ Finset.Ioc K (M - 1),
        ‖moebiusRatSum n a q‖ ≤ C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-B₁) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn_gt : Real.sqrt x < (n : ℝ) :=
        (Nat.lt_floor_add_one (Real.sqrt x)).trans_le (by exact_mod_cast hn.1)
      have hn_le : (n : ℝ) ≤ x :=
        (Nat.cast_le.mpr (hn.2.trans (Nat.sub_le M 1))).trans (Nat.floor_le hx_pos.le)
      refine (hS_bd n hn_gt hn_le).trans ?_
      gcongr
    have hcard : ((Finset.Ioc K (M - 1)).card : ℝ) ≤ x := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (by omega : M - 1 - K ≤ M)).trans (Nat.floor_le hx_pos.le)
    calc
      ∑ n ∈ Finset.Ioc K (M - 1), ‖moebiusRatSum n a q‖
        ≤ ∑ _n ∈ Finset.Ioc K (M - 1), (C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-B₁)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc K (M - 1)).card : ℝ) *
            (C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-B₁)) := by simp
      _ ≤ x * (C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-B₁)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁) := by ring
  have htail1 : 2 * Real.pi * (Q / x) * x ≤ 2 * Real.pi * x * (Real.log x) ^ (-A) := by
    have hQ_le : Q ≤ x * (Real.log x) ^ (-A) := by
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
      dsimp [Q]
      rwa [← Real.rpow_add hlogx_pos]
    calc
      2 * Real.pi * (Q / x) * x = 2 * Real.pi * Q := by field_simp [hx_pos.ne']
      _ ≤ 2 * Real.pi * (x * (Real.log x) ^ (-A)) :=
          mul_le_mul_of_nonneg_left hQ_le (by positivity)
      _ = 2 * Real.pi * x * (Real.log x) ^ (-A) := by ring
  have htail2 : 2 * Real.pi * (Q / x) * (C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁)) ≤
      2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-A) := by
    have heq : 2 * Real.pi * (Q / x) * (C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁)) =
        2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (B₀ - B₁) := by
      dsimp [Q]
      rw [sub_eq_add_neg, Real.rpow_add hlogx_pos]
      field_simp [hx_pos.ne']
    rw [heq]
    have hpow : (Real.log x) ^ (B₀ - B₁) ≤ (Real.log x) ^ (-A) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    gcongr
  have hsum_all :
      ‖∑ n ∈ Finset.Icc 1 (M - 1), moebiusRatSum n a q *
          (CircleMethod.stdExp ((n : ℝ) * β) -
            CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ ≤
        (2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi) * x * (Real.log x) ^ (-A) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 (M - 1), _‖
        ≤ ∑ n ∈ Finset.Icc 1 (M - 1),
            ‖moebiusRatSum n a q * (CircleMethod.stdExp ((n : ℝ) * β) -
              CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (M - 1), 2 * Real.pi * (Q / x) * ‖moebiusRatSum n a q‖ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, mul_comm (2 * Real.pi * (Q / x))]
          exact mul_le_mul_of_nonneg_left (hdiff_bd n) (norm_nonneg _)
      _ = 2 * Real.pi * (Q / x) * ∑ n ∈ Finset.Icc 1 (M - 1), ‖moebiusRatSum n a q‖ :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * Real.pi * (Q / x) * (∑ n ∈ Finset.Icc 1 K, ‖moebiusRatSum n a q‖ +
            ∑ n ∈ Finset.Ioc K (M - 1), ‖moebiusRatSum n a q‖) := by
          rw [hsplit, Finset.sum_union hdisj]
      _ ≤ 2 * Real.pi * (Q / x) *
            (x + C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁)) := by
          gcongr
      _ = 2 * Real.pi * (Q / x) * x +
            2 * Real.pi * (Q / x) * (C_sw * (2 : ℝ) ^ B₁ * x ^ 2 * (Real.log x) ^ (-B₁)) := by
          ring
      _ ≤ 2 * Real.pi * x * (Real.log x) ^ (-A) +
            2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-A) := by linarith
      _ = (2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi) * x * (Real.log x) ^ (-A) := by ring
  calc
    ‖moebiusRatSum M a q * CircleMethod.stdExp ((M : ℝ) * β) +
        ∑ n ∈ Finset.Icc 1 (M - 1), moebiusRatSum n a q *
          (CircleMethod.stdExp ((n : ℝ) * β) -
            CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖
      ≤ ‖moebiusRatSum M a q * CircleMethod.stdExp ((M : ℝ) * β)‖ +
          ‖∑ n ∈ Finset.Icc 1 (M - 1), moebiusRatSum n a q *
            (CircleMethod.stdExp ((n : ℝ) * β) -
              CircleMethod.stdExp (((n + 1 : ℕ) : ℝ) * β))‖ := norm_add_le _ _
    _ ≤ C_sw * (2 : ℝ) ^ B₁ * x * (Real.log x) ^ (-A) +
          (2 * Real.pi * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi) * x * (Real.log x) ^ (-A) :=
        add_le_add hM_bd hsum_all
    _ = ((2 * Real.pi + 1) * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi) * x * (Real.log x) ^ (-A) := by
        ring


/-! ### Case 2: Minor-arc regime via Vaughan bilinear dispersion -/

private lemma davenport_minor_case_bound {A B₀ x α : ℝ} {q : ℕ} {a : ℤ}
    (hx16 : 16 ≤ x) (hB₀_ge : 2 * max A 1 + 10 ≤ B₀)
    (hQ2 : (Real.log x) ^ (2 * B₀) ≤ x ^ (1 / 8 : ℝ))
    (hQ_ge1 : 1 ≤ (Real.log x) ^ B₀) (hq : 1 ≤ q) (hqQ : (Real.log x) ^ B₀ < (q : ℝ))
    (hqxQ : (q : ℝ) ≤ x / (Real.log x) ^ B₀) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      7008 * x * (Real.log x) ^ (-A) := by
  set Q : ℝ := (Real.log x) ^ B₀
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by positivity
  have hlogx1 : 1 ≤ Real.log x := by
    by_contra! hlt
    have hx_lt_e : x < Real.exp 1 := (Real.log_lt_iff_lt_exp hx_pos).mp hlt
    have he_lt : Real.exp 1 < 3 := by linarith [exp_one_bounds.2]
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hqx : (q : ℝ) ≤ x := hqxQ.trans (div_le_self hx_pos.le hQ_ge1)
  have hvg := norm_sum_moebius_stdExp_vaughan_le hx2 hq hqx hcop hα
  have hQ_pos : 0 < Q := by linarith
  have hT_bd : x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (7 / 8 : ℝ) +
      x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * x * Q ^ (-(1 / 2 : ℝ)) := by
    have ht1 : x * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x * Q ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hQ_pos hqQ.le (by norm_num)) hx_pos.le
    have ht2 : x ^ (7 / 8 : ℝ) ≤ x * Q ^ (-(1 / 2 : ℝ)) := by
      have hx18 : x ^ (-(1 / 8 : ℝ)) ≤ Q ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg hQ_pos.le, ← one_div, ← one_div]
        refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hQ_pos _) ?_
        simpa only [show (2 : ℝ) * B₀ = B₀ * 2 by ring, Real.rpow_mul hlogx_pos.le] using hQ2
      have hQ_le : Q ^ (-2 : ℝ) ≤ Q ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hx18_eq : x ^ (7 / 8 : ℝ) = x * x ^ (-(1 / 8 : ℝ)) := by
        calc
          x ^ (7 / 8 : ℝ) = x ^ ((1 : ℝ) + -(1 / 8 : ℝ)) := by congr 1; norm_num
          _ = x ^ (1 : ℝ) * x ^ (-(1 / 8 : ℝ)) := Real.rpow_add hx_pos _ _
          _ = x * x ^ (-(1 / 8 : ℝ)) := by rw [Real.rpow_one]
      rw [hx18_eq]
      exact mul_le_mul_of_nonneg_left (hx18.trans hQ_le) hx_pos.le
    have ht3 : x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ x * Q ^ (-(1 / 2 : ℝ)) := by
      have hq12 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (x / Q) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg q) hqxQ (by norm_num)
      calc
        x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) * (x / Q) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hq12 (by positivity)
        _ = (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hx_pos.le hQ_pos.le, Real.rpow_neg hQ_pos.le, div_eq_mul_inv]
          ring
        _ = x * Q ^ (-(1 / 2 : ℝ)) := by rw [rpow_half_mul_self hx_pos.le]
    linarith
  have hlog_bd : (1 + Real.log x) ^ 4 * Q ^ (-(1 / 2 : ℝ)) ≤ 16 * (Real.log x) ^ (-A) := by
    have hL_le : 1 + Real.log x ≤ 2 * Real.log x := by linarith
    have hL4 : (1 + Real.log x) ^ 4 ≤ 16 * (Real.log x) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hL_le 4
      linarith [show (2 * Real.log x) ^ 4 = 16 * (Real.log x) ^ 4 by ring]
    have hQ_eq : Q ^ (-(1 / 2 : ℝ)) = (Real.log x) ^ (-B₀ / 2) := by
      dsimp [Q]
      rw [← Real.rpow_mul hlogx_pos.le]
      congr 1; ring
    have hprod : (Real.log x) ^ 4 * Q ^ (-(1 / 2 : ℝ)) = (Real.log x) ^ (4 - B₀ / 2) := by
      rw [hQ_eq, ← Real.rpow_natCast (Real.log x) 4, ← Real.rpow_add hlogx_pos]
      congr 1; ring
    have hexp_le : (Real.log x) ^ (4 - B₀ / 2) ≤ (Real.log x) ^ (-A) := by
      apply Real.rpow_le_rpow_of_exponent_le hlogx1
      have : max A 1 ≥ A := le_max_left _ _
      linarith
    calc
      (1 + Real.log x) ^ 4 * Q ^ (-(1 / 2 : ℝ))
        ≤ (16 * (Real.log x) ^ 4) * Q ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hL4 (Real.rpow_nonneg hQ_pos.le _)
      _ = 16 * ((Real.log x) ^ 4 * Q ^ (-(1 / 2 : ℝ))) := mul_assoc _ _ _
      _ = 16 * (Real.log x) ^ (4 - B₀ / 2) := by rw [hprod]
      _ ≤ 16 * (Real.log x) ^ (-A) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
      ≤ 146 * (1 + Real.log x) ^ 4 *
          (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (7 / 8 : ℝ) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := hvg
    _ ≤ 146 * (1 + Real.log x) ^ 4 * (3 * x * Q ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hT_bd (by positivity)
    _ = 438 * x * ((1 + Real.log x) ^ 4 * Q ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ 438 * x * (16 * (Real.log x) ^ (-A)) :=
        mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    _ = 7008 * x * (Real.log x) ^ (-A) := by ring

/-! ### Main theorem -/

/-- **Davenport's uniform exponential-sum bound for the Möbius function.**
For every $A > 0$, there exists a constant $C > 0$ such that for all real $x \ge 2$ and all real
frequencies $\alpha \in \mathbb{R}$,
$\bigl\|\sum_{1 \le n \le x} \mu(n)\,e(n\alpha)\bigr\| \le C\,x\,(\log x)^{-A}$. -/
public theorem exists_norm_sum_moebius_stdExp_le (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (x : ℝ), 2 ≤ x → ∀ (α : ℝ),
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
        C * x * (Real.log x) ^ (-A) := by
  set B₀ : ℝ := 2 * max A 1 + 10
  set B₁ : ℝ := B₀ + max A 1 + 4
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
  obtain ⟨C_sw, hC_sw, hSW⟩ :=
    exists_norm_sum_moebius_stdExp_rat_le (B₀ + 1) B₁ (by positivity) hB₁_pos
  set X₀ : ℝ := max (max 16 (Real.exp (2 * (2 : ℝ) ^ B₀))) ((32 * B₀) ^ (32 * B₀))
  have hX₀_ge16 : 16 ≤ X₀ := (le_max_left 16 _).trans (le_max_left _ _)
  have hX₀_gt1 : 1 < X₀ := by linarith
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos hX₀_gt1
  set C_small : ℝ := (Real.log X₀) ^ A
  set C_maj : ℝ := (2 * Real.pi + 1) * C_sw * (2 : ℝ) ^ B₁ + 2 * Real.pi
  set C_min : ℝ := 7008
  set C : ℝ := max C_small (max C_maj C_min)
  have hC_pos : 0 < C := by
    have : 0 < C_min := by norm_num
    exact lt_max_of_lt_right (lt_max_of_lt_right this)
  refine ⟨C, hC_pos, fun x hx α ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : x < X₀
  · have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤ x := by
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖(moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_intCast, CircleMethod.norm_stdExp, mul_one]
            exact_mod_cast abs_moebius_le_one (n := n)
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le hx_pos.le
    have hpow : (1 : ℝ) ≤ C_small * (Real.log x) ^ (-A) := by
      dsimp [C_small]
      rw [Real.rpow_neg hlogx_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hlogx_pos A)]
      exact Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hx_pos hsmall.le) hA.le
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ) * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ x := htriv
      _ ≤ x * (C_small * (Real.log x) ^ (-A)) := le_mul_of_one_le_right hx_pos.le hpow
      _ = C_small * x * (Real.log x) ^ (-A) := by ring
      _ ≤ C * x * (Real.log x) ^ (-A) := by
          gcongr
          exact le_max_left _ _
  · push Not at hsmall
    have hx16 : 16 ≤ x := hX₀_ge16.trans hsmall
    have hx1 : 1 ≤ x := by linarith
    have hexp_le : Real.exp (2 * (2 : ℝ) ^ B₀) ≤ x :=
      ((le_max_right 16 _).trans (le_max_left _ _)).trans hsmall
    have hlog_pow : (2 : ℝ) ^ B₀ ≤ (1 / 2 : ℝ) * Real.log x := by
      have h1 : 2 * (2 : ℝ) ^ B₀ ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hexp_le
      linarith
    have hlog1 : 1 ≤ Real.log x := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B₀ := Real.one_le_rpow one_le_two hB₀_pos.le
      linarith
    have h32_le : (32 * B₀) ^ (32 * B₀) ≤ x := (le_max_right _ _).trans hsmall
    have hQ2 : (Real.log x) ^ (2 * B₀) ≤ x ^ (1 / 8 : ℝ) := by
      have hK : 0 < 2 * B₀ := by positivity
      have hp : (0 : ℝ) < 1 / 8 := by norm_num
      have hconst : 2 * (2 * B₀) / (1 / 8 : ℝ) = 32 * B₀ := by ring
      rw [← hconst] at h32_le
      exact log_rpow_le_rpow_of_ge hK hp hx1 h32_le
    set Q : ℝ := (Real.log x) ^ B₀
    have hQ_ge1 : 1 ≤ Q := Real.one_le_rpow hlog1 hB₀_pos.le
    have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ_ge1
    have hQ_le_Q2 : Q ≤ Q ^ 2 := by nlinarith
    have hx18_le : x ^ (1 / 8 : ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
    have hQ2_eq : (Real.log x) ^ (2 * B₀) = Q ^ 2 := by
      dsimp [Q]
      rw [← Real.rpow_natCast ((Real.log x) ^ B₀) 2, ← Real.rpow_mul hlogx_pos.le]
      congr 1; ring
    have hQ_le_x : Q ≤ x := hQ_le_Q2.trans ((hQ2_eq ▸ hQ2).trans hx18_le)
    have hxQ_ge1 : 1 ≤ x / Q := (one_le_div hQ_pos).mpr hQ_le_x
    have hQ_bd : (Real.log x) ^ (B₀ + A) ≤ x := by
      have hBA : B₀ + A ≤ 2 * B₀ := by
        have : A ≤ max A 1 := le_max_left _ _
        dsimp [B₀]; linarith
      have h1 : (Real.log x) ^ (B₀ + A) ≤ (Real.log x) ^ (2 * B₀) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 hBA
      exact h1.trans (hQ2.trans hx18_le)
    set N : ℕ := ⌊x / Q⌋₊
    have hN_pos : 0 < N := Nat.floor_pos.mpr hxQ_ge1
    obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN_pos
    set q : ℕ := r.den
    set a : ℤ := r.num
    have hq : 1 ≤ q := r.pos
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hcop : IsCoprime a (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
    have hqxQ : (q : ℝ) ≤ x / Q := (Nat.cast_le.mpr hr_den).trans (Nat.floor_le (by positivity))
    have happrox : |α - (a : ℝ) / q| ≤ Q / ((q : ℝ) * x) := by
      have hr_eq : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast (Rat.num_div_den r).symm
      rw [← hr_eq]
      have h1 : x / Q ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one (x / Q)).le
      have h2 : (q : ℝ) * (x / Q) ≤ ((N : ℝ) + 1) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hq_pos.le |>.trans_eq (mul_comm _ _)
      have h3 : 1 / (((N : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * (x / Q)) :=
        one_div_le_one_div_of_le (by positivity) h2
      have h4 : 1 / ((q : ℝ) * (x / Q)) = Q / ((q : ℝ) * x) := by
        field_simp [hq_pos.ne', hQ_pos.ne', hx_pos.ne']
      exact hr_approx.trans (h3.trans_eq h4)
    rcases le_or_gt (q : ℝ) Q with hqQ | hqQ
    · refine (davenport_major_case_bound hA hC_sw hx16 hlog_pow hB₀_pos
        (by dsimp [B₁]; linarith [le_max_left A 1]) hQ_bd hSW hq hqQ happrox).trans ?_
      change C_maj * x * (Real.log x) ^ (-A) ≤ C * x * (Real.log x) ^ (-A)
      gcongr
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have happrox2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
        refine happrox.trans ?_
        have hmul : (q : ℝ) ^ 2 ≤ (q : ℝ) * (x / Q) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hqxQ hq_pos.le
        have h1 : 1 / ((q : ℝ) * (x / Q)) ≤ 1 / (q : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) hmul
        have h2 : Q / ((q : ℝ) * x) = 1 / ((q : ℝ) * (x / Q)) := by
          field_simp [hq_pos.ne', hQ_pos.ne', hx_pos.ne']
        rwa [← h2] at h1
      refine (davenport_minor_case_bound hx16 le_rfl (hQ2_eq ▸ hQ2) hQ_ge1 hq hqQ hqxQ
        hcop happrox2).trans ?_
      change C_min * x * (Real.log x) ^ (-A) ≤ C * x * (Real.log x) ^ (-A)
      gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end ArithmeticFunction
