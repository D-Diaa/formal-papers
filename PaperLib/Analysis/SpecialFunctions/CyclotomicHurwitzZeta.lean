module

public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cyclotomic Hurwitz Zeta Function

This module defines and develops the cyclotomic Hurwitz zeta function
$$\zeta_{\mathrm{cyc}}(p, x, b) = \lim_{N \to \infty} \sum_{n=1}^N \frac{x^n}{(n + b)^p}$$
for $p \ge 1$, $\|x\| \le 1$ with $(p, x) \neq (1, 1)$, and $b \notin \{-1, -2, \dots\}$:
1. `Complex.cyclotomicHurwitzZetaPartial` and `Complex.cyclotomicHurwitzZeta`: ordered partial sums,
   base values, recursion, and limit definition.
2. `Complex.tendsto_cyclotomicHurwitzZetaPartial`, `Complex.summable_cyclotomicHurwitzZeta_term`,
   `Complex.hasSum_cyclotomicHurwitzZeta`, and `Complex.cyclotomicHurwitzZeta_eq_tsum`: uniform
   convergence on closed balls (via Abel summation when $p = 1$, $\|x\| = 1$, $x \neq 1$, and
   Weierstrass M-test otherwise) and unconditional series identities.
3. `Complex.cyclotomicHurwitzZeta_one_eq_neg_log_one_sub`: Abel's limit
   $\zeta_{\mathrm{cyc}}(1, x, 0) = -\log(1 - x)$ on the punctured closed unit disk.
4. `Complex.cyclotomicHurwitzZeta_one_eq_multiplePolylog` and
   `Complex.not_cyclotomicHurwitzZeta_one_neg_one_eq_multiplePolylog`: exact bridge to
   `MultipleZeta.multiplePolylog` in the region of absolute convergence and explicit counterexample
   at $(p, x) = (1, -1)$ where the unconditional `tsum` vanishes.
5. `Complex.analyticAt_cyclotomicHurwitzZeta`, `Complex.hasDerivAt_cyclotomicHurwitzZeta`,
   `Complex.iteratedDeriv_cyclotomicHurwitzZeta`, and
   `Complex.iteratedDeriv_cyclotomicHurwitzZeta_one_sub`: holomorphicity and arbitrary-order
   complex derivatives with respect to $b$.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped Interval

namespace Complex

/-- Partial sum $\sum_{n=1}^N \frac{x^n}{(n + b)^p}$ of the cyclotomic Hurwitz zeta function. -/
def cyclotomicHurwitzZetaPartial (p : ℕ) (x b : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, x ^ n / ((n : ℂ) + b) ^ p

/-- Definitional unfolding of `Complex.cyclotomicHurwitzZetaPartial`. -/
theorem cyclotomicHurwitzZetaPartial_def (p : ℕ) (x b : ℂ) (N : ℕ) :
    cyclotomicHurwitzZetaPartial p x b N =
      ∑ n ∈ Finset.Icc 1 N, x ^ n / ((n : ℂ) + b) ^ p := rfl

/-- At $N = 0$, `cyclotomicHurwitzZetaPartial` vanishes. -/
@[simp, grind =]
theorem cyclotomicHurwitzZetaPartial_zero (p : ℕ) (x b : ℂ) :
    cyclotomicHurwitzZetaPartial p x b 0 = 0 := by simp [cyclotomicHurwitzZetaPartial_def]

/-- Inductive step for `cyclotomicHurwitzZetaPartial`. -/
@[simp, grind =]
theorem cyclotomicHurwitzZetaPartial_succ (p : ℕ) (x b : ℂ) (N : ℕ) :
    cyclotomicHurwitzZetaPartial p x b (N + 1) =
      cyclotomicHurwitzZetaPartial p x b N + x ^ (N + 1) / ((N + 1 : ℂ) + b) ^ p := by
  rw [cyclotomicHurwitzZetaPartial_def, cyclotomicHurwitzZetaPartial_def,
    ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ N + 1),
    Finset.sum_insert (by simp), add_comm]
  push_cast; rfl

/-- At $x = 0$, `cyclotomicHurwitzZetaPartial` vanishes identically. -/
@[simp, grind =]
theorem cyclotomicHurwitzZetaPartial_zero_left (p : ℕ) (b : ℂ) (N : ℕ) :
    cyclotomicHurwitzZetaPartial p 0 b N = 0 := by
  rw [cyclotomicHurwitzZetaPartial_def]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega), zero_div]

/-- Expression of `cyclotomicHurwitzZetaPartial p x b N` as a `Finset.range N` sum. -/
theorem cyclotomicHurwitzZetaPartial_eq_sum_range (p : ℕ) (x b : ℂ) (N : ℕ) :
    cyclotomicHurwitzZetaPartial p x b N =
      ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k + 1 : ℂ) + b) ^ p := by
  induction N with
  | zero => simp
  | succ N ih => rw [cyclotomicHurwitzZetaPartial_succ, Finset.sum_range_succ, ih]

/-- Cyclotomic Hurwitz zeta function
$\zeta_{\mathrm{cyc}}(p, x, b) = \lim_{N \to \infty} \sum_{n=1}^N \frac{x^n}{(n + b)^p}$. -/
noncomputable def cyclotomicHurwitzZeta (p : ℕ) (x b : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (cyclotomicHurwitzZetaPartial p x b)

/-- Definitional unfolding of `Complex.cyclotomicHurwitzZeta`. -/
theorem cyclotomicHurwitzZeta_def (p : ℕ) (x b : ℂ) :
    cyclotomicHurwitzZeta p x b =
      Filter.limUnder Filter.atTop (cyclotomicHurwitzZetaPartial p x b) := rfl

/-- At $x = 0$, `cyclotomicHurwitzZeta` vanishes identically. -/
@[simp, grind =]
theorem cyclotomicHurwitzZeta_zero_left (p : ℕ) (b : ℂ) :
    cyclotomicHurwitzZeta p 0 b = 0 := by
  rw [cyclotomicHurwitzZeta_def, show cyclotomicHurwitzZetaPartial p 0 b = fun _ ↦ 0 from
    funext (cyclotomicHurwitzZetaPartial_zero_left p b)]
  exact tendsto_const_nhds.limUnder_eq

private lemma sum_Icc_sub_one_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E)
    {M N : ℕ} (_hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, f n = ∑ n ∈ Finset.Icc M (N - 1), f n + f N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [Nat.add_sub_cancel, ← Finset.insert_Icc_right_eq_Icc_add_one hMN,
    Finset.sum_insert (by simp), add_comm]

private lemma cyclotomicHurwitzZetaPartial_sub_eq_Icc (p : ℕ) (x b : ℂ) {M N : ℕ} (hMN : M ≤ N) :
    cyclotomicHurwitzZetaPartial p x b N - cyclotomicHurwitzZetaPartial p x b M =
      ∑ n ∈ Finset.Icc (M + 1) N, x ^ n / ((n : ℂ) + b) ^ p := by
  induction N, hMN using Nat.le_induction with
  | base => simp [Finset.Icc_eq_empty_of_lt]
  | succ N _ ih =>
    rw [cyclotomicHurwitzZetaPartial_succ,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : M + 1 ≤ N + 1),
      Finset.sum_insert (by simp), ← ih]
    push_cast; ring

private lemma abel_summation_Icc (u a : ℕ → ℂ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M N, u n * a n =
      (∑ k ∈ Finset.Icc 1 N, u k) * a N - (∑ k ∈ Finset.Icc 1 (M - 1), u k) * a M +
        ∑ n ∈ Finset.Icc M (N - 1), (∑ k ∈ Finset.Icc 1 n, u k) * (a n - a (n + 1)) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (Nat.sub_lt (by omega) zero_lt_one),
      Finset.sum_empty, add_zero, sum_Icc_sub_one_succ u (le_refl 1) hM]
    ring
  | succ N hMN ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : M ≤ N + 1),
      Finset.sum_insert (by simp), ih,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ N + 1),
      Finset.sum_insert (by simp), show N + 1 - 1 = N by omega, sum_Icc_sub_one_succ _ hM hMN]
    ring

private lemma norm_sum_Icc_pow_le {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, x ^ k‖ ≤ 2 / ‖1 - x‖ := by
  have hgeom : (1 - x) * ∑ k ∈ Finset.Icc 1 N, x ^ k = x - x ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ N + 1),
        Finset.sum_insert (by simp), mul_add, ih]
      ring
  rw [le_div_iff₀' (norm_pos_iff.mpr (sub_ne_zero.mpr hx1.symm)), ← norm_mul, hgeom]
  calc ‖x - x ^ (N + 1)‖ ≤ ‖x‖ + ‖x‖ ^ (N + 1) := (norm_sub_le _ _).trans_eq (by rw [norm_pow])
    _ ≤ 1 + 1 := add_le_add hx (pow_le_one₀ (norm_nonneg x) hx)
    _ = 2 := by norm_num

private lemma sum_Icc_one_div_mul_succ {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Icc M (N - 1), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
      1 / (M : ℝ) - 1 / (N : ℝ) := by
  induction N, hMN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (Nat.sub_lt (by omega) zero_lt_one), Finset.sum_empty, sub_self]
  | succ N hMN ih =>
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show N + 1 - 1 = N by omega, sum_Icc_sub_one_succ _ hM hMN, ih]
    push_cast; field_simp [hN, hN1]; ring

private lemma half_nat_le_norm_nat_add {b₀ b : ℂ} {r : ℝ} (hb : b ∈ Metric.closedBall b₀ r)
    {n : ℕ} (hn : 2 * (‖b₀‖ + r) ≤ (n : ℝ)) : (n : ℝ) / 2 ≤ ‖(n : ℂ) + b‖ := by
  have hb_norm : ‖b‖ ≤ ‖b₀‖ + r :=
    (norm_le_norm_add_norm_sub' b b₀).trans (by linarith [mem_closedBall_iff_norm.mp hb])
  have htri := norm_sub_norm_le (n : ℂ) (-b)
  rw [sub_neg_eq_add, Complex.norm_natCast, norm_neg] at htri
  linarith

private lemma summable_majorant_hurwitz {p : ℕ} {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hcase : 2 ≤ p ∨ ‖x‖ < 1) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ p * (‖x‖ ^ (n + 1) / ((n + 1 : ℝ) ^ p)) := by
  rcases hcase with hp2 | hx1
  · have hzeta : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ p) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < p)).comp_injective
          (add_left_injective 1)
    exact (hzeta.mul_left ((2 : ℝ) ^ p)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg x) hx) (by positivity))
        (by positivity)
  · have hgeom : Summable fun n : ℕ ↦ ‖x‖ ^ (n + 1) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one (norm_nonneg x) hx1).mul_left ‖x‖
    refine (hgeom.mul_left ((2 : ℝ) ^ p)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) ^ p := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact mul_le_mul_of_nonneg_left
      (div_le_self (pow_nonneg (norm_nonneg x) (n + 1)) h1n) (by positivity)

private lemma abel_hurwitz_tail_norm_le {x b : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    {K₀ M N : ℕ} (hKM : K₀ ≤ M + 1) (hMN : M < N)
    (hlow : ∀ {n : ℕ}, K₀ ≤ n → (n : ℝ) / 2 ≤ ‖(n : ℂ) + b‖) :
    ‖cyclotomicHurwitzZetaPartial 1 x b N - cyclotomicHurwitzZetaPartial 1 x b M‖ ≤
      8 * (2 / ‖1 - x‖) / ((M + 1 : ℕ) : ℝ) := by
  set Mx : ℝ := 2 / ‖1 - x‖
  have hMx_pos : 0 < Mx := div_pos zero_lt_two (norm_pos_iff.mpr (sub_ne_zero.mpr hx1.symm))
  have hM1 : 1 ≤ M + 1 := by omega
  have hMN1 : M + 1 ≤ N := by omega
  rw [cyclotomicHurwitzZetaPartial_sub_eq_Icc 1 x b hMN.le,
    show ∑ n ∈ Finset.Icc (M + 1) N, x ^ n / ((n : ℂ) + b) ^ 1 =
      ∑ n ∈ Finset.Icc (M + 1) N, x ^ n * (((n : ℂ) + b) ^ 1)⁻¹ from
      Finset.sum_congr rfl fun n _ ↦ div_eq_mul_inv _ _,
    abel_summation_Icc (fun n : ℕ ↦ x ^ n) (fun n : ℕ ↦ (((n : ℂ) + b) ^ 1)⁻¹) hM1 hMN1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hterm1 : ‖(∑ k ∈ Finset.Icc 1 N, x ^ k) * (((N : ℂ) + b) ^ 1)⁻¹‖ ≤ 2 * Mx / (N : ℝ) := by
    rw [norm_mul, norm_inv, pow_one]
    exact (mul_le_mul (norm_sum_Icc_pow_le hx hx1 N)
      (inv_anti₀ (by positivity) (hlow (by omega)))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hterm2 : ‖(∑ k ∈ Finset.Icc 1 (M + 1 - 1), x ^ k) *
      ((((M + 1 : ℕ) : ℂ) + b) ^ 1)⁻¹‖ ≤ 2 * Mx / ((M + 1 : ℕ) : ℝ) := by
    rw [norm_mul, norm_inv, pow_one]
    exact (mul_le_mul (norm_sum_Icc_pow_le hx hx1 _)
      (inv_anti₀ (by positivity) (hlow hKM)) (by positivity) (by positivity)).trans_eq (by ring)
  have hterm3 : ‖∑ n ∈ Finset.Icc (M + 1) (N - 1), (∑ k ∈ Finset.Icc 1 n, x ^ k) *
      ((((n : ℂ) + b) ^ 1)⁻¹ - ((((n + 1 : ℕ) : ℂ) + b) ^ 1)⁻¹)‖ ≤
      4 * Mx * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
      (by rw [← Finset.mul_sum, sum_Icc_one_div_mul_succ hM1 hMN1]))
    have hn1 : M + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1 : (n : ℝ) / 2 ≤ ‖(n : ℂ) + b‖ := hlow (by omega)
    have h2 : ((n : ℝ) + 1) / 2 ≤ ‖((n + 1 : ℕ) : ℂ) + b‖ := by
      simpa [Nat.cast_add, Nat.cast_one] using hlow (by omega : K₀ ≤ n + 1)
    have h2' : ((n : ℝ) + 1) / 2 ≤ ‖(n : ℂ) + 1 + b‖ := by
      have h2_raw := hlow (by omega : K₀ ≤ n + 1)
      push_cast at h2_raw; exact h2_raw
    have hne1 : (n : ℂ) + b ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne2 : ((n + 1 : ℕ) : ℂ) + b ≠ 0 := by push_cast; exact norm_pos_iff.mp (by linarith)
    rw [norm_mul, show (((n : ℂ) + b) ^ 1)⁻¹ - ((((n + 1 : ℕ) : ℂ) + b) ^ 1)⁻¹ =
        1 / (((n : ℂ) + b) * (((n + 1 : ℕ) : ℂ) + b)) by
        simp only [pow_one]; field_simp [hne1, hne2]; push_cast; ring, one_div, norm_inv, norm_mul]
    have hprod : ((n : ℝ) * ((n : ℝ) + 1)) / 4 ≤ ‖(n : ℂ) + b‖ * ‖((n + 1 : ℕ) : ℂ) + b‖ :=
      (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' (by ring)
    have hprod_pos : (0 : ℝ) < ((n : ℝ) * ((n : ℝ) + 1)) / 4 := by positivity
    refine (mul_le_mul (norm_sum_Icc_pow_le hx hx1 n)
      (inv_anti₀ hprod_pos hprod) (by positivity) (by positivity)).trans_eq ?_
    have hx_ne : ‖1 - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx1.symm)
    have hnn1 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [Mx]; field_simp [hx_ne, hnn1]
  have h1 : 2 * Mx / (N : ℝ) ≤ 2 * Mx / ((M + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hM1_pos (by exact_mod_cast hMN1)
  have h2 : 4 * Mx * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) ≤
      4 * Mx * (1 / ((M + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  have htri : ‖(∑ k ∈ Finset.Icc 1 N, x ^ k) * (((N : ℂ) + b) ^ 1)⁻¹ -
        (∑ k ∈ Finset.Icc 1 (M + 1 - 1), x ^ k) * ((((M + 1 : ℕ) : ℂ) + b) ^ 1)⁻¹ +
        ∑ n ∈ Finset.Icc (M + 1) (N - 1), (∑ k ∈ Finset.Icc 1 n, x ^ k) *
          ((((n : ℂ) + b) ^ 1)⁻¹ - ((((n + 1 : ℕ) : ℂ) + b) ^ 1)⁻¹)‖ ≤
      2 * Mx / (N : ℝ) + 2 * Mx / ((M + 1 : ℕ) : ℝ) +
        4 * Mx * (1 / ((M + 1 : ℕ) : ℝ) - 1 / (N : ℝ)) := by
    grw [norm_add_le, norm_sub_le]; linarith
  linarith [show 2 * Mx / ((M + 1 : ℕ) : ℝ) + 2 * Mx / ((M + 1 : ℕ) : ℝ) +
      4 * Mx * (1 / ((M + 1 : ℕ) : ℝ)) = 8 * Mx / ((M + 1 : ℕ) : ℝ) by ring]

private lemma tendstoUniformlyOn_cyclotomicHurwitzZetaPartial
    {p : ℕ} (hp : 1 ≤ p) {x : ℂ} (hx : ‖x‖ ≤ 1) (hpx : (p, x) ≠ (1, 1))
    (b₀ : ℂ) {r : ℝ} (_hr : 0 ≤ r) :
    TendstoUniformlyOn (fun N b ↦ cyclotomicHurwitzZetaPartial p x b N)
      (cyclotomicHurwitzZeta p x) atTop (Metric.closedBall b₀ r) := by
  set K₀ : ℕ := max 1 (Nat.ceil (2 * (‖b₀‖ + r)))
  have hlow : ∀ {n : ℕ} {b : ℂ}, K₀ ≤ n → b ∈ Metric.closedBall b₀ r →
      (n : ℝ) / 2 ≤ ‖(n : ℂ) + b‖ := fun hn hb_mem ↦
    half_nat_le_norm_nat_add hb_mem
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn)))
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → M ≤ N →
      ∀ b ∈ Metric.closedBall b₀ r,
        ‖cyclotomicHurwitzZetaPartial p x b N - cyclotomicHurwitzZetaPartial p x b M‖ ≤ ε := by
    intro ε hε
    by_cases hcase : 2 ≤ p ∨ ‖x‖ < 1
    · obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp
        (summable_majorant_hurwitz hx hcase).hasSum.tendsto_sum_nat.cauchySeq ε hε
      refine ⟨max K₀ N₁, fun M N hM hMN b hb_mem ↦ ?_⟩
      rw [cyclotomicHurwitzZetaPartial_eq_sum_range, cyclotomicHurwitzZetaPartial_eq_sum_range,
        ← Finset.sum_Ico_eq_sub _ hMN]
      have hterm : ∀ k ∈ Finset.Ico M N,
          ‖x ^ (k + 1) / ((k + 1 : ℂ) + b) ^ p‖ ≤
            (2 : ℝ) ^ p * (‖x‖ ^ (k + 1) / ((k + 1 : ℝ) ^ p)) := by
        intro k hk
        have hnK : K₀ ≤ k + 1 := by have := (Finset.mem_Ico.mp hk).1; omega
        have hn_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have hden : ((k + 1 : ℝ) / 2) ^ p ≤ ‖((k + 1 : ℂ) + b) ^ p‖ := by
          rw [norm_pow]; exact pow_le_pow_left₀ (by positivity) (by simpa using hlow hnK hb_mem) p
        rw [norm_div, norm_pow, ← mul_div_assoc]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
          (by rw [div_pow]; field_simp)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_Ico_eq_sub _ hMN, ← Real.norm_of_nonneg (sub_nonneg.mpr
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hMN) (fun _ _ _ ↦ by positivity)))]
      exact (hN₁ N ((le_max_right _ _).trans (hM.trans hMN)) M
        ((le_max_right _ _).trans hM)).le
    · push Not at hcase
      obtain rfl : p = 1 := by omega
      have hx1 : x ≠ 1 := fun h ↦ hpx (Prod.ext rfl h)
      have hMx_pos : 0 < 2 / ‖1 - x‖ :=
        div_pos zero_lt_two (norm_pos_iff.mpr (sub_ne_zero.mpr hx1.symm))
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 * (2 / ‖1 - x‖) / ε)
      refine ⟨max K₀ N₁, fun M N hM hMN b hb_mem ↦ ?_⟩
      rcases eq_or_lt_of_le hMN with rfl | hMltN
      · simp [hε.le]
      have hKM : K₀ ≤ M + 1 := by have := (le_max_left K₀ N₁).trans hM; omega
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hM_lt : (N₁ : ℝ) < ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (le_max_right K₀ N₁).trans hM; omega : N₁ < M + 1)
      refine (abel_hurwitz_tail_norm_le hx hx1 hKM hMltN (fun hn ↦ hlow hn hb_mem)).trans ?_
      rw [div_le_iff₀ hM1_pos]
      exact ((div_lt_iff₀' hε).mp (hN₁.trans hM_lt)).le
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN b hb_mem ↦ ?_⟩
  have hcs : CauchySeq (fun M ↦ cyclotomicHurwitzZetaPartial p x b M) := by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    obtain ⟨M₀, hM₀⟩ := hcauchy (δ / 2) (half_pos hδ)
    refine ⟨M₀, fun M hM M' hM' ↦ ?_⟩; rw [dist_eq_norm]
    rcases le_total M' M with hle | hle
    · exact (hM₀ M' M hM' hle b hb_mem).trans_lt (half_lt_self hδ)
    · rw [norm_sub_rev]; exact (hM₀ M M' hM hle b hb_mem).trans_lt (half_lt_self hδ)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hL_eq : L = cyclotomicHurwitzZeta p x b := hL.limUnder_eq.symm
  have hconv : Tendsto (fun M ↦ cyclotomicHurwitzZetaPartial p x b M)
      atTop (𝓝 (cyclotomicHurwitzZeta p x b)) := hL_eq ▸ hL
  have hle : dist (cyclotomicHurwitzZetaPartial p x b N) (cyclotomicHurwitzZeta p x b) ≤ ε / 2 := by
    refine le_of_tendsto (tendsto_const_nhds.dist hconv) ?_
    filter_upwards [Filter.eventually_ge_atTop (max N₀ N)] with M hM
    rw [dist_eq_norm, norm_sub_rev]
    exact hN₀ N M hN ((le_max_right N₀ N).trans hM) b hb_mem
  rw [dist_comm]; linarith

/-- Convergence of `cyclotomicHurwitzZetaPartial p x b N` to `cyclotomicHurwitzZeta p x b`
for `1 ≤ p`, `‖x‖ ≤ 1`, `(p, x) ≠ (1, 1)`, and `∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0`. -/
theorem tendsto_cyclotomicHurwitzZetaPartial {p : ℕ} (hp : 1 ≤ p) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hpx : (p, x) ≠ (1, 1)) {b : ℂ} (_hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    Tendsto (cyclotomicHurwitzZetaPartial p x b) atTop (𝓝 (cyclotomicHurwitzZeta p x b)) :=
  (tendstoUniformlyOn_cyclotomicHurwitzZetaPartial hp hx hpx b le_rfl).tendsto_at
    (Metric.mem_closedBall_self le_rfl)

/-- Absolute summability of the defining series of `cyclotomicHurwitzZeta p x b` when `2 ≤ p` and
`‖x‖ ≤ 1`, or when `‖x‖ < 1`. -/
theorem summable_cyclotomicHurwitzZeta_term {p : ℕ} {x : ℂ}
    (hpx : (2 ≤ p ∧ ‖x‖ ≤ 1) ∨ ‖x‖ < 1) {b : ℂ} (_hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    Summable fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℂ) + b) ^ p := by
  have hx : ‖x‖ ≤ 1 := hpx.elim (fun h ↦ h.2) (fun h ↦ h.le)
  set K₀ : ℕ := Nat.ceil (2 * ‖b‖) + 1
  have hmaj := (summable_nat_add_iff K₀).mpr
    (summable_majorant_hurwitz hx (hpx.imp_left fun h ↦ h.1))
  have hmaj' : Summable fun n : ℕ ↦
      (2 : ℝ) ^ p * (‖x‖ ^ (n + K₀ + 1) / ((n : ℝ) + (K₀ : ℝ) + 1) ^ p) :=
    hmaj.congr fun n ↦ by push_cast; ring
  rw [← summable_nat_add_iff K₀]
  refine hmaj'.of_norm_bounded fun n ↦ ?_
  have hnK : 2 * (‖b‖ + 0) ≤ ((n + K₀ + 1 : ℕ) : ℝ) := by
    have h1 : 2 * ‖b‖ ≤ (Nat.ceil (2 * ‖b‖) : ℝ) := Nat.le_ceil _
    push_cast [K₀]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlow := half_nat_le_norm_nat_add (Metric.mem_closedBall_self le_rfl) hnK
  have hlow' : ((n : ℝ) + (K₀ : ℝ) + 1) / 2 ≤ ‖(n : ℂ) + (K₀ : ℂ) + 1 + b‖ := by
    push_cast at hlow ⊢; exact hlow
  have hden : (((n : ℝ) + (K₀ : ℝ) + 1) / 2) ^ p ≤ ‖(n : ℂ) + (K₀ : ℂ) + 1 + b‖ ^ p :=
    pow_le_pow_left₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) K₀]) hlow' p
  rw [Nat.cast_add, norm_div, norm_pow, norm_pow, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) _)
    (pow_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) K₀]) p)
    hden).trans_eq ?_
  rw [div_pow]; field_simp

/-- `HasSum` representation of `cyclotomicHurwitzZeta p x b` when `(2 ≤ p ∧ ‖x‖ ≤ 1) ∨ ‖x‖ < 1`. -/
theorem hasSum_cyclotomicHurwitzZeta {p : ℕ} {x : ℂ}
    (hpx : (2 ≤ p ∧ ‖x‖ ≤ 1) ∨ ‖x‖ < 1) {b : ℂ} (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℂ) + b) ^ p) (cyclotomicHurwitzZeta p x b) := by
  have hs := summable_cyclotomicHurwitzZeta_term hpx hb
  have hlim : Tendsto (cyclotomicHurwitzZetaPartial p x b) atTop
      (𝓝 (∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℂ) + b) ^ p)) := by
    simpa only [← cyclotomicHurwitzZetaPartial_eq_sum_range] using hs.hasSum.tendsto_sum_nat
  rw [cyclotomicHurwitzZeta_def, hlim.limUnder_eq]; exact hs.hasSum

/-- `tsum` representation of `cyclotomicHurwitzZeta p x b` when `(2 ≤ p ∧ ‖x‖ ≤ 1) ∨ ‖x‖ < 1`. -/
theorem cyclotomicHurwitzZeta_eq_tsum {p : ℕ} {x : ℂ}
    (hpx : (2 ≤ p ∧ ‖x‖ ≤ 1) ∨ ‖x‖ < 1) {b : ℂ} (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    cyclotomicHurwitzZeta p x b = ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℂ) + b) ^ p :=
  (hasSum_cyclotomicHurwitzZeta hpx hb).tsum_eq.symm

private lemma one_sub_ofReal_mul_mem_slitPlane {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δ ≤ ‖1 - (t : ℂ) * x‖ ∧ 1 - (t : ℂ) * x ∈ Complex.slitPlane := by
  have hxre : x.re < 1 := by
    by_contra hle; push Not at hle
    have hns : x.re * x.re + x.im * x.im ≤ 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact (sq_le_one_iff₀ (norm_nonneg x)).mpr hx
    have hre_le : x.re ≤ 1 := by nlinarith [sq_nonneg (x.re - 1), sq_nonneg x.im]
    have him_zero : x.im = 0 := by nlinarith [sq_nonneg x.im]
    exact hx1 (Complex.ext (le_antisymm hre_le hle) him_zero)
  refine ⟨min 1 (1 - x.re), lt_min zero_lt_one (sub_pos.mpr hxre), fun t ht ↦ ?_⟩
  have hre_ge : min 1 (1 - x.re) ≤ (1 - (t : ℂ) * x).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [ht.1, ht.2, min_le_left (1 : ℝ) (1 - x.re), min_le_right (1 : ℝ) (1 - x.re)]
  exact ⟨hre_ge.trans (Complex.re_le_norm _), Complex.mem_slitPlane_iff.mpr
    (Or.inl ((lt_min zero_lt_one (sub_pos.mpr hxre)).trans_le hre_ge))⟩

/-- **Abel's limit for the cyclotomic logarithm**: for all `‖x‖ ≤ 1` with `x ≠ 1` (including on
the punctured unit circle), $\zeta_{\mathrm{cyc}}(1, x, 0) = -\log(1 - x)$. -/
theorem cyclotomicHurwitzZeta_one_eq_neg_log_one_sub {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1) :
    cyclotomicHurwitzZeta 1 x 0 = -Complex.log (1 - x) := by
  obtain ⟨δ, hδ, hslit⟩ := one_sub_ofReal_mul_mem_slitPlane hx hx1
  have hcont_ker : ContinuousOn (fun t : ℝ ↦ x / (1 - (t : ℂ) * x)) (Set.Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.sub
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun t ht ↦ norm_pos_iff.mp (hδ.trans_le (hslit t ht).1)
  have hftc : ∫ t in (0 : ℝ)..1, x / (1 - (t : ℂ) * x) = -Complex.log (1 - x) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -Complex.log (1 - (u : ℂ) * x)) (x / (1 - (t : ℂ) * x)) t := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hd_in : HasDerivAt (fun u : ℝ ↦ 1 - (u : ℂ) * x) (-x) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const x).const_sub (1 : ℂ)
      exact ((Complex.hasDerivAt_log (hslit t ht).2).comp_of_eq
        t hd_in rfl).neg.congr_deriv (by ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_ker.intervalIntegrable_of_Icc zero_le_one)
  have hlim : Tendsto (cyclotomicHurwitzZetaPartial 1 x 0) atTop (𝓝 (-Complex.log (1 - x))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (δ⁻¹ / ε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have halg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x / (1 - (t : ℂ) * x) - ∑ n ∈ Finset.Icc 1 N, x ^ n * (t : ℂ) ^ (n - 1) =
          (t : ℂ) ^ N * x ^ (N + 1) / (1 - (t : ℂ) * x) := by
      intro t ht
      have hne : 1 - (t : ℂ) * x ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hslit t ht).1)
      have hmul : ∀ M : ℕ, x = (t : ℂ) ^ M * x ^ (M + 1) +
          (∑ n ∈ Finset.Icc 1 M, x ^ n * (t : ℂ) ^ (n - 1)) * (1 - (t : ℂ) * x) := by
        intro M; induction M with
        | zero => simp
        | succ M ih =>
          have hstep : ∑ n ∈ Finset.Icc 1 (M + 1), x ^ n * (t : ℂ) ^ (n - 1) =
              x ^ (M + 1) * (t : ℂ) ^ M + ∑ n ∈ Finset.Icc 1 M, x ^ n * (t : ℂ) ^ (n - 1) := by
            rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ M + 1),
              Finset.sum_insert (by simp), Nat.add_sub_cancel]
          rw [hstep]; linear_combination ih
      rw [sub_eq_iff_eq_add]
      calc x / (1 - (t : ℂ) * x)
          = ((t : ℂ) ^ N * x ^ (N + 1) +
              (∑ n ∈ Finset.Icc 1 N, x ^ n * (t : ℂ) ^ (n - 1)) * (1 - (t : ℂ) * x)) /
              (1 - (t : ℂ) * x) := by rw [← hmul N]
        _ = (t : ℂ) ^ N * x ^ (N + 1) / (1 - (t : ℂ) * x) +
              ∑ n ∈ Finset.Icc 1 N, x ^ n * (t : ℂ) ^ (n - 1) := by
            rw [add_div, mul_div_cancel_right₀ _ hne]
    have hsum_int : ∀ M : ℕ,
        ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 M, x ^ n * (t : ℂ) ^ (n - 1) =
          cyclotomicHurwitzZetaPartial 1 x 0 M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hpow_int : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ M = ((M : ℂ) + 1)⁻¹ := by
          have hof : (fun t : ℝ ↦ (t : ℂ) ^ M) = fun t : ℝ ↦ ((t ^ M : ℝ) : ℂ) := by
            ext t; push_cast; rfl
          rw [hof, intervalIntegral.integral_ofReal, integral_pow,
            zero_pow (Nat.succ_ne_zero M), one_pow, sub_zero]
          push_cast; ring
        have hsum_step : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 (M + 1), x ^ n * (t : ℂ) ^ (n - 1) =
            x ^ (M + 1) * (t : ℂ) ^ M + ∑ n ∈ Finset.Icc 1 M, x ^ n * (t : ℂ) ^ (n - 1) :=
          fun t ↦ by
            rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ M + 1),
              Finset.sum_insert (by simp), Nat.add_sub_cancel]
        have hpart : x ^ (M + 1) * ((M : ℂ) + 1)⁻¹ + cyclotomicHurwitzZetaPartial 1 x 0 M =
            cyclotomicHurwitzZetaPartial 1 x 0 (M + 1) := by
          rw [cyclotomicHurwitzZetaPartial_succ, add_zero, pow_one, div_eq_mul_inv, add_comm]
        simp_rw [hsum_step]
        rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
          ih, intervalIntegral.integral_const_mul, hpow_int, hpart]
    have hrem_eq : -Complex.log (1 - x) - cyclotomicHurwitzZetaPartial 1 x 0 N =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ N * x ^ (N + 1) / (1 - (t : ℂ) * x) := by
      rw [← hftc, ← hsum_int N, ← intervalIntegral.integral_sub
        (hcont_ker.intervalIntegrable_of_Icc zero_le_one)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      exact intervalIntegral.integral_congr fun t ht ↦
        halg t ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ ht)
    have hint_bound : ∫ t in (0 : ℝ)..1, δ⁻¹ * t ^ N = δ⁻¹ / ((N : ℝ) + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; simp [div_eq_mul_inv]
    have hnorm_le : ‖-Complex.log (1 - x) - cyclotomicHurwitzZetaPartial 1 x 0 N‖ ≤
        δ⁻¹ / ((N : ℝ) + 1) := by
      rw [hrem_eq, ← hint_bound]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_pow]
      have hnum : t ^ N * ‖x‖ ^ (N + 1) ≤ t ^ N :=
        mul_le_of_le_one_right (pow_nonneg ht.1.le N) (pow_le_one₀ (norm_nonneg x) hx)
      exact (div_le_div₀ (pow_nonneg ht.1.le N) hnum hδ (hslit t htI).1).trans_eq (by ring)
    rw [dist_comm, dist_eq_norm]
    have h1 : δ⁻¹ < ε * (N : ℝ) := (div_lt_iff₀' hε).mp (hN₀.trans_le (Nat.cast_le.mpr hN))
    exact hnorm_le.trans_lt
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mpr (by nlinarith))
  exact tendsto_nhds_unique
    (tendsto_cyclotomicHurwitzZetaPartial le_rfl hx (by simp [hx1])
      (fun n hn ↦ by simpa using by omega))
    hlim

/-- Bridge to `MultipleZeta.multiplePolylog` when `(2 ≤ p ∧ ‖x‖ ≤ 1) ∨ (1 ≤ p ∧ ‖x‖ < 1)`. -/
theorem cyclotomicHurwitzZeta_one_eq_multiplePolylog {p : ℕ} {x : ℂ}
    (hpx : (2 ≤ p ∧ ‖x‖ ≤ 1) ∨ (1 ≤ p ∧ ‖x‖ < 1)) :
    cyclotomicHurwitzZeta p x 0 = MultipleZeta.multiplePolylog [p] x := by
  rw [cyclotomicHurwitzZeta_eq_tsum (hpx.imp_right fun h ↦ h.2)
    (fun n hn ↦ by simpa using by omega), MultipleZeta.multiplePolylog_singleton]; simp

/-- Counterexample showing that for $p = 1$ on the unit circle ($x = -1$),
`cyclotomicHurwitzZeta 1 (-1) 0 = -log 2 ≠ 0 = MultipleZeta.multiplePolylog [1] (-1)` because
`MultipleZeta.multiplePolylog` uses unconditional `tsum`. -/
theorem not_cyclotomicHurwitzZeta_one_neg_one_eq_multiplePolylog :
    cyclotomicHurwitzZeta 1 (-1 : ℂ) 0 ≠ MultipleZeta.multiplePolylog [1] (-1 : ℂ) := by
  rw [cyclotomicHurwitzZeta_one_eq_neg_log_one_sub (by norm_num) (by norm_num),
    MultipleZeta.multiplePolylog_singleton]
  have htsum : (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 1)) = 0 := by
    apply tsum_eq_zero_of_not_summable; intro h
    have hn : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
      refine h.norm.congr fun n ↦ ?_
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, pow_one,
        show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hn))
  rw [htsum]; intro heq; have hre := congrArg Complex.re heq
  rw [show (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)] at hre
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Existence of a closed ball around `b₀` avoiding `{-1, -2, ...}` whenever
`∀ n : ℕ, 1 ≤ n → (n : ℂ) + b₀ ≠ 0`. -/
theorem exists_closedBall_disjoint_neg_nat {b₀ : ℂ}
    (hb₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b₀ ≠ 0) :
    ∃ r > 0, ∀ b ∈ Metric.closedBall b₀ r, ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0 := by
  set N₀ : ℕ := Nat.ceil ‖b₀‖ + 1
  set S : Finset ℕ := Finset.Icc 1 N₀
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set m₀ : ℝ := S.inf' hS_ne fun n ↦ ‖(n : ℂ) + b₀‖
  have hm₀_pos : 0 < m₀ :=
    (Finset.lt_inf'_iff hS_ne).mpr fun n hn ↦ norm_pos_iff.mpr (hb₀ n (Finset.mem_Icc.mp hn).1)
  refine ⟨min (1 / 2) (m₀ / 2), lt_min (by norm_num) (half_pos hm₀_pos), fun b hb n hn ↦ ?_⟩
  have hdist : ‖b - b₀‖ ≤ min (1 / 2) (m₀ / 2) := mem_closedBall_iff_norm.mp hb
  have h1 : ‖(n : ℂ) + b₀‖ - ‖b - b₀‖ ≤ ‖(n : ℂ) + b‖ := by
    have h := norm_sub_norm_le ((n : ℂ) + b₀) (b₀ - b)
    simpa [show (n : ℂ) + b₀ - (b₀ - b) = (n : ℂ) + b by ring, norm_sub_rev] using h
  by_cases hnN₀ : n ≤ N₀
  · have hm_le : m₀ ≤ ‖(n : ℂ) + b₀‖ := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hn, hnN₀⟩)
    exact norm_pos_iff.mp (by linarith [hdist.trans (min_le_right _ _)])
  · have hN₀n : (Nat.ceil ‖b₀‖ : ℝ) + 2 ≤ (n : ℝ) :=
      by exact_mod_cast (by omega : Nat.ceil ‖b₀‖ + 2 ≤ n)
    have h2 : (n : ℝ) - ‖b₀‖ ≤ ‖(n : ℂ) + b₀‖ := by
      simpa [sub_neg_eq_add, Complex.norm_natCast, norm_neg] using norm_sub_norm_le (n : ℂ) (-b₀)
    exact norm_pos_iff.mp (by linarith [Nat.le_ceil ‖b₀‖, hdist.trans (min_le_left _ _)])

private lemma hasDerivAt_cyclotomicHurwitzZetaPartial {p : ℕ} (_hp : 1 ≤ p) (x b : ℂ)
    (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) (N : ℕ) :
    HasDerivAt (fun w ↦ cyclotomicHurwitzZetaPartial p x w N)
      (-(p : ℂ) * cyclotomicHurwitzZetaPartial (p + 1) x b N) b := by
  have hfn : (fun w ↦ cyclotomicHurwitzZetaPartial p x w N) =
      fun w ↦ ∑ n ∈ Finset.Icc 1 N, x ^ n * ((n : ℂ) + w) ^ (-(p : ℤ)) := by
    ext w; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [div_eq_mul_inv, ← zpow_natCast ((n : ℂ) + w) p, zpow_neg]
  rw [hfn]
  have hsum : HasDerivAt (fun w ↦ ∑ n ∈ Finset.Icc 1 N, x ^ n * ((n : ℂ) + w) ^ (-(p : ℤ)))
      (∑ n ∈ Finset.Icc 1 N, x ^ n * ((-(p : ℤ) : ℂ) * ((n : ℂ) + b) ^ (-(p : ℤ) - 1))) b :=
    HasDerivAt.fun_sum fun n hn ↦
      (((hasDerivAt_zpow (-(p : ℤ)) ((n : ℂ) + b)
        (Or.inl (hb n (Finset.mem_Icc.mp hn).1))).comp b
          ((hasDerivAt_id b).const_add (n : ℂ))).const_mul (x ^ n)).congr_deriv (by simp)
  refine hsum.congr_deriv ?_
  rw [cyclotomicHurwitzZetaPartial_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : ((n : ℂ) + b) ^ (-(p : ℤ) - 1) = (((n : ℂ) + b) ^ (p + 1))⁻¹ := by
    rw [show (-(p : ℤ) - 1 : ℤ) = -((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hpow, show (-(p : ℤ) : ℂ) = -(p : ℂ) by simp]
  simp only [div_eq_mul_inv]; ring

/-- `cyclotomicHurwitzZeta p x` is complex-analytic at every `b` with
`∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0`. -/
theorem analyticAt_cyclotomicHurwitzZeta {p : ℕ} (hp : 1 ≤ p) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hpx : (p, x) ≠ (1, 1)) {b : ℂ} (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    AnalyticAt ℂ (cyclotomicHurwitzZeta p x) b := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_disjoint_neg_nat hb
  have hloc := (tendstoUniformlyOn_cyclotomicHurwitzZetaPartial hp hx hpx b
    hr.le).tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall
  exact (hloc.differentiableOn (Eventually.of_forall fun N w hw ↦
    (hasDerivAt_cyclotomicHurwitzZetaPartial hp x w
      (hsub w (Metric.ball_subset_closedBall hw)) N).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- Complex derivative of `cyclotomicHurwitzZeta p x` with respect to `b`:
$\frac{d}{db}\zeta_{\mathrm{cyc}}(p, x, b) = -p\,\zeta_{\mathrm{cyc}}(p + 1, x, b)$. -/
theorem hasDerivAt_cyclotomicHurwitzZeta {p : ℕ} (hp : 1 ≤ p) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hpx : (p, x) ≠ (1, 1)) {b : ℂ} (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) :
    HasDerivAt (cyclotomicHurwitzZeta p x)
      (-(p : ℂ) * cyclotomicHurwitzZeta (p + 1) x b) b := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_disjoint_neg_nat hb
  have hloc := (tendstoUniformlyOn_cyclotomicHurwitzZetaPartial hp hx hpx b
    hr.le).tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall
  have hderiv_loc := hloc.deriv (Eventually.of_forall fun N w hw ↦
    (hasDerivAt_cyclotomicHurwitzZetaPartial hp x w
      (hsub w (Metric.ball_subset_closedBall hw)) N).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball
  have hpt : Tendsto (fun N : ℕ ↦ deriv (fun w ↦ cyclotomicHurwitzZetaPartial p x w N) b)
      atTop (𝓝 (deriv (cyclotomicHurwitzZeta p x) b)) :=
    hderiv_loc.tendsto_at (Metric.mem_ball_self hr)
  have hpt2 : Tendsto (fun N : ℕ ↦ deriv (fun w ↦ cyclotomicHurwitzZetaPartial p x w N) b)
      atTop (𝓝 (-(p : ℂ) * cyclotomicHurwitzZeta (p + 1) x b)) := by
    simp_rw [fun N ↦ (hasDerivAt_cyclotomicHurwitzZetaPartial hp x b hb N).deriv]
    exact (tendsto_cyclotomicHurwitzZetaPartial (by omega : 1 ≤ p + 1) hx
      (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega) hb).const_mul (-(p : ℂ))
  rw [← tendsto_nhds_unique hpt hpt2]
  exact (analyticAt_cyclotomicHurwitzZeta hp hx hpx hb).differentiableAt.hasDerivAt

/-- Arbitrary-order complex derivative of `cyclotomicHurwitzZeta p x` with respect to `b`:
$\frac{d^m}{db^m}\zeta_{\mathrm{cyc}}(p, x, b) =
(-1)^m \frac{(p + m - 1)!}{(p - 1)!}\,\zeta_{\mathrm{cyc}}(p + m, x, b)$. -/
theorem iteratedDeriv_cyclotomicHurwitzZeta {p : ℕ} (hp : 1 ≤ p) {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hpx : (p, x) ≠ (1, 1)) {b : ℂ} (hb : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + b ≠ 0) (m : ℕ) :
    iteratedDeriv m (cyclotomicHurwitzZeta p x) b =
      (-1 : ℂ) ^ m * ((p + m - 1).factorial : ℂ) / ((p - 1).factorial : ℂ) *
        cyclotomicHurwitzZeta (p + m) x b := by
  induction m generalizing p with
  | zero =>
    have hfac : ((p - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simp [div_self hfac]
  | succ m ih =>
    rw [iteratedDeriv_succ']
    obtain ⟨r, hr, hsub⟩ := exists_closedBall_disjoint_neg_nat hb
    have hev : deriv (cyclotomicHurwitzZeta p x) =ᶠ[𝓝 b]
        fun w : ℂ ↦ -(p : ℂ) * cyclotomicHurwitzZeta (p + 1) x w := by
      filter_upwards [Metric.ball_mem_nhds b hr] with w hw
      exact (hasDerivAt_cyclotomicHurwitzZeta hp hx hpx
        (hsub w (Metric.ball_subset_closedBall hw))).deriv
    have hih := ih (by omega : 1 ≤ p + 1) (fun h ↦ by have := (Prod.ext_iff.mp h).1; omega)
    have hfac_p : ((p + 1 - 1).factorial : ℂ) = (p : ℂ) * ((p - 1).factorial : ℂ) := by
      rw [Nat.add_sub_cancel]
      exact_mod_cast (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
    have hnum_idx : p + 1 + m - 1 = p + (m + 1) - 1 := by omega
    have harg_idx : p + 1 + m = p + (m + 1) := by omega
    rw [hnum_idx, harg_idx, hfac_p] at hih
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((p - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field, hih]
    field_simp [hp_ne, hfac_ne]; ring

/-- Reflected iterated derivative at `1 - a` for `p = 1`:
$\frac{d^m}{dw^m}\big|_{w=a}\zeta_{\mathrm{cyc}}(1, x, 1 - w) =
m!\,\zeta_{\mathrm{cyc}}(m + 1, x, 1 - a)$. -/
theorem iteratedDeriv_cyclotomicHurwitzZeta_one_sub {x : ℂ} (hx : ‖x‖ ≤ 1) (hx1 : x ≠ 1)
    {a : ℂ} (ha : ∀ n : ℕ, 1 ≤ n → (n : ℂ) + (1 - a) ≠ 0) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ cyclotomicHurwitzZeta 1 x (1 - w)) a =
      (m.factorial : ℂ) * cyclotomicHurwitzZeta (m + 1) x (1 - a) := by
  rw [iteratedDeriv_comp_const_sub]; dsimp only
  rw [smul_eq_mul, iteratedDeriv_cyclotomicHurwitzZeta le_rfl hx (by simp [hx1]) ha m]
  simp only [Nat.add_sub_cancel, tsub_self, Nat.factorial_zero, Nat.cast_one, div_one, add_comm 1 m]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul m), one_mul]

end Complex

end
