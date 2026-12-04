module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Restricted

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.GaussNorm
import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# Dyadic Matrix Logarithm and Mahler Power-Series Interpolation

This module constructs the $2$-adic matrix logarithm $\mu = \log(I + Z)$ over $\mathbb{Q}_2$ for
any finite-dimensional integer matrix perturbation $Z \in M_\iota(\mathbb{Z})$ whose powers satisfy
$\|Z^k_{i, j}\|_2 \le 2^{-(k + \lfloor k / 3 \rfloor)}$ for $k \ge 1$, proves explicit $2$-adic
truncation bounds for $Z \in 4 M_\iota(\mathbb{Z})$ and for $Z = 2 W$ with
$W^3 \in 2 M_\iota(\mathbb{Z})$, and interpolates linear forms along arithmetic progressions
$n = r + M q$ ($q \in \mathbb{N}$) by restricted power series in the Tate algebra
$\mathbb{Q}_2\langle X \rangle$ whose Taylor coefficients are given by powers of $\mu$.

## Main declarations

- `Matrix.dyadicLog`: the $2$-adic logarithm series
  $\sum_{k \ge 1} \frac{(-1)^{k + 1}}{k} Z^k \in M_\iota(\mathbb{Q}_2)$ of an integer matrix $Z$.
- `Matrix.dyadicLog_def`: explicit entrywise infinite-series unfolding of `Matrix.dyadicLog`.
- `Matrix.exists_isRestricted_evalAt_nat_and_coeff_dyadicLog`: Mahler falling-factorial
  interpolation in $\mathbb{Q}_2\langle X \rangle$ of a linear functional of $C^{r + M q}$,
  equating its $n$-th Taylor coefficient with $\frac{1}{n!}$ applied to $C^r \mu^n$.
- `Matrix.norm_dyadicLog_sub_le_eighth`: when $4 \mid Z_{i, j}$ entrywise,
  $\|(\mathrm{dyadicLog}\, Z)_{i, j} - Z_{i, j}\|_2 \le 1 / 8$.
- `Matrix.norm_half_dyadicLog_sub_le_fourth`: when $Z = 2 W$ and $2 \mid (W^3)_{i, j}$ entrywise,
  $\|\frac{1}{2} (\mathrm{dyadicLog}\, Z)_{i, j} - (W - W^2)_{i, j}\|_2 \le 1 / 4$.
-/

@[expose] public section

open Filter Polynomial Topology

namespace Matrix

section FormalLogPochhammer

private noncomputable def pderiv (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ ((m + 1 : ℕ) : ℚ) * f.coeff (m + 1)

private lemma coeff_pderiv (f : PowerSeries ℚ) (m : ℕ) :
    (pderiv f).coeff m = ((m + 1 : ℕ) : ℚ) * f.coeff (m + 1) :=
  PowerSeries.coeff_mk m _

private lemma pderiv_mul (f g : PowerSeries ℚ) :
    pderiv (f * g) = pderiv f * g + f * pderiv g := by
  ext m
  rw [coeff_pderiv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have h1 : ∀ a b : PowerSeries ℚ,
      ∑ p ∈ Finset.antidiagonal m, (pderiv a).coeff p.1 * b.coeff p.2 =
        ∑ p ∈ Finset.antidiagonal (m + 1), (p.1 : ℚ) * (a.coeff p.1 * b.coeff p.2) := by
    intro a b
    rw [Finset.Nat.sum_antidiagonal_succ (M := ℚ)
      (f := fun p ↦ (p.1 : ℚ) * (a.coeff p.1 * b.coeff p.2))]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_pderiv]
    push_cast
    ring
  have h2 : ∑ p ∈ Finset.antidiagonal m, f.coeff p.1 * (pderiv g).coeff p.2 =
      ∑ p ∈ Finset.antidiagonal (m + 1), (p.2 : ℚ) * (f.coeff p.1 * g.coeff p.2) := by
    calc ∑ p ∈ Finset.antidiagonal m, f.coeff p.1 * (pderiv g).coeff p.2
        = ∑ p ∈ Finset.antidiagonal m, (pderiv g).coeff p.2 * f.coeff p.1 :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ p ∈ Finset.antidiagonal m, (pderiv g).coeff p.1 * f.coeff p.2 := by
          rw [← Finset.Nat.sum_antidiagonal_swap]
          rfl
      _ = ∑ p ∈ Finset.antidiagonal (m + 1), (p.1 : ℚ) * (g.coeff p.1 * f.coeff p.2) := h1 g f
      _ = ∑ p ∈ Finset.antidiagonal (m + 1), (p.2 : ℚ) * (g.coeff p.2 * f.coeff p.1) := by
          rw [← Finset.Nat.sum_antidiagonal_swap]
          rfl
      _ = ∑ p ∈ Finset.antidiagonal (m + 1), (p.2 : ℚ) * (f.coeff p.1 * g.coeff p.2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1 f g, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
  have hp_cast : (p.1 : ℚ) + (p.2 : ℚ) = ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hp_eq
  rw [← add_mul, hp_cast]

private lemma pderiv_pow (f : PowerSeries ℚ) (n : ℕ) :
    pderiv (f ^ (n + 1)) = ((n + 1 : ℕ) : ℚ) • (f ^ n * pderiv f) := by
  induction n with
  | zero =>
    ext m
    simp [coeff_pderiv]
  | succ n ih =>
    rw [pow_succ f (n + 1), pderiv_mul, ih]
    ext m
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
    have hcomm : f ^ n * pderiv f * f = f ^ (n + 1) * pderiv f := by
      rw [pow_succ, mul_assoc, mul_comm (pderiv f) f, ← mul_assoc]
    have hc : (f ^ n * pderiv f * f).coeff m = (f ^ (n + 1) * pderiv f).coeff m := by
      rw [hcomm]
    have hsmul : (((n + 1 : ℕ) : ℚ) • (f ^ n * pderiv f) * f).coeff m =
        ((n + 1 : ℕ) : ℚ) * (f ^ n * pderiv f * f).coeff m := by
      rw [Algebra.smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul]
    rw [hsmul, hc]
    push_cast
    ring

private lemma coeff_X_mul_succ (g : PowerSeries ℚ) (m : ℕ) :
    (PowerSeries.X * g).coeff (m + 1) = g.coeff m := by
  rw [PowerSeries.coeff_mul,
    Finset.sum_eq_single (1, m)
      (fun p hp hne ↦ by
        rcases eq_or_ne p.1 1 with hp1 | hp1
        · exfalso
          have hsum := Finset.mem_antidiagonal.mp hp
          exact hne (Prod.ext hp1 (by omega))
        · simp only [PowerSeries.coeff_X, hp1, ↓reduceIte, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem)]
  simp [PowerSeries.coeff_X]

private noncomputable def logSeriesQ : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else (-1 : ℚ) ^ (m + 1) / (m : ℚ)

private lemma coeff_logSeriesQ_zero : logSeriesQ.coeff 0 = 0 := by
  simp [logSeriesQ]

private lemma coeff_pderiv_logSeriesQ (m : ℕ) :
    (pderiv logSeriesQ).coeff m = (-1 : ℚ) ^ m := by
  rw [coeff_pderiv, logSeriesQ, PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hpow : (-1 : ℚ) ^ (m + 2) = (-1 : ℚ) ^ m := by ring
  rw [hpow, mul_div_cancel₀ _ hm]

private lemma one_add_X_mul_pderiv_logSeriesQ :
    (1 + PowerSeries.X) * pderiv logSeriesQ = 1 := by
  ext m
  cases m with
  | zero =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp [coeff_pderiv_logSeriesQ]
  | succ k =>
    rw [add_mul, one_mul, map_add, coeff_X_mul_succ, coeff_pderiv_logSeriesQ,
      coeff_pderiv_logSeriesQ]
    have h1 : (1 : PowerSeries ℚ).coeff (k + 1) = 0 := by simp
    rw [h1]
    ring

private lemma coeff_one_add_X_mul_pderiv (f : PowerSeries ℚ) (k : ℕ) :
    ((1 + PowerSeries.X) * pderiv f).coeff k =
      ((k + 1 : ℕ) : ℚ) * f.coeff (k + 1) + (k : ℚ) * f.coeff k := by
  cases k with
  | zero =>
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, coeff_pderiv]
    simp [PowerSeries.coeff_X]
  | succ m =>
    rw [add_mul, one_mul, map_add, coeff_X_mul_succ, coeff_pderiv, coeff_pderiv]

private lemma logSeriesQ_pow_recurrence (n k : ℕ) :
    ((k + 1 : ℕ) : ℚ) * (logSeriesQ ^ (n + 1)).coeff (k + 1) +
        (k : ℚ) * (logSeriesQ ^ (n + 1)).coeff k =
      ((n + 1 : ℕ) : ℚ) * (logSeriesQ ^ n).coeff k := by
  rw [← coeff_one_add_X_mul_pderiv, pderiv_pow, Algebra.mul_smul_comm]
  have hmul : (1 + PowerSeries.X) * (logSeriesQ ^ n * pderiv logSeriesQ) = logSeriesQ ^ n := by
    calc (1 + PowerSeries.X) * (logSeriesQ ^ n * pderiv logSeriesQ)
        = logSeriesQ ^ n * ((1 + PowerSeries.X) * pderiv logSeriesQ) := by ring
      _ = logSeriesQ ^ n := by rw [one_add_X_mul_pderiv_logSeriesQ, mul_one]
  rw [hmul, PowerSeries.coeff_smul, smul_eq_mul]

private lemma descPochhammer_coeff_zero_succ (k : ℕ) :
    (descPochhammer ℚ (k + 1)).coeff 0 = 0 := by
  induction k with
  | zero => simp [descPochhammer_one]
  | succ m ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X_zero, ← Polynomial.C_eq_natCast,
      mul_comm _ (Polynomial.C ((m + 1 : ℕ) : ℚ)), Polynomial.coeff_C_mul, ih, mul_zero, sub_zero]

private lemma descPochhammer_coeff_div_factorial_eq (k n : ℕ) :
    ((descPochhammer ℚ k).coeff n) / (k.factorial : ℚ) =
      ((logSeriesQ ^ n).coeff k) / (n.factorial : ℚ) := by
  induction k generalizing n with
  | zero =>
    rw [descPochhammer_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    cases n with
    | zero => simp
    | succ m =>
      have h0 : (1 : ℚ[X]).coeff (m + 1) = 0 := by simp [Polynomial.coeff_one]
      have hL0 : (logSeriesQ ^ (m + 1)).coeff 0 = 0 := by
        rw [pow_succ', PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logSeriesQ_zero, zero_mul]
      rw [h0, hL0, zero_div]
  | succ k ih =>
    cases n with
    | zero =>
      have hL0 : (logSeriesQ ^ 0).coeff (k + 1) = 0 := by simp
      rw [descPochhammer_coeff_zero_succ, hL0, zero_div, zero_div]
    | succ m =>
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1f : ((m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hk_fact : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm_fact : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hdp : (descPochhammer ℚ (k + 1)).coeff (m + 1) =
          (descPochhammer ℚ k).coeff m - (k : ℚ) * (descPochhammer ℚ k).coeff (m + 1) := by
        rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
          ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C (k : ℚ)), Polynomial.coeff_C_mul]
      have hrec := logSeriesQ_pow_recurrence m k
      have ih_m := ih m
      have ih_m1 := ih (m + 1)
      apply mul_left_cancel₀ (mul_ne_zero hk1 hm1f)
      have hlhs : ((k + 1 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) *
          ((descPochhammer ℚ (k + 1)).coeff (m + 1) / ((k + 1).factorial : ℚ)) =
          ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) *
              ((descPochhammer ℚ k).coeff m / (k.factorial : ℚ)) -
            (k : ℚ) * ((m + 1).factorial : ℚ) *
              ((descPochhammer ℚ k).coeff (m + 1) / (k.factorial : ℚ)) := by
        rw [hdp, hk_fact, hm_fact]
        field_simp [hk1, hkf]
      have hrhs : ((k + 1 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) *
          ((logSeriesQ ^ (m + 1)).coeff (k + 1) / ((m + 1).factorial : ℚ)) =
          ((k + 1 : ℕ) : ℚ) * (logSeriesQ ^ (m + 1)).coeff (k + 1) := by
        field_simp [hm1f]
      rw [hlhs, hrhs, ih_m, ih_m1]
      have hc1 : ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) *
          ((logSeriesQ ^ m).coeff k / (m.factorial : ℚ)) =
          ((m + 1 : ℕ) : ℚ) * (logSeriesQ ^ m).coeff k := by
        field_simp [hmf]
      have hc2 : (k : ℚ) * ((m + 1).factorial : ℚ) *
          ((logSeriesQ ^ (m + 1)).coeff k / ((m + 1).factorial : ℚ)) =
          (k : ℚ) * (logSeriesQ ^ (m + 1)).coeff k := by
        field_simp [hm1f]
      rw [hc1, hc2]
      linarith

end FormalLogPochhammer

section PadicHelpers

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma norm_finset_sum_le_of_le {α : Type*} (s : Finset α) (g : α → ℚ_[2]) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ x ∈ s, ‖g x‖ ≤ B) :
    ‖∑ x ∈ s, g x‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)))

private lemma norm_tsum_le_of_le {f : ℕ → ℚ_[2]} {B : ℝ}
    (hs : Summable f) (hB : 0 ≤ B) (hf : ∀ k, ‖f k‖ ≤ B) :
    ‖∑' k : ℕ, f k‖ ≤ B := by
  have hmem : ∑' k : ℕ, f k ∈ Metric.closedBall (0 : ℚ_[2]) B :=
    Metric.isClosed_closedBall.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun s ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_finset_sum_le_of_le s f hB fun k _ ↦ hf k)
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

private lemma norm_int_dvd_pow_two_iff (z : ℤ) (m : ℕ) :
    ‖(z : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ m ↔ ((2 : ℤ) ^ m) ∣ z := by
  have hpow : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [one_div, inv_pow, ← zpow_natCast, zpow_neg]
  rw [hpow]
  simpa using Padic.norm_int_le_pow_iff_dvd (p := 2) z m

private lemma two_pow_padicValNat_dvd (k : ℕ) : 2 ^ padicValNat 2 k ∣ k := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 k

private lemma inv_norm_natCast_le_self {k : ℕ} (hk : 1 ≤ k) :
    (‖(k : ℚ_[2])‖)⁻¹ ≤ (k : ℝ) := by
  have hknz : k ≠ 0 := by omega
  rw [Padic.norm_natCast_eq_zpow hknz, ← zpow_neg, neg_neg, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hk (two_pow_padicValNat_dvd k)

private lemma norm_ratCast_logSeriesQ_coeff_le (k : ℕ) :
    ‖(logSeriesQ.coeff k : ℚ_[2])‖ ≤ (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coeff_logSeriesQ_zero]
  · rw [logSeriesQ, PowerSeries.coeff_mk]
    simp only [hk, ↓reduceIte]
    push_cast
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact inv_norm_natCast_le_self (Nat.pos_of_ne_zero hk)

private lemma summable_mul_half_pow :
    Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
  simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)

end PadicHelpers

section DyadicLogAndMahler

/-- The $2$-adic matrix logarithm
$\sum_{k \ge 1} \frac{(-1)^{k + 1}}{k} Z^k \in M_\iota(\mathbb{Q}_2)$ of a finite-dimensional
integer matrix $Z$. -/
noncomputable def dyadicLog {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℤ) :
    Matrix ι ι ℚ_[2] :=
  Matrix.of fun i j ↦
    ∑' k : ℕ, (if k = 0 then (0 : ℚ_[2]) else (-1 : ℚ_[2]) ^ (k + 1) / (k : ℚ_[2])) *
      (((Z ^ k) i j : ℤ) : ℚ_[2])

/-- Entrywise series definition of `Matrix.dyadicLog`. -/
theorem dyadicLog_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι ℤ) (i j : ι) :
    dyadicLog Z i j =
      ∑' k : ℕ, (if k = 0 then (0 : ℚ_[2]) else (-1 : ℚ_[2]) ^ (k + 1) / (k : ℚ_[2])) *
        (((Z ^ k) i j : ℤ) : ℚ_[2]) :=
  rfl

private lemma dyadicLog_apply_eq_logSeriesQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℤ) (i j : ι) :
    dyadicLog Z i j = ∑' k : ℕ, (logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2]) := by
  rw [dyadicLog_def]
  congr 1
  ext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [coeff_logSeriesQ_zero]
  · rw [logSeriesQ, PowerSeries.coeff_mk]
    simp only [hk, ↓reduceIte]
    congr 1
    push_cast
    rfl

private lemma summable_norm_logSeriesQ_pow_Z {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℤ)
    (hZ : ∀ k : ℕ, 1 ≤ k → ∀ i j : ι, ‖(((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3))
    (n : ℕ) (i j : ι) :
    Summable (fun k : ℕ ↦ ‖((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2])‖) := by
  induction n generalizing i j with
  | zero =>
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    have h0 : (logSeriesQ ^ 0).coeff k = 0 := by
      simp only [pow_zero, PowerSeries.coeff_one, hk, ↓reduceIte]
    rw [h0, Rat.cast_zero, zero_mul, norm_zero]
  | succ n ih =>
    have h1 : ∀ m : ι, Summable (fun k : ℕ ↦
        ‖(logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i m : ℤ) : ℚ_[2])‖) := fun m ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) summable_mul_half_pow
      rw [norm_mul]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [coeff_logSeriesQ_zero]
      · have hZk : ‖(((Z ^ k) i m : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ k :=
          (hZ k (Nat.pos_of_ne_zero hk) i m).trans
            (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right k (k / 3)))
        exact mul_le_mul (norm_ratCast_logSeriesQ_coeff_le k) hZk (norm_nonneg _)
          (Nat.cast_nonneg k)
    have hprod : ∀ m : ι, Summable (fun k : ℕ ↦
        ‖∑ kl ∈ Finset.antidiagonal k,
          ((logSeriesQ.coeff kl.1 : ℚ_[2]) * (((Z ^ kl.1) i m : ℤ) : ℚ_[2])) *
            (((logSeriesQ ^ n).coeff kl.2 : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2]))‖) :=
      fun m ↦ summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun k ↦ (logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i m : ℤ) : ℚ_[2]))
        (g := fun k ↦ ((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j : ℤ) : ℚ_[2]))
        (h1 m) (ih m j)
    have hsum_m : Summable (fun k : ℕ ↦ ∑ m : ι,
        ‖∑ kl ∈ Finset.antidiagonal k,
          ((logSeriesQ.coeff kl.1 : ℚ_[2]) * (((Z ^ kl.1) i m : ℤ) : ℚ_[2])) *
            (((logSeriesQ ^ n).coeff kl.2 : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2]))‖) :=
      summable_sum fun m _ ↦ hprod m
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_m
    have hexpand : ((logSeriesQ ^ (n + 1)).coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2]) =
        ∑ m : ι, ∑ kl ∈ Finset.antidiagonal k,
          ((logSeriesQ.coeff kl.1 : ℚ_[2]) * (((Z ^ kl.1) i m : ℤ) : ℚ_[2])) *
            (((logSeriesQ ^ n).coeff kl.2 : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2])) := by
      rw [pow_succ', PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      have hkl_eq : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
      have hZmul : (((Z ^ k) i j : ℤ) : ℚ_[2]) =
          ∑ m : ι, (((Z ^ kl.1) i m : ℤ) : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2]) := by
        rw [← hkl_eq, pow_add, Matrix.mul_apply, Int.cast_sum]
        simp only [Int.cast_mul]
      rw [hZmul, Rat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hexpand]
    exact norm_sum_le _ _

private lemma tsum_logSeriesQ_pow_eq_dyadicLog_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℤ)
    (hZ : ∀ k : ℕ, 1 ≤ k → ∀ i j : ι, ‖(((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3))
    (n : ℕ) (i j : ι) :
    (∑' k : ℕ, ((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2])) =
      (dyadicLog Z ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    have hrhs : (dyadicLog Z ^ 0) i j = if i = j then 1 else 0 := by
      rw [pow_zero, Matrix.one_apply]
    rw [hrhs, pow_zero, tsum_eq_single 0]
    · rw [pow_zero, Matrix.one_apply]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, Rat.cast_one, one_mul]
      split_ifs <;> simp
    · intro k hk
      simp only [PowerSeries.coeff_one, hk, ↓reduceIte, Rat.cast_zero, zero_mul]
  | succ n ih =>
    have hpow_rhs : (dyadicLog Z ^ (n + 1)) i j =
        ∑ m : ι, dyadicLog Z i m * (dyadicLog Z ^ n) m j := by
      rw [pow_succ', Matrix.mul_apply]
    rw [hpow_rhs]
    have hmul_term : ∀ m : ι,
        dyadicLog Z i m * (dyadicLog Z ^ n) m j =
          ∑' k : ℕ, ∑ kl ∈ Finset.antidiagonal k,
            ((logSeriesQ.coeff kl.1 : ℚ_[2]) * (((Z ^ kl.1) i m : ℤ) : ℚ_[2])) *
              (((logSeriesQ ^ n).coeff kl.2 : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2])) := by
      intro m
      rw [← ih m j, dyadicLog_apply_eq_logSeriesQ]
      have hs1 := summable_norm_logSeriesQ_pow_Z Z hZ 1 i m
      simp only [pow_one] at hs1
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (f := fun k ↦ (logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i m : ℤ) : ℚ_[2]))
        (g := fun k ↦ ((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j : ℤ) : ℚ_[2]))
        hs1 (summable_norm_logSeriesQ_pow_Z Z hZ n m j)
    simp_rw [hmul_term]
    have hsum_m : ∀ m : ι, Summable (fun k : ℕ ↦ ∑ kl ∈ Finset.antidiagonal k,
        ((logSeriesQ.coeff kl.1 : ℚ_[2]) * (((Z ^ kl.1) i m : ℤ) : ℚ_[2])) *
          (((logSeriesQ ^ n).coeff kl.2 : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2]))) := by
      intro m
      have hs1 := summable_norm_logSeriesQ_pow_Z Z hZ 1 i m
      simp only [pow_one] at hs1
      exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun k ↦ (logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i m : ℤ) : ℚ_[2]))
        (g := fun k ↦ ((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j : ℤ) : ℚ_[2]))
        hs1 (summable_norm_logSeriesQ_pow_Z Z hZ n m j)).of_norm
    rw [← Summable.tsum_finsetSum (fun m _ ↦ hsum_m m)]
    congr 1
    ext k
    rw [Finset.sum_comm, pow_succ', PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hkl_eq : kl.1 + kl.2 = k := Finset.mem_antidiagonal.mp hkl
    have hZmul : (((Z ^ k) i j : ℤ) : ℚ_[2]) =
        ∑ m : ι, (((Z ^ kl.1) i m : ℤ) : ℚ_[2]) * (((Z ^ kl.2) m j : ℤ) : ℚ_[2]) := by
      rw [← hkl_eq, pow_add, Matrix.mul_apply, Int.cast_sum]
      simp only [Int.cast_mul]
    rw [hZmul, Rat.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

private lemma gaussNorm_one_descPochhammer_le_one (k : ℕ) :
    ((descPochhammer ℚ_[2] k : Polynomial ℚ_[2]) : PowerSeries ℚ_[2]).gaussNorm norm 1 ≤ 1 := by
  rw [PowerSeries.gaussNorm_eq]
  refine Real.iSup_le (fun n ↦ ?_) zero_le_one
  rw [one_pow, mul_one, Polynomial.coeff_coe]
  have hmap : descPochhammer ℚ_[2] k = (descPochhammer ℤ k).map (Int.castRingHom ℚ_[2]) :=
    (descPochhammer_map (Int.castRingHom ℚ_[2]) k).symm
  rw [hmap, Polynomial.coeff_map, eq_intCast]
  exact Padic.norm_int_le_one _

private noncomputable def mahlerSubTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (j₀ : ι) (Cr Z : Matrix ι ι ℤ) (k : ℕ) :
    PowerSeries.IsRestricted.subring (R := ℚ_[2]) 1 :=
  TauCeti.PowerSeries.polynomialToRestricted 1
    ((((∑ i : ι, w i * (Cr * Z ^ k) i j₀ : ℤ) : ℚ_[2]) / (k.factorial : ℚ_[2])) •
      descPochhammer ℚ_[2] k)

private lemma gaussNorm_mahlerSubTerm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (j₀ : ι) (Cr Z : Matrix ι ι ℤ)
    (hZ : ∀ k : ℕ, 1 ≤ k → ∀ i j : ι, ‖(((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3))
    (k : ℕ) :
    ((mahlerSubTerm w j₀ Cr Z k : PowerSeries ℚ_[2])).gaussNorm norm 1 ≤ (1 / 2 : ℝ) ^ (k / 3) := by
  have hcoeff_le : ∀ n : ℕ,
      ‖((mahlerSubTerm w j₀ Cr Z k : PowerSeries ℚ_[2])).coeff n‖ * (1 : ℝ) ^ n ≤
        (1 / 2 : ℝ) ^ (k / 3) := fun n ↦ by
    rw [one_pow, mul_one, mahlerSubTerm, TauCeti.PowerSeries.coe_polynomialToRestricted,
      Polynomial.coe_smul, PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
    have hp : ‖((descPochhammer ℚ_[2] k : Polynomial ℚ_[2]) : PowerSeries ℚ_[2]).coeff n‖ ≤ 1 := by
      have hp_rest := TauCeti.PowerSeries.isRestricted_polynomial (c := 1) (descPochhammer ℚ_[2] k)
      have hle := PowerSeries.le_gaussNorm norm 1 _
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hp_rest) n
      rw [one_pow, mul_one] at hle
      exact hle.trans (gaussNorm_one_descPochhammer_le_one k)
    have hlin : ‖((∑ i : ι, w i * (Cr * Z ^ k) i j₀ : ℤ) : ℚ_[2])‖ ≤
        (1 / 2 : ℝ) ^ (k + k / 3) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [zero_add, Nat.zero_div, pow_zero]
        exact Padic.norm_int_le_one _
      · rw [Int.cast_sum]
        refine norm_finset_sum_le_of_le Finset.univ _ (by positivity) fun i _ ↦ ?_
        rw [Int.cast_mul, norm_mul]
        have hentry : ‖(((Cr * Z ^ k) i j₀ : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := by
          rw [Matrix.mul_apply, Int.cast_sum]
          refine norm_finset_sum_le_of_le Finset.univ _ (by positivity) fun m _ ↦ ?_
          rw [Int.cast_mul, norm_mul]
          exact (mul_le_mul (Padic.norm_int_le_one _)
            (hZ k (Nat.pos_of_ne_zero hk) m j₀) (norm_nonneg _) zero_le_one).trans (by linarith)
        exact (mul_le_mul (Padic.norm_int_le_one _) hentry (norm_nonneg _)
          zero_le_one).trans (by linarith)
    have hfac : (2 : ℝ) ^ (-(k : ℝ)) ≤ ‖(k.factorial : ℚ_[2])‖ := by
      have h := Padic.rpow_neg_div_le_norm_factorial (p := 2) k
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h
    have hfac_pos : 0 < ‖(k.factorial : ℚ_[2])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hdiv : ‖((∑ i : ι, w i * (Cr * Z ^ k) i j₀ : ℤ) : ℚ_[2]) / (k.factorial : ℚ_[2])‖ ≤
        (1 / 2 : ℝ) ^ (k / 3) := by
      rw [norm_div, div_le_iff₀ hfac_pos]
      refine hlin.trans ?_
      have h2k : (1 / 2 : ℝ) ^ (k + k / 3) = (1 / 2 : ℝ) ^ (k / 3) * (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ k)]
        congr 1
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) k, Real.rpow_neg (by positivity)]
      rw [h2k]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    exact (mul_le_mul hdiv hp (norm_nonneg _) (by positivity)).trans (by linarith)
  rw [PowerSeries.gaussNorm_eq]
  exact Real.iSup_le hcoeff_le (by positivity)

/-- **Dyadic Mahler falling-factorial interpolation of matrix progressions**: given
$C \in M_\iota(\mathbb{Z})$, $M, r \in \mathbb{N}$, $w : \iota \to \mathbb{Z}$, and $j_0 \in \iota$,
if $Z = C^M - I$ satisfies $\|Z^k_{i, j}\|_2 \le 2^{-(k + \lfloor k / 3 \rfloor)}$ for all
$k \ge 1$, then there exists a restricted power series $f \in \mathbb{Q}_2\langle X \rangle$
(radius $1$) interpolating $\sum_i w_i (C^{r + M q})_{i, j_0}$ at every $q \in \mathbb{N}$ whose
$n$-th Taylor coefficient equals
$\frac{1}{n!} \sum_i w_i (C^r (\mathrm{dyadicLog}\, Z)^n)_{i, j_0}$. -/
theorem exists_isRestricted_evalAt_nat_and_coeff_dyadicLog {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (j₀ : ι) (C : Matrix ι ι ℤ) (M r : ℕ)
    (hZ : ∀ k : ℕ, 1 ≤ k → ∀ i j : ι,
      ‖((((C ^ M - 1) ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3)) :
    ∃ f : PowerSeries ℚ_[2],
      f.IsRestricted 1 ∧
      (∀ q : ℕ, f.evalAt (q : ℚ_[2]) =
        ((∑ i : ι, w i * (C ^ (r + M * q)) i j₀ : ℤ) : ℚ_[2])) ∧
      (∀ n : ℕ, f.coeff n =
        (1 / (n.factorial : ℚ_[2])) *
          ∑ i : ι, (w i : ℚ_[2]) *
            (((C ^ r).map (Int.cast : ℤ → ℚ_[2]) * dyadicLog (C ^ M - 1) ^ n :
              Matrix ι ι ℚ_[2]) i j₀)) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let S := PowerSeries.IsRestricted.subring (R := ℚ_[2]) 1
  let Z : Matrix ι ι ℤ := C ^ M - 1
  have hsum_S : Summable (fun k : ℕ ↦ mahlerSubTerm w j₀ (C ^ r) Z k) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k / 3)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (Nat.tendsto_div_const_atTop (by decide : 3 ≠ 0))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htend
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm]
    exact gaussNorm_mahlerSubTerm_le w j₀ (C ^ r) Z hZ k
  let F_sub : S := ∑' k : ℕ, mahlerSubTerm w j₀ (C ^ r) Z k
  refine ⟨(F_sub : PowerSeries ℚ_[2]), F_sub.2, fun q ↦ ?_, fun n ↦ ?_⟩
  · have hq_norm : ‖(q : ℚ_[2])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (q : ℤ)
    let evHom : S →+* ℚ_[2] := PowerSeries.IsRestricted.evalAtHom ℚ_[2] hq_norm
    have hev_cont : Continuous evHom := by
      refine AddMonoidHomClass.continuous_of_bound evHom 1 fun g ↦ ?_
      rw [one_mul, PowerSeries.IsRestricted.evalAtHom_apply, TauCeti.PowerSeries.norm_eq_gaussNorm]
      exact PowerSeries.norm_evalAt_le_gaussNorm
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted g.2) hq_norm
    have hhasSum := hsum_S.hasSum.map evHom hev_cont
    rw [← PowerSeries.IsRestricted.evalAtHom_apply hq_norm F_sub, ← hhasSum.tsum_eq]
    have htsum : (∑' b : ℕ, (⇑evHom ∘ fun k ↦ mahlerSubTerm w j₀ (C ^ r) Z k) b) =
        ∑ k ∈ Finset.range (q + 1), evHom (mahlerSubTerm w j₀ (C ^ r) Z k) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [Function.comp_apply, PowerSeries.IsRestricted.evalAtHom_apply hq_norm, mahlerSubTerm,
        TauCeti.PowerSeries.coe_polynomialToRestricted, PowerSeries.evalAt_coe, map_smul,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, smul_eq_mul, descPochhammer_eval_natCast_of_lt hk, mul_zero]
    rw [htsum]
    have hterm : ∀ k ∈ Finset.range (q + 1),
        evHom (mahlerSubTerm w j₀ (C ^ r) Z k) =
          ((∑ i : ι, w i * ((q.choose k : ℤ) • (C ^ r * Z ^ k)) i j₀ : ℤ) : ℚ_[2]) := by
      intro k _
      rw [PowerSeries.IsRestricted.evalAtHom_apply hq_norm, mahlerSubTerm,
        TauCeti.PowerSeries.coe_polynomialToRestricted, PowerSeries.evalAt_coe, map_smul,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
        Polynomial.map_id, smul_eq_mul, descPochhammer_eval_eq_descFactorial]
      have hdesc : (q.descFactorial k : ℚ_[2]) = (k.factorial : ℚ_[2]) * (q.choose k : ℚ_[2]) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose q k
      have hfnz : (k.factorial : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hsmul_z : (∑ i : ι, w i * ((q.choose k : ℤ) • (C ^ r * Z ^ k)) i j₀ : ℤ) =
          (q.choose k : ℤ) * (∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hdesc, hsmul_z, Int.cast_mul, Int.cast_natCast]
      field_simp [hfnz]
    rw [Finset.sum_congr rfl hterm]
    have hbinom : C ^ (r + M * q) = ∑ k ∈ Finset.range (q + 1),
        (q.choose k : ℤ) • (C ^ r * Z ^ k) := by
      have h1Z : 1 + Z = C ^ M := by dsimp [Z]; rw [add_sub_cancel]
      have hcomm : Commute Z (1 : Matrix ι ι ℤ) := Commute.one_right Z
      have hnat_smul : ∀ k : ℕ,
          Z ^ k * 1 ^ (q - k) * (q.choose k : Matrix ι ι ℤ) = (q.choose k : ℤ) • Z ^ k := by
        intro k
        ext a b
        simp only [one_pow, mul_one, Matrix.mul_apply, Matrix.natCast_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single b
          (fun m _ hmb ↦ by simp only [hmb, ↓reduceIte, Nat.cast_zero, mul_zero])
          (fun hb ↦ absurd (Finset.mem_univ b) hb)]
        simp only [↓reduceIte, mul_comm]
      calc C ^ (r + M * q)
          = C ^ r * (C ^ M) ^ q := by rw [pow_add, pow_mul]
        _ = C ^ r * (Z + 1) ^ q := by rw [add_comm Z 1, h1Z]
        _ = C ^ r * ∑ k ∈ Finset.range (q + 1), Z ^ k * 1 ^ (q - k) * (q.choose k : ℕ) := by
              rw [hcomm.add_pow]
        _ = ∑ k ∈ Finset.range (q + 1), (q.choose k : ℤ) • (C ^ r * Z ^ k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hnat_smul, Algebra.mul_smul_comm]
    rw [hbinom]
    simp only [Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
    rw [Finset.sum_comm]
  · let cHom : S →+ ℚ_[2] := (PowerSeries.coeff n).toAddMonoidHom.comp S.subtype.toAddMonoidHom
    have hc_cont : Continuous cHom := by
      refine AddMonoidHomClass.continuous_of_bound cHom 1 fun g ↦ ?_
      simpa [cHom] using TauCeti.PowerSeries.norm_coeff_mul_pow_le g n
    have hhasSum := hsum_S.hasSum.map cHom hc_cont
    change cHom F_sub = _
    rw [← hhasSum.tsum_eq]
    have hterm : ∀ k : ℕ, cHom (mahlerSubTerm w j₀ (C ^ r) Z k) =
        (1 / (n.factorial : ℚ_[2])) * (((logSeriesQ ^ n).coeff k : ℚ_[2]) *
          ((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2])) := fun k ↦ by
      change ((mahlerSubTerm w j₀ (C ^ r) Z k : PowerSeries ℚ_[2])).coeff n = _
      rw [mahlerSubTerm, TauCeti.PowerSeries.coe_polynomialToRestricted, Polynomial.coe_smul,
        PowerSeries.coeff_smul, Polynomial.coeff_coe, smul_eq_mul]
      have hmap : descPochhammer ℚ_[2] k = (descPochhammer ℚ k).map (algebraMap ℚ ℚ_[2]) :=
        (descPochhammer_map (algebraMap ℚ ℚ_[2]) k).symm
      rw [hmap, Polynomial.coeff_map, eq_ratCast]
      have hid := congrArg (Rat.cast : ℚ → ℚ_[2]) (descPochhammer_coeff_div_factorial_eq k n)
      push_cast at hid
      calc (((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2]) / (k.factorial : ℚ_[2])) *
              ((descPochhammer ℚ k).coeff n : ℚ_[2])
          = (((descPochhammer ℚ k).coeff n : ℚ_[2]) / (k.factorial : ℚ_[2])) *
              ((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2]) := by ring
        _ = (((logSeriesQ ^ n).coeff k : ℚ_[2]) / (n.factorial : ℚ_[2])) *
              ((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2]) := by rw [hid]
        _ = (1 / (n.factorial : ℚ_[2])) * (((logSeriesQ ^ n).coeff k : ℚ_[2]) *
              ((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2])) := by ring
    simp_rw [Function.comp_apply, hterm, tsum_mul_left]
    congr 1
    have hexp : ∀ k : ℕ, ((logSeriesQ ^ n).coeff k : ℚ_[2]) *
        ((∑ i : ι, w i * (C ^ r * Z ^ k) i j₀ : ℤ) : ℚ_[2]) =
        ∑ i : ι, ∑ m : ι, (w i : ℚ_[2]) * ((C ^ r) i m : ℚ_[2]) *
          (((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j₀ : ℤ) : ℚ_[2])) := fun k ↦ by
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    simp_rw [hexp]
    have hs_m : ∀ m : ι, Summable (fun k : ℕ ↦
        ((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j₀ : ℤ) : ℚ_[2])) :=
      fun m ↦ (summable_norm_logSeriesQ_pow_Z Z hZ n m j₀).of_norm
    have hs_im : ∀ i m : ι, Summable (fun k : ℕ ↦
        (w i : ℚ_[2]) * ((C ^ r) i m : ℚ_[2]) *
          (((logSeriesQ ^ n).coeff k : ℚ_[2]) * (((Z ^ k) m j₀ : ℤ) : ℚ_[2]))) :=
      fun i m ↦ (hs_m m).mul_left _
    rw [Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun m _ ↦ hs_im i m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun m _ ↦ hs_im i m)]
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [tsum_mul_left, tsum_logSeriesQ_pow_eq_dyadicLog_pow Z hZ n m j₀, mul_assoc]

/-- First-order $2$-adic remainder bound for `Matrix.dyadicLog`: if every entry of $Z$ is
divisible by $4$, then $\|(\mathrm{dyadicLog}\, Z)_{i, j} - Z_{i, j}\|_2 \le 1 / 8$. -/
theorem norm_dyadicLog_sub_le_eighth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℤ) (hZ4 : ∀ i j : ι, (4 : ℤ) ∣ Z i j) (i j : ι) :
    ‖dyadicLog Z i j - (Z i j : ℚ_[2])‖ ≤ (1 / 8 : ℝ) := by
  have hZk4 : ∀ k : ℕ, ∀ a b : ι, ((4 : ℤ) ^ k) ∣ (Z ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro a b
      rw [pow_succ', pow_succ', Matrix.mul_apply]
      exact Finset.dvd_sum fun m _ ↦ mul_dvd_mul (hZ4 a m) (ih m b)
  have hZ_norm : ∀ k : ℕ, 1 ≤ k → ∀ a b : ι,
      ‖(((Z ^ k) a b : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := by
    intro k _ a b
    have hdvd2 : ((2 : ℤ) ^ (2 * k)) ∣ (Z ^ k) a b := by
      rw [pow_mul]; simpa using hZk4 k a b
    exact ((norm_int_dvd_pow_two_iff _ (2 * k)).mpr hdvd2).trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
  have hterm_le : ∀ k : ℕ, 2 ≤ k →
      ‖(logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 8 : ℝ) := by
    intro k hk2
    let z : ℤ := (Z ^ k) i j
    change ‖(logSeriesQ.coeff k : ℚ_[2]) * (z : ℚ_[2])‖ ≤ 1 / 8
    have hknz : k ≠ 0 := by omega
    rw [norm_mul, logSeriesQ, PowerSeries.coeff_mk]
    simp only [hknz, ↓reduceIte]
    push_cast
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
      Padic.norm_natCast_eq_zpow hknz, ← zpow_neg, neg_neg, zpow_natCast]
    have hz_norm : ‖(z : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (2 * k) := by
      refine (norm_int_dvd_pow_two_iff z (2 * k)).mpr ?_
      rw [pow_mul]; simpa [z] using hZk4 k i j
    have hv_le : padicValNat 2 k + 3 ≤ 2 * k := by
      have hk_dvd : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) (two_pow_padicValNat_dvd k)
      have hpow_gt : padicValNat 2 k + 1 ≤ 2 ^ padicValNat 2 k := by
        have := Nat.lt_two_pow_self (n := padicValNat 2 k); omega
      rcases eq_or_ne k 2 with rfl | hk3
      · have hv2 : padicValNat 2 2 = 1 := by
          rw [Nat.padicValNat_def]
          exact Nat.multiplicity_self (by decide)
        omega
      · omega
    calc (2 : ℝ) ^ padicValNat 2 k * ‖(z : ℚ_[2])‖
        ≤ (2 : ℝ) ^ padicValNat 2 k * (1 / 2 : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hz_norm (by positivity)
      _ ≤ 1 / 8 := by
          have hsub : 2 * k = padicValNat 2 k + (2 * k - padicValNat 2 k) := by omega
          rw [hsub, pow_add, ← mul_assoc]
          have h1 : (2 : ℝ) ^ padicValNat 2 k * (1 / 2 : ℝ) ^ padicValNat 2 k = 1 := by
            rw [← mul_pow]; norm_num
          rw [h1, one_mul]
          calc (1 / 2 : ℝ) ^ (2 * k - padicValNat 2 k) ≤ (1 / 2 : ℝ) ^ 3 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            _ = 1 / 8 := by norm_num
  let g (k : ℕ) : ℚ_[2] := (logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2])
  have hs0 : Summable g := by
    have h := (summable_norm_logSeriesQ_pow_Z Z hZ_norm 1 i j).of_norm
    simpa only [pow_one] using h
  have hs1 : Summable (fun k : ℕ ↦ g (k + 1)) := hs0.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun k : ℕ ↦ g (k + 2)) := hs1.comp_injective (add_left_injective 1)
  rw [dyadicLog_apply_eq_logSeriesQ]
  change ‖(∑' k : ℕ, g k) - (Z i j : ℚ_[2])‖ ≤ 1 / 8
  rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have hg0 : g 0 = 0 := by simp [g, coeff_logSeriesQ_zero]
  have hg1 : g 1 = (Z i j : ℚ_[2]) := by simp [g, logSeriesQ]
  rw [hg0, zero_add, hg1, add_sub_cancel_left]
  exact norm_tsum_le_of_le hs2 (by positivity) fun k ↦ hterm_le (k + 2) (by omega)

/-- Second-order $2$-adic remainder bound for `Matrix.dyadicLog`: if $Z = 2 W$ and every entry of
$W^3$ is even, then
$\|\frac{1}{2} (\mathrm{dyadicLog}\, Z)_{i, j} - (W - W^2)_{i, j}\|_2 \le 1 / 4$. -/
theorem norm_half_dyadicLog_sub_le_fourth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℤ) (hZW : Z = (2 : ℤ) • W)
    (hW3 : ∀ a b : ι, (2 : ℤ) ∣ (W ^ 3) a b) (i j : ι) :
    ‖(1 / 2 : ℚ_[2]) * dyadicLog Z i j - (((W - W ^ 2) i j : ℤ) : ℚ_[2])‖ ≤ (1 / 4 : ℝ) := by
  have hWk_dvd : ∀ k : ℕ, ∀ a b : ι, ((2 : ℤ) ^ (k / 3)) ∣ (W ^ k) a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 3 with hk3 | hk3
      · intro a b
        rw [Nat.div_eq_of_lt hk3, pow_zero]
        exact one_dvd _
      · intro a b
        have hdiv : k / 3 = 1 + (k - 3) / 3 := by omega
        have hpow_eq : W ^ k = W ^ 3 * W ^ (k - 3) := by
          rw [← pow_add, show 3 + (k - 3) = k by omega]
        rw [hdiv, pow_add, pow_one, hpow_eq, Matrix.mul_apply]
        exact Finset.dvd_sum fun m _ ↦ mul_dvd_mul (hW3 a m) (ih (k - 3) (by omega) m b)
  have hZ_norm : ∀ k : ℕ, 1 ≤ k → ∀ a b : ι,
      ‖(((Z ^ k) a b : ℤ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := by
    intro k _ a b
    refine (norm_int_dvd_pow_two_iff _ (k + k / 3)).mpr ?_
    rw [hZW, smul_pow, Matrix.smul_apply, smul_eq_mul, pow_add]
    exact mul_dvd_mul_left ((2 : ℤ) ^ k) (hWk_dvd k a b)
  have hterm_B : ∀ k : ℕ, 3 ≤ k →
      ‖(1 / 2 : ℚ_[2]) * ((logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2]))‖ ≤
        (1 / 4 : ℝ) := by
    intro k hk3
    let z : ℤ := (Z ^ k) i j
    change ‖(1 / 2 : ℚ_[2]) * ((logSeriesQ.coeff k : ℚ_[2]) * (z : ℚ_[2]))‖ ≤ 1 / 4
    have hknz : k ≠ 0 := by omega
    have h2norm : ‖(1 / 2 : ℚ_[2])‖ = 2 := by
      have : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
      rw [norm_div, norm_one, this, one_div, inv_inv]
    rw [norm_mul, h2norm, norm_mul, logSeriesQ, PowerSeries.coeff_mk]
    simp only [hknz, ↓reduceIte]
    push_cast
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
      Padic.norm_natCast_eq_zpow hknz, ← zpow_neg, neg_neg, zpow_natCast]
    have hz_n : ‖(z : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + k / 3) := hZ_norm k (by omega) i j
    have hv_le : padicValNat 2 k + 3 ≤ k + k / 3 := by
      have hk_dvd : 2 ^ padicValNat 2 k ≤ k := Nat.le_of_dvd (by omega) (two_pow_padicValNat_dvd k)
      rcases eq_or_ne k 3 with rfl | hk4
      · have hv3 : padicValNat 2 3 = 0 := by
          rw [Nat.padicValNat_def]
          exact multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)
        omega
      · rcases eq_or_ne k 4 with rfl | hk5
        · have hv4 : padicValNat 2 4 = 2 := by
            have hn4 : ‖((4 : ℕ) : ℚ_[2])‖ = (2 : ℝ) ^ (-2 : ℤ) := by
              have h4eq : ((4 : ℕ) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 2 := by norm_num
              rw [h4eq, norm_pow, Padic.norm_p]
              norm_num
            rw [Padic.norm_natCast_eq_zpow (by decide : (4 : ℕ) ≠ 0), Nat.cast_ofNat] at hn4
            have hexp :=
              (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hn4
            omega
          omega
        · rcases le_or_gt (padicValNat 2 k) 1 with hv1 | hv2
          · omega
          · have h2pow : ∀ v : ℕ, 2 ≤ v → v + 2 ≤ 2 ^ v := by
              intro v hv
              induction v with
              | zero => omega
              | succ m ih =>
                rcases eq_or_ne m 1 with rfl | hm
                · decide
                · have := ih (by omega)
                  rw [pow_succ]
                  omega
            have := h2pow (padicValNat 2 k) (by omega)
            omega
    calc (2 : ℝ) * ((2 : ℝ) ^ padicValNat 2 k * ‖(z : ℚ_[2])‖)
        = (2 : ℝ) ^ (padicValNat 2 k + 1) * ‖(z : ℚ_[2])‖ := by
          rw [pow_succ']; ring
      _ ≤ (2 : ℝ) ^ (padicValNat 2 k + 1) * (1 / 2 : ℝ) ^ (k + k / 3) :=
          mul_le_mul_of_nonneg_left hz_n (by positivity)
      _ ≤ 1 / 4 := by
          have hsub : k + k / 3 = (padicValNat 2 k + 1) + (k + k / 3 - (padicValNat 2 k + 1)) := by
            omega
          rw [hsub, pow_add (1 / 2 : ℝ), ← mul_assoc]
          have h1 : (2 : ℝ) ^ (padicValNat 2 k + 1) *
              (1 / 2 : ℝ) ^ (padicValNat 2 k + 1) = 1 := by
            rw [← mul_pow]; norm_num
          rw [h1, one_mul]
          calc (1 / 2 : ℝ) ^ (k + k / 3 - (padicValNat 2 k + 1)) ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            _ = 1 / 4 := by norm_num
  let g (k : ℕ) : ℚ_[2] :=
    (1 / 2 : ℚ_[2]) * ((logSeriesQ.coeff k : ℚ_[2]) * (((Z ^ k) i j : ℤ) : ℚ_[2]))
  have hs0 : Summable g := by
    have h := (summable_norm_logSeriesQ_pow_Z Z hZ_norm 1 i j).of_norm
    simp only [pow_one] at h
    exact h.mul_left (1 / 2 : ℚ_[2])
  have hs1 : Summable (fun k : ℕ ↦ g (k + 1)) := hs0.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun k : ℕ ↦ g (k + 2)) := hs1.comp_injective (add_left_injective 1)
  have hs3 : Summable (fun k : ℕ ↦ g (k + 3)) := hs2.comp_injective (add_left_injective 1)
  rw [dyadicLog_apply_eq_logSeriesQ, ← tsum_mul_left]
  change ‖(∑' k : ℕ, g k) - (((W - W ^ 2) i j : ℤ) : ℚ_[2])‖ ≤ 1 / 4
  rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
  have hg0 : g 0 = 0 := by simp [g, coeff_logSeriesQ_zero]
  have hg1 : g 1 = (W i j : ℚ_[2]) := by
    dsimp [g]
    have hL1 : (logSeriesQ.coeff 1 : ℚ_[2]) = 1 := by simp [logSeriesQ]
    have hZ1 : (((Z ^ 1) i j : ℤ) : ℚ_[2]) = 2 * (W i j : ℚ_[2]) := by
      rw [pow_one, hZW, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    rw [hL1, hZ1]
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    field_simp [h2]
  have hg2 : g 2 = -(((W ^ 2) i j : ℤ) : ℚ_[2]) := by
    dsimp [g]
    have hL2 : (logSeriesQ.coeff 2 : ℚ_[2]) = -(1 / 2) := by
      rw [logSeriesQ, PowerSeries.coeff_mk]
      norm_num
    have hZ2 : (((Z ^ 2) i j : ℤ) : ℚ_[2]) = 4 * (((W ^ 2) i j : ℤ) : ℚ_[2]) := by
      rw [hZW, smul_pow, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]; norm_num
    rw [hL2, hZ2]
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    field_simp [h2]
    ring
  have hV : (((W - W ^ 2) i j : ℤ) : ℚ_[2]) = (W i j : ℚ_[2]) - (((W ^ 2) i j : ℤ) : ℚ_[2]) := by
    rw [Matrix.sub_apply, Int.cast_sub]
  have hlead : g 0 + (g 1 + (g 2 + ∑' k : ℕ, g (k + 3))) - (((W - W ^ 2) i j : ℤ) : ℚ_[2]) =
      ∑' k : ℕ, g (k + 3) := by
    rw [hg0, hg1, hg2, hV]; ring
  rw [hlead]
  exact norm_tsum_le_of_le hs3 (by positivity) fun k ↦ hterm_B (k + 3) (by omega)

end DyadicLogAndMahler

end Matrix
