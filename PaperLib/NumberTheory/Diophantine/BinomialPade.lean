module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Binomial

import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.Binomial

/-!
# Jacobi Binomial Padé Approximants and Dyadic Power Obstructions

This module constructs the classical Jacobi `(p, q)` rational Padé approximants
`Polynomial.binomialPadeNum` and `Polynomial.binomialPadeDen` over `ℚ` to the binomial series
`(1 + X) ^ ν`, proves their `X ^ (p + q + 1)` Padé approximation order and non-vanishing Wronskian
determinant, establishes denominator-clearing and `2`-adic integrality bounds at `ν = 1 / d`, and
derives quantitative Diophantine obstructions for integers `y` whose `d`-th power approximates
`1 + 2 ^ a` modulo `2 ^ b`.

## Main declarations

- `Polynomial.binomialTrunc`, `Polynomial.binomialPadeNum`, `Polynomial.binomialPadeDen`:
  degree-`N` truncated binomial polynomial and Jacobi `(p, q)` Padé numerator and denominator
  polynomials over `ℚ`.
- `Polynomial.X_pow_dvd_binomialPade_sub`: Padé order identity showing that `X ^ (p + q + 1)`
  divides `binomialPadeNum p q ν - binomialTrunc (p + q) ν * binomialPadeDen p q ν` for every
  `ν : ℚ`.
- `Polynomial.binomialPade_wronskian`: determinant identity showing that
  `binomialPadeNum (p + 1) q ν * binomialPadeDen p q ν -
    binomialPadeNum p q ν * binomialPadeDen (p + 1) q ν`
  equals `C (Ring.choose (q + ν) (p + 1) * Ring.choose (p - ν) q) * X ^ (p + q + 1)`.
- `Nat.dyadic_binomialPade_obstruction_odd`, `Nat.dyadic_binomialPade_obstruction_sq`:
  quantitative Diophantine upper bounds on `2 ^ ((p₀ + q₀ + 1) * a')` when `2 ^ b` divides
  `y ^ d - (1 + 2 ^ a)` for odd `d ≥ 3` and for `d = 2`.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

/-- Degree-`N` truncation `∑ n ∈ range (N + 1), C (Ring.choose ν n) * X ^ n` of the binomial
series `(1 + X) ^ ν` over `ℚ`. -/
@[expose]
noncomputable def binomialTrunc (N : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ n ∈ range (N + 1), C (Ring.choose ν n) * X ^ n

/-- Explicit formula for `Polynomial.binomialTrunc`. -/
theorem binomialTrunc_def (N : ℕ) (ν : ℚ) :
    binomialTrunc N ν = ∑ n ∈ range (N + 1), C (Ring.choose ν n) * X ^ n :=
  rfl

/-- Jacobi `(p, q)` Padé numerator polynomial for `(1 + X) ^ ν` over `ℚ`:
`∑ k ∈ range (p + 1), C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) * X ^ k`. -/
@[expose]
noncomputable def binomialPadeNum (p q : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ k ∈ range (p + 1), C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) * X ^ k

/-- Explicit formula for `Polynomial.binomialPadeNum`. -/
theorem binomialPadeNum_def (p q : ℕ) (ν : ℚ) :
    binomialPadeNum p q ν =
      ∑ k ∈ range (p + 1), C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) * X ^ k :=
  rfl

/-- Jacobi `(p, q)` Padé denominator polynomial for `(1 + X) ^ ν` over `ℚ`:
`∑ k ∈ range (q + 1), C (((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k) * X ^ k`. -/
@[expose]
noncomputable def binomialPadeDen (p q : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ k ∈ range (q + 1), C (((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k) * X ^ k

/-- Explicit formula for `Polynomial.binomialPadeDen`. -/
theorem binomialPadeDen_def (p q : ℕ) (ν : ℚ) :
    binomialPadeDen p q ν =
      ∑ k ∈ range (q + 1), C (((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k) * X ^ k :=
  rfl

/-- Duality between the Jacobi `(p, q)` Padé denominator at `ν` and the `(q, p)` Padé numerator
at `-ν`. -/
theorem binomialPadeDen_eq_num_neg (p q : ℕ) (ν : ℚ) :
    binomialPadeDen p q ν = binomialPadeNum q p (-ν) := by
  simp only [binomialPadeDen_def, binomialPadeNum_def]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_comm q p, sub_eq_add_neg]

/-- Coefficient formula for `Polynomial.binomialTrunc`. -/
@[simp] theorem coeff_binomialTrunc (N : ℕ) (ν : ℚ) (n : ℕ) :
    (binomialTrunc N ν).coeff n = if n ≤ N then Ring.choose ν n else 0 := by
  rw [binomialTrunc_def, finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  by_cases hn : n ≤ N
  · have hmem : n ∈ range (N + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single n (fun k _ hkn ↦ by simp [hkn.symm]) (fun h ↦ (h hmem).elim)]; simp [hn]
  · simp only [hn, ↓reduceIte]
    exact sum_eq_zero fun k hk ↦ by simp [show n ≠ k by rw [mem_range] at hk; omega]

/-- Coefficient formula for `Polynomial.binomialPadeNum`. -/
@[simp] theorem coeff_binomialPadeNum (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (binomialPadeNum p q ν).coeff k =
      if k ≤ p then ((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k else 0 := by
  rw [binomialPadeNum_def, finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ p
  · have hmem : k ∈ range (p + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm]) (fun h ↦ (h hmem).elim)]; simp [hk]
  · simp only [hk, ↓reduceIte]
    exact sum_eq_zero fun j hj ↦ by simp [show k ≠ j by rw [mem_range] at hj; omega]

/-- Coefficient formula for `Polynomial.binomialPadeDen`. -/
@[simp] theorem coeff_binomialPadeDen (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (binomialPadeDen p q ν).coeff k =
      if k ≤ q then ((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k else 0 := by
  rw [binomialPadeDen_eq_num_neg, coeff_binomialPadeNum, Nat.add_comm q p, sub_eq_add_neg]

private lemma natDegree_binomialPadeNum_le (p q : ℕ) (ν : ℚ) :
    (binomialPadeNum p q ν).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; rw [coeff_binomialPadeNum]
  have hnp : ¬ n ≤ p := by omega
  simp [hnp]

private lemma natDegree_binomialPadeDen_le (p q : ℕ) (ν : ℚ) :
    (binomialPadeDen p q ν).natDegree ≤ q := by
  rw [binomialPadeDen_eq_num_neg]; exact natDegree_binomialPadeNum_le q p (-ν)

private lemma coeff_binomialTrunc_eq_powerSeries (N : ℕ) (ν : ℚ) {n : ℕ} (hn : n ≤ N) :
    (binomialTrunc N ν).coeff n = PowerSeries.coeff n (PowerSeries.binomialSeries ℚ ν) := by
  rw [coeff_binomialTrunc, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]; simp [hn]

private lemma coeff_pow_eq_powerSeries_of_le {N : ℕ} {P : ℚ[X]} {φ : PowerSeries ℚ}
    (h : ∀ n ≤ N, P.coeff n = PowerSeries.coeff n φ) :
    ∀ (d : ℕ) {n : ℕ}, n ≤ N → (P ^ d).coeff n = PowerSeries.coeff n (φ ^ d)
  | 0, n, _ => by simp [coeff_one, PowerSeries.coeff_one]
  | d + 1, n, hn => by
    rw [pow_succ, pow_succ, coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := mem_antidiagonal.mp hij
    rw [coeff_pow_eq_powerSeries_of_le h d (by omega), h ij.2 (by omega)]

/-- Raising `binomialTrunc N (1 / d)` to the `d`-th power (`1 ≤ d`) agrees with `1 + X` modulo
`X ^ (N + 1)`. -/
theorem X_pow_dvd_binomialTrunc_pow_sub_one_add_X (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    X ^ (N + 1) ∣ (binomialTrunc N (1 / (d : ℚ))) ^ d - (1 + X) := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hn_le : n ≤ N := by omega
  have hpow_ps : (PowerSeries.binomialSeries ℚ (1 / (d : ℚ))) ^ d = 1 + PowerSeries.X := by
    have hadd : ∀ m : ℕ,
        (PowerSeries.binomialSeries ℚ (1 / (d : ℚ))) ^ m =
          PowerSeries.binomialSeries ℚ ((m : ℚ) * (1 / (d : ℚ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]
        congr 1; push_cast; ring
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hadd d, mul_one_div_cancel hd_ne]
    simpa using PowerSeries.binomialSeries_nat (A := ℚ) (R := ℚ) 1
  rw [coeff_sub,
    coeff_pow_eq_powerSeries_of_le (fun m hm ↦ coeff_binomialTrunc_eq_powerSeries N _ hm) d hn_le,
    hpow_ps]
  rcases n with _ | _ | n <;> simp [coeff_one, coeff_X, PowerSeries.coeff_one, PowerSeries.coeff_X]

private lemma X_pow_dvd_binomialTrunc_mul_neg_sub_one (N : ℕ) (ν : ℚ) :
    X ^ (N + 1) ∣ binomialTrunc N ν * binomialTrunc N (-ν) - 1 := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hn_le : n ≤ N := by omega
  rw [coeff_sub, coeff_mul]
  have hsum : (∑ x ∈ antidiagonal n,
      (binomialTrunc N ν).coeff x.1 * (binomialTrunc N (-ν)).coeff x.2) =
      PowerSeries.coeff n (PowerSeries.binomialSeries ℚ ν * PowerSeries.binomialSeries ℚ (-ν)) := by
    rw [PowerSeries.coeff_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := mem_antidiagonal.mp hij
    rw [coeff_binomialTrunc_eq_powerSeries N ν (by omega),
      coeff_binomialTrunc_eq_powerSeries N (-ν) (by omega)]
  rw [hsum, ← PowerSeries.binomialSeries_add, add_neg_cancel, PowerSeries.binomialSeries_zero,
    coeff_one, PowerSeries.coeff_one, sub_self]

private lemma binomialPadeNum_pascal (p q : ℕ) (ν : ℚ) :
    binomialPadeNum (p + 1) (q + 1) ν =
      binomialPadeNum p (q + 1) ν + binomialPadeNum (p + 1) q ν + X * binomialPadeNum p q ν := by
  ext k
  rw [coeff_binomialPadeNum]
  simp only [coeff_add, coeff_binomialPadeNum]
  rcases k with _ | k
  · simp only [zero_le, ↓reduceIte, coeff_X_mul_zero, add_zero, Ring.choose_zero_right, mul_one,
      Nat.sub_zero]
    have hp : (p + 1 + (q + 1)).choose (q + 1) =
        (p + (q + 1)).choose (q + 1) + (p + 1 + q).choose q := by
      rw [show p + 1 + (q + 1) = (p + q + 1) + 1 by omega,
        show p + (q + 1) = p + q + 1 by omega,
        show p + 1 + q = p + q + 1 by omega, Nat.choose_succ_succ, add_comm]
    exact_mod_cast hp
  · rw [coeff_X_mul, coeff_binomialPadeNum]
    by_cases hk : k + 1 ≤ p + 1
    · have hkp : k ≤ p := by omega
      have hshift : ((q + 1 : ℕ) : ℚ) + ν = ((q : ℚ) + ν) + 1 := by push_cast; ring
      have hrc : Ring.choose (((q + 1 : ℕ) : ℚ) + ν) (k + 1) =
          Ring.choose ((q : ℚ) + ν) k + Ring.choose ((q : ℚ) + ν) (k + 1) := by
        rw [hshift, Ring.choose_succ_succ]
      by_cases hk_eq : k = p
      · subst hk_eq
        have hlt : ¬ k + 1 ≤ k := by omega
        simp only [le_refl, hlt, ↓reduceIte, zero_add]
        have h1 : k + 1 + (q + 1) - (k + 1) = q + 1 := by omega
        have h2 : k + 1 + q - (k + 1) = q := by omega
        have h3 : k + q - k = q := by omega
        rw [h1, h2, h3, Nat.choose_self, Nat.choose_self, hrc]; push_cast; ring
      · have hkp1 : k + 1 ≤ p := by omega
        simp only [hk, hkp1, hkp, ↓reduceIte]
        have hc : (p + 1 + (q + 1) - (k + 1)).choose (q + 1) =
            (p + (q + 1) - (k + 1)).choose (q + 1) + (p + 1 + q - (k + 1)).choose q := by
          have e1 : p + 1 + (q + 1) - (k + 1) = (p + q - k) + 1 := by omega
          have e2 : p + (q + 1) - (k + 1) = p + q - k := by omega
          have e3 : p + 1 + q - (k + 1) = p + q - k := by omega
          rw [e1, e2, e3, Nat.choose_succ_succ, add_comm]
        have hc2 : p + 1 + q - (k + 1) = p + q - k := by omega
        rw [hrc, show ((p + 1 + (q + 1) - (k + 1)).choose (q + 1) : ℚ) =
          ((p + (q + 1) - (k + 1)).choose (q + 1) : ℚ) +
            ((p + 1 + q - (k + 1)).choose q : ℚ) by exact_mod_cast hc, hc2]
        ring
    · have hkp : ¬ k ≤ p := by omega
      have hkp1 : ¬ k + 1 ≤ p := by omega
      simp [hk, hkp, hkp1]

private lemma binomialPadeDen_pascal (p q : ℕ) (ν : ℚ) :
    binomialPadeDen (p + 1) (q + 1) ν =
      binomialPadeDen p (q + 1) ν + binomialPadeDen (p + 1) q ν + X * binomialPadeDen p q ν := by
  rw [binomialPadeDen_eq_num_neg, binomialPadeDen_eq_num_neg p (q + 1),
    binomialPadeDen_eq_num_neg (p + 1) q, binomialPadeDen_eq_num_neg p q,
    binomialPadeNum_pascal q p (-ν)]
  ring

private lemma one_add_X_pow_mul_binomialPadeDen_nat :
    ∀ s : ℕ, ∀ p q r : ℕ, p + q = s → r ≤ p →
      (1 + X) ^ r * binomialPadeDen p q (r : ℚ) = binomialPadeNum p q (r : ℚ)
  | _, p, 0, r, _, hr => by
    have hden : binomialPadeDen p 0 (r : ℚ) = 1 := by
      ext k; rw [coeff_binomialPadeDen]
      rcases k with _ | k <;> simp [coeff_one]
    rw [hden, mul_one]
    ext k
    rw [coeff_binomialPadeNum, coeff_one_add_X_pow]
    simp only [Nat.cast_zero, zero_add, Ring.choose_natCast]
    by_cases hk : k ≤ p
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero]
  | _, p, q + 1, r, _, hr => by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hden : binomialPadeDen r (q + 1) (r : ℚ) = C ((r + (q + 1)).choose r : ℚ) := by
        ext k
        rw [coeff_binomialPadeDen, coeff_C]
        rcases k with _ | k
        · simp
        · simp [sub_self, Ring.choose_zero_succ]
      rw [hden, mul_comm, C_mul']
      ext k
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_one_add_X_pow,
        coeff_binomialPadeNum]
      by_cases hk : k ≤ r
      · simp only [hk, ↓reduceIte]
        have hrc : Ring.choose (((q + 1 : ℕ) : ℚ) + (r : ℚ)) k = ((q + 1 + r).choose k : ℚ) := by
          rw [← Nat.cast_add, Ring.choose_natCast]
        rw [hrc]
        have hcomb : (r + (q + 1)).choose r * r.choose k =
            (r + (q + 1) - k).choose (q + 1) * (q + 1 + r).choose k := by
          have h1 := Nat.choose_mul (n := r + (q + 1)) (k := r) (s := k) (by omega)
          have hsymm : (r + (q + 1) - k).choose (r - k) = (r + (q + 1) - k).choose (q + 1) :=
            Nat.choose_symm_of_eq_add (by omega)
          have heq : (r + (q + 1)).choose k = (q + 1 + r).choose k := by congr 1; omega
          rw [hsymm, heq, mul_comm ((q + 1 + r).choose k)] at h1
          exact h1
        exact_mod_cast hcomb
      · simp only [hk, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero, mul_zero]
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have hr' : r ≤ p' := by omega
      have ih1 := one_add_X_pow_mul_binomialPadeDen_nat (p' + (q + 1)) p' (q + 1) r rfl hr'
      have ih2 := one_add_X_pow_mul_binomialPadeDen_nat (p' + 1 + q) (p' + 1) q r rfl hr
      have ih3 := one_add_X_pow_mul_binomialPadeDen_nat (p' + q) p' q r rfl hr'
      rw [binomialPadeDen_pascal, binomialPadeNum_pascal]
      linear_combination ih1 + ih2 + X * ih3

private lemma X_pow_dvd_binomialPade_sub_int (p q : ℕ) {z : ℤ}
    (hz_low : -(q : ℤ) ≤ z) (hz_high : z ≤ (p : ℤ)) :
    X ^ (p + q + 1) ∣
      binomialPadeNum p q (z : ℚ) -
        binomialTrunc (p + q) (z : ℚ) * binomialPadeDen p q (z : ℚ) := by
  have htrunc (m : ℕ) : X ^ (p + q + 1) ∣ (1 + X) ^ m - binomialTrunc (p + q) (m : ℚ) := by
    rw [X_pow_dvd_iff]; intro n hn
    have hn_le : n ≤ p + q := by omega
    rw [coeff_sub, coeff_one_add_X_pow, coeff_binomialTrunc]; simp [hn_le, Ring.choose_natCast]
  by_cases hz0 : 0 ≤ z
  · lift z to ℕ using hz0
    have hexact := one_add_X_pow_mul_binomialPadeDen_nat (p + q) p q z rfl (by omega)
    rw [Int.cast_natCast, ← hexact]
    convert dvd_mul_of_dvd_left (htrunc z) (binomialPadeDen p q (z : ℚ)) using 1; ring
  · push Not at hz0
    set s : ℕ := (-z).toNat
    have hs_eq : z = -(s : ℤ) := by omega
    rw [hs_eq, Int.cast_neg, Int.cast_natCast]
    have hnum_eq := (binomialPadeDen_eq_num_neg q p (s : ℚ)).symm
    have hden_eq : binomialPadeDen p q (-(s : ℚ)) = binomialPadeNum q p (s : ℚ) := by
      rw [binomialPadeDen_eq_num_neg, neg_neg]
    have hexact := one_add_X_pow_mul_binomialPadeDen_nat (q + p) q p s rfl (by omega)
    have hinv := X_pow_dvd_binomialTrunc_mul_neg_sub_one (p + q) (s : ℚ)
    have hprod : X ^ (p + q + 1) ∣ binomialTrunc (p + q) (-(s : ℚ)) * (1 + X) ^ s - 1 := by
      rw [show binomialTrunc (p + q) (-(s : ℚ)) * (1 + X) ^ s - 1 =
        binomialTrunc (p + q) (-(s : ℚ)) * ((1 + X) ^ s - binomialTrunc (p + q) (s : ℚ)) +
          (binomialTrunc (p + q) (s : ℚ) * binomialTrunc (p + q) (-(s : ℚ)) - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (htrunc s) _) hinv
    rw [hnum_eq, hden_eq, ← hexact, show binomialPadeDen q p (s : ℚ) -
      binomialTrunc (p + q) (-(s : ℚ)) * ((1 + X) ^ s * binomialPadeDen q p (s : ℚ)) =
      (binomialTrunc (p + q) (-(s : ℚ)) * (1 + X) ^ s - 1) * (-binomialPadeDen q p (s : ℚ)) by ring]
    exact dvd_mul_of_dvd_left hprod _

private noncomputable def choosePoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ j ∈ range k, (X - C (j : ℚ))

private lemma smeval_descPochhammer_rat (x : ℚ) :
    ∀ k : ℕ, (descPochhammer ℤ k).smeval x = ∏ j ∈ range k, (x - (j : ℚ))
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, smeval_mul, smeval_descPochhammer_rat x k, prod_range_succ,
      smeval_sub, smeval_X, smeval_natCast]
    simp

private lemma eval_choosePoly (k : ℕ) (x : ℚ) :
    (choosePoly k).eval x = Ring.choose x k := by
  rw [choosePoly, eval_mul, eval_C, eval_prod, Ring.choose_eq_smul, smul_eq_mul,
    smeval_descPochhammer_rat]
  simp

private lemma natDegree_choosePoly_le (k : ℕ) : (choosePoly k).natDegree ≤ k := by
  rw [choosePoly]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  have hle : ∀ j ∈ range k, (X - C (j : ℚ)).natDegree ≤ 1 := fun j _ ↦
    (natDegree_sub_le _ _).trans (by simp)
  exact (sum_le_card_nsmul _ _ 1 hle).trans (by simp)

private lemma natDegree_comp_linear_le (P : ℚ[X]) (a b : ℚ) :
    (P.comp (C a * X + C b)).natDegree ≤ P.natDegree := by
  have hcomp := natDegree_comp_le (p := P) (q := C a * X + C b)
  have hlin : (C a * X + C b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a X).trans (by simp)) (by simp))
  exact hcomp.trans ((Nat.mul_le_mul_left P.natDegree hlin).trans (Nat.mul_one _).le)

/-- **Jacobi Padé approximation order**: for all `p, q : ℕ` and `ν : ℚ`, `X ^ (p + q + 1)` divides
`binomialPadeNum p q ν - binomialTrunc (p + q) ν * binomialPadeDen p q ν`. -/
theorem X_pow_dvd_binomialPade_sub (p q : ℕ) (ν : ℚ) :
    X ^ (p + q + 1) ∣
      binomialPadeNum p q ν - binomialTrunc (p + q) ν * binomialPadeDen p q ν := by
  rw [X_pow_dvd_iff]
  intro n hn
  let F_num : ℚ[X] :=
    if n ≤ p then
      C (((p + q - n).choose q : ℚ)) * (choosePoly n).comp (C 1 * X + C (q : ℚ))
    else 0
  let F_den : ℚ[X] :=
    ∑ ij ∈ antidiagonal n,
      if ij.2 ≤ q then
        C (((p + q - ij.2).choose p : ℚ)) *
          (choosePoly ij.1 * (choosePoly ij.2).comp (C (-1) * X + C (p : ℚ)))
      else 0
  let F : ℚ[X] := F_num - F_den
  have hF_eval (x : ℚ) :
      F.eval x =
        (binomialPadeNum p q x - binomialTrunc (p + q) x * binomialPadeDen p q x).coeff n := by
    rw [coeff_sub, coeff_binomialPadeNum, coeff_mul]
    simp only [F, F_num, F_den, eval_sub, eval_finsetSum]
    congr 1
    · split_ifs with hnp
      · simp [eval_choosePoly, add_comm]
      · simp
    · refine sum_congr rfl fun ij hij ↦ ?_
      have hij_eq := mem_antidiagonal.mp hij
      have h1 : ij.1 ≤ p + q := by omega
      rw [coeff_binomialTrunc, coeff_binomialPadeDen]
      simp only [h1, ↓reduceIte]
      split_ifs with h2
      · simp [eval_choosePoly, sub_eq_add_neg, add_comm]; ring
      · simp
  have hF_deg : F.natDegree ≤ p + q := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · dsimp only [F_num]
      split_ifs with hnp
      · exact ((natDegree_C_mul_le _ _).trans (natDegree_comp_linear_le _ _ _)).trans
          ((natDegree_choosePoly_le n).trans (by omega))
      · simp
    · refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
      dsimp only [Function.comp_apply]
      split_ifs with h2
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have hd1 := natDegree_choosePoly_le ij.1
        have hd2 := (natDegree_comp_linear_le (choosePoly ij.2) (-1) (p : ℚ)).trans
          (natDegree_choosePoly_le ij.2)
        have hsum := mem_antidiagonal.mp hij
        omega
      · simp
  let Z : Finset ℚ := (Finset.Icc (-(q : ℤ)) (p : ℤ)).image Int.cast
  have hZ_card : Z.card = p + q + 1 := by
    rw [card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hF_zero : F = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F Z (fun x hx ↦ ?_) (by omega)
    rcases mem_image.mp hx with ⟨z, hz, rfl⟩
    rcases mem_Icc.mp hz with ⟨hz1, hz2⟩
    rw [hF_eval]
    exact (X_pow_dvd_iff.mp (X_pow_dvd_binomialPade_sub_int p q hz1 hz2)) n hn
  rw [← hF_eval ν, hF_zero, eval_zero]

/-- **Jacobi Padé Wronskian determinant**: consecutive `(p + 1, q)` and `(p, q)` Padé approximants
satisfy
`binomialPadeNum (p + 1) q ν * binomialPadeDen p q ν -
  binomialPadeNum p q ν * binomialPadeDen (p + 1) q ν =
  C (Ring.choose (q + ν) (p + 1) * Ring.choose (p - ν) q) * X ^ (p + q + 1)`. -/
theorem binomialPade_wronskian (p q : ℕ) (ν : ℚ) :
    binomialPadeNum (p + 1) q ν * binomialPadeDen p q ν -
      binomialPadeNum p q ν * binomialPadeDen (p + 1) q ν =
      C (Ring.choose (q + ν) (p + 1) * Ring.choose (p - ν) q) * X ^ (p + q + 1) := by
  set W := binomialPadeNum (p + 1) q ν * binomialPadeDen p q ν -
    binomialPadeNum p q ν * binomialPadeDen (p + 1) q ν
  have hdvd : X ^ (p + q + 1) ∣ W := by
    let S := binomialTrunc (p + q + 1) ν
    have h1 : X ^ (p + q + 1) ∣ binomialPadeNum p q ν - S * binomialPadeDen p q ν := by
      have hsub : X ^ (p + q + 1) ∣ S - binomialTrunc (p + q) ν := by
        rw [X_pow_dvd_iff]; intro n hn
        have hn1 : n ≤ p + q + 1 := by omega
        have hn2 : n ≤ p + q := by omega
        rw [coeff_sub, coeff_binomialTrunc, coeff_binomialTrunc]; simp [hn1, hn2]
      have h0 := X_pow_dvd_binomialPade_sub p q ν
      rw [show binomialPadeNum p q ν - S * binomialPadeDen p q ν =
        (binomialPadeNum p q ν - binomialTrunc (p + q) ν * binomialPadeDen p q ν) -
          (S - binomialTrunc (p + q) ν) * binomialPadeDen p q ν by ring]
      exact dvd_sub h0 (dvd_mul_of_dvd_left hsub _)
    have h2 : X ^ (p + q + 1) ∣
        binomialPadeNum (p + 1) q ν - S * binomialPadeDen (p + 1) q ν := by
      have h0 := X_pow_dvd_binomialPade_sub (p + 1) q ν
      rw [show p + 1 + q = p + q + 1 by omega] at h0
      exact dvd_trans (pow_dvd_pow X (by omega : p + q + 1 ≤ p + q + 1 + 1)) h0
    rw [show W =
      (binomialPadeNum (p + 1) q ν - S * binomialPadeDen (p + 1) q ν) * binomialPadeDen p q ν -
        (binomialPadeNum p q ν - S * binomialPadeDen p q ν) * binomialPadeDen (p + 1) q ν by
      dsimp [W]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)
  have hdeg1 : (binomialPadeNum (p + 1) q ν * binomialPadeDen p q ν).natDegree ≤ p + 1 + q :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_binomialPadeNum_le (p + 1) q ν)
      (natDegree_binomialPadeDen_le p q ν))
  have hdeg2 : (binomialPadeNum p q ν * binomialPadeDen (p + 1) q ν).natDegree ≤ p + q :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_binomialPadeNum_le p q ν)
      (natDegree_binomialPadeDen_le (p + 1) q ν))
  have hW_deg : W.natDegree ≤ p + q + 1 :=
    (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  ext n; rw [coeff_C_mul, coeff_X_pow]
  rcases lt_trichotomy n (p + q + 1) with hlt | rfl | hgt
  · simp [hlt.ne, (X_pow_dvd_iff.mp hdvd) n hlt]
  · simp only [↓reduceIte, mul_one]; dsimp [W]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 (by omega)), sub_zero,
      show p + q + 1 = (p + 1) + q by omega,
      coeff_mul_add_eq_of_natDegree_le (natDegree_binomialPadeNum_le (p + 1) q ν)
        (natDegree_binomialPadeDen_le p q ν),
      coeff_binomialPadeNum, coeff_binomialPadeDen]
    have h1 : p + 1 + q - (p + 1) = q := by omega
    have h2 : p + q - q = p := by omega
    simp [h1, h2]
  · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hW_deg hgt)]

end Polynomial

namespace Nat

/-! ### Denominator Clearing, `2`-Adic Valuation, and Quantitative Obstructions -/

private lemma ringChoose_inv_nat_ne_zero {d : ℕ} (hd : 2 ≤ d) (m : ℤ) (k : ℕ) :
    Ring.choose ((m : ℚ) + 1 / (d : ℚ)) k ≠ 0 ∧
      Ring.choose ((m : ℚ) - 1 / (d : ℚ)) k ≠ 0 := by
  have hne : ∀ α : ℚ, (∀ z : ℤ, α ≠ (z : ℚ)) → Ring.choose α k ≠ 0 := fun α hα ↦ by
    rw [← Polynomial.eval_choosePoly, Polynomial.choosePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact_mod_cast hα (j : ℤ)
  have hd_pos : (0 : ℚ) < (d : ℚ) := by positivity
  refine ⟨hne _ fun z hz ↦ ?_, hne _ fun z hz ↦ ?_⟩
  · have h1 : 1 / (d : ℚ) = ((z - m : ℤ) : ℚ) := by push_cast; linarith
    have h2 : (1 : ℚ) = (d : ℚ) * ((z - m : ℤ) : ℚ) := by field_simp [hd_pos.ne'] at h1; linarith
    have hd_dvd : (d : ℤ) ∣ 1 := ⟨z - m, by exact_mod_cast h2⟩
    have := Int.le_of_dvd zero_lt_one hd_dvd
    omega
  · have h1 : 1 / (d : ℚ) = ((m - z : ℤ) : ℚ) := by push_cast; linarith
    have h2 : (1 : ℚ) = (d : ℚ) * ((m - z : ℤ) : ℚ) := by field_simp [hd_pos.ne'] at h1; linarith
    have hd_dvd : (d : ℤ) ∣ 1 := ⟨m - z, by exact_mod_cast h2⟩
    have := Int.le_of_dvd zero_lt_one hd_dvd
    omega

private lemma dvd_prod_range_sub (m : ℤ) (f g : ℕ → ℤ) :
    ∀ k : ℕ, (∀ j ∈ range k, m ∣ f j - g j) → m ∣ (∏ j ∈ range k, f j) - ∏ j ∈ range k, g j
  | 0, _ => by simp
  | r + 1, hfg => by
    rw [prod_range_succ, prod_range_succ]
    have h1 := dvd_prod_range_sub m f g r fun j hj ↦
      hfg j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))
    have h2 := hfg r (self_mem_range_succ r)
    have hsplit : (∏ x ∈ range r, f x) * f r - (∏ x ∈ range r, g x) * g r =
        ((∏ x ∈ range r, f x) - ∏ x ∈ range r, g x) * f r +
          (∏ x ∈ range r, g x) * (f r - g r) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

private lemma intCast_descFactorial_eq_prod (u : ℕ) :
    ∀ k : ℕ, ((u.descFactorial k : ℕ) : ℤ) = ∏ j ∈ range k, ((u : ℤ) - j)
  | 0 => by simp
  | r + 1 => by
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, intCast_descFactorial_eq_prod u r,
      mul_comm]
    by_cases hru : r ≤ u
    · rw [Nat.cast_sub hru]
    · have h0 : u - r = 0 := by omega
      have hmem : u ∈ range r := mem_range.mpr (by omega)
      rw [h0, Nat.cast_zero, mul_zero,
        Finset.prod_eq_zero hmem (sub_self (u : ℤ)), zero_mul]

private lemma d_pow_two_mul_mul_ringChoose_inv_mem_int {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((d ^ (2 * k) : ℕ) : ℚ) * Ring.choose (1 / (d : ℚ)) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨1, by simp⟩
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  set P : ℤ := ∏ j ∈ range k, (1 - (j : ℤ) * (d : ℤ))
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have hd_dvd : (d : ℤ) ∣ 1 := ⟨j, by linarith⟩
    have := Int.le_of_dvd zero_lt_one hd_dvd
    omega
  have hchoose_eq : Ring.choose (1 / (d : ℚ)) k =
      (P : ℚ) / ((d : ℚ) ^ k * (k.factorial : ℚ)) := by
    rw [← Polynomial.eval_choosePoly, Polynomial.choosePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hd_ne : (d : ℚ) ≠ 0 := by positivity
    have hprod : (∏ j ∈ range k, (Polynomial.X - Polynomial.C (j : ℚ)).eval (1 / (d : ℚ))) =
        (P : ℚ) / (d : ℚ) ^ k := by
      have hterm : ∀ j ∈ range k,
          (Polynomial.X - Polynomial.C (j : ℚ)).eval (1 / (d : ℚ)) =
            ((1 - (j : ℤ) * (d : ℤ) : ℤ) : ℚ) / (d : ℚ) := fun j _ ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Int.cast_sub,
          Int.cast_one, Int.cast_mul, Int.cast_natCast]
        field_simp [hd_ne]
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, card_range,
        ← Int.cast_prod]
    rw [hprod]
    field_simp [hd_ne, (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℚ) ≠ 0)]
  have hrhs_ne : d ^ k * P.natAbs ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by omega)) (Int.natAbs_ne_zero.mpr hP_ne)
  have hdvd_nat : k.factorial ∣ d ^ k * P.natAbs := by
    rw [← Nat.factorization_prime_le_iff_dvd k.factorial_ne_zero hrhs_ne]
    intro ℓ hℓ
    set e : ℕ := k.factorial.factorization ℓ
    rw [← hℓ.pow_dvd_iff_le_factorization hrhs_ne]
    have he_eq : e = padicValNat ℓ k.factorial := by
      dsimp [e]
      rw [Nat.factorization_def _ hℓ, Nat.padicValNat_def]
    by_cases hℓd : ℓ ∣ d
    · have he_le : e ≤ k := by
        rw [he_eq]
        have hlt := Nat.sub_one_mul_padicValNat_factorial_lt hℓ hk_pos
        have h1_le : 1 ≤ ℓ - 1 := by have := hℓ.two_le; omega
        have hmul := Nat.mul_le_mul_right (padicValNat ℓ k.factorial) h1_le
        omega
      exact dvd_mul_of_dvd_left ((Nat.pow_dvd_pow ℓ he_le).trans (pow_dvd_pow_of_dvd hℓd k)) _
    · have hcop : Nat.Coprime d (ℓ ^ e) := (hℓ.coprime_iff_not_dvd.mpr hℓd).symm.pow_right e
      let m : ℕ := ℓ ^ e
      have hm_pos : 0 < m := pow_pos hℓ.pos e
      let u₀ : ℤ := Nat.gcdA d m
      have hu₀_bez : (d : ℤ) * u₀ + (m : ℤ) * Nat.gcdB d m = 1 := by
        have h := (Nat.gcd_eq_gcd_ab d m).symm
        rwa [hcop.gcd_eq_one, Nat.cast_one] at h
      let t : ℤ := max 0 (k - u₀) + 1
      let u : ℕ := (u₀ + t * (m : ℤ)).toNat
      have hu_pos : 0 ≤ u₀ + t * (m : ℤ) := by
        have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
        have ht1 : 1 ≤ t := by dsimp [t]; linarith [le_max_left (0 : ℤ) (k - u₀)]
        have ht2 : (k : ℤ) - u₀ < t := by dsimp [t]; linarith [le_max_right (0 : ℤ) (k - u₀)]
        nlinarith
      have hu_cast : (u : ℤ) = u₀ + t * (m : ℤ) := Int.toNat_of_nonneg hu_pos
      have hdu_mod : (m : ℤ) ∣ (d : ℤ) * (u : ℤ) - 1 :=
        ⟨(d : ℤ) * t - Nat.gcdB d m, by rw [hu_cast]; linear_combination hu₀_bez⟩
      have hprod_mod : (m : ℤ) ∣ (u : ℤ) ^ k * P - ∏ j ∈ range k, ((u : ℤ) - j) := by
        have heq : (u : ℤ) ^ k * P = ∏ j ∈ range k, ((u : ℤ) - (j : ℤ) * ((d : ℤ) * u)) := by
          have huk : (u : ℤ) ^ k = ∏ _j ∈ range k, (u : ℤ) := by simp
          dsimp [P]
          rw [huk, ← Finset.prod_mul_distrib]
          exact prod_congr rfl fun j _ ↦ by ring
        rw [heq]
        refine dvd_prod_range_sub (m : ℤ) _ _ k fun j _ ↦ ?_
        obtain ⟨q_m, hq_m⟩ := hdu_mod
        exact ⟨-(j : ℤ) * q_m, by linear_combination -(j : ℤ) * hq_m⟩
      have hdesc_eq : (∏ j ∈ range k, ((u : ℤ) - j)) = (k.factorial * u.choose k : ℤ) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose u k
        have h2 := intCast_descFactorial_eq_prod u k
        exact_mod_cast h2.symm.trans (congrArg Nat.cast h1)
      have hm_dvd_fac : (m : ℤ) ∣ (k.factorial * u.choose k : ℤ) := by
        have hm_dvd_k : m ∣ k.factorial :=
          (hℓ.pow_dvd_iff_le_factorization k.factorial_ne_zero).mpr le_rfl
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hm_dvd_k) _
      have hm_dvd_uP : (m : ℤ) ∣ (u : ℤ) ^ k * P := by
        rw [hdesc_eq] at hprod_mod
        simpa using dvd_add hprod_mod hm_dvd_fac
      have hcop_mu : IsCoprime (m : ℤ) (u : ℤ) := by
        obtain ⟨q_m, hq_m⟩ := hdu_mod
        exact ⟨-q_m, d, by linear_combination hq_m⟩
      have hm_dvd_P : (m : ℤ) ∣ P := hcop_mu.pow_right.dvd_of_dvd_mul_left hm_dvd_uP
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hm_dvd_P) _
  have hdvdZ : (k.factorial : ℤ) ∣ (d : ℤ) ^ k * P := by
    rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Int.ofNat_dvd.mpr hdvd_nat
  obtain ⟨z, hz⟩ := hdvdZ
  refine ⟨z, ?_⟩
  rw [hchoose_eq]
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hzQ : ((d : ℚ) ^ k * (P : ℚ)) = (k.factorial : ℚ) * (z : ℚ) := by exact_mod_cast hz
  calc (z : ℚ) = ((d : ℚ) ^ k * ((d : ℚ) ^ k * (P : ℚ))) / ((d : ℚ) ^ k * (k.factorial : ℚ)) := by
        rw [hzQ]; field_simp [hd_ne, hfac_ne]
    _ = ((d ^ (2 * k) : ℕ) : ℚ) * ((P : ℚ) / ((d : ℚ) ^ k * (k.factorial : ℚ))) := by
        rw [Nat.cast_pow, two_mul, pow_add]; ring

private lemma four_pow_mul_ringChoose_half_mem_int :
    ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = ((4 ^ k : ℕ) : ℚ) * Ring.choose (1 / (2 : ℚ)) k
  | 0 => ⟨1, by simp⟩
  | k + 1 => by
    let sgn : ℤ := (-1) ^ k
    refine ⟨sgn * 2 * (catalan k : ℤ), ?_⟩
    have hcQ : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = ((2 * k).choose k : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    rw [← Polynomial.eval_choosePoly, Polynomial.choosePoly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hprod : (∏ j ∈ range (k + 1), (Polynomial.X - Polynomial.C (j : ℚ)).eval (1 / 2)) =
        (sgn : ℚ) * (∏ m ∈ range k, ((2 * m + 1 : ℕ) : ℚ)) / (2 : ℚ) ^ (k + 1) := by
      rw [prod_range_succ']
      have h0 : (Polynomial.X - Polynomial.C ((0 : ℕ) : ℚ)).eval (1 / 2) = 1 / 2 := by simp
      have htail : ∀ m ∈ range k,
          (Polynomial.X - Polynomial.C ((m + 1 : ℕ) : ℚ)).eval (1 / 2) =
            ((-1 : ℚ) / 2) * ((2 * m + 1 : ℕ) : ℚ) := fun m _ ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; push_cast; ring
      rw [h0, prod_congr rfl htail, prod_mul_distrib, prod_const, card_range, div_pow, pow_succ]
      dsimp [sgn]; push_cast; ring
    have hodd_prod : ((2 * k).factorial : ℚ) =
        (2 : ℚ) ^ k * (k.factorial : ℚ) * ∏ m ∈ range k, ((2 * m + 1 : ℕ) : ℚ) := by
      clear hcQ hprod sgn
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ (2 * r), Nat.factorial_succ r, prod_range_succ, pow_succ]
        push_cast at ihr ⊢
        linear_combination ((2 * r + 2 : ℚ) * (2 * r + 1 : ℚ)) * ihr
    have hcb : (((2 * k).choose k : ℕ) : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) =
        ((2 * k).factorial : ℚ) := by
      have hle : k ≤ 2 * k := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial hle
      rw [show 2 * k - k = k by omega] at hnat
      exact_mod_cast hnat
    have hdenom_ne : ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) *
        (2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) ?_) ?_)
        (by positivity)) (by positivity) <;> exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
    apply mul_right_cancel₀ hdenom_ne
    have h4 : ((4 ^ (k + 1) : ℕ) : ℚ) = 2 * (2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1) := by
      push_cast
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (k + 1) = 1 + k + (k + 1) by omega, pow_add, pow_add, pow_one]
    have hfac_inv : (((k + 1).factorial : ℚ)⁻¹) *
        (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) = 1 := by
      rw [← Nat.cast_mul, ← Nat.factorial_succ]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero)
    rw [hprod, h4]
    have hrhs_simp :
        2 * (2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1) *
          ((((k + 1).factorial : ℚ)⁻¹) *
            ((sgn : ℚ) * (∏ m ∈ range k, ((2 * m + 1 : ℕ) : ℚ)) / (2 : ℚ) ^ (k + 1))) *
          (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ) *
            (2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1)) =
        2 * (sgn : ℚ) * ((2 : ℚ) ^ k * (k.factorial : ℚ) *
          ∏ m ∈ range k, ((2 * m + 1 : ℕ) : ℚ)) *
          ((2 : ℚ) ^ k * (2 : ℚ) ^ (k + 1)) := by
      have h2k1 : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
      calc _ = 2 * (sgn : ℚ) * ((((k + 1).factorial : ℚ)⁻¹) *
              (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))) *
            ((2 : ℚ) ^ k * (k.factorial : ℚ) * ∏ m ∈ range k, ((2 * m + 1 : ℕ) : ℚ)) *
            ((2 : ℚ) ^ k * ((2 : ℚ) ^ (k + 1) / (2 : ℚ) ^ (k + 1)) *
              (2 : ℚ) ^ (k + 1)) := by ring
        _ = _ := by rw [hfac_inv, div_self h2k1]; ring
    rw [hrhs_simp, ← hodd_prod, ← hcb, ← hcQ]
    push_cast; ring

private lemma scale_ringChoose_shift_mem_int {D : ℕ} (hD : D ≠ 0) {ν : ℚ} {N : ℕ}
    (hν : ∀ k ≤ N, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose ν k)
    (m : ℤ) {k : ℕ} (hk : k ≤ N) :
    (∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose ((m : ℚ) + ν) k) ∧
      (∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose ((m : ℚ) - ν) k) := by
  let A : AddSubgroup ℚ := AddSubgroup.zmultiples ((1 : ℚ) / (D : ℚ))
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hmem_iff (x : ℚ) : x ∈ A ↔ ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x := by
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, zsmul_eq_mul]; field_simp [hD_ne]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [zsmul_eq_mul, hz]; field_simp [hD_ne]⟩⟩
  have hbase : ∀ j ≤ k, Ring.choose ν j ∈ A := fun j hj ↦
    (hmem_iff _).mpr (hν j (hj.trans hk))
  have hpos : Ring.choose (ν + (m : ℚ)) k ∈ A := TauCeti.Ring.choose_add_intCast_mem hbase m
  have hneg0 : ∀ j ≤ k, Ring.choose (-ν) j ∈ A := fun j hj ↦
    TauCeti.Ring.choose_neg_mem fun l hl ↦ hbase l (hl.trans hj)
  have hneg : Ring.choose (-ν + (m : ℚ)) k ∈ A := TauCeti.Ring.choose_add_intCast_mem hneg0 m
  exact ⟨(hmem_iff _).mp (by rwa [add_comm] at hpos),
    (hmem_iff _).mp (by rwa [sub_eq_add_neg, add_comm])⟩

private lemma int_exists_eq_sum_range (f : ℕ → ℚ) :
    ∀ m : ℕ, (∀ k < m, ∃ z : ℤ, (z : ℚ) = f k) → ∃ Z : ℤ, (Z : ℚ) = ∑ k ∈ range m, f k
  | 0, _ => ⟨0, by simp⟩
  | m + 1, hf => by
    obtain ⟨Z₀, hZ₀⟩ := int_exists_eq_sum_range f m fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    obtain ⟨z_m, hz_m⟩ := hf m (Nat.lt_succ_self m)
    exact ⟨Z₀ + z_m, by rw [sum_range_succ, Int.cast_add, hZ₀, hz_m]⟩

private lemma padicNorm_two_pow (x : ℚ) :
    ∀ n : ℕ, padicNorm 2 (x ^ n) = (padicNorm 2 x) ^ n
  | 0 => by have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; simp
  | n + 1 => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_succ, pow_succ, padicNorm.mul, padicNorm_two_pow x n]

private lemma padicNorm_two_two : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ :=
  padicNorm.padicNorm_p (by decide : 1 < 2)

private lemma padicNorm_two_sub_le (x y : ℚ) :
    padicNorm 2 (x - y) ≤ max (padicNorm 2 x) (padicNorm 2 y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sub_eq_add_neg, ← padicNorm.neg y]
  exact padicNorm.nonarchimedean

private lemma padicNorm_two_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) {B : ℚ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, padicNorm 2 (f i) ≤ B) :
    padicNorm 2 (∑ i ∈ s, f i) ≤ B := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert x xs hxs ih =>
    rw [Finset.sum_insert hxs]
    exact padicNorm.nonarchimedean.trans
      (max_le (hf x (mem_insert_self x xs)) (ih fun y hy ↦ hf y (mem_insert_of_mem hy)))

private lemma padicNorm_two_le_one_of_odd_scale {D : ℕ} (hD : Odd D) {x : ℚ}
    (hx : ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x) : padicNorm 2 x ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz⟩ := hx
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  have hD_ndvd : ¬ 2 ∣ D := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hD)
  have hD_norm : padicNorm 2 (D : ℚ) = 1 := by
    rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hD0), padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hD_ndvd]
    simp
  have hz_norm : padicNorm 2 (z : ℚ) ≤ 1 := padicNorm.of_int z
  rwa [hz, padicNorm.mul, hD_norm, one_mul] at hz_norm

private lemma padicNorm_two_poly_eval_two_pow_le {P : ℚ[X]} {M a s_shift : ℕ}
    (hsa : s_shift ≤ a) (hdvd : Polynomial.X ^ M ∣ P)
    (hcoeff : ∀ n, padicNorm 2 (P.coeff n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n) :
    padicNorm 2 (P.eval ((2 ^ a : ℕ) : ℚ)) ≤ (2 : ℚ) ^ (-((M * (a - s_shift) : ℕ) : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Polynomial.eval_eq_sum_range]
  refine padicNorm_two_sum_le _ _ (by positivity) fun n _ ↦ ?_
  by_cases hnM : n < M
  · rw [(Polynomial.X_pow_dvd_iff.mp hdvd) n hnM, zero_mul, padicNorm.zero]; positivity
  · push Not at hnM
    rw [padicNorm.mul, padicNorm_two_pow]
    have h2a : padicNorm 2 ((2 ^ a : ℕ) : ℚ) = (2 : ℚ) ^ (-(a : ℤ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, padicNorm_two_pow, padicNorm_two_two,
        ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
    have hshift : ((2 ^ s_shift : ℕ) : ℚ) ^ n = (2 : ℚ) ^ ((s_shift * n : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, zpow_natCast]
    rw [h2a, ← zpow_natCast, ← zpow_mul]
    calc padicNorm 2 (P.coeff n) * (2 : ℚ) ^ (-(a : ℤ) * (n : ℤ))
        ≤ (2 : ℚ) ^ ((s_shift * n : ℕ) : ℤ) * (2 : ℚ) ^ (-(a : ℤ) * (n : ℤ)) := by
          rw [← hshift]; exact mul_le_mul_of_nonneg_right (hcoeff n) (by positivity)
      _ = (2 : ℚ) ^ (-((n * (a - s_shift) : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1
          have hsub : s_shift * n + n * (a - s_shift) = a * n := by
            rw [mul_comm s_shift n, ← mul_add, Nat.add_sub_of_le hsa, mul_comm]
          have hsubZ : ((s_shift * n : ℕ) : ℤ) + ((n * (a - s_shift) : ℕ) : ℤ) = (a : ℤ) * n := by
            exact_mod_cast hsub
          linarith
      _ ≤ (2 : ℚ) ^ (-((M * (a - s_shift) : ℕ) : ℤ)) := by
          have hmul : M * (a - s_shift) ≤ n * (a - s_shift) :=
            Nat.mul_le_mul_right (a - s_shift) hnM
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private lemma two_pow_le_natAbs_of_padicNorm_le {Δ : ℤ} (hΔ : Δ ≠ 0) {M : ℕ}
    (hnorm : padicNorm 2 (Δ : ℚ) ≤ (2 : ℚ) ^ (-(M : ℤ))) :
    2 ^ M ≤ Δ.natAbs := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hΔQ : (Δ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [padicNorm.eq_zpow_of_ne_zero hΔQ] at hnorm
  have hval : (M : ℤ) ≤ padicValRat 2 (Δ : ℚ) := by
    have hle := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hnorm
    omega
  rw [padicValRat.of_int, padicValInt, ← Nat.padicValNat_def] at hval
  have hv_le : M ≤ (Δ.natAbs).factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def]
    exact_mod_cast hval
  have hdvd : 2 ^ M ∣ Δ.natAbs :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hΔ)).mpr hv_le
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hdvd

private lemma rat_abs_intCast (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private lemma prod_range_abs_le (f g : ℕ → ℚ) :
    ∀ k : ℕ, (∀ j ∈ range k, |f j| ≤ g j) → (∏ j ∈ range k, |f j|) ≤ ∏ j ∈ range k, g j
  | 0, _ => by simp
  | r + 1, hfg => by
    rw [prod_range_succ, prod_range_succ]
    have h1 := prod_range_abs_le f g r fun j hj ↦
      hfg j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))
    have h2 := hfg r (self_mem_range_succ r)
    have hpos : 0 ≤ ∏ j ∈ range r, g j :=
      Finset.prod_nonneg fun j hj ↦ (abs_nonneg _).trans
        (hfg j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r))))
    exact mul_le_mul h1 h2 (abs_nonneg _) hpos

private lemma abs_ringChoose_le_choose {q k : ℕ} {ν : ℚ} (hν : |ν| ≤ 1) :
    |Ring.choose ((q : ℚ) + ν) k| ≤ ((q + k).choose k : ℚ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.smeval_descPochhammer_rat, abs_mul, abs_inv,
    Nat.abs_cast, Finset.abs_prod]
  have hprod : (∏ j ∈ range k, |(q : ℚ) + ν - (j : ℚ)|) ≤
      ∏ j ∈ range k, ((q + 1 + j : ℕ) : ℚ) := by
    refine prod_range_abs_le (fun j ↦ (q : ℚ) + ν - (j : ℚ)) _ k fun j _ ↦ ?_
    have htri : |(q : ℚ) + ν - (j : ℚ)| ≤ |(q : ℚ) - (j : ℚ)| + |ν| := by
      rw [show (q : ℚ) + ν - (j : ℚ) = ((q : ℚ) - (j : ℚ)) + ν by ring]
      exact abs_add_le _ _
    have hqj : |(q : ℚ) - (j : ℚ)| ≤ (q : ℚ) + (j : ℚ) := by
      have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
      have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      rw [abs_le]; constructor <;> linarith
    push_cast; linarith
  have hdesc : (∏ j ∈ range k, ((q + 1 + j : ℕ) : ℚ)) =
      (k.factorial : ℚ) * ((q + k).choose k : ℚ) := by
    have h2 : (∏ j ∈ range k, (q + 1 + j)) = (q + k).descFactorial k := by
      clear hprod hν ν
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [prod_range_succ, ihr, show q + (r + 1) = (q + r) + 1 by omega,
          Nat.succ_descFactorial_succ, show q + 1 + r = (q + r) + 1 by omega, mul_comm]
    have hnat := h2.trans (Nat.descFactorial_eq_factorial_mul_choose (q + k) k)
    have hrat := congrArg (Nat.cast (R := ℚ)) hnat
    rwa [Nat.cast_prod, Nat.cast_mul] at hrat
  calc (k.factorial : ℚ)⁻¹ * ∏ j ∈ range k, |(q : ℚ) + ν - (j : ℚ)|
      ≤ (k.factorial : ℚ)⁻¹ * ((k.factorial : ℚ) * ((q + k).choose k : ℚ)) := by
        rw [← hdesc]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((q + k).choose k : ℚ) :=
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero) _

private lemma abs_eval_binomialPadeNum_two_pow_le (p q a : ℕ) {ν : ℚ} (hν : |ν| ≤ 1) :
    |(Polynomial.binomialPadeNum p q ν).eval ((2 ^ a : ℕ) : ℚ)| ≤
      ((2 ^ (p * a + 3 * (p + q) + 1) : ℕ) : ℚ) := by
  rw [Polynomial.binomialPadeNum_def, Polynomial.eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ range (p + 1),
      |(Polynomial.C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) *
          Polynomial.X ^ k).eval ((2 ^ a : ℕ) : ℚ)| ≤
        ((2 ^ (p * a + 2 * (p + q)) : ℕ) : ℚ) := by
    intro k hk
    have hkp : k ≤ p := by rw [mem_range] at hk; omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      abs_mul, abs_pow, Nat.abs_cast]
    have hc1 : ((p + q - k).choose q : ℚ) ≤ ((2 ^ (p + q) : ℕ) : ℚ) := by
      exact_mod_cast ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p + q - k ≤ p + q)))
    have hc2 : |Ring.choose ((q : ℚ) + ν) k| ≤ ((2 ^ (p + q) : ℕ) : ℚ) :=
      (abs_ringChoose_le_choose hν).trans
        (by exact_mod_cast ((Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q + k ≤ p + q))))
    have hc3 : (((2 ^ a : ℕ) : ℚ) ^ k) ≤ ((2 ^ (p * a) : ℕ) : ℚ) := by
      rw [← Nat.cast_pow, ← pow_mul, mul_comm a k]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right a hkp)
    calc ((p + q - k).choose q : ℚ) * |Ring.choose ((q : ℚ) + ν) k| * ((2 ^ a : ℕ) : ℚ) ^ k
        ≤ ((2 ^ (p + q) : ℕ) : ℚ) * ((2 ^ (p + q) : ℕ) : ℚ) * ((2 ^ (p * a) : ℕ) : ℚ) :=
          mul_le_mul (mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)) hc3
            (by positivity) (by positivity)
      _ = ((2 ^ (p * a + 2 * (p + q)) : ℕ) : ℚ) := by
          push_cast; rw [← pow_add, ← pow_add]; congr 1; ring
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [card_range, nsmul_eq_mul]
  have hp1 : ((p + 1 : ℕ) : ℚ) ≤ ((2 ^ (p + q + 1) : ℕ) : ℚ) := by
    exact_mod_cast ((show p + 1 ≤ p + q + 1 by omega).trans Nat.lt_two_pow_self.le)
  calc ((p + 1 : ℕ) : ℚ) * ((2 ^ (p * a + 2 * (p + q)) : ℕ) : ℚ)
      ≤ ((2 ^ (p + q + 1) : ℕ) : ℚ) * ((2 ^ (p * a + 2 * (p + q)) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
    _ = ((2 ^ (p * a + 3 * (p + q) + 1) : ℕ) : ℚ) := by
        push_cast; rw [← pow_add]; congr 1; ring

private lemma dyadic_binomialPade_core {d D y a s_shift p₀ q₀ D_val : ℕ} (hd : 2 ≤ d)
    (hD_pos : 0 < D) (hsa : s_shift ≤ a) (z_t : ℤ) (hz_abs : z_t.natAbs = y)
    (hscale : ∀ k ≤ p₀ + q₀ + 1,
      ∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose (1 / (d : ℚ)) k)
    (hnorm_base : ∀ n,
      padicNorm 2 (Ring.choose (1 / (d : ℚ)) n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n)
    (hnorm_shift : ∀ (m : ℤ) (n : ℕ), n ≤ p₀ + q₀ + 1 →
      padicNorm 2 (Ring.choose ((m : ℚ) + 1 / (d : ℚ)) n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n ∧
        padicNorm 2 (Ring.choose ((m : ℚ) - 1 / (d : ℚ)) n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n)
    (hD_norm : padicNorm 2 (D : ℚ) ≤ (2 : ℚ) ^ (-(D_val : ℤ)))
    (hz_close : padicNorm 2 ((z_t : ℚ) -
        (Polynomial.binomialTrunc (p₀ + q₀ + 1) (1 / (d : ℚ))).eval ((2 ^ a : ℕ) : ℚ)) ≤
      (2 : ℚ) ^ (-(((p₀ + q₀ + 1) * (a - s_shift) : ℕ) : ℤ))) :
    2 ^ ((p₀ + q₀ + 1) * (a - s_shift) + D_val) ≤
      D * (2 ^ ((p₀ + 1) * a + 3 * (p₀ + q₀ + 1) + 1) +
        y * 2 ^ (q₀ * a + 3 * (p₀ + q₀ + 1) + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD_ne0 : D ≠ 0 := hD_pos.ne'
  set N : ℕ := p₀ + q₀ + 1
  set M' : ℕ := N * (a - s_shift)
  let ν : ℚ := 1 / (d : ℚ)
  have hν_abs : |ν| ≤ 1 := by
    dsimp [ν]; rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ d by omega)) (by positivity)
  let evalNum (p : ℕ) : ℚ := (Polynomial.binomialPadeNum p q₀ ν).eval ((2 ^ a : ℕ) : ℚ)
  let evalDen (p : ℕ) : ℚ := (Polynomial.binomialPadeDen p q₀ ν).eval ((2 ^ a : ℕ) : ℚ)
  have hint_PQ : ∀ p, p ≤ p₀ + 1 →
      (∃ A : ℤ, (A : ℚ) = (D : ℚ) * evalNum p) ∧
        (∃ B : ℤ, (B : ℚ) = (D : ℚ) * evalDen p) := fun p hp ↦ by
    constructor
    · dsimp [evalNum]
      rw [Polynomial.binomialPadeNum_def, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine int_exists_eq_sum_range _ (p + 1) fun k hk ↦ ?_
      have hkN : k ≤ N := by omega
      obtain ⟨z₀, hz₀⟩ := (scale_ringChoose_shift_mem_int hD_ne0 hscale (q₀ : ℤ) hkN).1
      refine ⟨((p + q₀ - k).choose q₀ : ℤ) * z₀ * ((2 ^ a : ℕ) : ℤ) ^ k, ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, hz₀]
      simp only [Int.cast_natCast, ν]
      ring
    · dsimp [evalDen]
      rw [Polynomial.binomialPadeDen_def, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine int_exists_eq_sum_range _ (q₀ + 1) fun k hk ↦ ?_
      have hkN : k ≤ N := by omega
      obtain ⟨z₀, hz₀⟩ := (scale_ringChoose_shift_mem_int hD_ne0 hscale (p : ℤ) hkN).2
      refine ⟨((p + q₀ - k).choose p : ℤ) * z₀ * ((2 ^ a : ℕ) : ℤ) ^ k, ?_⟩
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, hz₀]
      simp only [Int.cast_natCast, ν]
      ring
  obtain ⟨⟨A₀, hA₀⟩, ⟨B₀, hB₀⟩⟩ := hint_PQ p₀ (by omega)
  obtain ⟨⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hint_PQ (p₀ + 1) le_rfl
  have hdet_ne : A₁ * B₀ - A₀ * B₁ ≠ 0 := by
    intro h0
    have h0Q : (A₁ : ℚ) * (B₀ : ℚ) - (A₀ : ℚ) * (B₁ : ℚ) = 0 := by exact_mod_cast h0
    rw [hA₁, hB₀, hA₀, hB₁] at h0Q
    have hW := congrArg (Polynomial.eval ((2 ^ a : ℕ) : ℚ))
      (Polynomial.binomialPade_wronskian p₀ q₀ ν)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hW
    have hprod0 : ((D : ℚ) ^ 2) *
        (Ring.choose ((q₀ : ℚ) + ν) (p₀ + 1) * Ring.choose ((p₀ : ℚ) - ν) q₀) *
        (((2 ^ a : ℕ) : ℚ) ^ (p₀ + q₀ + 1)) = 0 := by
      have hsub : ((D : ℚ) ^ 2) *
          (evalNum (p₀ + 1) * evalDen p₀ - evalNum p₀ * evalDen (p₀ + 1)) = 0 := by
        linear_combination h0Q
      rw [hW] at hsub
      linear_combination hsub
    have hD_ne : (D : ℚ) ^ 2 ≠ 0 := by positivity
    have h1 := (ringChoose_inv_nat_ne_zero hd (q₀ : ℤ) (p₀ + 1)).1
    have h2 := (ringChoose_inv_nat_ne_zero hd (p₀ : ℤ) q₀).2
    simp only [Int.cast_natCast] at h1 h2
    have h2a_ne : (((2 ^ a : ℕ) : ℚ) ^ (p₀ + q₀ + 1)) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero hD_ne (mul_ne_zero h1 h2)) h2a_ne hprod0
  have hex_ne : (A₀ - z_t * B₀ ≠ 0) ∨ (A₁ - z_t * B₁ ≠ 0) := by
    by_contra! hboth
    rcases hboth with ⟨h0, h1⟩
    rw [sub_eq_zero.mp h0, sub_eq_zero.mp h1] at hdet_ne
    exact hdet_ne (by ring)
  let S_poly := Polynomial.binomialTrunc N ν
  let s : ℚ := S_poly.eval ((2 ^ a : ℕ) : ℚ)
  have hS_coeff : ∀ n, padicNorm 2 (S_poly.coeff n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n := fun n ↦ by
    dsimp [S_poly]; rw [Polynomial.coeff_binomialTrunc]
    split_ifs
    · exact hnorm_base n
    · rw [padicNorm.zero]; positivity
  have hpade_norm : ∀ p, p = p₀ ∨ p = p₀ + 1 →
      padicNorm 2 ((D : ℚ) * (evalNum p - (z_t : ℚ) * evalDen p)) ≤
        (2 : ℚ) ^ (-((M' + D_val : ℕ) : ℤ)) := by
    intro p hp
    have hdvd_p : Polynomial.X ^ N ∣
        Polynomial.binomialPadeNum p q₀ ν - S_poly * Polynomial.binomialPadeDen p q₀ ν := by
      rcases hp with hp_eq | hp_eq
      · rw [hp_eq]
        have hsub : Polynomial.X ^ N ∣ S_poly - Polynomial.binomialTrunc (p₀ + q₀) ν := by
          rw [Polynomial.X_pow_dvd_iff]; intro n hn
          have hn1 : n ≤ N := by omega
          have hn2 : n ≤ p₀ + q₀ := by omega
          dsimp [S_poly]; rw [Polynomial.coeff_binomialTrunc,
            Polynomial.coeff_binomialTrunc]
          simp [hn1, hn2]
        have h0 : Polynomial.X ^ N ∣ Polynomial.binomialPadeNum p₀ q₀ ν -
            Polynomial.binomialTrunc (p₀ + q₀) ν * Polynomial.binomialPadeDen p₀ q₀ ν :=
          Polynomial.X_pow_dvd_binomialPade_sub p₀ q₀ ν
        have heq : Polynomial.binomialPadeNum p₀ q₀ ν -
            S_poly * Polynomial.binomialPadeDen p₀ q₀ ν =
            (Polynomial.binomialPadeNum p₀ q₀ ν -
              Polynomial.binomialTrunc (p₀ + q₀) ν * Polynomial.binomialPadeDen p₀ q₀ ν) -
              (S_poly - Polynomial.binomialTrunc (p₀ + q₀) ν) *
                Polynomial.binomialPadeDen p₀ q₀ ν := by ring
        rw [heq]
        exact _root_.dvd_sub h0 (dvd_mul_of_dvd_left hsub _)
      · rw [hp_eq]
        have h0 := Polynomial.X_pow_dvd_binomialPade_sub (p₀ + 1) q₀ ν
        have h0' := dvd_trans (pow_dvd_pow Polynomial.X (by omega : N ≤ p₀ + 1 + q₀ + 1)) h0
        rwa [show p₀ + 1 + q₀ = N by omega] at h0'
    have hnum_c : ∀ n,
        padicNorm 2 ((Polynomial.binomialPadeNum p q₀ ν).coeff n) ≤
          ((2 ^ s_shift : ℕ) : ℚ) ^ n := fun n ↦ by
      rw [Polynomial.coeff_binomialPadeNum]
      split_ifs with hnp
      · rw [padicNorm.mul]
        have hnN : n ≤ N := by rcases hp with rfl | rfl <;> omega
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans
          (hnorm_shift q₀ n hnN).1
      · rw [padicNorm.zero]; positivity
    have hden_c : ∀ n,
        padicNorm 2 ((Polynomial.binomialPadeDen p q₀ ν).coeff n) ≤
          ((2 ^ s_shift : ℕ) : ℚ) ^ n := fun n ↦ by
      rw [Polynomial.coeff_binomialPadeDen]
      split_ifs with hnq
      · rw [padicNorm.mul]
        have hnN : n ≤ N := by omega
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans
          (hnorm_shift p n hnN).2
      · rw [padicNorm.zero]; positivity
    have hrem_c : ∀ n,
        padicNorm 2
          ((Polynomial.binomialPadeNum p q₀ ν - S_poly * Polynomial.binomialPadeDen p q₀ ν).coeff
            n) ≤ ((2 ^ s_shift : ℕ) : ℚ) ^ n := fun n ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul]
      refine (padicNorm_two_sub_le _ _).trans (max_le (hnum_c n) ?_)
      refine padicNorm_two_sum_le _ _ (by positivity) fun ij hij ↦ ?_
      rw [padicNorm.mul, ← mem_antidiagonal.mp hij, pow_add]
      exact mul_le_mul (hS_coeff ij.1) (hden_c ij.2) (padicNorm.nonneg _) (by positivity)
    have hrem_eval := padicNorm_two_poly_eval_two_pow_le (a := a) hsa hdvd_p hrem_c
    rw [Polynomial.eval_sub, Polynomial.eval_mul] at hrem_eval
    have hden_eval : padicNorm 2 (evalDen p) ≤ 1 := by
      have h0 := padicNorm_two_poly_eval_two_pow_le (M := 0) (a := a) hsa (by simp) hden_c
      simpa only [Nat.zero_mul, Int.ofNat_zero, neg_zero, zpow_zero] using h0
    rw [padicNorm.mul]
    have hinner : padicNorm 2 (evalNum p - (z_t : ℚ) * evalDen p) ≤ (2 : ℚ) ^ (-(M' : ℤ)) := by
      rw [show evalNum p - (z_t : ℚ) * evalDen p =
        (evalNum p - s * evalDen p) - ((z_t : ℚ) - s) * evalDen p by ring]
      refine (padicNorm_two_sub_le _ _).trans (max_le hrem_eval ?_)
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _) hden_eval).trans hz_close
    calc padicNorm 2 (D : ℚ) * padicNorm 2 (evalNum p - (z_t : ℚ) * evalDen p)
        ≤ (2 : ℚ) ^ (-(D_val : ℤ)) * (2 : ℚ) ^ (-(M' : ℤ)) :=
          mul_le_mul hD_norm hinner (padicNorm.nonneg _) (by positivity)
      _ = (2 : ℚ) ^ (-((M' + D_val : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have harch : ∀ p, p = p₀ ∨ p = p₀ + 1 →
      |(D : ℚ) * (evalNum p - (z_t : ℚ) * evalDen p)| ≤
        ((D * (2 ^ ((p₀ + 1) * a + 3 * N + 1) + y * 2 ^ (q₀ * a + 3 * N + 1)) : ℕ) : ℚ) := by
    intro p hp
    have hp_le : p ≤ p₀ + 1 := by rcases hp with rfl | rfl <;> omega
    have hpq_le : p + q₀ ≤ N := by rcases hp with rfl | rfl <;> omega
    have hz_absQ : |(z_t : ℚ)| = (y : ℚ) := by
      rw [rat_abs_intCast, hz_abs]
    rw [abs_mul, Nat.abs_cast]
    have hnum_le : |evalNum p| ≤ ((2 ^ ((p₀ + 1) * a + 3 * N + 1) : ℕ) : ℚ) :=
      (abs_eval_binomialPadeNum_two_pow_le p q₀ a hν_abs).trans
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith))
    have hden_le : |evalDen p| ≤ ((2 ^ (q₀ * a + 3 * N + 1) : ℕ) : ℚ) := by
      dsimp [evalDen]; rw [Polynomial.binomialPadeDen_eq_num_neg]
      have hν_neg : |-ν| ≤ 1 := by rwa [abs_neg]
      exact (abs_eval_binomialPadeNum_two_pow_le q₀ p a hν_neg).trans
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have htri : |evalNum p - (z_t : ℚ) * evalDen p| ≤ |evalNum p| + (y : ℚ) * |evalDen p| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, hz_absQ]
    calc (D : ℚ) * |evalNum p - (z_t : ℚ) * evalDen p|
        ≤ (D : ℚ) * (|evalNum p| + (y : ℚ) * |evalDen p|) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ (D : ℚ) * (((2 ^ ((p₀ + 1) * a + 3 * N + 1) : ℕ) : ℚ) +
            (y : ℚ) * ((2 ^ (q₀ * a + 3 * N + 1) : ℕ) : ℚ)) := by gcongr
      _ = ((D * (2 ^ ((p₀ + 1) * a + 3 * N + 1) +
            y * 2 ^ (q₀ * a + 3 * N + 1)) : ℕ) : ℚ) := by push_cast; rfl
  rcases hex_ne with h0 | h1
  · have hΔ_eq : ((A₀ - z_t * B₀ : ℤ) : ℚ) =
        (D : ℚ) * (evalNum p₀ - (z_t : ℚ) * evalDen p₀) := by
      push_cast; rw [hA₀, hB₀]; ring
    have hlow := two_pow_le_natAbs_of_padicNorm_le h0 (hΔ_eq ▸ hpade_norm p₀ (Or.inl rfl))
    have hhighQ : (((A₀ - z_t * B₀).natAbs : ℕ) : ℚ) ≤
        ((D * (2 ^ ((p₀ + 1) * a + 3 * N + 1) + y * 2 ^ (q₀ * a + 3 * N + 1)) : ℕ) : ℚ) := by
      rw [← rat_abs_intCast, hΔ_eq]; exact harch p₀ (Or.inl rfl)
    exact hlow.trans (Nat.cast_le.mp hhighQ)
  · have hΔ_eq : ((A₁ - z_t * B₁ : ℤ) : ℚ) =
        (D : ℚ) * (evalNum (p₀ + 1) - (z_t : ℚ) * evalDen (p₀ + 1)) := by
      push_cast; rw [hA₁, hB₁]; ring
    have hlow := two_pow_le_natAbs_of_padicNorm_le h1 (hΔ_eq ▸ hpade_norm (p₀ + 1) (Or.inr rfl))
    have hhighQ : (((A₁ - z_t * B₁).natAbs : ℕ) : ℚ) ≤
        ((D * (2 ^ ((p₀ + 1) * a + 3 * N + 1) + y * 2 ^ (q₀ * a + 3 * N + 1)) : ℕ) : ℚ) := by
      rw [← rat_abs_intCast, hΔ_eq]; exact harch (p₀ + 1) (Or.inr rfl)
    exact hlow.trans (Nat.cast_le.mp hhighQ)

/-- **Quantitative dyadic Padé obstruction for odd exponents `d ≥ 3`**: if `y` and `d` are odd
with `3 ≤ d`, `1 ≤ a`, `(p₀ + q₀ + 2) * a ≤ b`, and `2 ^ b ∣ y ^ d - (1 + 2 ^ a)` in `ℤ`, then
`2 ^ ((p₀ + q₀ + 1) * a) ≤ d ^ (2 * (p₀ + q₀ + 1)) *
  (2 ^ ((p₀ + 1) * a + 3 * (p₀ + q₀ + 1) + 1) + y * 2 ^ (q₀ * a + 3 * (p₀ + q₀ + 1) + 1))`. -/
theorem dyadic_binomialPade_obstruction_odd {d y a b : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d)
    (hy_odd : Odd y) (ha : 1 ≤ a) (p₀ q₀ : ℕ) (hM : (p₀ + q₀ + 2) * a ≤ b)
    (hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (y : ℤ) ^ d - (1 + (2 ^ a : ℕ))) :
    2 ^ ((p₀ + q₀ + 1) * a) ≤
      d ^ (2 * (p₀ + q₀ + 1)) *
        (2 ^ ((p₀ + 1) * a + 3 * (p₀ + q₀ + 1) + 1) +
          y * 2 ^ (q₀ * a + 3 * (p₀ + q₀ + 1) + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N : ℕ := p₀ + q₀ + 1
  set M : ℕ := N * a
  set D : ℕ := d ^ (2 * N)
  have hD_odd : Odd D := hd_odd.pow
  have hD_ne0 : D ≠ 0 := by dsimp [D]; positivity
  let ν : ℚ := 1 / (d : ℚ)
  have hscale_n : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = ((d ^ (2 * n) : ℕ) : ℚ) * Ring.choose ν n :=
    d_pow_two_mul_mul_ringChoose_inv_mem_int (by omega)
  have hscale_N : ∀ k ≤ N, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose ν k := fun k hk ↦ by
    obtain ⟨z₀, hz₀⟩ := hscale_n k
    refine ⟨(d ^ (2 * (N - k)) : ℕ) * z₀, ?_⟩
    push_cast; rw [hz₀]; dsimp [D]; push_cast
    rw [← mul_assoc, ← pow_add, show 2 * (N - k) + 2 * k = 2 * N by omega]
  have hnorm_base : ∀ n, padicNorm 2 (Ring.choose ν n) ≤ ((2 ^ 0 : ℕ) : ℚ) ^ n := fun n ↦ by
    simpa using padicNorm_two_le_one_of_odd_scale hd_odd.pow (hscale_n n)
  have hnorm_shift : ∀ (m : ℤ) (n : ℕ), n ≤ N →
      padicNorm 2 (Ring.choose ((m : ℚ) + ν) n) ≤ ((2 ^ 0 : ℕ) : ℚ) ^ n ∧
        padicNorm 2 (Ring.choose ((m : ℚ) - ν) n) ≤ ((2 ^ 0 : ℕ) : ℚ) ^ n := fun m n hn ↦ by
    simpa using And.intro
      (padicNorm_two_le_one_of_odd_scale hD_odd
        (scale_ringChoose_shift_mem_int hD_ne0 hscale_N m hn).1)
      (padicNorm_two_le_one_of_odd_scale hD_odd
        (scale_ringChoose_shift_mem_int hD_ne0 hscale_N m hn).2)
  let S_poly := Polynomial.binomialTrunc N ν
  let s : ℚ := S_poly.eval ((2 ^ a : ℕ) : ℚ)
  have hS_coeff_norm : ∀ n, padicNorm 2 (S_poly.coeff n) ≤ 1 := fun n ↦ by
    dsimp [S_poly]; rw [Polynomial.coeff_binomialTrunc]
    split_ifs
    · simpa using hnorm_base n
    · simp
  have hs_sub_one : padicNorm 2 (s - 1) ≤ (2 : ℚ)⁻¹ := by
    have hdvd1 : Polynomial.X ^ 1 ∣ S_poly - 1 := by
      rw [Polynomial.X_pow_dvd_iff]; intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; simp [S_poly, Polynomial.coeff_binomialTrunc]
    have hle := padicNorm_two_poly_eval_two_pow_le (a := a) (s_shift := 0) (Nat.zero_le a)
      hdvd1 fun n ↦ by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one]
        split_ifs with hn0
        · subst hn0; simp [S_poly, Polynomial.coeff_binomialTrunc]
        · simpa using hS_coeff_norm n
    rw [show s - 1 = (S_poly - 1).eval ((2 ^ a : ℕ) : ℚ) by simp [s]]
    refine hle.trans ?_
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hs_pow_norm : padicNorm 2 (s ^ d - (1 + ((2 ^ a : ℕ) : ℚ))) ≤ (2 : ℚ) ^ (-(M : ℤ)) := by
    have hdvd_S : Polynomial.X ^ (N + 1) ∣ S_poly ^ d - (1 + Polynomial.X) :=
      Polynomial.X_pow_dvd_binomialTrunc_pow_sub_one_add_X N (by omega : 1 ≤ d)
    have hpow_c : ∀ m : ℕ, ∀ n, padicNorm 2 ((S_poly ^ m).coeff n) ≤ 1 := by
      intro m
      induction m with
      | zero => intro n; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
      | succ m ihm =>
        intro n; rw [pow_succ, Polynomial.coeff_mul]
        refine padicNorm_two_sum_le _ _ zero_le_one fun ij _ ↦ ?_
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) (ihm ij.1)).trans (hS_coeff_norm ij.2)
    have hle := padicNorm_two_poly_eval_two_pow_le (a := a) (s_shift := 0) (Nat.zero_le a)
      hdvd_S fun n ↦ by
        rw [Polynomial.coeff_sub]
        refine (padicNorm_two_sub_le _ _).trans (max_le (by simpa using hpow_c d n) ?_)
        rcases n with _ | _ | n <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
    rw [show s ^ d - (1 + ((2 ^ a : ℕ) : ℚ)) =
      (S_poly ^ d - (1 + Polynomial.X)).eval ((2 ^ a : ℕ) : ℚ) by simp [s]]
    refine hle.trans (zpow_le_zpow_right₀ (by norm_num) ?_)
    have hmul : M ≤ (N + 1) * (a - 0) := by
      rw [Nat.sub_zero]; exact Nat.mul_le_mul_right a (by omega)
    omega
  have hy_pow_norm : padicNorm 2 ((y : ℚ) ^ d - (1 + ((2 ^ a : ℕ) : ℚ))) ≤
      (2 : ℚ) ^ (-(M : ℤ)) := by
    obtain ⟨k_z, hk_z⟩ := hdvd
    have hcast : (y : ℚ) ^ d - (1 + ((2 ^ a : ℕ) : ℚ)) = ((2 ^ b : ℕ) : ℚ) * (k_z : ℚ) := by
      exact_mod_cast hk_z
    rw [hcast, padicNorm.mul, Nat.cast_pow, Nat.cast_ofNat, padicNorm_two_pow, padicNorm_two_two,
      ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
    exact (mul_le_of_le_one_right (by positivity) (padicNorm.of_int k_z)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by
        have : M ≤ b := (Nat.mul_le_mul_right a (by omega : N ≤ p₀ + q₀ + 2)).trans hM
        omega))
  have hys_pow : padicNorm 2 ((y : ℚ) ^ d - s ^ d) ≤ (2 : ℚ) ^ (-(M : ℤ)) := by
    rw [show (y : ℚ) ^ d - s ^ d =
      ((y : ℚ) ^ d - (1 + ((2 ^ a : ℕ) : ℚ))) - (s ^ d - (1 + ((2 ^ a : ℕ) : ℚ))) by ring]
    exact (padicNorm_two_sub_le _ _).trans (max_le hy_pow_norm hs_pow_norm)
  have hy_sub_one : padicNorm 2 ((y : ℚ) - 1) ≤ (2 : ℚ)⁻¹ := by
    obtain ⟨u_y, hu_y⟩ := hy_odd
    have h1 : (y : ℚ) - 1 = (2 : ℚ) * (u_y : ℚ) := by rw [hu_y]; push_cast; ring
    rw [h1, padicNorm.mul, padicNorm_two_two]
    exact mul_le_of_le_one_right (by positivity) (padicNorm.of_nat u_y)
  have hgeom_unit : padicNorm 2 (∑ j ∈ range d, (y : ℚ) ^ j * s ^ (d - 1 - j)) = 1 := by
    set G : ℚ := ∑ j ∈ range d, (y : ℚ) ^ j * s ^ (d - 1 - j)
    have hpow_close : ∀ {w : ℚ}, padicNorm 2 (w - 1) ≤ (2 : ℚ)⁻¹ →
        ∀ j : ℕ, padicNorm 2 (w ^ j - 1) ≤ (2 : ℚ)⁻¹ := by
      intro w hw j
      have hw_le1 : padicNorm 2 w ≤ 1 := by
        rw [show w = (w - 1) + 1 by ring]
        exact padicNorm.nonarchimedean.trans (max_le (hw.trans (by norm_num)) (by simp))
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [show w ^ (j + 1) - 1 = w * (w ^ j - 1) + (w - 1) by ring]
        refine padicNorm.nonarchimedean.trans (max_le ?_ hw)
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) hw_le1).trans ihj
    have hG_sub_d : padicNorm 2 (G - (d : ℚ)) ≤ (2 : ℚ)⁻¹ := by
      rw [show G - (d : ℚ) = ∑ j ∈ range d, ((y : ℚ) ^ j * s ^ (d - 1 - j) - 1) by
        simp [G, sum_sub_distrib]]
      refine padicNorm_two_sum_le _ _ (by positivity) fun j _ ↦ ?_
      have hyj := hpow_close hy_sub_one j
      have hsj := hpow_close hs_sub_one (d - 1 - j)
      have hy_le1 : padicNorm 2 ((y : ℚ) ^ j) ≤ 1 := by
        rw [show (y : ℚ) ^ j = ((y : ℚ) ^ j - 1) + 1 by ring]
        exact padicNorm.nonarchimedean.trans (max_le (hyj.trans (by norm_num)) (by simp))
      rw [show (y : ℚ) ^ j * s ^ (d - 1 - j) - 1 =
        (y : ℚ) ^ j * (s ^ (d - 1 - j) - 1) + ((y : ℚ) ^ j - 1) by ring]
      refine padicNorm.nonarchimedean.trans (max_le ?_ hyj)
      rw [padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) hy_le1).trans hsj
    have hd_norm : padicNorm 2 (d : ℚ) = 1 := by
      have hd_ndvd : ¬ 2 ∣ d := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hd_odd)
      rw [padicNorm.eq_zpow_of_ne_zero (by positivity), padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd hd_ndvd]
      simp
    have hne : padicNorm 2 (G - (d : ℚ)) ≠ padicNorm 2 (d : ℚ) := by linarith
    have hmax := padicNorm.add_eq_max_of_ne hne
    rw [sub_add_cancel] at hmax
    rw [hmax, max_eq_right (by linarith), hd_norm]
  have hy_sub_s : padicNorm 2 ((y : ℚ) - s) ≤ (2 : ℚ) ^ (-(M : ℤ)) := by
    have hfac : (y : ℚ) ^ d - s ^ d =
        (∑ j ∈ range d, (y : ℚ) ^ j * s ^ (d - 1 - j)) * ((y : ℚ) - s) :=
      (geom_sum₂_mul (y : ℚ) s d).symm
    rwa [hfac, padicNorm.mul, hgeom_unit, one_mul] at hys_pow
  have hz_close : padicNorm 2 (((y : ℤ) : ℚ) -
      (Polynomial.binomialTrunc (p₀ + q₀ + 1) (1 / (d : ℚ))).eval ((2 ^ a : ℕ) : ℚ)) ≤
      (2 : ℚ) ^ (-(((p₀ + q₀ + 1) * (a - 0) : ℕ) : ℤ)) := by
    rw [Nat.sub_zero, Int.cast_natCast]
    exact hy_sub_s
  have hcore := dyadic_binomialPade_core (d := d) (D := D) (y := y) (a := a) (s_shift := 0)
    (p₀ := p₀) (q₀ := q₀) (D_val := 0) (by omega) (by dsimp [D]; positivity) (Nat.zero_le a)
    (y : ℤ) (Int.natAbs_natCast y) hscale_N hnorm_base hnorm_shift
    (by simpa using padicNorm.of_nat D) hz_close
  rwa [Nat.sub_zero, Nat.add_zero] at hcore

/-- **Quantitative dyadic Padé obstruction for squares (`d = 2`)**: if `y` is odd, `3 ≤ a`,
`(p₀ + q₀ + 2) * (a - 2) + 2 ≤ b`, and `2 ^ b ∣ y ^ 2 - (1 + 2 ^ a)` in `ℤ`, then
`2 ^ ((p₀ + q₀ + 1) * (a - 2)) ≤
  2 ^ ((p₀ + 1) * a + 3 * (p₀ + q₀ + 1) + 1) + y * 2 ^ (q₀ * a + 3 * (p₀ + q₀ + 1) + 1)`. -/
theorem dyadic_binomialPade_obstruction_sq {y a b : ℕ} (hy_odd : Odd y) (ha : 3 ≤ a)
    (p₀ q₀ : ℕ) (hM : (p₀ + q₀ + 2) * (a - 2) + 2 ≤ b)
    (hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - (1 + (2 ^ a : ℕ))) :
    2 ^ ((p₀ + q₀ + 1) * (a - 2)) ≤
      2 ^ ((p₀ + 1) * a + 3 * (p₀ + q₀ + 1) + 1) +
        y * 2 ^ (q₀ * a + 3 * (p₀ + q₀ + 1) + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N : ℕ := p₀ + q₀ + 1
  set M' : ℕ := N * (a - 2)
  set D : ℕ := 4 ^ N
  let ν : ℚ := 1 / (2 : ℚ)
  have hscale_N : ∀ k ≤ N, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * Ring.choose ν k := fun k hk ↦ by
    obtain ⟨z₀, hz₀⟩ := four_pow_mul_ringChoose_half_mem_int k
    refine ⟨(4 ^ (N - k) : ℕ) * z₀, ?_⟩
    push_cast; rw [hz₀]; dsimp [D]; push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  have h4_norm (k : ℕ) : padicNorm 2 ((4 ^ k : ℕ) : ℚ) = (((2 ^ 2 : ℕ) : ℚ) ^ k)⁻¹ := by
    push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, padicNorm_two_pow,
      padicNorm_two_two, inv_pow]
  have hnorm_base : ∀ n, padicNorm 2 (Ring.choose ν n) ≤ ((2 ^ 2 : ℕ) : ℚ) ^ n := fun n ↦ by
    obtain ⟨z₀, hz₀⟩ := four_pow_mul_ringChoose_half_mem_int n
    have hz_le := padicNorm.of_int (p := 2) z₀
    rw [hz₀, padicNorm.mul, h4_norm] at hz_le
    have h4_pos : (0 : ℚ) < ((2 ^ 2 : ℕ) : ℚ) ^ n := by positivity
    have h' := mul_le_mul_of_nonneg_left hz_le h4_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ h4_pos.ne', one_mul, mul_one] at h'
  have hnorm_shift : ∀ (m : ℤ) (n : ℕ), n ≤ N →
      padicNorm 2 (Ring.choose ((m : ℚ) + ν) n) ≤ ((2 ^ 2 : ℕ) : ℚ) ^ n ∧
        padicNorm 2 (Ring.choose ((m : ℚ) - ν) n) ≤ ((2 ^ 2 : ℕ) : ℚ) ^ n := fun m n _ ↦ by
    have hbase_n : ∀ j ≤ n, ∃ z : ℤ,
        (z : ℚ) = ((4 ^ n : ℕ) : ℚ) * Ring.choose ν j := fun j hj ↦ by
      obtain ⟨z₀, hz₀⟩ := four_pow_mul_ringChoose_half_mem_int j
      refine ⟨(4 ^ (n - j) : ℕ) * z₀, ?_⟩
      push_cast; rw [hz₀]; push_cast; rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ :=
      scale_ringChoose_shift_mem_int (by positivity) hbase_n m le_rfl
    have h4_pos : (0 : ℚ) < ((2 ^ 2 : ℕ) : ℚ) ^ n := by positivity
    have h1 := mul_le_mul_of_nonneg_left (padicNorm.of_int (p := 2) z₁) h4_pos.le
    have h2 := mul_le_mul_of_nonneg_left (padicNorm.of_int (p := 2) z₂) h4_pos.le
    rw [hz₁, padicNorm.mul, h4_norm, ← mul_assoc, mul_inv_cancel₀ h4_pos.ne', one_mul,
      mul_one] at h1
    rw [hz₂, padicNorm.mul, h4_norm, ← mul_assoc, mul_inv_cancel₀ h4_pos.ne', one_mul,
      mul_one] at h2
    exact ⟨h1, h2⟩
  obtain ⟨ε, hε_pm, hε4⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (4 : ℤ) ∣ ε * (y : ℤ) - 1 := by
    obtain ⟨u_y, rfl⟩ := hy_odd
    rcases Nat.even_or_odd u_y with ⟨v_y, rfl⟩ | ⟨v_y, rfl⟩
    · exact ⟨1, Or.inl rfl, ⟨v_y, by push_cast; ring⟩⟩
    · exact ⟨-1, Or.inr rfl, ⟨-(v_y : ℤ) - 1, by push_cast; ring⟩⟩
  let S_poly := Polynomial.binomialTrunc N ν
  let s : ℚ := S_poly.eval ((2 ^ a : ℕ) : ℚ)
  have hS_coeff_4 : ∀ n, padicNorm 2 (S_poly.coeff n) ≤ ((2 ^ 2 : ℕ) : ℚ) ^ n := fun n ↦ by
    dsimp [S_poly]; rw [Polynomial.coeff_binomialTrunc]
    split_ifs
    · exact hnorm_base n
    · rw [padicNorm.zero]; positivity
  have hs_sub_one : padicNorm 2 (s - 1) ≤ (4 : ℚ)⁻¹ := by
    have h1 : s - 1 = (S_poly - 1 - Polynomial.C (1 / 2) * Polynomial.X).eval ((2 ^ a : ℕ) : ℚ) +
        (1 / 2 : ℚ) * ((2 ^ a : ℕ) : ℚ) := by simp [s]
    rw [h1]
    refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
    · have hdvd2 : Polynomial.X ^ 2 ∣ S_poly - 1 - Polynomial.C (1 / 2) * Polynomial.X := by
        rw [Polynomial.X_pow_dvd_iff]; intro n hn
        interval_cases n
        · simp [S_poly, Polynomial.coeff_binomialTrunc]
        · have h1N : 1 ≤ N := by omega
          simp [S_poly, Polynomial.coeff_binomialTrunc, h1N, Polynomial.coeff_one, ν]
      have hle := padicNorm_two_poly_eval_two_pow_le (a := a) (s_shift := 2) (by omega)
        hdvd2 fun n ↦ by
          rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
          refine (padicNorm_two_sub_le _ _).trans (max_le
            ((padicNorm_two_sub_le _ _).trans (max_le (hS_coeff_4 n) ?_)) ?_)
          · rw [Polynomial.coeff_one]
            split_ifs with hn0
            · subst hn0; simp
            · rw [padicNorm.zero]; positivity
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
            split_ifs with hn1
            · subst hn1
              have hhalf : padicNorm 2 (1 / 2 : ℚ) = 2 := by
                have hm := congrArg (padicNorm 2) (show (1 / 2 : ℚ) * 2 = 1 by norm_num)
                rw [padicNorm.mul, padicNorm_two_two, padicNorm.one] at hm
                linarith
              rw [mul_one, hhalf]; norm_num
            · rw [mul_zero, padicNorm.zero]; positivity
      exact hle.trans (by
        rw [show (4 : ℚ)⁻¹ = (2 : ℚ) ^ (-2 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega))
    · have h2a : (1 / 2 : ℚ) * ((2 ^ a : ℕ) : ℚ) = ((2 ^ (a - 1) : ℕ) : ℚ) := by
        have hp : 2 ^ a = 2 * 2 ^ (a - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ']
        rw [hp, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [h2a, Nat.cast_pow, Nat.cast_ofNat, padicNorm_two_pow, padicNorm_two_two,
        ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul,
        show (4 : ℚ)⁻¹ = (2 : ℚ) ^ (-2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hεy_sub_one : padicNorm 2 ((ε : ℚ) * (y : ℚ) - 1) ≤ (4 : ℚ)⁻¹ := by
    obtain ⟨k4, hk4⟩ := hε4
    have h1 : (ε : ℚ) * (y : ℚ) - 1 = (4 : ℚ) * (k4 : ℚ) := by exact_mod_cast hk4
    rw [h1, padicNorm.mul, show (4 : ℚ) = 2 ^ 2 by norm_num, padicNorm_two_pow, padicNorm_two_two]
    exact (mul_le_of_le_one_right (by positivity) (padicNorm.of_int k4)).trans (by norm_num)
  have hεy_add_s_norm : padicNorm 2 ((ε : ℚ) * (y : ℚ) + s) = (2 : ℚ)⁻¹ := by
    have hsplit : (ε : ℚ) * (y : ℚ) + s = (((ε : ℚ) * (y : ℚ) - 1) + (s - 1)) + 2 := by ring
    have hsmall : padicNorm 2 (((ε : ℚ) * (y : ℚ) - 1) + (s - 1)) ≤ (4 : ℚ)⁻¹ :=
      padicNorm.nonarchimedean.trans (max_le hεy_sub_one hs_sub_one)
    have hne : padicNorm 2 (((ε : ℚ) * (y : ℚ) - 1) + (s - 1)) ≠ padicNorm 2 (2 : ℚ) := by
      rw [padicNorm_two_two]; linarith
    rw [hsplit, padicNorm.add_eq_max_of_ne hne, padicNorm_two_two, max_eq_right (by linarith)]
  have hs_sq_norm : padicNorm 2 (s ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ))) ≤
      (2 : ℚ) ^ (-(M' + 1 : ℤ)) := by
    have hdvd_S : Polynomial.X ^ (N + 1) ∣ S_poly ^ 2 - (1 + Polynomial.X) :=
      Polynomial.X_pow_dvd_binomialTrunc_pow_sub_one_add_X N (by decide : 1 ≤ 2)
    have hle := padicNorm_two_poly_eval_two_pow_le (a := a) (s_shift := 2) (by omega)
      hdvd_S fun n ↦ by
        rw [Polynomial.coeff_sub]
        refine (padicNorm_two_sub_le _ _).trans (max_le ?_ ?_)
        · rw [sq, Polynomial.coeff_mul]
          refine padicNorm_two_sum_le _ _ (by positivity) fun ij hij ↦ ?_
          rw [padicNorm.mul, ← mem_antidiagonal.mp hij, pow_add]
          exact mul_le_mul (hS_coeff_4 ij.1) (hS_coeff_4 ij.2)
            (padicNorm.nonneg _) (by positivity)
        · rcases n with _ | _ | n
          · simp
          · simp [Polynomial.coeff_one]
          · have hne0 : n + 2 ≠ 0 := by omega
            have hne1 : 1 ≠ n + 2 := by omega
            simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, hne0, hne1,
              ↓reduceIte, add_zero]
            rw [padicNorm.zero]; positivity
    rw [show s ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ)) =
      (S_poly ^ 2 - (1 + Polynomial.X)).eval ((2 ^ a : ℕ) : ℚ) by simp [s]]
    refine hle.trans (zpow_le_zpow_right₀ (by norm_num) ?_)
    have hmul : M' + 1 ≤ (N + 1) * (a - 2) := by
      dsimp [M']; rw [Nat.succ_mul N (a - 2)]; omega
    omega
  have hy_sq_norm : padicNorm 2 (((ε : ℚ) * (y : ℚ)) ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ))) ≤
      (2 : ℚ) ^ (-(M' + 1 : ℤ)) := by
    have hε2 : (ε : ℚ) ^ 2 = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
    rw [mul_pow, hε2, one_mul]
    obtain ⟨k_z, hk_z⟩ := hdvd
    have hcast : (y : ℚ) ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ)) = ((2 ^ b : ℕ) : ℚ) * (k_z : ℚ) := by
      exact_mod_cast hk_z
    rw [hcast, padicNorm.mul, Nat.cast_pow, Nat.cast_ofNat, padicNorm_two_pow, padicNorm_two_two,
      ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
    exact (mul_le_of_le_one_right (by positivity) (padicNorm.of_int k_z)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by
        have h1 : M' + 1 ≤ (p₀ + q₀ + 2) * (a - 2) + 2 := by
          dsimp [M', N]
          rw [show p₀ + q₀ + 2 = (p₀ + q₀ + 1) + 1 by omega, Nat.succ_mul (p₀ + q₀ + 1) (a - 2)]
          omega
        omega))
  have hεy_sub_s : padicNorm 2 ((ε : ℚ) * (y : ℚ) - s) ≤ (2 : ℚ) ^ (-(M' : ℤ)) := by
    have hdiff : padicNorm 2 (((ε : ℚ) * (y : ℚ) - s) * ((ε : ℚ) * (y : ℚ) + s)) ≤
        (2 : ℚ) ^ (-(M' + 1 : ℤ)) := by
      rw [show ((ε : ℚ) * (y : ℚ) - s) * ((ε : ℚ) * (y : ℚ) + s) =
        (((ε : ℚ) * (y : ℚ)) ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ))) -
          (s ^ 2 - (1 + ((2 ^ a : ℕ) : ℚ))) by ring]
      exact (padicNorm_two_sub_le _ _).trans (max_le hy_sq_norm hs_sq_norm)
    rw [padicNorm.mul, hεy_add_s_norm] at hdiff
    have hrew : (2 : ℚ) ^ (-(M' + 1 : ℤ)) = (2 : ℚ) ^ (-(M' : ℤ)) * (2 : ℚ)⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [hrew] at hdiff
    exact le_of_mul_le_mul_right hdiff (by positivity)
  have hD_norm : padicNorm 2 (D : ℚ) ≤ (2 : ℚ) ^ (-((2 * N : ℕ) : ℤ)) := by
    dsimp [D]
    rw [h4_norm]
    push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    push_cast; exact le_rfl
  have hz_abs : (ε * (y : ℤ)).natAbs = y := by
    rcases hε_pm with rfl | rfl <;> simp
  have hz_close : padicNorm 2 (((ε * (y : ℤ) : ℤ) : ℚ) -
      (Polynomial.binomialTrunc (p₀ + q₀ + 1) (1 / (2 : ℚ))).eval ((2 ^ a : ℕ) : ℚ)) ≤
      (2 : ℚ) ^ (-(((p₀ + q₀ + 1) * (a - 2) : ℕ) : ℤ)) := by
    rw [Int.cast_mul, Int.cast_natCast]
    exact hεy_sub_s
  have hcore := dyadic_binomialPade_core (d := 2) (D := D) (y := y) (a := a) (s_shift := 2)
    (p₀ := p₀) (q₀ := q₀) (D_val := 2 * N) le_rfl (by dsimp [D]; positivity) (by omega)
    (ε * (y : ℤ)) hz_abs hscale_N hnorm_base hnorm_shift hD_norm hz_close
  have hD_pow : 2 ^ (M' + 2 * N) = D * 2 ^ M' := by
    dsimp [D]; rw [show 4 ^ N = 2 ^ (2 * N) by rw [pow_mul]; rfl, pow_add, mul_comm]
  rw [hD_pow] at hcore
  exact Nat.le_of_mul_le_mul_left hcore (by dsimp [D]; positivity)

end Nat
