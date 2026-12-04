module

public import Mathlib.Algebra.Polynomial.Basic

import PaperLib.NumberTheory.Diophantine.BinomialPade
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Binomial

/-!
# Impossibility of Lacunary Four-Term Dyadic Polynomial Powers

This module proves that no rational polynomial or Laurent polynomial power of exponent `q ≥ 2` can
equal a polynomial of the form `1 + 2 ^ β₁ * X ^ α₁ + 2 ^ β₂ * X ^ α₂ + 2 ^ β₃ * X ^ α₃` with
`0 ≤ α₁ ≤ α₂ ≤ α₃`, `1 ≤ α₃`, and strictly increasing dyadic exponents on colliding monomial
degrees. This rules out parametric polynomial identities in the Corvaja–Zannier Subspace Theorem
analysis of `z ^ q = 1 + 2 ^ a + 2 ^ b + 2 ^ c`.

## Main declarations

- `Polynomial.not_pow_eq_binomial_pos`: a polynomial `C c₀ + C c_N * X ^ N` over `ℚ` with
  `0 < c₀`, `0 < c_N`, and `1 ≤ N` is never a `q`-th power in `ℚ[X]` for `2 ≤ q`.
- `Polynomial.eq_two_and_sq_coeff_of_pow_eq_trinomial_pos`: if `Q ^ q` (`2 ≤ q`) equals a positive
  trinomial `C c₀ + C c_k * X ^ k + C c_N * X ^ N` (`0 < k < N`) in `ℚ[X]`, then `q = 2` and
  `c_k ^ 2 = 4 * c₀ * c_N`.
- `Polynomial.not_pow_eq_one_add_three_two_pow_monomials`: no `Q : ℚ[X]` satisfies
  `Q ^ q = 1 + C (2 ^ β₁) * X ^ α₁ + C (2 ^ β₂) * X ^ α₂ + C (2 ^ β₃) * X ^ α₃` under nondecreasing
  exponents `α₁ ≤ α₂ ≤ α₃` (`1 ≤ α₃`) and strict `β`-ordering on equal `α`-exponents.
- `Polynomial.not_pow_eq_X_pow_mul_one_add_three_two_pow_monomials`: Laurent-polynomial extension
  ruling out `P ^ q = X ^ (q * m) * (1 + ...)` in `ℚ[X]` for every `m : ℕ`.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

private lemma not_odd_dvd_two_pow {m K : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hdvd : m ∣ 2 ^ K) : False := by
  have hndvd : ¬ 2 ∣ m := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hm_odd)
  have hcop : Nat.Coprime m (2 ^ K) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm.pow_right K
  have hm1 : m ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl m) hdvd
  have := Nat.le_of_dvd zero_lt_one hm1
  omega

private lemma X_pow_dvd_of_coeff_zero_ne_zero {P R : ℚ[X]} (hP : P.coeff 0 ≠ 0) :
    ∀ {m : ℕ}, X ^ m ∣ P * R → X ^ m ∣ R := by
  intro m hm
  rw [X_pow_dvd_iff] at hm ⊢
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hmul := hm j hj
    rw [coeff_mul] at hmul
    have hmem : ((0 : ℕ), j) ∈ antidiagonal j := mem_antidiagonal.mpr (Nat.zero_add j)
    rw [sum_eq_single (0, j) (fun uv huv hne ↦ ?_) (fun h ↦ (h hmem).elim)] at hmul
    · exact (mul_eq_zero.mp hmul).resolve_left hP
    · have huv_eq := mem_antidiagonal.mp huv
      have huv2_lt : uv.2 < j := by
        rcases uv with ⟨u, v⟩
        by_cases hu0 : u = 0
        · exact absurd (Prod.ext hu0 (by dsimp at huv_eq; omega)) hne
        · dsimp at huv_eq ⊢; omega
      rw [ih uv.2 huv2_lt (huv2_lt.trans hj), mul_zero]

private lemma coeff_X_mul_derivative (P : ℚ[X]) (n : ℕ) :
    (X * derivative P).coeff n = (n : ℚ) * P.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma coeff_C_nat_mul_sub_X_mul_derivative (d : ℕ) (P : ℚ[X]) (n : ℕ) :
    (C (d : ℚ) * P - X * derivative P).coeff n = ((d : ℚ) - (n : ℚ)) * P.coeff n := by
  rw [coeff_sub, coeff_C_mul, coeff_X_mul_derivative]; ring

private lemma mul_pow_pred_mul_deg_sub_X_mul_derivative (Q : ℚ[X]) {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    C (q : ℚ) * Q ^ (q - 1) * (C (d : ℚ) * Q - X * derivative Q) =
      C ((q * d : ℕ) : ℚ) * Q ^ q - X * derivative (Q ^ q) := by
  calc C (q : ℚ) * Q ^ (q - 1) * (C (d : ℚ) * Q - X * derivative Q)
      = C (q : ℚ) * C (d : ℚ) * (Q ^ (q - 1) * Q) -
          X * (C (q : ℚ) * Q ^ (q - 1) * derivative Q) := by ring
    _ = C ((q * d : ℕ) : ℚ) * Q ^ q - X * derivative (Q ^ q) := by
        rw [← C_mul, ← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel hq, derivative_pow]

private lemma natDegree_C_add_C_mul_X_pow {a b : ℚ} {k : ℕ} (hk : 1 ≤ k) (hb : b ≠ 0) :
    (C a + C b * X ^ k).natDegree = k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_C_mul_X_pow_le b k))
  · rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    have hk0 : k ≠ 0 := by omega
    simp [hk0, hb]

private lemma natDegree_trinomial {a b c : ℚ} {j k : ℕ} (hjk : j < k) (hc : c ≠ 0) :
    (C a + C b * X ^ j + C c * X ^ k).natDegree = k := by
  have hk0 : k ≠ 0 := by omega
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le c k))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_X_pow_le b j).trans hjk.le
  · rw [coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
    simp [hk0, hjk.ne', hc]

private lemma natDegree_quadrinomial {a b c d_c : ℚ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hd : d_c ≠ 0) :
    (C a + C b * X ^ i + C c * X ^ j + C d_c * X ^ k).natDegree = k := by
  have hik : i < k := hij.trans hjk
  have hk0 : k ≠ 0 := by omega
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le d_c k))
    refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_X_pow_le c j).trans hjk.le))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_X_pow_le b i).trans hik.le))
  · rw [coeff_add, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_C_mul,
      coeff_X_pow, coeff_C_mul, coeff_X_pow]
    simp [hk0, hik.ne', hjk.ne', hd]

/-- A positive rational binomial `C c₀ + C c_N * X ^ N` (`0 < c₀`, `0 < c_N`, `1 ≤ N`) is never
a `q`-th power in `ℚ[X]` for `2 ≤ q`. -/
theorem not_pow_eq_binomial_pos {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) {c₀ c_N : ℚ}
    (hc₀ : 0 < c₀) (hcN : 0 < c_N) (Q : ℚ[X])
    (hQ : Q ^ q = C c₀ + C c_N * X ^ N) : False := by
  set d : ℕ := Q.natDegree
  have hqd : q * d = N := by
    have hdeg := congrArg natDegree hQ
    rwa [natDegree_pow, natDegree_C_add_C_mul_X_pow hN hcN.ne'] at hdeg
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero, mul_zero] at hqd; omega
  set G : ℚ[X] := C (d : ℚ) * Q - X * derivative Q
  have hid := mul_pow_pred_mul_deg_sub_X_mul_derivative Q (by omega : 1 ≤ q) d
  rw [hqd, hQ] at hid
  have hrhs : C (N : ℚ) * (C c₀ + C c_N * X ^ N) - X * derivative (C c₀ + C c_N * X ^ N) =
      C ((N : ℚ) * c₀) := by
    ext n
    rw [coeff_C_nat_mul_sub_X_mul_derivative, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
      coeff_C]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hN0 : 0 ≠ N := by omega
      simp [hN0]
    · simp only [hn0, ↓reduceIte, zero_add]
      split_ifs with hnN
      · subst hnN; ring
      · ring
  rw [hrhs] at hid
  have hc_ne : C ((N : ℚ) * c₀) ≠ 0 := C_ne_zero.mpr (by positivity)
  have hlhs_ne : C (q : ℚ) * Q ^ (q - 1) * G ≠ 0 := hid ▸ hc_ne
  have h1_ne : C (q : ℚ) * Q ^ (q - 1) ≠ 0 := left_ne_zero_of_mul hlhs_ne
  have hG_ne : G ≠ 0 := right_ne_zero_of_mul hlhs_ne
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul h1_ne |> fun h ↦ by
    rintro rfl; rw [zero_pow (by omega)] at h; exact h rfl
  have hdeg_lhs := congrArg natDegree hid
  rw [natDegree_mul h1_ne hG_ne, natDegree_mul (C_ne_zero.mpr (by positivity))
    (pow_ne_zero _ hQ_ne), natDegree_C, zero_add, natDegree_pow, natDegree_C] at hdeg_lhs
  change (q - 1) * d + G.natDegree = 0 at hdeg_lhs
  have : 1 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- If `Q ^ q = C c₀ + C c_k * X ^ k + C c_N * X ^ N` in `ℚ[X]` with `2 ≤ q`, `1 ≤ k`, `k < N`,
and `0 < c₀, c_k, c_N`, then `q = 2` and `c_k ^ 2 = 4 * c₀ * c_N`. -/
theorem eq_two_and_sq_coeff_of_pow_eq_trinomial_pos {q k N : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hkN : k < N) {c₀ c_k c_N : ℚ} (hc₀ : 0 < c₀) (hck : 0 < c_k) (hcN : 0 < c_N)
    (Q : ℚ[X]) (hQ : Q ^ q = C c₀ + C c_k * X ^ k + C c_N * X ^ N) :
    q = 2 ∧ c_k ^ 2 = 4 * c₀ * c_N := by
  set d : ℕ := Q.natDegree
  have hN_pos : 1 ≤ N := by omega
  have hqd : q * d = N := by
    have hdeg := congrArg natDegree hQ
    rwa [natDegree_pow, natDegree_trinomial hkN hcN.ne'] at hdeg
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero, mul_zero] at hqd; omega
  have hQ0_pow : (Q.coeff 0) ^ q = c₀ := by
    have hc := congrArg (fun P ↦ P.coeff 0) hQ
    have hk0 : 0 ≠ k := by omega
    have hN0 : 0 ≠ N := by omega
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, hk0, hN0, ↓reduceIte,
      mul_zero, add_zero] at hc
    rwa [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero] at hc
  have hQ0_ne : Q.coeff 0 ≠ 0 := by
    rintro h0; rw [h0, zero_pow (by omega)] at hQ0_pow; linarith
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0_ne (by simp [h])
  have hQd_ne : Q.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  have hderiv_deg : (derivative Q).natDegree = d - 1 ∧ derivative Q ≠ 0 := by
    have hcd : (derivative Q).coeff (d - 1) ≠ 0 := by
      rw [coeff_derivative, Nat.sub_add_cancel hd_pos]
      exact mul_ne_zero hQd_ne (by positivity)
    have hne : derivative Q ≠ 0 := fun h ↦ hcd (by simp [h])
    refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hcd), hne⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega : d < n + 1), zero_mul]
  have hk_le_d : k ≤ d := by
    have hder := congrArg derivative hQ
    rw [derivative_pow] at hder
    have hdvd_rhs : X ^ (k - 1) ∣ derivative (C c₀ + C c_k * X ^ k + C c_N * X ^ N) := by
      rw [X_pow_dvd_iff]
      intro n hn
      rw [coeff_derivative, coeff_add, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
        coeff_C_mul, coeff_X_pow]
      have h2 : n + 1 ≠ k := by omega
      have h3 : n + 1 ≠ N := by omega
      simp [h2, h3]
    rw [← hder] at hdvd_rhs
    have hc_pow0 : (C (q : ℚ) * Q ^ (q - 1)).coeff 0 ≠ 0 := by
      rw [coeff_C_mul, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
      exact mul_ne_zero (by positivity) (pow_ne_zero _ hQ0_ne)
    have hdvd_dQ : X ^ (k - 1) ∣ derivative Q :=
      X_pow_dvd_of_coeff_zero_ne_zero hc_pow0 hdvd_rhs
    have hle := natDegree_le_of_dvd hdvd_dQ hderiv_deg.2
    rw [natDegree_X_pow, hderiv_deg.1] at hle
    omega
  set G : ℚ[X] := C (d : ℚ) * Q - X * derivative Q
  have hid := mul_pow_pred_mul_deg_sub_X_mul_derivative Q (by omega : 1 ≤ q) d
  rw [hqd, hQ] at hid
  have hrhs : C (N : ℚ) * (C c₀ + C c_k * X ^ k + C c_N * X ^ N) -
      X * derivative (C c₀ + C c_k * X ^ k + C c_N * X ^ N) =
      C ((N : ℚ) * c₀) + C (((N - k : ℕ) : ℚ) * c_k) * X ^ k := by
    ext n
    rw [coeff_C_nat_mul_sub_X_mul_derivative]
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hk0 : 0 ≠ k := by omega
      have hN0 : 0 ≠ N := by omega
      simp [hk0, hN0]
    · simp only [hn0, ↓reduceIte, zero_add]
      rcases eq_or_ne n k with rfl | hnk
      · have hkN' : n ≠ N := by omega
        have hsub : ((N - n : ℕ) : ℚ) = (N : ℚ) - n := by
          have h : (N - n) + n = N := by omega
          have h' : ((N - n : ℕ) : ℚ) + n = N := by exact_mod_cast h
          linarith
        simp only [↓reduceIte, hkN', mul_one, mul_zero, add_zero, hsub]
      · simp only [hnk, ↓reduceIte, mul_zero, zero_add]
        split_ifs with hnN
        · rw [hnN]; ring
        · ring
  rw [hrhs] at hid
  have hck_pos : (0 : ℚ) < ((N - k : ℕ) : ℚ) * c_k :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hck
  have hrhs_deg : (C ((N : ℚ) * c₀) + C (((N - k : ℕ) : ℚ) * c_k) * X ^ k).natDegree = k :=
    natDegree_C_add_C_mul_X_pow hk hck_pos.ne'
  have hrhs_ne : C ((N : ℚ) * c₀) + C (((N - k : ℕ) : ℚ) * c_k) * X ^ k ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hrhs_deg; omega
  have hlhs_ne : C (q : ℚ) * Q ^ (q - 1) * G ≠ 0 := hid ▸ hrhs_ne
  have h1_ne : C (q : ℚ) * Q ^ (q - 1) ≠ 0 := left_ne_zero_of_mul hlhs_ne
  have hG_ne : G ≠ 0 := right_ne_zero_of_mul hlhs_ne
  have hdeg_eq := congrArg natDegree hid
  rw [hrhs_deg, natDegree_mul h1_ne hG_ne, natDegree_mul (C_ne_zero.mpr (by positivity))
    (pow_ne_zero _ hQ_ne), natDegree_C, zero_add, natDegree_pow] at hdeg_eq
  change (q - 1) * d + G.natDegree = k at hdeg_eq
  have hq2 : q = 2 := by
    by_contra hne2
    have : 2 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  subst hq2
  have hG_deg0 : G.natDegree = 0 := by omega
  have hkd : k = d := by omega
  have hQ_bin : Q = C (Q.coeff 0) + C (Q.coeff d) * X ^ d := by
    ext n
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hd0 : 0 ≠ d := by omega
      simp [hd0]
    · simp only [hn0, ↓reduceIte, zero_add]
      rcases lt_trichotomy n d with hlt | rfl | hgt
      · simp only [hlt.ne, ↓reduceIte, mul_zero]
        have hGn : G.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [coeff_C_nat_mul_sub_X_mul_derivative] at hGn
        have hdn_ne : (d : ℚ) - (n : ℚ) ≠ 0 := by
          have : (n : ℚ) < (d : ℚ) := Nat.cast_lt.mpr hlt
          linarith
        exact (mul_eq_zero.mp hGn).resolve_left hdn_ne
      · simp
      · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt hgt]
  have hsq : Q ^ 2 = C ((Q.coeff 0) ^ 2) + C (2 * Q.coeff 0 * Q.coeff d) * X ^ d +
      C ((Q.coeff d) ^ 2) * X ^ (2 * d) := by
    conv_lhs => rw [hQ_bin]
    rw [C_pow, C_mul, C_mul, C_ofNat, C_pow, show 2 * d = d * 2 by ring, pow_mul]
    ring
  rw [hsq] at hQ
  rw [hkd] at hQ
  have hNd : N = 2 * d := hqd.symm
  subst hNd
  have hd0 : 0 ≠ d := by omega
  have h2d0 : 0 ≠ 2 * d := by omega
  have hd2d : d ≠ 2 * d := by omega
  have hc0_eq : c₀ = (Q.coeff 0) ^ 2 := by
    have hc := congrArg (fun P ↦ P.coeff 0) hQ.symm
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, hd0, h2d0, ↓reduceIte,
      mul_zero, add_zero] at hc
    exact hc
  have hck_eq : c_k = 2 * Q.coeff 0 * Q.coeff d := by
    have hc := congrArg (fun P ↦ P.coeff d) hQ.symm
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, hd0.symm, hd2d, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add] at hc
    exact hc
  have hcN_eq : c_N = (Q.coeff d) ^ 2 := by
    have hc := congrArg (fun P ↦ P.coeff (2 * d)) hQ.symm
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, h2d0.symm, hd2d.symm, ↓reduceIte,
      mul_zero, mul_one, zero_add] at hc
    exact hc
  exact ⟨rfl, by rw [hc0_eq, hck_eq, hcN_eq]; ring⟩

private lemma not_pow_eq_quadrinomial_two_pow {q α₁ α₂ α₃ β₁ β₂ β₃ : ℕ} (hq : 2 ≤ q)
    (hα₁ : 1 ≤ α₁) (hα₁₂ : α₁ < α₂) (hα₂₃ : α₂ < α₃) (Q₀ : ℚ[X])
    (hQ₀ : Q₀ ^ q = 1 + C ((2 ^ β₁ : ℕ) : ℚ) * X ^ α₁ +
      C ((2 ^ β₂ : ℕ) : ℚ) * X ^ α₂ + C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃) :
    False := by
  set A : ℚ := ((2 ^ β₁ : ℕ) : ℚ)
  set B : ℚ := ((2 ^ β₂ : ℕ) : ℚ)
  set C₀ : ℚ := ((2 ^ β₃ : ℕ) : ℚ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hC_pos : 0 < C₀ := by dsimp [C₀]; positivity
  obtain ⟨Q, hQ, hQ0_one⟩ : ∃ Q : ℚ[X],
      Q ^ q = C 1 + C A * X ^ α₁ + C B * X ^ α₂ + C C₀ * X ^ α₃ ∧ Q.coeff 0 = 1 := by
    have hc0 : (Q₀.coeff 0) ^ q = 1 := by
      have hc := congrArg (fun P ↦ P.coeff 0) hQ₀
      have h1 : 0 ≠ α₁ := by omega
      have h2 : 0 ≠ α₂ := by omega
      have h3 : 0 ≠ α₃ := by omega
      simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, h1, h2, h3, ↓reduceIte,
        mul_zero, add_zero] at hc
      rwa [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero] at hc
    have habs : |Q₀.coeff 0| = 1 := by
      have hpow_abs : |Q₀.coeff 0| ^ q = 1 := by rw [← abs_pow, hc0, abs_one]
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : |Q₀.coeff 0| ^ q < (1 : ℚ) ^ q := pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)
        linarith [one_pow (M := ℚ) q]
      · have : (1 : ℚ) ^ q < |Q₀.coeff 0| ^ q := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        linarith [one_pow (M := ℚ) q]
    rcases abs_cases (Q₀.coeff 0) with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact ⟨Q₀, by simpa using hQ₀, by linarith⟩
    · have hval : Q₀.coeff 0 = -1 := by linarith
      have hq_even : Even q := by
        rw [hval] at hc0
        by_contra hodd
        rw [Nat.not_even_iff_odd.mp hodd |>.neg_one_pow] at hc0
        norm_num at hc0
      refine ⟨-Q₀, ?_, by simp [hval]⟩
      rw [hq_even.neg_pow, hQ₀]; simp
  clear Q₀ hQ₀
  set d : ℕ := Q.natDegree
  have hqd : q * d = α₃ := by
    have hdeg := congrArg natDegree hQ
    rwa [natDegree_pow, natDegree_quadrinomial hα₁₂ hα₂₃ hC_pos.ne'] at hdeg
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    rw [hd_zero, mul_zero] at hqd; omega
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0_one
  have hQd_ne : Q.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hQ_ne
  set G : ℚ[X] := C (d : ℚ) * Q - X * derivative Q
  have hid := mul_pow_pred_mul_deg_sub_X_mul_derivative Q (by omega : 1 ≤ q) d
  rw [hqd, hQ] at hid
  have hrhs : C (α₃ : ℚ) * (C 1 + C A * X ^ α₁ + C B * X ^ α₂ + C C₀ * X ^ α₃) -
      X * derivative (C 1 + C A * X ^ α₁ + C B * X ^ α₂ + C C₀ * X ^ α₃) =
      C (α₃ : ℚ) + C (((α₃ - α₁ : ℕ) : ℚ) * A) * X ^ α₁ +
        C (((α₃ - α₂ : ℕ) : ℚ) * B) * X ^ α₂ := by
    ext n
    rw [coeff_C_nat_mul_sub_X_mul_derivative]
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    have hsub1 : ((α₃ - α₁ : ℕ) : ℚ) = (α₃ : ℚ) - α₁ := by
      have h : (α₃ - α₁) + α₁ = α₃ := by omega
      have h' : ((α₃ - α₁ : ℕ) : ℚ) + α₁ = α₃ := by exact_mod_cast h
      linarith
    have hsub2 : ((α₃ - α₂ : ℕ) : ℚ) = (α₃ : ℚ) - α₂ := by
      have h : (α₃ - α₂) + α₂ = α₃ := by omega
      have h' : ((α₃ - α₂ : ℕ) : ℚ) + α₂ = α₃ := by exact_mod_cast h
      linarith
    rcases eq_or_ne n 0 with rfl | hn0
    · have e1 : 0 ≠ α₁ := by omega
      have e2 : 0 ≠ α₂ := by omega
      have e3 : 0 ≠ α₃ := by omega
      simp [e1, e2, e3]
    · simp only [hn0, ↓reduceIte, zero_add]
      rcases eq_or_ne n α₁ with rfl | hn1
      · have e2 : n ≠ α₂ := by omega
        have e3 : n ≠ α₃ := by omega
        simp only [↓reduceIte, e2, e3, mul_one, mul_zero, add_zero, hsub1]
      · simp only [hn1, ↓reduceIte, mul_zero, zero_add]
        rcases eq_or_ne n α₂ with rfl | hn2
        · have e3 : n ≠ α₃ := by omega
          simp only [↓reduceIte, e3, mul_one, mul_zero, add_zero, hsub2]
        · simp only [hn2, ↓reduceIte, mul_zero, zero_add]
          split_ifs with hn3
          · rw [hn3]; ring
          · ring
  rw [hrhs] at hid
  have hc2_pos : (0 : ℚ) < ((α₃ - α₂ : ℕ) : ℚ) * B :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hB_pos
  have hrhs_deg : (C (α₃ : ℚ) + C (((α₃ - α₁ : ℕ) : ℚ) * A) * X ^ α₁ +
      C (((α₃ - α₂ : ℕ) : ℚ) * B) * X ^ α₂).natDegree = α₂ :=
    natDegree_trinomial hα₁₂ hc2_pos.ne'
  have hrhs_ne : C (α₃ : ℚ) + C (((α₃ - α₁ : ℕ) : ℚ) * A) * X ^ α₁ +
      C (((α₃ - α₂ : ℕ) : ℚ) * B) * X ^ α₂ ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hrhs_deg; omega
  have hlhs_ne : C (q : ℚ) * Q ^ (q - 1) * G ≠ 0 := hid ▸ hrhs_ne
  have h1_ne : C (q : ℚ) * Q ^ (q - 1) ≠ 0 := left_ne_zero_of_mul hlhs_ne
  have hG_ne : G ≠ 0 := right_ne_zero_of_mul hlhs_ne
  have hdeg_eq := congrArg natDegree hid
  rw [hrhs_deg, natDegree_mul h1_ne hG_ne, natDegree_mul (C_ne_zero.mpr (by positivity))
    (pow_ne_zero _ hQ_ne), natDegree_C, zero_add, natDegree_pow] at hdeg_eq
  change (q - 1) * d + G.natDegree = α₂ at hdeg_eq
  by_cases hmid : ∃ n ∈ range d, 1 ≤ n ∧ Q.coeff n ≠ 0
  · let midSet : Finset ℕ := (range d).filter fun n ↦ 1 ≤ n ∧ Q.coeff n ≠ 0
    have hmid_ne : midSet.Nonempty := by
      rcases hmid with ⟨n, hn1, hn2, hn3⟩
      exact ⟨n, mem_filter.mpr ⟨hn1, hn2, hn3⟩⟩
    set d₂ : ℕ := midSet.max' hmid_ne
    have hd₂_mem := max'_mem midSet hmid_ne
    rw [mem_filter, mem_range] at hd₂_mem
    rcases hd₂_mem with ⟨hd₂_lt_d, hd₂_pos, hQd₂_ne⟩
    have hQ_zero_between : ∀ n, d₂ < n → n < d → Q.coeff n = 0 := by
      intro n hgt hlt
      by_contra hne
      have hn_mem : n ∈ midSet := mem_filter.mpr ⟨mem_range.mpr hlt, by omega, hne⟩
      have := le_max' midSet n hn_mem
      omega
    have hG_deg : G.natDegree = d₂ := by
      refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro n hn
        rw [coeff_C_nat_mul_sub_X_mul_derivative]
        rcases lt_trichotomy n d with hlt | rfl | hgt
        · rw [hQ_zero_between n hn hlt, mul_zero]
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      · rw [coeff_C_nat_mul_sub_X_mul_derivative]
        have hdn_ne : (d : ℚ) - (d₂ : ℚ) ≠ 0 := by
          have : (d₂ : ℚ) < (d : ℚ) := Nat.cast_lt.mpr hd₂_lt_d
          linarith
        exact mul_ne_zero hdn_ne hQd₂_ne
    have hα₂_eq : α₂ = (q - 1) * d + d₂ := by omega
    have hd_lt_α₂ : d < α₂ := by
      have : 1 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    let S₀ : ℚ[X] := binomialTrunc α₂ (1 / (q : ℚ))
    let S : ℚ[X] := S₀.comp (C A * X ^ α₁)
    have hS_sum : S =
        ∑ j ∈ range (α₂ + 1), C (Ring.choose (1 / (q : ℚ)) j * A ^ j) * X ^ (j * α₁) := by
      dsimp [S, S₀]
      rw [binomialTrunc_def, sum_comp]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul,
        mul_comm α₁ j]
    have hS_coeff (n : ℕ) : S.coeff n =
        if ∃ j ≤ α₂, n = j * α₁ then Ring.choose (1 / (q : ℚ)) (n / α₁) * A ^ (n / α₁) else 0 := by
      rw [hS_sum, finsetSum_coeff]
      by_cases hex : ∃ j ≤ α₂, n = j * α₁
      · simp only [hex, ↓reduceIte]
        rcases hex with ⟨j, hj_le, rfl⟩
        have hdiv : j * α₁ / α₁ = j := Nat.mul_div_cancel j (by omega)
        rw [hdiv]
        have hj_mem : j ∈ range (α₂ + 1) := mem_range.mpr (by omega)
        rw [sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ (h hj_mem).elim)]
        · rw [coeff_C_mul, coeff_X_pow]; simp
        · rw [coeff_C_mul, coeff_X_pow]
          have hne_mul : j * α₁ ≠ i * α₁ := fun heq ↦ hij (Nat.mul_right_cancel hα₁ heq.symm)
          simp [hne_mul]
      · simp only [hex, ↓reduceIte]
        refine sum_eq_zero fun j hj ↦ ?_
        rw [coeff_C_mul, coeff_X_pow]
        have hj_le : j ≤ α₂ := by rw [mem_range] at hj; omega
        have hne : n ≠ j * α₁ := fun heq ↦ hex ⟨j, hj_le, heq⟩
        simp [hne]
    have hchoose_ne (j : ℕ) : Ring.choose (1 / (q : ℚ)) j ≠ 0 := by
      rw [Ring.choose_eq_smul, smul_eq_mul]
      refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero)) ?_
      clear * - hq
      induction j with
      | zero => simp
      | succ r ihr =>
        rw [descPochhammer_succ_right, smeval_mul, smeval_sub, smeval_X, smeval_natCast]
        refine mul_ne_zero ihr ?_
        intro h0
        simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one] at h0
        have h1 : 1 / (q : ℚ) = (r : ℚ) := sub_eq_zero.mp h0
        have hq_pos : (0 : ℚ) < q := by positivity
        have h2 : (1 : ℚ) = (q : ℚ) * (r : ℚ) := by field_simp [hq_pos.ne'] at h1; linarith
        have hdvd : q ∣ 1 := ⟨r, by exact_mod_cast h2⟩
        have := Nat.le_of_dvd zero_lt_one hdvd
        omega
    have hS_pow_dvd : X ^ α₂ ∣ S ^ q - (C 1 + C A * X ^ α₁) := by
      obtain ⟨R₀, hR₀⟩ := X_pow_dvd_binomialTrunc_pow_sub_one_add_X α₂ (by omega : 1 ≤ q)
      have hcomp := congrArg (fun P : ℚ[X] ↦ P.comp (C A * X ^ α₁)) hR₀
      simp only [sub_comp, pow_comp, add_comp, one_comp, X_comp, mul_comp] at hcomp
      change S ^ q - (1 + C A * X ^ α₁) = (C A * X ^ α₁) ^ (α₂ + 1) * _ at hcomp
      rw [C_1, hcomp, mul_pow, ← C_pow, ← pow_mul, mul_assoc]
      have hexp : α₂ ≤ α₁ * (α₂ + 1) := by nlinarith
      exact dvd_trans (pow_dvd_pow X hexp) ⟨C (A ^ (α₂ + 1)) * R₀.comp (C A * X ^ α₁), by ring⟩
    have hQ_pow_dvd : X ^ α₂ ∣ Q ^ q - (C 1 + C A * X ^ α₁) := by
      have hrem : C 1 + C A * X ^ α₁ + C B * X ^ α₂ + C C₀ * X ^ α₃ - (C 1 + C A * X ^ α₁) =
          X ^ α₂ * (C B + C C₀ * X ^ (α₃ - α₂)) := by
        calc C 1 + C A * X ^ α₁ + C B * X ^ α₂ + C C₀ * X ^ α₃ - (C 1 + C A * X ^ α₁)
            = C B * X ^ α₂ + C C₀ * (X ^ α₂ * X ^ (α₃ - α₂)) := by
                rw [← pow_add, Nat.add_sub_of_le hα₂₃.le]; ring
          _ = X ^ α₂ * (C B + C C₀ * X ^ (α₃ - α₂)) := by ring
      rw [hQ, hrem]
      exact dvd_mul_right _ _
    have hQS_pow_dvd : X ^ α₂ ∣ Q ^ q - S ^ q := by
      rw [show Q ^ q - S ^ q =
        (Q ^ q - (C 1 + C A * X ^ α₁)) - (S ^ q - (C 1 + C A * X ^ α₁)) by ring]
      exact dvd_sub hQ_pow_dvd hS_pow_dvd
    have hQS_dvd : X ^ α₂ ∣ Q - S := by
      have hfac : Q ^ q - S ^ q = (∑ j ∈ range q, Q ^ j * S ^ (q - 1 - j)) * (Q - S) :=
        (geom_sum₂_mul Q S q).symm
      rw [hfac] at hQS_pow_dvd
      have hS0 : S.coeff 0 = 1 := by
        rw [hS_coeff]
        have hex : ∃ j ≤ α₂, 0 = j * α₁ := ⟨0, Nat.zero_le _, by simp⟩
        simp only [hex, ↓reduceIte, Nat.zero_div, Ring.choose_zero_right, pow_zero, mul_one]
      have hgeom0 : (∑ j ∈ range q, Q ^ j * S ^ (q - 1 - j)).coeff 0 ≠ 0 := by
        rw [coeff_zero_eq_eval_zero, eval_finsetSum]
        have hterm : ∀ j ∈ range q, (Q ^ j * S ^ (q - 1 - j)).eval 0 = 1 := fun j _ ↦ by
          rw [eval_mul, eval_pow, eval_pow, ← coeff_zero_eq_eval_zero,
            ← coeff_zero_eq_eval_zero, hQ0_one, hS0, one_pow, one_pow, mul_one]
        rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]
        positivity
      exact X_pow_dvd_of_coeff_zero_ne_zero hgeom0 hQS_pow_dvd
    have hQ_eq_S : ∀ n < α₂, Q.coeff n = S.coeff n := fun n hn ↦
      sub_eq_zero.mp (by rw [← coeff_sub]; exact (X_pow_dvd_iff.mp hQS_dvd) n hn)
    have hSd_ne : S.coeff d ≠ 0 := hQ_eq_S d hd_lt_α₂ ▸ hQd_ne
    have hSd₂_ne : S.coeff d₂ ≠ 0 := hQ_eq_S d₂ (hd₂_lt_d.trans hd_lt_α₂) ▸ hQd₂_ne
    obtain ⟨K, _, hd_eq⟩ : ∃ K ≤ α₂, d = K * α₁ := by
      by_contra hno; rw [hS_coeff] at hSd_ne; simp only [hno, ↓reduceIte] at hSd_ne
      exact hSd_ne rfl
    obtain ⟨K', _, hd₂_eq⟩ : ∃ K' ≤ α₂, d₂ = K' * α₁ := by
      by_contra hno; rw [hS_coeff] at hSd₂_ne; simp only [hno, ↓reduceIte] at hSd₂_ne
      exact hSd₂_ne rfl
    have hK'_pos : 1 ≤ K' := by
      by_contra! h0; have : K' = 0 := by omega
      subst this; omega
    have hK'_lt_K : K' < K := by
      by_contra! hle
      have := Nat.mul_le_mul_right α₁ hle
      omega
    have hS_mul_ne : ∀ j, j * α₁ < α₂ → S.coeff (j * α₁) ≠ 0 := fun j hj_lt ↦ by
      have hj_le : j ≤ α₂ := by nlinarith
      have hex : ∃ i ≤ α₂, j * α₁ = i * α₁ := ⟨j, hj_le, rfl⟩
      rw [hS_coeff]
      simp only [hex, ↓reduceIte, Nat.mul_div_cancel j (by omega : 0 < α₁)]
      exact mul_ne_zero (hchoose_ne j) (pow_ne_zero _ hA_pos.ne')
    by_cases hKp1_lt : (K + 1) * α₁ < α₂
    · have hdeg_lt : Q.natDegree < (K + 1) * α₁ := by
        change d < (K + 1) * α₁
        rw [hd_eq]; nlinarith
      have h0 : Q.coeff ((K + 1) * α₁) = 0 := coeff_eq_zero_of_natDegree_lt hdeg_lt
      rw [hQ_eq_S _ hKp1_lt] at h0
      exact hS_mul_ne (K + 1) hKp1_lt h0
    · push Not at hKp1_lt
      have hα₂_mul : α₂ = ((q - 1) * K + K') * α₁ := by
        rw [hα₂_eq, hd_eq, hd₂_eq]; ring
      have hsum_le : (q - 1) * K + K' ≤ K + 1 := by
        by_contra! hgt
        have := Nat.mul_lt_mul_of_pos_right hgt hα₁
        omega
      have hq2 : q = 2 := by
        by_contra hne2
        have : 2 * K ≤ (q - 1) * K := Nat.mul_le_mul_right K (by omega)
        omega
      have hK'1 : K' = 1 := by
        rw [hq2] at hsum_le; omega
      subst hq2 hK'1
      have hK2 : K = 2 := by
        by_contra hne2
        have hK3 : 3 ≤ K := by omega
        have h2_lt_d : 2 * α₁ < d := by rw [hd_eq]; nlinarith
        have hd₂_lt_2 : d₂ < 2 * α₁ := by rw [hd₂_eq]; nlinarith
        have h0 : Q.coeff (2 * α₁) = 0 := hQ_zero_between (2 * α₁) hd₂_lt_2 h2_lt_d
        have h2_lt_α₂ : 2 * α₁ < α₂ := h2_lt_d.trans hd_lt_α₂
        rw [hQ_eq_S _ h2_lt_α₂] at h0
        exact hS_mul_ne 2 h2_lt_α₂ h0
      subst hK2
      have hα₂_3 : α₂ = 3 * α₁ := hα₂_mul
      have hα₃_4 : α₃ = 4 * α₁ := by rw [← hqd, hd_eq]; ring
      have hrc1 : Ring.choose (1 / ((2 : ℕ) : ℚ)) 1 = 1 / 2 := by
        rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_one, smeval_X]
        norm_num
      have hrc2 : Ring.choose (1 / ((2 : ℕ) : ℚ)) 2 = -(1 / 8 : ℚ) := by
        rw [Ring.choose_eq_smul, smul_eq_mul, show (2 : ℕ) = 1 + 1 by rfl,
          descPochhammer_succ_right, descPochhammer_one, smeval_mul, smeval_X, smeval_sub,
          smeval_X, smeval_natCast]
        norm_num
      have hQ_explicit : Q = C 1 + C (A / 2) * X ^ α₁ + C (-(A ^ 2 / 8)) * X ^ (2 * α₁) := by
        ext n
        rcases lt_or_ge n (3 * α₁) with hn_lt | hn_ge
        · rw [hQ_eq_S n (by omega), hS_coeff]
          by_cases hn0 : n = 0
          · subst hn0
            have hex0 : ∃ j ≤ α₂, 0 = j * α₁ := ⟨0, Nat.zero_le _, (Nat.zero_mul α₁).symm⟩
            have e1 : 0 ≠ α₁ := by omega
            have e2 : 0 ≠ 2 * α₁ := by omega
            simp only [hex0, ↓reduceIte, Nat.zero_div, Ring.choose_zero_right, pow_zero, mul_one,
              coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, e1, e2, mul_zero, add_zero]
          · by_cases hn1 : n = α₁
            · rw [hn1]
              have hex1 : ∃ j ≤ α₂, α₁ = j * α₁ := ⟨1, by omega, (one_mul α₁).symm⟩
              have e0 : α₁ ≠ 0 := by omega
              have e2 : α₁ ≠ 2 * α₁ := by omega
              simp only [hex1, ↓reduceIte, Nat.div_self hα₁, pow_one, coeff_add, coeff_C,
                coeff_C_mul, coeff_X_pow, e0, e2, mul_zero, mul_one, add_zero, zero_add]
              rw [hrc1]; ring
            · by_cases hn2 : n = 2 * α₁
              · rw [hn2]
                have hex2 : ∃ j ≤ α₂, 2 * α₁ = j * α₁ := ⟨2, by omega, rfl⟩
                have e0 : 2 * α₁ ≠ 0 := by omega
                have e1 : 2 * α₁ ≠ α₁ := by omega
                simp only [hex2, ↓reduceIte, Nat.mul_div_cancel 2 hα₁, coeff_add, coeff_C,
                  coeff_C_mul, coeff_X_pow, e0, e1, mul_zero, mul_one, zero_add]
                rw [hrc2]; ring
              · have hno : ¬ ∃ j ≤ α₂, n = j * α₁ := by
                  rintro ⟨j, _, rfl⟩
                  have hj3 : j < 3 := by nlinarith
                  rcases j with _ | _ | _ | j <;> omega
                simp only [hno, ↓reduceIte, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
                  hn0, hn1, hn2, mul_zero, add_zero]
        · have hdeg_lt : Q.natDegree < n := by change d < n; omega
          rw [coeff_eq_zero_of_natDegree_lt hdeg_lt]
          have ne0 : n ≠ 0 := by omega
          have ne1 : n ≠ α₁ := by omega
          have ne2 : n ≠ 2 * α₁ := by omega
          simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, ne0, ne1, ne2, ↓reduceIte,
            mul_zero, add_zero]
      have hQ_sq : Q ^ 2 = C 1 + C A * X ^ α₁ + C (-(A ^ 3 / 8)) * X ^ (3 * α₁) +
          C (A ^ 4 / 64) * X ^ (4 * α₁) := by
        rw [hQ_explicit]
        set Y : ℚ[X] := X ^ α₁
        have hx2 : X ^ (2 * α₁) = Y ^ 2 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        have hx3 : X ^ (3 * α₁) = Y ^ 3 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        have hx4 : X ^ (4 * α₁) = Y ^ 4 := by dsimp [Y]; rw [← pow_mul, mul_comm]
        rw [hx2, hx3, hx4]
        have hexp : (C 1 + C (A / 2) * Y + C (-(A ^ 2 / 8)) * Y ^ 2) ^ 2 =
            C 1 ^ 2 + (C 2 * C 1 * C (A / 2)) * Y +
              (C (A / 2) ^ 2 + C 2 * C 1 * C (-(A ^ 2 / 8))) * Y ^ 2 +
              (C 2 * C (A / 2) * C (-(A ^ 2 / 8))) * Y ^ 3 +
              (C (-(A ^ 2 / 8)) ^ 2) * Y ^ 4 := by simp only [C_1, C_ofNat]; ring
        have t0 : C (1 : ℚ) ^ 2 = C 1 := by rw [← C_pow, one_pow]
        have t1 : C 2 * C 1 * C (A / 2) = C A := by
          rw [← C_mul, ← C_mul]; congr 1; ring
        have t2 : C (A / 2) ^ 2 + C 2 * C 1 * C (-(A ^ 2 / 8)) = 0 := by
          rw [← C_pow, ← C_mul, ← C_mul, ← C_add, ← C_0]; congr 1; ring
        have t3 : C 2 * C (A / 2) * C (-(A ^ 2 / 8)) = C (-(A ^ 3 / 8)) := by
          rw [← C_mul, ← C_mul]; congr 1; ring
        have t4 : C (-(A ^ 2 / 8)) ^ 2 = C (A ^ 4 / 64) := by
          rw [← C_pow]; congr 1; ring
        rw [hexp, t0, t1, t2, zero_mul, add_zero, t3, t4]
      rw [hQ_sq, hα₂_3, hα₃_4] at hQ
      have hc3 := congrArg (fun P ↦ P.coeff (3 * α₁)) hQ
      have e0 : 3 * α₁ ≠ 0 := by omega
      have e1 : 3 * α₁ ≠ α₁ := by omega
      have e4 : 3 * α₁ ≠ 4 * α₁ := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, e0, e1, e4, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add] at hc3
      have hpos3 : 0 < A ^ 3 / 8 := div_pos (pow_pos hA_pos 3) (by norm_num)
      linarith
  · push Not at hmid
    have hQ_bin : Q = C 1 + C (Q.coeff d) * X ^ d := by
      ext n
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
      rcases eq_or_ne n 0 with rfl | hn0
      · have hd0 : 0 ≠ d := by omega
        simp [hd0, hQ0_one]
      · simp only [hn0, ↓reduceIte, zero_add]
        rcases lt_trichotomy n d with hlt | rfl | hgt
        · simp [hlt.ne, hmid n (mem_range.mpr hlt) (by omega)]
        · simp
        · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt hgt]
    have hG_eq : G = C (d : ℚ) := by
      ext n
      rw [coeff_C_nat_mul_sub_X_mul_derivative, coeff_C]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [hQ0_one]
      · simp only [hn0, ↓reduceIte]
        rcases lt_trichotomy n d with hlt | rfl | hgt
        · rw [hmid n (mem_range.mpr hlt) (by omega), mul_zero]
        · simp
        · rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    have hG_deg0 : G.natDegree = 0 := by rw [hG_eq, natDegree_C]
    have hα₂_eq : α₂ = (q - 1) * d := by omega
    have hQ_pow_sum : Q ^ q =
        ∑ j ∈ range (q + 1), C ((q.choose j : ℚ) * (Q.coeff d) ^ j) * X ^ (j * d) := by
      conv_lhs => rw [hQ_bin, C_1, add_comm]
      rw [add_pow]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, ← C_pow, ← pow_mul, mul_comm d j, ← map_natCast C, C_mul]
      ring
    have hQq_coeff (n : ℕ) : (Q ^ q).coeff n =
        if ∃ j ≤ q, n = j * d then (q.choose (n / d) : ℚ) * (Q.coeff d) ^ (n / d) else 0 := by
      rw [hQ_pow_sum, finsetSum_coeff]
      by_cases hex : ∃ j ≤ q, n = j * d
      · simp only [hex, ↓reduceIte]
        rcases hex with ⟨j, hj_le, rfl⟩
        rw [Nat.mul_div_cancel j (by omega)]
        have hj_mem : j ∈ range (q + 1) := mem_range.mpr (by omega)
        rw [sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ (h hj_mem).elim)]
        · rw [coeff_C_mul, coeff_X_pow]; simp
        · rw [coeff_C_mul, coeff_X_pow]
          have hne_mul : j * d ≠ i * d := fun heq ↦ hij (Nat.mul_right_cancel hd_pos heq.symm)
          simp [hne_mul]
      · simp only [hex, ↓reduceIte]
        refine sum_eq_zero fun j hj ↦ ?_
        rw [coeff_C_mul, coeff_X_pow]
        have hj_le : j ≤ q := by rw [mem_range] at hj; omega
        have hne : n ≠ j * d := fun heq ↦ hex ⟨j, hj_le, heq⟩
        simp [hne]
    have hq_ge3 : 3 ≤ q := by
      by_contra! hlt3
      have hq2 : q = 2 := by omega
      subst hq2
      have hα₁_lt_d : α₁ < d := by omega
      have hc1 := congrArg (fun P ↦ P.coeff α₁) hQ
      have hex_no : ¬ ∃ j ≤ 2, α₁ = j * d := by
        rintro ⟨j, hj, hjd⟩
        rcases j with _ | _ | _ | j <;> omega
      rw [hQq_coeff] at hc1
      simp only [hex_no, ↓reduceIte] at hc1
      have e0 : α₁ ≠ 0 := by omega
      have e2 : α₁ ≠ α₂ := by omega
      have e3 : α₁ ≠ α₃ := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, e0, e2, e3, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add] at hc1
      linarith
    have hd_lt_α₂ : d < α₂ := by
      rw [hα₂_eq]
      have : 2 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hα₁_eq_d : α₁ = d := by
      by_contra hne_d
      have hc_d := congrArg (fun P ↦ P.coeff d) hQ
      have hex1 : ∃ j ≤ q, d = j * d := ⟨1, by omega, (one_mul d).symm⟩
      rw [hQq_coeff] at hc_d
      simp only [hex1, ↓reduceIte, Nat.div_self hd_pos] at hc_d
      have e0 : d ≠ 0 := by omega
      have e1 : d ≠ α₁ := Ne.symm hne_d
      have e2 : d ≠ α₂ := hd_lt_α₂.ne
      have e3 : d ≠ α₃ := (hd_lt_α₂.trans hα₂₃).ne
      simp only [Nat.choose_one_right, pow_one, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow,
        e0, e1, e2, e3, ↓reduceIte, mul_zero, add_zero] at hc_d
      exact mul_ne_zero (by positivity) hQd_ne hc_d
    have h2d_eq_α₂ : 2 * d = α₂ := by
      by_contra hne_2d
      have hc_2d := congrArg (fun P ↦ P.coeff (2 * d)) hQ
      have hex2 : ∃ j ≤ q, 2 * d = j * d := ⟨2, by omega, rfl⟩
      rw [hQq_coeff] at hc_2d
      simp only [hex2, ↓reduceIte, Nat.mul_div_cancel 2 hd_pos] at hc_2d
      have e0 : 2 * d ≠ 0 := by omega
      have e1 : 2 * d ≠ α₁ := by omega
      have e2 : 2 * d ≠ α₂ := hne_2d
      have e3 : 2 * d ≠ α₃ := by rw [← hqd]; nlinarith
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, e0, e1, e2, e3, ↓reduceIte,
        mul_zero, add_zero] at hc_2d
      have hch2_pos : 0 < q.choose 2 := Nat.choose_pos (by omega)
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hch2_pos.ne') (pow_ne_zero 2 hQd_ne) hc_2d
    have hq3 : q = 3 := by
      rw [hα₂_eq] at h2d_eq_α₂
      have := Nat.mul_right_cancel hd_pos h2d_eq_α₂
      omega
    subst hq3
    have hc_d : 3 * Q.coeff d = A := by
      have hc := congrArg (fun P ↦ P.coeff d) hQ
      have hex1 : ∃ j ≤ 3, d = j * d := ⟨1, by decide, (one_mul d).symm⟩
      rw [hQq_coeff] at hc
      simp only [hex1, ↓reduceIte, Nat.div_self hd_pos, Nat.choose_one_right, Nat.cast_ofNat,
        pow_one] at hc
      rw [← hα₁_eq_d] at hc
      have ed0 : α₁ ≠ 0 := by omega
      have ed2 : α₁ ≠ α₂ := by omega
      have ed3 : α₁ ≠ α₃ := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, ed0, ed2, ed3, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add] at hc
      rwa [hα₁_eq_d] at hc
    have hc_3d : (Q.coeff d) ^ 3 = C₀ := by
      have hc := congrArg (fun P ↦ P.coeff (3 * d)) hQ
      have hex3 : ∃ j ≤ 3, 3 * d = j * d := ⟨3, le_rfl, rfl⟩
      rw [hQq_coeff] at hc
      simp only [hex3, ↓reduceIte, Nat.mul_div_cancel 3 hd_pos, Nat.choose_self, Nat.cast_one,
        one_mul] at hc
      rw [hqd] at hc
      have e30 : α₃ ≠ 0 := by omega
      have e31 : α₃ ≠ α₁ := by omega
      have e32 : α₃ ≠ α₂ := by omega
      simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, e30, e31, e32, ↓reduceIte,
        mul_zero, mul_one, zero_add] at hc
      exact hc
    have hcubeQ : (27 : ℚ) * C₀ = A ^ 3 := by
      calc (27 : ℚ) * C₀ = 27 * (Q.coeff d) ^ 3 := by rw [hc_3d]
        _ = (3 * Q.coeff d) ^ 3 := by ring
        _ = A ^ 3 := by rw [hc_d]
    have hcubeN : 27 * 2 ^ β₃ = 2 ^ (3 * β₁) := by
      dsimp [A, C₀] at hcubeQ
      rw [← Nat.cast_pow, ← pow_mul, mul_comm β₁ 3] at hcubeQ
      exact_mod_cast hcubeQ
    exact not_odd_dvd_two_pow (m := 27) (K := 3 * β₁) (by decide) (by decide) ⟨2 ^ β₃, hcubeN.symm⟩

/-- **Impossibility of four-term dyadic polynomial powers**: for `2 ≤ q`, `α₁ ≤ α₂ ≤ α₃`,
`1 ≤ α₃`, `(α₁ = 0 → 1 ≤ β₁)`, `(α₁ = α₂ → β₁ < β₂)`, and `(α₂ = α₃ → β₂ < β₃)`, no polynomial
`Q : ℚ[X]` satisfies
`Q ^ q = 1 + C (2 ^ β₁) * X ^ α₁ + C (2 ^ β₂) * X ^ α₂ + C (2 ^ β₃) * X ^ α₃`. -/
theorem not_pow_eq_one_add_three_two_pow_monomials {q α₁ α₂ α₃ β₁ β₂ β₃ : ℕ} (hq : 2 ≤ q)
    (hα₁₂ : α₁ ≤ α₂) (hα₂₃ : α₂ ≤ α₃) (hα₃ : 1 ≤ α₃)
    (hβ₀₁ : α₁ = 0 → 1 ≤ β₁) (hβ₁₂ : α₁ = α₂ → β₁ < β₂) (hβ₂₃ : α₂ = α₃ → β₂ < β₃)
    (Q : ℚ[X])
    (hQ : Q ^ q = 1 + C ((2 ^ β₁ : ℕ) : ℚ) * X ^ α₁ +
      C ((2 ^ β₂ : ℕ) : ℚ) * X ^ α₂ + C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃) :
    False := by
  rcases eq_or_lt_of_le (Nat.zero_le α₁) with h01 | h01
  · subst h01
    have hβ₁_pos : 1 ≤ β₁ := hβ₀₁ rfl
    rcases eq_or_lt_of_le hα₁₂ with h12 | h12
    · subst h12
      have hbin : Q ^ q =
          C (1 + ((2 ^ β₁ : ℕ) : ℚ) + ((2 ^ β₂ : ℕ) : ℚ)) + C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃ := by
        rw [hQ]; simp [C_1, C_add]
      exact not_pow_eq_binomial_pos hq hα₃ (by positivity) (by positivity) Q hbin
    · rcases eq_or_lt_of_le hα₂₃ with h23 | h23
      · subst h23
        have hbin : Q ^ q =
            C (1 + ((2 ^ β₁ : ℕ) : ℚ)) +
              C (((2 ^ β₂ : ℕ) : ℚ) + ((2 ^ β₃ : ℕ) : ℚ)) * X ^ α₂ := by
          rw [hQ]; simp [C_1, C_add]; ring
        exact not_pow_eq_binomial_pos hq hα₃ (by positivity) (by positivity) Q hbin
      · have htri : Q ^ q =
            C (1 + ((2 ^ β₁ : ℕ) : ℚ)) + C ((2 ^ β₂ : ℕ) : ℚ) * X ^ α₂ +
              C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃ := by
          rw [hQ]; simp [C_1, C_add]
        obtain ⟨_, hsq⟩ := eq_two_and_sq_coeff_of_pow_eq_trinomial_pos hq h12 h23
          (by positivity) (by positivity) (by positivity) Q htri
        have hnat : (2 ^ β₂) ^ 2 = 4 * (1 + 2 ^ β₁) * 2 ^ β₃ := by exact_mod_cast hsq
        rw [← pow_mul, mul_comm β₂ 2] at hnat
        have hodd : Odd (1 + 2 ^ β₁) := by
          rw [add_comm]; exact Even.add_one (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        have hge3 : 3 ≤ 1 + 2 ^ β₁ := by
          have : 2 ^ 1 ≤ 2 ^ β₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hβ₁_pos
          omega
        exact not_odd_dvd_two_pow hodd hge3 ⟨4 * 2 ^ β₃, by rw [hnat]; ring⟩
  · rcases eq_or_lt_of_le hα₁₂ with h12 | h12
    · subst h12
      have hβ₁₂_lt : β₁ < β₂ := hβ₁₂ rfl
      rcases eq_or_lt_of_le hα₂₃ with h23 | h23
      · subst h23
        have hbin : Q ^ q = C 1 +
            C (((2 ^ β₁ : ℕ) : ℚ) + ((2 ^ β₂ : ℕ) : ℚ) + ((2 ^ β₃ : ℕ) : ℚ)) * X ^ α₁ := by
          rw [hQ]; simp [C_1, C_add]; ring
        exact not_pow_eq_binomial_pos hq hα₃ zero_lt_one (by positivity) Q hbin
      · have htri : Q ^ q = C 1 +
            C (((2 ^ β₁ : ℕ) : ℚ) + ((2 ^ β₂ : ℕ) : ℚ)) * X ^ α₁ +
              C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃ := by
          rw [hQ]; simp [C_1, C_add]; ring
        obtain ⟨_, hsq⟩ := eq_two_and_sq_coeff_of_pow_eq_trinomial_pos hq h01 h23
          zero_lt_one (by positivity) (by positivity) Q htri
        have hnat : (2 ^ β₁ + 2 ^ β₂) ^ 2 = 4 * 1 * 2 ^ β₃ := by exact_mod_cast hsq
        have hfac : 2 ^ β₁ + 2 ^ β₂ = 2 ^ β₁ * (1 + 2 ^ (β₂ - β₁)) := by
          rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hβ₁₂_lt.le]
        rw [hfac, mul_pow, show 4 * 1 * 2 ^ β₃ = 2 ^ (β₃ + 2) by ring] at hnat
        have hodd : Odd (1 + 2 ^ (β₂ - β₁)) := by
          rw [add_comm]
          exact Even.add_one (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        have hge3 : 3 ≤ 1 + 2 ^ (β₂ - β₁) := by
          have : 2 ^ 1 ≤ 2 ^ (β₂ - β₁) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        exact not_odd_dvd_two_pow hodd hge3
          ⟨(2 ^ β₁) ^ 2 * (1 + 2 ^ (β₂ - β₁)), by rw [← hnat]; ring⟩
    · rcases eq_or_lt_of_le hα₂₃ with h23 | h23
      · subst h23
        have hβ₂₃_lt : β₂ < β₃ := hβ₂₃ rfl
        have htri : Q ^ q = C 1 + C ((2 ^ β₁ : ℕ) : ℚ) * X ^ α₁ +
            C (((2 ^ β₂ : ℕ) : ℚ) + ((2 ^ β₃ : ℕ) : ℚ)) * X ^ α₂ := by
          rw [hQ]; simp [C_1, C_add]; ring
        obtain ⟨_, hsq⟩ := eq_two_and_sq_coeff_of_pow_eq_trinomial_pos hq h01 h12
          zero_lt_one (by positivity) (by positivity) Q htri
        have hnat : (2 ^ β₁) ^ 2 = 4 * 1 * (2 ^ β₂ + 2 ^ β₃) := by exact_mod_cast hsq
        have hfac : 2 ^ β₂ + 2 ^ β₃ = 2 ^ β₂ * (1 + 2 ^ (β₃ - β₂)) := by
          rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hβ₂₃_lt.le]
        rw [hfac, ← pow_mul, mul_comm β₁ 2] at hnat
        have hodd : Odd (1 + 2 ^ (β₃ - β₂)) := by
          rw [add_comm]
          exact Even.add_one (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))
        have hge3 : 3 ≤ 1 + 2 ^ (β₃ - β₂) := by
          have : 2 ^ 1 ≤ 2 ^ (β₃ - β₂) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        exact not_odd_dvd_two_pow hodd hge3 ⟨4 * 2 ^ β₂, by rw [hnat]; ring⟩
      · exact not_pow_eq_quadrinomial_two_pow hq h01 h12 h23 Q hQ

/-- **Laurent-polynomial form of the four-term dyadic power obstruction**: for `2 ≤ q`, `m : ℕ`,
`α₁ ≤ α₂ ≤ α₃`, `1 ≤ α₃`, `(α₁ = 0 → 1 ≤ β₁)`, `(α₁ = α₂ → β₁ < β₂)`, and
`(α₂ = α₃ → β₂ < β₃)`, no polynomial `P : ℚ[X]` satisfies
`P ^ q = X ^ (q * m) * (1 + C (2 ^ β₁) * X ^ α₁ + C (2 ^ β₂) * X ^ α₂ + C (2 ^ β₃) * X ^ α₃)`. -/
theorem not_pow_eq_X_pow_mul_one_add_three_two_pow_monomials {q m α₁ α₂ α₃ β₁ β₂ β₃ : ℕ}
    (hq : 2 ≤ q) (hα₁₂ : α₁ ≤ α₂) (hα₂₃ : α₂ ≤ α₃) (hα₃ : 1 ≤ α₃)
    (hβ₀₁ : α₁ = 0 → 1 ≤ β₁) (hβ₁₂ : α₁ = α₂ → β₁ < β₂) (hβ₂₃ : α₂ = α₃ → β₂ < β₃)
    (P : ℚ[X])
    (hP : P ^ q = X ^ (q * m) * (1 + C ((2 ^ β₁ : ℕ) : ℚ) * X ^ α₁ +
      C ((2 ^ β₂ : ℕ) : ℚ) * X ^ α₂ + C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃)) :
    False := by
  set F : ℚ[X] := 1 + C ((2 ^ β₁ : ℕ) : ℚ) * X ^ α₁ +
    C ((2 ^ β₂ : ℕ) : ℚ) * X ^ α₂ + C ((2 ^ β₃ : ℕ) : ℚ) * X ^ α₃
  have hdiv : ∀ (k : ℕ) (R : ℚ[X]), R ^ q = X ^ (q * k) * F → ∃ Q : ℚ[X], Q ^ q = F := by
    intro k
    induction k with
    | zero => intro R hR; exact ⟨R, by simpa using hR⟩
    | succ k ih =>
      intro R hR
      have hR0_pow : (R.coeff 0) ^ q = 0 := by
        have hc := congrArg (fun G ↦ G.coeff 0) hR
        rw [coeff_zero_eq_eval_zero, eval_pow, coeff_zero_eq_eval_zero, eval_mul, eval_pow,
          eval_X, zero_pow (by positivity), zero_mul] at hc
        rwa [← coeff_zero_eq_eval_zero] at hc
      have hR0 : R.coeff 0 = 0 := eq_zero_of_pow_eq_zero hR0_pow
      obtain ⟨R₁, rfl⟩ : X ∣ R := X_dvd_iff.mpr hR0
      rw [mul_pow, show q * (k + 1) = q + q * k by ring, pow_add, mul_assoc] at hR
      have hXq_ne : (X : ℚ[X]) ^ q ≠ 0 := pow_ne_zero q X_ne_zero
      exact ih R₁ (mul_left_cancel₀ hXq_ne hR)
  obtain ⟨Q, hQ⟩ := hdiv m P hP
  exact not_pow_eq_one_add_three_two_pow_monomials hq hα₁₂ hα₂₃ hα₃ hβ₀₁ hβ₁₂ hβ₂₃ Q hQ

end Polynomial
