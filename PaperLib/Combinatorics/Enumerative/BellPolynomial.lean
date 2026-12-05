module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Basic

/-!
# Partial Ordinary Bell Polynomials and Exponential-Composition Expansions

This module develops the algebraic, combinatorial, generating-function, and quantitative analytic
theory of the *partial ordinary Bell polynomials* $\widehat{B}_{n, k}(x_1, x_2, \dots)$, defined
recursively over any semiring $R$ for a $1$-indexed sequence $x : \mathbb{N} \to R$ by
$\widehat{B}_{0, 0}(x) = 1$, $\widehat{B}_{n+1, 0}(x) = \widehat{B}_{0, k+1}(x) = 0$, and
$$\widehat{B}_{n+1, k+1}(x) = \sum_{j=1}^{n+1} x_j \, \widehat{B}_{n+1-j, k}(x).$$

## Main declarations

- `ordBellPoly`, `ordBellPoly_def`, `ordBellPoly_zero_zero`, `ordBellPoly_succ_zero`,
  `ordBellPoly_zero_succ`, `ordBellPoly_succ_succ`, `ordBellPoly_eq_zero_of_lt`,
  `ordBellPoly_self`, `ordBellPoly_one`, `ordBellPoly_congr`, `ordBellPoly_eq_zero_of_mul_lt`,
  `map_ordBellPoly`: core definition, base cases, vanishing, support congruence, and ring
  homomorphism compatibility over arbitrary semirings.
- `PowerSeries.coeff_pow_of_constantCoeff_eq_zero`, `Polynomial.coeff_pow_sum_Icc`,
  `Polynomial.coeff_pow_sum_Icc_of_le`, `sum_Icc_pow_eq_sum_ordBellPoly`: formal power series and
  polynomial generating-function characterizations, and evaluation expansion of
  $(\sum_{m=1}^{M} x_m)^k$.
- `ordBellPoly_add`, `ordBellPoly_eq_sum_tuples`, `ordBellPoly_smul`, `ordBellPoly_pow_mul`,
  `ordBellPoly_const_one`, `ordBellPoly_nonneg`, `ordBellPoly_le_of_le`, `abs_ordBellPoly_le`,
  `ordBellPoly_two_one`, `ordBellPoly_two_two`, `ordBellPoly_three_one`, `ordBellPoly_three_two`,
  `ordBellPoly_three_three`: convolution identity, composition-tuple sum characterization,
  homogeneity, constant-sequence binomial evaluation, monotonicity, triangle inequality, and
  low-degree evaluations.
- `expOrdBellPoly`, `expOrdBellPoly_def`, `expOrdBellPoly_zero`, `expOrdBellPoly_one`,
  `expOrdBellPoly_two`, `expOrdBellPoly_congr`, `expOrdBellPoly_pow_mul`,
  `abs_exp_mul_sum_sub_sum_expOrdBellPoly_le`, `exists_expOrdBellPoly_witness`: exponential-Bell
  coefficients $Q_n(x; u) = \sum_{k=0}^n \frac{u^k}{k!} \widehat{B}_{n, k}(x)$ and their
  quantitative uniform Taylor-truncation remainder bound for
  $\exp\!\left(u \sum_{m=1}^{N} x_m\right)$.
-/

@[expose] public section

open Finset

/-! ### Core definition and basic properties -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The partial ordinary Bell polynomial $\widehat{B}_{n, k}(x_1, x_2, \dots)$ evaluated on a
$1$-indexed sequence `x : ℕ → R` (with `x 0` unused), defined recursively by
$\widehat{B}_{0, 0}(x) = 1$, $\widehat{B}_{n+1, 0}(x) = \widehat{B}_{0, k+1}(x) = 0$, and
$\widehat{B}_{n+1, k+1}(x) = \sum_{j=1}^{n+1} x_j \, \widehat{B}_{n+1-j, k}(x)$. -/
def ordBellPoly : ℕ → ℕ → (ℕ → R) → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, x => ∑ j ∈ Finset.Icc 1 (n + 1), x j * ordBellPoly (n + 1 - j) k x

/-- Base value $\widehat{B}_{0, 0}(x) = 1$. -/
@[simp] theorem ordBellPoly_zero_zero (x : ℕ → R) : ordBellPoly 0 0 x = 1 := rfl

/-- Boundary vanishing $\widehat{B}_{n + 1, 0}(x) = 0$. -/
@[simp] theorem ordBellPoly_succ_zero (n : ℕ) (x : ℕ → R) : ordBellPoly (n + 1) 0 x = 0 := rfl

/-- Boundary vanishing $\widehat{B}_{0, k + 1}(x) = 0$. -/
@[simp] theorem ordBellPoly_zero_succ (k : ℕ) (x : ℕ → R) : ordBellPoly 0 (k + 1) x = 0 := rfl

/-- Recursive convolution formula for $\widehat{B}_{n + 1, k + 1}(x)$. -/
theorem ordBellPoly_succ_succ (n k : ℕ) (x : ℕ → R) :
    ordBellPoly (n + 1) (k + 1) x =
      ∑ j ∈ Finset.Icc 1 (n + 1), x j * ordBellPoly (n + 1 - j) k x := rfl

/-- Definitional pattern-matching unfolding of `ordBellPoly`. -/
theorem ordBellPoly_def (n k : ℕ) (x : ℕ → R) :
    ordBellPoly n k x =
      match n, k with
      | 0, 0 => 1
      | _ + 1, 0 => 0
      | 0, _ + 1 => 0
      | m + 1, l + 1 => ∑ j ∈ Finset.Icc 1 (m + 1), x j * ordBellPoly (m + 1 - j) l x := by
  cases n <;> cases k <;> rfl

/-- Vanishing above the diagonal: $\widehat{B}_{n, k}(x) = 0$ whenever $n < k$. -/
theorem ordBellPoly_eq_zero_of_lt {n k : ℕ} (h : n < k) (x : ℕ → R) :
    ordBellPoly n k x = 0 := by
  induction k generalizing n with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ k ih =>
    cases n with
    | zero => exact ordBellPoly_zero_succ k x
    | succ n =>
      rw [ordBellPoly_succ_succ]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; rw [ih (by omega), mul_zero]

/-- Diagonal evaluation: $\widehat{B}_{n, n}(x) = x_1^n$. -/
@[simp] theorem ordBellPoly_self (n : ℕ) (x : ℕ → R) : ordBellPoly n n x = x 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ordBellPoly_succ_succ, Finset.sum_eq_single 1]
    · simp [ih, pow_succ']
    · intro j hj hj1; rw [Finset.mem_Icc] at hj
      rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero]
    · exact fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩) h1

/-- First-column evaluation: $\widehat{B}_{n, 1}(x) = x_n$ for $n \ge 1$. -/
theorem ordBellPoly_one {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) : ordBellPoly n 1 x = x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ordBellPoly_succ_succ, Finset.sum_eq_single (m + 1)]
  · simp
  · intro j hj hjm; rw [Finset.mem_Icc] at hj
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m + 1 - j by omega)
    rw [hr, ordBellPoly_succ_zero, mul_zero]
  · exact fun hm ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) hm

/-- Support congruence: $\widehat{B}_{n, k}(x)$ depends only on $x_1, \dots, x_n$. -/
theorem ordBellPoly_congr {n k : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    ordBellPoly n k x = ordBellPoly n k y := by
  induction k generalizing n with
  | zero => cases n <;> rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [h j hj.1 hj.2, ih fun m hm1 hm2 ↦ h m hm1 (by omega)]

/-- Vanishing for bounded-support sequences: if $x_m = 0$ for all $m > M$, then
$\widehat{B}_{n, k}(x) = 0$ whenever $k M < n$. -/
theorem ordBellPoly_eq_zero_of_mul_lt {n k M : ℕ} {x : ℕ → R}
    (hx : ∀ m, M < m → x m = 0) (h : k * M < n) :
    ordBellPoly n k x = 0 := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact ordBellPoly_succ_zero m x
  | succ k ih =>
    cases n with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ n =>
      rw [ordBellPoly_succ_succ]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      by_cases hjM : M < j
      · rw [hx j hjM, zero_mul]
      · rw [Nat.succ_mul] at h; rw [ih (by omega), mul_zero]

/-- Ring homomorphism compatibility of `ordBellPoly`. -/
theorem map_ordBellPoly {S : Type*} [Semiring S] (f : R →+* S) (n k : ℕ) (x : ℕ → R) :
    f (ordBellPoly n k x) = ordBellPoly n k (fun m ↦ f (x m)) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, ih]

/-- Concrete evaluation $\widehat{B}_{2, 1}(x) = x_2$. -/
theorem ordBellPoly_two_one (x : ℕ → R) : ordBellPoly 2 1 x = x 2 := ordBellPoly_one (by decide) x

/-- Concrete evaluation $\widehat{B}_{2, 2}(x) = x_1^2$. -/
theorem ordBellPoly_two_two (x : ℕ → R) : ordBellPoly 2 2 x = x 1 ^ 2 := ordBellPoly_self 2 x

/-- Concrete evaluation $\widehat{B}_{3, 1}(x) = x_3$. -/
theorem ordBellPoly_three_one (x : ℕ → R) : ordBellPoly 3 1 x = x 3 := ordBellPoly_one (by decide) x

/-- Concrete evaluation $\widehat{B}_{3, 3}(x) = x_1^3$. -/
theorem ordBellPoly_three_three (x : ℕ → R) : ordBellPoly 3 3 x = x 1 ^ 3 := ordBellPoly_self 3 x

private theorem sum_range_choose_eq (n k : ℕ) :
    ∑ m ∈ Finset.range n, m.choose k = n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

/-- Evaluation on the constant-$1$ sequence: for $n \ge 1$ and $k \ge 1$,
$\widehat{B}_{n, k}(1, 1, \dots) = \binom{n - 1}{k - 1}$. -/
theorem ordBellPoly_const_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ordBellPoly n k (fun _ ↦ (1 : R)) = ((n - 1).choose (k - 1) : R) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hn hk; simp only [Nat.add_sub_cancel]
  induction k' generalizing n' with
  | zero => rw [ordBellPoly_one (Nat.succ_pos n'), Nat.choose_zero_right, Nat.cast_one]
  | succ k' ih =>
    rw [ordBellPoly_succ_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n')]
    simp only [Nat.sub_self, ordBellPoly_zero_succ, mul_zero, add_zero]
    have hbij : ∑ j ∈ Finset.Icc 1 n',
        (1 : R) * ordBellPoly (n' + 1 - j) (k' + 1) (fun _ ↦ (1 : R)) =
        ∑ m ∈ Finset.range n', (m.choose k' : R) := by
      refine Finset.sum_bij (fun j _ ↦ n' - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨n' - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [one_mul, show n' + 1 - j = (n' - j) + 1 by omega, ih (n' - j)]
    rw [hbij, ← Nat.cast_sum, sum_range_choose_eq]

end Semiring

/-! ### Formal power series and polynomial generating functions -/

namespace PowerSeries

/-- Coefficients of powers of a formal power series with zero constant term are partial ordinary
Bell polynomials in the coefficients of the series:
$[X^n] f(X)^k = \widehat{B}_{n, k}([X^1] f, [X^2] f, \dots)$. -/
theorem coeff_pow_of_constantCoeff_eq_zero {R : Type*} [Semiring R]
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) (n k : ℕ) :
    PowerSeries.coeff n (f ^ k) = ordBellPoly n k (fun m ↦ PowerSeries.coeff m f) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    cases n with
    | zero => simp [hf]
    | succ n =>
      rw [ordBellPoly_succ_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ']
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, hf, zero_mul, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
      · intro a _ b _ h; exact Nat.succ.inj h
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rw [ih]

end PowerSeries

/-! ### Convolution identity and polynomial generating functions -/

section SemiringIdentities

variable {R : Type*} [Semiring R]

/-- Convolution identity in the index $k$:
$\widehat{B}_{n, k_1 + k_2}(x) =
\sum_{j=0}^{n} \widehat{B}_{j, k_1}(x) \widehat{B}_{n - j, k_2}(x)$. -/
theorem ordBellPoly_add (n k₁ k₂ : ℕ) (x : ℕ → R) :
    ordBellPoly n (k₁ + k₂) x =
      ∑ j ∈ Finset.range (n + 1), ordBellPoly j k₁ x * ordBellPoly (n - j) k₂ x := by
  let f : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else x m
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hfx : ∀ r s, PowerSeries.coeff r (f ^ s) = ordBellPoly r s x := fun r s ↦ by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
    exact ordBellPoly_congr fun m hm1 _ ↦ by simp [f, show m ≠ 0 by omega]
  rw [← hfx n (k₁ + k₂), pow_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hfx j k₁, hfx (n - j) k₂]

end SemiringIdentities

namespace Polynomial

/-- Coefficient extraction for the $k$-th power of a truncated polynomial
$\sum_{m=1}^{M} x_m X^m$:
$[X^n]\!\left(\sum_{m=1}^{M} x_m X^m\right)^k = \widehat{B}_{n, k}(\tilde{x})$, where
$\tilde{x}_m = x_m$ for $m \le M$ and $0$ for $m > M$. -/
theorem coeff_pow_sum_Icc {R : Type*} [Semiring R] (x : ℕ → R) (M k n : ℕ) :
    ((∑ m ∈ Finset.Icc 1 M, Polynomial.C (x m) * Polynomial.X ^ m) ^ k).coeff n =
      ordBellPoly n k (fun m ↦ if m ≤ M then x m else 0) := by
  set p : Polynomial R := ∑ m ∈ Finset.Icc 1 M, Polynomial.C (x m) * Polynomial.X ^ m
  have hp_coeff : ∀ r, p.coeff r = if 1 ≤ r ∧ r ≤ M then x r else 0 := fun r ↦ by
    have hsum : p.coeff r =
        ∑ m ∈ Finset.Icc 1 M, (Polynomial.C (x m) * Polynomial.X ^ m).coeff r := by simp [p]
    rw [hsum]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hr : r ∈ Finset.Icc 1 M
    · rw [Finset.sum_eq_single r]
      · simp [Finset.mem_Icc.mp hr]
      · intro m _ hmr; simp [Ne.symm hmr]
      · exact fun h ↦ absurd hr h
    · rw [Finset.sum_eq_zero]
      · simp [Finset.mem_Icc.not.mp hr]
      · intro m hm; simp [show r ≠ m from fun h ↦ hr (h ▸ hm)]
  have hp0 : PowerSeries.constantCoeff (p : PowerSeries R) = 0 := by
    rw [Polynomial.constantCoeff_coe, hp_coeff 0]; simp
  rw [← Polynomial.coeff_coe, Polynomial.coe_pow,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero hp0]
  refine ordBellPoly_congr fun m hm1 _ ↦ ?_
  rw [Polynomial.coeff_coe, hp_coeff m]; simp [hm1]

/-- For $n \le M$, the $n$-th coefficient of $\left(\sum_{m=1}^{M} x_m X^m\right)^k$ equals
$\widehat{B}_{n, k}(x)$. -/
theorem coeff_pow_sum_Icc_of_le {R : Type*} [Semiring R] (x : ℕ → R)
    {M n : ℕ} (hnM : n ≤ M) (k : ℕ) :
    ((∑ m ∈ Finset.Icc 1 M, Polynomial.C (x m) * Polynomial.X ^ m) ^ k).coeff n =
      ordBellPoly n k x := by
  rw [coeff_pow_sum_Icc]; exact ordBellPoly_congr fun m _ hm ↦ by simp [le_trans hm hnM]

end Polynomial

/-! ### Commutative-semiring identities: tuple sum, homogeneity, and evaluation -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Concrete evaluation $\widehat{B}_{3, 2}(x) = 2 x_1 x_2$ over a commutative semiring. -/
theorem ordBellPoly_three_two (x : ℕ → R) : ordBellPoly 3 2 x = 2 * x 1 * x 2 := by
  rw [ordBellPoly_succ_succ, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  rw [ordBellPoly_one (by decide), ordBellPoly_one (by decide), ordBellPoly_zero_succ]; ring

/-- Tuple-sum (composition) characterization of partial ordinary Bell polynomials:
$\widehat{B}_{n, k}(x) =
\sum_{\substack{c \in \{1, \dots, n\}^k \\ \sum_i c_i = n}} \prod_{i=1}^k x_{c_i}$. -/
theorem ordBellPoly_eq_sum_tuples (n k : ℕ) (x : ℕ → R) :
    ordBellPoly n k x =
      ∑ c ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun c ↦ ∑ i, c i = n),
        ∏ i : Fin k, x (c i) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      rw [ordBellPoly_zero_zero, Finset.sum_eq_single Fin.elim0]
      · simp
      · intro c _ hc; exact absurd (Subsingleton.elim c Fin.elim0) hc
      · exact fun h ↦ absurd (Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i, by simp⟩) h
    | succ n => rw [ordBellPoly_succ_zero, Finset.sum_eq_zero]; intro c hc; simp at hc
  | succ k ih =>
    cases n with
    | zero =>
      rw [ordBellPoly_zero_succ, Finset.sum_eq_zero]; intro c hc
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
      have h0 := hc.1 0; omega
    | succ n =>
      rw [ordBellPoly_succ_succ]; simp_rw [ih, Finset.mul_sum]
      rw [← Finset.sum_sigma (s := Finset.Icc 1 (n + 1))
        (t := fun j ↦ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (n + 1 - j)).filter
          (fun c ↦ ∑ i, c i = n + 1 - j))
        (f := fun p ↦ x p.1 * ∏ i : Fin k, x (p.2 i))]
      refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          Fintype.mem_piFinset] at hp ⊢
        refine ⟨fun i ↦ ?_, ?_⟩
        · refine Fin.cases hp.1 (fun r ↦ ?_) i
          · have hr := hp.2.1 r; simp only [Fin.cons_succ]; exact ⟨hr.1, by omega⟩
        · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hp.2.2]; omega
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := by simpa using congr_fun heq 0
        have h2 : p₁.2 = p₂.2 := funext fun r ↦ by simpa using congr_fun heq r.succ
        cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
      · intro c hc
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hc
        refine ⟨⟨c 0, fun r ↦ c r.succ⟩, ?_, funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset]
        have hsum : c 0 + ∑ r : Fin k, c r.succ = n + 1 := by simpa [Fin.sum_univ_succ] using hc.2
        refine ⟨hc.1 0, ⟨fun r ↦ ⟨(hc.1 r.succ).1, ?_⟩, by omega⟩⟩
        have hle : c r.succ ≤ ∑ s : Fin k, c s.succ :=
          Finset.single_le_sum (fun s _ ↦ Nat.zero_le (c s.succ)) (Finset.mem_univ r)
        omega
      · intro p _; rw [Fin.prod_univ_succ]; simp

/-- Homogeneity in the variable sequence: $\widehat{B}_{n, k}(c x) = c^k \widehat{B}_{n, k}(x)$. -/
theorem ordBellPoly_smul (n k : ℕ) (c : R) (x : ℕ → R) :
    ordBellPoly n k (fun m ↦ c * x m) = c ^ k * ordBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih, pow_succ']; ring

/-- Weight homogeneity: $\widehat{B}_{n, k}(r^m x_m) = r^n \widehat{B}_{n, k}(x)$. -/
theorem ordBellPoly_pow_mul (n k : ℕ) (r : R) (x : ℕ → R) :
    ordBellPoly n k (fun m ↦ r ^ m * x m) = r ^ n * ordBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hpow : r ^ j * r ^ (n + 1 - j) = r ^ (n + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hj.2]
      rw [ih]; calc
        (r ^ j * x j) * (r ^ (n + 1 - j) * ordBellPoly (n + 1 - j) k x)
          = (r ^ j * r ^ (n + 1 - j)) * (x j * ordBellPoly (n + 1 - j) k x) := by ring
        _ = r ^ (n + 1) * (x j * ordBellPoly (n + 1 - j) k x) := by rw [hpow]

/-- Evaluation identity: $\left(\sum_{m=1}^{M} x_m\right)^k = \sum_{n=0}^{kM}
\widehat{B}_{n, k}(\tilde{x})$, where $\tilde{x}_m = x_m$ for $m \le M$ and $0$ for $m > M$. -/
theorem sum_Icc_pow_eq_sum_ordBellPoly (x : ℕ → R) (M k : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, x m) ^ k =
      ∑ n ∈ Finset.range (k * M + 1),
        ordBellPoly n k (fun m ↦ if m ≤ M then x m else 0) := by
  set p : Polynomial R := ∑ m ∈ Finset.Icc 1 M, Polynomial.C (x m) * Polynomial.X ^ m
  have hp_deg : p.natDegree ≤ M :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦
      le_trans (Polynomial.natDegree_C_mul_X_pow_le (x m) m) (Finset.mem_Icc.mp hm).2
  have hpk_deg : (p ^ k).natDegree < k * M + 1 :=
    Nat.lt_succ_of_le (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hp_deg))
  have heval1 : Polynomial.eval 1 p = ∑ m ∈ Finset.Icc 1 M, x m := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp
  calc (∑ m ∈ Finset.Icc 1 M, x m) ^ k
      = Polynomial.eval 1 (p ^ k) := by rw [Polynomial.eval_pow, heval1]
    _ = ∑ n ∈ Finset.range (k * M + 1), (p ^ k).coeff n * (1 : R) ^ n :=
        Polynomial.eval_eq_sum_range' hpk_deg 1
    _ = ∑ n ∈ Finset.range (k * M + 1),
          ordBellPoly n k (fun m ↦ if m ≤ M then x m else 0) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [one_pow, mul_one, Polynomial.coeff_pow_sum_Icc]

end CommSemiring

/-! ### Order properties and triangle inequality -/

section Ordered

/-- Nonnegativity of `ordBellPoly` for nonnegative sequences. -/
theorem ordBellPoly_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n k : ℕ} {x : ℕ → R} (hx : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ x m) :
    0 ≤ ordBellPoly n k x := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact mul_nonneg (hx j hj.1 hj.2) (ih fun m hm1 hm2 ↦ hx m hm1 (by omega))

/-- Monotonicity of `ordBellPoly` for dominated nonnegative sequences. -/
theorem ordBellPoly_le_of_le {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n k : ℕ} {x y : ℕ → R} (h : ∀ m, 1 ≤ m → m ≤ n → 0 ≤ x m ∧ x m ≤ y m) :
    ordBellPoly n k x ≤ ordBellPoly n k y := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; have hxj := h j hj.1 hj.2
      exact mul_le_mul hxj.2 (ih fun m hm1 hm2 ↦ h m hm1 (by omega))
        (ordBellPoly_nonneg fun m hm1 hm2 ↦ (h m hm1 (by omega)).1) (le_trans hxj.1 hxj.2)

/-- Triangle inequality for `ordBellPoly` over linearly ordered rings:
$|\widehat{B}_{n, k}(x)| \le \widehat{B}_{n, k}(|x|)$. -/
theorem abs_ordBellPoly_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (n k : ℕ) (x : ℕ → R) :
    |ordBellPoly n k x| ≤ ordBellPoly n k (fun m ↦ |x m|) := by
  induction k generalizing n with
  | zero => cases n <;> simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [ordBellPoly_succ_succ, ordBellPoly_succ_succ]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih (n + 1 - j)) (abs_nonneg (x j))

end Ordered

/-! ### Analytic exponential-composition expansion -/

section ExponentialComposition

/-- The $n$-th exponential-Bell polynomial
$Q_n(x; u) = \sum_{k=0}^{n} \frac{u^k}{k!} \widehat{B}_{n, k}(x)$ giving the coefficient of
$t^n$ in the formal expansion of $\exp\!\left(u \sum_{m \ge 1} x_m t^m\right)$. -/
noncomputable def expOrdBellPoly (n : ℕ) (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ) * ordBellPoly n k x

/-- Definitional unfolding of `expOrdBellPoly`. -/
theorem expOrdBellPoly_def (n : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    expOrdBellPoly n x u =
      ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ) * ordBellPoly n k x := rfl

/-- Zeroth exponential-Bell polynomial: $Q_0(x; u) = 1$. -/
@[simp] theorem expOrdBellPoly_zero (x : ℕ → ℝ) (u : ℝ) : expOrdBellPoly 0 x u = 1 := by
  simp [expOrdBellPoly]

/-- First exponential-Bell polynomial: $Q_1(x; u) = u x_1$. -/
@[simp] theorem expOrdBellPoly_one (x : ℕ → ℝ) (u : ℝ) : expOrdBellPoly 1 x u = u * x 1 := by
  rw [expOrdBellPoly, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Second exponential-Bell polynomial: $Q_2(x; u) = u x_2 + \frac{u^2}{2} x_1^2$. -/
theorem expOrdBellPoly_two (x : ℕ → ℝ) (u : ℝ) :
    expOrdBellPoly 2 x u = u * x 2 + u ^ 2 / 2 * x 1 ^ 2 := by
  rw [expOrdBellPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [ordBellPoly_two_one]

/-- Support congruence for `expOrdBellPoly`: $Q_n(x; u)$ depends only on $x_1, \dots, x_n$. -/
theorem expOrdBellPoly_congr {n : ℕ} {x y : ℕ → ℝ} (u : ℝ)
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    expOrdBellPoly n x u = expOrdBellPoly n y u := by
  rw [expOrdBellPoly, expOrdBellPoly]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ordBellPoly_congr h]

/-- Weight homogeneity for `expOrdBellPoly`:
$Q_n(r^m x_m; u) = r^n Q_n(x; u)$. -/
theorem expOrdBellPoly_pow_mul (n : ℕ) (x : ℕ → ℝ) (r u : ℝ) :
    expOrdBellPoly n (fun m ↦ r ^ m * x m) u = r ^ n * expOrdBellPoly n x u := by
  rw [expOrdBellPoly, expOrdBellPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ordBellPoly_pow_mul]; ring

private theorem shift_Icc_pow_sum (a b : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.Icc a b, q ^ j = q ^ a * ∑ r ∈ Finset.range (b + 1 - a), q ^ r := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
  · intro x hx y hy heq; rw [Finset.mem_Icc] at hx hy; omega
  · intro r hr; rw [Finset.mem_range] at hr
    by_cases hab : a ≤ b
    · exact ⟨r + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [← pow_add, Nat.add_sub_of_le hj.1]

private theorem sum_range_pow_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (L : ℕ) :
    ∑ r ∈ Finset.range L, q ^ r ≤ 2 := by
  have hgeom : (1 - q) * ∑ r ∈ Finset.range L, q ^ r = 1 - q ^ L := by
    have := mul_geom_sum q L; linarith
  have hnonneg : 0 ≤ ∑ r ∈ Finset.range L, q ^ r := Finset.sum_nonneg fun r _ ↦ pow_nonneg hq0 r
  have hpow : 0 ≤ q ^ L := pow_nonneg hq0 L
  nlinarith

private theorem ordBellPoly_const_one_le_two_pow (n k : ℕ) :
    ordBellPoly n k (fun _ ↦ (1 : ℝ)) ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => cases k with | zero => simp | succ k => simp only [ordBellPoly_zero_succ]; positivity
  | succ n =>
    cases k with
    | zero => simp only [ordBellPoly_succ_zero]; positivity
    | succ k =>
      rw [ordBellPoly_const_one (Nat.succ_pos n) (Nat.succ_pos k), Nat.add_one_sub_one]
      have hchoose_nat : n.choose k ≤ 2 ^ n := by
        by_cases hk : k ≤ n
        · rw [← Nat.sum_range_choose n]
          exact Finset.single_le_sum (fun m _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]; exact Nat.zero_le _
      have hchoose : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hchoose_nat
      calc (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := hchoose
        _ ≤ (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]

private theorem sum_range_div_factorial_le_one_add_pow (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ k ∈ Finset.range (N + 1), a ^ k / (k.factorial : ℝ) ≤ (1 + a) ^ N := by
  rw [show (1 + a) ^ N = (a + 1) ^ N by ring, add_pow]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hch : (1 : ℝ) ≤ (N.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpow : 0 ≤ a ^ k := pow_nonneg ha k; rw [one_pow, mul_one]
  exact le_trans (div_le_self hpow hfac) (le_mul_of_one_le_right hpow hch)

private theorem exp_taylor_sub_bound (N : ℕ) {w u δ : ℝ} (hδ0 : 0 ≤ δ)
    (hw_abs : |w| ≤ 2 * |u| * δ) (hw_le_one : |w| ≤ 1) :
    |Real.exp w - ∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ)| ≤
      2 ^ (N + 2) * |u| ^ (N + 1) * δ ^ (N + 1) := by
  have hbd := Real.exp_bound hw_le_one (Nat.succ_pos N)
  have hfac_bound :
      ((N + 1).succ : ℝ) / (((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ 2 := by
    have hpos : (0 : ℝ) < ((N + 1).factorial : ℝ) * ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : (1 : ℝ) ≤ ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (N + 1)
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; push_cast; nlinarith
  have hw_pow : |w| ^ (N + 1) ≤ (2 * |u| * δ) ^ (N + 1) :=
    pow_le_pow_left₀ (abs_nonneg w) hw_abs (N + 1)
  refine le_trans hbd (le_trans (mul_le_mul hw_pow hfac_bound (by positivity) (by positivity)) ?_)
  rw [mul_pow, mul_pow, pow_succ']; ring_nf; rfl

private theorem exp_poly_sum_sub_expOrdBellPoly (N : ℕ) (x : ℕ → ℝ) (u : ℝ) :
    ∑ k ∈ Finset.range (N + 1),
        (u * ∑ m ∈ Finset.Icc 1 N, x m) ^ k / (k.factorial : ℝ) -
      ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u =
      ∑ k ∈ Finset.range (N + 1), u ^ k / (k.factorial : ℝ) *
        ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)),
          ordBellPoly j k (fun m ↦ if m ≤ N then x m else 0) := by
  set S : ℝ := ∑ m ∈ Finset.Icc 1 N, x m
  set xT : ℕ → ℝ := fun m ↦ if m ≤ N then x m else 0
  have hxT_zero : ∀ m, N < m → xT m = 0 := fun m hm ↦ by simp [xT, Nat.not_le.mpr hm]
  have hpow_split : ∀ k ∈ Finset.range (N + 1),
      (u * S) ^ k = u ^ k * ((∑ j ∈ Finset.range (N + 1), ordBellPoly j k xT) +
        ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), ordBellPoly j k xT) := fun k _ ↦ by
    have hS_pow : S ^ k = ∑ j ∈ Finset.range (max N (k * N) + 1), ordBellPoly j k xT := by
      rw [show S = ∑ m ∈ Finset.Icc 1 N, x m from rfl, sum_Icc_pow_eq_sum_ordBellPoly]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right N (k * N)))) ?_
      intro j _ hjnot; rw [Finset.mem_range] at hjnot
      exact ordBellPoly_eq_zero_of_mul_lt hxT_zero (by omega)
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Icc (N + 1) (max N (k * N))) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
    have hunion : Finset.range (N + 1) ∪ Finset.Icc (N + 1) (max N (k * N)) =
        Finset.range (max N (k * N) + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      have := le_max_left N (k * N); omega
    rw [mul_pow, hS_pow, ← hunion, Finset.sum_union hdisj]
  have hmain : ∑ k ∈ Finset.range (N + 1), u ^ k / (k.factorial : ℝ) *
      ∑ j ∈ Finset.range (N + 1), ordBellPoly j k xT =
      ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have hcongr : ∀ k, ordBellPoly j k xT = ordBellPoly j k x := fun k ↦
      ordBellPoly_congr fun m _ hm ↦ by simp [xT, show m ≤ N by omega]
    simp_rw [hcongr]; rw [expOrdBellPoly]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hknot ↦ ?_
    rw [Finset.mem_range] at hk hknot; rw [ordBellPoly_eq_zero_of_lt (by omega), mul_zero]
  calc ∑ k ∈ Finset.range (N + 1), (u * S) ^ k / (k.factorial : ℝ) -
        ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u
      = (∑ k ∈ Finset.range (N + 1), u ^ k / (k.factorial : ℝ) *
          ((∑ j ∈ Finset.range (N + 1), ordBellPoly j k xT) +
            ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), ordBellPoly j k xT)) -
        ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u := by
        congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hpow_split k hk]; ring
    _ = ∑ k ∈ Finset.range (N + 1), u ^ k / (k.factorial : ℝ) *
          ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), ordBellPoly j k xT := by
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, hmain, add_sub_cancel_left]

private theorem abs_bell_tail_le (N k : ℕ) (x : ℕ → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hx : ∀ m ∈ Finset.Icc 1 N, |x m| ≤ δ ^ m) :
    |∑ j ∈ Finset.Icc (N + 1) (max N (k * N)),
        ordBellPoly j k (fun m ↦ if m ≤ N then x m else 0)| ≤
      2 ^ (N + 2) * δ ^ (N + 1) := by
  set xT : ℕ → ℝ := fun m ↦ if m ≤ N then x m else 0
  have hbell_bound : ∀ j, |ordBellPoly j k xT| ≤ (2 * δ) ^ j := fun j ↦ by
    have hxT_le : ∀ m, 1 ≤ m → m ≤ j → 0 ≤ |xT m| ∧ |xT m| ≤ δ ^ m := fun m hm1 _ ↦ by
      refine ⟨abs_nonneg _, ?_⟩
      by_cases hmN : m ≤ N
      · simpa [xT, hmN] using hx m (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
      · simpa [xT, hmN] using pow_nonneg hδ0 m
    calc |ordBellPoly j k xT| ≤ ordBellPoly j k (fun m ↦ |xT m|) := abs_ordBellPoly_le j k xT
      _ ≤ ordBellPoly j k (fun m ↦ δ ^ m * (1 : ℝ)) :=
          ordBellPoly_le_of_le fun m hm1 hmj ↦ by simpa [mul_one] using hxT_le m hm1 hmj
      _ = δ ^ j * ordBellPoly j k (fun _ ↦ (1 : ℝ)) := ordBellPoly_pow_mul j k δ (fun _ ↦ 1)
      _ ≤ δ ^ j * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (ordBellPoly_const_one_le_two_pow j k) (pow_nonneg hδ0 j)
      _ = (2 * δ) ^ j := by rw [mul_pow, mul_comm]
  have h1 : |∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), ordBellPoly j k xT| ≤
      ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), (2 * δ) ^ j :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ hbell_bound j)
  rw [shift_Icc_pow_sum] at h1
  have h3 : ∑ r ∈ Finset.range (max N (k * N) + 1 - (N + 1)), (2 * δ) ^ r ≤ 2 :=
    sum_range_pow_le_two (by linarith) (by linarith) _
  calc |∑ j ∈ Finset.Icc (N + 1) (max N (k * N)), ordBellPoly j k xT|
      ≤ (2 * δ) ^ (N + 1) * 2 :=
        le_trans h1 (mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) (N + 1)))
    _ = 2 ^ (N + 2) * δ ^ (N + 1) := by rw [mul_pow, pow_succ]; ring

/-- Quantitative uniform remainder bound for the exponential-composition expansion:
for $0 \le \delta \le 1 / 4$, $|u| \delta \le 1 / 4$, and $|x_m| \le \delta^m$ ($1 \le m \le N$),
$$\left|\exp\!\left(u \sum_{m=1}^{N} x_m\right) - \sum_{j=0}^{N} Q_j(x; u)\right|
  \le 2^{N + 3} (1 + |u|)^{N + 1} \delta^{N + 1}.$$ -/
theorem abs_exp_mul_sum_sub_sum_expOrdBellPoly_le (N : ℕ) (x : ℕ → ℝ) {u δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (huδ : |u| * δ ≤ 1 / 4)
    (hx : ∀ m ∈ Finset.Icc 1 N, |x m| ≤ δ ^ m) :
    |Real.exp (u * ∑ m ∈ Finset.Icc 1 N, x m) -
        ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u| ≤
      2 ^ (N + 3) * (1 + |u|) ^ (N + 1) * δ ^ (N + 1) := by
  set w : ℝ := u * ∑ m ∈ Finset.Icc 1 N, x m
  have hw_abs : |w| ≤ 2 * |u| * δ := by
    have hS1 : |∑ m ∈ Finset.Icc 1 N, x m| ≤ ∑ m ∈ Finset.Icc 1 N, δ ^ m :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hx)
    rw [shift_Icc_pow_sum, pow_one] at hS1
    have hS2 : ∑ r ∈ Finset.range (N + 1 - 1), δ ^ r ≤ 2 :=
      sum_range_pow_le_two hδ0 (by linarith) _
    have hS : |∑ m ∈ Finset.Icc 1 N, x m| ≤ 2 * δ := le_trans hS1 (by nlinarith)
    rw [show w = u * ∑ m ∈ Finset.Icc 1 N, x m from rfl, abs_mul]; nlinarith [abs_nonneg u]
  have hTexp := exp_taylor_sub_bound N hδ0 hw_abs (by linarith)
  have hTbell : |∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ) -
      ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u| ≤
      2 ^ (N + 2) * (1 + |u|) ^ N * δ ^ (N + 1) := by
    rw [show w = u * ∑ m ∈ Finset.Icc 1 N, x m from rfl, exp_poly_sum_sub_expOrdBellPoly]
    calc |∑ k ∈ Finset.range (N + 1), u ^ k / (k.factorial : ℝ) *
            ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)),
              ordBellPoly j k (fun m ↦ if m ≤ N then x m else 0)|
        ≤ ∑ k ∈ Finset.range (N + 1), |u ^ k / (k.factorial : ℝ) *
            ∑ j ∈ Finset.Icc (N + 1) (max N (k * N)),
              ordBellPoly j k (fun m ↦ if m ≤ N then x m else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            |u| ^ k / (k.factorial : ℝ) * (2 ^ (N + 2) * δ ^ (N + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_div, abs_pow,
            abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_bell_tail_le N k x hδ0 hδ hx) (by positivity)
      _ = (∑ k ∈ Finset.range (N + 1), |u| ^ k / (k.factorial : ℝ)) *
            (2 ^ (N + 2) * δ ^ (N + 1)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + |u|) ^ N * (2 ^ (N + 2) * δ ^ (N + 1)) :=
          mul_le_mul_of_nonneg_right
            (sum_range_div_factorial_le_one_add_pow N (abs_nonneg u)) (by positivity)
      _ = 2 ^ (N + 2) * (1 + |u|) ^ N * δ ^ (N + 1) := by ring
  have htri : |Real.exp w - ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u| ≤
      |Real.exp w - ∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ)| +
      |∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ) -
        ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u| := by
    have hsub : Real.exp w - ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u =
        (Real.exp w - ∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ)) +
        (∑ k ∈ Finset.range (N + 1), w ^ k / (k.factorial : ℝ) -
          ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u) := by ring
    rw [hsub]; exact abs_add_le _ _
  have hu1 : |u| ^ (N + 1) ≤ (1 + |u|) ^ (N + 1) :=
    pow_le_pow_left₀ (abs_nonneg u) (by linarith) (N + 1)
  have hu2 : (1 + |u|) ^ N ≤ (1 + |u|) ^ (N + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith [abs_nonneg u]) N)
      (by linarith [abs_nonneg u])
  calc |Real.exp w - ∑ j ∈ Finset.range (N + 1), expOrdBellPoly j x u|
      ≤ 2 ^ (N + 2) * |u| ^ (N + 1) * δ ^ (N + 1) +
        2 ^ (N + 2) * (1 + |u|) ^ N * δ ^ (N + 1) := le_trans htri (add_le_add hTexp hTbell)
    _ ≤ 2 ^ (N + 2) * (1 + |u|) ^ (N + 1) * δ ^ (N + 1) +
        2 ^ (N + 2) * (1 + |u|) ^ (N + 1) * δ ^ (N + 1) := by gcongr
    _ = 2 ^ (N + 3) * (1 + |u|) ^ (N + 1) * δ ^ (N + 1) := by
        rw [show N + 3 = (N + 2) + 1 by omega, pow_succ]; ring

/-- Non-vacuity witness on $\mathbb{R}$: the geometric sequence $x_m = (1/8)^m$ with $N = 2$,
$u = 1$, and $\delta = 1/8$ satisfies all hypotheses of
`abs_exp_mul_sum_sub_sum_expOrdBellPoly_le` with nontrivial Bell polynomial evaluations. -/
theorem exists_expOrdBellPoly_witness :
    ∃ (x : ℕ → ℝ) (u δ : ℝ),
      0 ≤ δ ∧ δ ≤ 1 / 4 ∧ |u| * δ ≤ 1 / 4 ∧
      (∀ m ∈ Finset.Icc 1 2, |x m| ≤ δ ^ m) ∧
      expOrdBellPoly 2 x u = 3 / 128 := by
  refine ⟨fun m ↦ (1 / 8 : ℝ) ^ m, 1, 1 / 8, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro m _; rw [abs_of_nonneg (by positivity)]
  · rw [expOrdBellPoly_two]; norm_num

end ExponentialComposition

