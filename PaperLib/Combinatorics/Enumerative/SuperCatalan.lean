module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Super Catalan Numbers and Scaled Binomial Identities

This module develops the arithmetic, recurrence theory, binomial absorption identities,
polynomial generating coefficient formula, and Euler Gamma evaluation for the super Catalan
numbers
$$S(m, n) = \frac{(2m)!\,(2n)!}{m!\,n!\,(m + n)!}$$
and their scaled (circular) counterparts $\Omega(m, n) = S(m, n) / 4^{m + n} \in \mathbb{Q}$.

## Main declarations

- `PaperLib.Nat.superCatalan`, `PaperLib.Nat.superCatalan_def`,
  `PaperLib.Nat.factorial_mul_dvd_two_mul_factorial_mul`,
  `PaperLib.Nat.superCatalan_mul_factorial`, `PaperLib.Nat.cast_superCatalan`: definition, exact
  factorial divisibility in `ℕ`, and cast formula in any characteristic-zero field.
- `PaperLib.Nat.superCatalan_pos`, `PaperLib.Nat.superCatalan_ne_zero`,
  `PaperLib.Nat.superCatalan_comm`, `PaperLib.Nat.superCatalan_zero_left`,
  `PaperLib.Nat.superCatalan_zero_right`, `PaperLib.Nat.superCatalan_zero_zero`,
  `PaperLib.Nat.superCatalan_one_left`, `PaperLib.Nat.superCatalan_one_right`: positivity,
  symmetry, boundary central-binomial values, and Catalan specializations
  `S(1, n) = 2 * catalan n`.
- `PaperLib.Nat.mul_superCatalan_succ_left`, `PaperLib.Nat.mul_superCatalan_succ_right`,
  `PaperLib.Nat.superCatalan_succ_left_add_succ_right`,
  `PaperLib.Nat.even_superCatalan_of_ne_zero`, `PaperLib.Nat.not_even_superCatalan_zero_zero`:
  first-order step ratios, additive recurrence `S(m + 1, n) + S(m, n + 1) = 4 * S(m, n)`, and
  parity characterization.
- `PaperLib.Nat.choose_two_mul_superCatalan_sub`, `PaperLib.Nat.choose_odd_mul_superCatalan_eq`:
  binomial absorption and odd-step cancellation identities.
- `PaperLib.Nat.coeff_neg_one_pow_mul_add_one_pow_sub_one_pow`: generating polynomial coefficient
  identity in `ℤ[X]`.
- `PaperLib.Nat.circularSuperCatalan`, `PaperLib.Nat.circularSuperCatalan_def`,
  `PaperLib.Nat.circularSuperCatalan_zero_zero`, `PaperLib.Nat.circularSuperCatalan_comm`,
  `PaperLib.Nat.circularSuperCatalan_pos`, `PaperLib.Nat.circularSuperCatalan_ne_zero`,
  `PaperLib.Nat.circularSuperCatalan_succ_left_add_succ_right`,
  `PaperLib.Nat.mul_circularSuperCatalan_succ_left`,
  `PaperLib.Nat.sum_neg_one_pow_choose_mul_circularSuperCatalan_zero`,
  `PaperLib.Nat.choose_two_mul_circularSuperCatalan_sub`,
  `PaperLib.Nat.choose_odd_mul_circularSuperCatalan_eq`,
  `PaperLib.Nat.two_mul_gamma_add_half_div_gamma`: scaled super Catalan numbers `Ω(m, n)`,
  Pascal-like recurrence, alternating marginal expansion, scaled absorption laws, and Euler Gamma
  evaluation.
- `PaperLib.Nat.superCatalan_two_two`, `PaperLib.Nat.superCatalan_three_three`: small-value
  evaluations.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Super Catalan numbers: definition and exact integrality -/

/-- The super Catalan number `S(m, n) = (2 * m)! * (2 * n)! / (m ! * n ! * (m + n)!)`. -/
@[expose] def superCatalan (m n : ℕ) : ℕ :=
  ((2 * m).factorial * (2 * n).factorial) / (m.factorial * n.factorial * (m + n).factorial)

/-- Definitional unfolding lemma for `PaperLib.Nat.superCatalan`. -/
theorem superCatalan_def (m n : ℕ) :
    superCatalan m n =
      ((2 * m).factorial * (2 * n).factorial) /
        (m.factorial * n.factorial * (m + n).factorial) :=
  rfl

private def superCatalanRat (m n : ℕ) : ℚ :=
  ((2 * m).factorial * (2 * n).factorial : ℚ) /
    (m.factorial * n.factorial * (m + n).factorial)

private def superCatalanInt : ℕ → ℕ → ℤ
  | 0, n => (n.centralBinom : ℤ)
  | m + 1, n => 4 * superCatalanInt m n - superCatalanInt m (n + 1)

private lemma superCatalanRat_zero_left (n : ℕ) :
    superCatalanRat 0 n = (n.centralBinom : ℚ) := by
  have hcb : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose, show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
  have hcbq : (n.centralBinom : ℚ) * (n.factorial : ℚ) * (n.factorial : ℚ) =
      ((2 * n).factorial : ℚ) := by
    exact_mod_cast hcb
  have hden : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [superCatalanRat]
  simp only [mul_zero, factorial_zero, Nat.cast_one, one_mul, zero_add]
  field_simp [hden]
  linarith

private lemma superCatalanRat_succ_left_add_succ_right (m n : ℕ) :
    superCatalanRat (m + 1) n + superCatalanRat m (n + 1) = 4 * superCatalanRat m n := by
  have hfac_m : ((2 * (m + 1)).factorial : ℚ) =
      (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((2 * m).factorial : ℚ) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, factorial_succ, factorial_succ]
    push_cast
    ring
  have hfac_n : ((2 * (n + 1)).factorial : ℚ) =
      (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, factorial_succ, factorial_succ]
    push_cast
    ring
  have hfac_m1 : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
    rw [factorial_succ]; push_cast; ring
  have hfac_n1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [factorial_succ]; push_cast; ring
  have hfac_mn1 : (((m + 1 + n).factorial : ℕ) : ℚ) =
      ((m : ℚ) + (n : ℚ) + 1) * ((m + n).factorial : ℚ) := by
    rw [show m + 1 + n = (m + n) + 1 by omega, factorial_succ]; push_cast; ring
  have hfac_mn2 : (((m + (n + 1)).factorial : ℕ) : ℚ) =
      ((m : ℚ) + (n : ℚ) + 1) * ((m + n).factorial : ℚ) := by
    rw [show m + (n + 1) = (m + n) + 1 by omega, factorial_succ]; push_cast; ring
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmn_ne : ((m + n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  have hm1_pos : (m : ℚ) + 1 ≠ 0 := by positivity
  have hn1_pos : (n : ℚ) + 1 ≠ 0 := by positivity
  have hmn1_pos : (m : ℚ) + (n : ℚ) + 1 ≠ 0 := by positivity
  simp only [superCatalanRat]
  rw [hfac_m, hfac_n, hfac_m1, hfac_n1, hfac_mn1, hfac_mn2]
  field_simp [hm_ne, hn_ne, hmn_ne, hm1_pos, hn1_pos, hmn1_pos]
  ring

private lemma superCatalanRat_eq_int (m : ℕ) :
    ∀ n : ℕ, superCatalanRat m n = (superCatalanInt m n : ℚ) := by
  induction m with
  | zero =>
    intro n
    simpa [superCatalanInt] using superCatalanRat_zero_left n
  | succ m ih =>
    intro n
    have hadd := superCatalanRat_succ_left_add_succ_right m n
    rw [superCatalanInt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← ih n, ← ih (n + 1)]
    linarith

/-- The denominator `m ! * n ! * (m + n)!` divides `(2 * m)! * (2 * n)!` in `ℕ`. -/
theorem factorial_mul_dvd_two_mul_factorial_mul (m n : ℕ) :
    m.factorial * n.factorial * (m + n).factorial ∣ (2 * m).factorial * (2 * n).factorial := by
  have hq := superCatalanRat_eq_int m n
  have hden_pos : 0 < m.factorial * n.factorial * (m + n).factorial := by positivity
  have hden_ne : ((m.factorial * n.factorial * (m + n).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hden_pos.ne'
  have hq_mul : ((2 * m).factorial * (2 * n).factorial : ℚ) =
      (superCatalanInt m n : ℚ) * ((m.factorial * n.factorial * (m + n).factorial : ℕ) : ℚ) := by
    have hr : superCatalanRat m n = ((2 * m).factorial * (2 * n).factorial : ℚ) /
        ((m.factorial * n.factorial * (m + n).factorial : ℕ) : ℚ) := by
      simp [superCatalanRat]
    rw [hr] at hq
    exact (div_eq_iff hden_ne).mp hq
  have hz : (((2 * m).factorial * (2 * n).factorial : ℕ) : ℤ) =
      superCatalanInt m n * ((m.factorial * n.factorial * (m + n).factorial : ℕ) : ℤ) := by
    exact_mod_cast hq_mul
  exact Int.natCast_dvd_natCast.mp ⟨superCatalanInt m n, by linarith⟩

/-- Multiplying `superCatalan m n` by `m ! * n ! * (m + n)!` recovers `(2 * m)! * (2 * n)!`. -/
theorem superCatalan_mul_factorial (m n : ℕ) :
    superCatalan m n * (m.factorial * n.factorial * (m + n).factorial) =
      (2 * m).factorial * (2 * n).factorial := by
  rw [superCatalan_def]
  exact Nat.div_mul_cancel (factorial_mul_dvd_two_mul_factorial_mul m n)

/-- In any field `K` of characteristic zero, `(superCatalan m n : K)` equals the factorial ratio
`((2 * m)! * (2 * n)! : K) / (m ! * n ! * (m + n)!)`. -/
theorem cast_superCatalan {K : Type*} [Field K] [CharZero K] (m n : ℕ) :
    (superCatalan m n : K) =
      ((2 * m).factorial * (2 * n).factorial : K) /
        (m.factorial * n.factorial * (m + n).factorial) := by
  have hmul : (superCatalan m n : K) *
      ((m.factorial * n.factorial * (m + n).factorial : ℕ) : K) =
      ((2 * m).factorial * (2 * n).factorial : K) := by
    exact_mod_cast superCatalan_mul_factorial m n
  have hden : ((m.factorial * n.factorial * (m + n).factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  push_cast at hmul hden
  exact eq_div_of_mul_eq hden hmul

/-! ### Core identities, recurrences, specializations, and parity -/

/-- Every super Catalan number is strictly positive. -/
theorem superCatalan_pos (m n : ℕ) : 0 < superCatalan m n := by
  by_contra h
  have h0 : superCatalan m n = 0 := Nat.eq_zero_of_not_pos h
  have hmul := superCatalan_mul_factorial m n
  rw [h0, zero_mul] at hmul
  have hpos : 0 < (2 * m).factorial * (2 * n).factorial := by positivity
  omega

/-- Every super Catalan number is nonzero. -/
theorem superCatalan_ne_zero (m n : ℕ) : superCatalan m n ≠ 0 :=
  (superCatalan_pos m n).ne'

/-- Symmetry of super Catalan numbers: `S(m, n) = S(n, m)`. -/
theorem superCatalan_comm (m n : ℕ) : superCatalan m n = superCatalan n m := by
  simp only [superCatalan_def]
  rw [mul_comm (2 * m).factorial, mul_comm m.factorial, add_comm m n]

/-- Left boundary specialization `S(0, n) = Nat.centralBinom n`. -/
@[simp, grind =]
theorem superCatalan_zero_left (n : ℕ) : superCatalan 0 n = n.centralBinom := by
  have hmul := superCatalan_mul_factorial 0 n
  simp only [mul_zero, factorial_zero, one_mul, zero_add] at hmul
  have hcb : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rw [show 2 * n - n = n by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose]
    linarith
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hcb.symm)

/-- Right boundary specialization `S(m, 0) = Nat.centralBinom m`. -/
@[simp, grind =]
theorem superCatalan_zero_right (m : ℕ) : superCatalan m 0 = m.centralBinom := by
  rw [superCatalan_comm, superCatalan_zero_left]

/-- Base normalization `S(0, 0) = 1`. -/
@[simp high, grind =]
theorem superCatalan_zero_zero : superCatalan 0 0 = 1 := by
  simp

/-- Catalan specialization `S(1, n) = 2 * catalan n`. -/
theorem superCatalan_one_left (n : ℕ) : superCatalan 1 n = 2 * catalan n := by
  have hmul := superCatalan_mul_factorial 1 n
  have hcb : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rw [show 2 * n - n = n by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose]
    linarith
  have hcat : (n + 1) * catalan n = n.centralBinom := succ_mul_catalan_eq_centralBinom n
  have hrhs : (2 * catalan n) * ((1 : ℕ).factorial * n.factorial * (1 + n).factorial) =
      (2 * 1).factorial * (2 * n).factorial := by
    rw [show 1 + n = n + 1 by omega, factorial_succ n, factorial_one, factorial_two]
    calc
      2 * catalan n * (1 * n.factorial * ((n + 1) * n.factorial))
          = 2 * ((n + 1) * catalan n) * (n.factorial * n.factorial) := by ring
      _ = 2 * n.centralBinom * (n.factorial * n.factorial) := by rw [hcat]
      _ = 2 * (n.centralBinom * (n.factorial * n.factorial)) := by ring
      _ = 2 * (2 * n).factorial := by rw [hcb]
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hrhs.symm)

/-- Catalan specialization `S(m, 1) = 2 * catalan m`. -/
theorem superCatalan_one_right (m : ℕ) : superCatalan m 1 = 2 * catalan m := by
  rw [superCatalan_comm, superCatalan_one_left]

/-- First-order left step ratio `(m + n + 1) * S(m + 1, n) = 2 * (2 * m + 1) * S(m, n)`. -/
theorem mul_superCatalan_succ_left (m n : ℕ) :
    (m + n + 1) * superCatalan (m + 1) n = 2 * (2 * m + 1) * superCatalan m n := by
  have h1 := superCatalan_mul_factorial (m + 1) n
  have h0 := superCatalan_mul_factorial m n
  have hden : 0 < (m + 1).factorial * n.factorial * (m + n).factorial := by positivity
  have hlhs : ((m + n + 1) * superCatalan (m + 1) n) *
      ((m + 1).factorial * n.factorial * (m + n).factorial) =
      (2 * (m + 1)).factorial * (2 * n).factorial := by
    rw [show (m + n + 1) * superCatalan (m + 1) n *
        ((m + 1).factorial * n.factorial * (m + n).factorial) =
        superCatalan (m + 1) n *
          ((m + 1).factorial * n.factorial * ((m + n + 1) * (m + n).factorial)) by ring,
      ← factorial_succ (m + n), show m + n + 1 = (m + 1) + n by omega]
    exact h1
  have hrhs : (2 * (2 * m + 1) * superCatalan m n) *
      ((m + 1).factorial * n.factorial * (m + n).factorial) =
      (2 * (m + 1)).factorial * (2 * n).factorial := by
    rw [factorial_succ m, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      factorial_succ (2 * m + 1), factorial_succ (2 * m)]
    calc
      2 * (2 * m + 1) * superCatalan m n *
          ((m + 1) * m.factorial * n.factorial * (m + n).factorial)
          = (2 * m + 1 + 1) * (2 * m + 1) *
              (superCatalan m n * (m.factorial * n.factorial * (m + n).factorial)) := by ring
      _ = (2 * m + 1 + 1) * (2 * m + 1) * ((2 * m).factorial * (2 * n).factorial) := by rw [h0]
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) * (2 * n).factorial := by ring
  exact Nat.eq_of_mul_eq_mul_right hden (hlhs.trans hrhs.symm)

/-- First-order right step ratio `(m + n + 1) * S(m, n + 1) = 2 * (2 * n + 1) * S(m, n)`. -/
theorem mul_superCatalan_succ_right (m n : ℕ) :
    (m + n + 1) * superCatalan m (n + 1) = 2 * (2 * n + 1) * superCatalan m n := by
  simpa [add_comm m n, superCatalan_comm] using mul_superCatalan_succ_left n m

/-- Additive recurrence `S(m + 1, n) + S(m, n + 1) = 4 * S(m, n)`. -/
theorem superCatalan_succ_left_add_succ_right (m n : ℕ) :
    superCatalan (m + 1) n + superCatalan m (n + 1) = 4 * superCatalan m n := by
  have hmul : (m + n + 1) * (superCatalan (m + 1) n + superCatalan m (n + 1)) =
      (m + n + 1) * (4 * superCatalan m n) := by
    rw [mul_add, mul_superCatalan_succ_left, mul_superCatalan_succ_right]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (m + n)) hmul

private lemma even_superCatalan_iff_zero_add (m : ℕ) :
    ∀ n : ℕ, Even (superCatalan m n) ↔ Even (superCatalan 0 (m + n)) := by
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    have hadd := superCatalan_succ_left_add_succ_right m n
    have hev : Even (superCatalan (m + 1) n + superCatalan m (n + 1)) := by
      rw [hadd, show 4 * superCatalan m n = 2 * (2 * superCatalan m n) by ring]
      exact even_two_mul _
    rw [Nat.even_add] at hev
    rw [hev, ih (n + 1), show m + (n + 1) = m + 1 + n by omega]

/-- Every super Catalan number `S(m, n)` with `(m, n) ≠ (0, 0)` is even. -/
theorem even_superCatalan_of_ne_zero {m n : ℕ} (h : m ≠ 0 ∨ n ≠ 0) :
    Even (superCatalan m n) := by
  rw [even_superCatalan_iff_zero_add, superCatalan_zero_left]
  have hpos : 0 < m + n := by omega
  exact even_iff_two_dvd.mpr (two_dvd_centralBinom_of_one_le hpos)

/-- The base super Catalan number `S(0, 0) = 1` is odd. -/
theorem not_even_superCatalan_zero_zero : ¬ Even (superCatalan 0 0) := by
  simp

/-! ### Binomial absorption and odd-step cancellation -/

/-- Even-step binomial absorption identity
`(2 * m).choose (2 * s) * S(s, m - s) = S(m, 0) * m.choose s` for `s ≤ m`. -/
theorem choose_two_mul_superCatalan_sub {m s : ℕ} (hs : s ≤ m) :
    (2 * m).choose (2 * s) * superCatalan s (m - s) = superCatalan m 0 * m.choose s := by
  have h2s : 2 * s ≤ 2 * m := by omega
  have hsub2 : 2 * m - 2 * s = 2 * (m - s) := by omega
  have hadd : s + (m - s) = m := Nat.add_sub_cancel' hs
  have hbinom2 := Nat.choose_mul_factorial_mul_factorial h2s
  rw [hsub2] at hbinom2
  have hbinom1 := Nat.choose_mul_factorial_mul_factorial hs
  have hsc_sub := superCatalan_mul_factorial s (m - s)
  rw [hadd] at hsc_sub
  have hsc_m0 := superCatalan_mul_factorial m 0
  simp only [mul_zero, factorial_zero, mul_one, add_zero] at hsc_m0
  have hden : 0 < s.factorial * (m - s).factorial * m.factorial *
      ((2 * s).factorial * (2 * (m - s)).factorial) := by positivity
  have hlhs : ((2 * m).choose (2 * s) * superCatalan s (m - s)) *
      (s.factorial * (m - s).factorial * m.factorial *
        ((2 * s).factorial * (2 * (m - s)).factorial)) =
      (2 * m).factorial * ((2 * s).factorial * (2 * (m - s)).factorial) := by
    calc
      ((2 * m).choose (2 * s) * superCatalan s (m - s)) *
          (s.factorial * (m - s).factorial * m.factorial *
            ((2 * s).factorial * (2 * (m - s)).factorial))
          = ((2 * m).choose (2 * s) * (2 * s).factorial * (2 * (m - s)).factorial) *
              (superCatalan s (m - s) * (s.factorial * (m - s).factorial * m.factorial)) := by
            ring
      _ = (2 * m).factorial * ((2 * s).factorial * (2 * (m - s)).factorial) := by
            rw [hbinom2, hsc_sub]
  have hrhs : (superCatalan m 0 * m.choose s) *
      (s.factorial * (m - s).factorial * m.factorial *
        ((2 * s).factorial * (2 * (m - s)).factorial)) =
      (2 * m).factorial * ((2 * s).factorial * (2 * (m - s)).factorial) := by
    calc
      (superCatalan m 0 * m.choose s) *
          (s.factorial * (m - s).factorial * m.factorial *
            ((2 * s).factorial * (2 * (m - s)).factorial))
          = (superCatalan m 0 * (m.factorial * (m.choose s * s.factorial * (m - s).factorial))) *
              ((2 * s).factorial * (2 * (m - s)).factorial) := by
            ring
      _ = (superCatalan m 0 * (m.factorial * m.factorial)) *
              ((2 * s).factorial * (2 * (m - s)).factorial) := by
            rw [hbinom1]
      _ = (2 * m).factorial * ((2 * s).factorial * (2 * (m - s)).factorial) := by
            rw [hsc_m0]
  exact Nat.eq_of_mul_eq_mul_right hden (hlhs.trans hrhs.symm)

/-- Odd-step binomial cancellation identity
`(2 * m + 1).choose (2 * j + 1) * S(j + 1, m - j) = (2 * m + 1).choose (2 * j) * S(j, m + 1 - j)`
for `j ≤ m`. -/
theorem choose_odd_mul_superCatalan_eq {m j : ℕ} (hj : j ≤ m) :
    (2 * m + 1).choose (2 * j + 1) * superCatalan (j + 1) (m - j) =
      (2 * m + 1).choose (2 * j) * superCatalan j (m + 1 - j) := by
  have h2j1 : 2 * j + 1 ≤ 2 * m + 1 := by omega
  have h2j0 : 2 * j ≤ 2 * m + 1 := by omega
  have hsub1 : (2 * m + 1) - (2 * j + 1) = 2 * (m - j) := by omega
  have hsub0 : (2 * m + 1) - 2 * j = 2 * (m - j) + 1 := by omega
  have hadd1 : (j + 1) + (m - j) = m + 1 := by omega
  have hadd0 : j + (m + 1 - j) = m + 1 := by omega
  have hsub_m : m + 1 - j = (m - j) + 1 := by omega
  have hbin1 := Nat.choose_mul_factorial_mul_factorial h2j1
  rw [hsub1] at hbin1
  have hbin0 := Nat.choose_mul_factorial_mul_factorial h2j0
  rw [hsub0] at hbin0
  have hsc1 := superCatalan_mul_factorial (j + 1) (m - j)
  rw [hadd1] at hsc1
  have hsc0 := superCatalan_mul_factorial j (m + 1 - j)
  rw [hadd0] at hsc0
  let A : ℕ := (2 * j + 1).factorial * (2 * (m - j)).factorial *
      ((j + 1).factorial * (m - j).factorial * (m + 1).factorial)
  let B : ℕ := (2 * j).factorial * (2 * (m - j) + 1).factorial *
      (j.factorial * (m + 1 - j).factorial * (m + 1).factorial)
  have hAB : 0 < A * B := by positivity
  have hfac_j2 : (2 * (j + 1)).factorial = 2 * (j + 1) * (2 * j + 1).factorial := by
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, factorial_succ]
  have hfac_m2 : (2 * (m + 1 - j)).factorial =
      2 * (m - j + 1) * (2 * (m - j) + 1).factorial := by
    rw [hsub_m, show 2 * ((m - j) + 1) = (2 * (m - j) + 1) + 1 by omega, factorial_succ]
  have hfac_j1 : (j + 1).factorial = (j + 1) * j.factorial := factorial_succ j
  have hfac_m1 : (m + 1 - j).factorial = (m - j + 1) * (m - j).factorial := by
    rw [hsub_m, factorial_succ]
  have hlhs : ((2 * m + 1).choose (2 * j + 1) * superCatalan (j + 1) (m - j)) * (A * B) =
      2 * (2 * m + 1).factorial * (j + 1) * (m - j + 1) *
        ((2 * j + 1).factorial * (2 * (m - j)).factorial *
          (2 * j).factorial * (2 * (m - j) + 1).factorial *
          j.factorial * (m - j).factorial * (m + 1).factorial) := by
    have hlhsA : ((2 * m + 1).choose (2 * j + 1) * superCatalan (j + 1) (m - j)) * A =
        (2 * m + 1).factorial * ((2 * (j + 1)).factorial * (2 * (m - j)).factorial) := by
      calc
        ((2 * m + 1).choose (2 * j + 1) * superCatalan (j + 1) (m - j)) * A
            = ((2 * m + 1).choose (2 * j + 1) * (2 * j + 1).factorial *
                  (2 * (m - j)).factorial) *
                (superCatalan (j + 1) (m - j) *
                  ((j + 1).factorial * (m - j).factorial * (m + 1).factorial)) := by
              dsimp [A]; ring
        _ = (2 * m + 1).factorial * ((2 * (j + 1)).factorial * (2 * (m - j)).factorial) := by
              rw [hbin1, hsc1]
    rw [← mul_assoc, hlhsA]
    dsimp [B]
    rw [hfac_j2, hfac_m1]
    ring
  have hrhs : ((2 * m + 1).choose (2 * j) * superCatalan j (m + 1 - j)) * (A * B) =
      2 * (2 * m + 1).factorial * (j + 1) * (m - j + 1) *
        ((2 * j + 1).factorial * (2 * (m - j)).factorial *
          (2 * j).factorial * (2 * (m - j) + 1).factorial *
          j.factorial * (m - j).factorial * (m + 1).factorial) := by
    have hrhsB : ((2 * m + 1).choose (2 * j) * superCatalan j (m + 1 - j)) * B =
        (2 * m + 1).factorial * ((2 * j).factorial * (2 * (m + 1 - j)).factorial) := by
      calc
        ((2 * m + 1).choose (2 * j) * superCatalan j (m + 1 - j)) * B
            = ((2 * m + 1).choose (2 * j) * (2 * j).factorial *
                  (2 * (m - j) + 1).factorial) *
                (superCatalan j (m + 1 - j) *
                  (j.factorial * (m + 1 - j).factorial * (m + 1).factorial)) := by
              dsimp [B]; ring
        _ = (2 * m + 1).factorial * ((2 * j).factorial * (2 * (m + 1 - j)).factorial) := by
              rw [hbin0, hsc0]
    rw [mul_comm A B, ← mul_assoc, hrhsB]
    dsimp [A]
    rw [hfac_m2, hfac_j1]
    ring
  exact Nat.eq_of_mul_eq_mul_right hAB (hlhs.trans hrhs.symm)

/-! ### Generating polynomial coefficient identity -/

private noncomputable def superCatalanPoly (m n : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ n * (Polynomial.X + 1) ^ (2 * m) * (Polynomial.X - 1) ^ (2 * n)

private lemma superCatalanPoly_succ_left_add_succ_right (m n : ℕ) :
    superCatalanPoly (m + 1) n + superCatalanPoly m (n + 1) =
      Polynomial.C 4 * (Polynomial.X * superCatalanPoly m n) := by
  simp only [superCatalanPoly, mul_add, mul_one, pow_add, pow_one]
  rw [show (Polynomial.C (4 : ℤ)) = 4 by simp]
  ring

private lemma coeff_superCatalanPoly_zero_left (n : ℕ) :
    (superCatalanPoly 0 n).coeff n = (superCatalan 0 n : ℤ) := by
  have hsub : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1 : ℤ) := by
    rw [sub_eq_add_neg, Polynomial.C_neg, Polynomial.C_1]
  have hneg : ((-1 : Polynomial ℤ) ^ n) = Polynomial.C ((-1 : ℤ) ^ n) := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
  rw [superCatalanPoly, mul_zero, pow_zero, mul_one, hsub, hneg, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow, show 2 * n - n = n by omega, ← mul_assoc, ← mul_pow]
  simp [Nat.centralBinom_eq_two_mul_choose]

/-- Generating polynomial coefficient identity over `ℤ`:
`[X ^ (m + n)] ((-1) ^ n * (X + 1) ^ (2 * m) * (X - 1) ^ (2 * n)) = S(m, n)`. -/
theorem coeff_neg_one_pow_mul_add_one_pow_sub_one_pow (m n : ℕ) :
    ((-1 : Polynomial ℤ) ^ n * (Polynomial.X + 1) ^ (2 * m) *
        (Polynomial.X - 1) ^ (2 * n)).coeff (m + n) = (superCatalan m n : ℤ) := by
  change (superCatalanPoly m n).coeff (m + n) = (superCatalan m n : ℤ)
  induction m generalizing n with
  | zero =>
    rw [zero_add]
    exact coeff_superCatalanPoly_zero_left n
  | succ m ih =>
    have hpoly := congrArg (fun p : Polynomial ℤ ↦ p.coeff (m + n + 1))
      (superCatalanPoly_succ_left_add_succ_right m n)
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      show m + n + 1 = (m + 1) + n by omega, ih n] at hpoly
    have hpoly' : (superCatalanPoly (m + 1) n).coeff ((m + 1) + n) +
        (superCatalanPoly m (n + 1)).coeff (m + (n + 1)) = 4 * (superCatalan m n : ℤ) := by
      simpa [show (m + 1) + n = m + (n + 1) by omega] using hpoly
    rw [ih (n + 1)] at hpoly'
    have hsc : (superCatalan (m + 1) n : ℤ) + (superCatalan m (n + 1) : ℤ) =
        4 * (superCatalan m n : ℤ) := by
      exact_mod_cast superCatalan_succ_left_add_succ_right m n
    linarith

/-! ### Scaled (circular) super Catalan numbers and Euler Gamma evaluation -/

/-- The scaled (circular) super Catalan number `Ω(m, n) = S(m, n) / 4 ^ (m + n) ∈ ℚ`. -/
@[expose] def circularSuperCatalan (m n : ℕ) : ℚ :=
  (superCatalan m n : ℚ) / 4 ^ (m + n)

/-- Definitional unfolding lemma for `PaperLib.Nat.circularSuperCatalan`. -/
theorem circularSuperCatalan_def (m n : ℕ) :
    circularSuperCatalan m n = (superCatalan m n : ℚ) / 4 ^ (m + n) :=
  rfl

/-- Base normalization `Ω(0, 0) = 1`. -/
@[simp, grind =]
theorem circularSuperCatalan_zero_zero : circularSuperCatalan 0 0 = 1 := by
  simp [circularSuperCatalan_def]

/-- Symmetry of scaled super Catalan numbers: `Ω(m, n) = Ω(n, m)`. -/
theorem circularSuperCatalan_comm (m n : ℕ) :
    circularSuperCatalan m n = circularSuperCatalan n m := by
  rw [circularSuperCatalan_def, circularSuperCatalan_def, superCatalan_comm, add_comm]

/-- Every scaled super Catalan number is strictly positive. -/
theorem circularSuperCatalan_pos (m n : ℕ) : 0 < circularSuperCatalan m n := by
  rw [circularSuperCatalan_def]
  have hpos : (0 : ℚ) < (superCatalan m n : ℚ) := Nat.cast_pos.mpr (superCatalan_pos m n)
  positivity

/-- Every scaled super Catalan number is nonzero. -/
theorem circularSuperCatalan_ne_zero (m n : ℕ) : circularSuperCatalan m n ≠ 0 :=
  (circularSuperCatalan_pos m n).ne'

/-- Pascal-like additive identity `Ω(m + 1, n) + Ω(m, n + 1) = Ω(m, n)`. -/
theorem circularSuperCatalan_succ_left_add_succ_right (m n : ℕ) :
    circularSuperCatalan (m + 1) n + circularSuperCatalan m (n + 1) =
      circularSuperCatalan m n := by
  have hrec : (superCatalan (m + 1) n : ℚ) + (superCatalan m (n + 1) : ℚ) =
      4 * (superCatalan m n : ℚ) := by
    exact_mod_cast superCatalan_succ_left_add_succ_right m n
  rw [circularSuperCatalan_def, circularSuperCatalan_def, circularSuperCatalan_def,
    show m + 1 + n = (m + n) + 1 by omega, show m + (n + 1) = (m + n) + 1 by omega,
    pow_succ]
  have h4 : (4 : ℚ) ^ (m + n) ≠ 0 := by positivity
  field_simp [h4]
  linarith

/-- Marginal step recurrence `2 * (m + 1) * Ω(m + 1, 0) = (2 * m + 1) * Ω(m, 0)`. -/
theorem mul_circularSuperCatalan_succ_left (m : ℕ) :
    (2 * (m + 1) : ℚ) * circularSuperCatalan (m + 1) 0 =
      (2 * m + 1 : ℚ) * circularSuperCatalan m 0 := by
  have hrec : ((m + 1 : ℕ) : ℚ) * (superCatalan (m + 1) 0 : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (superCatalan m 0 : ℚ) := by
    exact_mod_cast mul_superCatalan_succ_left m 0
  rw [circularSuperCatalan_def, circularSuperCatalan_def, add_zero, add_zero, pow_succ]
  have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
  push_cast at hrec ⊢
  field_simp [h4]
  linarith

/-- Alternating marginal expansion:
`∑ s ∈ Finset.range (n + 1), (-1) ^ s * n.choose s * Ω(m + s, 0) = Ω(m, n)`. -/
theorem sum_neg_one_pow_choose_mul_circularSuperCatalan_zero (m n : ℕ) :
    (∑ s ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ s * (n.choose s : ℚ) * circularSuperCatalan (m + s) 0) =
      circularSuperCatalan m n := by
  induction n generalizing m with
  | zero =>
    simp
  | succ n ih =>
    have hsplit : (∑ s ∈ Finset.range (n + 2),
        (-1 : ℚ) ^ s * ((n + 1).choose s : ℚ) * circularSuperCatalan (m + s) 0) =
        circularSuperCatalan m 0 +
          ∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * ((n + 1).choose (s + 1) : ℚ) *
            circularSuperCatalan (m + (s + 1)) 0 := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hpascal : (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) *
        ((n + 1).choose (s + 1) : ℚ) * circularSuperCatalan (m + (s + 1)) 0) =
        (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * (n.choose (s + 1) : ℚ) *
            circularSuperCatalan (m + (s + 1)) 0) +
          (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * (n.choose s : ℚ) *
            circularSuperCatalan (m + (s + 1)) 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.choose_succ_succ', Nat.cast_add]
      ring
    have hfirst : circularSuperCatalan m 0 +
        (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * (n.choose (s + 1) : ℚ) *
          circularSuperCatalan (m + (s + 1)) 0) = circularSuperCatalan m n := by
      have htop : (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * (n.choose (s + 1) : ℚ) *
          circularSuperCatalan (m + (s + 1)) 0) =
          ∑ s ∈ Finset.range n, (-1 : ℚ) ^ (s + 1) * (n.choose (s + 1) : ℚ) *
            circularSuperCatalan (m + (s + 1)) 0 := by
        rw [Finset.sum_range_succ _ n]
        simp
      have hbot : circularSuperCatalan m n =
          circularSuperCatalan m 0 +
            ∑ s ∈ Finset.range n, (-1 : ℚ) ^ (s + 1) * (n.choose (s + 1) : ℚ) *
              circularSuperCatalan (m + (s + 1)) 0 := by
        rw [← ih m, Finset.sum_range_succ']
        simp [add_comm]
      rw [htop, hbot]
    have hsecond : (∑ s ∈ Finset.range (n + 1), (-1 : ℚ) ^ (s + 1) * (n.choose s : ℚ) *
        circularSuperCatalan (m + (s + 1)) 0) = -circularSuperCatalan (m + 1) n := by
      rw [← ih (m + 1), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ, show m + (s + 1) = (m + 1) + s by omega]
      ring
    rw [hsplit, hpascal, ← add_assoc, hfirst, hsecond]
    have hadd := circularSuperCatalan_succ_left_add_succ_right m n
    linarith

/-- Scaled even-step binomial absorption:
`((2 * m).choose (2 * s) : ℚ) * Ω(s, m - s) = Ω(m, 0) * (m.choose s : ℚ)` for `s ≤ m`. -/
theorem choose_two_mul_circularSuperCatalan_sub {m s : ℕ} (hs : s ≤ m) :
    ((2 * m).choose (2 * s) : ℚ) * circularSuperCatalan s (m - s) =
      circularSuperCatalan m 0 * (m.choose s : ℚ) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ) / 4 ^ m) (choose_two_mul_superCatalan_sub hs)
  push_cast at h
  rw [circularSuperCatalan_def, circularSuperCatalan_def, Nat.add_sub_cancel' hs, add_zero]
  simpa only [mul_div_assoc, div_mul_eq_mul_div] using h

/-- Scaled odd-step binomial cancellation:
`((2 * m + 1).choose (2 * j + 1) : ℚ) * Ω(j + 1, m - j) =
((2 * m + 1).choose (2 * j) : ℚ) * Ω(j, m + 1 - j)` for `j ≤ m`. -/
theorem choose_odd_mul_circularSuperCatalan_eq {m j : ℕ} (hj : j ≤ m) :
    ((2 * m + 1).choose (2 * j + 1) : ℚ) * circularSuperCatalan (j + 1) (m - j) =
      ((2 * m + 1).choose (2 * j) : ℚ) * circularSuperCatalan j (m + 1 - j) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ) / 4 ^ (m + 1)) (choose_odd_mul_superCatalan_eq hj)
  push_cast at h
  rw [circularSuperCatalan_def, circularSuperCatalan_def,
    show (j + 1) + (m - j) = m + 1 by omega, show j + (m + 1 - j) = m + 1 by omega]
  simpa only [mul_div_assoc] using h

private lemma gamma_nat_add_half_mul_four_pow_mul_factorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) * 4 ^ k * (k.factorial : ℝ) =
      ((2 * k).factorial : ℝ) * √Real.pi := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    simp
  | succ k ih =>
    have hk_ne : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hk_ne, pow_succ,
      factorial_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, factorial_succ (2 * k + 1),
      factorial_succ (2 * k)]
    push_cast
    calc
      ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) * (4 ^ k * 4) *
          (((k : ℝ) + 1) * (k.factorial : ℝ))
          = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) *
              (Real.Gamma ((k : ℝ) + 1 / 2) * 4 ^ k * (k.factorial : ℝ)) := by ring
      _ = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (((2 * k).factorial : ℝ) * √Real.pi) := by
            rw [ih]
      _ = ((2 * (k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))) *
              √Real.pi := by ring

/-- Euler Gamma evaluation for scaled super Catalan numbers:
`2 * Γ(m + 1 / 2) * Γ(n + 1 / 2) / Γ(m + n + 1) = 2 * π * Ω(m, n)`. -/
theorem two_mul_gamma_add_half_div_gamma (m n : ℕ) :
    2 * Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) /
        Real.Gamma ((m : ℝ) + (n : ℝ) + 1) =
      2 * Real.pi * (circularSuperCatalan m n : ℝ) := by
  have hm := gamma_nat_add_half_mul_four_pow_mul_factorial m
  have hn := gamma_nat_add_half_mul_four_pow_mul_factorial n
  have hmn : Real.Gamma ((m : ℝ) + (n : ℝ) + 1) = ((m + n).factorial : ℝ) := by
    simpa [Nat.cast_add] using Real.Gamma_nat_eq_factorial (m + n)
  have hsc : (circularSuperCatalan m n : ℝ) =
      ((2 * m).factorial * (2 * n).factorial : ℝ) /
        ((m.factorial : ℝ) * (n.factorial : ℝ) * ((m + n).factorial : ℝ) *
          (4 : ℝ) ^ (m + n)) := by
    rw [circularSuperCatalan_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
      cast_superCatalan (K := ℝ)]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hmn_ne : ((m + n).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
    have h4_ne : (4 : ℝ) ^ (m + n) ≠ 0 := by positivity
    field_simp [hm_ne, hn_ne, hmn_ne, h4_ne]
  have hm_den : (4 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0 := by positivity
  have hn_den : (4 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := by positivity
  have hm' : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m).factorial : ℝ) * √Real.pi / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [eq_div_iff hm_den]
    linarith
  have hn' : Real.Gamma ((n : ℝ) + 1 / 2) =
      ((2 * n).factorial : ℝ) * √Real.pi / ((4 : ℝ) ^ n * (n.factorial : ℝ)) := by
    rw [eq_div_iff hn_den]
    linarith
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmn_ne : ((m + n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  have h4m_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have h4n_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have h4mn_ne : (4 : ℝ) ^ (m + n) ≠ 0 := by positivity
  rw [hmn, hsc, hm', hn']
  field_simp [hm_ne, hn_ne, hmn_ne, h4m_ne, h4n_ne, h4mn_ne]
  rw [Real.sq_sqrt Real.pi_nonneg, mul_comm, pow_add]

/-! ### Small-value sanity checks -/

/-- Sanity check: `S(2, 2) = 6`. -/
theorem superCatalan_two_two : superCatalan 2 2 = 6 := by
  have h := superCatalan_mul_factorial 2 2
  have h2 : Nat.factorial 2 = 2 := rfl
  have h4 : Nat.factorial (2 * 2) = 24 := rfl
  rw [h2, h4] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

/-- Sanity check: `S(3, 3) = 20`. -/
theorem superCatalan_three_three : superCatalan 3 3 = 20 := by
  have h := superCatalan_mul_factorial 3 3
  have h3 : Nat.factorial 3 = 6 := rfl
  have h6 : Nat.factorial (2 * 3) = 720 := rfl
  rw [h3, h6] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

end PaperLib.Nat
