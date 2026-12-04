module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.Choose.Central
import TauCeti.RingTheory.Binomial
public import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Complex Gamma-Binomial Coefficients and Half-Integer Gamma Identities

This module defines the complex generalized binomial coefficient `Complex.gammaChoose` via Euler's
Gamma function,
$$\binom{r}{s}_{\Gamma} = \frac{\Gamma(r + 1)}{\Gamma(s + 1)\,\Gamma(r - s + 1)} \qquad
  (r, s \in \mathbb{C}),$$
and develops its algebraic, telescoping, half-integer, and reflection identities, following.

## Main declarations

- `Complex.gammaChoose`, `Complex.gammaChoose_def`, `Complex.gammaChoose_sub`,
  `Complex.gammaChoose_eq_zero_iff`, `Complex.gammaChoose_ne_zero_iff`: definition, symmetry, and
  vanishing characterization
- `Complex.gammaChoose_zero_right`, `Complex.gammaChoose_self`, `Complex.gammaChoose_one_right`,
  `Complex.gammaChoose_neg_natCast_sub_one_right`, `Complex.gammaChoose_natCast`,
  `Complex.gammaChoose_eq_ringChoose`, `Complex.gammaChoose_intCast`: boundary evaluations and
  compatibility with `Nat.choose` and `Ring.choose`
- `Complex.gammaChoose_add_one_left`, `Complex.gammaChoose_add_one_right`,
  `Complex.gammaChoose_add_one_add_one`, `Complex.gammaChoose_add_one_eq_add`,
  `Complex.sum_range_gammaChoose_add`, `Complex.sum_range_neg_one_pow_gammaChoose_add`: shift
  recurrences, Pascal's identity, and finite telescoping sums
- `Complex.Gamma_add_half_eq_gammaChoose`, `Complex.Gamma_natCast_add_half`,
  `Complex.Gamma_neg_natCast_add_half`, `Complex.gammaChoose_sub_half_add`: half-integer Gamma
  formulas via Legendre duplication and Euler reflection, and $\binom{k - 1/2}{k + r}$
-/

@[expose] public section

open Finset
open scoped Nat

namespace Complex

/-! ### Complex Gamma-Binomial Coefficients -/

@[grind =]
theorem gammaChoose_neg_natCast_sub_one_right (r : ℂ) (n : ℕ) :
    gammaChoose r (-(n : ℂ) - 1) = 0 := by
  rw [gammaChoose_def, show -(n : ℂ) - 1 + 1 = -(n : ℂ) by ring,
    Gamma_neg_nat_eq_zero, zero_mul, div_zero]

private lemma prod_range_sub_Gamma_add_one (r : ℂ) : ∀ k : ℕ,
    (∀ j : ℕ, j < k → r - j ≠ 0) →
    Gamma (r + 1) = (∏ j ∈ range k, (r - j)) * Gamma (r - k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : ∀ j : ℕ, j < k → r - j ≠ 0 := fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hrk : r - k ≠ 0 := hk k (Nat.lt_succ_self k)
    rw [prod_range_succ, prod_range_sub_Gamma_add_one r k hk']
    have heq : r - (k : ℂ) + 1 = (r - ((k + 1 : ℕ) : ℂ) + 1) + 1 := by push_cast; ring
    have hrk' : r - ((k + 1 : ℕ) : ℂ) + 1 ≠ 0 :=
      fun h ↦ hrk (by push_cast at h; linear_combination h)
    rw [heq, Gamma_add_one _ hrk']
    have hstep : r - ((k + 1 : ℕ) : ℂ) + 1 = r - (k : ℂ) := by push_cast; ring
    rw [hstep]
    ring

private lemma prod_range_sub_eq_descPochhammer (r : ℂ) : ∀ k : ℕ,
    ∏ j ∈ range k, (r - (j : ℂ)) = (descPochhammer ℤ k).smeval r
  | 0 => by simp
  | k + 1 => by
    rw [prod_range_succ, prod_range_sub_eq_descPochhammer r k, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]

/-- Compatibility with `Ring.choose` at nonnegative-avoiding complex upper indices:
whenever `∀ m : ℕ, r + 1 ≠ -(m : ℂ)`, `gammaChoose r (k : ℂ) = Ring.choose r k`. -/
theorem gammaChoose_eq_ringChoose {r : ℂ} (hr : ∀ m : ℕ, r + 1 ≠ -(m : ℂ)) (k : ℕ) :
    gammaChoose r (k : ℂ) = Ring.choose r k := by
  by_cases hnat : ∃ n : ℕ, n < k ∧ r = (n : ℂ)
  · rcases hnat with ⟨n, hnk, rfl⟩
    rw [gammaChoose_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]
  · push Not at hnat
    have hsub_ne : ∀ j : ℕ, j < k → r - j ≠ 0 := fun j hj h0 ↦
      hnat j hj (sub_eq_zero.mp h0)
    have hG_ne : Gamma (r - k + 1) ≠ 0 := by
      refine Gamma_ne_zero fun m hm ↦ ?_
      by_cases hmk : m + 1 ≤ k
      · refine hnat (k - 1 - m) (by omega) ?_
        have hcast : ((k - 1 - m : ℕ) : ℂ) = (k : ℂ) - 1 - (m : ℂ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        linear_combination hm
      · refine hr (m - k) ?_
        have hcast : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := Nat.cast_sub (by omega)
        rw [hcast]
        linear_combination hm
    have hprod_eq : ∏ j ∈ range k, (r - (j : ℂ)) = (k ! : ℂ) * Ring.choose r k := by
      rw [prod_range_sub_eq_descPochhammer]
      simpa [nsmul_eq_mul] using Ring.descPochhammer_eq_factorial_smul_choose r k
    have hfact : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [gammaChoose_def, Gamma_nat_eq_factorial, prod_range_sub_Gamma_add_one r k hsub_ne,
      hprod_eq]
    field_simp [hfact, hG_ne]

/-- Compatibility with `Ring.choose` at integer upper indices `n : ℤ` with `0 ≤ n`. -/
theorem gammaChoose_intCast {n : ℤ} (hn : 0 ≤ n) (k : ℕ) :
    gammaChoose (n : ℂ) (k : ℂ) = (Ring.choose n k : ℂ) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [Int.cast_natCast, gammaChoose_natCast, Ring.choose_natCast]

theorem sum_range_gammaChoose_add {r s : ℂ} {n : ℕ}
    (hs : s + 1 ≠ 0)
    (hr : ∀ k : ℕ, k ≤ n → (k : ℂ) + r + 1 ≠ 0)
    (hrs : ∀ k : ℕ, k ≤ n → (k : ℂ) + r - s ≠ 0) :
    ∑ k ∈ range (n + 1), gammaChoose ((k : ℂ) + r) s =
      gammaChoose ((n : ℂ) + r + 1) (s + 1) - gammaChoose r (s + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, zero_add]
    have h :=
      gammaChoose_add_one_eq_add (by simpa using hr 0 le_rfl) hs (by simpa using hrs 0 le_rfl)
    linear_combination -h
  | succ n ih =>
    rw [sum_range_succ, ih (fun k hk ↦ hr k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hrs k (Nat.le_succ_of_le hk))]
    have h1 : ((n + 1 : ℕ) : ℂ) + r + 1 = ((n : ℂ) + r + 1) + 1 := by push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℂ) + r = (n : ℂ) + r + 1 := by push_cast; ring
    have hr' : ((n : ℂ) + r + 1) + 1 ≠ 0 := fun h ↦
      hr (n + 1) le_rfl (by push_cast; linear_combination h)
    have hrs' : ((n : ℂ) + r + 1) - s ≠ 0 := fun h ↦
      hrs (n + 1) le_rfl (by push_cast; linear_combination h)
    have hpas := gammaChoose_add_one_eq_add hr' hs hrs'
    rw [h1, h2]
    linear_combination -hpas

/-- Alternating Pascal telescoping identity for `Complex.gammaChoose`:
$\sum_{k=0}^n (-1)^k \binom{r}{k + s}_\Gamma =
  (-1)^n \binom{r - 1}{n + s}_\Gamma + \binom{r - 1}{s - 1}_\Gamma$
whenever `r ≠ 0`, `k + s ≠ 0`, and `r - k - s ≠ 0` for `0 ≤ k ≤ n`. -/
theorem sum_range_neg_one_pow_gammaChoose_add {r s : ℂ} {n : ℕ}
    (hr : r ≠ 0)
    (hs : ∀ k : ℕ, k ≤ n → (k : ℂ) + s ≠ 0)
    (hrs : ∀ k : ℕ, k ≤ n → r - ((k : ℂ) + s) ≠ 0) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * gammaChoose r ((k : ℂ) + s) =
      (-1 : ℂ) ^ n * gammaChoose (r - 1) ((n : ℂ) + s) + gammaChoose (r - 1) (s - 1) := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, Nat.cast_zero, zero_add]
    have hpas := gammaChoose_add_one_eq_add (r := r - 1) (s := s - 1)
      (by simpa using hr) (by simpa using hs 0 le_rfl) (by simpa using hrs 0 le_rfl)
    rw [sub_add_cancel, sub_add_cancel] at hpas
    linear_combination hpas
  | succ n ih =>
    rw [sum_range_succ, ih (fun k hk ↦ hs k (Nat.le_succ_of_le hk))
      (fun k hk ↦ hrs k (Nat.le_succ_of_le hk))]
    have hpas := gammaChoose_add_one_eq_add (r := r - 1) (s := (n : ℂ) + s)
      (by simpa using hr)
      (fun h ↦ hs (n + 1) le_rfl (by push_cast; linear_combination h))
      (fun h ↦ hrs (n + 1) le_rfl (by push_cast; linear_combination h))
    have h1 : r - 1 + 1 = r := sub_add_cancel r 1
    have h2 : (n : ℂ) + s + 1 = ((n + 1 : ℕ) : ℂ) + s := by push_cast; ring
    rw [h1, h2] at hpas
    rw [pow_succ (-1 : ℂ) n, hpas]
    ring

/-! ### Half-Integer Gamma Identities and Reflections -/

/-- General half-integer Gamma identity via Legendre duplication:
$\Gamma(z + 1/2) = \frac{\sqrt{\pi}}{2^{2z}} \binom{2z}{z}_\Gamma \Gamma(z + 1)$
whenever `2 * z + 1 ∉ -ℕ`. -/
theorem Gamma_add_half_eq_gammaChoose {z : ℂ} (hz : ∀ n : ℕ, 2 * z + 1 ≠ -(n : ℂ)) :
    Gamma (z + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (2 * z) * gammaChoose (2 * z) z * Gamma (z + 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [zero_add, mul_zero, cpow_zero, div_one, gammaChoose_zero_right (by simp), zero_add,
      Gamma_one, mul_one, mul_one, ← ofReal_one, ← ofReal_ofNat, ← ofReal_div, Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have h2z0 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hz_nat : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n hn
    cases n with
    | zero => exact hz0 (by simpa using hn)
    | succ k =>
      exact hz (2 * k + 1) (by push_cast at hn ⊢; linear_combination 2 * hn)
  have hG_z : Gamma z ≠ 0 := Gamma_ne_zero hz_nat
  have hdup := Gamma_mul_Gamma_add_half z
  rw [gammaChoose_def, show (2 : ℂ) * z - z + 1 = z + 1 by ring,
    Gamma_add_one (2 * z) h2z0, Gamma_add_one z hz0]
  have hpow : (2 : ℂ) ^ (1 - 2 * z) = 2 / (2 : ℂ) ^ (2 * z) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one, cpow_neg, div_eq_mul_inv]
  rw [hpow] at hdup
  have hmul : (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ (2 * z) *
      (2 * z * Gamma (2 * z) / (z * Gamma z * (z * Gamma z))) * (z * Gamma z) =
      (2 * z * Gamma (2 * z) * (2 / (2 : ℂ) ^ (2 * z)) * (Real.sqrt Real.pi : ℂ)) /
        (2 * z * Gamma z) := by
    field_simp [h2z0, hz0, hG_z]
  have hnum : 2 * z * Gamma (2 * z) * (2 / (2 : ℂ) ^ (2 * z)) * (Real.sqrt Real.pi : ℂ) =
      2 * z * (Gamma z * Gamma (z + 1 / 2)) := by
    rw [hdup]; ring
  rw [hmul, hnum]
  field_simp [hz0, hG_z]

/-- Natural-number half-integer Gamma identity:
$\Gamma(n + 1/2) = \frac{\sqrt{\pi}}{2^{2n}} \binom{2n}{n} \Gamma(n + 1)$. -/
theorem Gamma_natCast_add_half (n : ℕ) :
    Gamma ((n : ℂ) + 1 / 2) =
      (Real.sqrt Real.pi : ℂ) / 2 ^ (2 * n) * ((2 * n).choose n : ℂ) * Gamma ((n : ℂ) + 1) := by
  have hz : ∀ m : ℕ, 2 * (n : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  have h := Gamma_add_half_eq_gammaChoose hz
  have hpow : (2 : ℂ) ^ (2 * (n : ℂ)) = (2 : ℂ) ^ (2 * n) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using (cpow_natCast (2 : ℂ) (2 * n))
  rw [hpow, show (2 : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; ring, gammaChoose_natCast] at h
  exact h

/-- Negative half-integer Gamma identity:
$\Gamma(-n + 1/2) = \frac{(-1)^n 2^{2n}}{\binom{2n}{n}} \frac{\sqrt{\pi}}{\Gamma(n + 1)}$. -/
theorem Gamma_neg_natCast_add_half (n : ℕ) :
    Gamma (-(n : ℂ) + 1 / 2) =
      (-1 : ℂ) ^ n * 2 ^ (2 * n) / ((2 * n).choose n : ℂ) *
        ((Real.sqrt Real.pi : ℂ) / Gamma ((n : ℂ) + 1)) := by
  have href := Gamma_mul_Gamma_one_sub ((n : ℂ) + 1 / 2)
  have hsub : (1 : ℂ) - ((n : ℂ) + 1 / 2) = -(n : ℂ) + 1 / 2 := by ring
  have hsin : sin ((Real.pi : ℂ) * ((n : ℂ) + 1 / 2)) = (-1 : ℂ) ^ n := by
    rw [mul_add, mul_one_div, sin_add_pi_div_two]
    have hr : Real.cos (n * Real.pi) = (-1 : ℝ) ^ n := Real.cos_nat_mul_pi n
    rw [mul_comm (Real.pi : ℂ), ← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, hr]
    push_cast; rfl
  rw [hsub, hsin, Gamma_natCast_add_half] at href
  have hG_ne : Gamma ((n : ℂ) + 1) ≠ 0 := by
    rw [Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcb_ne : ((2 * n).choose n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_ne : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm1_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hL :
      ((Real.sqrt Real.pi : ℂ) / 2 ^ (2 * n) * ((2 * n).choose n : ℂ) * Gamma ((n : ℂ) + 1)) *
        ((-1 : ℂ) ^ n * 2 ^ (2 * n) / ((2 * n).choose n : ℂ) *
          ((Real.sqrt Real.pi : ℂ) / Gamma ((n : ℂ) + 1))) =
      (Real.pi : ℂ) / (-1 : ℂ) ^ n := by
    calc
      ((Real.sqrt Real.pi : ℂ) / 2 ^ (2 * n) * ((2 * n).choose n : ℂ) * Gamma ((n : ℂ) + 1)) *
          ((-1 : ℂ) ^ n * 2 ^ (2 * n) / ((2 * n).choose n : ℂ) *
            ((Real.sqrt Real.pi : ℂ) / Gamma ((n : ℂ) + 1)))
        = (((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) * (-1 : ℂ) ^ n) *
            ((2 ^ (2 * n) / 2 ^ (2 * n)) *
              (((2 * n).choose n : ℂ) / ((2 * n).choose n : ℂ)) *
              (Gamma ((n : ℂ) + 1) / Gamma ((n : ℂ) + 1))) := by ring
      _ = (Real.pi : ℂ) * (-1 : ℂ) ^ n := by
            rw [hsqrt_sq, div_self h2_ne, div_self hcb_ne, div_self hG_ne, mul_one, mul_one,
              mul_one]
      _ = (Real.pi : ℂ) / (-1 : ℂ) ^ n := by
            rw [eq_div_iff (pow_ne_zero _ (by norm_num)), mul_assoc, hm1_sq, mul_one]
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (div_ne_zero hpi_ne h2_ne) hcb_ne) hG_ne)
    (href.trans hL.symm)

/-- Generalized binomial evaluation $\binom{k - 1/2}{k + r}_\Gamma$ for $k \in \mathbb{C}$ with
$2k + 1 \notin -\mathbb{N}$ and $r \in \mathbb{N}$:
$\binom{k - 1/2}{k + r}_\Gamma =
  \frac{(-1)^r}{2^{2r + 2k}} \frac{\binom{2r}{r}\binom{2k}{k}_\Gamma}{\binom{k+r}{r}_\Gamma}$. -/
theorem gammaChoose_sub_half_add {k : ℂ} (hk : ∀ m : ℕ, 2 * k + 1 ≠ -(m : ℂ)) (r : ℕ) :
    gammaChoose (k - 1 / 2) (k + r) =
      (-1 : ℂ) ^ r / (2 : ℂ) ^ (2 * (r : ℂ) + 2 * k) *
        (gammaChoose (2 * r) r * gammaChoose (2 * k) k / gammaChoose (k + r) r) := by
  have harg1 : k - 1 / 2 + 1 = k + 1 / 2 := by ring
  have harg2 : k - 1 / 2 - (k + r) + 1 = -(r : ℂ) + 1 / 2 := by ring
  have hk_add : ∀ m : ℕ, k + 1 ≠ -(m : ℂ) := fun m hm ↦
    hk (2 * m + 1) (by push_cast; linear_combination 2 * hm)
  have hGk1 : Gamma (k + 1) ≠ 0 := Gamma_ne_zero hk_add
  have hGkr1 : Gamma (k + r + 1) ≠ 0 := Gamma_ne_zero fun m hm ↦
    hk_add (m + r) (by push_cast; linear_combination hm)
  have hGr1 : Gamma ((r : ℂ) + 1) ≠ 0 := by
    rw [Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hG2k1 : Gamma (2 * k + 1) ≠ 0 := Gamma_ne_zero hk
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcb_ne : ((2 * r).choose r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos r).ne'
  have h2pow_ne : (2 : ℂ) ^ (2 * k) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  have h2r_ne : (2 : ℂ) ^ (2 * r) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2rk : (2 : ℂ) ^ (2 * (r : ℂ) + 2 * k) = (2 : ℂ) ^ (2 * r) * (2 : ℂ) ^ (2 * k) := by
    rw [cpow_add _ _ two_ne_zero]
    congr 1
    simpa [Nat.cast_mul, Nat.cast_ofNat] using cpow_natCast (2 : ℂ) (2 * r)
  rw [gammaChoose_def, harg1, harg2, Gamma_add_half_eq_gammaChoose hk,
    Gamma_neg_natCast_add_half r, gammaChoose_def (2 * k) k,
    show 2 * k - k + 1 = k + 1 by ring,
    show gammaChoose (2 * (r : ℂ)) (r : ℂ) = ((2 * r).choose r : ℂ) by
      rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℕ) : ℂ) by push_cast; ring, gammaChoose_natCast],
    gammaChoose_def (k + r) r, show k + r - r + 1 = k + 1 by ring, h2rk]
  field_simp [hGk1, hGkr1, hGr1, hG2k1, hpi_ne, hcb_ne, h2pow_ne, h2r_ne]
  have hm1_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [sq, hm1_sq]

/-! ### Non-Vacuity and Sharpness Witnesses -/

end Complex
