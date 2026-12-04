/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Catalan

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.Analysis.SpecificLimits.Catalan
import TauCeti.Combinatorics.Enumerative.Catalan
import TauCeti.RingTheory.PowerSeries.SqrtOneAddFour

/-!
# Catalan Generating Series, Deutsch–Shapiro Powers, Carlitz, and Half-Integer Convolutions

This module develops generating-function and polynomial-lifting identities around the Catalan
numbers `catalan` and `PowerSeries.catalanSeries`, all proved unconditionally under standard Lean
axioms:
* the finite partial sum $\sum_{k=0}^n C_k / 4^k = 2 - \frac{2n+1}{4^n} C_n$ and the convergent
  complex and real Catalan generating series inside the disc of radius `1 / 4`;
* Deutsch and Shapiro's explicit coefficient formula for `[X^n] (catalanSeries ^ q)`;
* Carlitz's binomial-Catalan convolution identity for arbitrary complex arguments via `Ring.choose`;
* Newton's half-integer binomial-Catalan convolution and product factorization.

## Main results

* `PaperLib.Real.sum_range_catalan_div_four_pow`,
  `PaperLib.Complex.two_mul_mul_tsum_catalan_mul_pow`,
  `PaperLib.Complex.hasSum_catalan_mul_pow`, `PaperLib.Real.hasSum_catalan_mul_pow`: finite sum and
  convergent generating series for the Catalan numbers.
* `PaperLib.PowerSeries.two_mul_add_mul_coeff_catalanSeries_pow`,
  `PaperLib.PowerSeries.coeff_catalanSeries_pow`: Deutsch–Shapiro power coefficient formula for
  `PowerSeries.catalanSeries`.
* `PaperLib.Nat.sum_range_choose_two_mul_add_mul_catalan`,
  `PaperLib.Complex.sum_range_ringChoose_mul_catalan`: natural-number and complex Carlitz
  binomial-Catalan convolution identities.
* `PaperLib.Complex.sum_range_neg_one_pow_ringChoose_mul_catalan`,
  `PaperLib.Complex.two_mul_ringChoose_add_half_mul_ringChoose`: Newton half-integer
  binomial-Catalan convolution and adjacent product factorization.

## References

* P. Hilton and J. Pedersen, "Catalan numbers, their generalization, and their uses", *The
  Mathematical Intelligencer* **13** (1991), no. 2, 64–75, doi:10.1007/bf03024089.
* L. W. Shapiro, "A Catalan triangle", *Discrete Mathematics* **14** (1976), no. 1, 83–90,
  doi:10.1016/0012-365x(76)90009-1.
* R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  1999, doi:10.1017/cbo9780511609589.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  doi:10.1017/cbo9781107325937.
-/

public section

open Finset
open scoped Nat

namespace PaperLib

/-! ### Complex and Real Catalan Generating Series -/

namespace Real

/-- Exact finite partial sum for $\sum_{k=0}^n C_k / 4^k$:
`∑ k ∈ range (n + 1), (catalan k : ℝ) / 2 ^ (2 * k) = 2 - (2 * n + 1) / 2 ^ (2 * n) * C_n`. -/
theorem sum_range_catalan_div_four_pow (n : ℕ) :
    ∑ k ∈ range (n + 1), (catalan k : ℝ) / 2 ^ (2 * k) =
      2 - (2 * (n : ℝ) + 1) / 2 ^ (2 * n) * (catalan n : ℝ) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hrec : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_two_mul_catalan_succ n)
      push_cast at h
      exact h
    have hpow : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (2 : ℝ) ^ (2 * n) := by
      rw [mul_add, pow_add]; ring
    have h2n : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    rw [hpow]
    push_cast
    field_simp [h2n]
    linear_combination 2 * hrec

end Real

namespace Complex

private lemma tsum_norm_catalan_mul_pow_le_two {z : ℂ} (hz : ‖z‖ < 4⁻¹) :
    ∑' n : ℕ, ‖(catalan n : ℂ) * z ^ n‖ ≤ 2 := by
  have hc_sum : Summable fun n : ℕ ↦ ‖(catalan n : ℂ) * z ^ n‖ :=
    TauCeti.summable_norm_catalan_mul_pow hz
  have hnorm_eq : (fun n : ℕ ↦ ‖(catalan n : ℂ) * z ^ n‖) =
      fun n : ℕ ↦ (catalan n : ℝ) * ‖z‖ ^ n := by
    ext n
    rw [norm_mul, _root_.Complex.norm_natCast, norm_pow]
  rw [hnorm_eq]
  have hle_term : ∀ n : ℕ, (catalan n : ℝ) * ‖z‖ ^ n ≤ (catalan n : ℝ) / 2 ^ (2 * n) := by
    intro n
    have hpow : ‖z‖ ^ n ≤ (4⁻¹ : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg z) hz.le n
    have heq : (4⁻¹ : ℝ) ^ n = ((2 : ℝ) ^ (2 * n))⁻¹ := by
      rw [inv_pow, pow_mul]; norm_num
    rw [heq] at hpow
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hsum_real : Summable fun n : ℕ ↦ (catalan n : ℝ) * ‖z‖ ^ n := by
    simpa only [← hnorm_eq] using hc_sum
  refine hsum_real.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  calc
    ∑ k ∈ s, (catalan k : ℝ) * ‖z‖ ^ k
      ≤ ∑ k ∈ range (N + 1), (catalan k : ℝ) * ‖z‖ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (hN.trans (range_mono (Nat.le_succ N)))
          fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ range (N + 1), (catalan k : ℝ) / 2 ^ (2 * k) :=
        Finset.sum_le_sum fun k _ ↦ hle_term k
    _ ≤ 2 := by
        rw [Real.sum_range_catalan_div_four_pow]
        linarith [show (0 : ℝ) ≤ (2 * (N : ℝ) + 1) / 2 ^ (2 * N) * (catalan N : ℝ) by
          positivity]

private lemma re_one_sub_four_mul_cpow_half_pos {z : ℂ} (hz : ‖z‖ < 4⁻¹) :
    0 < ((1 - 4 * z) ^ (1 / 2 : ℂ)).re := by
  have hw_re : 0 < (1 - 4 * z).re := by
    have hle : (4 * z).re ≤ ‖4 * z‖ := _root_.Complex.re_le_norm _
    have h4z : ‖4 * z‖ = 4 * ‖z‖ := by simp
    rw [_root_.Complex.sub_re, _root_.Complex.one_re]
    linarith
  have hw_slit : 1 - 4 * z ∈ _root_.Complex.slitPlane := Or.inl hw_re
  have hw_ne : 1 - 4 * z ≠ 0 := _root_.Complex.slitPlane_ne_zero hw_slit
  have harg : |(1 - 4 * z).arg| < _root_.Real.pi / 2 :=
    _root_.Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have hs_eq : (1 - 4 * z) ^ (1 / 2 : ℂ) = ↑(‖1 - 4 * z‖ ^ (1 / 2 : ℝ)) *
      (↑(_root_.Real.cos ((1 - 4 * z).arg / 2)) +
        ↑(_root_.Real.sin ((1 - 4 * z).arg / 2)) * _root_.Complex.I) := by
    rw [_root_.Complex.cpow_def_of_ne_zero hw_ne]
    have hlog : _root_.Complex.log (1 - 4 * z) * (1 / 2 : ℂ) =
        ↑(_root_.Real.log ‖1 - 4 * z‖ * (1 / 2 : ℝ)) +
          ↑((1 - 4 * z).arg / 2) * _root_.Complex.I := by
      rw [_root_.Complex.log]
      push_cast
      ring
    rw [hlog, _root_.Complex.exp_add, _root_.Complex.exp_mul_I, ← _root_.Complex.ofReal_exp,
      ← _root_.Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne), ← _root_.Complex.ofReal_cos,
      ← _root_.Complex.ofReal_sin]
  have hre_val : ((1 - 4 * z) ^ (1 / 2 : ℂ)).re =
      ‖1 - 4 * z‖ ^ (1 / 2 : ℝ) * _root_.Real.cos ((1 - 4 * z).arg / 2) := by
    rw [hs_eq]
    simp only [_root_.Complex.mul_re, _root_.Complex.ofReal_re, _root_.Complex.ofReal_im,
      _root_.Complex.add_re, _root_.Complex.I_re, _root_.Complex.I_im]
    ring
  rw [hre_val]
  have hcos_pos : 0 < _root_.Real.cos ((1 - 4 * z).arg / 2) := by
    refine _root_.Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [abs_lt.mp harg, _root_.Real.pi_pos]
    · linarith [abs_lt.mp harg, _root_.Real.pi_pos]
  exact mul_pos (_root_.Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _) hcos_pos

/-- The complex Catalan generating series inside `‖z‖ < 1 / 4`:
`2 * z * (∑' n, (catalan n : ℂ) * z ^ n) = 1 - (1 - 4 * z) ^ (1 / 2 : ℂ)`. -/
theorem two_mul_mul_tsum_catalan_mul_pow {z : ℂ} (hz : ‖z‖ < 4⁻¹) :
    2 * z * (∑' n : ℕ, (catalan n : ℂ) * z ^ n) = 1 - (1 - 4 * z) ^ (1 / 2 : ℂ) := by
  -- Step 1: Establish the quadratic identity `(1 - 2 * z * c) ^ 2 = 1 - 4 * z`.
  set c : ℂ := ∑' n : ℕ, (catalan n : ℂ) * z ^ n
  have hc_sum : Summable fun n : ℕ ↦ ‖(catalan n : ℂ) * z ^ n‖ :=
    TauCeti.summable_norm_catalan_mul_pow hz
  have hquad : c ^ 2 * z + 1 = c := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one hz
  have hsq : (1 - 2 * z * c) ^ 2 = 1 - 4 * z := by
    calc
      (1 - 2 * z * c) ^ 2 = 1 - 4 * z * (c - c ^ 2 * z) := by ring
      _ = 1 - 4 * z * 1 := by rw [show c - c ^ 2 * z = 1 by linear_combination -hquad]
      _ = 1 - 4 * z := by ring
  -- Step 2: Bound `‖2 * z * c‖ < 1` so `Re (1 - 2 * z * c) > 0`.
  have hnorm_lt : ‖2 * z * c‖ < 1 := by
    have hc_le : ‖c‖ ≤ ∑' n : ℕ, ‖(catalan n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm hc_sum
    calc
      ‖2 * z * c‖ = 2 * ‖z‖ * ‖c‖ := by simp
      _ ≤ 2 * ‖z‖ * 2 := by gcongr; exact hc_le.trans (tsum_norm_catalan_mul_pow_le_two hz)
      _ = 4 * ‖z‖ := by ring
      _ < 1 := by linarith
  have hre_lhs : 0 < (1 - 2 * z * c).re := by
    have hre_le : (2 * z * c).re ≤ ‖2 * z * c‖ := _root_.Complex.re_le_norm _
    rw [_root_.Complex.sub_re, _root_.Complex.one_re]
    linarith
  -- Step 3: Select the principal square root branch via positive real part.
  set s : ℂ := (1 - 4 * z) ^ (1 / 2 : ℂ)
  have hs_sq : s ^ 2 = 1 - 4 * z := by simp [s, one_div]
  have hs_re : 0 < s.re := re_one_sub_four_mul_cpow_half_pos hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hs_sq.symm) with h1 | h2
  · linear_combination -h1
  · have hre := congrArg _root_.Complex.re h2
    rw [_root_.Complex.neg_re] at hre
    linarith

/-- The complex Catalan generating function: for `z ≠ 0` with `‖z‖ < 1 / 4`,
`HasSum (fun n ↦ (catalan n : ℂ) * z ^ n) ((1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z))`. -/
theorem hasSum_catalan_mul_pow {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 4⁻¹) :
    HasSum (fun n : ℕ ↦ (catalan n : ℂ) * z ^ n)
      ((1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z)) := by
  have hs := (TauCeti.summable_norm_catalan_mul_pow hz).of_norm.hasSum
  have h2z : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have htsum : (∑' n : ℕ, (catalan n : ℂ) * z ^ n) =
      (1 - (1 - 4 * z) ^ (1 / 2 : ℂ)) / (2 * z) :=
    (eq_div_iff h2z).mpr (by rw [mul_comm]; exact two_mul_mul_tsum_catalan_mul_pow hz)
  exact htsum ▸ hs

end Complex

namespace Real

/-- The real Catalan generating function: for `x ≠ 0` with `|x| < 1 / 4`,
`HasSum (fun n ↦ (catalan n : ℝ) * x ^ n) ((1 - √(1 - 4 * x)) / (2 * x))`. -/
theorem hasSum_catalan_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 4⁻¹) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * x ^ n)
      ((1 - _root_.Real.sqrt (1 - 4 * x)) / (2 * x)) := by
  have hzc : (x : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hx0
  have hzn : ‖(x : ℂ)‖ < 4⁻¹ := by simpa [_root_.Complex.norm_real] using hx
  have hc := _root_.Complex.hasSum_re (Complex.hasSum_catalan_mul_pow hzc hzn)
  have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
  have hsqrt : ((1 - 4 * (x : ℂ)) ^ (1 / 2 : ℂ)) = (_root_.Real.sqrt (1 - 4 * x) : ℂ) := by
    rw [_root_.Real.sqrt_eq_rpow, show (1 - 4 * (x : ℂ)) ^ (1 / 2 : ℂ) =
      ((1 - 4 * x : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← _root_.Complex.ofReal_cpow hpos.le]
  rw [hsqrt] at hc
  have hrhs : (((1 - (_root_.Real.sqrt (1 - 4 * x) : ℂ)) / (2 * (x : ℂ))).re) =
      (1 - _root_.Real.sqrt (1 - 4 * x)) / (2 * x) := by
    have hcast : (1 - (_root_.Real.sqrt (1 - 4 * x) : ℂ)) / (2 * (x : ℂ)) =
        (((1 - _root_.Real.sqrt (1 - 4 * x)) / (2 * x) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, _root_.Complex.ofReal_re]
  rw [hrhs] at hc
  refine hc.congr_fun fun n ↦ ?_
  have hterm : (catalan n : ℝ) * x ^ n = ((catalan n : ℂ) * (x : ℂ) ^ n).re := by
    have hcast : (catalan n : ℂ) * (x : ℂ) ^ n = (((catalan n : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, _root_.Complex.ofReal_re]
  exact hterm

end Real

/-! ### Deutsch–Shapiro Power Formula and Carlitz Convolution via `PowerSeries` -/

namespace PowerSeries

open _root_.PowerSeries

private noncomputable def centralShiftedSeries (m : ℕ) : ℤ⟦X⟧ :=
  mk fun n ↦ (((2 * n + m).choose n : ℕ) : ℤ)

private lemma coeff_centralShiftedSeries (m n : ℕ) :
    coeff n (centralShiftedSeries m) = (((2 * n + m).choose n : ℕ) : ℤ) :=
  coeff_mk n _

private lemma coeff_two_mul {R : Type*} [Ring R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (2 * f) = 2 * coeff n f := by
  have h2 : (2 : R⟦X⟧) = C 2 := by rw [← map_ofNat C 2]
  rw [h2, coeff_C_mul]

private lemma cancel_X_mul {R : Type*} [CommRing R] {a b : R⟦X⟧} (h : X * a = X * b) :
    a = b := by
  ext n
  have hn := congrArg (coeff (n + 1)) h
  simpa [mul_comm X, coeff_succ_mul_X] using hn

private lemma choose_two_mul_succ_sub (n : ℕ) :
    ((2 * n + 2).choose (n + 1) : ℤ) - ((2 * n + 2).choose n : ℤ) = (catalan (n + 1) : ℤ) := by
  have h1 : (n + 2) * (2 * n + 2).choose n = (n + 1) * (2 * n + 2).choose (n + 1) := by
    have h := Nat.choose_succ_right_eq (2 * n + 2) n
    rw [show 2 * n + 2 - n = n + 2 by omega] at h
    linarith
  have h2 : (n + 2) * catalan (n + 1) = (2 * n + 2).choose (n + 1) := by
    rw [succ_mul_catalan_eq_centralBinom (n + 1), Nat.centralBinom_eq_two_mul_choose,
      show 2 * (n + 1) = 2 * n + 2 by omega]
  have h1z : ((n : ℤ) + 2) * ((2 * n + 2).choose n : ℤ) =
      ((n : ℤ) + 1) * ((2 * n + 2).choose (n + 1) : ℤ) := by exact_mod_cast h1
  have h2z : ((n : ℤ) + 2) * (catalan (n + 1) : ℤ) =
      ((2 * n + 2).choose (n + 1) : ℤ) := by exact_mod_cast h2
  have h3 : ((n : ℤ) + 2) *
      (((2 * n + 2).choose (n + 1) : ℤ) - ((2 * n + 2).choose n : ℤ)) =
      ((n : ℤ) + 2) * (catalan (n + 1) : ℤ) := by
    linear_combination -h1z - h2z
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero (n + 1))) h3

private lemma two_mul_centralShiftedZero_sub_one :
    2 * centralShiftedSeries 0 - centralShiftedSeries 1 =
      catalanSeries.map (Nat.castRingHom ℤ) := by
  ext n
  rw [map_sub, coeff_two_mul, coeff_centralShiftedSeries, coeff_centralShiftedSeries, coeff_map,
    catalanSeries_coeff]
  cases n with
  | zero => simp
  | succ n =>
    have hpas : (2 * (n + 1) + 1).choose (n + 1) =
        (2 * n + 2).choose n + (2 * n + 2).choose (n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.choose_succ_succ]
    have hpasz : ((2 * (n + 1) + 1).choose (n + 1) : ℤ) =
        ((2 * n + 2).choose n : ℤ) + ((2 * n + 2).choose (n + 1) : ℤ) := by exact_mod_cast hpas
    have hcat : (Nat.castRingHom ℤ) (catalan (n + 1)) = (catalan (n + 1) : ℤ) := rfl
    rw [show 2 * (n + 1) + 0 = 2 * n + 2 by omega, hpasz, hcat, ← choose_two_mul_succ_sub n]
    ring

private lemma centralShiftedZero_sub_two_X_mul_one :
    centralShiftedSeries 0 - 2 * X * centralShiftedSeries 1 = 1 := by
  ext n
  rw [map_sub, mul_assoc, coeff_two_mul]
  cases n with
  | zero =>
    rw [coeff_centralShiftedSeries, coeff_zero_eq_constantCoeff_apply (X * centralShiftedSeries 1),
      map_mul constantCoeff, constantCoeff_X, zero_mul, coeff_one]
    simp
  | succ n =>
    rw [mul_comm X (centralShiftedSeries 1), coeff_succ_mul_X, coeff_centralShiftedSeries,
      coeff_centralShiftedSeries, coeff_one]
    have hpas : (2 * (n + 1) + 0).choose (n + 1) =
        (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) := by
      rw [show 2 * (n + 1) + 0 = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ]
    have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
      rw [show 2 * n + 1 = n + (n + 1) by omega, Nat.choose_symm_add]
    have heq : (2 * (n + 1) + 0).choose (n + 1) = 2 * (2 * n + 1).choose n := by omega
    rw [heq]
    simp

private lemma centralShiftedOne_eq_catalanSeries_mul_centralShiftedZero :
    centralShiftedSeries 1 = catalanSeries.map (Nat.castRingHom ℤ) * centralShiftedSeries 0 := by
  set G : ℤ⟦X⟧ := catalanSeries.map (Nat.castRingHom ℤ)
  have hG : G ^ 2 * X + 1 = G := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    simpa [G, map_add, map_mul, map_pow, map_one, map_X] using h
  have h1 := two_mul_centralShiftedZero_sub_one
  have h2 := centralShiftedZero_sub_two_X_mul_one
  have hF1 : centralShiftedSeries 1 = 2 * centralShiftedSeries 0 - G := by linear_combination -h1
  have hF0 : (1 - 4 * X) * centralShiftedSeries 0 = 1 - 2 * X * G := by
    calc
      (1 - 4 * X) * centralShiftedSeries 0
        = centralShiftedSeries 0 - 2 * X * (2 * centralShiftedSeries 0 - G) - 2 * X * G := by
          ring
      _ = (centralShiftedSeries 0 - 2 * X * centralShiftedSeries 1) - 2 * X * G := by rw [← hF1]
      _ = 1 - 2 * X * G := by rw [h2]
  have hGX : G * (1 - 2 * X * G) = 2 - G := by
    calc
      G * (1 - 2 * X * G) = G - 2 * (G ^ 2 * X) := by ring
      _ = G - 2 * (G - 1) := by rw [show G ^ 2 * X = G - 1 by linear_combination hG]
      _ = 2 - G := by ring
  have hprod :
      (1 - 4 * X) * centralShiftedSeries 1 = (1 - 4 * X) * (G * centralShiftedSeries 0) := by
    calc
      (1 - 4 * X) * centralShiftedSeries 1
        = (1 - 4 * X) * (2 * centralShiftedSeries 0 - G) := by rw [hF1]
      _ = 2 * ((1 - 4 * X) * centralShiftedSeries 0) - (1 - 4 * X) * G := by ring
      _ = 2 * (1 - 2 * X * G) - (1 - 4 * X) * G := by rw [hF0]
      _ = 2 - G := by ring
      _ = G * (1 - 2 * X * G) := hGX.symm
      _ = G * ((1 - 4 * X) * centralShiftedSeries 0) := by rw [hF0]
      _ = (1 - 4 * X) * (G * centralShiftedSeries 0) := by ring
  have hne : (1 - 4 * X : ℤ⟦X⟧) ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    simp at hc
  exact mul_left_cancel₀ hne hprod

private lemma X_mul_centralShifted_add_one {m : ℕ} (hm : 1 ≤ m) :
    X * centralShiftedSeries (m + 1) = centralShiftedSeries m - centralShiftedSeries (m - 1) := by
  ext n
  rw [map_sub, mul_comm X, coeff_centralShiftedSeries, coeff_centralShiftedSeries]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_mul_X, coeff_centralShiftedSeries]
    have hpas : (2 * (n + 1) + m).choose (n + 1) =
        (2 * n + (m + 1)).choose n + (2 * n + (m + 1)).choose (n + 1) := by
      rw [show 2 * (n + 1) + m = (2 * n + (m + 1)) + 1 by omega, Nat.choose_succ_succ]
    have heq : 2 * (n + 1) + (m - 1) = 2 * n + (m + 1) := by omega
    have hpasz : ((2 * (n + 1) + m).choose (n + 1) : ℤ) =
        ((2 * n + (m + 1)).choose n : ℤ) + ((2 * (n + 1) + (m - 1)).choose (n + 1) : ℤ) := by
      rw [heq]
      exact_mod_cast hpas
    linear_combination -hpasz

private lemma centralShiftedSeries_eq_catalanSeries_pow_mul (m : ℕ) :
    centralShiftedSeries m =
      (catalanSeries.map (Nat.castRingHom ℤ)) ^ m * centralShiftedSeries 0 := by
  set G : ℤ⟦X⟧ := catalanSeries.map (Nat.castRingHom ℤ)
  have hG : G ^ 2 * X + 1 = G := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
    simpa [G, map_add, map_mul, map_pow, map_one, map_X] using h
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simpa [pow_one] using centralShiftedOne_eq_catalanSeries_mul_centralShiftedZero
    · have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      have hx := X_mul_centralShifted_add_one (by omega : 1 ≤ m + 1)
      rw [show m + 1 - 1 = m by omega, hm1, hm0] at hx
      refine cancel_X_mul ?_
      calc
        X * centralShiftedSeries (m + 1 + 1)
          = G ^ (m + 1) * centralShiftedSeries 0 - G ^ m * centralShiftedSeries 0 := hx
        _ = (G - 1) * G ^ m * centralShiftedSeries 0 := by ring
        _ = (G ^ 2 * X) * G ^ m * centralShiftedSeries 0 := by
          rw [show G - 1 = G ^ 2 * X by linear_combination -hG]
        _ = X * (G ^ (m + 1 + 1) * centralShiftedSeries 0) := by
          rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring

/-- Deutsch–Shapiro integer relation for `[X^n] (catalanSeries ^ q)`:
`(2 * n + q : ℤ) * coeff n ((catalanSeries.map (Nat.castRingHom ℤ)) ^ q) =
  q * ((2 * n + q).choose n : ℤ)`. -/
theorem two_mul_add_mul_coeff_catalanSeries_pow (q n : ℕ) :
    ((2 * n + q : ℕ) : ℤ) * coeff n ((catalanSeries.map (Nat.castRingHom ℤ)) ^ q) =
      (q : ℤ) * (((2 * n + q).choose n : ℕ) : ℤ) := by
  set G : ℤ⟦X⟧ := catalanSeries.map (Nat.castRingHom ℤ)
  have hGq : G ^ q = centralShiftedSeries q - 2 * X * centralShiftedSeries (q + 1) := by
    calc
      G ^ q = G ^ q * 1 := (mul_one _).symm
      _ = G ^ q * (centralShiftedSeries 0 - 2 * X * centralShiftedSeries 1) := by
          rw [centralShiftedZero_sub_two_X_mul_one]
      _ = G ^ q * centralShiftedSeries 0 -
            2 * X * (G ^ (q + 1) * centralShiftedSeries 0) := by
          rw [centralShiftedOne_eq_catalanSeries_mul_centralShiftedZero, pow_succ]
          ring
      _ = centralShiftedSeries q - 2 * X * centralShiftedSeries (q + 1) := by
          rw [← centralShiftedSeries_eq_catalanSeries_pow_mul q,
            ← centralShiftedSeries_eq_catalanSeries_pow_mul (q + 1)]
  rw [hGq, map_sub, mul_assoc, coeff_two_mul]
  cases n with
  | zero =>
    rw [coeff_centralShiftedSeries,
      coeff_zero_eq_constantCoeff_apply (X * centralShiftedSeries (q + 1)),
      map_mul constantCoeff, constantCoeff_X, zero_mul]
    simp
  | succ n =>
    rw [mul_comm X (centralShiftedSeries (q + 1)), coeff_succ_mul_X,
      coeff_centralShiftedSeries, coeff_centralShiftedSeries]
    have hsucc : (2 * n + q + 2) * (2 * n + q + 1).choose n =
        (2 * n + q + 2).choose (n + 1) * (n + 1) :=
      Nat.add_one_mul_choose_eq (2 * n + q + 1) n
    have hsuccz : (2 * (n : ℤ) + (q : ℤ) + 2) * ((2 * n + q + 1).choose n : ℤ) =
        ((2 * n + q + 2).choose (n + 1) : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast hsucc
    rw [show 2 * (n + 1) + q = 2 * n + q + 2 by omega,
      show 2 * n + (q + 1) = 2 * n + q + 1 by omega]
    push_cast
    linear_combination -2 * hsuccz

/-- **Deutsch–Shapiro formula** for `[X^n] (catalanSeries ^ q)` over any characteristic-zero
field `K` (`1 ≤ q`):
`coeff n ((catalanSeries.map (Nat.castRingHom K)) ^ q) =
  (q : K) / (2 * n + q) * ((2 * n + q).choose n : K)`. -/
theorem coeff_catalanSeries_pow {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    coeff n ((catalanSeries.map (Nat.castRingHom K)) ^ q) =
      (q : K) / (2 * (n : K) + (q : K)) * ((2 * n + q).choose n : K) := by
  have hmap0 : catalanSeries.map (Nat.castRingHom K) =
      (catalanSeries.map (Nat.castRingHom ℤ)).map (Int.castRingHom K) := by
    ext m
    simp
  have hmap : (catalanSeries.map (Nat.castRingHom K)) ^ q =
      ((catalanSeries.map (Nat.castRingHom ℤ)) ^ q).map (Int.castRingHom K) := by
    rw [hmap0, map_pow]
  rw [hmap, coeff_map]
  have hz := congrArg (Int.cast : ℤ → K) (two_mul_add_mul_coeff_catalanSeries_pow q n)
  push_cast at hz
  have hden : (2 * (n : K) + (q : K)) ≠ 0 := by exact_mod_cast (by omega : 2 * n + q ≠ 0)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination hz

end PowerSeries

namespace Nat

/-- Natural-number Carlitz convolution identity:
$$\sum_{k=0}^n \binom{2k + m}{k} C_{n - k} = \binom{2n + m + 1}{n}.$$ -/
theorem sum_range_choose_two_mul_add_mul_catalan (m n : ℕ) :
    ∑ k ∈ range (n + 1), (2 * k + m).choose k * catalan (n - k) =
      (2 * n + m + 1).choose n := by
  have hpow : PowerSeries.centralShiftedSeries (m + 1) =
      PowerSeries.centralShiftedSeries m * PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) := by
    rw [PowerSeries.centralShiftedSeries_eq_catalanSeries_pow_mul (m + 1),
      PowerSeries.centralShiftedSeries_eq_catalanSeries_pow_mul m, pow_succ]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hpow
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_centralShiftedSeries,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (PowerSeries.centralShiftedSeries m) *
        PowerSeries.coeff b (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)))] at hcoeff
  have hsum : ∑ k ∈ range (n + 1),
      PowerSeries.coeff k (PowerSeries.centralShiftedSeries m) *
        PowerSeries.coeff (n - k) (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)) =
      ∑ k ∈ range (n + 1), (((2 * k + m).choose k * catalan (n - k) : ℕ) : ℤ) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_centralShiftedSeries, PowerSeries.coeff_map,
      PowerSeries.catalanSeries_coeff]
    push_cast
    rfl
  rw [hsum] at hcoeff
  exact_mod_cast hcoeff.symm

end Nat

namespace Complex

/-- **Carlitz's convolution identity**: for all `x : ℂ` and `n : ℕ`,
$$\sum_{k=0}^n \binom{2k + x}{k} C_{n - k} = \binom{2n + x + 1}{n}.$$ -/
theorem sum_range_ringChoose_mul_catalan (x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), Ring.choose (2 * (k : ℂ) + x) k * (catalan (n - k) : ℂ) =
      Ring.choose (2 * (n : ℂ) + x + 1) n := by
  let p : Polynomial ℚ :=
    ∑ k ∈ range (n + 1),
      Ring.choose (2 * (k : Polynomial ℚ) + Polynomial.X) k * (catalan (n - k) : Polynomial ℚ)
  let q : Polynomial ℚ := Ring.choose (2 * (n : Polynomial ℚ) + Polynomial.X + 1) n
  have hpq : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq p q ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono fun y hy ↦ ?_
    rcases hy with ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hmap : ∀ (r : Polynomial ℚ) (k : ℕ),
        Polynomial.eval (m : ℚ) (Ring.choose r k) =
          Ring.choose (Polynomial.eval (m : ℚ) r) k :=
      fun r k ↦ Ring.map_choose (Polynomial.evalRingHom (m : ℚ)) r k
    change (Polynomial.evalRingHom (m : ℚ)) p = (Polynomial.evalRingHom (m : ℚ)) q
    simp only [p, q, map_sum, map_mul, map_natCast, Polynomial.coe_evalRingHom, hmap]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_one]
    have hcast1 : ∀ k : ℕ, (2 * (k : ℚ) + (m : ℚ)) = ((2 * k + m : ℕ) : ℚ) := fun k ↦ by
      push_cast; rfl
    have hcast2 : (2 * (n : ℚ) + (m : ℚ) + 1) = ((2 * n + m + 1 : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast2, Ring.choose_natCast]
    simp only [hcast1, Ring.choose_natCast]
    exact_mod_cast Nat.sum_range_choose_two_mul_add_mul_catalan m n
  have hev := congrArg (Polynomial.aeval x) hpq
  have hmapC : ∀ (r : Polynomial ℚ) (k : ℕ),
      Polynomial.aeval x (Ring.choose r k) = Ring.choose (Polynomial.aeval x r) k :=
    fun r k ↦ Ring.map_choose (Polynomial.aeval x).toRingHom r k
  simpa only [p, q, map_sum, map_mul, map_add, map_natCast, map_one, map_ofNat,
    Polynomial.aeval_X, hmapC] using hev

private lemma binomialSeries_half_eq_rescale_sqrtOneAddFour :
    _root_.PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      _root_.PowerSeries.rescale (4⁻¹ : ℚ)
        (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ)) := by
  let a : _root_.PowerSeries ℚ := _root_.PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  let b : _root_.PowerSeries ℚ :=
    _root_.PowerSeries.rescale (4⁻¹ : ℚ) (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ))
  have ha_sq : a ^ 2 = 1 + _root_.PowerSeries.X := by
    dsimp only [a]
    rw [sq, ← _root_.PowerSeries.binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      _root_.PowerSeries.binomialSeries_nat, pow_one]
  have hb_sq : b ^ 2 = 1 + _root_.PowerSeries.X := by
    calc
      b ^ 2 = _root_.PowerSeries.rescale (4⁻¹ : ℚ)
          ((TauCeti.sqrtOneAddFour ^ 2).map (Int.castRingHom ℚ)) := by
        dsimp only [b]; rw [← map_pow, ← map_pow]
      _ = _root_.PowerSeries.rescale (4⁻¹ : ℚ)
          ((1 + 4 * _root_.PowerSeries.X : _root_.PowerSeries ℤ).map (Int.castRingHom ℚ)) := by
        rw [TauCeti.sqrtOneAddFour_sq]
      _ = 1 + _root_.PowerSeries.X := by
        simp only [map_add, map_one, map_mul, map_ofNat, _root_.PowerSeries.map_X,
          _root_.PowerSeries.rescale_X]
        have h4 : _root_.PowerSeries.C (4 : ℚ) *
            (_root_.PowerSeries.C (4⁻¹ : ℚ) * _root_.PowerSeries.X) =
            _root_.PowerSeries.X := by
          rw [← mul_assoc, ← map_mul]
          norm_num
        rw [show (4 : _root_.PowerSeries ℚ) = _root_.PowerSeries.C 4 from by
          rw [← map_ofNat _root_.PowerSeries.C 4], h4]
  have ha_const : _root_.PowerSeries.constantCoeff a = 1 :=
    _root_.PowerSeries.binomialSeries_constantCoeff _
  have hb_const : _root_.PowerSeries.constantCoeff b = 1 := by
    dsimp only [b]
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_rescale,
      pow_zero, one_mul, _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.constantCoeff_sqrtOneAddFour,
      map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha_sq.trans hb_sq.symm) with h | h
  · exact h
  · exfalso
    have hc := congrArg _root_.PowerSeries.constantCoeff h
    rw [ha_const, map_neg, hb_const] at hc
    norm_num at hc

/-- Newton's half-integer Catalan convolution identity:
for all `x : ℂ` and `n : ℕ`,
$$\sum_{k=0}^n \frac{(-1)^k}{2^{2k}} \binom{x}{n - k} C_k =
  2\left(\binom{x + 1 / 2}{n + 1} - \binom{x}{n + 1}\right).$$ -/
theorem sum_range_neg_one_pow_ringChoose_mul_catalan (x : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k) *
        Ring.choose x (n - k) * (catalan k : ℂ) =
      2 * (Ring.choose (x + 1 / 2) (n + 1) - Ring.choose x (n + 1)) := by
  -- Step 1: Identify `2 * ((1 + X)^(1/2) - 1)` with `X` times the alternating Catalan series.
  let a : _root_.PowerSeries ℚ := _root_.PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  let b : _root_.PowerSeries ℚ :=
    _root_.PowerSeries.rescale (4⁻¹ : ℚ) (TauCeti.sqrtOneAddFour.map (Int.castRingHom ℚ))
  have hab : a = b := binomialSeries_half_eq_rescale_sqrtOneAddFour
  have hb_const : _root_.PowerSeries.constantCoeff b = 1 :=
    hab ▸ _root_.PowerSeries.binomialSeries_constantCoeff _
  let catAlt : _root_.PowerSeries ℚ :=
    _root_.PowerSeries.mk fun k : ℕ ↦ (-1 : ℚ) ^ k / ((2 : ℚ) ^ (2 * k)) * (catalan k : ℚ)
  have hdiff_half : 2 * (a - 1) = _root_.PowerSeries.X * catAlt := by
    ext k
    rw [hab, PowerSeries.coeff_two_mul, map_sub, _root_.PowerSeries.coeff_one]
    cases k with
    | zero =>
      rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, hb_const,
        _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_mul _root_.PowerSeries.constantCoeff, _root_.PowerSeries.constantCoeff_X, zero_mul]
      simp
    | succ k =>
      dsimp only [b, catAlt]
      rw [_root_.PowerSeries.coeff_succ_X_mul, _root_.PowerSeries.coeff_mk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
        _root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_map,
        TauCeti.coeff_succ_sqrtOneAddFour]
      have hpow : (4⁻¹ : ℚ) ^ (k + 1) = ((2 : ℚ) ^ (2 * k))⁻¹ / 4 := by
        rw [pow_succ, inv_pow, pow_mul]; norm_num; ring
      rw [hpow]
      simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, Int.coe_castRingHom,
        Int.cast_natCast, div_eq_mul_inv]
      ring
  -- Step 2: Lift equality from nonnegative integers `m : ℕ` to polynomials in `ℚ[X]`.
  let p : Polynomial ℚ :=
    ∑ k ∈ range (n + 1),
      Polynomial.C ((-1 : ℚ) ^ k / (2 : ℚ) ^ (2 * k) * (catalan k : ℚ)) *
        Ring.choose Polynomial.X (n - k)
  let q : Polynomial ℚ :=
    2 * (Ring.choose (Polynomial.X + Polynomial.C (1 / 2 : ℚ)) (n + 1) -
      Ring.choose Polynomial.X (n + 1))
  have hpq : p = q := by
    refine Polynomial.eq_of_infinite_eval_eq p q ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono fun y hy ↦ ?_
    rcases hy with ⟨m, rfl⟩
    have hmul := congrArg (· * _root_.PowerSeries.binomialSeries ℚ (m : ℚ)) hdiff_half
    have hlhs : 2 * (a - 1) * _root_.PowerSeries.binomialSeries ℚ (m : ℚ) =
        2 * (_root_.PowerSeries.binomialSeries ℚ ((m : ℚ) + 1 / 2) -
          _root_.PowerSeries.binomialSeries ℚ (m : ℚ)) := by
      dsimp only [a]
      rw [mul_assoc, sub_mul, one_mul, ← _root_.PowerSeries.binomialSeries_add,
        add_comm (1 / 2 : ℚ)]
    have hrhs : _root_.PowerSeries.X * catAlt * _root_.PowerSeries.binomialSeries ℚ (m : ℚ) =
        _root_.PowerSeries.X * (catAlt * _root_.PowerSeries.binomialSeries ℚ (m : ℚ)) := by ring
    rw [hlhs, hrhs] at hmul
    have hcoeff := congrArg (_root_.PowerSeries.coeff (n + 1)) hmul
    rw [PowerSeries.coeff_two_mul, map_sub, _root_.PowerSeries.binomialSeries_coeff,
      _root_.PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      _root_.PowerSeries.coeff_succ_X_mul, _root_.PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        _root_.PowerSeries.coeff i catAlt *
          _root_.PowerSeries.coeff j (_root_.PowerSeries.binomialSeries ℚ (m : ℚ))),
      Nat.succ_eq_add_one] at hcoeff
    have heval_p : Polynomial.eval (m : ℚ) p =
        ∑ k ∈ range (n + 1),
          _root_.PowerSeries.coeff k catAlt *
            _root_.PowerSeries.coeff (n - k) (_root_.PowerSeries.binomialSeries ℚ (m : ℚ)) := by
      change (Polynomial.evalRingHom (m : ℚ)) p = _
      dsimp only [p, catAlt]
      simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Ring.map_choose (Polynomial.evalRingHom (m : ℚ)), Polynomial.eval_X,
        _root_.PowerSeries.coeff_mk, _root_.PowerSeries.binomialSeries_coeff, smul_eq_mul,
        mul_one]
    have heval_q : Polynomial.eval (m : ℚ) q =
        2 * (Ring.choose ((m : ℚ) + 1 / 2) (n + 1) - Ring.choose (m : ℚ) (n + 1)) := by
      change (Polynomial.evalRingHom (m : ℚ)) q = _
      simp only [q, map_mul, map_ofNat, map_sub, map_add, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Ring.map_choose (Polynomial.evalRingHom (m : ℚ)), Polynomial.eval_X]
    simp only [Set.mem_ofPred_eq]
    rw [heval_p, heval_q, ← hcoeff]
  -- Step 3: Specialize the polynomial identity to `x : ℂ`.
  have hev := congrArg (Polynomial.aeval x) hpq
  have hmapC : ∀ (r : Polynomial ℚ) (k : ℕ),
      Polynomial.aeval x (Ring.choose r k) = Ring.choose (Polynomial.aeval x r) k :=
    fun r k ↦ Ring.map_choose (Polynomial.aeval x).toRingHom r k
  have lhs_eq :
      Polynomial.aeval x p =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (2 : ℂ) ^ (2 * k) *
          Ring.choose x (n - k) * (catalan k : ℂ) := by
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, hmapC, Polynomial.aeval_X]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
    push_cast
    ring
  have rhs_eq :
      Polynomial.aeval x q = 2 * (Ring.choose (x + 1 / 2) (n + 1) - Ring.choose x (n + 1)) := by
    simp only [q, map_mul, map_ofNat, map_sub, hmapC, map_add, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
    push_cast
    rfl
  rw [← lhs_eq, ← rhs_eq, hev]

private lemma ringChoose_succ_complex (r : ℂ) (k : ℕ) :
    Ring.choose r (k + 1) = (r - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose r k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (k + 1)
  have h0 := Ring.descPochhammer_eq_factorial_smul_choose r k
  rw [nsmul_eq_mul, Nat.factorial_succ, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
    nsmul_one, h0, nsmul_eq_mul] at h1
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  push_cast at h1
  rw [div_mul_eq_mul_div, eq_div_iff hk1_ne]
  exact mul_left_cancel₀ hk_ne (by linear_combination -h1)

/-- Algebraic factorization connecting `Ring.choose (x + 1 / 2) (n + 1)` and
`Ring.choose (2 * x + 1) (2 * n + 2)` without division:
$$2 \binom{x + 1/2}{n + 1} \binom{x}{n + 1} =
  \frac{2n + 1}{2^{2n}} \binom{2x + 1}{2n + 2} C_n.$$ -/
theorem two_mul_ringChoose_add_half_mul_ringChoose (x : ℂ) (n : ℕ) :
    2 * Ring.choose (x + 1 / 2) (n + 1) * Ring.choose x (n + 1) =
      (2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
        Ring.choose (2 * x + 1) (2 * n + 2) * (catalan n : ℂ) := by
  induction n with
  | zero =>
    rw [zero_add, mul_zero, pow_zero, div_one, Nat.cast_zero, mul_zero, zero_add, catalan_zero,
      Nat.cast_one, mul_one, Ring.choose_one_right, Ring.choose_one_right]
    have h2 : Ring.choose (2 * x + 1) 2 = (2 * x + 1) * (2 * x) / 2 := by
      rw [ringChoose_succ_complex, Ring.choose_one_right]
      push_cast; ring
    rw [h2]
    ring
  | succ n ih =>
    have hrec : ((n : ℂ) + 2) * (catalan (n + 1) : ℂ) =
        2 * (2 * (n : ℂ) + 1) * (catalan n : ℂ) := by
      have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.add_two_mul_catalan_succ n)
      push_cast at h
      exact h
    rw [ringChoose_succ_complex (x + 1 / 2) (n + 1), ringChoose_succ_complex x (n + 1),
      show 2 * (n + 1) + 2 = (2 * n + 2 + 1) + 1 by omega,
      ringChoose_succ_complex (2 * x + 1) (2 * n + 2 + 1),
      ringChoose_succ_complex (2 * x + 1) (2 * n + 2)]
    have hn2 : ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have hn2' : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    have h2n3 : ((2 * n + 2 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 3 ≠ 0 by omega)
    have h2n4 : ((2 * n + 2 + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show 2 * n + 4 ≠ 0 by omega)
    have hpow : (2 : ℂ) ^ (2 * (n + 1)) = 4 * (2 : ℂ) ^ (2 * n) := by
      rw [mul_add, pow_add]; ring
    have h2pow : (2 : ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hcat : (catalan (n + 1) : ℂ) =
        2 * (2 * (n : ℂ) + 1) * (catalan n : ℂ) / ((n : ℂ) + 2) := by
      rw [eq_div_iff hn2', mul_comm]; exact hrec
    calc
      2 * ((x + 1 / 2 - ((n + 1 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ) + 1) *
          Ring.choose (x + 1 / 2) (n + 1)) *
          ((x - ((n + 1 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ) + 1) * Ring.choose x (n + 1))
        = (2 * Ring.choose (x + 1 / 2) (n + 1) * Ring.choose x (n + 1)) *
            ((x + 1 / 2 - ((n + 1 : ℕ) : ℂ)) * (x - ((n + 1 : ℕ) : ℂ))) /
              ((((n + 1 : ℕ) : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) + 1)) := by
          field_simp [hn2]
      _ = ((2 * (n : ℂ) + 1) / (2 : ℂ) ^ (2 * n) *
            Ring.choose (2 * x + 1) (2 * n + 2) * (catalan n : ℂ)) *
            ((x + 1 / 2 - ((n + 1 : ℕ) : ℂ)) * (x - ((n + 1 : ℕ) : ℂ))) /
              ((((n + 1 : ℕ) : ℂ) + 1) * (((n + 1 : ℕ) : ℂ) + 1)) := by
          rw [ih]
      _ = (2 * ((n + 1 : ℕ) : ℂ) + 1) / (2 : ℂ) ^ (2 * (n + 1)) *
            ((2 * x + 1 - ((2 * n + 2 + 1 : ℕ) : ℂ)) / (((2 * n + 2 + 1 : ℕ) : ℂ) + 1) *
              ((2 * x + 1 - ((2 * n + 2 : ℕ) : ℂ)) / (((2 * n + 2 : ℕ) : ℂ) + 1) *
                Ring.choose (2 * x + 1) (2 * n + 2))) *
            (catalan (n + 1) : ℂ) := by
          rw [hpow, hcat]
          field_simp [hn2, hn2', h2n3, h2n4, h2pow]
          push_cast
          ring

end Complex

end PaperLib
