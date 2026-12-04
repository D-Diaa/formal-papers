module

public import PaperLib.Computability.Circuit.ProbabilisticDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePhase
public import CslibFrontier.Foundations.Combinatorics.CentralBinomial

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smolensky and Threshold Probabilistic Degree Lower Bounds

Proves central-binomial and lower-tail bounds together with Smolensky's root-of-unity substitution
lower bounds on probabilistic polynomial degree for Majority, modular counting, and general
threshold Boolean functions over arbitrary fields:

## Main definitions

* `PaperLib.BooleanCube.modResFun`: modular counting function `MOD_n^{b, i}(x) = (|x| ≡ i mod b)`.

## Main results

* `PaperLib.BooleanCube.choose_half_ge_two_pow_div`: `C(n, ⌊n / 2⌋) ≥ 2^n / (2 √n)` for all
  `n ≥ 1`.
* `PaperLib.BooleanCube.choose_half_sub_ratio_bounds`: two-sided Gaussian exponential bounds on
  `C(n, ⌊n / 2⌋ - s) / C(n, ⌊n / 2⌋ - r)` for `0 ≤ r ≤ s ≤ n / 4`.
* `PaperLib.BooleanCube.smolensky_probDegree_majority`: Smolensky's `Ω(√(n log(1 / ε)))`
  probabilistic degree lower bound for `Maj_n` over any field.
* `PaperLib.BooleanCube.smolensky_probDegree_mod`: Smolensky's `Ω(√(n log(1 / (b ε))))`
  probabilistic degree lower bound for `MOD_n^{b, i}` over any field of characteristic `0` or
  coprime to `b`.
* `PaperLib.BooleanCube.probDegree_threshold_lower`: the `Ω(√(min(t, n + 1 - t) log(1 / ε)) +
  log(1 / ε))` probabilistic degree lower bound for `Thr_n^t` over any field.

## References

* R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*,
  STOC 1987, pp. 77–82, DOI: `10.1145/28395.28404`.
* R. Smolensky, *On representations by low-degree polynomials*, FOCS 1993, pp. 130–138,
  DOI: `10.1109/SFCS.1993.366874`.
* S. Srinivasan, U. Tripathi, and S. Venkitesh, *Probabilistic degree of symmetric Boolean
  functions*, RANDOM 2021, LIPIcs 207, 45:1–45:17, DOI: `10.4230/LIPIcs.APPROX/RANDOM.2021.45`.
-/

public section

namespace PaperLib

namespace BooleanCube

open Finset Real MvPolynomial Cslib Cslib.BitString
open scoped BigOperators

/-! ### Central binomial estimates and Smolensky–Szegedy–STV lower bounds -/

section BinomialBounds

/-- **Central binomial lower bound**: for every `n ≥ 1`, `2^n / (2 * √n) ≤ C(n, ⌊n / 2⌋)`. -/
theorem choose_half_ge_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (2 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  have heven : ∀ k ≥ 1, 16 ^ k ≤ (2 * k).choose k ^ 2 * (4 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hrec : (2 * (k + 1)).choose (k + 1) * (k + 1) =
            2 * (2 * k + 1) * (2 * k).choose k := by
          have h1 : (2 * k + 2).choose (k + 1) * (k + 1) =
              (2 * k + 1).choose k * (2 * k + 2) := by
            have hpas : (2 * k + 2).choose (k + 1) =
                (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := Nat.choose_succ_succ _ _
            have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
              have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
              rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
            rw [hpas, hsym]; ring
          have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
            have hpas : (2 * k + 1).choose (k + 1) =
                (2 * k).choose k + (2 * k).choose (k + 1) := Nat.choose_succ_succ _ _
            have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
              have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
              rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
            have hr := Nat.choose_succ_right_eq (2 * k) k
            rw [show 2 * k - k = k by omega] at hr
            nlinarith
          have hmul : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k + 1) =
              2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by
            have heq2 : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [heq2, h1]
            calc (2 * k + 1).choose k * (2 * k + 2) * (k + 1)
                = 2 * (k + 1) * ((2 * k + 1).choose k * (k + 1)) := by ring
              _ = 2 * (k + 1) * ((2 * k).choose k * (2 * k + 1)) := by rw [h2]
              _ = 2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul
        have hsq : (k + 1) ^ 2 * (16 ^ (k + 1)) ≤
            (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (4 * (k + 1))) := by
          calc (k + 1) ^ 2 * 16 ^ (k + 1)
              = 16 * (k + 1) ^ 2 * 16 ^ k := by rw [pow_succ]; ring
            _ ≤ 16 * (k + 1) ^ 2 * ((2 * k).choose k ^ 2 * (4 * k)) :=
                Nat.mul_le_mul_left _ ih
            _ = 16 * (4 * k * (k + 1)) * (k + 1) * (2 * k).choose k ^ 2 := by ring
            _ ≤ 16 * (2 * k + 1) ^ 2 * (k + 1) * (2 * k).choose k ^ 2 := by
                have : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 this))
            _ = (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 * (4 * (k + 1)) := by ring
            _ = ((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2 * (4 * (k + 1)) := by rw [← hrec]
            _ = (k + 1) ^ 2 * ((2 * (k + 1)).choose (k + 1) ^ 2 * (4 * (k + 1))) := by ring
        exact Nat.le_of_mul_le_mul_left hsq (by positivity)
  have hsq_nat : (2 ^ n) ^ 2 ≤ n.choose (n / 2) ^ 2 * (4 * n) := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have h16 : (2 ^ (2 * k)) ^ 2 = 16 ^ k := by
        rw [← pow_mul, show 2 * k * 2 = 4 * k by ring, pow_mul]; norm_num
      have hdiv : 2 * k / 2 = k := by omega
      rw [h16, hdiv]
      exact (heven k hk).trans (Nat.mul_le_mul_left _ (by omega))
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv]
      have hdouble : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
        have hpas : (2 * k + 2).choose (k + 1) =
            (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := Nat.choose_succ_succ _ _
        have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          rwa [show 2 * k + 1 - k = k + 1 by omega] at hs
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, hpas, hsym, ← two_mul]
      have hk1 := heven (k + 1) (Nat.succ_pos k)
      rw [hdouble] at hk1
      have hpow : 4 * (2 ^ (2 * k + 1)) ^ 2 = 16 ^ (k + 1) := by
        calc 4 * (2 ^ (2 * k + 1)) ^ 2
            = 2 ^ 2 * 2 ^ ((2 * k + 1) * 2) := by rw [← pow_mul]; norm_num
          _ = 2 ^ (4 * (k + 1)) := by rw [← pow_add]; congr 1; omega
          _ = (2 ^ 4) ^ (k + 1) := pow_mul 2 4 (k + 1)
          _ = 16 ^ (k + 1) := by norm_num
      have h4 : 4 * (2 ^ (2 * k + 1)) ^ 2 ≤
          4 * ((2 * k + 1).choose k ^ 2 * (4 * (k + 1))) := by
        rw [hpow]; linarith
      have hle1 := Nat.le_of_mul_le_mul_left h4 (by norm_num)
      exact hle1.trans (Nat.mul_le_mul_left _ (by omega))
  have hsqrt_pos : 0 < 2 * Real.sqrt n := by positivity
  rw [div_le_iff₀ hsqrt_pos]
  have hsq_real : ((2 : ℝ) ^ n) ^ 2 ≤ ((n.choose (n / 2) : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num
    have hcast : ((2 : ℝ) ^ n) ^ 2 ≤ (n.choose (n / 2) : ℝ) ^ 2 * (4 * (n : ℝ)) := by
      exact_mod_cast hsq_nat
    linarith
  exact le_of_sq_le_sq hsq_real (by positivity)

/-- **Gaussian ratio bounds for near-central binomial coefficients**: for all `n, r, s : ℕ` with
`r ≤ s` and `4 * s ≤ n`,
`exp (-8 * s * (s - r) / n) ≤ C(n, ⌊n/2⌋ - s) / C(n, ⌊n/2⌋ - r) ≤ exp (-2 * r * (s - r) / n)`. -/
theorem choose_half_sub_ratio_bounds {n r s : ℕ} (hrs : r ≤ s) (hsn : 4 * s ≤ n) :
    Real.exp (-8 * (s : ℝ) * ((s : ℝ) - r) / n) ≤
      (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2 - r) : ℝ) ∧
    (n.choose (n / 2 - s) : ℝ) / (n.choose (n / 2 - r) : ℝ) ≤
      Real.exp (-2 * (r : ℝ) * ((s : ℝ) - r) / n) := by
  by_cases hn0 : n = 0
  · have hs0 : s = 0 := by omega
    have hr0 : r = 0 := by omega
    simp [hn0, hs0, hr0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  -- Step inequality `1 - u ≥ exp (-2 * u)` for `u ∈ [0, 1 / 2]`.
  have hone_sub_ge_exp : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.exp (-2 * u) ≤ 1 - u := by
    intro u hu0 hu1
    rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_iff₀ (Real.exp_pos _)]
    have hexp2 : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
      push_cast at h
      linarith
    have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by
      have : (1 - u) * (1 + 2 * u + 2 * u ^ 2) - 1 = u * (1 - 2 * u ^ 2) := by ring
      nlinarith
    nlinarith
  -- Single-step binomial ratio `(n.choose (m - j - 1)) / (n.choose (m - j)) = (m - j) / (n - m + j
  -- + 1)`.
  set m := n / 2
  have hstep_eq : ∀ j < s, (n.choose (m - (j + 1)) : ℝ) / (n.choose (m - j) : ℝ) =
      ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := by
    intro j hjs
    have hmj_pos : 1 ≤ m - j := by omega
    have hmj_le : m - j ≤ n := by omega
    have hid := Nat.choose_succ_right_eq n (m - (j + 1))
    have h1 : m - (j + 1) + 1 = m - j := by omega
    have h2 : n - (m - (j + 1)) = n - m + j + 1 := by omega
    rw [h1, h2] at hid
    have hch_pos : (0 : ℝ) < (n.choose (m - j) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hmj_le)
    have hden_pos : (0 : ℝ) < ((n - m + j + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_div_iff hch_pos.ne' hden_pos.ne']
    have hcast : (n.choose (m - (j + 1)) : ℝ) * ((n - m + j + 1 : ℕ) : ℝ) =
        (n.choose (m - j) : ℝ) * ((m - j : ℕ) : ℝ) := by exact_mod_cast hid.symm
    linarith
  have hstep_ub : ∀ j, r ≤ j → j < s →
      (n.choose (m - (j + 1)) : ℝ) / (n.choose (m - j) : ℝ) ≤
        Real.exp (-2 * (r : ℝ) / n) := by
    intro j hrj hjs
    rw [hstep_eq j hjs]
    have hmj : ((m - j : ℕ) : ℝ) ≤ (n : ℝ) / 2 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * m ≤ n := by omega
        have hc : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hrj_r : (r : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hrj
      linarith
    have hden : (n : ℝ) / 2 + (r : ℝ) ≤ ((n - m + j + 1 : ℕ) : ℝ) := by
      push_cast
      rw [Nat.cast_sub (show m ≤ n by omega)]
      have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
        have hc : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
        linarith
      have hrj_r : (r : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hrj
      linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) / 2 + (r : ℝ) := by positivity
    have h1 : ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) ≤
        ((n : ℝ) / 2 - r) / ((n : ℝ) / 2 + r) := by
      calc ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ)
          ≤ ((n : ℝ) / 2 - r) / ((n - m + j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hmj (by positivity)
        _ ≤ ((n : ℝ) / 2 - r) / ((n : ℝ) / 2 + r) :=
            div_le_div_of_nonneg_left
              (by
                have hc : (4 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * r ≤ n)
                linarith)
              hden_pos hden
    have h2 : ((n : ℝ) / 2 - r) / ((n : ℝ) / 2 + r) ≤ 1 - 2 * (r : ℝ) / n := by
      rw [div_le_iff₀ hden_pos]
      have : (1 - 2 * (r : ℝ) / n) * ((n : ℝ) / 2 + r) =
          ((n : ℝ) / 2 - r) + (r : ℝ) - 2 * (r : ℝ) ^ 2 / n := by field_simp; ring
      rw [this]
      have hr_le : 2 * (r : ℝ) ≤ n := by
        have hc : (4 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * r ≤ n)
        linarith
      have hsq : 2 * (r : ℝ) ^ 2 / n ≤ r := by
        rw [div_le_iff₀ hn_pos_r]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      linarith
    have h3 : 1 - 2 * (r : ℝ) / n ≤ Real.exp (-2 * (r : ℝ) / n) := by
      have h := add_one_le_exp (-(2 * (r : ℝ) / n))
      rw [show -2 * (r : ℝ) / n = -(2 * (r : ℝ) / n) by ring]
      linarith
    exact (h1.trans h2).trans h3
  have hstep_lb : ∀ j, r ≤ j → j < s →
      Real.exp (-8 * (s : ℝ) / n) ≤
        (n.choose (m - (j + 1)) : ℝ) / (n.choose (m - j) : ℝ) := by
    intro j _ hjs
    rw [hstep_eq j hjs]
    set c : ℕ := n - m
    have hc_ge : (n : ℝ) / 2 ≤ (c : ℝ) := by
      have : n ≤ 2 * c := by omega
      have hcast : (n : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast this
      linarith
    have hnum_ge : c - s ≤ m - j := by omega
    have hden_le : n - m + j + 1 ≤ c + s := by omega
    have hfrac1 : ((c - s : ℕ) : ℝ) / ((c + s : ℕ) : ℝ) ≤
        ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := by
      calc ((c - s : ℕ) : ℝ) / ((c + s : ℕ) : ℝ)
          ≤ ((c - s : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (Nat.cast_le.mpr hden_le)
        _ ≤ ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum_ge) (by positivity)
    set u : ℝ := 2 * (s : ℝ) / n
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by
      simp only [u]
      rw [div_le_iff₀ hn_pos_r]
      have hcast : (4 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
      linarith
    have hfrac2 : (1 - u) / (1 + u) ≤ ((c - s : ℕ) : ℝ) / ((c + s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : s ≤ c), Nat.cast_add,
        div_le_div_iff₀ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) s])]
      have hsu : (s : ℝ) = u * (n : ℝ) / 2 := by simp only [u]; field_simp
      rw [hsu]
      have : (1 - u) * ((c : ℝ) + u * n / 2) =
          (c : ℝ) - u * c + u * n / 2 - u ^ 2 * n / 2 := by ring
      have : ((c : ℝ) - u * n / 2) * (1 + u) =
          (c : ℝ) + u * c - u * n / 2 - u ^ 2 * n / 2 := by ring
      nlinarith
    have hfrac3 : (1 - u) ^ 2 ≤ (1 - u) / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg u]
    have hfrac4 : Real.exp (-8 * (s : ℝ) / n) ≤ (1 - u) ^ 2 := by
      have he : Real.exp (-2 * u) ≤ 1 - u := hone_sub_ge_exp u hu0 hu1
      have hsq := pow_le_pow_left₀ (Real.exp_pos _).le he 2
      rw [← Real.exp_nat_mul] at hsq
      refine (le_of_eq ?_).trans hsq
      congr 1
      simp only [u]; push_cast; ring
    exact hfrac4.trans (hfrac3.trans (hfrac2.trans hfrac1))
  -- Telescope from `r` up to `s` by induction on `k ≤ s - r`.
  have htel : ∀ k, r + k ≤ s →
      Real.exp (-8 * (s : ℝ) * (((r + k : ℕ) : ℝ) - r) / n) ≤
        (n.choose (m - (r + k)) : ℝ) / (n.choose (m - r) : ℝ) ∧
      (n.choose (m - (r + k)) : ℝ) / (n.choose (m - r) : ℝ) ≤
        Real.exp (-2 * (r : ℝ) * (((r + k : ℕ) : ℝ) - r) / n) := by
    intro k
    induction k with
    | zero =>
        intro _
        have hpos : (n.choose (m - r) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        simp [hpos]
    | succ k ih =>
        intro hrks
        rcases ih (by omega) with ⟨hih1, hih2⟩
        have hne : (n.choose (m - (r + k)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hprod : (n.choose (m - (r + (k + 1))) : ℝ) / (n.choose (m - r) : ℝ) =
            ((n.choose (m - (r + k)) : ℝ) / (n.choose (m - r) : ℝ)) *
            ((n.choose (m - (r + k + 1)) : ℝ) / (n.choose (m - (r + k)) : ℝ)) := by
          rw [show r + (k + 1) = r + k + 1 by omega]; field_simp
        rw [hprod]
        constructor
        · calc Real.exp (-8 * (s : ℝ) * (((r + (k + 1) : ℕ) : ℝ) - r) / n)
              = Real.exp (-8 * (s : ℝ) * (((r + k : ℕ) : ℝ) - r) / n) *
                Real.exp (-8 * (s : ℝ) / n) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
            _ ≤ ((n.choose (m - (r + k)) : ℝ) / (n.choose (m - r) : ℝ)) *
                ((n.choose (m - (r + k + 1)) : ℝ) / (n.choose (m - (r + k)) : ℝ)) :=
                mul_le_mul hih1 (hstep_lb (r + k) (by omega) (by omega))
                  (Real.exp_pos _).le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        · calc ((n.choose (m - (r + k)) : ℝ) / (n.choose (m - r) : ℝ)) *
                ((n.choose (m - (r + k + 1)) : ℝ) / (n.choose (m - (r + k)) : ℝ))
              ≤ Real.exp (-2 * (r : ℝ) * (((r + k : ℕ) : ℝ) - r) / n) *
                Real.exp (-2 * (r : ℝ) / n) :=
                mul_le_mul hih2 (hstep_ub (r + k) (by omega) (by omega))
                  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
            _ = Real.exp (-2 * (r : ℝ) * (((r + (k + 1) : ℕ) : ℝ) - r) / n) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
  simpa [Nat.add_sub_of_le hrs] using htel (s - r) (by omega)

-- Lower binomial tail exceeds `3 * δ * 2^n` whenever `t ≤ (1/20) √(n log(1/δ))` and `δ ≤ 3^(-8)`.
private lemma three_mul_lt_lower_binomial_tail {n t : ℕ} {δ : ℝ}
    (hn : 400 ≤ n) (hδ_lo : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ δ) (hδ_hi : δ ≤ (1 / 3 : ℝ) ^ 8)
    (ht : (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ))) :
    3 * δ * (2 : ℝ) ^ n < ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hδ_lo
  have hlogδ_le : Real.log (1 / δ) ≤ (n : ℝ) / 25 := by
    have h1 : 1 / δ ≤ (2 : ℝ) ^ ((n : ℝ) / 25) := by
      rw [div_le_iff₀ hδ_pos]
      have h2 := mul_le_mul_of_nonneg_right hδ_lo (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤
        2) ((n : ℝ) / 25))
      rwa [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(n : ℝ) / 25 + (n : ℝ) / 25 = 0 by ring, Real.rpow_zero, mul_comm] at h2
    calc Real.log (1 / δ) ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) / 25)) :=
          Real.log_le_log (one_div_pos.mpr hδ_pos) h1
      _ = (n : ℝ) / 25 * Real.log 2 := Real.log_rpow (by norm_num) _
      _ ≤ (n : ℝ) / 25 * 1 := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_two_lt_d9]) (by positivity)
      _ = (n : ℝ) / 25 := mul_one _
  have hlogδ_ge : 8 < Real.log (1 / δ) := by
    have h6561 : (6561 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have : (1 / 3 : ℝ) ^ 8 = 1 / 6561 := by norm_num
      linarith
    have hexp8 : Real.exp 8 < 6561 := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h8 : Real.exp 1 ^ 8 < (2.72 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at h8
      norm_num at h8
      linarith
    exact (Real.lt_log_iff_exp_lt (one_div_pos.mpr hδ_pos)).mpr (hexp8.trans_le h6561)
  have ht_le_n : (t : ℝ) ≤ (n : ℝ) / 100 := by
    calc (t : ℝ) ≤ (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * ((n : ℝ) / 25)) :=
          ht.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlogδ_le (Nat.cast_nonneg n)))
            (by norm_num))
      _ = (1 / 20 : ℝ) * ((n : ℝ) / 5) := by
          rw [show (n : ℝ) * ((n : ℝ) / 25) = ((n : ℝ) / 5) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      _ = (n : ℝ) / 100 := by ring
  have hsqrtn_ge : 20 ≤ Real.sqrt n := by
    rw [show (20 : ℝ) = Real.sqrt 400 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let r : ℕ := Nat.ceil (Real.sqrt n / 4)
  have hr_ge : Real.sqrt n / 4 ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ Real.sqrt n / 3 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt n / 4 by positivity)
    linarith
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) / 60 := by
    have hsn : Real.sqrt n * 20 ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrtn_ge (Real.sqrt_nonneg n)
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at this
    linarith
  set s : ℕ := t + r
  have h4s : 4 * s ≤ n := by
    have hsr : 4 * ((s : ℝ)) ≤ (n : ℝ) := by simp only [s]; push_cast; linarith
    exact_mod_cast hsr
  have hblock : (r : ℝ) * (n.choose (n / 2 - s) : ℝ) ≤
      ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
    have hsub : Ico (n / 2 - s + 1) (n / 2 - t + 1) ⊆ range (n / 2 - t + 1) :=
      fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2
    have hcard_ico : #(Ico (n / 2 - s + 1) (n / 2 - t + 1)) = r := by
      rw [Nat.card_Ico]; omega
    calc (r : ℝ) * (n.choose (n / 2 - s) : ℝ)
        = ∑ _j ∈ Ico (n / 2 - s + 1) (n / 2 - t + 1), (n.choose (n / 2 - s) : ℝ) := by
          rw [sum_const, hcard_ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Ico (n / 2 - s + 1) (n / 2 - t + 1), (n.choose j : ℝ) :=
          sum_le_sum fun j hj ↦ Nat.cast_le.mpr
            (Cslib.choose_le_choose_of_le_of_le_half (by have := (mem_Ico.mp hj).1; omega)
              (by have := (mem_Ico.mp hj).2; omega))
      _ ≤ ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have hratio := (choose_half_sub_ratio_bounds (r := 0) (s := s) (Nat.zero_le s) h4s).1
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at hratio
  have hch_mid_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_s : Real.exp (-8 * (s : ℝ) ^ 2 / n) * (n.choose (n / 2) : ℝ) ≤
      (n.choose (n / 2 - s) : ℝ) := by
    rw [le_div_iff₀ hch_mid_pos] at hratio
    simpa [sq, mul_assoc, div_mul_eq_mul_div] using hratio
  have hmid := choose_half_ge_two_pow_div (show 1 ≤ n by omega)
  have hsqrtn_pos : 0 < Real.sqrt n := by linarith
  have htail_ge : (1 / 8 : ℝ) * Real.exp (-8 * (s : ℝ) ^ 2 / n) * (2 : ℝ) ^ n ≤
      ∑ j ∈ range (n / 2 - t + 1), (n.choose j : ℝ) := by
    refine le_trans ?_ hblock
    calc (1 / 8 : ℝ) * Real.exp (-8 * (s : ℝ) ^ 2 / n) * (2 : ℝ) ^ n
        = (Real.sqrt n / 4) * (Real.exp (-8 * (s : ℝ) ^ 2 / n) * ((2 : ℝ) ^ n / (2 * Real.sqrt n)))
          := by
          field_simp; ring
      _ ≤ (r : ℝ) * (n.choose (n / 2 - s) : ℝ) :=
          mul_le_mul hr_ge
            ((mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le).trans hch_s)
            (by positivity) (Nat.cast_nonneg r)
  have hexp_bound : 8 * (s : ℝ) ^ 2 / n ≤ (1 / 25 : ℝ) * Real.log (1 / δ) + 2 := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq_s : (s : ℝ) ^ 2 ≤ 2 * (t : ℝ) ^ 2 + 2 * (r : ℝ) ^ 2 := by
      simp only [s]; push_cast
      nlinarith [sq_nonneg ((t : ℝ) - r)]
    have ht2 : (t : ℝ) ^ 2 ≤ (1 / 400 : ℝ) * ((n : ℝ) * Real.log (1 / δ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), show (1 / 20 : ℝ) ^ 2 = 1 / 400 by norm_num] at h1
    have hr2 : (r : ℝ) ^ 2 ≤ (n : ℝ) / 9 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
      rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), show (3 : ℝ) ^ 2 = 9 by norm_num] at h1
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have h3δ_lt : 3 * δ < (1 / 8 : ℝ) * Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) := by
    have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), inv_div, div_one]
    conv_lhs => rw [hδ_eq]
    have h24 : (24 : ℝ) < Real.exp 4 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
    have hmul : 24 * Real.exp (-Real.log (1 / δ)) <
        Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) := by
      calc 24 * Real.exp (-Real.log (1 / δ))
          < Real.exp 4 * Real.exp (-Real.log (1 / δ)) :=
            mul_lt_mul_of_pos_right h24 (Real.exp_pos _)
        _ = Real.exp (4 - Real.log (1 / δ)) := (Real.exp_add _ _).symm
        _ < Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) :=
            Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp_ge : Real.exp (-((1 / 25 : ℝ) * Real.log (1 / δ) + 2)) ≤
      Real.exp (-8 * (s : ℝ) ^ 2 / n) :=
    Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith)
  refine lt_of_lt_of_le ?_ htail_ge
  exact mul_lt_mul_of_pos_right
    (h3δ_lt.trans_le (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))) (by positivity)

/-- **Smolensky's probabilistic-degree lower bound for Majority**
(Szegedy 1989; Smolensky 1993): there is an absolute constant `c > 0` (`c = 1 / 100000`) such that
for every field `K`, every `n ≥ 1`, and every `ε ∈ [2^(-n), 1 / 3]` (in particular every
`ε ∈ (2^(-n), 1 / 5)`), `(1 / 100000) * √(n * log(1 / ε)) ≤ probDegree K ε (strictMajority n)`. -/
theorem smolensky_probDegree_majority (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / 100000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
      (probDegree K ε (strictMajority n) : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  -- Handle `n < 400` directly from non-constancy of `strictMajority n`.
  by_cases hn400 : n < 400
  · have hne : strictMajority n (fun _ ↦ false) ≠ strictMajority n (fun _ ↦ true) := by
      have hf : strictMajority n (fun _ ↦ false) = false := by
        rw [strictMajority_eq_false_iff]; simp [weight]
      have ht : strictMajority n (fun _ ↦ true) = true := by
        rw [strictMajority_eq_true_iff]; simp [weight]; omega
      rw [hf, ht]; decide
    have h1 : 1 ≤ probDegree K ε (strictMajority n) :=
      one_le_probDegree_of_ne hε_pos.le (by linarith) hne
    have hlog_le : Real.log (1 / ε) ≤ (n : ℝ) := by
      have h2n : 1 / ε ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hε_pos]
        have := mul_le_mul_of_nonneg_right hε_lo (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity)
        rwa [one_div_mul_cancel (by positivity), mul_comm] at this
      calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ n) :=
            Real.log_le_log (one_div_pos.mpr hε_pos) h2n
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9])
            (Nat.cast_nonneg n)
        _ = (n : ℝ) := mul_one _
    have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤ 400 := by
      have hnn : (n : ℝ) ≤ 400 := by exact_mod_cast hn400.le
      calc Real.sqrt ((n : ℝ) * Real.log (1 / ε))
          ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n))
        _ = (n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg n)
        _ ≤ 400 := hnn
    have h1r : (1 : ℝ) ≤ (probDegree K ε (strictMajority n) : ℝ) := by exact_mod_cast h1
    linarith
  push Not at hn400
  -- Core lower bound for `ε ∈ [2^(-n / 200), 1 / 3]`, then deduce `ε ∈ [2^(-n), 2^(-n / 200))` by
  -- monotonicity.
  have hcore : ∀ ε' : ℝ, (2 : ℝ) ^ (-(n : ℝ) / 200) ≤ ε' → ε' ≤ 1 / 3 →
      (1 / 5040 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ε')) ≤
        (probDegree K ε' (strictMajority n) : ℝ) := by
    intro ε' hlo' hhi'
    have hε'_pos : 0 < ε' := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlo'
    set δ : ℝ := ε' ^ 8
    have hδ_pos : 0 < δ := pow_pos hε'_pos 8
    have hδε' : δ < ε' := by
      have : ε' ^ 7 < 1 := pow_lt_one₀ hε'_pos.le (by linarith) (by norm_num)
      calc ε' ^ 8 = ε' * ε' ^ 7 := by ring
        _ < ε' * 1 := mul_lt_mul_of_pos_left this hε'_pos
        _ = ε' := mul_one _
    have hδ_lo : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ δ := by
      have h8 := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hlo' 8
      rwa [← Real.rpow_mul_natCast (by norm_num),
        show -(n : ℝ) / 200 * (8 : ℕ) = -(n : ℝ) / 25 by push_cast; ring] at h8
    have hδ_hi : δ ≤ (1 / 3 : ℝ) ^ 8 := pow_le_pow_left₀ hε'_pos.le hhi' 8
    have hlog_δ : Real.log (1 / δ) = 8 * Real.log (1 / ε') := by
      rw [show 1 / δ = (1 / ε') ^ 8 by simp [δ], Real.log_pow]; push_cast; ring
    have hred := probDegree_error_reduction K hδ_pos hδε' hhi' (strictMajority n)
    have hlogε'_pos : 0 < Real.log (1 / ε') :=
      Real.log_pos (by rw [one_lt_div hε'_pos]; linarith)
    rw [hlog_δ, mul_div_cancel_right₀ 8 hlogε'_pos.ne'] at hred
    -- Show `(1/20) √(n log(1/δ)) ≤ probDegree K δ (strictMajority n)` via Nie–Wang.
    suffices hd_lb : (1 / 20 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ)) ≤
        (probDegree K δ (strictMajority n) : ℝ) by
      have hsqrt_ge : 2 * Real.sqrt ((n : ℝ) * Real.log (1 / ε')) ≤
          Real.sqrt ((n : ℝ) * Real.log (1 / δ)) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num,
          ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by rw [hlog_δ]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    rcases exists_probPoly_probDegree (R := K) hδ_pos.le (strictMajority n) with ⟨P, hPd, hPf⟩
    -- Average over `{0, 1}^n` to extract a deterministic `Q` with at most `δ * 2^n` errors.
    let errCnt : MvPolynomial (Fin n) K → ℝ := fun Q ↦
      (#(univ.filter (fun x : BitString n ↦
        evalBitString Q x ≠ bitVal K (strictMajority n x))) : ℝ)
    have hexp_le : P.expect errCnt ≤ δ * (2 : ℝ) ^ n := by
      have hswap : P.expect errCnt = ∑ x : BitString n, P.errorProb (strictMajority n) x := by
        have hfn : errCnt = fun Q ↦ ∑ x : BitString n,
            if evalBitString Q x ≠ bitVal K (strictMajority n x) then (1 : ℝ) else 0 := by
          ext Q; simp only [errCnt, sum_boole]
        rw [hfn, P.expect_sum]
        exact sum_congr rfl fun x _ ↦ (P.prob_eq_expect _).symm
      rw [hswap]
      calc ∑ x : BitString n, P.errorProb (strictMajority n) x
          ≤ ∑ _x : BitString n, δ := sum_le_sum fun x _ ↦ hPf x
        _ = δ * (2 : ℝ) ^ n := by
            simp [BitString, Fintype.card_pi, mul_comm]
    rcases P.exists_le_expect errCnt with ⟨Q, hQsupp, hQerr⟩
    set d : ℕ := probDegree K δ (strictMajority n)
    have hQd : Q.totalDegree ≤ d := (P.totalDegree_le_degree hQsupp).trans hPd
    by_contra hd_lt
    push Not at hd_lt
    let E0 : Finset (BitString n) :=
      univ.filter (fun x ↦ weight x ≤ n / 2 ∧ evalBitString Q x ≠ 0)
    let E1good : Finset (BitString n) :=
      univ.filter (fun x ↦ n / 2 < weight x ∧ evalBitString Q x ≠ 0)
    have hE0_le : (#E0 : ℝ) ≤ δ * (2 : ℝ) ^ n := by
      have hsub : E0 ⊆ univ.filter (fun x ↦
          evalBitString Q x ≠ bitVal K (strictMajority n x)) := by
        intro x hx
        simp only [E0, mem_filter, mem_univ, true_and] at hx ⊢
        rw [strictMajority_eq_false_iff.mpr hx.1]; simpa [bitVal] using hx.2
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hQerr.trans hexp_le)
    -- Lower-bound `#E1good > (1/3) * 2^n`.
    have hupper_card : (2 : ℝ) ^ n * (1 / 2 - 1 / Real.sqrt n) ≤
        (#(univ.filter (fun x : BitString n ↦ n / 2 < weight x)) : ℝ) := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        (fun x ↦ n / 2 < weight x)
      have htot : #(univ : Finset (BitString n)) = 2 ^ n := by
        simp [BitString, Fintype.card_pi]
      rw [htot] at hpart
      have hle_split : #(univ.filter (fun x : BitString n ↦ ¬n / 2 < weight x)) ≤
          #(univ.filter (fun x : BitString n ↦ 2 * weight x < n)) + n.choose (n / 2) := by
        have hsub : univ.filter (fun x : BitString n ↦ ¬n / 2 < weight x) ⊆
            univ.filter (fun x : BitString n ↦ 2 * weight x < n) ∪ weightLayer n (n / 2) := by
          intro x hx
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_weightLayer] at hx ⊢
          omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans
          (by rw [card_weightLayer]))
      have hsmall : 2 * #(univ.filter (fun x : BitString n ↦ 2 * weight x < n)) ≤ 2 ^ n := by
        have hbij : #(univ.filter (fun x : BitString n ↦ 2 * weight x < n)) =
            #(univ.filter (fun S : Finset (Fin n) ↦ 2 * #S < n)) := by
          refine card_bij (fun x _ ↦ univ.filter (fun i ↦ x i = true))
            (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun x₁ _ x₂ _ h ↦ by
              ext i
              have hi := Finset.ext_iff.mp h i
              simp only [mem_filter, mem_univ, true_and] at hi
              exact Bool.eq_iff_iff.mpr hi)
            (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S),
              mem_filter.mpr ⟨mem_univ _, by
                have heq : univ.filter (fun i ↦ decide (i ∈ S) = true) = S := by ext i; simp
                simpa [weight, heq] using (mem_filter.mp hS).2⟩,
              by ext i; simp⟩)
        rw [hbij]; exact Cslib.two_mul_card_small_le n
      have hmid_ub : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt n := by
        have hsq := Cslib.choose_half_sq_mul_le n
        have hsqr : (n.choose (n / 2) : ℝ) ^ 2 * (n : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := by
          have hc : (n.choose (n / 2) : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (4 : ℝ) ^ n := by
            exact_mod_cast hsq
          have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          nlinarith [sq_nonneg (n.choose (n / 2) : ℝ)]
        have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
        rw [le_div_iff₀ hsn_pos]
        refine le_of_sq_le_sq ?_ (by positivity)
        rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hpart_r : (#(univ.filter (fun x : BitString n ↦ n / 2 < weight x)) : ℝ) +
          (#(univ.filter (fun x : BitString n ↦ ¬n / 2 < weight x)) : ℝ) = (2 : ℝ) ^ n := by
        exact_mod_cast hpart
      have hle_r : (#(univ.filter (fun x : BitString n ↦ ¬n / 2 < weight x)) : ℝ) ≤
          (2 : ℝ) ^ n / 2 + (2 : ℝ) ^ n / Real.sqrt n := by
        have h1 : (#(univ.filter (fun x : BitString n ↦ ¬n / 2 < weight x)) : ℝ) ≤
            (#(univ.filter (fun x : BitString n ↦ 2 * weight x < n)) : ℝ) +
              (n.choose (n / 2) : ℝ) := by exact_mod_cast hle_split
        have h2 : 2 * (#(univ.filter (fun x : BitString n ↦ 2 * weight x < n)) : ℝ) ≤
            (2 : ℝ) ^ n := by exact_mod_cast hsmall
        linarith
      have hring : (2 : ℝ) ^ n * (1 / 2 - 1 / Real.sqrt n) =
          (2 : ℝ) ^ n - ((2 : ℝ) ^ n / 2 + (2 : ℝ) ^ n / Real.sqrt n) := by ring
      linarith
    have hE1good_gt : (1 / 3 : ℝ) * (2 : ℝ) ^ n < (#E1good : ℝ) := by
      have hdiff : #(univ.filter (fun x : BitString n ↦ n / 2 < weight x)) ≤
          #E1good + #(univ.filter (fun x : BitString n ↦
            evalBitString Q x ≠ bitVal K (strictMajority n x))) := by
        have hsub : univ.filter (fun x : BitString n ↦ n / 2 < weight x) ⊆
            E1good ∪ univ.filter (fun x : BitString n ↦
              evalBitString Q x ≠ bitVal K (strictMajority n x)) := by
          intro x hx
          simp only [E1good, mem_union, mem_filter, mem_univ, true_and] at hx ⊢
          by_cases hQx : evalBitString Q x ≠ 0
          · exact Or.inl ⟨hx, hQx⟩
          · push Not at hQx
            right
            rw [hQx, strictMajority_eq_true_iff.mpr hx]
            simp [bitVal]
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hdiff_r : (#(univ.filter (fun x : BitString n ↦ n / 2 < weight x)) : ℝ) ≤
          (#E1good : ℝ) + δ * (2 : ℝ) ^ n := by
        have hc : (#(univ.filter (fun x : BitString n ↦ n / 2 < weight x)) : ℝ) ≤
            (#E1good : ℝ) + errCnt Q := by dsimp only [errCnt]; exact_mod_cast hdiff
        linarith [hQerr.trans hexp_le]
      have hinv_sqrt : 1 / Real.sqrt n ≤ 1 / 20 := by
        have h20 : (20 : ℝ) ≤ Real.sqrt n := by
          rw [show (20 : ℝ) = Real.sqrt 400 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hn400)
        exact one_div_le_one_div_of_le (by norm_num) h20
      have hδ_small : δ ≤ 1 / 100 := hδ_hi.trans (by norm_num)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      nlinarith
    -- Apply Nie–Wang with `D = n / 2 - d`.
    have htail := three_mul_lt_lower_binomial_tail hn400 hδ_lo hδ_hi hd_lt.le
    set D : ℕ := n / 2 - d
    have hnw := card_degreeClosure_div_le K D E0
    have hcl_lt : (#(degreeClosure K D E0) : ℝ) < (#E1good : ℝ) := by
      have hN_pos : (0 : ℝ) < ∑ j ∈ range (D + 1), (n.choose j : ℝ) :=
        lt_of_le_of_lt (by positivity) htail
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfrac : (#E0 : ℝ) / (∑ j ∈ range (D + 1), (n.choose j : ℝ)) ≤ 1 / 3 := by
        rw [div_le_iff₀ hN_pos]
        calc (#E0 : ℝ) ≤ δ * (2 : ℝ) ^ n := hE0_le
          _ = (1 / 3 : ℝ) * (3 * δ * (2 : ℝ) ^ n) := by ring
          _ ≤ (1 / 3 : ℝ) * ∑ j ∈ range (D + 1), (n.choose j : ℝ) :=
              mul_le_mul_of_nonneg_left htail.le (by norm_num)
      have h1 : (#(degreeClosure K D E0) : ℝ) ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ n := by
        have := hnw.trans hfrac
        rwa [div_le_iff₀ h2pos] at this
      exact h1.trans_lt hE1good_gt
    have hnot_sub : ¬ E1good ⊆ degreeClosure K D E0 := fun hsub ↦
      not_le.mpr hcl_lt (Nat.cast_le.mpr (card_le_card hsub))
    obtain ⟨a, ha1, ha_not⟩ := not_subset.mp hnot_sub
    obtain ⟨Q2, _, hQ2D, hQ2E0, hQ2a⟩ := exists_poly_of_notMem_degreeClosure ha_not
    -- Then `f = evalBitString (Q * Q2)` lies in `lowDegree K (Fin n) (n / 2)`, vanishes on all
    -- `weight x ≤ n / 2`, yet `f a ≠ 0`: contradiction!
    have hd_le_half : d ≤ n / 2 := by
      have := htail
      by_contra hgt
      push Not at hgt
      have hD0 : D = 0 := by omega
      rw [hD0] at this
      simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one] at this
      have hlo2 : (2 : ℝ) ^ ((n : ℝ) * (24 / 25)) ≤ δ * (2 : ℝ) ^ n := by
        rw [show (n : ℝ) * (24 / 25) = -(n : ℝ) / 25 + (n : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hδ_lo (by positivity)
      have hn400_r : (400 : ℝ) ≤ n := by exact_mod_cast hn400
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (24 / 25)) :=
        Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have hprod_deg : evalBitString (Q * Q2) ∈ lowDegree K (Fin n) (n / 2) :=
      evalBitString_mem_lowDegree _ ((totalDegree_mul Q Q2).trans (by omega))
    have hprod_van : ∀ x : BitString n, weight x ≤ n / 2 → evalBitString (Q * Q2) x = 0 := by
      intro x hx
      rw [evalBitString_mul]
      by_cases hQx : evalBitString Q x = 0
      · rw [hQx, zero_mul]
      · rw [hQ2E0 x (mem_filter.mpr ⟨mem_univ x, hx, hQx⟩), mul_zero]
    have hzero := eq_zero_of_mem_lowDegree_of_vanish_weight_le hprod_deg hprod_van
    have hne_a : evalBitString (Q * Q2) a ≠ 0 := by
      rw [evalBitString_mul]
      exact mul_ne_zero (mem_filter.mp ha1).2.2 hQ2a
    exact hne_a (congr_fun hzero a)
  by_cases hmid : (2 : ℝ) ^ (-(n : ℝ) / 200) ≤ ε
  · refine le_trans ?_ (hcore ε hmid hε_hi)
    refine mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · push Not at hmid
    set ε₀ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 200)
    have hε₀_hi : ε₀ ≤ 1 / 3 := by
      have hn_r : (400 : ℝ) ≤ n := by exact_mod_cast hn400
      have hle : ε₀ ≤ (2 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num] at hle
      linarith
    have hmono : (probDegree K ε₀ (strictMajority n) : ℝ) ≤
        (probDegree K ε (strictMajority n) : ℝ) :=
      Nat.cast_le.mpr (probDegree_antitone hε_pos.le hmid.le _)
    have hlog_cmp : Real.log (1 / ε) ≤ 200 * Real.log (1 / ε₀) := by
      have hlogε₀ : Real.log (1 / ε₀) = (n : ℝ) / 200 * Real.log 2 := by
        rw [show 1 / ε₀ = (2 : ℝ) ^ (-(-(n : ℝ) / 200)) by
          rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)],
          show -(-(n : ℝ) / 200) = (n : ℝ) / 200 by ring, Real.log_rpow (by norm_num)]
      have h2n : 1 / ε ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hε_pos]
        have := mul_le_mul_of_nonneg_right hε_lo (show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity)
        rwa [one_div_mul_cancel (by positivity), mul_comm] at this
      calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ n) :=
            Real.log_le_log (one_div_pos.mpr hε_pos) h2n
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ = 200 * Real.log (1 / ε₀) := by rw [hlogε₀]; ring
    have hsqrt_cmp : Real.sqrt ((n : ℝ) * Real.log (1 / ε)) ≤
        15 * Real.sqrt ((n : ℝ) * Real.log (1 / ε₀)) := by
      rw [show (15 : ℝ) = Real.sqrt 225 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num,
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hpos₀ : 0 ≤ Real.log (1 / ε₀) :=
        Real.log_nonneg (by rw [one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]; linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc0 := hcore ε₀ le_rfl hε₀_hi
    linarith

/-- The modular symmetric Boolean function `MOD_n^{b, i}`, accepting `x : BitString n` iff
`weight x % b = i`. -/
def modResFun (n b i : ℕ) : BooleanFunction n :=
  fun x ↦ decide (weight x % b = i)

@[simp]
theorem modResFun_eq_true_iff {n b i : ℕ} {x : BitString n} :
    modResFun n b i x = true ↔ weight x % b = i :=
  decide_eq_true_iff

/-- **Smolensky's probabilistic-degree lower bound for `MOD_b` functions** (Smolensky, STOC 1987):
for every `2 ≤ b` with `2 * b ≤ n`, every field `K` whose characteristic is either `0` or coprime
to `b`, and every `ε ∈ (1 / 2^n, 1 / (3 * b))`, there exists `i < b` such that
`(1 / 400000) * √(n * log(1 / (b * ε))) ≤ probDegree K ε (modResFun n b i)`. -/
theorem smolensky_probDegree_mod (K : Type*) [Field K] {n b : ℕ}
    (hb2 : 2 ≤ b) (hbn : 2 * b ≤ n)
    (hchar : ringChar K = 0 ∨ Nat.Coprime (ringChar K) b)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n < ε) (hε_hi : ε < 1 / (3 * (b : ℝ))) :
    ∃ i < b, (1 / 400000 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε))) ≤
      (probDegree K ε (modResFun n b i) : ℝ) := by
  classical
  have hb_pos : 0 < b := by omega
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hε_pos : 0 < ε := lt_trans (by positivity) hε_lo
  have hbε_pos : 0 < (b : ℝ) * ε := mul_pos hb_pos_r hε_pos
  have hbε_lt : (b : ℝ) * ε < 1 / 3 := by
    have := mul_lt_mul_of_pos_left hε_hi hb_pos_r
    rwa [show (b : ℝ) * (1 / (3 * (b : ℝ))) = 1 / 3 by field_simp] at this
  have hε_lt_third : ε ≤ 1 / 3 := by
    have h1b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    nlinarith
  -- Handle `n < 400` using non-constancy of `modResFun n b 0`.
  by_cases hn400 : n < 400
  · refine ⟨0, hb_pos, ?_⟩
    have hne : modResFun n b 0 (fun _ ↦ false) ≠
        modResFun n b 0 (fun j ↦ decide (j = ⟨0, by omega⟩)) := by
      have h0 : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
      have h1 : weight (fun j : Fin n ↦ decide (j = ⟨0, by omega⟩)) = 1 := by
        have heq : univ.filter (fun j : Fin n ↦ decide (j = ⟨0, by omega⟩) = true) =
            {⟨0, by omega⟩} := by ext j; simp
        rw [weight, heq, card_singleton]
      simp [modResFun, h0, h1, Nat.mod_eq_of_lt hb2]
    have h1 : (1 : ℝ) ≤ (probDegree K ε (modResFun n b 0) : ℝ) := by
      exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith) hne
    have hlog_le : Real.log (1 / ((b : ℝ) * ε)) ≤ (n : ℝ) := by
      have hle : 1 / ((b : ℝ) * ε) ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hbε_pos]
        have h1b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
        have := mul_lt_mul_of_pos_right hε_lo (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)
        rw [one_div_mul_cancel (by positivity)] at this
        nlinarith
      calc Real.log (1 / ((b : ℝ) * ε)) ≤ Real.log ((2 : ℝ) ^ n) :=
            Real.log_le_log (one_div_pos.mpr hbε_pos) hle
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ ≤ (n : ℝ) := by nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) n]
    have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε))) ≤ 400 := by
      have hnn : (n : ℝ) ≤ 400 := by exact_mod_cast hn400.le
      calc Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε)))
          ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n))
        _ = (n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg n)
        _ ≤ 400 := hnn
    linarith
  push Not at hn400
  -- Construct a nontrivial `b`-th root of unity `ω` in `L = AlgebraicClosure K`.
  let L := AlgebraicClosure K
  obtain ⟨ω, hω0, hω1, hωb⟩ : ∃ ω : L, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ b = 1 := by
    set q : ℕ := b.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hqb : q ∣ b := Nat.minFac_dvd b
    have hq_ne_zero : (q : L) ≠ 0 := by
      intro hq0
      have hqK : (q : K) = 0 := (algebraMap K L).injective (by simpa using hq0)
      have hdvd : ringChar K ∣ q := (CharP.cast_eq_zero_iff K (ringChar K) q).mp hqK
      rcases hchar with hc0 | hcop
      · rw [hc0] at hdvd; exact hq_prime.ne_zero (zero_dvd_iff.mp hdvd)
      · have hd1 : ringChar K ∣ Nat.gcd (ringChar K) b :=
          Nat.dvd_gcd dvd_rfl (dvd_trans hdvd hqb)
        rw [hcop.gcd_eq_one] at hd1
        have hrc1 : ringChar K = 1 := Nat.dvd_one.mp hd1
        have h10 : (1 : K) = 0 := by simpa [hrc1] using (CharP.cast_eq_zero K (ringChar K))
        exact one_ne_zero h10
    let Pcyc : Polynomial L := ∑ j ∈ range q, Polynomial.X ^ j
    have hdeg_cyc : Pcyc.natDegree = q - 1 := by
      have hq2 : 2 ≤ q := hq_prime.two_le
      obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      have hr1 : 1 ≤ r := by omega
      have hsplit : Pcyc = Polynomial.X ^ r + ∑ j ∈ range r, Polynomial.X ^ j := by
        change (∑ j ∈ range q, (Polynomial.X : Polynomial L) ^ j) = _
        rw [hr, sum_range_succ, add_comm]
      have hsub_deg : (∑ j ∈ range r, (Polynomial.X : Polynomial L) ^ j).natDegree ≤ r - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ by
          rw [Polynomial.natDegree_X_pow]; have := mem_range.mp hj; omega
      rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
        Polynomial.natDegree_X_pow, show q - 1 = r by omega]
      rw [Polynomial.natDegree_X_pow]
      omega
    obtain ⟨ω, hω_root⟩ := IsAlgClosed.exists_root Pcyc (by
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
        simp [h0] at hdeg_cyc; have := hq_prime.two_le; omega), hdeg_cyc]
      have := hq_prime.two_le
      exact_mod_cast (show 0 < q - 1 by omega).ne')
    have hωq : ω ^ q = 1 := by
      have hev : Polynomial.eval ω Pcyc = ∑ j ∈ range q, ω ^ j := by
        change (Polynomial.evalRingHom ω) (∑ j ∈ range q, (Polynomial.X : Polynomial L) ^ j) = _
        rw [map_sum]
        simp
      have hgeom : (ω - 1) * Polynomial.eval ω Pcyc = ω ^ q - 1 := by
        rw [hev, mul_comm]
        exact geom_sum_mul ω q
      rw [Polynomial.IsRoot.def.mp hω_root, mul_zero] at hgeom
      exact sub_eq_zero.mp hgeom.symm
    have hωb : ω ^ b = 1 := by
      obtain ⟨t, ht⟩ := hqb
      rw [ht, pow_mul, hωq, one_pow]
    have hω1 : ω ≠ 1 := by
      rintro rfl
      have h1 : (q : L) = 0 := by
        have hr := Polynomial.IsRoot.def.mp hω_root
        change (Polynomial.evalRingHom 1) (∑ j ∈ range q, (Polynomial.X : Polynomial L) ^ j) = 0
          at hr
        simpa [map_sum] using hr
      exact hq_ne_zero h1
    have hω0 : ω ≠ 0 := by
      rintro rfl
      rw [zero_pow hq_prime.ne_zero] at hωq
      exact zero_ne_one hωq
    exact ⟨ω, hω0, hω1, hωb⟩
  -- Core lower bound when `b * ε' ≥ 2^(-n / 200)`.
  have hcore : ∀ ε' : ℝ, 0 < ε' → (2 : ℝ) ^ (-(n : ℝ) / 200) ≤ (b : ℝ) * ε' →
      (b : ℝ) * ε' < 1 / 3 →
      ∃ i < b, (1 / 20160 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε'))) ≤
        (probDegree K ε' (modResFun n b i) : ℝ) := by
    intro ε' hε'_pos hblo hbhi
    by_contra hall
    push Not at hall
    set α : ℝ := (b : ℝ) * ε'
    have hα_pos : 0 < α := mul_pos hb_pos_r hε'_pos
    set δ_tot : ℝ := α ^ 8
    set δ : ℝ := δ_tot / b
    have hδ_pos : 0 < δ := by positivity
    have hδε' : δ < ε' := by
      have h7 : α ^ 7 < 1 := pow_lt_one₀ hα_pos.le (by linarith) (by norm_num)
      calc δ = ε' * α ^ 7 := by simp only [δ, δ_tot, α]; field_simp
        _ < ε' * 1 := mul_lt_mul_of_pos_left h7 hε'_pos
        _ = ε' := mul_one _
    have hε'_third : ε' ≤ 1 / 3 := by
      have h1b : (1 : ℝ) ≤ b := by exact_mod_cast hb_pos
      nlinarith
    have hlog_ratio : Real.log (1 / δ) / Real.log (1 / ε') ≤ 8 := by
      have hlogε'_pos : 0 < Real.log (1 / ε') :=
        Real.log_pos (by rw [one_lt_div hε'_pos]; linarith)
      rw [div_le_iff₀ hlogε'_pos, show 8 * Real.log (1 / ε') = Real.log ((1 / ε') ^ 8) by
        rw [Real.log_pow]; push_cast; ring, one_div_pow]
      refine Real.log_le_log (one_div_pos.mpr hδ_pos) ?_
      rw [one_div_le_one_div hδ_pos (pow_pos hε'_pos 8)]
      have hb7 : (1 : ℝ) ≤ (b : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hb_pos)
      calc ε' ^ 8 ≤ ε' ^ 8 * (b : ℝ) ^ 7 := le_mul_of_one_le_right (pow_nonneg hε'_pos.le 8) hb7
        _ = δ := by simp only [δ, δ_tot, α]; field_simp
    have hδtot_lo : (2 : ℝ) ^ (-(n : ℝ) / 25) ≤ δ_tot := by
      have h8 := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hblo 8
      rwa [← Real.rpow_mul_natCast (by norm_num),
        show -(n : ℝ) / 200 * (8 : ℕ) = -(n : ℝ) / 25 by push_cast; ring] at h8
    have hδtot_hi : δ_tot ≤ (1 / 3 : ℝ) ^ 8 := pow_le_pow_left₀ hα_pos.le hbhi.le 8
    have hsqrt_big : 50 ≤ Real.sqrt ((n : ℝ) * Real.log (1 / δ_tot)) := by
      have hlog8 : (8 : ℝ) ≤ Real.log (1 / δ_tot) := by
        have h6561 : (6561 : ℝ) ≤ 1 / δ_tot := by
          rw [le_div_iff₀ (pow_pos hα_pos 8)]
          have : (1 / 3 : ℝ) ^ 8 = 1 / 6561 := by norm_num
          linarith
        have he8 : Real.exp 8 ≤ 6561 := by
          have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          have h8 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (n := 8) (by norm_num)
          rw [← Real.exp_nat_mul] at h8; norm_num at h8; linarith
        exact (Real.le_log_iff_exp_le (one_div_pos.mpr (pow_pos hα_pos 8))).mpr (he8.trans h6561)
      rw [show (50 : ℝ) = Real.sqrt 2500 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num]
      refine Real.sqrt_le_sqrt ?_
      have hn_r : (400 : ℝ) ≤ n := by exact_mod_cast hn400
      nlinarith
    let dmax : ℕ := univ.sup (fun i : Fin b ↦ probDegree L δ (modResFun n b i))
    have hdmax_lt : (dmax : ℝ) < (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ_tot)) := by
      have hall_i : ∀ i : Fin b, (probDegree L δ (modResFun n b i) : ℝ) <
          (1 / 40 : ℝ) * Real.sqrt ((n : ℝ) * Real.log (1 / δ_tot)) := by
        intro i
        have hmap : probDegree L ε' (modResFun n b i) ≤ probDegree K ε' (modResFun n b i) :=
          probDegree_map_le (algebraMap K L) hε'_pos.le _
        have hred := probDegree_error_reduction L hδ_pos hδε' hε'_third (modResFun n b i)
        have h504 : (probDegree L δ (modResFun n b i) : ℝ) ≤
            504 * (probDegree K ε' (modResFun n b i) : ℝ) := by
          calc (probDegree L δ (modResFun n b i) : ℝ)
              ≤ 63 * 8 * (probDegree L ε' (modResFun n b i) : ℝ) :=
                hred.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_ratio (by norm_num)) (Nat.cast_nonneg _))
            _ ≤ 504 * (probDegree K ε' (modResFun n b i) : ℝ) := by
                norm_num; exact_mod_cast hmap
        have hlt_i := hall i i.2
        have hsqrt_le : 2 * Real.sqrt ((n : ℝ) * Real.log (1 / α)) ≤
            Real.sqrt ((n : ℝ) * Real.log (1 / δ_tot)) := by
          have hlog8' : Real.log (1 / δ_tot) = 8 * Real.log (1 / α) := by
            rw [show 1 / δ_tot = (1 / α) ^ 8 by simp [δ_tot], Real.log_pow]; push_cast; ring
          have hlogα : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_lt_div hα_pos]; linarith)
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num,
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (by rw [hlog8']; nlinarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hne : (univ : Finset (Fin b)).Nonempty := ⟨⟨0, hb_pos⟩, mem_univ _⟩
      obtain ⟨i₀, hi₀u, hi₀m⟩ := exists_max_image univ
        (fun i : Fin b ↦ probDegree L δ (modResFun n b i)) hne
      have heq : dmax = probDegree L δ (modResFun n b i₀) :=
        le_antisymm (Finset.sup_le hi₀m)
          (Finset.le_sup (f := fun j : Fin b ↦ probDegree L δ (modResFun n b j)) hi₀u)
      rw [heq]; exact hall_i i₀
    have hex_i : ∀ i : Fin b, ∃ P : ProbPoly L n, P.degree ≤ dmax ∧
        P.Approximates δ (modResFun n b i) := fun i ↦ by
      rcases exists_probPoly_probDegree (R := L) hδ_pos.le (modResFun n b i) with ⟨P, hPd, hPf⟩
      exact ⟨P, hPd.trans
        (Finset.le_sup (f := fun j : Fin b ↦ probDegree L δ (modResFun n b j)) (mem_univ i)), hPf⟩
    obtain ⟨Pi, hPi⟩ := Classical.axiomOfChoice hex_i
    have hPid : ∀ i, (Pi i).degree ≤ dmax := fun i ↦ (hPi i).1
    have hPif : ∀ i, (Pi i).Approximates δ (modResFun n b i) := fun i ↦ (hPi i).2
    let Pphase : ProbPoly L n :=
      ProbPoly.indepCombine (m := fun _ : Fin b ↦ n) Pi
        (fun Qs ↦ ∑ i : Fin b, C (ω ^ (i : ℕ)) * Qs i)
    have hphase_deg : Pphase.degree ≤ dmax :=
      ProbPoly.degree_indepCombine_le Pi _ fun Qs hQs ↦
        (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
          (totalDegree_mul _ _).trans
            (by rw [totalDegree_C, zero_add]; exact (hQs i).trans (hPid i)))
    have hphase_err : ∀ x : BitString n,
        Pphase.prob (fun Q ↦ evalBitString Q x ≠ ω ^ weight x) ≤ δ_tot := by
      intro x
      have htarget : ∑ i : Fin b, ω ^ (i : ℕ) * bitVal L (modResFun n b i x) = ω ^ weight x := by
        let i₀ : Fin b := ⟨weight x % b, Nat.mod_lt _ hb_pos⟩
        rw [sum_eq_single i₀]
        · have ht : modResFun n b i₀ x = true := by simp [modResFun, i₀]
          rw [ht, bitVal_true, mul_one]
          dsimp only [i₀]
          conv_rhs => rw [← Nat.div_add_mod (weight x) b, pow_add, pow_mul, hωb, one_pow, one_mul]
        · intro i _ hne
          have hf : modResFun n b i x = false := by
            simp only [modResFun, decide_eq_false_iff_not]
            intro heq; exact hne (Fin.ext (by simpa [i₀] using heq.symm))
          simp [hf, bitVal]
        · intro h; exact absurd (mem_univ i₀) h
      refine (ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin b ↦ n) Pi
        (fun Qs ↦ ∑ i : Fin b, C (ω ^ (i : ℕ)) * Qs i)
        (fun Q ↦ evalBitString Q x ≠ ω ^ weight x)
        (fun i Qi ↦ evalBitString Qi x ≠ bitVal L (modResFun n b i x))
        fun Qs _ hne ↦ ?_).trans ?_
      · simp only [evalBitString_sum, evalBitString_mul, evalBitString_C] at hne
        by_contra hall'
        push Not at hall'
        exact hne ((sum_congr rfl fun i _ ↦ by rw [hall' i]).trans htarget)
      · calc ∑ i : Fin b, (Pi i).errorProb (modResFun n b i) x
            ≤ ∑ _i : Fin b, δ := sum_le_sum fun i _ ↦ hPif i x
          _ = δ_tot := by simp [δ, mul_div_cancel₀ _ hb_pos_r.ne']
    let badCnt : MvPolynomial (Fin n) L → ℝ := fun Q ↦
      (#(univ.filter (fun x : BitString n ↦ evalBitString Q x ≠ ω ^ weight x)) : ℝ)
    have hexp_bad : Pphase.expect badCnt ≤ δ_tot * (2 : ℝ) ^ n := by
      have hfn : badCnt = fun Q ↦ ∑ x : BitString n,
          if evalBitString Q x ≠ ω ^ weight x then (1 : ℝ) else 0 := by
        ext Q; simp only [badCnt, sum_boole]
      rw [hfn, Pphase.expect_sum]
      calc ∑ x : BitString n,
            Pphase.expect (fun Q ↦ if evalBitString Q x ≠ ω ^ weight x then 1 else 0)
          = ∑ x : BitString n, Pphase.prob (fun Q ↦ evalBitString Q x ≠ ω ^ weight x) :=
            sum_congr rfl fun x _ ↦ (Pphase.prob_eq_expect _).symm
        _ ≤ ∑ _x : BitString n, δ_tot := sum_le_sum fun x _ ↦ hphase_err x
        _ = δ_tot * (2 : ℝ) ^ n := by simp [BitString, Fintype.card_pi, mul_comm]
    rcases Pphase.exists_le_expect badCnt with ⟨Q, hQsupp, hQbad⟩
    have hQdeg : evalBitString Q ∈ lowDegree L (Fin n) dmax :=
      evalBitString_mem_lowDegree Q ((Pphase.totalDegree_le_degree hQsupp).trans hphase_deg)
    have hsmol := Cslib.BitString.card_agree_phaseChar_le hω0 hω1 hQdeg
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
      (fun x ↦ evalBitString Q x = ω ^ weight x)
    have htot_cube : #(univ : Finset (BitString n)) = 2 ^ n := by
      simp [BitString, Fintype.card_pi]
    rw [htot_cube] at hpart
    -- Complement of `{S : Finset (Fin n) | #S ≤ n / 2 + dmax}` contains all sets of size
    -- `≤ n / 2 - (dmax + 1)`.
    have hdmax_le_half : dmax + 1 ≤ n / 2 := by
      have htail_chk := three_mul_lt_lower_binomial_tail hn400 hδtot_lo hδtot_hi (t := dmax + 1)
        (by push_cast; linarith)
      by_contra hgt
      have h0 : n / 2 - (dmax + 1) = 0 := by omega
      rw [h0] at htail_chk
      simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right,
        Nat.cast_one] at htail_chk
      have hlo2 : (2 : ℝ) ^ ((n : ℝ) * (24 / 25)) ≤ δ_tot * (2 : ℝ) ^ n := by
        rw [show (n : ℝ) * (24 / 25) = -(n : ℝ) / 25 + (n : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hδtot_lo (by positivity)
      have hn_r : (400 : ℝ) ≤ n := by exact_mod_cast hn400
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (24 / 25)) :=
        Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have hcompl_ge : ∑ j ∈ range (n / 2 - (dmax + 1) + 1), n.choose j ≤
        2 ^ n - #{S : Finset (Fin n) | #S ≤ n / 2 + dmax} := by
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
        (fun S ↦ #S ≤ n / 2 + dmax)
      simp only [card_univ, Fintype.card_finset, Fintype.card_fin] at hsp
      have hbij : #{S : Finset (Fin n) | #S ≤ n / 2 - (dmax + 1)} ≤
          #{S : Finset (Fin n) | ¬#S ≤ n / 2 + dmax} := by
        refine card_le_card_of_injOn (fun S ↦ Sᶜ) (fun S hS ↦ ?_)
          (fun _ _ _ _ h ↦ compl_injective h)
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hS ⊢
        have hc := card_add_card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      have hball : #{S : Finset (Fin n) | #S ≤ n / 2 - (dmax + 1)} =
          ∑ j ∈ range (n / 2 - (dmax + 1) + 1), n.choose j := by
        have hbi : univ.filter (fun S : Finset (Fin n) ↦ #S ≤ n / 2 - (dmax + 1)) =
            (range (n / 2 - (dmax + 1) + 1)).biUnion
              (fun j ↦ (univ : Finset (Fin n)).powersetCard j) := by
          ext S; simp [mem_powersetCard]
        rw [hbi, card_biUnion]
        · exact sum_congr rfl fun j _ ↦ by simp [card_powersetCard]
        · intro j₁ _ j₂ _ hne
          exact Finset.disjoint_left.mpr fun S h1 h2 ↦
            hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
      omega
    have htail_le_bad : ∑ j ∈ range (n / 2 - (dmax + 1) + 1), (n.choose j : ℝ) ≤
        δ_tot * (2 : ℝ) ^ n := by
      have hnat : ∑ j ∈ range (n / 2 - (dmax + 1) + 1), n.choose j ≤
          #(univ.filter (fun x : BitString n ↦ evalBitString Q x ≠ ω ^ weight x)) := by
        have : #(univ.filter (fun x : BitString n ↦ ¬evalBitString Q x = ω ^ weight x)) =
            #(univ.filter (fun x : BitString n ↦ evalBitString Q x ≠ ω ^ weight x)) := rfl
        omega
      exact (show (∑ j ∈ range (n / 2 - (dmax + 1) + 1), (n.choose j : ℝ)) ≤ badCnt Q from by
        dsimp only [badCnt]; exact_mod_cast hnat).trans (hQbad.trans hexp_bad)
    have htail_gt := three_mul_lt_lower_binomial_tail hn400 hδtot_lo hδtot_hi (t := dmax + 1)
      (by push_cast; linarith)
    have hpos_δ : 0 < δ_tot * (2 : ℝ) ^ n := by positivity
    linarith
  by_cases hmid : (2 : ℝ) ^ (-(n : ℝ) / 200) ≤ (b : ℝ) * ε
  · rcases hcore ε hε_pos hmid hbε_lt with ⟨i, hib, hi⟩
    exact ⟨i, hib, le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) hi⟩
  · push Not at hmid
    set ε₀ : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 200) / b
    have hε₀_pos : 0 < ε₀ := by positivity
    have hbε₀ : (b : ℝ) * ε₀ = (2 : ℝ) ^ (-(n : ℝ) / 200) := mul_div_cancel₀ _ hb_pos_r.ne'
    have hε_le_ε₀ : ε ≤ ε₀ := by
      rw [le_div_iff₀ hb_pos_r, mul_comm]; exact hmid.le
    have hbε₀_lt : (b : ℝ) * ε₀ < 1 / 3 := by
      rw [hbε₀]
      have hn_r : (400 : ℝ) ≤ n := by exact_mod_cast hn400
      have hle : (2 : ℝ) ^ (-(n : ℝ) / 200) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num] at hle
      linarith
    rcases hcore ε₀ hε₀_pos (by rw [hbε₀]) hbε₀_lt with ⟨i, hib, hi⟩
    refine ⟨i, hib, ?_⟩
    have hmono : (probDegree K ε₀ (modResFun n b i) : ℝ) ≤
        (probDegree K ε (modResFun n b i) : ℝ) :=
      Nat.cast_le.mpr (probDegree_antitone hε_pos.le hε_le_ε₀ _)
    have hlog_cmp : Real.log (1 / ((b : ℝ) * ε)) ≤ 200 * Real.log (1 / ((b : ℝ) * ε₀)) := by
      rw [hbε₀]
      have hlog₀ : Real.log (1 / (2 : ℝ) ^ (-(n : ℝ) / 200)) = (n : ℝ) / 200 * Real.log 2 := by
        rw [one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show -(-(n : ℝ) / 200) = (n : ℝ) / 200 by ring, Real.log_rpow (by norm_num)]
      have h2n : 1 / ((b : ℝ) * ε) ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hbε_pos]
        have h1b : (1 : ℝ) ≤ b := by exact_mod_cast hb_pos
        have := mul_lt_mul_of_pos_right hε_lo (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)
        rw [one_div_mul_cancel (by positivity)] at this
        nlinarith
      calc Real.log (1 / ((b : ℝ) * ε)) ≤ Real.log ((2 : ℝ) ^ n) :=
            Real.log_le_log (one_div_pos.mpr hbε_pos) h2n
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ = 200 * Real.log (1 / (2 : ℝ) ^ (-(n : ℝ) / 200)) := by rw [hlog₀]; ring
    have hsqrt_cmp : Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε))) ≤
        15 * Real.sqrt ((n : ℝ) * Real.log (1 / ((b : ℝ) * ε₀))) := by
      rw [show (15 : ℝ) = Real.sqrt 225 by rw [eq_comm, Real.sqrt_eq_iff_eq_sq] <;> norm_num,
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      have hpos₀ : 0 ≤ Real.log (1 / ((b : ℝ) * ε₀)) :=
        Real.log_nonneg (by rw [one_le_div (mul_pos hb_pos_r hε₀_pos)]; linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

/-- **Probabilistic-degree lower bound for Threshold functions**
(Srinivasan–Tripathi–Venkitesh 2021, Lemma 27): for every field `K`, every `1 ≤ t ≤ n`, and every
`ε ∈ [1 / 2^n, 1 / 3]`,
`(1 / 1000000) * (√(min t (n + 1 - t) * log(1 / ε)) + log(1 / ε)) ≤ probDegree K ε (threshold n t)`.
-/
theorem probDegree_threshold_lower (K : Type*) [Field K] {n t : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n)
    {ε : ℝ} (hε_lo : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε) (hε_hi : ε ≤ 1 / 3) :
    (1 / 1000000 : ℝ) *
      (Real.sqrt ((min t (n + 1 - t) : ℕ) * Real.log (1 / ε)) + Real.log (1 / ε)) ≤
      (probDegree K ε (threshold n t) : ℝ) := by
  classical
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hhalf : ∀ s : ℕ, 1 ≤ s → 2 * s ≤ n + 1 →
      (1 / 1000000 : ℝ) * (Real.sqrt ((s : ℝ) * Real.log (1 / ε)) + Real.log (1 / ε)) ≤
        (probDegree K ε (threshold n s) : ℝ) := by
    intro s hs1 hs2
    have hsn : s ≤ n := by omega
    -- Part A: `(1 / 4) * log(1 / ε) ≤ probDegree K ε (threshold n s)` via restriction to `OR_k`.
    have hlog_lb : (1 / 4 : ℝ) * Real.log (1 / ε) ≤ (probDegree K ε (threshold n s) : ℝ) := by
      by_cases hlog4 : Real.log (1 / ε) ≤ 4
      · have hne : threshold n s (fun _ ↦ false) ≠ threshold n s (fun _ ↦ true) := by
          have hf : threshold n s (fun _ ↦ false) = false := by
            simp [threshold_apply, weight]; omega
          have ht : threshold n s (fun _ ↦ true) = true := by
            rw [threshold_eq_true_iff]; simp [weight]; omega
          rw [hf, ht]; decide
        have h1 : (1 : ℝ) ≤ (probDegree K ε (threshold n s) : ℝ) := by
          exact_mod_cast one_le_probDegree_of_ne hε_pos.le (by linarith) hne
        linarith
      push Not at hlog4
      set m : ℕ := n + 1 - s
      let k : ℕ := min m (Nat.floor (Real.log (1 / ε) / (2 * Real.log 2)))
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hk_pos : 1 ≤ k := by
        refine le_min (by omega) (Nat.one_le_iff_ne_zero.mpr ?_)
        have hgt1 : 1 ≤ Real.log (1 / ε) / (2 * Real.log 2) := by
          rw [one_le_div (by positivity)]; linarith
        exact (Nat.floor_pos.mpr hgt1).ne'
      have hkm : k ≤ m := min_le_left _ _
      -- Restrict `threshold n s` to `threshold k 1` (`OR_k`).
      have hrest_or : probDegree K ε (threshold k 1) ≤ probDegree K ε (threshold n s) := by
        let wire : Fin n → Fin k ⊕ Bool := fun i ↦
          if h : (i : ℕ) < k then Sum.inl ⟨i, h⟩
          else if (i : ℕ) < k + (s - 1) then Sum.inr true
          else Sum.inr false
        refine probDegree_subcube_le hε_pos.le wire fun x ↦ ?_
        let y : BitString n := fun i ↦ Sum.elim (fun j ↦ x j) id (wire i)
        have hwy : weight y = weight x + (s - 1) := by
          let S1 : Finset (Fin n) := univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
          let S2 : Finset (Fin n) :=
            univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + (s - 1))
          let S3 : Finset (Fin n) := univ.filter (fun i : Fin n ↦ k + (s - 1) ≤ (i : ℕ))
          have hpart : (univ : Finset (Fin n)) = S1 ∪ (S2 ∪ S3) := by
            ext i
            simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and]
            by_cases h1 : (i : ℕ) < k
            · exact iff_of_true trivial (Or.inl h1)
            · by_cases h2 : (i : ℕ) < k + (s - 1)
              · exact iff_of_true trivial (Or.inr (Or.inl ⟨not_lt.mp h1, h2⟩))
              · exact iff_of_true trivial (Or.inr (Or.inr (not_lt.mp h2)))
          have hd1 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
            simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2; omega
          have hd2 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
            simp only [S2, S3, mem_filter] at h1 h2; omega
          have hw_split : weight y =
              #(S1.filter (fun i ↦ y i = true)) +
              (#(S2.filter (fun i ↦ y i = true)) + #(S3.filter (fun i ↦ y i = true))) := by
            rw [weight, hpart, filter_union, card_union_of_disjoint (disjoint_filter_filter hd1),
              filter_union, card_union_of_disjoint (disjoint_filter_filter hd2)]
          rw [hw_split]
          have hc1 : #(S1.filter (fun i ↦ y i = true)) = weight x := by
            refine card_bij (fun i hi ↦ ⟨i, (mem_filter.mp (mem_filter.mp hi).1).2⟩)
              (fun i hi ↦ by
                have hik : (i : ℕ) < k := (mem_filter.mp (mem_filter.mp hi).1).2
                have hyi : y i = true := (mem_filter.mp hi).2
                simp [y, wire, hik] at hyi; simp [hyi])
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj ↦ ⟨⟨j, by omega⟩, mem_filter.mpr
                ⟨mem_filter.mpr ⟨mem_univ _, j.2⟩, by
                  have hxj := (mem_filter.mp hj).2
                  simp [y, wire, j.2, hxj]⟩, by simp⟩)
          have hc2 : #(S2.filter (fun i ↦ y i = true)) = s - 1 := by
            have heq : S2.filter (fun i ↦ y i = true) = S2 := by
              ext i; simp only [S2, mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
              rintro ⟨h1, h2⟩
              have hnot : ¬(i : ℕ) < k := by omega
              simp [y, wire, hnot, h2]
            rw [heq]
            refine (card_nbij (fun i : Fin n ↦ (i : ℕ))
              (fun i hi ↦ mem_coe.mpr (mem_Ico.mpr (mem_filter.mp (mem_coe.mp hi)).2))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ by
                have hj' := mem_Ico.mp (mem_coe.mp hj)
                exact ⟨⟨j, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hj'⟩), rfl⟩)).trans
              ?_
            rw [Nat.card_Ico]; omega
          have hc3 : #(S3.filter (fun i ↦ y i = true)) = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro i hi
            have hge : k + (s - 1) ≤ (i : ℕ) := (mem_filter.mp hi).2
            have h1 : ¬(i : ℕ) < k := by omega
            have h2 : ¬(i : ℕ) < k + (s - 1) := by omega
            simp [y, wire, h1, h2]
          rw [hc1, hc2, hc3, add_zero]
        simp only [threshold_apply]
        change decide (1 ≤ weight x) = decide (s ≤ weight y)
        rw [hwy]; congr 1; exact propext (by omega)
      -- By union bound over all `2^k` points, `k ≤ probDegree K ε (threshold k 1)`.
      have hk_le_or : k ≤ probDegree K ε (threshold k 1) := by
        have h2k_lt : (2 : ℝ) ^ k * ε < 1 := by
          have hk_fl : (k : ℝ) ≤ Real.log (1 / ε) / (2 * Real.log 2) := by
            have : k ≤ Nat.floor (Real.log (1 / ε) / (2 * Real.log 2)) := min_le_right _ _
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
          have hklog : (k : ℝ) * Real.log 2 < Real.log (1 / ε) := by
            have := mul_le_mul_of_nonneg_right hk_fl hlog2_pos.le
            rw [show Real.log (1 / ε) / (2 * Real.log 2) * Real.log 2 =
              Real.log (1 / ε) / 2 by field_simp] at this
            linarith
          have hexp : (2 : ℝ) ^ k < 1 / ε := by
            rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ k by positivity), Real.log_pow,
              ← Real.exp_log (one_div_pos.mpr hε_pos)]
            exact Real.exp_lt_exp.mpr hklog
          exact (lt_div_iff₀ hε_pos).mp hexp
        rcases exists_probPoly_probDegree (R := K) hε_pos.le (threshold k 1) with ⟨P, hPd, hPf⟩
        let bad : MvPolynomial (Fin k) K → ℝ := fun Q ↦
          (#(univ.filter (fun x : BitString k ↦
            evalBitString Q x ≠ bitVal K (threshold k 1 x))) : ℝ)
        have hexp : P.expect bad < 1 := by
          have hswap : P.expect bad = ∑ x : BitString k, P.errorProb (threshold k 1) x := by
            have hfn : bad = fun Q ↦ ∑ x : BitString k,
                if evalBitString Q x ≠ bitVal K (threshold k 1 x) then (1 : ℝ) else 0 := by
              ext Q; simp only [bad, sum_boole]
            rw [hfn, P.expect_sum]
            exact sum_congr rfl fun x _ ↦ (P.prob_eq_expect _).symm
          rw [hswap]
          calc ∑ x : BitString k, P.errorProb (threshold k 1) x
              ≤ ∑ _x : BitString k, ε := sum_le_sum fun x _ ↦ hPf x
            _ = (2 : ℝ) ^ k * ε := by simp [BitString, Fintype.card_pi]
            _ < 1 := h2k_lt
        rcases P.exists_le_expect bad with ⟨Q, hQsupp, hQbad⟩
        have hbad0 : #(univ.filter (fun x : BitString k ↦
            evalBitString Q x ≠ bitVal K (threshold k 1 x))) = 0 := by
          have hlt1 : (#(univ.filter (fun x : BitString k ↦
              evalBitString Q x ≠ bitVal K (threshold k 1 x))) : ℝ) < 1 := hQbad.trans_lt hexp
          have hnat : #(univ.filter (fun x : BitString k ↦
              evalBitString Q x ≠ bitVal K (threshold k 1 x))) < 1 := by exact_mod_cast hlt1
          omega
        have hexact : ∀ x : BitString k, evalBitString Q x = bitVal K (threshold k 1 x) := by
          intro x
          by_contra hne
          have hmem : x ∈ univ.filter (fun y : BitString k ↦
              evalBitString Q y ≠ bitVal K (threshold k 1 y)) := mem_filter.mpr ⟨mem_univ x, hne⟩
          exact (card_pos.mpr ⟨x, hmem⟩).ne' hbad0
        -- Compare `1 - Q` with `indicatorPoly (fun _ ↦ false)`, which has exact degree `k`.
        let z0 : BitString k := fun _ ↦ false
        let I0 : MvPolynomial (Fin k) K := indicatorPoly z0
        have hI0_eval : evalBitString I0 = evalBitString (1 - Q) := by
          ext x
          rw [evalBitString_sub, evalBitString_one, hexact x]
          change eval (fun i ↦ bitVal K (x i)) (indicatorPoly z0) = _
          rw [eval_indicatorPoly]
          by_cases hx0 : x = z0
          · subst hx0
            have : threshold k 1 z0 = false := by simp [threshold_apply, z0, weight]
            simp [this, bitVal]
          · have hne0 : z0 ≠ x := Ne.symm hx0
            have hw1 : 1 ≤ weight x := by
              rw [weight, Nat.one_le_iff_ne_zero, card_ne_zero, nonempty_iff_ne_empty]
              intro hemp; apply hx0; ext j
              cases hxj : x j
              · rfl
              · have : j ∈ univ.filter (fun i : Fin k ↦ x i = true) := by simp [hxj]
                rw [hemp] at this; simp at this
            simp [hne0, threshold_eq_true_iff.mpr hw1, bitVal]
        have h1Q_deg : (1 - Q).totalDegree ≤ probDegree K ε (threshold k 1) :=
          (totalDegree_sub _ _).trans
            (max_le (by simp) ((P.totalDegree_le_degree hQsupp).trans hPd))
        have hI0_le : I0.totalDegree ≤ probDegree K ε (threshold k 1) :=
          (totalDegree_le_iff_evalBitString_mem_lowDegree
            (indicatorPoly_mem_restrictDegree z0) _).mpr
            (hI0_eval ▸ evalBitString_mem_lowDegree (1 - Q) h1Q_deg)
        -- `I0 = ∏ j : Fin k, (1 - X j)` has degree `≥ k`: reuse Hegedűs or direct top coeff!
        have hk_le_I0 : k ≤ I0.totalDegree := by
          let dTop : Fin k →₀ ℕ := ∑ j : Fin k, Finsupp.single j 1
          have hsub_prod : ∀ S : Finset (Fin k),
              (∏ j ∈ S, (1 - X j : MvPolynomial (Fin k) K)).coeff
                (∑ j ∈ S, Finsupp.single j 1) = (-1 : K) ^ #S := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a u ha ih =>
                rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, sub_mul, one_mul,
                  coeff_sub]
                have h1 : (∏ j ∈ u, (1 - X j : MvPolynomial (Fin k) K)).coeff
                    (Finsupp.single a 1 + ∑ j ∈ u, Finsupp.single j 1) = 0 := by
                  have hdu : (∏ j ∈ u, (1 - X j : MvPolynomial (Fin k) K)).totalDegree ≤ #u :=
                    (totalDegree_finsetProd _ _).trans
                      ((sum_le_sum fun j _ ↦ (totalDegree_sub _ _).trans
                        (max_le (by simp) (totalDegree_X_le j))).trans (by simp))
                  by_contra hnz
                  have hle := (Finset.le_sup (f := fun t : Fin k →₀ ℕ ↦ t.sum fun _ e ↦ e)
                    (mem_support_iff.mpr hnz)).trans hdu
                  have hsd : ((Finsupp.single a 1 + ∑ j ∈ u, Finsupp.single j 1).sum
                      fun _ e ↦ e) = #u + 1 := by
                    rw [← sum_insert (f := fun j ↦ Finsupp.single j (1 : ℕ)) ha, Finsupp.sum]
                    have hsp : (∑ j ∈ insert a u, Finsupp.single j (1 : ℕ)).support =
                        insert a u := by
                      ext j
                      by_cases hja : j = a <;> by_cases hju : j ∈ u <;>
                        simp [Finsupp.single_apply, hja, hju]
                    rw [hsp, sum_congr rfl fun j hj ↦
                      show (∑ i ∈ insert a u, Finsupp.single i (1 : ℕ)) j = 1 by
                        simp [Finsupp.single_apply, hj]]
                    simp [card_insert_of_notMem ha]
                  omega
                have h2 : (X a * ∏ j ∈ u, (1 - X j : MvPolynomial (Fin k) K)).coeff
                    (Finsupp.single a 1 + ∑ j ∈ u, Finsupp.single j 1) =
                    (∏ j ∈ u, (1 - X j : MvPolynomial (Fin k) K)).coeff
                      (∑ j ∈ u, Finsupp.single j 1) := by
                  rw [mul_comm, add_comm, coeff_mul_X (∑ j ∈ u, Finsupp.single j 1) a _]
                rw [h1, h2, ih, pow_succ]
                ring
          have hcnz : I0.coeff dTop ≠ 0 := by
            have : I0.coeff dTop = (-1 : K) ^ k := by
              simpa [I0, indicatorPoly, z0, dTop] using hsub_prod univ
            rw [this]
            exact pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
          have hdeg_top : (dTop.sum fun _ e ↦ e) = k := by
            rw [Finsupp.sum]
            have hsp : dTop.support = univ := by
              ext j; simp [dTop, Finsupp.single_apply]
            rw [hsp, sum_congr rfl fun j _ ↦
              show dTop j = 1 by simp [dTop, Finsupp.single_apply]]
            simp
          have hsup : (dTop.sum fun _ e ↦ e) ≤ I0.totalDegree :=
            Finset.le_sup (f := fun t : Fin k →₀ ℕ ↦ t.sum fun _ e ↦ e)
              (mem_support_iff.mpr hcnz)
          omega
        exact hk_le_I0.trans hI0_le
      have hk_ge_log : (1 / 4 : ℝ) * Real.log (1 / ε) ≤ (k : ℝ) := by
        simp only [k, Nat.cast_min]
        refine le_min ?_ ?_
        · have hlogn : Real.log (1 / ε) ≤ (n : ℝ) * Real.log 2 := by
            have h2n : 1 / ε ≤ (2 : ℝ) ^ n := by
              rw [div_le_iff₀ hε_pos]
              have := mul_le_mul_of_nonneg_right hε_lo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
              rwa [one_div_mul_cancel (by positivity), mul_comm] at this
            simpa [Real.log_pow] using Real.log_le_log (one_div_pos.mpr hε_pos) h2n
          have hnm : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show n ≤ 2 * m by omega)
          nlinarith
        · have hfl := Nat.lt_floor_add_one (Real.log (1 / ε) / (2 * Real.log 2))
          have hdiv : Real.log (1 / ε) / (7 / 5 : ℝ) ≤ Real.log (1 / ε) / (2 * Real.log 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      exact hk_ge_log.trans (by exact_mod_cast hk_le_or.trans hrest_or)
    -- Part B: `(1 / 100000) * √(s * log(1 / ε)) ≤ probDegree K ε (threshold n s)`.
    have hsqrt_lb : (1 / 100000 : ℝ) * Real.sqrt ((s : ℝ) * Real.log (1 / ε)) ≤
        (probDegree K ε (threshold n s) : ℝ) := by
      set m : ℕ := 2 * s - 1
      by_cases hεm : (1 : ℝ) / (2 : ℝ) ^ m ≤ ε
      · have hrest_maj : probDegree K ε (strictMajority m) ≤ probDegree K ε (threshold n s) := by
          let wire : Fin n → Fin m ⊕ Bool := fun i ↦
            if h : (i : ℕ) < m then Sum.inl ⟨i, h⟩ else Sum.inr false
          refine probDegree_subcube_le hε_pos.le wire fun x ↦ ?_
          let y : BitString n := fun i ↦ Sum.elim (fun j ↦ x j) id (wire i)
          have hwy : weight y = weight x := by
            refine card_bij (fun i hi ↦ ⟨i, by
              have hyi := (mem_filter.mp hi).2
              by_contra hnot; simp [y, wire, hnot] at hyi⟩)
              (fun i hi ↦ by
                have hyi := (mem_filter.mp hi).2
                have hik : (i : ℕ) < m := by by_contra hnot; simp [y, wire, hnot] at hyi
                simp [y, wire, hik] at hyi; simp [hyi])
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj ↦ ⟨⟨j, by omega⟩, by
                have hxj := (mem_filter.mp hj).2
                simp [y, wire, j.2, hxj], by simp⟩)
          have hiff : m / 2 < weight x ↔ s ≤ weight y := by rw [hwy]; omega
          cases hm' : strictMajority m x <;> cases ht' : threshold n s y
          · rfl
          · exfalso
            exact (strictMajority_eq_false_iff.mp hm').not_gt
              (hiff.mpr (threshold_eq_true_iff.mp ht'))
          · exfalso
            have hnot : ¬s ≤ weight y := fun h ↦
              Bool.false_ne_true (ht'.symm.trans (threshold_eq_true_iff.mpr h))
            exact hnot (hiff.mp (strictMajority_eq_true_iff.mp hm'))
          · rfl
        have hmaj := smolensky_probDegree_majority K (n := m) (by omega) hεm hε_hi
        have hsm : Real.sqrt ((s : ℝ) * Real.log (1 / ε)) ≤
            Real.sqrt ((m : ℝ) * Real.log (1 / ε)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (by omega))
            (Real.log_nonneg (by rw [one_le_div hε_pos]; linarith)))
        have hrm : (probDegree K ε (strictMajority m) : ℝ) ≤
            (probDegree K ε (threshold n s) : ℝ) := Nat.cast_le.mpr hrest_maj
        linarith
      · push Not at hεm
        have hmlog : (m : ℝ) * Real.log 2 < Real.log (1 / ε) := by
          have h2m : (2 : ℝ) ^ m < 1 / ε := by
            rw [lt_div_iff₀ hε_pos]
            have := mul_lt_mul_of_pos_right hεm (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
            rwa [one_div_mul_cancel (by positivity), mul_comm] at this
          simpa [Real.log_pow] using Real.log_lt_log (by positivity) h2m
        have hs_lt : (s : ℝ) ≤ 2 * Real.log (1 / ε) := by
          have hsm : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          have hl2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hlog_pos : 0 < Real.log (1 / ε) :=
            Real.log_pos (by rw [one_lt_div hε_pos]; linarith)
          nlinarith
        have hlog_nn : 0 ≤ Real.log (1 / ε) :=
          Real.log_nonneg (by rw [one_le_div hε_pos]; linarith)
        have hsqrt_le : Real.sqrt ((s : ℝ) * Real.log (1 / ε)) ≤ 2 * Real.log (1 / ε) := by
          calc Real.sqrt ((s : ℝ) * Real.log (1 / ε))
              ≤ Real.sqrt (4 * Real.log (1 / ε) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * Real.log (1 / ε) := by
                rw [show 4 * Real.log (1 / ε) ^ 2 = (2 * Real.log (1 / ε)) ^ 2 by ring,
                  Real.sqrt_sq (by linarith)]
        linarith
    linarith
  by_cases h2t : 2 * t ≤ n + 1
  · have hmin : min t (n + 1 - t) = t := min_eq_left (by omega)
    rw [hmin]
    exact hhalf t ht1 h2t
  · push Not at h2t
    set s : ℕ := n + 1 - t
    have hmin : min t (n + 1 - t) = s := min_eq_right (by omega)
    rw [hmin]
    have hdual : threshold n t = fun x ↦ !(threshold n s (fun i ↦ !(x i))) := by
      ext x
      have hwn : weight (fun i : Fin n ↦ !(x i)) = n - weight x := by
        have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
          (fun i ↦ x i = true)
        simp only [card_univ, Fintype.card_fin] at hp
        have heq : univ.filter (fun i : Fin n ↦ ¬x i = true) =
            univ.filter (fun i : Fin n ↦ (!x i) = true) := by ext i; cases x i <;> simp
        rw [heq] at hp
        change weight x + weight (fun i ↦ !x i) = n at hp
        omega
      have hwx : weight x ≤ n := by
        simpa [weight] using (card_filter_le (univ : Finset (Fin n)) (fun i ↦ x i = true))
      simp only [threshold_apply, hwn, ← decide_not]
      congr 1; exact propext (by omega)
    rw [hdual, probDegree_not hε_pos.le, probDegree_comp_not hε_pos.le]
    exact hhalf s (by omega) (by omega)

-- Non-vacuity check: Smolensky's Majority lower bound on `{0, 1}^8` over `ZMod 2` at `ε = 1 / 6`.
private example :
    (1 / 100000 : ℝ) * Real.sqrt ((8 : ℝ) * Real.log (1 / (1 / 6 : ℝ))) ≤
      (probDegree (ZMod 2) (1 / 6) (strictMajority 8) : ℝ) :=
  smolensky_probDegree_majority (ZMod 2) (n := 8) (by norm_num) (by norm_num) (by norm_num)

end BinomialBounds

end BooleanCube

end PaperLib
