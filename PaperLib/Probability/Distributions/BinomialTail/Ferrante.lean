/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Ferrante's Uniform Binomial Tail Asymptotics

Ferrante's (2021) uniform moderate- and large-deviation asymptotic expansion for the upper tail
`Real.log (Bin(N, x).real (Set.Ici (N - m)))`: exact tail factorization, fourth-order polynomial
product envelopes `ferranteLowerPoly` and `ferranteUpperPoly`, exact infinite geometric-polynomial
sums, the five-term expansion with uniform error `O(1 / (t ^ 3 * N ^ 3) + 1 / N ^ 2)`, and the
`(x, t) = (1 / 2, 1 / 4)` witness refuting the spurious `1 / 2`-scaled rate.

## Main declarations

* `ProbabilityTheory.ferranteLowerPoly`, `ProbabilityTheory.ferranteUpperPoly`:
  fourth-order polynomial envelopes for the binomial tail ratio product.
* `ProbabilityTheory.binomial_real_Ici_sub_eq_choose_mul_sum`:
  exact factorization of `Bin(N, x).real (Set.Ici (N - m))`.
* `ProbabilityTheory.ferranteLowerPoly_le_prod`, `ProbabilityTheory.ferranteUpperPoly_pos`,
  `ProbabilityTheory.prod_le_ferranteUpperPoly`:
  uniform polynomial envelope bounds and positivity.
* `ProbabilityTheory.hasSum_ferranteLowerPoly`, `ProbabilityTheory.hasSum_ferranteUpperPoly`:
  exact infinite geometric-polynomial sums.
* `ProbabilityTheory.binomial_tail_log_asymptotic`:
  uniform five-term asymptotic expansion for `Real.log (Bin(N, x).real (Set.Ici (N - m)))`.
* `ProbabilityTheory.binomial_tail_rate_half_quarter_tendsto`:
  sharpness witness at `x = 1 / 2`, `t = 1 / 4` refuting the spurious `1 / 2`-scaled rate.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Topology unitInterval

namespace ProbabilityTheory

private lemma binomial_real_Ici_eq_sum (n : ℕ) (p : unitInterval) (k : ℕ) :
    Bin(n, p).real (Set.Ici k) =
      ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (n - j) :=
  (TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta p).trans
    (TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta p).symm

/-- Fourth-order polynomial lower envelope `L(k; N, t)` for the binomial tail ratio product. -/
@[expose] def ferranteLowerPoly (N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  1 - ((k : ℝ) ^ 2 + (2 * t - 1) * k) / (2 * (1 - t) * t * N)

/-- Definitional unfolding of `ProbabilityTheory.ferranteLowerPoly`. -/
theorem ferranteLowerPoly_def (N : ℕ) (t : ℝ) (k : ℕ) :
    ferranteLowerPoly N t k = 1 - ((k : ℝ) ^ 2 + (2 * t - 1) * k) / (2 * (1 - t) * t * N) := rfl

@[simp, grind =]
theorem ferranteLowerPoly_zero (N : ℕ) (t : ℝ) : ferranteLowerPoly N t 0 = 1 := by
  simp [ferranteLowerPoly]

/-- Fourth-order polynomial upper envelope `U(k; N, t)` for the binomial tail ratio product. -/
@[expose] def ferranteUpperPoly (N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  1 - ((k : ℝ) ^ 2 + (2 * t - 1) * k) / (2 * (1 - t) * t * N) +
    (3 * (k : ℝ) ^ 4 + (20 * t - 10) * (k : ℝ) ^ 3 + (9 - 24 * (1 - t) * t) * (k : ℝ) ^ 2 +
      (4 * t - 2) * k) / (24 * (1 - t) ^ 2 * t ^ 2 * N ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.ferranteUpperPoly`. -/
theorem ferranteUpperPoly_def (N : ℕ) (t : ℝ) (k : ℕ) :
    ferranteUpperPoly N t k = 1 - ((k : ℝ) ^ 2 + (2 * t - 1) * k) / (2 * (1 - t) * t * N) +
      (3 * (k : ℝ) ^ 4 + (20 * t - 10) * (k : ℝ) ^ 3 + (9 - 24 * (1 - t) * t) * (k : ℝ) ^ 2 +
        (4 * t - 2) * k) / (24 * (1 - t) ^ 2 * t ^ 2 * N ^ 2) := rfl

@[simp, grind =]
theorem ferranteUpperPoly_zero (N : ℕ) (t : ℝ) : ferranteUpperPoly N t 0 = 1 := by
  simp [ferranteUpperPoly]

private lemma choose_sub_div_choose_eq_prod {N m k : ℕ} (hmN : m < N) (hk : k ≤ m) :
    (N.choose (m - k) : ℝ) / (N.choose m : ℝ) = ((m : ℝ) / ((N : ℝ) - m)) ^ k *
      ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m)) := by
  have hNm : (0 : ℝ) < (N : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmN)
  induction k with
  | zero => simp [(Nat.choose_pos hmN.le).ne']
  | succ k ih =>
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : (N.choose (m - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hstep : (N.choose (m - (k + 1)) : ℝ) / (N.choose (m - k) : ℝ) =
        ((m : ℝ) - k) / ((N : ℝ) - m + k + 1) := by
      have hcast : (N.choose (m - k) : ℝ) * ((m - k : ℕ) : ℝ) =
          (N.choose (m - (k + 1)) : ℝ) * ((N - (m - (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast by simpa [show m - (k + 1) + 1 = m - k by omega] using
          Nat.choose_succ_right_eq N (m - (k + 1))
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
      rw [div_eq_div_iff hch (by positivity)]; push_cast at hcast; linarith
    have hfac : ((m : ℝ) / ((N : ℝ) - m)) *
        ((1 - (((k + 1 : ℕ) : ℝ) - 1) / m) / (1 + ((k + 1 : ℕ) : ℝ) / ((N : ℝ) - m))) =
        ((m : ℝ) - k) / ((N : ℝ) - m + k + 1) := by
      push_cast; field_simp [hm0, hNm.ne', (by positivity : (N : ℝ) - m + k + 1 ≠ 0),
        (by positivity : 1 + ((k : ℝ) + 1) / ((N : ℝ) - m) ≠ 0)]; ring
    rw [← div_mul_div_cancel₀ (a := (N.choose (m - (k + 1)) : ℝ)) (c := (N.choose m : ℝ)) hch,
      hstep, ih (by omega),
      Finset.prod_Icc_succ_top (f := fun j ↦
        (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))) (by omega : 1 ≤ k + 1),
      pow_succ, ← hfac]; ring

/-- Exact factorization of the binomial upper tail `Bin(N, x).real (Set.Ici (N - m))` for
`0 < m < N` and `0 < x < 1`. -/
theorem binomial_real_Ici_sub_eq_choose_mul_sum {N m : ℕ} (hm0 : 0 < m) (hmN : m < N)
    (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    Bin(N, x).real (Set.Ici (N - m)) =
      (N.choose m : ℝ) * (x : ℝ) ^ (N - m) * (1 - (x : ℝ)) ^ m *
        ∑ k ∈ Finset.range (m + 1),
          ((m : ℝ) / N * (x : ℝ) / ((1 - (m : ℝ) / N) * (1 - (x : ℝ)))) ^ k *
            ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m)) := by
  rw [binomial_real_Ici_eq_sum]
  have hbij : ∑ j ∈ Finset.Icc (N - m) N, (N.choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (N - j) =
      ∑ k ∈ Finset.range (m + 1),
        (N.choose (m - k) : ℝ) * (x : ℝ) ^ (N - m + k) * (1 - (x : ℝ)) ^ (m - k) := by
    refine Finset.sum_nbij' (fun j ↦ j - (N - m)) (fun k ↦ N - m + k)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp; omega)
      (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
      (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega) fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [← Nat.choose_symm hj.2, show N - j = m - (j - (N - m)) by omega,
      show N - m + (j - (N - m)) = j by omega]
  rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1x : 1 - (x : ℝ) ≠ 0 := sub_ne_zero.mpr hx1.ne'
  have hNm : (0 : ℝ) < (N : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmN)
  have hch : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN.le).ne'
  have hmul : (N.choose (m - k) : ℝ) = (N.choose m : ℝ) * (((m : ℝ) / ((N : ℝ) - m)) ^ k *
      ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))) := by
    rw [← choose_sub_div_choose_eq_prod hmN hkm]; field_simp [hch]
  have hreq : (m : ℝ) / N * (x : ℝ) / ((1 - (m : ℝ) / N) * (1 - (x : ℝ))) =
      ((m : ℝ) / ((N : ℝ) - m)) * ((x : ℝ) / (1 - (x : ℝ))) := by
    rw [show 1 - (m : ℝ) / N = ((N : ℝ) - m) / N by field_simp [hN0]]
    field_simp [hN0, hNm.ne', h1x]
  have hpm : (1 - (x : ℝ)) ^ m = (1 - (x : ℝ)) ^ k * (1 - (x : ℝ)) ^ (m - k) := by
    rw [← pow_add, show k + (m - k) = m by omega]
  rw [hmul, hreq, mul_pow, div_pow, div_pow, pow_add, hpm]; field_simp [h1x]

private lemma ferranteLowerPoly_step {N j : ℕ} {t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t < 1)
    (hj : 1 ≤ j) :
    ferranteLowerPoly N t j * (1 + (j : ℝ) / ((1 - t) * N)) ≤
      ferranteLowerPoly N t (j - 1) * (1 - ((j : ℝ) - 1) / (t * N)) := by
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1; have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ ((j : ℝ) - 1) ^ 2 * ((j : ℝ) + 2 * t - 2) * (1 - t) := by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp
    · exact mul_nonneg (mul_nonneg (sq_nonneg _)
        (by linarith [show (2 : ℝ) ≤ j by exact_mod_cast hj2])) hs0.le
  have hb : 0 ≤ ((j : ℝ) ^ 3 + (2 * t - 1) * (j : ℝ) ^ 2) * t := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [show (j : ℝ) ^ 3 + (2 * t - 1) * (j : ℝ) ^ 2 = (j : ℝ) ^ 2 * ((j : ℝ) - 1 + 2 * t) by ring]
    positivity
  have hdiff : ferranteLowerPoly N t (j - 1) * (1 - ((j : ℝ) - 1) / (t * N)) -
        ferranteLowerPoly N t j * (1 + (j : ℝ) / ((1 - t) * N)) =
      (((j : ℝ) - 1) ^ 2 * ((j : ℝ) + 2 * t - 2) * (1 - t) +
        ((j : ℝ) ^ 3 + (2 * t - 1) * (j : ℝ) ^ 2) * t) / (2 * (1 - t) ^ 2 * t ^ 2 * N ^ 2) := by
    simp only [ferranteLowerPoly, Nat.cast_sub hj, Nat.cast_one]
    field_simp [hs0.ne', ht0.ne', hN_pos.ne']; ring
  linarith [div_nonneg (add_nonneg ha hb)
    (by positivity : 0 ≤ 2 * (1 - t) ^ 2 * t ^ 2 * (N : ℝ) ^ 2)]

/-- Uniform lower polynomial bound on the binomial tail ratio product for `0 < t < 1` and
`0 ≤ k ≤ t * N`. -/
theorem ferranteLowerPoly_le_prod {N k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hk : (k : ℝ) ≤ t * N) :
    ferranteLowerPoly N t k ≤
      ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / (t * N)) / (1 + (j : ℝ) / ((1 - t) * N)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk; linarith
    have hs0 : 0 < 1 - t := sub_pos.mpr ht1; have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hk_le : (k : ℝ) ≤ t * N := by
      linarith [show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith]
    have hnum : 0 ≤ 1 - (k : ℝ) / (t * N) := by
      rw [sub_nonneg, div_le_one (mul_pos ht0 hN_pos)]; exact hk_le
    have hden : 0 < 1 + ((k : ℝ) + 1) / ((1 - t) * N) := by positivity
    have hstep := ferranteLowerPoly_step hN ht0 ht1 (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
    rw [Finset.prod_Icc_succ_top (f := fun j ↦
      (1 - ((j : ℝ) - 1) / (t * N)) / (1 + (j : ℝ) / ((1 - t) * N))) (by omega : 1 ≤ k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hstep' : ferranteLowerPoly N t (k + 1) ≤
        ferranteLowerPoly N t k *
          ((1 - (k : ℝ) / (t * N)) / (1 + ((k : ℝ) + 1) / ((1 - t) * N))) := by
      rw [← mul_div_assoc]; exact (le_div_iff₀ hden).mpr hstep
    exact hstep'.trans (mul_le_mul_of_nonneg_right (ih hk_le) (div_nonneg hnum hden.le))

/-- Strict positivity `0 < U(k; N, t)` for `0 < t < 1 / 4`, `3 ≤ t * N`, and `0 ≤ k ≤ t * N`. -/
theorem ferranteUpperPoly_pos {N k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4)
    (hm : 3 ≤ t * N) (hk : (k : ℝ) ≤ t * N) : 0 < ferranteUpperPoly N t k := by
  have hs0 : 0 < 1 - t := by linarith
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hm; linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let s := 1 - t; let m := t * N; let α := (k : ℝ) / m
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg k) (by positivity)
  have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr hk
  have hid : 8 * (1 - t) ^ 2 * ferranteUpperPoly N t k =
      (m * α ^ 2 + (10 * t - 5) / 3 * α - 2 * s) ^ 2 + (2 / 9 + 28 / 9 * s * t) * α ^ 2 +
        (4 * t - 2) / (3 * m) * α + 16 / 3 * s * t * α + (4 * s ^ 2 - 8 / 3 * s * α) := by
    dsimp only [ferranteUpperPoly, α, m, s]; field_simp [hs0.ne', ht0.ne', hN_pos.ne']; ring
  have h3a : -(2 / (3 * m)) ≤ (4 * t - 2) / (3 * m) * α := by
    have hnum : -(2 / (3 * m)) ≤ (4 * t - 2) / (3 * m) := by rw [← neg_div]; gcongr; linarith
    have hneg : (4 * t - 2) / (3 * m) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    nlinarith
  have h4 : 1 / 4 < 4 * s ^ 2 - 8 / 3 * s * α := by
    have : 4 * s ^ 2 - 8 / 3 * s * α ≥ 4 * s ^ 2 - 8 / 3 * s := by nlinarith
    have : 4 * s ^ 2 - 8 / 3 * s - 1 / 4 = (s - 3 / 4) * (4 * s + 1 / 3) := by ring
    nlinarith [show 3 / 4 < s by dsimp only [s]; linarith]
  have h5 : 0 < 1 / 4 - 2 / (3 * m) := by rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  refine pos_of_mul_pos_right ?_ (by positivity : 0 ≤ 8 * (1 - t) ^ 2)
  rw [hid]
  linarith [sq_nonneg (m * α ^ 2 + (10 * t - 5) / 3 * α - 2 * s),
    show 0 ≤ (2 / 9 + 28 / 9 * s * t) * α ^ 2 by positivity,
    show 0 ≤ 16 / 3 * s * t * α by positivity]

private lemma ferranteUpperPoly_step {N j : ℕ} {t : ℝ} (hN : 0 < N) (ht0 : 0 < t) (ht1 : t < 1)
    (hj : 1 ≤ j) :
    ferranteUpperPoly N t (j - 1) * (1 - ((j : ℝ) - 1) / (t * N)) ≤
      ferranteUpperPoly N t j * (1 + (j : ℝ) / ((1 - t) * N)) := by
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1; have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hquad : ∀ u : ℕ, 0 ≤ 5 * (u : ℝ) ^ 2 - 6 * (1 - t) * u + 1 := fun u ↦ by
    rcases u with _ | _ | u
    · simp
    · push_cast; linarith
    · have : (2 : ℝ) ≤ (u + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ u + 2)
      nlinarith
  let E1 := ((j : ℝ) - 1) ^ 2 * (((j : ℝ) - 2) * ((j : ℝ) - 3) * (3 * (j : ℝ) - 4) +
    4 * t * (5 * ((j - 1 : ℕ) : ℝ) ^ 2 - 6 * (1 - t) * ((j - 1 : ℕ) : ℝ) + 1))
  let E2 := (j : ℝ) ^ 2 * (((j : ℝ) - 1) * ((j : ℝ) - 2) * (3 * (j : ℝ) - 1) +
    4 * t * (5 * (j : ℝ) ^ 2 - 6 * (1 - t) * j + 1))
  have hE1 : 0 ≤ E1 := by
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp [E1]
    · have hc1 : 0 ≤ ((j : ℝ) - 2) * ((j : ℝ) - 3) * (3 * (j : ℝ) - 4) := by
        rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | hj4
        · norm_num
        · norm_num
        · have : (4 : ℝ) ≤ j := by exact_mod_cast hj4
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      exact mul_nonneg (sq_nonneg _) (add_nonneg hc1 (mul_nonneg (by positivity) (hquad (j - 1))))
  have hE2 : 0 ≤ E2 := by
    have hc2 : 0 ≤ ((j : ℝ) - 1) * ((j : ℝ) - 2) * (3 * (j : ℝ) - 1) := by
      rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
      · norm_num
      · norm_num
      · have : (3 : ℝ) ≤ j := by exact_mod_cast hj3
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    exact mul_nonneg (sq_nonneg _) (add_nonneg hc2 (mul_nonneg (by positivity) (hquad j)))
  have hdiff : ferranteUpperPoly N t j * (1 + (j : ℝ) / ((1 - t) * N)) -
        ferranteUpperPoly N t (j - 1) * (1 - ((j : ℝ) - 1) / (t * N)) =
      (E2 * t + E1 * (1 - t)) / (24 * (1 - t) ^ 3 * t ^ 3 * N ^ 3) := by
    simp only [ferranteUpperPoly, E1, E2, Nat.cast_sub hj, Nat.cast_one]
    field_simp [hs0.ne', ht0.ne', hN_pos.ne']; ring
  linarith [div_nonneg (add_nonneg (mul_nonneg hE2 ht0.le) (mul_nonneg hE1 hs0.le))
    (by positivity : 0 ≤ 24 * (1 - t) ^ 3 * t ^ 3 * (N : ℝ) ^ 3)]

/-- Uniform upper polynomial bound on the binomial tail ratio product for `0 < t < 1` and
`0 ≤ k ≤ t * N`. -/
theorem prod_le_ferranteUpperPoly {N k : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hk : (k : ℝ) ≤ t * N) :
    ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / (t * N)) / (1 + (j : ℝ) / ((1 - t) * N)) ≤
      ferranteUpperPoly N t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hk; linarith
    have hs0 : 0 < 1 - t := sub_pos.mpr ht1; have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hk_le : (k : ℝ) ≤ t * N := by
      linarith [show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith]
    have hnum : 0 ≤ 1 - (k : ℝ) / (t * N) := by
      rw [sub_nonneg, div_le_one (mul_pos ht0 hN_pos)]; exact hk_le
    have hden : 0 < 1 + ((k : ℝ) + 1) / ((1 - t) * N) := by positivity
    have hstep := ferranteUpperPoly_step hN ht0 ht1 (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
    rw [Finset.prod_Icc_succ_top (f := fun j ↦
      (1 - ((j : ℝ) - 1) / (t * N)) / (1 + (j : ℝ) / ((1 - t) * N))) (by omega : 1 ≤ k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hstep' : ferranteUpperPoly N t k *
          ((1 - (k : ℝ) / (t * N)) / (1 + ((k : ℝ) + 1) / ((1 - t) * N))) ≤
        ferranteUpperPoly N t (k + 1) := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hden).mpr hstep
    exact (mul_le_mul_of_nonneg_right (ih hk_le) (div_nonneg hnum hden.le)).trans hstep'

private lemma descFactorial_cast_le4 (k : ℕ) :
    (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) ∧
      (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) ∧
      (k.descFactorial 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases k with _ | k
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  · rcases k with _ | _ | k
    · simp
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_one]
      push_cast; ring
  · rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
        Nat.descFactorial_one]; push_cast; ring

private lemma hasSum_pow_mul_geometric_all {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ r ^ k) (1 / (1 - r)) ∧
      HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) ∧
      HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k) (r * (1 + r) / (1 - r) ^ 3) ∧
      HasSum (fun k : ℕ ↦ (k : ℝ) ^ 3 * r ^ k) (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) ∧
      HasSum (fun k : ℕ ↦ (k : ℝ) ^ 4 * r ^ k)
        (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have h0 : HasSum (fun k : ℕ ↦ r ^ k) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1
  have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * r ^ k) (r / (1 - r) ^ 2) := by
    simpa using hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 hnorm
  have hd2 := hasSum_descFactorial_mul_geometric_of_norm_lt_one 2 hnorm
  have hd3 := hasSum_descFactorial_mul_geometric_of_norm_lt_one 3 hnorm
  have hd4 := hasSum_descFactorial_mul_geometric_of_norm_lt_one 4 hnorm
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · have hs := hd2.add h1
    rw [show (2 : ℕ).factorial * r ^ 2 / (1 - r) ^ 3 + r / (1 - r) ^ 2 =
      r * (1 + r) / (1 - r) ^ 3 by norm_num [Nat.factorial]; field_simp [hr1']; ring] at hs
    exact hs.congr_fun fun k ↦ by rw [(descFactorial_cast_le4 k).1]; ring
  · have hs := (hd3.add (hd2.mul_left 3)).add h1
    rw [show (3 : ℕ).factorial * r ^ 3 / (1 - r) ^ 4 +
        3 * ((2 : ℕ).factorial * r ^ 2 / (1 - r) ^ 3) +
        r / (1 - r) ^ 2 = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 by
      norm_num [Nat.factorial]; field_simp [hr1']; ring] at hs
    exact hs.congr_fun fun k ↦ by
      rw [(descFactorial_cast_le4 k).1, (descFactorial_cast_le4 k).2.1]; ring
  · have hs := ((hd4.add (hd3.mul_left 6)).add (hd2.mul_left 7)).add h1
    rw [show (4 : ℕ).factorial * r ^ 4 / (1 - r) ^ 5 +
        6 * ((3 : ℕ).factorial * r ^ 3 / (1 - r) ^ 4) +
        7 * ((2 : ℕ).factorial * r ^ 2 / (1 - r) ^ 3) + r / (1 - r) ^ 2 =
        r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5 by
      norm_num [Nat.factorial]; field_simp [hr1']; ring] at hs
    exact hs.congr_fun fun k ↦ by
      rw [(descFactorial_cast_le4 k).1, (descFactorial_cast_le4 k).2.1,
        (descFactorial_cast_le4 k).2.2]; ring

/-- Exact evaluation of the infinite geometric-polynomial sum `∑' k, r ^ k * L(k; N, t)`. -/
theorem hasSum_ferranteLowerPoly {N : ℕ} (hN : 0 < N) {x t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (ht0 : 0 < t) (htx : t < 1 - x) :
    HasSum (fun k : ℕ ↦ (t * x / ((1 - t) * (1 - x))) ^ k * ferranteLowerPoly N t k)
      (((1 - t) * (1 - x) / (1 - x - t)) * (1 - (1 / (N : ℝ)) * (t * x / (1 - x - t) ^ 2))) := by
  set r := t * x / ((1 - t) * (1 - x))
  have hs0 : 0 < 1 - t := by linarith
  have hx0' : 0 < 1 - x := sub_pos.mpr hx1
  have hxt0 : 0 < 1 - x - t := sub_pos.mpr htx
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg ht0.le hx0) (mul_pos hs0 hx0').le
  have hr1 : r < 1 := by rw [div_lt_one (mul_pos hs0 hx0')]; nlinarith
  obtain ⟨h0, h1, h2, _, _⟩ := hasSum_pow_mul_geometric_all hr0 hr1
  have hsum := h0.sub ((h2.mul_left (1 / (2 * (1 - t) * t * N))).add
    (h1.mul_left ((2 * t - 1) / (2 * (1 - t) * t * N))))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1mr : 1 - r = (1 - x - t) / ((1 - t) * (1 - x)) := by
    dsimp only [r]; field_simp [hs0.ne', hx0'.ne']; ring
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  rw [show 1 / (1 - r) - (1 / (2 * (1 - t) * t * N) * (r * (1 + r) / (1 - r) ^ 3) +
      (2 * t - 1) / (2 * (1 - t) * t * N) * (r / (1 - r) ^ 2)) =
      ((1 - t) * (1 - x) / (1 - x - t)) * (1 - (1 / (N : ℝ)) * (t * x / (1 - x - t) ^ 2)) by
    calc 1 / (1 - r) - _ = 1 / (1 - r) *
        (1 - r * ((1 + r) + (2 * t - 1) * (1 - r)) / (2 * (1 - t) * t * N * (1 - r) ^ 2)) := by
          field_simp [h1r, hs0.ne', ht0.ne', hN_pos.ne']
      _ = _ := by
          rw [show (1 + r) + (2 * t - 1) * (1 - r) = 2 * (t + (1 - t) * r) by ring,
            show t + (1 - t) * r = t / (1 - x) by
              dsimp only [r]; field_simp [hs0.ne', hx0'.ne']; ring, h1mr]
          dsimp only [r]; field_simp [hs0.ne', hx0'.ne', ht0.ne', hN_pos.ne', hxt0.ne']] at hsum
  exact hsum.congr_fun fun k ↦ by simp only [ferranteLowerPoly]; ring

/-- Exact evaluation of the infinite geometric-polynomial sum `∑' k, r ^ k * U(k; N, t)`. -/
theorem hasSum_ferranteUpperPoly {N : ℕ} (hN : 0 < N) {x t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (ht0 : 0 < t) (htx : t < 1 - x) :
    HasSum (fun k : ℕ ↦ (t * x / ((1 - t) * (1 - x))) ^ k * ferranteUpperPoly N t k)
      (((1 - t) * (1 - x) / (1 - x - t)) *
        (1 - (1 / (N : ℝ)) * (t * x / (1 - x - t) ^ 2) +
          (1 / (N : ℝ) ^ 2) *
            (t * x * (1 - x ^ 2 - t * (1 - 2 * x)) / (1 - x - t) ^ 4))) := by
  set r := t * x / ((1 - t) * (1 - x))
  have hs0 : 0 < 1 - t := by linarith
  have hx0' : 0 < 1 - x := sub_pos.mpr hx1
  have hxt0 : 0 < 1 - x - t := sub_pos.mpr htx
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg ht0.le hx0) (mul_pos hs0 hx0').le
  have hr1 : r < 1 := by rw [div_lt_one (mul_pos hs0 hx0')]; nlinarith
  obtain ⟨_, h1, h2, h3, h4⟩ := hasSum_pow_mul_geometric_all hr0 hr1
  set D := 24 * (1 - t) ^ 2 * t ^ 2 * (N : ℝ) ^ 2
  have hsum := (hasSum_ferranteLowerPoly hN hx0 hx1 ht0 htx).add
    ((((h4.mul_left (3 / D)).add (h3.mul_left ((20 * t - 10) / D))).add
      (h2.mul_left ((9 - 24 * (1 - t) * t) / D))).add (h1.mul_left ((4 * t - 2) / D)))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  set P := 3 * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) + (20 * t - 10) * (1 + 4 * r + r ^ 2) * (1 - r) +
    (9 - 24 * (1 - t) * t) * (1 + r) * (1 - r) ^ 2 + (4 * t - 2) * (1 - r) ^ 3
  have h1mr : 1 - r = (1 - x - t) / ((1 - t) * (1 - x)) := by
    dsimp only [r]; field_simp [hs0.ne', hx0'.ne']; ring
  have hP_eq : P = 24 * (1 - t) ^ 2 * t ^ 2 * (1 - x ^ 2 - t * (1 - 2 * x)) /
      ((1 - t) ^ 3 * (1 - x) ^ 3) := by
    rw [eq_div_iff (by positivity), ← mul_pow]
    dsimp only [P]; rw [h1mr]; dsimp only [r]; field_simp [hs0.ne', hx0'.ne']; ring
  have hterm : 3 / D * (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) +
      (20 * t - 10) / D * (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) +
      (9 - 24 * (1 - t) * t) / D * (r * (1 + r) / (1 - r) ^ 3) +
      (4 * t - 2) / D * (r / (1 - r) ^ 2) = ((1 - t) * (1 - x) / (1 - x - t)) *
        ((1 / (N : ℝ) ^ 2) * (t * x * (1 - x ^ 2 - t * (1 - 2 * x)) / (1 - x - t) ^ 4)) := by
    rw [show 3 / D * (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) +
        (20 * t - 10) / D * (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) +
        (9 - 24 * (1 - t) * t) / D * (r * (1 + r) / (1 - r) ^ 3) +
        (4 * t - 2) / D * (r / (1 - r) ^ 2) = r / (D * (1 - r) ^ 5) * P by
      dsimp only [P]; field_simp [(by positivity : D ≠ 0), hr1'], hP_eq, h1mr]
    dsimp only [r, D]; field_simp [hs0.ne', hx0'.ne', ht0.ne', hN_pos.ne', hxt0.ne']
  rw [hterm] at hsum
  have hrhs : ((1 - t) * (1 - x) / (1 - x - t)) * (1 - (1 / (N : ℝ)) * (t * x / (1 - x - t) ^ 2)) +
      ((1 - t) * (1 - x) / (1 - x - t)) *
        ((1 / (N : ℝ) ^ 2) * (t * x * (1 - x ^ 2 - t * (1 - 2 * x)) / (1 - x - t) ^ 4)) =
      ((1 - t) * (1 - x) / (1 - x - t)) *
        (1 - (1 / (N : ℝ)) * (t * x / (1 - x - t) ^ 2) +
          (1 / (N : ℝ) ^ 2) *
            (t * x * (1 - x ^ 2 - t * (1 - 2 * x)) / (1 - x - t) ^ 4)) := by ring
  rw [hrhs] at hsum
  exact hsum.congr_fun fun k ↦ by simp only [ferranteUpperPoly, ferranteLowerPoly, D]; ring

private lemma ferranteLowerPoly_neg_of_lt {N m k : ℕ} {t : ℝ} (hm : 1 ≤ m) (hmk : m < k)
    (ht0 : 0 < t) (ht1 : t < 1) (htm : t * N = m) : ferranteLowerPoly N t k ≤ 0 := by
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk_ge : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
  have hN_pos : (0 : ℝ) < N := by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  simp only [ferranteLowerPoly, sub_nonpos, one_le_div (by positivity : 0 < 2 * (1 - t) * t * N)]
  nlinarith

private lemma ferranteUpperPoly_pos_of_lt {N m k : ℕ} {t : ℝ} (hm : 7 ≤ m) (hmk : m < k)
    (ht0 : 0 < t) (ht1 : t < 1 / 4) (htm : t * N = m) : 0 ≤ ferranteUpperPoly N t k := by
  have hs0 : 0 < 1 - t := by linarith
  have hm_ge : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hk_ge : (8 : ℝ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
  have hm_le : (m : ℝ) ≤ (k : ℝ) - 1 := by
    have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
    linarith
  have hN0 : (0 : ℝ) < N := by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hident : 24 * (1 - t) ^ 2 * (m : ℝ) ^ 2 * ferranteUpperPoly N t k =
      (k : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - 10 * (k : ℝ) - 12 * (1 - t) * m) + 20 * t * (k : ℝ) ^ 3 +
        ((9 - 24 * (1 - t) * t) * (k : ℝ) ^ 2 + (4 * t - 2) * k) +
        12 * (1 - t) * (m : ℝ) * (1 - 2 * t) * k + 24 * (1 - t) ^ 2 * (m : ℝ) ^ 2 := by
    simp only [ferranteUpperPoly]; field_simp [hs0.ne', ht0.ne', hN0.ne']; rw [← htm]; ring
  have h1 : 0 ≤ 3 * (k : ℝ) ^ 2 - 10 * (k : ℝ) - 12 * (1 - t) * m := by
    have : (1 - t) * m ≤ (k : ℝ) - 1 := by nlinarith
    nlinarith
  have h2 : 0 ≤ (9 - 24 * (1 - t) * t) * (k : ℝ) ^ 2 + (4 * t - 2) * k := by
    have : (1 - t) * t < 1 / 4 := by nlinarith
    nlinarith
  have h3 : 0 < 1 - 2 * t := by linarith
  exact nonneg_of_mul_nonneg_right (by rw [hident]; positivity) (by positivity)

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hlo : u / (1 + u) ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos one_pos h1u)
    rw [one_div, Real.log_inv] at hinv
    linarith [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp [h1u.ne']; ring]
  rw [abs_le]; refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1u, sq_nonneg u]⟩
  have hbd : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u]; nlinarith [sq_nonneg u, (abs_le.mp hu).1]
  linarith [show u - u / (1 + u) = u ^ 2 / (1 + u) by field_simp [h1u.ne']; ring]

private lemma abs_robbinsRem_sub_inv_twelve_lt {n : ℕ} (hn : 1 ≤ n) :
    |Real.robbinsRem n - 1 / (12 * (n : ℝ))| < 1 / (360 * (n : ℝ) ^ 3) := by
  rw [Real.robbinsRem_eq_binetMu hn]
  have h := Real.abs_binetMu_sub_sum_lt (by exact_mod_cast hn : (0 : ℝ) < n) 1
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  simp only [Finset.sum_range_one, mul_zero, mul_one, hb4] at h; norm_num at h
  rwa [show (1 / 6 : ℝ) / (2 * (n : ℝ)) = 1 / (12 * n) by ring,
    show (1 / 30 : ℝ) / (12 * (n : ℝ) ^ 3) = 1 / (360 * n ^ 3) by ring] at h

private lemma log_factorial_eq (n : ℕ) : Real.log (n ! : ℝ) =
    (n : ℝ) * Real.log n - n + Real.log (2 * Real.pi * n) / 2 + Real.robbinsRem n := by
  rw [Real.robbinsRem_def]; ring

private lemma ferrante_choose_log_decomp {N m : ℕ} {x : unitInterval} (hm0 : 0 < m) (hmN : m < N)
    (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    Real.log (N.choose m : ℝ) + ((N - m : ℕ) : ℝ) * Real.log (x : ℝ) +
        (m : ℝ) * Real.log (1 - (x : ℝ)) =
      -(((m : ℝ) / N) * Real.log (((m : ℝ) / N) / (1 - (x : ℝ))) +
          (1 - (m : ℝ) / N) * Real.log ((1 - (m : ℝ) / N) / (x : ℝ))) * N -
        (1 / 2 : ℝ) * Real.log N -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((m : ℝ) / N) * (1 - (m : ℝ) / N)) +
        (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem (N - m)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set t := (m : ℝ) / N; have ht0 : 0 < t := div_pos (by exact_mod_cast hm0) hN_pos
  have hs0 : 0 < 1 - t := by
    dsimp only [t]; rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast hmN
  have htm : (m : ℝ) = t * N := by dsimp only [t]; field_simp [hN_pos.ne']
  have hNm : ((N - m : ℕ) : ℝ) = (1 - t) * N := by rw [Nat.cast_sub hmN.le, htm]; ring
  have hfac : (N.choose m : ℝ) = (N ! : ℝ) / ((m ! : ℝ) * ((N - m)! : ℝ)) := by
    have hnat : (N.choose m : ℝ) * (m ! : ℝ) * ((N - m)! : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN.le
    rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))]; linarith
  have hlogpi : Real.log (2 * Real.pi * (N : ℝ)) / 2 - Real.log (2 * Real.pi * (m : ℝ)) / 2 -
      Real.log (2 * Real.pi * ((N - m : ℕ) : ℝ)) / 2 =
      -(1 / 2 : ℝ) * Real.log N - (1 / 2 : ℝ) * Real.log (2 * Real.pi * t * (1 - t)) := by
    rw [htm, hNm, ← sub_div, ← sub_div, ← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity),
      show 2 * Real.pi * (N : ℝ) / (2 * Real.pi * (t * N)) / (2 * Real.pi * ((1 - t) * N)) =
        (N * (2 * Real.pi * t * (1 - t)))⁻¹ by field_simp [ht0.ne', hs0.ne', hN_pos.ne'],
      Real.log_inv, Real.log_mul hN_pos.ne' (by positivity)]; ring
  rw [hfac, Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    log_factorial_eq N, log_factorial_eq m, log_factorial_eq (N - m),
    show Real.log (m : ℝ) = Real.log t + Real.log N by rw [htm, Real.log_mul ht0.ne' hN_pos.ne'],
    show Real.log ((N - m : ℕ) : ℝ) = Real.log (1 - t) + Real.log N by
      rw [hNm, Real.log_mul hs0.ne' hN_pos.ne'],
    Real.log_div ht0.ne' (sub_pos.mpr hx1).ne', Real.log_div hs0.ne' hx0.ne']
  rw [htm, hNm] at hlogpi ⊢; linear_combination hlogpi

private lemma ferrante_robbins_rem_le {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ N) :
    |(Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem (N - m)) -
        (1 / (N : ℝ)) * (1 / 12 - 1 / (12 * ((m : ℝ) / N) * (1 - (m : ℝ) / N)))| ≤
      (1 / 120 : ℝ) * (1 / (((m : ℝ) / N) ^ 3 * (N : ℝ) ^ 3)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set t := (m : ℝ) / N; have ht0 : 0 < t := div_pos (by exact_mod_cast hm) hN_pos
  have hs0 : 0 < 1 - t := by
    dsimp only [t]; rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast (by omega : m < N)
  have htm : t * N = m := by dsimp only [t]; field_simp [hN_pos.ne']
  have h1 : 1 / (360 * (N : ℝ) ^ 3) ≤ 1 / (360 * (m : ℝ) ^ 3) := by
    gcongr; exact_mod_cast (by omega : m ≤ N)
  have h2 : 1 / (360 * ((N - m : ℕ) : ℝ) ^ 3) ≤ 1 / (360 * (m : ℝ) ^ 3) := by
    gcongr; exact_mod_cast (by omega : m ≤ N - m)
  have hinv : 1 / (12 * (N : ℝ)) - 1 / (12 * m) - 1 / (12 * ((N - m : ℕ) : ℝ)) =
      (1 / (N : ℝ)) * (1 / 12 - 1 / (12 * t * (1 - t))) := by
    rw [Nat.cast_sub (by omega : m ≤ N), ← htm]; field_simp [ht0.ne', hs0.ne', hN_pos.ne']; ring
  rw [show (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem (N - m)) -
        (1 / (N : ℝ)) * (1 / 12 - 1 / (12 * t * (1 - t))) =
      (Real.robbinsRem N - 1 / (12 * (N : ℝ))) - (Real.robbinsRem m - 1 / (12 * (m : ℝ))) -
        (Real.robbinsRem (N - m) - 1 / (12 * ((N - m : ℕ) : ℝ))) by rw [← hinv]; ring]
  calc |(_ - _) - _| ≤ |Real.robbinsRem N - 1 / (12 * (N : ℝ))| +
        |Real.robbinsRem m - 1 / (12 * (m : ℝ))| +
        |Real.robbinsRem (N - m) - 1 / (12 * ((N - m : ℕ) : ℝ))| :=
        (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ 1 / (360 * (m : ℝ) ^ 3) + 1 / (360 * (m : ℝ) ^ 3) + 1 / (360 * (m : ℝ) ^ 3) := by
        linarith [abs_robbinsRem_sub_inv_twelve_lt (by omega : 1 ≤ N),
          abs_robbinsRem_sub_inv_twelve_lt hm,
          abs_robbinsRem_sub_inv_twelve_lt (by omega : 1 ≤ N - m), h1, h2]
    _ = (1 / 120 : ℝ) * (1 / (t ^ 3 * (N : ℝ) ^ 3)) := by
        rw [← htm]; field_simp [ht0.ne', hN_pos.ne']; ring

private lemma ferrante_sum_log_rem_le {N m : ℕ} {x : unitInterval} {δ : ℝ}
    (hx0 : 0 ≤ (x : ℝ)) (hx1 : (x : ℝ) < 1) (hδ0 : 0 < δ) (hδ_quart : δ < 1 / 4)
    (hδ_x : δ < 1 - (x : ℝ)) (hm : 7 ≤ m) (htd : (m : ℝ) / N < δ)
    (hN_lb : 8 / (1 - (x : ℝ) - δ) ^ 4 ≤ (N : ℝ)) (hN1 : (1 : ℝ) ≤ N) :
    0 < ∑ k ∈ Finset.range (m + 1),
        ((m : ℝ) / N * (x : ℝ) / ((1 - (m : ℝ) / N) * (1 - (x : ℝ)))) ^ k *
          ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m)) ∧
      |Real.log (∑ k ∈ Finset.range (m + 1),
          ((m : ℝ) / N * (x : ℝ) / ((1 - (m : ℝ) / N) * (1 - (x : ℝ)))) ^ k *
            ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))) -
          (-Real.log ((1 - (x : ℝ) - (m : ℝ) / N) / ((1 - (x : ℝ)) * (1 - (m : ℝ) / N))) -
            (1 / (N : ℝ)) * (((m : ℝ) / N) * (x : ℝ) / (1 - (x : ℝ) - (m : ℝ) / N) ^ 2))| ≤
        (2 / (1 - (x : ℝ) - δ) ^ 4 +
          2 * (1 / (1 - (x : ℝ) - δ) ^ 2 + 2 / (1 - (x : ℝ) - δ) ^ 4) ^ 2) / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by positivity
  set t := (m : ℝ) / N; set η := 1 - (x : ℝ) - δ
  have hη0 : 0 < η := sub_pos.mpr hδ_x; have hη1 : η ≤ 1 := by linarith
  have ht0 : 0 < t := div_pos (by exact_mod_cast (by omega : 0 < m)) hN_pos
  have ht_q : t < 1 / 4 := htd.trans hδ_quart; have htx : t < 1 - (x : ℝ) := htd.trans hδ_x
  have hxt0 : 0 < 1 - (x : ℝ) - t := sub_pos.mpr htx; have hs0 : 0 < 1 - t := by linarith
  have htm : t * N = m := by dsimp only [t]; field_simp [hN_pos.ne']
  have hNm_pos : 0 < (N : ℝ) - m := by
    have hmN : (m : ℝ) < N := by nlinarith
    exact sub_pos.mpr hmN
  have hN0_nat : 0 < N := by exact_mod_cast hN_pos
  set P : ℕ → ℝ := fun k ↦
    ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))
  set r := t * (x : ℝ) / ((1 - t) * (1 - (x : ℝ)))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (mul_pos hs0 (sub_pos.mpr hx1))]; nlinarith
  set S := ∑ k ∈ Finset.range (m + 1), r ^ k * P k
  have hP_nn : ∀ k ∈ Finset.range (m + 1), 0 ≤ P k := fun k hk ↦
    Finset.prod_nonneg fun j hj ↦ div_nonneg (sub_nonneg.mpr <| (div_le_one
      (by exact_mod_cast (by omega : 0 < m))).mpr <| by
        have : (j : ℝ) ≤ (m : ℝ) + 1 := by
          exact_mod_cast
            (by simp only [Finset.mem_Icc, Finset.mem_range] at hj hk; omega : j ≤ m + 1)
        linarith) (by positivity)
  have hS_pos : 0 < S := by
    have h0 : r ^ 0 * P 0 = 1 := by simp [P]
    linarith [Finset.single_le_sum (fun k hk ↦ mul_nonneg (pow_nonneg hr0 k) (hP_nn k hk))
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  refine ⟨hS_pos, ?_⟩
  have hsumL := hasSum_ferranteLowerPoly hN0_nat hx0 hx1 ht0 htx
  have hsumU := hasSum_ferranteUpperPoly hN0_nat hx0 hx1 ht0 htx
  set A := t * (x : ℝ) / (1 - (x : ℝ) - t) ^ 2
  set B := t * (x : ℝ) * (1 - (x : ℝ) ^ 2 - t * (1 - 2 * (x : ℝ))) / (1 - (x : ℝ) - t) ^ 4
  set uL := -(1 / (N : ℝ)) * A; set uU := -(1 / (N : ℝ)) * A + (1 / (N : ℝ) ^ 2) * B
  have hsN_eq : (1 - t) * N = (N : ℝ) - m := by rw [← htm]; ring
  have hSL_le_S : ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) * (1 + uL) ≤ S := by
    have hsplit := hsumL.summable.sum_add_tsum_nat_add (m + 1)
    have htail : ∑' k : ℕ, r ^ (k + (m + 1)) * ferranteLowerPoly N t (k + (m + 1)) ≤ 0 :=
      tsum_nonpos fun k ↦ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _)
        (ferranteLowerPoly_neg_of_lt (by omega) (by omega : m < k + (m + 1)) ht0 (by linarith) htm)
    have hfin : ∑ k ∈ Finset.range (m + 1), r ^ k * ferranteLowerPoly N t k ≤ S :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by
        have hk_le : (k : ℝ) ≤ t * N := by
          rw [htm]; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simpa only [P, htm, hsN_eq] using
          ferranteLowerPoly_le_prod (k := k) ht0 (by linarith) hk_le)
        (pow_nonneg hr0 k)
    rw [hsumL.tsum_eq] at hsplit; dsimp only [uL] at *
    have hmul_eq : ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) * (1 + -(1 / (N : ℝ)) * A) =
        ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) * (1 - (1 / (N : ℝ)) * A) := by ring
    linarith only [hsplit, htail, hfin, hmul_eq]
  have hS_le_SU : S ≤ ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) * (1 + uU) := by
    have hsplit := hsumU.summable.sum_add_tsum_nat_add (m + 1)
    have htail : 0 ≤ ∑' k : ℕ, r ^ (k + (m + 1)) * ferranteUpperPoly N t (k + (m + 1)) :=
      tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hr0 _)
        (ferranteUpperPoly_pos_of_lt hm (by omega : m < k + (m + 1)) ht0 ht_q htm)
    have hfin : S ≤ ∑ k ∈ Finset.range (m + 1), r ^ k * ferranteUpperPoly N t k :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by
        have hk_le : (k : ℝ) ≤ t * N := by
          rw [htm]; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simpa only [P, htm, hsN_eq] using
          prod_le_ferranteUpperPoly (k := k) ht0 (by linarith) hk_le)
        (pow_nonneg hr0 k)
    rw [hsumU.tsum_eq] at hsplit; dsimp only [uU] at *
    have hmul_eq :
        ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) *
            (1 + (-(1 / (N : ℝ)) * A + (1 / (N : ℝ) ^ 2) * B)) =
          ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) *
            (1 - (1 / (N : ℝ)) * A + (1 / (N : ℝ) ^ 2) * B) := by ring
    linarith only [hsplit, htail, hfin, hmul_eq]
  have hη_le : η ≤ 1 - (x : ℝ) - t := by dsimp only [η]; linarith only [htd]
  have hA_nn : 0 ≤ A := by positivity
  have htx_le : t * (x : ℝ) ≤ 1 :=
    (mul_le_of_le_one_right ht0.le hx1.le).trans (by linarith only [ht_q])
  have hA_le : A ≤ 1 / η ^ 2 :=
    div_le_div₀ zero_le_one htx_le (sq_pos_of_pos hη0) (pow_le_pow_left₀ hη0.le hη_le 2)
  have hB_le : |B| ≤ 2 / η ^ 4 := by
    have h1 : |1 - (x : ℝ) ^ 2 - t * (1 - 2 * (x : ℝ))| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [hx0, hx1, ht0, ht_q]
    have hnum : |t * (x : ℝ) * (1 - (x : ℝ) ^ 2 - t * (1 - 2 * (x : ℝ)))| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg ht0.le hx0)]
      exact (mul_le_mul htx_le h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    rw [show |B| = _ / (1 - (x : ℝ) - t) ^ 4 by
      dsimp only [B]; rw [abs_div, abs_of_pos (pow_pos hxt0 4)]]
    exact div_le_div₀ (by positivity) hnum (pow_pos hη0 4) (pow_le_pow_left₀ hη0.le hη_le 4)
  have hη_sq : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
  have h24 : 1 / η ^ 2 ≤ 1 / η ^ 4 := div_le_div_of_nonneg_left zero_le_one (pow_pos hη0 4)
    (by rw [show η ^ 4 = η ^ 2 * η ^ 2 by ring]; exact mul_le_of_le_one_right (sq_nonneg η) hη_sq)
  have hN8 : 8 * (1 / η ^ 4) ≤ (N : ℝ) := by
    linarith only [hN_lb, show 8 / η ^ 4 = 8 * (1 / η ^ 4) by ring]
  have hAN : A / (N : ℝ) ≤ 1 / 4 :=
    (div_le_iff₀ hN_pos).mpr (by linarith only [hA_le, h24, hN8])
  have hBN2 : |B| / (N : ℝ) ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr (by
    linarith only [hB_le, hN8, le_self_pow₀ hN1 (by norm_num : 2 ≠ 0),
      show 2 / η ^ 4 = 2 * (1 / η ^ 4) by ring])
  have huL_abs : |uL| = A / (N : ℝ) := by
    dsimp only [uL]; rw [neg_mul, abs_neg, one_div, inv_mul_eq_div, abs_div,
      abs_of_nonneg hA_nn, abs_of_pos hN_pos]
  have huU_abs : |uU| ≤ A / (N : ℝ) + |B| / (N : ℝ) ^ 2 := by
    dsimp only [uU]
    calc |-(1 / (N : ℝ)) * A + (1 / (N : ℝ) ^ 2) * B|
        ≤ |-(1 / (N : ℝ)) * A| + |(1 / (N : ℝ) ^ 2) * B| := abs_add_le _ _
      _ = A / (N : ℝ) + |B| / (N : ℝ) ^ 2 := by
        rw [neg_mul, abs_neg, abs_mul, abs_mul, one_div, one_div, abs_of_pos (inv_pos.mpr hN_pos),
          abs_of_nonneg hA_nn, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hN_pos))]; ring
  have huL_bd : |uL| ≤ 1 / 2 := by linarith only [huL_abs, hAN]
  have huU_bd : |uU| ≤ 1 / 2 := by linarith only [huU_abs, hAN, hBN2]
  have h1uL : 0 < 1 + uL := by linarith only [(abs_le.mp huL_bd).1]
  have h1uU : 0 < 1 + uU := by linarith only [(abs_le.mp huU_bd).1]
  have hfac_pos : 0 < (1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t) := by positivity
  have hlog_S_lo : Real.log ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) + Real.log (1 + uL) ≤
      Real.log S := by
    rw [← Real.log_mul hfac_pos.ne' h1uL.ne']
    exact Real.log_le_log (mul_pos hfac_pos h1uL) hSL_le_S
  have hlog_S_hi : Real.log S ≤
      Real.log ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) + Real.log (1 + uU) := by
    rw [← Real.log_mul hfac_pos.ne' h1uU.ne']; exact Real.log_le_log hS_pos hS_le_SU
  have hlog_fac : Real.log ((1 - t) * (1 - (x : ℝ)) / (1 - (x : ℝ) - t)) =
      -Real.log ((1 - (x : ℝ) - t) / ((1 - (x : ℝ)) * (1 - t))) := by
    rw [← Real.log_inv, inv_div, mul_comm (1 - t) (1 - (x : ℝ))]
  have hremL := abs_log_one_add_sub_le huL_bd; have hremU := abs_log_one_add_sub_le huU_bd
  have huL2 : 2 * uL ^ 2 ≤ (2 / η ^ 4 + 2 * (1 / η ^ 2 + 2 / η ^ 4) ^ 2) / (N : ℝ) ^ 2 := by
    have hsq : uL ^ 2 = A ^ 2 / (N : ℝ) ^ 2 := by dsimp only [uL]; ring
    have hA2 : A ^ 2 ≤ (1 / η ^ 2 + 2 / η ^ 4) ^ 2 :=
      pow_le_pow_left₀ hA_nn (by linarith only [hA_le, show 0 ≤ 2 / η ^ 4 by positivity]) 2
    rw [hsq, mul_div_assoc']; exact div_le_div_of_nonneg_right
      (by linarith only [hA2, show 0 ≤ 2 / η ^ 4 by positivity]) (sq_nonneg _)
  have huU_le : |uU| ≤ (1 / η ^ 2 + 2 / η ^ 4) / (N : ℝ) := by
    have hBN' : |B| / (N : ℝ) ^ 2 ≤ (2 / η ^ 4) / (N : ℝ) :=
      div_le_div₀ (by positivity) hB_le hN_pos (le_self_pow₀ hN1 (by norm_num))
    have hAN' := div_le_div_of_nonneg_right hA_le hN_pos.le
    rw [add_div]; linarith only [huU_abs, hAN', hBN']
  have hsq : uU ^ 2 ≤ (1 / η ^ 2 + 2 / η ^ 4) ^ 2 / (N : ℝ) ^ 2 := by
    rw [← sq_abs uU, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) huU_le 2
  have huU2 : |B| / (N : ℝ) ^ 2 + 2 * uU ^ 2 ≤
      (2 / η ^ 4 + 2 * (1 / η ^ 2 + 2 / η ^ 4) ^ 2) / (N : ℝ) ^ 2 := by
    calc |B| / (N : ℝ) ^ 2 + 2 * uU ^ 2
        ≤ (2 / η ^ 4) / (N : ℝ) ^ 2 + 2 * ((1 / η ^ 2 + 2 / η ^ 4) ^ 2 / (N : ℝ) ^ 2) :=
          add_le_add (div_le_div_of_nonneg_right hB_le (sq_nonneg _)) (by linarith only [hsq])
      _ = (2 / η ^ 4 + 2 * (1 / η ^ 2 + 2 / η ^ 4) ^ 2) / (N : ℝ) ^ 2 := by ring
  have hB_abs : (1 / (N : ℝ) ^ 2) * B ≤ |B| / (N : ℝ) ^ 2 := by
    rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right (le_abs_self B) (sq_nonneg _)
  have huL_def : uL = -(1 / (N : ℝ)) * A := rfl
  have huU_def : uU = -(1 / (N : ℝ)) * A + (1 / (N : ℝ) ^ 2) * B := rfl
  rw [abs_le, ← hlog_fac]
  constructor
  · linarith only [hlog_S_lo, (abs_le.mp hremL).1, huL2, huL_def]
  · linarith only [hlog_S_hi, (abs_le.mp hremU).2, huU2, hB_abs, huU_def]

/-- **Ferrante's (2021) uniform binomial tail asymptotic expansion**: for `0 < x < 1` and
`0 < δ < min (1 / 4) (1 - x)`, there exist `C > 0` and thresholds `m₀, N₀ : ℕ` such that for all
`N ≥ N₀` and `m ≥ m₀` with `t = m / N < δ`, `Real.log (Bin(N, x).real (Set.Ici (N - m)))` agrees
with the five-term expansion up to an explicit remainder bounded by
`C * (1 / (t ^ 3 * N ^ 3) + 1 / N ^ 2)`. -/
theorem binomial_tail_log_asymptotic (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < min (1 / 4 : ℝ) (1 - (x : ℝ))) :
    ∃ C > 0, ∃ m₀ N₀ : ℕ, ∀ N m : ℕ, N₀ ≤ N → m₀ ≤ m → (m : ℝ) / N < δ →
      let t : ℝ := (m : ℝ) / N
      |Real.log (Bin(N, x).real (Set.Ici (N - m))) -
          (- (t * Real.log (t / (1 - (x : ℝ))) + (1 - t) * Real.log ((1 - t) / (x : ℝ))) * N
            - (1 / 2 : ℝ) * Real.log N
            - Real.log ((1 - (x : ℝ) - t) / ((1 - (x : ℝ)) * (1 - t)))
            - (1 / 2 : ℝ) * Real.log (2 * Real.pi * t * (1 - t))
            + (1 / (N : ℝ)) *
                (1 / 12 - 1 / (12 * t * (1 - t)) - (x : ℝ) * t / (1 - (x : ℝ) - t) ^ 2))| ≤
        C * (1 / (t ^ 3 * (N : ℝ) ^ 3) + 1 / (N : ℝ) ^ 2) := by
  have hδq : δ < 1 / 4 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδx : δ < 1 - (x : ℝ) := lt_of_lt_of_le hδ1 (min_le_right _ _)
  set η := 1 - (x : ℝ) - δ; have hη0 : 0 < η := sub_pos.mpr hδx
  set Csum := 2 / η ^ 4 + 2 * (1 / η ^ 2 + 2 / η ^ 4) ^ 2; set C := max (1 / 120) Csum
  refine ⟨C, by positivity, 7, ⌈8 / η ^ 4⌉₊ + 4, fun N m hN hm htd ↦ ?_⟩; dsimp only
  have hm_pos : 0 < m := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmN : m < N := by
    have : (m : ℝ) < δ * N := (div_lt_iff₀ hN_pos).mp htd
    exact_mod_cast (by nlinarith : (m : ℝ) < N)
  have h2m : 2 * m ≤ N := by
    have : (m : ℝ) < (1 / 4 : ℝ) * N := (div_lt_iff₀ hN_pos).mp (htd.trans hδq)
    exact_mod_cast (by linarith : (2 * m : ℝ) ≤ N)
  obtain ⟨hS_pos, hr2⟩ := ferrante_sum_log_rem_le hx0.le hx1 hδ0 hδq hδx hm htd
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 / η ^ 4⌉₊ ≤ N)))
    (by exact_mod_cast (by omega : 1 ≤ N))
  have hr1 := ferrante_robbins_rem_le hm_pos h2m
  have hdec := ferrante_choose_log_decomp hm_pos hmN hx0 hx1
  have htail := binomial_real_Ici_sub_eq_choose_mul_sum hm_pos hmN x hx0 hx1
  have hch_pos : (0 : ℝ) < N.choose m := Nat.cast_pos.mpr (Nat.choose_pos hmN.le)
  have hlog_tail : Real.log (Bin(N, x).real (Set.Ici (N - m))) =
      Real.log (N.choose m : ℝ) + ((N - m : ℕ) : ℝ) * Real.log (x : ℝ) +
        (m : ℝ) * Real.log (1 - (x : ℝ)) +
        Real.log (∑ k ∈ Finset.range (m + 1),
          ((m : ℝ) / N * (x : ℝ) / ((1 - (m : ℝ) / N) * (1 - (x : ℝ)))) ^ k *
            ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))) := by
    rw [htail, Real.log_mul (by positivity) hS_pos.ne',
      Real.log_mul (by positivity) (pow_pos (sub_pos.mpr hx1) _).ne',
      Real.log_mul hch_pos.ne' (pow_pos hx0 _).ne', Real.log_pow, Real.log_pow]
  set t := (m : ℝ) / N
  set r1 := (Real.robbinsRem N - Real.robbinsRem m - Real.robbinsRem (N - m)) -
    (1 / (N : ℝ)) * (1 / 12 - 1 / (12 * t * (1 - t)))
  set r2 := Real.log (∑ k ∈ Finset.range (m + 1),
    (t * (x : ℝ) / ((1 - t) * (1 - (x : ℝ)))) ^ k *
      ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℝ) - 1) / m) / (1 + (j : ℝ) / ((N : ℝ) - m))) -
    (-Real.log ((1 - (x : ℝ) - t) / ((1 - (x : ℝ)) * (1 - t))) -
      (1 / (N : ℝ)) * (t * (x : ℝ) / (1 - (x : ℝ) - t) ^ 2))
  rw [show Real.log (Bin(N, x).real (Set.Ici (N - m))) -
        (- (t * Real.log (t / (1 - (x : ℝ))) + (1 - t) * Real.log ((1 - t) / (x : ℝ))) * N
          - (1 / 2 : ℝ) * Real.log N - Real.log ((1 - (x : ℝ) - t) / ((1 - (x : ℝ)) * (1 - t)))
          - (1 / 2 : ℝ) * Real.log (2 * Real.pi * t * (1 - t)) + (1 / (N : ℝ)) *
              (1 / 12 - 1 / (12 * t * (1 - t)) - (x : ℝ) * t / (1 - (x : ℝ) - t) ^ 2)) =
      r1 + r2 by rw [hlog_tail, hdec]; dsimp only [r1, r2, t]; ring]
  calc |r1 + r2| ≤ |r1| + |r2| := abs_add_le r1 r2
    _ ≤ (1 / 120 : ℝ) * (1 / (t ^ 3 * (N : ℝ) ^ 3)) + Csum / (N : ℝ) ^ 2 := add_le_add hr1 hr2
    _ ≤ C * (1 / (t ^ 3 * (N : ℝ) ^ 3) + 1 / (N : ℝ) ^ 2) := by
        rw [mul_add, div_eq_mul_inv Csum, ← one_div]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left (1 / 120 : ℝ) Csum) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right (1 / 120 : ℝ) Csum) (by positivity))

/-- **Sharpness witness refuting the spurious `1 / 2`-scaled rate at `x = 1 / 2`, `t = 1 / 4`**:
along `(N, m) = (4 * K, K)`, the normalized log-tail
`(1 / (4 * K)) * log Bin(4 * K, 1 / 2).real (Set.Ici (3 * K))` converges to
`-(1 / 4 * log (1 / 2) + 3 / 4 * log (3 / 2))`, strictly distinct from its `1 / 2`-scaled value. -/
theorem binomial_tail_rate_half_quarter_tendsto :
    Tendsto (fun K : ℕ ↦ (1 / ((4 * K : ℕ) : ℝ)) *
        Real.log (Bin(4 * K, ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩).real (Set.Ici (3 * K))))
      atTop (𝓝 (-((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)))) ∧
      -((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)) ≠
        -(1 / 2 : ℝ) * ((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨?_, fun h ↦ by
    have hlg := Real.log_pos (by norm_num : (1 : ℝ) < (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hlg; linarith⟩
  have hchoose_anti : ∀ K d : ℕ, (4 * K).choose (3 * K + d) ≤ (4 * K).choose (3 * K) := by
    intro K d; induction d with
    | zero => simp
    | succ d ih =>
      rcases le_or_gt (3 * K + d + 1) (4 * K) with hle | hgt
      · have hmul := Nat.choose_succ_right_eq (4 * K) (3 * K + d)
        exact (show (4 * K).choose (3 * K + d + 1) ≤ (4 * K).choose (3 * K + d) by
          nlinarith [show 4 * K - (3 * K + d) ≤ 3 * K + d + 1 by omega]).trans ih
      · rw [← add_assoc, Nat.choose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  have hsandwich : ∀ K : ℕ, 1 ≤ K →
      ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) ≤ Bin(4 * K, p).real (Set.Ici (3 * K)) ∧
        Bin(4 * K, p).real (Set.Ici (3 * K)) ≤
          ((K : ℝ) + 1) * ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) := fun K hK ↦ by
    refine ⟨?_, ?_⟩
    · have hs : Bin(4 * K, p).real {3 * K} =
          ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) := by
        rw [binomial_real_singleton, show (1 - (p : ℝ)) = 1 / 2 by norm_num [p],
          show (p : ℝ) = 1 / 2 from rfl, mul_assoc, ← pow_add,
          show 3 * K + (4 * K - 3 * K) = 4 * K by omega]
      rw [← hs]; exact measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
    · rw [binomial_real_Ici_eq_sum]
      calc ∑ j ∈ Finset.Icc (3 * K) (4 * K),
              ((4 * K).choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (4 * K - j)
          ≤ ∑ _j ∈ Finset.Icc (3 * K) (4 * K),
              ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_; simp only [Finset.mem_Icc] at hj
            rw [show (1 - (p : ℝ)) = 1 / 2 by norm_num [p], show (p : ℝ) = 1 / 2 from rfl,
              mul_assoc, ← pow_add, show j + (4 * K - j) = 4 * K by omega]
            gcongr; rw [← show 3 * K + (j - 3 * K) = j by omega]
            exact_mod_cast hchoose_anti K (j - 3 * K)
        _ = ((K : ℝ) + 1) * ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) := by
            rw [Finset.sum_const, Nat.card_Icc,
              show 4 * K + 1 - 3 * K = K + 1 by omega, nsmul_eq_mul]
            push_cast; ring
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h4K_top : Tendsto (fun K : ℕ ↦ ((4 * K : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun K : ℕ ↦ show K ≤ 4 * K by omega) tendsto_id)
  have hlog_main : Tendsto (fun K : ℕ ↦ (1 / ((4 * K : ℕ) : ℝ)) *
        Real.log (((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K)))
      atTop (𝓝 (-((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)))) := by
    have hform : ∀ K : ℕ, 1 ≤ K →
        (1 / ((4 * K : ℕ) : ℝ)) * Real.log (((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K)) =
          -((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)) +
            (-(1 / 2 : ℝ) * Real.log (K : ℝ) + (1 / 2 : ℝ) * Real.log (2 / (3 * Real.pi)) +
              Real.robbinsRem (4 * K) - Real.robbinsRem (3 * K) - Real.robbinsRem K) /
                ((4 * K : ℕ) : ℝ) := fun K hK ↦ by
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
      have hdec := ferrante_choose_log_decomp (N := 4 * K) (m := K) (x := p)
        hK (by omega) (by norm_num [p]) (by norm_num [p])
      have hch_eq : (4 * K).choose (3 * K) = (4 * K).choose K := by
        rw [← Nat.choose_symm (by omega : K ≤ 4 * K), show 4 * K - K = 3 * K by omega]
      have hlog_eq : Real.log (((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K)) =
          Real.log ((4 * K).choose K : ℝ) + ((4 * K - K : ℕ) : ℝ) * Real.log (p : ℝ) +
            (K : ℝ) * Real.log (1 - (p : ℝ)) := by
        rw [hch_eq, Real.log_mul (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
            (pow_ne_zero _ (by norm_num)),
          show ((4 * K - K : ℕ) : ℝ) = (3 * K : ℕ) by rw [show 4 * K - K = 3 * K by omega],
          show (p : ℝ) = 1 / 2 from rfl, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, Real.log_pow]
        push_cast; ring
      have ht_eq : ((K : ℝ) / ((4 * K : ℕ) : ℝ)) = 1 / 4 := by push_cast; field_simp [hK_pos.ne']
      have hlog_pi : Real.log (2 / (3 * Real.pi)) =
          -(Real.log 4 + Real.log (2 * Real.pi * (1 / 4 : ℝ) * (1 - 1 / 4 : ℝ))) := by
        have hpi : 4 * (2 * Real.pi * (1 / 4 : ℝ) * (1 - 1 / 4 : ℝ)) = (2 / (3 * Real.pi))⁻¹ := by
          field_simp [Real.pi_ne_zero]; ring
        rw [← Real.log_mul (by norm_num) (by positivity), hpi, Real.log_inv]; ring
      rw [hlog_eq, hdec, ht_eq, show (1 / 4 : ℝ) / (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
        show (1 - (1 / 4 : ℝ)) / (1 / 2 : ℝ) = 3 / 2 by norm_num,
        show ((4 * K : ℕ) : ℝ) = 4 * (K : ℝ) by push_cast; ring,
        show Real.log (4 * (K : ℝ)) = Real.log 4 + Real.log K by
          rw [Real.log_mul (by norm_num) hK_pos.ne'],
        show 4 * K - K = 3 * K by omega, hlog_pi]
      field_simp [hK_pos.ne']; ring
    have hlogK_div : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) / ((4 * K : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h := (hlog_div.comp tendsto_natCast_atTop_atTop).div_const (4 : ℝ)
      rw [zero_div] at h
      exact h.congr' (eventually_atTop.mpr ⟨1, fun K _ ↦ by
        simp only [Function.comp_def, div_eq_mul_inv]; push_cast; ring⟩)
    have hrob_div : Tendsto (fun K : ℕ ↦ (Real.robbinsRem (4 * K) - Real.robbinsRem (3 * K) -
        Real.robbinsRem K) / ((4 * K : ℕ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h4K_top)
      have hbd : ∀ n : ℕ, 1 ≤ n → 0 ≤ Real.robbinsRem n ∧ Real.robbinsRem n ≤ 1 / 4 := fun n hn ↦
        ⟨by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith [Real.one_div_twelve_mul_add_one_lt_robbinsRem hn,
              (by positivity : 0 < 1 / (12 * (n : ℝ) + 1))],
          (Real.robbinsRem_lt_one_div_twelve_mul hn).le.trans ((div_le_iff₀ (by positivity)).mpr
            (by
              have : (1 : ℝ) ≤ n := by exact_mod_cast hn
              linarith))⟩
      have h1 := hbd (4 * K) (by omega); have h3 := hbd (3 * K) (by omega); have h5 := hbd K hK
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((4 * K : ℕ) : ℝ))]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
    have herr : Tendsto (fun K : ℕ ↦
        (-(1 / 2 : ℝ) * Real.log (K : ℝ) + (1 / 2 : ℝ) * Real.log (2 / (3 * Real.pi)) +
          Real.robbinsRem (4 * K) - Real.robbinsRem (3 * K) - Real.robbinsRem K) /
            ((4 * K : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h0 := ((hlogK_div.const_mul (-1 / 2 : ℝ)).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (2 / (3 * Real.pi)))).div_atTop
          h4K_top)).add hrob_div
      simp only [mul_zero, add_zero] at h0
      exact h0.congr' (eventually_atTop.mpr ⟨1, fun K _ ↦ by ring⟩)
    simpa [add_zero] using (tendsto_const_nhds.add herr).congr'
      (eventually_atTop.mpr ⟨1, fun K hK ↦ (hform K hK).symm⟩)
  have hlogK1_div :
      Tendsto (fun K : ℕ ↦ Real.log ((K : ℝ) + 1) / ((4 * K : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ ↦ ((K : ℝ) + 1) / ((4 * K : ℕ) : ℝ)) atTop (𝓝 (1 / 4)) := by
      have ht := tendsto_const_nhds (x := (1 / 4 : ℝ)) |>.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h4K_top)
      rw [add_zero] at ht
      exact ht.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ by
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
        push_cast; field_simp [hK_pos.ne']⟩)
    simpa [zero_mul] using ((hlog_div.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).mul h0).congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ by
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
        dsimp only [Function.comp_def]; push_cast
        field_simp [hK_pos.ne', (by positivity : (K : ℝ) + 1 ≠ 0)]⟩)
  have hupper : Tendsto (fun K : ℕ ↦ (1 / ((4 * K : ℕ) : ℝ)) *
        Real.log (((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K)) +
        Real.log ((K : ℝ) + 1) / ((4 * K : ℕ) : ℝ))
      atTop (𝓝 (-((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)))) := by
    simpa [add_zero] using hlog_main.add hlogK1_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_main hupper
    (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
  · have hpos : 0 < ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hsandwich K hK).1) (by positivity)
  · have hch_pos : 0 < ((4 * K).choose (3 * K) : ℝ) * (1 / 2 : ℝ) ^ (4 * K) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    have hle := Real.log_le_log (lt_of_lt_of_le hch_pos (hsandwich K hK).1) (hsandwich K hK).2
    rw [mul_assoc, Real.log_mul (by positivity) hch_pos.ne', add_comm] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / ((4 * K : ℕ) : ℝ))).trans_eq
      (by ring)

end ProbabilityTheory
