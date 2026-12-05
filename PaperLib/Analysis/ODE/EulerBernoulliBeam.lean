/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Free-Free Euler–Bernoulli Beam Eigenvalues, Eigenfunctions, and Coupling Matrices

Spectral analysis of the fourth-order free-free Euler–Bernoulli beam eigenvalue problem on `[0, 1]`:
`φ''''(x) = β^4 * φ(x)` with free-end BCs `φ''(0) = φ''(1) = 0`, `φ'''(0) = φ'''(1) = 0`.

## Main declarations

* `ODE.freeBeamCharFn`, `ODE.freeBeamCharFn_def`, `ODE.freeBeamCharFn_apply`,
  `ODE.continuous_freeBeamCharFn`, `ODE.hasDerivAt_freeBeamCharFn`,
  `ODE.freeBeamCharFn_existsUnique`.
* `ODE.freeBeamFreq`, `ODE.freeBeamFreq_zero`, `ODE.freeBeamFreq_one`, `ODE.freeBeamFreq_mem_Icc`,
  `ODE.freeBeamFreq_cos_mul_cosh_eq_one`, `ODE.freeBeamFreq_unique`, `ODE.freeBeamFreq_pos`,
  `ODE.freeBeamFreq_nonneg`, `ODE.freeBeamFreq_strictMono_ge_two`,
  `ODE.cos_freeBeamFreq_eq_inv_cosh`, `ODE.cos_freeBeamFreq_pos`, `ODE.sin_freeBeamFreq_eq`,
  `ODE.sinh_add_sin_freeBeamFreq_pos`, `ODE.abs_freeBeamFreq_sub_asymptotic_le`,
  `ODE.abs_freeBeamFreq_sub_asymptotic_le_exp`, `ODE.freeBeamFreq_asymptotic_isLittleO`.
* `ODE.freeBeamSigma`, `ODE.freeBeamSigma_def`, `ODE.freeBeamSigma_even`, `ODE.freeBeamSigma_odd`,
  `ODE.freeBeamSigma_pos`, `ODE.freeBeamSigma_ne_zero`.
* `ODE.freeBeamPsi`, `ODE.freeBeamPsi_def`, `ODE.contDiff_freeBeamPsi`,
  `ODE.hasDerivAt_freeBeamPsi`, `ODE.deriv_freeBeamPsi`, `ODE.iteratedDeriv_two_freeBeamPsi`,
  `ODE.iteratedDeriv_three_freeBeamPsi`, `ODE.iteratedDeriv_four_freeBeamPsi`,
  `ODE.freeBeamPsi_zero`, `ODE.deriv_freeBeamPsi_zero`, `ODE.iteratedDeriv_two_freeBeamPsi_zero`,
  `ODE.iteratedDeriv_three_freeBeamPsi_zero`, `ODE.freeBeamPsi_one_sub`,
  `ODE.integral_sq_freeBeamPsi_eq_sigma_sq`.
* `ODE.freeBeamPhi`, `ODE.freeBeamPhi_zero`, `ODE.freeBeamPhi_one`, `ODE.freeBeamPhi_of_two_le`,
  `ODE.freeBeamPhi_eq_div_norm`, `ODE.contDiff_freeBeamPhi`, `ODE.deriv_freeBeamPhi_zero_mode`,
  `ODE.deriv_freeBeamPhi_one_mode`, `ODE.iteratedDeriv_two_freeBeamPhi_zero_mode`,
  `ODE.iteratedDeriv_two_freeBeamPhi_one_mode`, `ODE.iteratedDeriv_three_freeBeamPhi_zero_mode`,
  `ODE.iteratedDeriv_three_freeBeamPhi_one_mode`, `ODE.deriv_freeBeamPhi_of_two_le`,
  `ODE.iteratedDeriv_two_freeBeamPhi_of_two_le`, `ODE.iteratedDeriv_three_freeBeamPhi_of_two_le`,
  `ODE.iteratedDeriv_four_freeBeamPhi`, `ODE.freeBeamPhi_one_sub`,
  `ODE.iteratedDeriv_two_freeBeamPhi_zero`, `ODE.iteratedDeriv_two_freeBeamPhi_one`,
  `ODE.iteratedDeriv_three_freeBeamPhi_zero`, `ODE.iteratedDeriv_three_freeBeamPhi_one`,
  `ODE.freeBeamPhi_zero_eq_neg_two`, `ODE.freeBeamPhi_one_eq`, `ODE.deriv_freeBeamPhi_zero_eq`,
  `ODE.deriv_freeBeamPhi_one_eq`, `ODE.integral_freeBeamPhi_mul_eq_delta`,
  `ODE.integral_freeBeamPhi_deriv2_mul_deriv2`.
* `ODE.freeBeamKappa`, `ODE.freeBeamKappa_def`, `ODE.freeBeamTheta`, `ODE.freeBeamTheta_def`,
  `ODE.freeBeamKappa_zero_left`, `ODE.freeBeamKappa_one_left`, `ODE.freeBeamTheta_zero_left`,
  `ODE.freeBeamTheta_zero_right`, `ODE.freeBeamTheta_symm`, `ODE.freeBeamTheta_one_one`,
  `ODE.freeBeamKappa_eq_zero_of_odd_add`, `ODE.freeBeamTheta_eq_zero_of_odd_add`,
  `ODE.freeBeamKappa_even_zero`, `ODE.freeBeamTheta_one_odd`, `ODE.freeBeamKappa_odd_one`,
  `ODE.freeBeamKappa_diag`, `ODE.freeBeamTheta_diag`, `ODE.freeBeamKappa_offdiag`,
  `ODE.freeBeamKappa_two_zero_lt_zero_two`, `ODE.freeBeamKappa_two_zero_ne_zero_two`.
-/

@[expose] public section

namespace ODE

/-! ### 1. Transcendental Frequency Equation `cos β * cosh β = 1` -/

/-- Characteristic function `β ↦ cos β * cosh β - 1` of the free-free Euler–Bernoulli beam. -/
noncomputable def freeBeamCharFn (β : ℝ) : ℝ := Real.cos β * Real.cosh β - 1

/-- Explicit defining formula for `ODE.freeBeamCharFn`. -/
theorem freeBeamCharFn_def : freeBeamCharFn = fun β ↦ Real.cos β * Real.cosh β - 1 := rfl

@[simp, grind =] theorem freeBeamCharFn_apply (β : ℝ) :
    freeBeamCharFn β = Real.cos β * Real.cosh β - 1 := rfl

/-- `ODE.freeBeamCharFn` is continuous on `ℝ`. -/
theorem continuous_freeBeamCharFn : Continuous freeBeamCharFn :=
  (Real.continuous_cos.mul Real.continuous_cosh).sub continuous_const

/-- Derivative of `ODE.freeBeamCharFn` at every `β : ℝ`. -/
theorem hasDerivAt_freeBeamCharFn (β : ℝ) :
    HasDerivAt freeBeamCharFn (Real.cos β * Real.sinh β - Real.sin β * Real.cosh β) β := by
  rw [freeBeamCharFn_def]
  convert (((Real.hasDerivAt_cos β).mul (Real.hasDerivAt_cosh β)).sub_const (1 : ℝ)) using 1; ring

private lemma neg_one_pow_even {n : ℕ} (hn : Even n) : (-1 : ℝ) ^ n = 1 :=
  hn.neg_one_pow

private lemma neg_one_pow_odd {n : ℕ} (hn : Odd n) : (-1 : ℝ) ^ n = -1 :=
  hn.neg_one_pow

private lemma cos_asymptotic_add (n : ℕ) (t : ℝ) :
    Real.cos ((2 * (n : ℝ) - 1) * Real.pi / 2 + t) = (-1 : ℝ) ^ n * Real.sin t := by
  rw [show (2 * (n : ℝ) - 1) * Real.pi / 2 + t = (n : ℝ) * Real.pi + (t - Real.pi / 2) by ring,
    Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_sub_pi_div_two]
  ring

private lemma sin_asymptotic_add (n : ℕ) (t : ℝ) :
    Real.sin ((2 * (n : ℝ) - 1) * Real.pi / 2 + t) = (-1 : ℝ) ^ (n + 1) * Real.cos t := by
  rw [show (2 * (n : ℝ) - 1) * Real.pi / 2 + t = (n : ℝ) * Real.pi + (t - Real.pi / 2) by ring,
    Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.sin_sub_pi_div_two, pow_succ]
  ring

private lemma one_lt_sqrt_two_div_two_mul_cosh {x : ℝ} (hx : 3 ≤ x) :
    1 < (Real.sqrt 2 / 2) * Real.cosh x := by
  have hexp1 : 4 < Real.exp x := by linarith [Real.add_one_lt_exp (by linarith : x ≠ 0)]
  have hcosh : 2 < Real.cosh x := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  have hsqrt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  calc (1 : ℝ) < Real.sqrt 2 := hsqrt
    _ = (Real.sqrt 2 / 2) * 2 := by ring
    _ < (Real.sqrt 2 / 2) * Real.cosh x := mul_lt_mul_of_pos_left hcosh (by positivity)

private lemma freeBeamCharFn_root_existsUnique_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃! β ∈ Set.Icc ((2 * (n : ℝ) - 1) * Real.pi / 2 - Real.pi / 4)
        ((2 * (n : ℝ) - 1) * Real.pi / 2 + Real.pi / 4),
      freeBeamCharFn β = 0 := by
  set c : ℝ := (2 * (n : ℝ) - 1) * Real.pi / 2
  have hc_ge : 3 * Real.pi / 2 ≤ c := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [c]; nlinarith [Real.pi_pos]
  have hpi3 := Real.pi_gt_three
  have hneg : ∀ β ∈ Set.Icc (c - Real.pi / 4) c, freeBeamCharFn β < 0 := fun β hβ ↦ by
    have hcos : Real.cos β = Real.sin (β - c) := by
      conv_lhs => rw [show β = c + (β - c) by ring]
      rw [cos_asymptotic_add, neg_one_pow_even heven, one_mul]
    have hsin : Real.sin (β - c) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [hβ.2]) (by linarith [hβ.1, Real.pi_pos])
    rw [freeBeamCharFn_apply]
    linarith [mul_nonpos_of_nonpos_of_nonneg (hcos ▸ hsin) (Real.cosh_pos β).le]
  have hpos_r : 0 < freeBeamCharFn (c + Real.pi / 4) := by
    rw [freeBeamCharFn_apply, cos_asymptotic_add, neg_one_pow_even heven, one_mul,
      Real.sin_pi_div_four]
    linarith [one_lt_sqrt_two_div_two_mul_cosh (by linarith : 3 ≤ c + Real.pi / 4)]
  have hmono : StrictMonoOn freeBeamCharFn (Set.Icc c (c + Real.pi / 4)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c (c + Real.pi / 4))
      continuous_freeBeamCharFn.continuousOn
      (fun β _ ↦ (hasDerivAt_freeBeamCharFn β).hasDerivWithinAt) fun β hβ ↦ ?_
    rw [interior_Icc] at hβ
    have hcos_pos : 0 < Real.cos β := by
      conv_rhs => rw [show β = c + (β - c) by ring]
      rw [cos_asymptotic_add, neg_one_pow_even heven, one_mul]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
    have hsin_neg : Real.sin β < 0 := by
      have hsin_eq : Real.sin β = -Real.cos (β - c) := by
        conv_lhs => rw [show β = c + (β - c) by ring]
        rw [sin_asymptotic_add, pow_succ, neg_one_pow_even heven]; ring
      rw [hsin_eq]
      linarith [Real.cos_pos_of_mem_Ioo (x := β - c)
        ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩]
    have hsinh_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr (by linarith [hβ.1, Real.pi_pos])
    nlinarith [Real.cosh_pos β]
  rcases intermediate_value_Icc (by linarith [Real.pi_pos] : c ≤ c + Real.pi / 4)
    continuous_freeBeamCharFn.continuousOn
    ⟨(hneg c ⟨by linarith [Real.pi_pos], le_rfl⟩).le, hpos_r.le⟩ with ⟨β₀, hβ₀, hr₀⟩
  refine ⟨β₀, ⟨⟨by linarith [hβ₀.1, Real.pi_pos], hβ₀.2⟩, hr₀⟩, fun β ⟨hm, hr⟩ ↦ ?_⟩
  rcases le_or_gt β c with hle | hgt
  · exact absurd hr (hneg β ⟨hm.1, hle⟩).ne
  · exact hmono.injOn ⟨hgt.le, hm.2⟩ hβ₀ (hr.trans hr₀.symm)

private lemma freeBeamCharFn_root_existsUnique_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    ∃! β ∈ Set.Icc ((2 * (n : ℝ) - 1) * Real.pi / 2 - Real.pi / 4)
        ((2 * (n : ℝ) - 1) * Real.pi / 2 + Real.pi / 4),
      freeBeamCharFn β = 0 := by
  set c : ℝ := (2 * (n : ℝ) - 1) * Real.pi / 2
  have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  have hc_ge : 5 * Real.pi / 2 ≤ c := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    dsimp [c]; nlinarith [Real.pi_pos]
  have hpi3 := Real.pi_gt_three
  have hneg : ∀ β ∈ Set.Icc c (c + Real.pi / 4), freeBeamCharFn β < 0 := fun β hβ ↦ by
    have hcos : Real.cos β = -Real.sin (β - c) := by
      conv_lhs => rw [show β = c + (β - c) by ring]
      rw [cos_asymptotic_add, neg_one_pow_odd hodd]; ring
    have hsin : 0 ≤ Real.sin (β - c) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hβ.1]) (by linarith [hβ.2, Real.pi_pos])
    rw [freeBeamCharFn_apply]
    linarith [mul_nonpos_of_nonpos_of_nonneg (a := Real.cos β)
      (by rw [hcos]; linarith) (Real.cosh_pos β).le]
  have hpos_l : 0 < freeBeamCharFn (c - Real.pi / 4) := by
    have hcos : Real.cos (c - Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show c - Real.pi / 4 = c + (-(Real.pi / 4)) by ring, cos_asymptotic_add,
        neg_one_pow_odd hodd, Real.sin_neg, Real.sin_pi_div_four]; ring
    rw [freeBeamCharFn_apply, hcos]
    linarith [one_lt_sqrt_two_div_two_mul_cosh (by linarith : 3 ≤ c - Real.pi / 4)]
  have hanti : StrictAntiOn freeBeamCharFn (Set.Icc (c - Real.pi / 4) c) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (c - Real.pi / 4) c)
      continuous_freeBeamCharFn.continuousOn
      (fun β _ ↦ (hasDerivAt_freeBeamCharFn β).hasDerivWithinAt) fun β hβ ↦ ?_
    rw [interior_Icc] at hβ
    set u : ℝ := c - β
    have hu_def : u = c - β := rfl
    have hcos_eq : Real.cos β = Real.sin u := by
      conv_lhs => rw [show β = c + (-u) by ring]
      rw [cos_asymptotic_add, neg_one_pow_odd hodd, Real.sin_neg]; ring
    have hsin_eq : Real.sin β = Real.cos u := by
      conv_lhs => rw [show β = c + (-u) by ring]
      rw [sin_asymptotic_add, pow_succ, neg_one_pow_odd hodd, Real.cos_neg]; ring
    have hsin_le_cos : Real.sin u ≤ Real.cos u := by
      have h1 : Real.sin u ≤ Real.sin (Real.pi / 4) := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hβ.2, Real.pi_pos, hu_def], by linarith [hβ.1, Real.pi_pos, hu_def]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hβ.1, hu_def])
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos u := Real.cos_le_cos_of_nonneg_of_le_pi
        (by linarith [hβ.2, hu_def]) (by linarith [Real.pi_pos]) (by linarith [hβ.1, hu_def])
      linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsin_pos : 0 < Real.sin β := by
      rw [hsin_eq]
      exact Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hβ.2, Real.pi_pos, hu_def], by linarith [hβ.1, Real.pi_pos, hu_def]⟩
    have hsinh_pos : 0 < Real.sinh β := Real.sinh_pos_iff.mpr (by linarith [hβ.1, Real.pi_pos])
    have hdiff_pos : 0 < Real.cosh β - Real.sinh β := by
      rw [Real.cosh_sub_sinh]; exact Real.exp_pos (-β)
    rw [show Real.cos β * Real.sinh β - Real.sin β * Real.cosh β =
      (Real.cos β - Real.sin β) * Real.sinh β - Real.sin β * (Real.cosh β - Real.sinh β) by ring]
    nlinarith
  rcases intermediate_value_Icc' (by linarith [Real.pi_pos] : c - Real.pi / 4 ≤ c)
    continuous_freeBeamCharFn.continuousOn
    ⟨(hneg c ⟨le_rfl, by linarith [Real.pi_pos]⟩).le, hpos_l.le⟩ with ⟨β₀, hβ₀, hr₀⟩
  refine ⟨β₀, ⟨⟨hβ₀.1, by linarith [hβ₀.2, Real.pi_pos]⟩, hr₀⟩, fun β ⟨hm, hr⟩ ↦ ?_⟩
  rcases le_or_gt c β with hge | hlt
  · exact absurd hr (hneg β ⟨hge, hm.2⟩).ne
  · exact hanti.injOn ⟨hm.1, hlt.le⟩ hβ₀ (hr.trans hr₀.symm)

/-- Existence and uniqueness of a root of `ODE.freeBeamCharFn` in
`[(2 * n - 1) * π / 2 - π / 4, (2 * n - 1) * π / 2 + π / 4]` for every `n ≥ 2`. -/
theorem freeBeamCharFn_existsUnique {n : ℕ} (hn : 2 ≤ n) :
    ∃! β ∈ Set.Icc ((2 * (n : ℝ) - 1) * Real.pi / 2 - Real.pi / 4)
        ((2 * (n : ℝ) - 1) * Real.pi / 2 + Real.pi / 4),
      freeBeamCharFn β = 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact freeBeamCharFn_root_existsUnique_even hn heven
  · exact freeBeamCharFn_root_existsUnique_odd hn hodd

/-- Free-free Euler–Bernoulli beam wavenumber `β_n` (`β_0 = β_1 = 0`, and for `n ≥ 2` the unique
root of `cos β * cosh β = 1` in `[(2 * n - 1) * π / 2 - π / 4, (2 * n - 1) * π / 2 + π / 4]`). -/
noncomputable def freeBeamFreq : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => Classical.choose (freeBeamCharFn_existsUnique (by omega : 2 ≤ n + 2)).exists

@[simp, grind =] theorem freeBeamFreq_zero : freeBeamFreq 0 = 0 := rfl

@[simp, grind =] theorem freeBeamFreq_one : freeBeamFreq 1 = 0 := rfl

/-- For `n ≥ 2`, `ODE.freeBeamFreq n` lies in
`[(2 * n - 1) * π / 2 - π / 4, (2 * n - 1) * π / 2 + π / 4]`. -/
theorem freeBeamFreq_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    freeBeamFreq n ∈ Set.Icc ((2 * (n : ℝ) - 1) * Real.pi / 2 - Real.pi / 4)
      ((2 * (n : ℝ) - 1) * Real.pi / 2 + Real.pi / 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (Classical.choose_spec (freeBeamCharFn_existsUnique (by omega : 2 ≤ m + 2)).exists).1

/-- For `n ≥ 2`, `cos (freeBeamFreq n) * cosh (freeBeamFreq n) = 1`. -/
theorem freeBeamFreq_cos_mul_cosh_eq_one {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (freeBeamFreq n) * Real.cosh (freeBeamFreq n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (Classical.choose_spec (freeBeamCharFn_existsUnique (by omega : 2 ≤ m + 2)).exists).2
  rwa [freeBeamCharFn_apply, sub_eq_zero] at h

/-- For `n ≥ 2`, `ODE.freeBeamFreq n` is the unique root of `ODE.freeBeamCharFn` in
`[(2 * n - 1) * π / 2 - π / 4, (2 * n - 1) * π / 2 + π / 4]`. -/
theorem freeBeamFreq_unique {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hmem : β ∈ Set.Icc ((2 * (n : ℝ) - 1) * Real.pi / 2 - Real.pi / 4)
      ((2 * (n : ℝ) - 1) * Real.pi / 2 + Real.pi / 4))
    (hroot : freeBeamCharFn β = 0) : β = freeBeamFreq n := by
  have hβ_char : freeBeamCharFn (freeBeamFreq n) = 0 := by
    rw [freeBeamCharFn_apply, freeBeamFreq_cos_mul_cosh_eq_one hn, sub_self]
  exact (freeBeamCharFn_existsUnique hn).unique ⟨hmem, hroot⟩ ⟨freeBeamFreq_mem_Icc hn, hβ_char⟩

/-- For `n ≥ 2`, `ODE.freeBeamFreq n` is strictly positive. -/
theorem freeBeamFreq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < freeBeamFreq n := by
  have := (freeBeamFreq_mem_Icc hn).1
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Real.pi_gt_three]

/-- `ODE.freeBeamFreq n` is nonnegative for all `n : ℕ`. -/
theorem freeBeamFreq_nonneg (n : ℕ) : 0 ≤ freeBeamFreq n := by
  rcases lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · exact (freeBeamFreq_pos h).le

/-- On `n ≥ 2`, `ODE.freeBeamFreq` is strictly increasing. -/
theorem freeBeamFreq_strictMono_ge_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    freeBeamFreq m < freeBeamFreq n := by
  have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hmn : m + 1 ≤ n)
  nlinarith [(freeBeamFreq_mem_Icc hm).2,
    (freeBeamFreq_mem_Icc (le_trans hm hmn.le)).1, Real.pi_pos]

/-- For `n ≥ 2`, `cos (freeBeamFreq n) = (cosh (freeBeamFreq n))⁻¹`. -/
theorem cos_freeBeamFreq_eq_inv_cosh {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (freeBeamFreq n) = (Real.cosh (freeBeamFreq n))⁻¹ :=
  eq_inv_of_mul_eq_one_left (freeBeamFreq_cos_mul_cosh_eq_one hn)

/-- For `n ≥ 2`, `cos (freeBeamFreq n) > 0`. -/
theorem cos_freeBeamFreq_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.cos (freeBeamFreq n) := by
  rw [cos_freeBeamFreq_eq_inv_cosh hn]; exact inv_pos.mpr (Real.cosh_pos _)

/-- For `n ≥ 2`, `sin (freeBeamFreq n) = (-1)^(n + 1) * sinh (freeBeamFreq n) /
cosh (freeBeamFreq n)`. -/
theorem sin_freeBeamFreq_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.sin (freeBeamFreq n) =
      (-1 : ℝ) ^ (n + 1) * Real.sinh (freeBeamFreq n) / Real.cosh (freeBeamFreq n) := by
  set β := freeBeamFreq n
  set c : ℝ := (2 * (n : ℝ) - 1) * Real.pi / 2
  have hmem := freeBeamFreq_mem_Icc hn
  have hc_def : c = (2 * (n : ℝ) - 1) * Real.pi / 2 := rfl
  have hpow_one : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsin_sgn : 0 < (-1 : ℝ) ^ (n + 1) * Real.sin β := by
    have hsin_eq : Real.sin β = (-1 : ℝ) ^ (n + 1) * Real.cos (β - c) := by
      conv_lhs => rw [show β = c + (β - c) by ring]; exact sin_asymptotic_add n (β - c)
    rw [hsin_eq, ← mul_assoc, ← sq, hpow_one, one_mul]
    exact Real.cos_pos_of_mem_Ioo (x := β - c)
      ⟨by linarith [hmem.1, Real.pi_pos, hc_def], by linarith [hmem.2, Real.pi_pos, hc_def]⟩
  have hcosh_ne : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have h1 : Real.sin β ^ 2 + (Real.cosh β)⁻¹ ^ 2 = 1 := by
    have hcos := cos_freeBeamFreq_eq_inv_cosh hn
    change Real.cos β = (Real.cosh β)⁻¹ at hcos
    rw [← hcos]; exact Real.sin_sq_add_cos_sq β
  have h2 := Real.cosh_sq_sub_sinh_sq β
  have hsq : Real.sin β ^ 2 = (Real.sinh β / Real.cosh β) ^ 2 := by
    field_simp [hcosh_ne] at h1 ⊢; linarith
  have hdiv_pos := div_pos (Real.sinh_pos_iff.mpr (freeBeamFreq_pos hn)) (Real.cosh_pos β)
  have hpow2 : (-1 : ℝ) ^ (n + 1) * Real.sin β = Real.sinh β / Real.cosh β := by
    have hsq2 : ((-1 : ℝ) ^ (n + 1) * Real.sin β) ^ 2 = (Real.sinh β / Real.cosh β) ^ 2 := by
      calc ((-1 : ℝ) ^ (n + 1) * Real.sin β) ^ 2 = ((-1 : ℝ) ^ (n + 1)) ^ 2 * Real.sin β ^ 2 := by
            ring
        _ = (Real.sinh β / Real.cosh β) ^ 2 := by rw [hpow_one, one_mul, hsq]
    nlinarith
  calc Real.sin β = ((-1 : ℝ) ^ (n + 1)) ^ 2 * Real.sin β := by rw [hpow_one, one_mul]
    _ = (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * Real.sin β) := by ring
    _ = (-1 : ℝ) ^ (n + 1) * Real.sinh β / Real.cosh β := by rw [hpow2, mul_div_assoc]

/-- For `n ≥ 2`, `sinh (freeBeamFreq n) + sin (freeBeamFreq n) > 0`. -/
theorem sinh_add_sin_freeBeamFreq_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.sinh (freeBeamFreq n) + Real.sin (freeBeamFreq n) := by
  have hlt := Real.self_lt_sinh_iff.mpr (freeBeamFreq_pos hn)
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge3 : 3 ≤ freeBeamFreq n := by nlinarith [(freeBeamFreq_mem_Icc hn).1, Real.pi_gt_three]
  linarith [Real.neg_one_le_sin (freeBeamFreq n)]

/-- Sharp quantitative asymptotic error bound for `n ≥ 2`:
`|β_n - (2n - 1)π/2| ≤ π / (2 * cosh β_n) ≤ π * exp (-β_n)`. -/
theorem abs_freeBeamFreq_sub_asymptotic_le {n : ℕ} (hn : 2 ≤ n) :
    |freeBeamFreq n - (2 * (n : ℝ) - 1) * Real.pi / 2| ≤
        Real.pi / (2 * Real.cosh (freeBeamFreq n)) ∧
      Real.pi / (2 * Real.cosh (freeBeamFreq n)) ≤ Real.pi * Real.exp (-freeBeamFreq n) := by
  set β := freeBeamFreq n
  set c : ℝ := (2 * (n : ℝ) - 1) * Real.pi / 2
  set t : ℝ := β - c
  have hmem := freeBeamFreq_mem_Icc hn
  have hc_def : c = (2 * (n : ℝ) - 1) * Real.pi / 2 := rfl
  have ht_def : t = β - c := rfl
  have hjordan := Real.mul_abs_le_abs_sin (x := t) (abs_le.mpr
    ⟨by linarith [hmem.1, Real.pi_pos, hc_def, ht_def],
     by linarith [hmem.2, Real.pi_pos, hc_def, ht_def]⟩)
  have hcos_eq : Real.cos β = (-1 : ℝ) ^ n * Real.sin t := by
    conv_lhs => rw [show β = c + t by ring]; rw [cos_asymptotic_add]
  have hpow : |(-1 : ℝ) ^ n| = 1 := by
    rcases Nat.even_or_odd n with he | ho
    · simp [neg_one_pow_even he]
    · simp [neg_one_pow_odd ho]
  have habs_sin : |Real.sin t| = (Real.cosh β)⁻¹ := by
    rw [← one_mul |Real.sin t|, ← hpow, ← abs_mul, ← hcos_eq,
      abs_of_pos (cos_freeBeamFreq_pos hn), cos_freeBeamFreq_eq_inv_cosh hn]
  have h1 : |t| ≤ Real.pi / (2 * Real.cosh β) := by
    have hle := mul_le_mul_of_nonneg_left (hjordan.trans_eq habs_sin)
      (by positivity : 0 ≤ Real.pi / 2)
    have hpi := Real.pi_pos.ne'
    have hlhs : Real.pi / 2 * (2 / Real.pi * |t|) = |t| := by field_simp [hpi]
    have hrhs : Real.pi / 2 * (Real.cosh β)⁻¹ = Real.pi / (2 * Real.cosh β) := by ring
    linarith
  have h2 : Real.pi / (2 * Real.cosh β) ≤ Real.pi * Real.exp (-β) := by
    have hexp : Real.exp β ≤ 2 * Real.cosh β := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-β)]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos β) hexp)
      Real.pi_pos.le
  exact ⟨h1, h2⟩

/-- Exponential error bound `|β_n - (2n - 1)π/2| ≤ π * exp (-β_n)` for `n ≥ 2`. -/
theorem abs_freeBeamFreq_sub_asymptotic_le_exp {n : ℕ} (hn : 2 ≤ n) :
    |freeBeamFreq n - (2 * (n : ℝ) - 1) * Real.pi / 2| ≤ Real.pi * Real.exp (-freeBeamFreq n) :=
  (abs_freeBeamFreq_sub_asymptotic_le hn).1.trans (abs_freeBeamFreq_sub_asymptotic_le hn).2

/-- Asymptotic convergence rate: `β_n - (2n - 1)π/2 = o(1 / n)` as `n → ∞`. -/
theorem freeBeamFreq_asymptotic_isLittleO :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ ↦ freeBeamFreq n - (2 * (n : ℝ) - 1) * Real.pi / 2)
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  refine Filter.eventually_atTop.mpr ⟨max 2 (Nat.ceil (2 * Real.pi / ε) + 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnc : Nat.ceil (2 * Real.pi / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hβ_ge_n : (n : ℝ) ≤ freeBeamFreq n := by
    nlinarith [(freeBeamFreq_mem_Icc hn2).1, Real.pi_gt_three, Real.pi_lt_four]
  have hexp_ge : (n : ℝ) ^ 2 / 2 ≤ Real.exp (freeBeamFreq n) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith [Real.exp_le_exp.mpr hβ_ge_n]
  have h2 : Real.exp (-freeBeamFreq n) ≤ 2 / (n : ℝ) ^ 2 := by
    rw [Real.exp_neg, ← one_div, one_div_le (Real.exp_pos _) (by positivity), one_div_div]
    exact hexp_ge
  have hN_bound : 2 * Real.pi / (n : ℝ) ≤ ε := by
    have h0' := (div_le_iff₀ hε).mp (Nat.le_ceil (2 * Real.pi / ε))
    have h1 : (Nat.ceil (2 * Real.pi / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    have h1' := mul_le_mul_of_nonneg_right h1 hε.le
    rw [div_le_iff₀ hn_pos]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  calc |freeBeamFreq n - (2 * (n : ℝ) - 1) * Real.pi / 2|
      ≤ Real.pi * Real.exp (-freeBeamFreq n) := abs_freeBeamFreq_sub_asymptotic_le_exp hn2
    _ ≤ Real.pi * (2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    _ = 2 * Real.pi / (n : ℝ) * (1 / (n : ℝ)) := by ring
    _ ≤ ε * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hN_bound (by positivity)

/-! ### 2. Krylov Eigenfunctions `ψ_n`, Normalized Eigenfunctions `φ_n`, and Orthonormality -/

/-- Krylov modal ratio `σ(β) = (cosh β - cos β) / (sinh β + sin β)`. -/
noncomputable def freeBeamSigma (β : ℝ) : ℝ :=
  (Real.cosh β - Real.cos β) / (Real.sinh β + Real.sin β)

/-- Explicit defining formula for `ODE.freeBeamSigma`. -/
theorem freeBeamSigma_def :
    freeBeamSigma = fun β ↦ (Real.cosh β - Real.cos β) / (Real.sinh β + Real.sin β) := rfl

private lemma freeBeamSigma_eq_sinh_div {n : ℕ} (hn : 2 ≤ n) :
    freeBeamSigma (freeBeamFreq n) =
      Real.sinh (freeBeamFreq n) / (Real.cosh (freeBeamFreq n) - (-1 : ℝ) ^ n) := by
  set β := freeBeamFreq n; set ε : ℝ := (-1 : ℝ) ^ n
  have hcos : Real.cos β = (Real.cosh β)⁻¹ := cos_freeBeamFreq_eq_inv_cosh hn
  have hsin : Real.sin β = -ε * Real.sinh β / Real.cosh β := by
    rw [sin_freeBeamFreq_eq hn, pow_succ]; dsimp [ε]; ring
  have hcosh_gt : 1 < Real.cosh β := Real.one_lt_cosh.mpr (freeBeamFreq_pos hn).ne'
  have hcosh_ne : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have hsinh_ne : Real.sinh β ≠ 0 := (Real.sinh_pos_iff.mpr (freeBeamFreq_pos hn)).ne'
  have hden_ne : Real.cosh β - ε ≠ 0 := by
    rcases Nat.even_or_odd n with he | ho
    · rw [show ε = 1 from neg_one_pow_even he]; linarith
    · rw [show ε = -1 from neg_one_pow_odd ho]; linarith
  have hsq : Real.cosh β ^ 2 - 1 = Real.sinh β ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq β]
  have hnum : Real.cosh β - Real.cos β = Real.sinh β ^ 2 / Real.cosh β := by
    rw [hcos]; field_simp [hcosh_ne]; linarith [hsq]
  have hden : Real.sinh β + Real.sin β = Real.sinh β * (Real.cosh β - ε) / Real.cosh β := by
    rw [hsin]; field_simp [hcosh_ne]; ring
  rw [freeBeamSigma_def]; dsimp only; rw [hnum, hden]; field_simp [hcosh_ne, hsinh_ne, hden_ne]

/-- For even `n ≥ 2`, `σ(β_n) = sinh β_n / (cosh β_n - 1)`. -/
theorem freeBeamSigma_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    freeBeamSigma (freeBeamFreq n) =
      Real.sinh (freeBeamFreq n) / (Real.cosh (freeBeamFreq n) - 1) := by
  rw [freeBeamSigma_eq_sinh_div hn, neg_one_pow_even heven]

/-- For odd `n ≥ 2`, `σ(β_n) = sinh β_n / (cosh β_n + 1)`. -/
theorem freeBeamSigma_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    freeBeamSigma (freeBeamFreq n) =
      Real.sinh (freeBeamFreq n) / (Real.cosh (freeBeamFreq n) + 1) := by
  rw [freeBeamSigma_eq_sinh_div hn, neg_one_pow_odd hodd, sub_neg_eq_add]

/-- For `n ≥ 2`, `ODE.freeBeamSigma (ODE.freeBeamFreq n) > 0`. -/
theorem freeBeamSigma_pos {n : ℕ} (hn : 2 ≤ n) : 0 < freeBeamSigma (freeBeamFreq n) := by
  have hsinh := Real.sinh_pos_iff.mpr (freeBeamFreq_pos hn)
  have hcosh := Real.one_lt_cosh.mpr (freeBeamFreq_pos hn).ne'
  rcases Nat.even_or_odd n with he | ho
  · rw [freeBeamSigma_even hn he]; exact div_pos hsinh (by linarith)
  · rw [freeBeamSigma_odd hn ho]; exact div_pos hsinh (by linarith)

/-- For `n ≥ 2`, `ODE.freeBeamSigma (ODE.freeBeamFreq n) ≠ 0`. -/
theorem freeBeamSigma_ne_zero {n : ℕ} (hn : 2 ≤ n) : freeBeamSigma (freeBeamFreq n) ≠ 0 :=
  (freeBeamSigma_pos hn).ne'

/-- Krylov beam shape function
`ψ_β(x) = sin (β * x) + sinh (β * x) - σ(β) * (cos (β * x) + cosh (β * x))`. -/
noncomputable def freeBeamPsi (β x : ℝ) : ℝ :=
  Real.sin (β * x) + Real.sinh (β * x) -
    freeBeamSigma β * (Real.cos (β * x) + Real.cosh (β * x))

/-- Explicit defining formula for `ODE.freeBeamPsi`. -/
theorem freeBeamPsi_def (β : ℝ) :
    freeBeamPsi β = fun x ↦
      Real.sin (β * x) + Real.sinh (β * x) -
        freeBeamSigma β * (Real.cos (β * x) + Real.cosh (β * x)) := rfl

/-- `ODE.freeBeamPsi β` is `C^∞` on `ℝ`. -/
theorem contDiff_freeBeamPsi (β : ℝ) : ContDiff ℝ ⊤ (freeBeamPsi β) := by
  rw [freeBeamPsi_def]; fun_prop

private lemma hasDerivAt_trigHyp_combo (β a b c d x : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sin (β * t) + b * Real.sinh (β * t) +
        c * Real.cos (β * t) + d * Real.cosh (β * t))
      (β * (a * Real.cos (β * x) + b * Real.cosh (β * x) -
        c * Real.sin (β * x) + d * Real.sinh (β * x))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by simpa using (hasDerivAt_id' x).const_mul β
  have h1 : HasDerivAt (fun t ↦ a * Real.sin (β * t)) (a * (Real.cos (β * x) * β)) x :=
    ((Real.hasDerivAt_sin (β * x)).comp x hlin).const_mul a
  have h2 : HasDerivAt (fun t ↦ b * Real.sinh (β * t)) (b * (Real.cosh (β * x) * β)) x :=
    ((Real.hasDerivAt_sinh (β * x)).comp x hlin).const_mul b
  have h3 : HasDerivAt (fun t ↦ c * Real.cos (β * t)) (c * (-Real.sin (β * x) * β)) x :=
    ((Real.hasDerivAt_cos (β * x)).comp x hlin).const_mul c
  have h4 : HasDerivAt (fun t ↦ d * Real.cosh (β * t)) (d * (Real.sinh (β * x) * β)) x :=
    ((Real.hasDerivAt_cosh (β * x)).comp x hlin).const_mul d
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1; ring

/-- First derivative of `ODE.freeBeamPsi β`. -/
theorem hasDerivAt_freeBeamPsi (β x : ℝ) :
    HasDerivAt (freeBeamPsi β)
      (β * (Real.cos (β * x) + Real.cosh (β * x) +
        freeBeamSigma β * (Real.sin (β * x) - Real.sinh (β * x)))) x := by
  have hfun : freeBeamPsi β = fun t ↦ 1 * Real.sin (β * t) + 1 * Real.sinh (β * t) +
      (-freeBeamSigma β) * Real.cos (β * t) + (-freeBeamSigma β) * Real.cosh (β * t) := by
    ext t; simp only [freeBeamPsi_def]; ring
  rw [hfun]
  convert hasDerivAt_trigHyp_combo β 1 1 (-freeBeamSigma β) (-freeBeamSigma β) x using 1; ring

/-- Explicit first derivative formula for `ODE.freeBeamPsi β`. -/
theorem deriv_freeBeamPsi (β x : ℝ) :
    deriv (freeBeamPsi β) x =
      β * (Real.cos (β * x) + Real.cosh (β * x) +
        freeBeamSigma β * (Real.sin (β * x) - Real.sinh (β * x))) :=
  (hasDerivAt_freeBeamPsi β x).deriv

/-- Explicit second derivative formula for `ODE.freeBeamPsi β`. -/
theorem iteratedDeriv_two_freeBeamPsi (β x : ℝ) :
    iteratedDeriv 2 (freeBeamPsi β) x =
      β ^ 2 * (Real.sinh (β * x) - Real.sin (β * x) +
        freeBeamSigma β * (Real.cos (β * x) - Real.cosh (β * x))) := by
  have hfun : deriv (freeBeamPsi β) = fun t ↦ (β * freeBeamSigma β) * Real.sin (β * t) +
      (-(β * freeBeamSigma β)) * Real.sinh (β * t) + β * Real.cos (β * t) +
      β * Real.cosh (β * t) := by ext t; rw [deriv_freeBeamPsi]; ring
  have hd : HasDerivAt (deriv (freeBeamPsi β))
      (β ^ 2 * (Real.sinh (β * x) - Real.sin (β * x) +
        freeBeamSigma β * (Real.cos (β * x) - Real.cosh (β * x)))) x := by
    rw [hfun]
    convert hasDerivAt_trigHyp_combo β (β * freeBeamSigma β) (-(β * freeBeamSigma β)) β β x
      using 1; ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hd.deriv

/-- Explicit third derivative formula for `ODE.freeBeamPsi β`. -/
theorem iteratedDeriv_three_freeBeamPsi (β x : ℝ) :
    iteratedDeriv 3 (freeBeamPsi β) x =
      β ^ 3 * (Real.cosh (β * x) - Real.cos (β * x) -
        freeBeamSigma β * (Real.sinh (β * x) + Real.sin (β * x))) := by
  have hfun : iteratedDeriv 2 (freeBeamPsi β) = fun t ↦ (-β ^ 2) * Real.sin (β * t) +
      β ^ 2 * Real.sinh (β * t) + (β ^ 2 * freeBeamSigma β) * Real.cos (β * t) +
      (-(β ^ 2 * freeBeamSigma β)) * Real.cosh (β * t) := by
    ext t; rw [iteratedDeriv_two_freeBeamPsi]; ring
  have hd : HasDerivAt (iteratedDeriv 2 (freeBeamPsi β))
      (β ^ 3 * (Real.cosh (β * x) - Real.cos (β * x) -
        freeBeamSigma β * (Real.sinh (β * x) + Real.sin (β * x)))) x := by
    rw [hfun]
    convert hasDerivAt_trigHyp_combo β (-β ^ 2) (β ^ 2) (β ^ 2 * freeBeamSigma β)
      (-(β ^ 2 * freeBeamSigma β)) x using 1; ring
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]; exact hd.deriv

/-- Fourth-order eigenvalue ODE for `ODE.freeBeamPsi β`: `ψ''''(x) = β^4 * ψ(x)`. -/
theorem iteratedDeriv_four_freeBeamPsi (β x : ℝ) :
    iteratedDeriv 4 (freeBeamPsi β) x = β ^ 4 * freeBeamPsi β x := by
  have hfun : iteratedDeriv 3 (freeBeamPsi β) = fun t ↦
      (-(β ^ 3 * freeBeamSigma β)) * Real.sin (β * t) +
      (-(β ^ 3 * freeBeamSigma β)) * Real.sinh (β * t) +
      (-β ^ 3) * Real.cos (β * t) + β ^ 3 * Real.cosh (β * t) := by
    ext t; rw [iteratedDeriv_three_freeBeamPsi]; ring
  have hd : HasDerivAt (iteratedDeriv 3 (freeBeamPsi β)) (β ^ 4 * freeBeamPsi β x) x := by
    rw [hfun]
    convert hasDerivAt_trigHyp_combo β (-(β ^ 3 * freeBeamSigma β))
      (-(β ^ 3 * freeBeamSigma β)) (-β ^ 3) (β ^ 3) x using 1
    simp only [freeBeamPsi_def]; ring
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ]; exact hd.deriv

@[simp, grind =] theorem freeBeamPsi_zero (β : ℝ) : freeBeamPsi β 0 = -2 * freeBeamSigma β := by
  simp only [freeBeamPsi_def]; simp; ring

@[simp, grind =] theorem deriv_freeBeamPsi_zero (β : ℝ) : deriv (freeBeamPsi β) 0 = 2 * β := by
  rw [deriv_freeBeamPsi]; simp; ring

@[simp, grind =] theorem iteratedDeriv_two_freeBeamPsi_zero (β : ℝ) :
    iteratedDeriv 2 (freeBeamPsi β) 0 = 0 := by rw [iteratedDeriv_two_freeBeamPsi]; simp

@[simp, grind =] theorem iteratedDeriv_three_freeBeamPsi_zero (β : ℝ) :
    iteratedDeriv 3 (freeBeamPsi β) 0 = 0 := by rw [iteratedDeriv_three_freeBeamPsi]; simp

/-- Parity reflection identity `ψ_n(1 - x) = (-1)^n * ψ_n(x)` for `n ≥ 2`. -/
theorem freeBeamPsi_one_sub {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    freeBeamPsi (freeBeamFreq n) (1 - x) = (-1 : ℝ) ^ n * freeBeamPsi (freeBeamFreq n) x := by
  set β := freeBeamFreq n; set ε : ℝ := (-1 : ℝ) ^ n; set σ := freeBeamSigma β
  have hcos : Real.cos β = (Real.cosh β)⁻¹ := cos_freeBeamFreq_eq_inv_cosh hn
  have hsin : Real.sin β = -ε * Real.sinh β / Real.cosh β := by
    rw [sin_freeBeamFreq_eq hn, pow_succ]; dsimp [ε]; ring
  have hsig : σ = Real.sinh β / (Real.cosh β - ε) := freeBeamSigma_eq_sinh_div hn
  have hcosh_gt : 1 < Real.cosh β := Real.one_lt_cosh.mpr (freeBeamFreq_pos hn).ne'
  have hcosh_ne : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  have hε_cases : ε = 1 ∨ ε = -1 := by
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl (neg_one_pow_even he)
    · exact Or.inr (neg_one_pow_odd ho)
  have hden_ne : Real.cosh β - ε ≠ 0 := by rcases hε_cases with h | h <;> linarith
  have hsq : Real.sinh β ^ 2 = Real.cosh β ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq β]
  have hA : -Real.cos β - σ * Real.sin β = ε := by
    rw [hcos, hsin, hsig]; field_simp [hcosh_ne, hden_ne]; rw [hsq]
    rcases hε_cases with h | h <;> rw [h] <;> ring
  have hB : Real.sin β - σ * Real.cos β = -ε * σ := by
    rw [hcos, hsin, hsig]; field_simp [hcosh_ne, hden_ne]
    rcases hε_cases with h | h <;> rw [h] <;> ring
  have hC : -Real.cosh β + σ * Real.sinh β = ε := by
    rw [hsig]; field_simp [hden_ne]; rw [hsq]; rcases hε_cases with h | h <;> rw [h] <;> ring
  have hD : Real.sinh β - σ * Real.cosh β = -ε * σ := by rw [hsig]; field_simp [hden_ne]; ring
  calc freeBeamPsi β (1 - x)
      = (-Real.cos β - σ * Real.sin β) * Real.sin (β * x) +
          (Real.sin β - σ * Real.cos β) * Real.cos (β * x) +
          (-Real.cosh β + σ * Real.sinh β) * Real.sinh (β * x) +
          (Real.sinh β - σ * Real.cosh β) * Real.cosh (β * x) := by
        simp only [freeBeamPsi_def, show β * (1 - x) = β - β * x by ring]
        rw [Real.sin_sub, Real.cos_sub, Real.sinh_sub, Real.cosh_sub]; ring
    _ = ε * freeBeamPsi β x := by rw [hA, hB, hC, hD]; simp only [freeBeamPsi_def]; ring

private lemma deriv_one_sub_of_one_sub_eq {g : ℝ → ℝ} {c : ℝ}
    (hg : Differentiable ℝ g) (hsym : ∀ x : ℝ, g (1 - x) = c * g x) (x : ℝ) :
    deriv g (1 - x) = -c * deriv g x := by
  have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
  have ha := (hg (1 - x)).hasDerivAt.comp x hs
  have hb : HasDerivAt (fun t ↦ g (1 - t)) (c * deriv g x) x := by
    rw [show (fun t ↦ g (1 - t)) = fun t ↦ c * g t from funext hsym]
    exact (hg x).hasDerivAt.const_mul c
  linarith [ha.unique hb]

private lemma hasDerivAt_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have h1 : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]; exact (hf.of_le le_top).differentiable_iteratedDeriv' 1
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (h1 x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (k : ℕ)
    (x : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]; exact ((hf.of_le le_top).differentiable_iteratedDeriv' k x).hasDerivAt

private lemma freeBeam_const_integral {g : ℝ → ℝ} {c : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt g 0 x) (h0 : g 0 = c) : ∫ x in (0 : ℝ)..1, g x = c := by
  have hc (x : ℝ) : g x = c :=
    (is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) x 0).trans h0
  simp [hc]

private lemma freeBeam_split_quad_integral (a b c d : ℝ → ℝ) (r s : ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    ∫ x in (0 : ℝ)..1, (a x ^ 2 + r * b x ^ 2 - s * c x * d x) =
      (∫ x in (0 : ℝ)..1, a x ^ 2) + r * (∫ x in (0 : ℝ)..1, b x ^ 2) -
        s * (∫ x in (0 : ℝ)..1, c x * d x) := by
  have hi1 : IntervalIntegrable (fun x ↦ a x ^ 2) MeasureTheory.volume 0 1 :=
    (ha.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x ↦ r * b x ^ 2) MeasureTheory.volume 0 1 :=
    ((hb.pow 2).const_mul r).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x ↦ s * c x * d x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x ↦ s * c x * d x).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul,
    show (fun x ↦ s * c x * d x) = fun x ↦ s * (c x * d x) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]

private lemma freeBeam_ibp_orders {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    (h20 : iteratedDeriv 2 f 0 = 0) (h21 : iteratedDeriv 2 f 1 = 0)
    (h30 : iteratedDeriv 3 f 0 = 0) (h31 : iteratedDeriv 3 f 1 = 0) :
    (∫ x in (0 : ℝ)..1, deriv f x * iteratedDeriv 3 f x =
        -(∫ x in (0 : ℝ)..1, iteratedDeriv 2 f x ^ 2)) ∧
      (∫ x in (0 : ℝ)..1, iteratedDeriv 2 f x ^ 2 =
        ∫ x in (0 : ℝ)..1, f x * iteratedDeriv 4 f x) ∧
      (∫ x in (0 : ℝ)..1, iteratedDeriv 3 f x ^ 2 =
        -(∫ x in (0 : ℝ)..1, iteratedDeriv 2 f x * iteratedDeriv 4 f x)) := by
  have hc1 : Continuous (deriv f) := by
    simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 le_top
  have hc2 := hf.continuous_iteratedDeriv 2 le_top
  have hc3 := hf.continuous_iteratedDeriv 3 le_top
  have hc4 := hf.continuous_iteratedDeriv 4 le_top
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff hf x)
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hf 2 x)
    (hc2.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)
  rw [h21, h20] at h1; simp only [mul_zero, sub_zero, zero_sub] at h1
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hf 3 x)
    (hc1.intervalIntegrable 0 1) (hc4.intervalIntegrable 0 1)
  rw [h31, h30] at h2; simp only [mul_zero, sub_zero, zero_sub] at h2
  have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hf 2 x)
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hf 3 x)
    (hc3.intervalIntegrable 0 1) (hc4.intervalIntegrable 0 1)
  rw [h21, h20] at h3; simp only [zero_mul, sub_zero, zero_sub] at h3
  have hsq2 : ∫ x in (0 : ℝ)..1, iteratedDeriv 2 f x ^ 2 =
      ∫ x in (0 : ℝ)..1, iteratedDeriv 2 f x * iteratedDeriv 2 f x := by congr 1; ext x; ring
  have hsq3 : ∫ x in (0 : ℝ)..1, iteratedDeriv 3 f x ^ 2 =
      ∫ x in (0 : ℝ)..1, iteratedDeriv 3 f x * iteratedDeriv 3 f x := by congr 1; ext x; ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma freeBeamPsi_bcs {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv 2 (freeBeamPsi (freeBeamFreq n)) 1 = 0 ∧
      iteratedDeriv 3 (freeBeamPsi (freeBeamFreq n)) 1 = 0 := by
  set ψ := freeBeamPsi (freeBeamFreq n)
  have hcd := contDiff_freeBeamPsi (freeBeamFreq n)
  have hd1 : Differentiable ℝ (deriv ψ) := by
    rw [← iteratedDeriv_one]; exact (hcd.of_le le_top).differentiable_iteratedDeriv' 1
  have h1 := deriv_one_sub_of_one_sub_eq (hcd.differentiable (by simp)) (freeBeamPsi_one_sub hn)
  have h2 : ∀ x : ℝ, iteratedDeriv 2 ψ (1 - x) = (-1 : ℝ) ^ n * iteratedDeriv 2 ψ x := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      deriv_one_sub_of_one_sub_eq hd1 h1 x]; ring
  have h3 : ∀ x : ℝ, iteratedDeriv 3 ψ (1 - x) = -((-1 : ℝ) ^ n) * iteratedDeriv 3 ψ x := fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      deriv_one_sub_of_one_sub_eq ((hcd.of_le le_top).differentiable_iteratedDeriv' 2) h2 x]
  exact ⟨by simpa [ψ, iteratedDeriv_two_freeBeamPsi_zero] using h2 0,
    by simpa [ψ, iteratedDeriv_three_freeBeamPsi_zero] using h3 0⟩

/-- Exact `L²(0, 1)` norm identity `∫ x in 0..1, ψ_n(x)^2 = σ_n^2` for `n ≥ 2`. -/
theorem integral_sq_freeBeamPsi_eq_sigma_sq {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in (0 : ℝ)..1, freeBeamPsi (freeBeamFreq n) x ^ 2 = freeBeamSigma (freeBeamFreq n) ^ 2 := by
  set β := freeBeamFreq n; set ψ := freeBeamPsi β; set σ := freeBeamSigma β
  have hβ_ne : β ≠ 0 := (freeBeamFreq_pos hn).ne'
  have hcd : ContDiff ℝ ⊤ ψ := contDiff_freeBeamPsi β
  obtain ⟨h2_1, h3_1⟩ := freeBeamPsi_bcs hn
  obtain ⟨hibp1, hibp2, -⟩ := freeBeam_ibp_orders hcd
    (iteratedDeriv_two_freeBeamPsi_zero β) h2_1 (iteratedDeriv_three_freeBeamPsi_zero β) h3_1
  have hIntE := freeBeam_const_integral (g := fun x ↦ ψ x ^ 2 + β⁻¹ ^ 4 * iteratedDeriv 2 ψ x ^ 2 -
      2 * β⁻¹ ^ 4 * deriv ψ x * iteratedDeriv 3 ψ x) (c := 4 * σ ^ 2)
    (fun x ↦ by
      have hd0 : HasDerivAt ψ (deriv ψ x) x := (hcd.differentiable (by simp) x).hasDerivAt
      have hd1 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) x := hasDerivAt_deriv_of_contDiff hcd x
      have hd2 : HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ x) x :=
        hasDerivAt_iteratedDeriv_of_contDiff hcd 2 x
      have hd3 : HasDerivAt (iteratedDeriv 3 ψ) (β ^ 4 * ψ x) x := by
        rw [← iteratedDeriv_four_freeBeamPsi β x]
        exact hasDerivAt_iteratedDeriv_of_contDiff hcd 3 x
      have hmul : HasDerivAt (fun t ↦ 2 * β⁻¹ ^ 4 * deriv ψ t * iteratedDeriv 3 ψ t)
          (2 * β⁻¹ ^ 4 * iteratedDeriv 2 ψ x * iteratedDeriv 3 ψ x +
            2 * β⁻¹ ^ 4 * deriv ψ x * (β ^ 4 * ψ x)) x := by
        convert ((hd1.const_mul (2 * β⁻¹ ^ 4)).fun_mul hd3) using 1
      convert ((hd0.fun_pow 2).fun_add ((hd2.fun_pow 2).const_mul (β⁻¹ ^ 4))).fun_sub hmul using 1
      field_simp [hβ_ne]; ring)
    (by dsimp only [ψ, σ]
        rw [freeBeamPsi_zero, iteratedDeriv_two_freeBeamPsi_zero,
          iteratedDeriv_three_freeBeamPsi_zero]; ring)
  have hE_split := freeBeam_split_quad_integral ψ (iteratedDeriv 2 ψ) (deriv ψ)
    (iteratedDeriv 3 ψ) (β⁻¹ ^ 4) (2 * β⁻¹ ^ 4) hcd.continuous
    (hcd.continuous_iteratedDeriv 2 le_top)
    (by simpa [iteratedDeriv_one] using hcd.continuous_iteratedDeriv 1 le_top)
    (hcd.continuous_iteratedDeriv 3 le_top)
  have hibp_rhs : ∫ x in (0 : ℝ)..1, ψ x * iteratedDeriv 4 ψ x =
      β ^ 4 * ∫ x in (0 : ℝ)..1, ψ x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x
    rw [iteratedDeriv_four_freeBeamPsi]; ring
  have hterm2 : β⁻¹ ^ 4 * ∫ x in (0 : ℝ)..1, iteratedDeriv 2 ψ x ^ 2 =
      ∫ x in (0 : ℝ)..1, ψ x ^ 2 := by rw [hibp2, hibp_rhs]; field_simp [hβ_ne]
  have hterm3 : 2 * β⁻¹ ^ 4 * ∫ x in (0 : ℝ)..1, deriv ψ x * iteratedDeriv 3 ψ x =
      -(2 * ∫ x in (0 : ℝ)..1, ψ x ^ 2) := by rw [hibp1, hibp2, hibp_rhs]; field_simp [hβ_ne]
  rw [hIntE, hterm2, hterm3] at hE_split; linarith

/-- Normalized free-free Euler–Bernoulli beam eigenfunctions `φ_n` on `[0, 1]`:
`φ_0(x) = 1`, `φ_1(x) = √3 * (2 * x - 1)`, and `φ_n(x) = ψ_n(x) / σ_n` for `n ≥ 2`. -/
noncomputable def freeBeamPhi : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ Real.sqrt 3 * (2 * x - 1)
  | n + 2 => fun x ↦ freeBeamPsi (freeBeamFreq (n + 2)) x / freeBeamSigma (freeBeamFreq (n + 2))

@[simp, grind =] theorem freeBeamPhi_zero (x : ℝ) : freeBeamPhi 0 x = 1 := rfl

@[simp, grind =] theorem freeBeamPhi_one (x : ℝ) :
    freeBeamPhi 1 x = Real.sqrt 3 * (2 * x - 1) := rfl

/-- Explicit formula for `ODE.freeBeamPhi n` when `n ≥ 2`. -/
theorem freeBeamPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    freeBeamPhi n x = freeBeamPsi (freeBeamFreq n) x / freeBeamSigma (freeBeamFreq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- `L²(0, 1)` normalization identity `φ_n(x) = ψ_n(x) / √(∫ t in 0..1, ψ_n(t)^2)` for `n ≥ 2`. -/
theorem freeBeamPhi_eq_div_norm {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    freeBeamPhi n x = freeBeamPsi (freeBeamFreq n) x /
      Real.sqrt (∫ t in (0 : ℝ)..1, freeBeamPsi (freeBeamFreq n) t ^ 2) := by
  rw [freeBeamPhi_of_two_le hn, integral_sq_freeBeamPsi_eq_sigma_sq hn,
    Real.sqrt_sq (freeBeamSigma_pos hn).le]

/-- Every eigenfunction `ODE.freeBeamPhi n` is `C^∞` on `ℝ`. -/
theorem contDiff_freeBeamPhi (n : ℕ) : ContDiff ℝ ⊤ (freeBeamPhi n) := by
  rcases n with _ | _ | m
  · exact contDiff_const
  · change ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.sqrt 3 * (2 * x - 1)); fun_prop
  · change ContDiff ℝ ⊤
      (fun x : ℝ ↦ freeBeamPsi (freeBeamFreq (m + 2)) x / freeBeamSigma (freeBeamFreq (m + 2)))
    exact (contDiff_freeBeamPsi _).div_const _

@[simp, grind =] theorem deriv_freeBeamPhi_zero_mode (x : ℝ) : deriv (freeBeamPhi 0) x = 0 := by
  have hfun : freeBeamPhi 0 = fun _ ↦ 1 := rfl; rw [hfun]; simp

@[simp, grind =] theorem deriv_freeBeamPhi_one_mode (x : ℝ) :
    deriv (freeBeamPhi 1) x = 2 * Real.sqrt 3 := by
  have hfun : freeBeamPhi 1 = fun t ↦ Real.sqrt 3 * (2 * t - 1) := rfl
  have hd : HasDerivAt (freeBeamPhi 1) (2 * Real.sqrt 3) x := by
    rw [hfun]
    convert (((hasDerivAt_id' x).const_mul 2).fun_sub (hasDerivAt_const x 1)).const_mul
      (Real.sqrt 3) using 1; ring
  exact hd.deriv

@[simp, grind =] theorem iteratedDeriv_two_freeBeamPhi_zero_mode (x : ℝ) :
    iteratedDeriv 2 (freeBeamPhi 0) x = 0 := by
  have hfun : freeBeamPhi 0 = fun _ ↦ (1 : ℝ) := rfl; rw [hfun, iteratedDeriv_const]; simp

@[simp, grind =] theorem iteratedDeriv_two_freeBeamPhi_one_mode (x : ℝ) :
    iteratedDeriv 2 (freeBeamPhi 1) x = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (freeBeamPhi 1) = fun _ ↦ 2 * Real.sqrt 3 from funext deriv_freeBeamPhi_one_mode]
  simp

@[simp, grind =] theorem iteratedDeriv_three_freeBeamPhi_zero_mode (x : ℝ) :
    iteratedDeriv 3 (freeBeamPhi 0) x = 0 := by
  have hfun : freeBeamPhi 0 = fun _ ↦ (1 : ℝ) := rfl; rw [hfun, iteratedDeriv_const]; simp

@[simp, grind =] theorem iteratedDeriv_three_freeBeamPhi_one_mode (x : ℝ) :
    iteratedDeriv 3 (freeBeamPhi 1) x = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show iteratedDeriv 2 (freeBeamPhi 1) = fun _ ↦ 0 from
      funext iteratedDeriv_two_freeBeamPhi_one_mode]; simp

private lemma iteratedDeriv_freeBeamPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (freeBeamPhi n) x =
      iteratedDeriv k (freeBeamPsi (freeBeamFreq n)) x / freeBeamSigma (freeBeamFreq n) := by
  have hfun : freeBeamPhi n =
      fun t ↦ (freeBeamSigma (freeBeamFreq n))⁻¹ * freeBeamPsi (freeBeamFreq n) t := by
    ext t; rw [freeBeamPhi_of_two_le hn, div_eq_inv_mul]
  rw [hfun, iteratedDeriv_const_mul_field, div_eq_inv_mul]

/-- First derivative of `ODE.freeBeamPhi n` for `n ≥ 2`. -/
theorem deriv_freeBeamPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    deriv (freeBeamPhi n) x =
      deriv (freeBeamPsi (freeBeamFreq n)) x / freeBeamSigma (freeBeamFreq n) := by
  rw [← iteratedDeriv_one, iteratedDeriv_freeBeamPhi_of_two_le hn 1, iteratedDeriv_one]

/-- Second derivative of `ODE.freeBeamPhi n` for `n ≥ 2`. -/
theorem iteratedDeriv_two_freeBeamPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    iteratedDeriv 2 (freeBeamPhi n) x =
      iteratedDeriv 2 (freeBeamPsi (freeBeamFreq n)) x / freeBeamSigma (freeBeamFreq n) :=
  iteratedDeriv_freeBeamPhi_of_two_le hn 2 x

/-- Third derivative of `ODE.freeBeamPhi n` for `n ≥ 2`. -/
theorem iteratedDeriv_three_freeBeamPhi_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    iteratedDeriv 3 (freeBeamPhi n) x =
      iteratedDeriv 3 (freeBeamPsi (freeBeamFreq n)) x / freeBeamSigma (freeBeamFreq n) :=
  iteratedDeriv_freeBeamPhi_of_two_le hn 3 x

/-- Fourth-order eigenvalue equation `φ_n''''(x) = β_n^4 * φ_n(x)` for ALL `n : ℕ`. -/
theorem iteratedDeriv_four_freeBeamPhi (n : ℕ) (x : ℝ) :
    iteratedDeriv 4 (freeBeamPhi n) x = freeBeamFreq n ^ 4 * freeBeamPhi n x := by
  rcases n with _ | _ | m
  · have hfun : freeBeamPhi 0 = fun _ ↦ (1 : ℝ) := rfl; rw [hfun, iteratedDeriv_const]; simp
  · rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
      show iteratedDeriv 3 (freeBeamPhi 1) = fun _ ↦ 0 from
        funext iteratedDeriv_three_freeBeamPhi_one_mode]; simp [freeBeamFreq_one]
  · rw [iteratedDeriv_freeBeamPhi_of_two_le (by omega) 4, iteratedDeriv_four_freeBeamPsi,
      freeBeamPhi_of_two_le (by omega)]; ring

/-- Parity reflection symmetry `φ_n(1 - x) = (-1)^n * φ_n(x)` for ALL `n : ℕ`. -/
theorem freeBeamPhi_one_sub (n : ℕ) (x : ℝ) :
    freeBeamPhi n (1 - x) = (-1 : ℝ) ^ n * freeBeamPhi n x := by
  rcases n with _ | _ | m
  · simp
  · simp; ring
  · rw [freeBeamPhi_of_two_le (by omega), freeBeamPhi_of_two_le (by omega),
      freeBeamPsi_one_sub (by omega)]; ring

private lemma deriv_freeBeamPhi_one_sub (n : ℕ) (x : ℝ) :
    deriv (freeBeamPhi n) (1 - x) = (-1 : ℝ) ^ (n + 1) * deriv (freeBeamPhi n) x := by
  have h := deriv_one_sub_of_one_sub_eq ((contDiff_freeBeamPhi n).differentiable (by simp))
    (freeBeamPhi_one_sub n) x
  rw [pow_succ]; linarith

private lemma iteratedDeriv_two_freeBeamPhi_one_sub (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (freeBeamPhi n) (1 - x) = (-1 : ℝ) ^ n * iteratedDeriv 2 (freeBeamPhi n) x := by
  have hd1 : Differentiable ℝ (deriv (freeBeamPhi n)) := by
    rw [← iteratedDeriv_one]
    exact ((contDiff_freeBeamPhi n).of_le le_top).differentiable_iteratedDeriv' 1
  have h := deriv_one_sub_of_one_sub_eq hd1 (deriv_freeBeamPhi_one_sub n) x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h, pow_succ]; ring

private lemma iteratedDeriv_three_freeBeamPhi_one_sub (n : ℕ) (x : ℝ) :
    iteratedDeriv 3 (freeBeamPhi n) (1 - x) =
      (-1 : ℝ) ^ (n + 1) * iteratedDeriv 3 (freeBeamPhi n) x := by
  have hd2 := ((contDiff_freeBeamPhi n).of_le le_top).differentiable_iteratedDeriv' 2
  have h := deriv_one_sub_of_one_sub_eq hd2 (iteratedDeriv_two_freeBeamPhi_one_sub n) x
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h, pow_succ]; ring

@[simp, grind =] theorem iteratedDeriv_two_freeBeamPhi_zero (n : ℕ) :
    iteratedDeriv 2 (freeBeamPhi n) 0 = 0 := by
  rcases n with _ | _ | m
  · exact iteratedDeriv_two_freeBeamPhi_zero_mode 0
  · exact iteratedDeriv_two_freeBeamPhi_one_mode 0
  · rw [iteratedDeriv_two_freeBeamPhi_of_two_le (by omega),
      iteratedDeriv_two_freeBeamPsi_zero, zero_div]

@[simp, grind =] theorem iteratedDeriv_two_freeBeamPhi_one (n : ℕ) :
    iteratedDeriv 2 (freeBeamPhi n) 1 = 0 := by
  simpa [iteratedDeriv_two_freeBeamPhi_zero] using iteratedDeriv_two_freeBeamPhi_one_sub n 0

@[simp, grind =] theorem iteratedDeriv_three_freeBeamPhi_zero (n : ℕ) :
    iteratedDeriv 3 (freeBeamPhi n) 0 = 0 := by
  rcases n with _ | _ | m
  · exact iteratedDeriv_three_freeBeamPhi_zero_mode 0
  · exact iteratedDeriv_three_freeBeamPhi_one_mode 0
  · rw [iteratedDeriv_three_freeBeamPhi_of_two_le (by omega),
      iteratedDeriv_three_freeBeamPsi_zero, zero_div]

@[simp, grind =] theorem iteratedDeriv_three_freeBeamPhi_one (n : ℕ) :
    iteratedDeriv 3 (freeBeamPhi n) 1 = 0 := by
  simpa [iteratedDeriv_three_freeBeamPhi_zero] using iteratedDeriv_three_freeBeamPhi_one_sub n 0

/-- Left endpoint value `φ_n(0) = -2` for `n ≥ 2`. -/
@[simp, grind =] theorem freeBeamPhi_zero_eq_neg_two {n : ℕ} (hn : 2 ≤ n) :
    freeBeamPhi n 0 = -2 := by
  rw [freeBeamPhi_of_two_le hn, freeBeamPsi_zero]; field_simp [freeBeamSigma_ne_zero hn]

/-- Right endpoint value `φ_n(1) = (-1)^(n + 1) * 2` for `n ≥ 2`. -/
theorem freeBeamPhi_one_eq {n : ℕ} (hn : 2 ≤ n) :
    freeBeamPhi n 1 = (-1 : ℝ) ^ (n + 1) * 2 := by
  have h := freeBeamPhi_one_sub n 0
  rw [sub_zero, freeBeamPhi_zero_eq_neg_two hn] at h; rw [h, pow_succ]; ring

/-- Left endpoint slope `φ_n'(0) = 2 * β_n / σ_n` for `n ≥ 2`. -/
theorem deriv_freeBeamPhi_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    deriv (freeBeamPhi n) 0 = 2 * freeBeamFreq n / freeBeamSigma (freeBeamFreq n) := by
  rw [deriv_freeBeamPhi_of_two_le hn, deriv_freeBeamPsi_zero]

/-- Right endpoint slope `φ_n'(1) = (-1)^(n + 1) * (2 * β_n / σ_n)` for `n ≥ 2`. -/
theorem deriv_freeBeamPhi_one_eq {n : ℕ} (hn : 2 ≤ n) :
    deriv (freeBeamPhi n) 1 =
      (-1 : ℝ) ^ (n + 1) * (2 * freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) := by
  have h := deriv_freeBeamPhi_one_sub n 0
  rw [sub_zero, deriv_freeBeamPhi_zero_eq hn] at h; exact h

private lemma integral_deriv2_freeBeamPhi_mul_deriv2_eq (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi n) x * iteratedDeriv 2 (freeBeamPhi m) x =
      freeBeamFreq n ^ 4 * ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x := by
  have hcn := contDiff_freeBeamPhi n; have hcm := contDiff_freeBeamPhi m
  have hc1m : Continuous (deriv (freeBeamPhi m)) := by
    simpa [iteratedDeriv_one] using hcm.continuous_iteratedDeriv 1 le_top
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hcn 2 x)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff hcm x)
    ((hcn.continuous_iteratedDeriv 3 le_top).intervalIntegrable 0 1)
    ((hcm.continuous_iteratedDeriv 2 le_top).intervalIntegrable 0 1)
  rw [iteratedDeriv_two_freeBeamPhi_one, iteratedDeriv_two_freeBeamPhi_zero] at hibp1
  simp only [zero_mul, sub_zero, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hcn 3 x)
    (fun x _ ↦ (hcm.differentiable (by simp) x).hasDerivAt)
    ((hcn.continuous_iteratedDeriv 4 le_top).intervalIntegrable 0 1) (hc1m.intervalIntegrable 0 1)
  rw [iteratedDeriv_three_freeBeamPhi_one, iteratedDeriv_three_freeBeamPhi_zero] at hibp2
  simp only [zero_mul, sub_zero, zero_sub] at hibp2
  have hsub : ∫ x in (0 : ℝ)..1, iteratedDeriv 4 (freeBeamPhi n) x * freeBeamPhi m x =
      freeBeamFreq n ^ 4 * ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x
    rw [iteratedDeriv_four_freeBeamPhi]; ring
  linarith [hibp1, hibp2, hsub]

/-- `L²(0, 1)` orthonormality of `ODE.freeBeamPhi` across ALL modes `n, m : ℕ`. -/
theorem integral_freeBeamPhi_mul_eq_delta (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x = if n = m then 1 else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp only [ite_true]
    rcases n with _ | _ | k
    · simp [freeBeamPhi_zero]
    · have hsq : ∫ x in (0 : ℝ)..1, freeBeamPhi 1 x * freeBeamPhi 1 x =
          3 * ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; rw [freeBeamPhi_one]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hint : ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2 = (1 / 3 : ℝ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ (2 * x - 1) ^ 3 / 6) (f' := fun x : ℝ ↦ (2 * x - 1) ^ 2)
          (fun x _ ↦ by
            convert (((((hasDerivAt_id' x).const_mul 2).fun_sub
              (hasDerivAt_const x 1)).fun_pow 3).div_const 6) using 1; ring)
          ((by fun_prop : Continuous fun x : ℝ ↦ (2 * x - 1) ^ 2).intervalIntegrable 0 1)
        norm_num at h; exact h
      rw [hsq, hint]; norm_num
    · rw [show (fun x ↦ freeBeamPhi (k + 2) x * freeBeamPhi (k + 2) x) =
          fun x ↦ (freeBeamSigma (freeBeamFreq (k + 2)))⁻¹ ^ 2 *
            freeBeamPsi (freeBeamFreq (k + 2)) x ^ 2 from
          funext fun _ ↦ by rw [freeBeamPhi_of_two_le (by omega)]; ring,
        intervalIntegral.integral_const_mul, integral_sq_freeBeamPsi_eq_sigma_sq (by omega)]
      field_simp [freeBeamSigma_ne_zero (n := k + 2) (by omega)]
  · simp only [hnm, ite_false]
    wlog hlt : n < m generalizing n m
    · have hsym : ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x =
          ∫ x in (0 : ℝ)..1, freeBeamPhi m x * freeBeamPhi n x := by congr 1; ext x; ring
      rw [hsym]; exact this m n (Ne.symm hnm) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnm))
    rcases le_or_gt 2 m with hm2 | hm2
    · have hsym1 := integral_deriv2_freeBeamPhi_mul_deriv2_eq n m
      have hsym2 := integral_deriv2_freeBeamPhi_mul_deriv2_eq m n
      have heq_d2 : ∫ x in (0 : ℝ)..1,
            iteratedDeriv 2 (freeBeamPhi n) x * iteratedDeriv 2 (freeBeamPhi m) x =
          ∫ x in (0 : ℝ)..1,
            iteratedDeriv 2 (freeBeamPhi m) x * iteratedDeriv 2 (freeBeamPhi n) x := by
        congr 1; ext x; ring
      have heq_phi : ∫ x in (0 : ℝ)..1, freeBeamPhi m x * freeBeamPhi n x =
          ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x := by congr 1; ext x; ring
      have hdiff : (freeBeamFreq m ^ 4 - freeBeamFreq n ^ 4) *
          ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x = 0 := by
        have hm_eq : freeBeamFreq m ^ 4 * ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x =
            freeBeamFreq n ^ 4 * ∫ x in (0 : ℝ)..1, freeBeamPhi n x * freeBeamPhi m x := by
          rw [← heq_phi, ← hsym2, ← heq_d2, hsym1, heq_phi]
        linarith
      have hfreq_lt : freeBeamFreq n < freeBeamFreq m := by
        rcases lt_or_ge n 2 with hn2 | hn2
        · interval_cases n <;> simp [freeBeamFreq_pos hm2]
        · exact freeBeamFreq_strictMono_ge_two hn2 hlt
      have hne : freeBeamFreq m ^ 4 - freeBeamFreq n ^ 4 ≠ 0 := by
        have := pow_lt_pow_left₀ hfreq_lt (freeBeamFreq_nonneg n) (by norm_num : 4 ≠ 0)
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    · have hn0 : n = 0 := by omega
      have hm1 : m = 1 := by omega
      subst hn0; subst hm1
      rw [show (fun x ↦ freeBeamPhi 0 x * freeBeamPhi 1 x) =
          fun x ↦ Real.sqrt 3 * (2 * x - 1) from funext fun _ ↦ by simp,
        intervalIntegral.integral_const_mul]
      have hint : ∫ x in (0 : ℝ)..1, (2 * x - 1) = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ x ^ 2 - x) (f' := fun x : ℝ ↦ 2 * x - 1)
          (fun x _ ↦ ((hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring))
          ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x - 1).intervalIntegrable 0 1)
        norm_num at h; exact h
      rw [hint, mul_zero]

/-- Flexural energy orthogonality:
`∫ x in 0..1, φ_n''(x) * φ_m''(x) = if n = m then β_n^4 else 0`. -/
theorem integral_freeBeamPhi_deriv2_mul_deriv2 (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi n) x * iteratedDeriv 2 (freeBeamPhi m) x =
      if n = m then freeBeamFreq n ^ 4 else 0 := by
  rw [integral_deriv2_freeBeamPhi_mul_deriv2_eq n m, integral_freeBeamPhi_mul_eq_delta n m]
  split_ifs <;> simp

/-! ### 3. Coupling Integral Matrices `ϰ_{nk}` and `θ_{nk}` -/

/-- Curvature-mode coupling matrix `ϰ_{nk} = ∫ x in 0..1, φ_n''(x) * φ_k(x)`. -/
noncomputable def freeBeamKappa (n k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi n) x * freeBeamPhi k x

/-- Explicit defining formula for `ODE.freeBeamKappa`. -/
theorem freeBeamKappa_def (n k : ℕ) :
    freeBeamKappa n k =
      ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi n) x * freeBeamPhi k x := rfl

/-- Gradient-mode coupling matrix `θ_{nk} = ∫ x in 0..1, φ_n'(x) * φ_k'(x)`. -/
noncomputable def freeBeamTheta (n k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, deriv (freeBeamPhi n) x * deriv (freeBeamPhi k) x

/-- Explicit defining formula for `ODE.freeBeamTheta`. -/
theorem freeBeamTheta_def (n k : ℕ) :
    freeBeamTheta n k =
      ∫ x in (0 : ℝ)..1, deriv (freeBeamPhi n) x * deriv (freeBeamPhi k) x := rfl

@[simp, grind =] theorem freeBeamKappa_zero_left (k : ℕ) : freeBeamKappa 0 k = 0 := by
  rw [freeBeamKappa_def]; simp [iteratedDeriv_two_freeBeamPhi_zero_mode]

@[simp, grind =] theorem freeBeamKappa_one_left (k : ℕ) : freeBeamKappa 1 k = 0 := by
  rw [freeBeamKappa_def]; simp [iteratedDeriv_two_freeBeamPhi_one_mode]

@[simp, grind =] theorem freeBeamTheta_zero_left (k : ℕ) : freeBeamTheta 0 k = 0 := by
  rw [freeBeamTheta_def]; simp [deriv_freeBeamPhi_zero_mode]

@[simp, grind =] theorem freeBeamTheta_zero_right (n : ℕ) : freeBeamTheta n 0 = 0 := by
  rw [freeBeamTheta_def]; simp [deriv_freeBeamPhi_zero_mode]

/-- Symmetry of the gradient coupling matrix `θ_{nk} = θ_{kn}`. -/
theorem freeBeamTheta_symm (n k : ℕ) : freeBeamTheta n k = freeBeamTheta k n := by
  rw [freeBeamTheta_def, freeBeamTheta_def]; congr 1; ext x; ring

@[simp, grind =] theorem freeBeamTheta_one_one : freeBeamTheta 1 1 = 12 := by
  rw [freeBeamTheta_def, show (fun x ↦ deriv (freeBeamPhi 1) x * deriv (freeBeamPhi 1) x) =
      fun _ ↦ (12 : ℝ) from funext fun _ ↦ by
        rw [deriv_freeBeamPhi_one_mode]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
  simp

/-- Parity vanishing: `ϰ_{nk} = 0` whenever `n + k` is odd. -/
theorem freeBeamKappa_eq_zero_of_odd_add {n k : ℕ} (hodd : Odd (n + k)) :
    freeBeamKappa n k = 0 := by
  rw [freeBeamKappa_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x ↦ iteratedDeriv 2 (freeBeamPhi n) x * freeBeamPhi k x) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [show (fun x ↦ iteratedDeriv 2 (freeBeamPhi n) (1 - x) * freeBeamPhi k (1 - x)) =
      fun x ↦ -(iteratedDeriv 2 (freeBeamPhi n) x * freeBeamPhi k x) from funext fun _ ↦ by
        rw [iteratedDeriv_two_freeBeamPhi_one_sub, freeBeamPhi_one_sub, mul_mul_mul_comm, ← pow_add,
          neg_one_pow_odd hodd]; ring,
    intervalIntegral.integral_neg] at hsub
  linarith

/-- Parity vanishing: `θ_{nk} = 0` whenever `n + k` is odd. -/
theorem freeBeamTheta_eq_zero_of_odd_add {n k : ℕ} (hodd : Odd (n + k)) :
    freeBeamTheta n k = 0 := by
  rw [freeBeamTheta_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x ↦ deriv (freeBeamPhi n) x * deriv (freeBeamPhi k) x) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [← pow_add, show n + 1 + (k + 1) = (n + k) + 2 from by omega, pow_add,
      neg_one_pow_odd hodd]; norm_num
  rw [show (fun x ↦ deriv (freeBeamPhi n) (1 - x) * deriv (freeBeamPhi k) (1 - x)) =
      fun x ↦ -(deriv (freeBeamPhi n) x * deriv (freeBeamPhi k) x) from funext fun _ ↦ by
        rw [deriv_freeBeamPhi_one_sub, deriv_freeBeamPhi_one_sub, mul_mul_mul_comm, hpow]; ring,
    intervalIntegral.integral_neg] at hsub
  linarith

private lemma freeBeamKappa_add_freeBeamTheta (n k : ℕ) :
    freeBeamKappa n k + freeBeamTheta n k =
      deriv (freeBeamPhi n) 1 * freeBeamPhi k 1 - deriv (freeBeamPhi n) 0 * freeBeamPhi k 0 := by
  rw [freeBeamKappa_def, freeBeamTheta_def]
  have hc1k : Continuous (deriv (freeBeamPhi k)) := by
    simpa [iteratedDeriv_one] using (contDiff_freeBeamPhi k).continuous_iteratedDeriv 1 le_top
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ ((contDiff_freeBeamPhi k).differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_of_contDiff (contDiff_freeBeamPhi n) x)
    (hc1k.intervalIntegrable 0 1)
    (((contDiff_freeBeamPhi n).continuous_iteratedDeriv 2 le_top).intervalIntegrable 0 1)
  have hlhs : ∫ x in (0 : ℝ)..1, freeBeamPhi k x * iteratedDeriv 2 (freeBeamPhi n) x =
      ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi n) x * freeBeamPhi k x := by
    congr 1; ext x; ring
  have hrhs : ∫ x in (0 : ℝ)..1, deriv (freeBeamPhi k) x * deriv (freeBeamPhi n) x =
      ∫ x in (0 : ℝ)..1, deriv (freeBeamPhi n) x * deriv (freeBeamPhi k) x := by
    congr 1; ext x; ring
  linarith [hibp, hlhs, hrhs]

private lemma freeBeam_boundary_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (heven : Even (a + b)) :
    deriv (freeBeamPhi a) 1 * freeBeamPhi b 1 - deriv (freeBeamPhi a) 0 * freeBeamPhi b 0 =
      8 * (freeBeamFreq a / freeBeamSigma (freeBeamFreq a)) := by
  rw [deriv_freeBeamPhi_one_eq ha, deriv_freeBeamPhi_zero_eq ha,
    freeBeamPhi_one_eq hb, freeBeamPhi_zero_eq_neg_two hb]
  have hpow : (-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ (b + 1) = 1 := by
    rw [← pow_add, show a + 1 + (b + 1) = (a + b) + 2 from by omega, pow_add,
      neg_one_pow_even heven]; norm_num
  calc (-1 : ℝ) ^ (a + 1) * (2 * freeBeamFreq a / freeBeamSigma (freeBeamFreq a)) *
        ((-1 : ℝ) ^ (b + 1) * 2) - 2 * freeBeamFreq a / freeBeamSigma (freeBeamFreq a) * (-2)
      = 4 * ((-1 : ℝ) ^ (a + 1) * (-1 : ℝ) ^ (b + 1)) *
          (freeBeamFreq a / freeBeamSigma (freeBeamFreq a)) +
        4 * (freeBeamFreq a / freeBeamSigma (freeBeamFreq a)) := by ring
    _ = 8 * (freeBeamFreq a / freeBeamSigma (freeBeamFreq a)) := by rw [hpow]; ring

private lemma freq_pow_four_mul_freeBeamKappa_symm (n k : ℕ) :
    freeBeamFreq n ^ 4 * freeBeamKappa k n = freeBeamFreq k ^ 4 * freeBeamKappa n k := by
  have helper (a b : ℕ) : freeBeamFreq a ^ 4 * freeBeamKappa b a =
      -(∫ x in (0 : ℝ)..1,
        iteratedDeriv 3 (freeBeamPhi b) x * iteratedDeriv 3 (freeBeamPhi a) x) := by
    rw [freeBeamKappa_def]
    have hcb := contDiff_freeBeamPhi b; have hca := contDiff_freeBeamPhi a
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hcb 2 x)
      (fun x _ ↦ hasDerivAt_iteratedDeriv_of_contDiff hca 3 x)
      ((hcb.continuous_iteratedDeriv 3 le_top).intervalIntegrable 0 1)
      ((hca.continuous_iteratedDeriv 4 le_top).intervalIntegrable 0 1)
    rw [iteratedDeriv_two_freeBeamPhi_one, iteratedDeriv_two_freeBeamPhi_zero] at hibp
    simp only [zero_mul, sub_zero, zero_sub] at hibp
    have hlhs : ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi b) x *
          iteratedDeriv 4 (freeBeamPhi a) x =
        freeBeamFreq a ^ 4 *
          ∫ x in (0 : ℝ)..1, iteratedDeriv 2 (freeBeamPhi b) x * freeBeamPhi a x := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x
      rw [iteratedDeriv_four_freeBeamPhi]; ring
    linarith [hibp, hlhs]
  have h1 := helper n k; have h2 := helper k n
  have hsym : ∫ x in (0 : ℝ)..1,
        iteratedDeriv 3 (freeBeamPhi k) x * iteratedDeriv 3 (freeBeamPhi n) x =
      ∫ x in (0 : ℝ)..1,
        iteratedDeriv 3 (freeBeamPhi n) x * iteratedDeriv 3 (freeBeamPhi k) x := by
    congr 1; ext x; ring
  linarith [h1, h2, hsym]

/-- Exact closed form `ϰ_{n,0} = -4 * β_n / σ_n` for even `n ≥ 2`. -/
theorem freeBeamKappa_even_zero {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    freeBeamKappa n 0 = -4 * freeBeamFreq n / freeBeamSigma (freeBeamFreq n) := by
  have h := freeBeamKappa_add_freeBeamTheta n 0
  rw [freeBeamTheta_zero_right, add_zero, freeBeamPhi_zero, freeBeamPhi_zero,
    deriv_freeBeamPhi_one_eq hn, deriv_freeBeamPhi_zero_eq hn, pow_succ,
    neg_one_pow_even heven] at h
  rw [h]; ring

/-- Exact closed form `θ_{1,n} = 8 * √3` for odd `n ≥ 3`. -/
theorem freeBeamTheta_one_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    freeBeamTheta 1 n = 8 * Real.sqrt 3 := by
  have h := freeBeamKappa_add_freeBeamTheta 1 n
  rw [freeBeamKappa_one_left, zero_add, deriv_freeBeamPhi_one_mode, deriv_freeBeamPhi_one_mode,
    freeBeamPhi_one_eq (by omega), freeBeamPhi_zero_eq_neg_two (by omega),
    pow_succ, neg_one_pow_odd hodd] at h
  rw [h]; ring

/-- Exact closed form `ϰ_{n,1} = 4 * √3 * (β_n / σ_n - 2)` for odd `n ≥ 3`. -/
theorem freeBeamKappa_odd_one {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    freeBeamKappa n 1 =
      4 * Real.sqrt 3 * (freeBeamFreq n / freeBeamSigma (freeBeamFreq n) - 2) := by
  have h := freeBeamKappa_add_freeBeamTheta n 1
  rw [freeBeamTheta_symm, freeBeamTheta_one_odd hn hodd,
    deriv_freeBeamPhi_one_eq (by omega), deriv_freeBeamPhi_zero_eq (by omega),
    freeBeamPhi_one, freeBeamPhi_one, pow_succ, neg_one_pow_odd hodd] at h
  have hcalc : -1 * -1 * (2 * freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) *
      (Real.sqrt 3 * (2 * 1 - 1)) -
      2 * freeBeamFreq n / freeBeamSigma (freeBeamFreq n) * (Real.sqrt 3 * (2 * 0 - 1)) =
      4 * Real.sqrt 3 * (freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) := by ring
  linarith [h, hcalc]

/-- Exact diagonal closed form `ϰ_{n,n} = 2 * (β_n / σ_n) - (β_n / σ_n)^2` for `n ≥ 2`. -/
theorem freeBeamKappa_diag {n : ℕ} (hn : 2 ≤ n) :
    freeBeamKappa n n =
      2 * (freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) -
        (freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) ^ 2 := by
  set β := freeBeamFreq n; set σ := freeBeamSigma β
  have hβ_ne : β ≠ 0 := (freeBeamFreq_pos hn).ne'
  have hsum : freeBeamKappa n n + freeBeamTheta n n = 8 * (β / σ) := by
    rw [freeBeamKappa_add_freeBeamTheta n n, freeBeam_boundary_pair hn hn ⟨n, rfl⟩]
  have hcd := contDiff_freeBeamPhi n
  obtain ⟨-, -, hibp3⟩ := freeBeam_ibp_orders hcd
    (iteratedDeriv_two_freeBeamPhi_zero n) (iteratedDeriv_two_freeBeamPhi_one n)
    (iteratedDeriv_three_freeBeamPhi_zero n) (iteratedDeriv_three_freeBeamPhi_one n)
  have hIntF := freeBeam_const_integral (g := fun x ↦ deriv (freeBeamPhi n) x ^ 2 +
      β⁻¹ ^ 4 * iteratedDeriv 3 (freeBeamPhi n) x ^ 2 -
      2 * freeBeamPhi n x * iteratedDeriv 2 (freeBeamPhi n) x) (c := 4 * (β / σ) ^ 2)
    (fun x ↦ by
      have hd0 := (hcd.differentiable (by simp) x).hasDerivAt
      have hd1 := hasDerivAt_deriv_of_contDiff hcd x
      have hd2 := hasDerivAt_iteratedDeriv_of_contDiff hcd 2 x
      have hd3 : HasDerivAt (iteratedDeriv 3 (freeBeamPhi n)) (β ^ 4 * freeBeamPhi n x) x := by
        rw [← iteratedDeriv_four_freeBeamPhi n x]
        exact hasDerivAt_iteratedDeriv_of_contDiff hcd 3 x
      have hmul : HasDerivAt (fun t ↦ 2 * freeBeamPhi n t * iteratedDeriv 2 (freeBeamPhi n) t)
          (2 * deriv (freeBeamPhi n) x * iteratedDeriv 2 (freeBeamPhi n) x +
            2 * freeBeamPhi n x * iteratedDeriv 3 (freeBeamPhi n) x) x := by
        convert ((hd0.const_mul 2).fun_mul hd2) using 1
      convert ((hd1.fun_pow 2).fun_add ((hd3.fun_pow 2).const_mul (β⁻¹ ^ 4))).fun_sub hmul using 1
      field_simp [hβ_ne]; ring)
    (by dsimp only [β, σ]
        rw [deriv_freeBeamPhi_zero_eq hn, iteratedDeriv_three_freeBeamPhi_zero,
          iteratedDeriv_two_freeBeamPhi_zero]; ring)
  have hF_split := freeBeam_split_quad_integral (deriv (freeBeamPhi n))
    (iteratedDeriv 3 (freeBeamPhi n)) (freeBeamPhi n) (iteratedDeriv 2 (freeBeamPhi n))
    (β⁻¹ ^ 4) 2 (by simpa [iteratedDeriv_one] using hcd.continuous_iteratedDeriv 1 le_top)
    (hcd.continuous_iteratedDeriv 3 le_top) hcd.continuous (hcd.continuous_iteratedDeriv 2 le_top)
  have ht1 : ∫ x in (0 : ℝ)..1, deriv (freeBeamPhi n) x ^ 2 = freeBeamTheta n n := by
    rw [freeBeamTheta_def]; congr 1; ext x; ring
  have ht2 : ∫ x in (0 : ℝ)..1, freeBeamPhi n x * iteratedDeriv 2 (freeBeamPhi n) x =
      freeBeamKappa n n := by rw [freeBeamKappa_def]; congr 1; ext x; ring
  have hterm3 : β⁻¹ ^ 4 * (∫ x in (0 : ℝ)..1, iteratedDeriv 3 (freeBeamPhi n) x ^ 2) =
      -freeBeamKappa n n := by
    have hrhs : ∫ x in (0 : ℝ)..1,
          iteratedDeriv 2 (freeBeamPhi n) x * iteratedDeriv 4 (freeBeamPhi n) x =
        β ^ 4 * freeBeamKappa n n := by
      rw [freeBeamKappa_def, ← intervalIntegral.integral_const_mul]; congr 1; ext x
      rw [iteratedDeriv_four_freeBeamPhi]; ring
    rw [hibp3, hrhs]; field_simp [hβ_ne]
  rw [hIntF, ht1, ht2, hterm3] at hF_split; linarith [hsum, hF_split]

/-- Exact diagonal closed form `θ_{n,n} = 6 * (β_n / σ_n) + (β_n / σ_n)^2` for `n ≥ 2`. -/
theorem freeBeamTheta_diag {n : ℕ} (hn : 2 ≤ n) :
    freeBeamTheta n n =
      6 * (freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) +
        (freeBeamFreq n / freeBeamSigma (freeBeamFreq n)) ^ 2 := by
  have h := freeBeamKappa_add_freeBeamTheta n n
  rw [freeBeam_boundary_pair hn hn ⟨n, rfl⟩, freeBeamKappa_diag hn] at h; linarith

/-- Exact off-diagonal closed form for `2 ≤ n`, `2 ≤ k`, `n ≠ k`, and `Even (n + k)`:
`ϰ_{n,k} = 8 * β_n^4 * (β_n / σ_n - β_k / σ_k) / (β_n^4 - β_k^4)`. -/
theorem freeBeamKappa_offdiag {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hne : n ≠ k)
    (heven : Even (n + k)) :
    freeBeamKappa n k =
      8 * freeBeamFreq n ^ 4 *
        (freeBeamFreq n / freeBeamSigma (freeBeamFreq n) -
          freeBeamFreq k / freeBeamSigma (freeBeamFreq k)) /
        (freeBeamFreq n ^ 4 - freeBeamFreq k ^ 4) := by
  have hsym := freq_pow_four_mul_freeBeamKappa_symm n k
  have hnk := freeBeamKappa_add_freeBeamTheta n k
  have hkn := freeBeamKappa_add_freeBeamTheta k n
  rw [freeBeamTheta_symm k n] at hkn
  rw [freeBeam_boundary_pair hn hk heven] at hnk
  rw [freeBeam_boundary_pair hk hn (by rwa [Nat.add_comm])] at hkn
  have hdiff_k : freeBeamKappa n k - freeBeamKappa k n =
      8 * (freeBeamFreq n / freeBeamSigma (freeBeamFreq n) -
        freeBeamFreq k / freeBeamSigma (freeBeamFreq k)) := by linarith
  have hmul : (freeBeamFreq n ^ 4 - freeBeamFreq k ^ 4) * freeBeamKappa n k =
      8 * freeBeamFreq n ^ 4 *
        (freeBeamFreq n / freeBeamSigma (freeBeamFreq n) -
          freeBeamFreq k / freeBeamSigma (freeBeamFreq k)) := by
    have heq : freeBeamFreq n ^ 4 * (freeBeamKappa n k - freeBeamKappa k n) =
        (freeBeamFreq n ^ 4 - freeBeamFreq k ^ 4) * freeBeamKappa n k := by linarith [hsym]
    rw [← heq, hdiff_k]; ring
  have hden : freeBeamFreq n ^ 4 - freeBeamFreq k ^ 4 ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ (freeBeamFreq_strictMono_ge_two hn hlt)
        (freeBeamFreq_nonneg n) (by norm_num : 4 ≠ 0); linarith
    · have := pow_lt_pow_left₀ (freeBeamFreq_strictMono_ge_two hk hgt)
        (freeBeamFreq_nonneg k) (by norm_num : 4 ≠ 0); linarith
  exact eq_div_of_mul_eq hden (by linarith [hmul])

/-- Strict inequality witness `ϰ_{2,0} < 0 = ϰ_{0,2}`. -/
theorem freeBeamKappa_two_zero_lt_zero_two : freeBeamKappa 2 0 < freeBeamKappa 0 2 := by
  rw [freeBeamKappa_even_zero (by omega) ⟨1, rfl⟩, freeBeamKappa_zero_left]
  exact div_neg_of_neg_of_pos (by linarith [freeBeamFreq_pos (by omega : 2 ≤ 2)])
    (freeBeamSigma_pos (by omega : 2 ≤ 2))

/-- Asymmetry witness: the curvature coupling matrix `ODE.freeBeamKappa` is not symmetric. -/
theorem freeBeamKappa_two_zero_ne_zero_two : freeBeamKappa 2 0 ≠ freeBeamKappa 0 2 :=
  freeBeamKappa_two_zero_lt_zero_two.ne

end ODE

end
