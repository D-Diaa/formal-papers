/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Probability.Distributions.BinomialTail.Okamoto
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Zhang–Zhou Non-Asymptotic Binomial Lower Tail Bound

This module establishes the Zhang--Zhou (2020, Theorem 9) non-asymptotic exponential lower tail
bound for the binomial distribution `Bin(n, p)`, together with `HasLaw` and `iIndepFun`
empirical-mean transfers, non-vacuity and Okamoto sandwich witnesses, and hypothesis-sharpness
counterexamples.

Whenever `1 ≤ n`, `p : unitInterval` satisfies `0 < (p : ℝ) < 1`, `1 < β`,
`0 ≤ ε ≤ (1 - (p : ℝ)) / β`, and `1 / (n : ℝ) ≤ ε + (p : ℝ)`, we prove:
```
zhangZhouLowerFactor β *
    Real.exp (-zhangZhouRateFactor β * (n : ℝ) * InformationTheory.binaryKLDiv (ε + (p : ℝ)) p)
  ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)},
```
with explicit positive constants `zhangZhouLowerFactor β = exp (-66 * (β / (β - 1)) ^ 2)` and
`zhangZhouRateFactor β = 10 * (β / (β - 1))` depending solely on `β`, and the existential theorem
`ProbabilityTheory.exists_zhangZhou_binomial_lower_tail` directly matching the standard statement.

## Main declarations

* `InformationTheory.binaryKLDiv_le_sq_div_of_mem_Ioo`: quadratic upper bound
  `binaryKLDiv u v ≤ (u - v) ^ 2 / (v * (1 - v))` on `Ioo 0 1`.
* `InformationTheory.mul_sq_div_two_mul_le_binaryKLDiv`: weighted quadratic lower bound
  `η * (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKLDiv q p` for `0 < p ≤ q < 1` and
  `0 < η` with `η * (1 - p) ≤ 1 - q`.
* `ProbabilityTheory.zhangZhouLowerFactor`, `ProbabilityTheory.zhangZhouLowerFactor_def`,
  `ProbabilityTheory.zhangZhouLowerFactor_pos`, `ProbabilityTheory.zhangZhouLowerFactor_lt_one`,
  `ProbabilityTheory.zhangZhouRateFactor`, `ProbabilityTheory.zhangZhouRateFactor_def`,
  `ProbabilityTheory.zhangZhouRateFactor_pos`: explicit positive Zhang--Zhou constants depending
  only on `β`.
* `ProbabilityTheory.binomial_real_ge_zhangZhou_of_const`,
  `ProbabilityTheory.binomial_real_div_sub_ge_zhangZhou_of_const`,
  `ProbabilityTheory.exists_zhangZhou_binomial_lower_tail`: Zhang--Zhou non-asymptotic exponential
  lower tail bounds on `Bin(n, p)`.
* `ProbabilityTheory.measureReal_ge_zhangZhou_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_div_sub_ge_zhangZhou_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_ge_zhangZhou_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.measureReal_div_sub_ge_zhangZhou_of_hasLaw_map_cast_binomial`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_zhangZhou_bernoulli`: `HasLaw` and independent
  Bernoulli-sum empirical-mean transfers.
* `ProbabilityTheory.zhangZhou_okamoto_sandwich_witness`,
  `ProbabilityTheory.exists_nontrivial_zhangZhou_interior_witness`,
  `ProbabilityTheory.zhangZhou_threshold_sharpness_witness`,
  `ProbabilityTheory.zhangZhou_upper_margin_sharpness_witness`,
  `ProbabilityTheory.zhangZhou_pos_prob_sharpness_witness`: non-vacuity, Okamoto upper-bound
  sandwich, interior multi-term witness, and sharpness counterexamples for the threshold
  `1 / n ≤ ε + p`, the upper margin `ε ≤ (1 - p) / β`, and `0 < p`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

/-! ### Analytic upper and weighted quadratic lower bounds for `binaryKLDiv` -/

namespace InformationTheory

/-- **Quadratic upper bound on `binaryKLDiv`**: for all `u, v ∈ Set.Ioo (0 : ℝ) 1`,
`binaryKLDiv u v ≤ (u - v) ^ 2 / (v * (1 - v))`. -/
theorem binaryKLDiv_le_sq_div_of_mem_Ioo {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    binaryKLDiv u v ≤ (u - v) ^ 2 / (v * (1 - v)) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu.1 hv.1)) hu.1.le
  have h2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hu.2) (sub_pos.mpr hv.2)))
    (sub_pos.mpr hu.2).le
  have halg : u * (u / v - 1) + (1 - u) * ((1 - u) / (1 - v) - 1) =
      (u - v) ^ 2 / (v * (1 - v)) := by
    field_simp [hv.1.ne', (sub_pos.mpr hv.2).ne']; ring
  rw [binaryKLDiv_def]; linarith

private lemma hasDerivAt_binaryKLDiv_left_interior {x p : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ binaryKLDiv y p)
      (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hlog1 : HasDerivAt (fun y ↦ Real.log (y / p)) (1 / x) x := by
    refine (((hasDerivAt_id' x).div_const p).log (div_pos hx.1 hp.1).ne').congr_deriv ?_
    field_simp [hx.1.ne', hp.1.ne']
  have hmul1 : HasDerivAt (fun y ↦ y * Real.log (y / p)) (Real.log (x / p) + 1) x := by
    refine ((hasDerivAt_id' x).mul hlog1).congr_deriv ?_; field_simp [hx.1.ne']
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hlog2 : HasDerivAt (fun y ↦ Real.log ((1 - y) / (1 - p))) (-1 / (1 - x)) x := by
    refine ((hsub.div_const (1 - p)).log
      (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hp.2)).ne').congr_deriv ?_
    field_simp [h1x, h1p]
  have hmul2 : HasDerivAt (fun y ↦ (1 - y) * Real.log ((1 - y) / (1 - p)))
      (-Real.log ((1 - x) / (1 - p)) - 1) x := by
    refine (hsub.mul hlog2).congr_deriv ?_; field_simp [h1x]; ring
  refine ((hmul1.add hmul2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
    (by ring)
  exact (binaryKLDiv_def y p).symm

/-- **Weighted quadratic lower bound on `binaryKLDiv`**: for `0 < p ≤ q < 1` and `0 < η`
satisfying `η * (1 - p) ≤ 1 - q`,
`η * (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKLDiv q p`. -/
theorem mul_sq_div_two_mul_le_binaryKLDiv {p q η : ℝ}
    (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) (hη0 : 0 < η) (hη : η * (1 - p) ≤ 1 - q) :
    η * (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKLDiv q p := by
  have hp1 : p < 1 := hpq.trans_lt hq1
  have hq0 : 0 < q := hp0.trans_le hpq
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  let C : ℝ := η / (q * (1 - q))
  let f : ℝ → ℝ := fun y ↦ binaryKLDiv y p - C * (y - p) ^ 2 / 2
  let f' : ℝ → ℝ := fun y ↦ Real.log (y / p) - Real.log ((1 - y) / (1 - p)) - C * (y - p)
  let f'' : ℝ → ℝ := fun y ↦ 1 / (y * (1 - y)) - C
  have hf'_cont : ContinuousOn f' (Set.Icc p q) := fun y hy ↦ by
    have h1 : ContinuousAt (fun z ↦ Real.log (z / p)) y :=
      (continuousAt_id.div_const p).log (div_pos (hp0.trans_le hy.1) hp0).ne'
    have h2 : ContinuousAt (fun z ↦ Real.log ((1 - z) / (1 - p))) y :=
      ((continuousAt_const.sub continuousAt_id).div_const (1 - p)).log
        (div_pos (sub_pos.mpr (hy.2.trans_lt hq1)) h1p_pos).ne'
    exact ((h1.sub h2).sub (continuousAt_const.mul
      (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hf'_deriv : ∀ y ∈ interior (Set.Icc p q),
      HasDerivWithinAt f' (f'' y) (interior (Set.Icc p q)) y := fun y hy ↦ by
    rw [interior_Icc] at hy
    have hy0 : 0 < y := hp0.trans hy.1
    have h1y_pos : 0 < 1 - y := sub_pos.mpr (hy.2.trans hq1)
    have hd1 : HasDerivAt (fun z ↦ Real.log (z / p)) (1 / y) y := by
      refine (((hasDerivAt_id' y).div_const p).log (div_pos hy0 hp0).ne').congr_deriv ?_
      field_simp [hy0.ne', hp0.ne']
    have hd2 : HasDerivAt (fun z ↦ Real.log ((1 - z) / (1 - p))) (-1 / (1 - y)) y := by
      refine ((((hasDerivAt_id' y).const_sub 1).div_const (1 - p)).log
        (div_pos h1y_pos h1p_pos).ne').congr_deriv ?_
      field_simp [h1y_pos.ne', h1p_pos.ne']
    have hd3 : HasDerivAt (fun z ↦ C * (z - p)) C y := by
      simpa using ((hasDerivAt_id' y).sub_const p).const_mul C
    refine ((hd1.sub hd2).sub hd3).hasDerivWithinAt.congr_deriv ?_
    dsimp only [f'']; field_simp [hy0.ne', h1y_pos.ne']; ring
  have hf''_nn : ∀ y ∈ interior (Set.Icc p q), 0 ≤ f'' y := fun y hy ↦ by
    rw [interior_Icc] at hy
    have h1y_pos : 0 < 1 - y := sub_pos.mpr (hy.2.trans hq1)
    have h1y_le : 1 - y ≤ (1 - q) / η := by rw [le_div_iff₀ hη0]; nlinarith [hy.1]
    have hprod_le : y * (1 - y) ≤ q * (1 - q) / η := by
      simpa [mul_div_assoc] using mul_le_mul hy.2.le h1y_le h1y_pos.le hq0.le
    have hinv : η / (q * (1 - q)) ≤ 1 / (y * (1 - y)) := by
      simpa [one_div_div] using one_div_le_one_div_of_le (mul_pos (hp0.trans hy.1) h1y_pos) hprod_le
    dsimp only [f'', C]; linarith
  have hf'_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) hf'_cont hf'_deriv hf''_nn
  have hf'_p : f' p = 0 := by simp [f', div_self hp0.ne', div_self h1p_pos.ne']
  have hf_cont : ContinuousOn f (Set.Icc p q) :=
    (continuousOn_binaryKLDiv_prod.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ ⟨trivial, hp_mem⟩).sub
      (((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const
        2).continuousOn)
  have hf_deriv : ∀ y ∈ interior (Set.Icc p q),
      HasDerivWithinAt f (f' y) (interior (Set.Icc p q)) y := fun y hy ↦ by
    rw [interior_Icc] at hy
    have hd_kl := hasDerivAt_binaryKLDiv_left_interior ⟨hp0.trans hy.1, hy.2.trans hq1⟩ hp_mem
    have hd_sq : HasDerivAt (fun z ↦ C * (z - p) ^ 2 / 2) (C * (y - p)) y := by
      refine (((((hasDerivAt_id' y).sub_const p).pow 2).const_mul C).div_const 2).congr_deriv ?_
      ring
    exact (hd_kl.sub hd_sq).hasDerivWithinAt
  have hf'_nn : ∀ y ∈ interior (Set.Icc p q), 0 ≤ f' y := fun y hy ↦ by
    rw [interior_Icc] at hy; linarith [hf'_mono ⟨le_rfl, hpq⟩ ⟨hy.1.le, hy.2.le⟩ hy.1.le]
  have hfq := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q) hf_cont hf_deriv hf'_nn)
    ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  dsimp only [f, C] at hfq
  rw [binaryKLDiv_self, sub_self, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero] at hfq
  have halg : η / (q * (1 - q)) * (q - p) ^ 2 / 2 = η * (q - p) ^ 2 / (2 * q * (1 - q)) := by
    field_simp [hq0.ne', h1q_pos.ne']
  linarith

end InformationTheory

/-! ### Explicit Zhang–Zhou constants and Robbins binomial PMF lower bound -/

namespace ProbabilityTheory

/-- Explicit positive prefactor `c_β = exp (-66 * (β / (β - 1)) ^ 2)` in the Zhang–Zhou
non-asymptotic binomial lower tail inequality for `1 < β`. -/
@[expose] noncomputable def zhangZhouLowerFactor (β : ℝ) : ℝ :=
  Real.exp (-66 * (β / (β - 1)) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.zhangZhouLowerFactor`. -/
theorem zhangZhouLowerFactor_def (β : ℝ) :
    zhangZhouLowerFactor β = Real.exp (-66 * (β / (β - 1)) ^ 2) := rfl

/-- Positivity of `ProbabilityTheory.zhangZhouLowerFactor β`. -/
theorem zhangZhouLowerFactor_pos (β : ℝ) : 0 < zhangZhouLowerFactor β := Real.exp_pos _

/-- Upper bound `zhangZhouLowerFactor β < 1` for `1 < β`. -/
theorem zhangZhouLowerFactor_lt_one {β : ℝ} (hβ : 1 < β) : zhangZhouLowerFactor β < 1 := by
  rw [zhangZhouLowerFactor_def, Real.exp_lt_one_iff]
  nlinarith [sq_pos_of_pos (div_pos (by linarith) (sub_pos.mpr hβ))]

/-- Explicit positive rate factor `C_β = 10 * (β / (β - 1))` in the Zhang–Zhou non-asymptotic
binomial lower tail inequality for `1 < β`. -/
@[expose] noncomputable def zhangZhouRateFactor (β : ℝ) : ℝ :=
  10 * (β / (β - 1))

/-- Definitional unfolding of `ProbabilityTheory.zhangZhouRateFactor`. -/
theorem zhangZhouRateFactor_def (β : ℝ) :
    zhangZhouRateFactor β = 10 * (β / (β - 1)) := rfl

/-- Positivity of `ProbabilityTheory.zhangZhouRateFactor β` for `1 < β`. -/
theorem zhangZhouRateFactor_pos {β : ℝ} (hβ : 1 < β) : 0 < zhangZhouRateFactor β := by
  rw [zhangZhouRateFactor_def]
  exact mul_pos (by norm_num) (div_pos (by linarith) (sub_pos.mpr hβ))

private lemma one_lt_beta_div {β : ℝ} (hβ : 1 < β) : 1 < β / (β - 1) := by
  rw [one_lt_div (sub_pos.mpr hβ)]; linarith

private lemma qHat_mem_Ioo {n k₀ : ℕ} (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ + 1 ≤ n) :
    (k₀ : ℝ) / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Nat.cast_pos.mpr hk₀1) hn_pos,
    (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k₀ < n))⟩

private lemma robbins_choose_mul_pow_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
      (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) := by
  have hn1 : 1 ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr hnk1
  have hsub_eq : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
  have hk_fac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnk_fac_pos : (0 : ℝ) < (n - k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hchoose_eq : (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hnat : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    rw [eq_div_iff (mul_pos hk_fac_pos hnk_fac_pos).ne']; linarith
  let An : ℝ := Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n
  let Ak : ℝ := Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k
  let Ank : ℝ := Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)
  have hfac_div : An * Real.exp (1 / (12 * (n : ℝ) + 1)) /
      (Ak * Real.exp (1 / (12 * (k : ℝ))) * (Ank * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) <
      (n.choose k : ℝ) := by
    rw [hchoose_eq, div_lt_div_iff₀ (by positivity) (mul_pos hk_fac_pos hnk_fac_pos)]
    exact mul_lt_mul'' (Real.stirling_robbins_lt_factorial hn1)
      (mul_lt_mul'' (Real.factorial_lt_stirling_robbins hk1)
        (Real.factorial_lt_stirling_robbins hnk1) hk_fac_pos.le hnk_fac_pos.le)
      (by positivity) (by positivity)
  have hexp_rem : Real.exp (-1 / 6) ≤
      Real.exp (1 / (12 * (n : ℝ) + 1)) /
        (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) := by
    rw [← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
    have h2 : 1 / (12 * (k : ℝ)) ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith [(by exact_mod_cast hk1 : (1 : ℝ) ≤ k)]
    have h3 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 12 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith [(by exact_mod_cast hnk1 : (1 : ℝ) ≤ (n - k : ℕ))]
    linarith [(by positivity : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1))]
  have hpow_cancel :
      ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
        (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) = 1 := by
    have hadd : k + (n - k) = n := Nat.add_sub_cancel' (by omega)
    have hpow_n : ((n : ℝ) / Real.exp 1) ^ n =
        ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
      conv_lhs => rhs; rw [← hadd]
      rw [pow_add]
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hcancel1 : ((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / (n : ℝ)) ^ k =
        ((k : ℝ) / Real.exp 1) ^ k := by rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
    have hcancel2 : ((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k) =
        (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) := by
      rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
    rw [hpow_n, div_mul_eq_mul_div,
      show ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) *
          (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) =
        (((n : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / (n : ℝ)) ^ k) *
          (((n : ℝ) / Real.exp 1) ^ (n - k) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) by ring,
      hcancel1, hcancel2, div_self (by positivity)]
  have hsqrt_eq :
      Real.sqrt (2 * Real.pi * n) /
        (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ))) =
      1 / Real.sqrt (2 * Real.pi * ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  have hchoose_ge : An / (Ak * Ank) * Real.exp (-1 / 6) ≤ (n.choose k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_rem (by positivity : 0 ≤ An / (Ak * Ank))
    exact (h1.trans_eq (by ring)).trans hfac_div.le
  have hstep := mul_le_mul_of_nonneg_right hchoose_ge (by positivity :
    0 ≤ ((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))
  have hfinal_eq :
      An / (Ak * Ank) * Real.exp (-1 / 6) *
        (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k)) =
      Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) := by
    dsimp only [An, Ak, Ank]
    calc
      _ = (Real.sqrt (2 * Real.pi * n) /
              (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)))) *
            Real.exp (-1 / 6) *
            (((n : ℝ) / Real.exp 1) ^ n /
              (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) *
              (((k : ℝ) / (n : ℝ)) ^ k * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (n - k))) := by ring
      _ = _ := by rw [hsqrt_eq, hpow_cancel]; ring
  rw [hsub_eq, mul_assoc]
  simpa only [mul_assoc] using hfinal_eq.symm.le.trans hstep

/-! ### Internal KL-tilting and case-split lemmas for Zhang–Zhou -/

private lemma binaryKLDiv_sub_binaryKLDiv_eq {p q₀ qHat : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hqHat : qHat ∈ Set.Ioo (0 : ℝ) 1) :
    InformationTheory.binaryKLDiv qHat p - InformationTheory.binaryKLDiv q₀ p =
      InformationTheory.binaryKLDiv qHat q₀ +
        (qHat - q₀) * (Real.log (q₀ / p) + Real.log ((1 - p) / (1 - q₀))) := by
  simp only [InformationTheory.binaryKLDiv_def]
  rw [Real.log_div hqHat.1.ne' hp.1.ne',
    Real.log_div (sub_pos.mpr hqHat.2).ne' (sub_pos.mpr hp.2).ne',
    Real.log_div hq₀.1.ne' hp.1.ne', Real.log_div (sub_pos.mpr hq₀.2).ne' (sub_pos.mpr hp.2).ne',
    Real.log_div hqHat.1.ne' hq₀.1.ne',
    Real.log_div (sub_pos.mpr hqHat.2).ne' (sub_pos.mpr hq₀.2).ne',
    Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq₀.2).ne']
  ring

private lemma binomial_pmf_eq_tilted {n k : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
      ((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)) *
        Real.exp (-((k : ℝ) * Real.log (q / p) +
          ((n - k : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)))) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hpow1 : Real.exp (-((k : ℝ) * Real.log (q / p))) = (p / q) ^ k := by
    rw [show -((k : ℝ) * Real.log (q / p)) = (k : ℕ) * (-Real.log (q / p)) by ring,
      ← Real.log_inv, inv_div, Real.exp_nat_mul, Real.exp_log (div_pos hp0 hq0)]
  have hpow2 : Real.exp (-(((n - k : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)))) =
      ((1 - p) / (1 - q)) ^ (n - k) := by
    rw [show -(((n - k : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p))) =
        ((n - k : ℕ) : ℕ) * (-Real.log ((1 - q) / (1 - p))) by ring,
      ← Real.log_inv, inv_div, Real.exp_nat_mul, Real.exp_log (div_pos h1p_pos h1q_pos)]
  rw [neg_add, Real.exp_add, hpow1, hpow2, div_pow, div_pow]
  field_simp [pow_ne_zero k hq0.ne', pow_ne_zero (n - k) h1q_pos.ne']

private lemma zhangZhou_boundary_case {n : ℕ} {p : unitInterval} {β q₀ : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hβ : 1 < β)
    (hq₀_le : q₀ < 1) (h1q₀_ge : (1 - (p : ℝ)) / (β / (β - 1)) ≤ 1 - q₀)
    (hk_top : (n : ℝ) - 1 < (n : ℝ) * q₀) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
      Bin(n, p).real {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
  let B : ℝ := β / (β - 1)
  have hB1 : 1 < B := one_lt_beta_div hβ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnq : (n : ℝ) * (1 - q₀) < 1 := by linarith
  have hn1p : (n : ℝ) * (1 - (p : ℝ)) < B := by
    have hmul := mul_le_mul_of_nonneg_left h1q₀_ge hn_pos.le
    rw [show (n : ℝ) * ((1 - (p : ℝ)) / B) = (n : ℝ) * (1 - (p : ℝ)) / B by ring,
      div_le_iff₀ (by positivity)] at hmul
    nlinarith
  have hsub_n : ({n} : Set ℕ) ⊆ {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
    intro k hk; rw [Set.mem_singleton_iff.mp hk]; simp only [Set.mem_ofPred_eq]
    linarith [mul_lt_mul_of_pos_left hq₀_le hn_pos]
  have htail_ge : (p : ℝ) ^ n ≤ Bin(n, p).real {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} :=
    (binomial_real_self n p).symm ▸ measureReal_mono hsub_n
  have hpow_eq : (p : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log (1 / (p : ℝ)))) := by
    rw [show -((n : ℝ) * Real.log (1 / (p : ℝ))) = (n : ℕ) * (-Real.log (1 / (p : ℝ))) by ring,
      ← Real.log_inv, one_div, inv_inv, Real.exp_nat_mul, Real.exp_log hp0]
  have hq₀_pos : 0 < q₀ := by
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact pos_of_mul_pos_right (by linarith : (0 : ℝ) < (n : ℝ) * q₀) hn_pos.le
  have hkl_nn := InformationTheory.binaryKLDiv_nonneg ⟨hq₀_pos.le, hq₀_le.le⟩ ⟨hp0, hp1⟩
  refine le_trans ?_ htail_ge
  rw [hpow_eq, zhangZhouLowerFactor_def, zhangZhouRateFactor_def, ← Real.exp_add, Real.exp_le_exp]
  rcases le_or_gt (1 / 2 : ℝ) (p : ℝ) with hp_half | hp_half
  · have hlog_le : Real.log (1 / (p : ℝ)) ≤ 2 * (1 - (p : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hp0)
      have h2 : (1 - (p : ℝ)) / (p : ℝ) ≤ 2 * (1 - (p : ℝ)) := by
        rw [div_le_iff₀ hp0]; nlinarith [sub_nonneg.mpr hp1.le]
      linarith [show 1 / (p : ℝ) - 1 = (1 - (p : ℝ)) / (p : ℝ) by field_simp [hp0.ne']]
    have hnlog := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
    have hB_sq : 2 * B ≤ 66 * B ^ 2 := by nlinarith [hB1]
    have hrate_nn : 0 ≤ 10 * B * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by positivity
    linarith
  · have hn_lt : (n : ℝ) < 2 * B := by nlinarith
    have hq₀_half : (1 / 2 : ℝ) < q₀ := by
      have hinv : 1 / (n : ℝ) ≤ 1 / 2 :=
        (one_div_le_one_div hn_pos (by norm_num)).mpr (by exact_mod_cast hn)
      have hdiv : 1 - 1 / (n : ℝ) < q₀ := by
        rw [← mul_lt_mul_iff_left₀ hn_pos, sub_mul, one_mul, one_div_mul_cancel hn_pos.ne']
        linarith
      linarith
    have hentropy_ge : -Real.log 2 ≤ q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀) := by
      have hkl_half_nn := InformationTheory.binaryKLDiv_nonneg (q := 1 / 2)
        ⟨hq₀_pos.le, hq₀_le.le⟩ ⟨by norm_num, by norm_num⟩
      have hid : InformationTheory.binaryKLDiv q₀ (1 / 2 : ℝ) =
          Real.log 2 + q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀) := by
        rw [InformationTheory.binaryKLDiv_def, show q₀ / (1 / 2 : ℝ) = 2 * q₀ by ring,
          show (1 - q₀) / (1 - (1 / 2 : ℝ)) = 2 * (1 - q₀) by ring,
          Real.log_mul two_ne_zero hq₀_pos.ne', Real.log_mul two_ne_zero (sub_pos.mpr hq₀_le).ne']
        ring
      linarith
    have hlog1p_pos : 0 < Real.log (1 / (p : ℝ)) := Real.log_pos ((one_lt_div hp0).mpr hp1)
    have hlog1mp_np : Real.log (1 - (p : ℝ)) ≤ 0 :=
      Real.log_nonpos (sub_pos.mpr hp1).le (by linarith [hp0.le])
    have hkl_ge : (1 / 2 : ℝ) * Real.log (1 / (p : ℝ)) - Real.log 2 ≤
        InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
      have hid : InformationTheory.binaryKLDiv q₀ (p : ℝ) =
          q₀ * Real.log (1 / (p : ℝ)) + (q₀ * Real.log q₀ + (1 - q₀) * Real.log (1 - q₀)) -
            (1 - q₀) * Real.log (1 - (p : ℝ)) := by
        rw [InformationTheory.binaryKLDiv_def, Real.log_div hq₀_pos.ne' hp0.ne',
          Real.log_div (sub_pos.mpr hq₀_le).ne' (sub_pos.mpr hp1).ne',
          Real.log_div one_ne_zero hp0.ne', Real.log_one, zero_sub]
        ring
      have hq_mul := mul_le_mul_of_nonneg_right hq₀_half.le hlog1p_pos.le
      have hlast : 0 ≤ -(1 - q₀) * Real.log (1 - (p : ℝ)) := by
        rw [neg_mul, ← mul_neg]
        exact mul_nonneg (sub_pos.mpr hq₀_le).le (neg_nonneg.mpr hlog1mp_np)
      linarith
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hnlog_le : (n : ℝ) * Real.log (1 / (p : ℝ)) ≤
        4 * B + 2 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hkl_ge hn_pos.le
      have hnlog2 : 2 * (n : ℝ) * Real.log 2 ≤ 4 * B := by
        have h1 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) * 1 := by gcongr
        linarith
      linarith
    have hB_sq : 4 * B ≤ 66 * B ^ 2 := by nlinarith [hB1]
    have hrate_le : 2 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) ≤
        10 * B * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
      have h2B : (2 : ℝ) ≤ 10 * B := by linarith
      nlinarith [mul_nonneg hn_pos.le hkl_nn]
    linarith

private lemma n_mul_binaryKLDiv_qHat_le {n k₀ : ℕ} {p β q₀ : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hβ : 1 < β)
    (hpq₀ : p ≤ q₀) (hq₀1 : q₀ < 1) (hεn : 1 / (n : ℝ) ≤ q₀)
    (h1q₀_ge : (1 - p) / (β / (β - 1)) ≤ 1 - q₀)
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ + 1 ≤ n)
    (hq₀_le_qHat : q₀ ≤ (k₀ : ℝ) / (n : ℝ))
    (hqHat_lt : (k₀ : ℝ) / (n : ℝ) < q₀ + 1 / (n : ℝ)) :
    (n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) p ≤
      3 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ p + (β / (β - 1) + 3) := by
  let B : ℝ := β / (β - 1)
  have hB1 : 1 < B := one_lt_beta_div hβ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hqHat_mem := qHat_mem_Ioo hk₀1 hk₀n
  have hqHat_le_sub : (k₀ : ℝ) / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have hk_le : (k₀ : ℝ) ≤ (n : ℝ) - 1 := by linarith [(by exact_mod_cast hk₀n : (k₀ : ℝ) + 1 ≤ n)]
    rw [div_le_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
  have hq₀_pos : 0 < q₀ := hp0.trans_le hpq₀
  have hq₀_prod_ge : 1 / (2 * (n : ℝ)) ≤ q₀ * (1 - q₀) := by
    have hdiff : q₀ * (1 - q₀) - (1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) =
        (q₀ - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ) - q₀) := by ring
    have hprod_nn : 0 ≤ (q₀ - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ) - q₀) :=
      mul_nonneg (sub_nonneg.mpr hεn) (by linarith)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      linarith [(one_div_le_one_div hn_pos (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast hn)]
    have hhalf_mul := mul_le_mul_of_nonneg_left hhalf (one_div_pos.mpr hn_pos).le
    linarith [show (1 / (n : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * (n : ℝ)) by ring]
  have hkl_qHat_q₀ : (n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) q₀ ≤ 2 := by
    have hle := InformationTheory.binaryKLDiv_le_sq_div_of_mem_Ioo hqHat_mem ⟨hq₀_pos, hq₀1⟩
    have hsq : ((k₀ : ℝ) / (n : ℝ) - q₀) ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by
      have h0 : 0 ≤ (k₀ : ℝ) / (n : ℝ) - q₀ := sub_nonneg.mpr hq₀_le_qHat
      have h1 : (k₀ : ℝ) / (n : ℝ) - q₀ ≤ 1 / (n : ℝ) := by linarith
      nlinarith
    have hdiv : (n : ℝ) * (((k₀ : ℝ) / (n : ℝ) - q₀) ^ 2 / (q₀ * (1 - q₀))) ≤
        (n : ℝ) * ((1 / (n : ℝ)) ^ 2 / (1 / (2 * (n : ℝ)))) := by gcongr
    have hid : (n : ℝ) * ((1 / (n : ℝ)) ^ 2 / (1 / (2 * (n : ℝ)))) = 2 := by
      field_simp [hn_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hle hn_pos.le]
  have hsplit := binaryKLDiv_sub_binaryKLDiv_eq ⟨hp0, hp1⟩ ⟨hq₀_pos, hq₀1⟩ hqHat_mem
  have hlog_qp_nn : 0 ≤ Real.log (q₀ / p) := Real.log_nonneg ((one_le_div hp0).mpr hpq₀)
  have hlog_1pq_nn : 0 ≤ Real.log ((1 - p) / (1 - q₀)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hq₀1)).mpr (by linarith))
  have hcross_le :
      (n : ℝ) * (((k₀ : ℝ) / (n : ℝ) - q₀) *
          (Real.log (q₀ / p) + Real.log ((1 - p) / (1 - q₀)))) ≤
        Real.log (q₀ / p) + Real.log ((1 - p) / (1 - q₀)) := by
    have hdiff_lt : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ) - q₀) ≤ 1 := by
      calc
        (n : ℝ) * ((k₀ : ℝ) / (n : ℝ) - q₀) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (add_nonneg hlog_qp_nn hlog_1pq_nn) hdiff_lt
  have hlog_1pq_le : Real.log ((1 - p) / (1 - q₀)) ≤ B - 1 := by
    have hdiv_le : (1 - p) / (1 - q₀) ≤ B := by
      rw [div_le_iff₀ (sub_pos.mpr hq₀1)]
      have hmul := mul_le_mul_of_nonneg_left h1q₀_ge (by positivity : 0 ≤ B)
      rw [mul_div_cancel₀ _ (by positivity : B ≠ 0)] at hmul
      linarith [hmul]
    exact (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1)
      (sub_pos.mpr hq₀1))).trans (by linarith)
  have hlog_qp_le :
      Real.log (q₀ / p) ≤ 2 + 2 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ p := by
    have hkl_nn := InformationTheory.binaryKLDiv_nonneg ⟨hq₀_pos.le, hq₀1.le⟩ ⟨hp0, hp1⟩
    rcases lt_or_ge (q₀ / p) (Real.exp 2) with hlt | hge
    · have : Real.log (q₀ / p) < 2 := by rwa [Real.log_lt_iff_lt_exp (div_pos hq₀_pos hp0)]
      nlinarith [mul_nonneg hn_pos.le hkl_nn]
    · have h2le : 2 ≤ Real.log (q₀ / p) := by rwa [Real.le_log_iff_exp_le (div_pos hq₀_pos hp0)]
      have hkl_poiss := PaperLib.InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub
        hq₀_pos.le hq₀1.le hp0 hp1
      have hhalf_log : (1 / 2 : ℝ) * q₀ * Real.log (q₀ / p) ≤
          InformationTheory.binaryKLDiv q₀ p := by
        have h1 := mul_le_mul_of_nonneg_left
          (by linarith : (1 / 2 : ℝ) * Real.log (q₀ / p) ≤ Real.log (q₀ / p) - 1) hq₀_pos.le
        linarith
      have h1nq : 1 ≤ (n : ℝ) * q₀ := by
        calc
          1 = (n : ℝ) * (1 / (n : ℝ)) := (mul_one_div_cancel hn_pos.ne').symm
          _ ≤ (n : ℝ) * q₀ := mul_le_mul_of_nonneg_left hεn hn_pos.le
      have hmul1 : (1 / 2 : ℝ) * ((n : ℝ) * q₀) * Real.log (q₀ / p) ≤
          (n : ℝ) * InformationTheory.binaryKLDiv q₀ p := by
        linarith [mul_le_mul_of_nonneg_left hhalf_log hn_pos.le]
      have hmul2 := mul_le_mul_of_nonneg_right h1nq hlog_qp_nn
      nlinarith
  linarith [congrArg (fun t ↦ (n : ℝ) * t) hsplit]

private lemma zhangZhou_small_rem_case {n k₀ : ℕ} {p : unitInterval} {β q₀ : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hβ : 1 < β)
    (hpq₀ : (p : ℝ) ≤ q₀) (hq₀1 : q₀ < 1) (hεn : 1 / (n : ℝ) ≤ q₀)
    (h1q₀_ge : (1 - (p : ℝ)) / (β / (β - 1)) ≤ 1 - q₀)
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ + 1 ≤ n) (hrem : n - k₀ ≤ 4)
    (hq₀_le_qHat : q₀ ≤ (k₀ : ℝ) / (n : ℝ))
    (hqHat_lt : (k₀ : ℝ) / (n : ℝ) < q₀ + 1 / (n : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
      Bin(n, p).real {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
  let B : ℝ := β / (β - 1)
  have hB1 : 1 < B := one_lt_beta_div hβ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hqHat_mem := qHat_mem_Ioo hk₀1 hk₀n
  have hsub_k₀ : ({k₀} : Set ℕ) ⊆ {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
    intro k hk; rw [Set.mem_singleton_iff.mp hk]; simp only [Set.mem_ofPred_eq]
    linarith [(le_div_iff₀ hn_pos).mp hq₀_le_qHat]
  have hvar_le : (k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ) ≤ 4 := by
    have hk_le : (k₀ : ℝ) ≤ n := by exact_mod_cast (by omega : k₀ ≤ n)
    have hrem_le : ((n - k₀ : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hrem
    rw [div_le_iff₀ hn_pos]; nlinarith
  have hsqrt_le : Real.sqrt (2 * Real.pi * ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ))) ≤
      Real.exp 2 := by
    have hvar_nn : 0 ≤ (k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ) := by positivity
    have h8pi : 2 * Real.pi * ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ)) ≤ 32 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hsqrt32 : Real.sqrt (2 * Real.pi * ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ))) ≤ 6 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hexp1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have h6_exp : (6 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  have hpmf_qHat : Real.exp (-13 / 6) ≤
      (n.choose k₀ : ℝ) * ((k₀ : ℝ) / (n : ℝ)) ^ k₀ * (1 - (k₀ : ℝ) / (n : ℝ)) ^ (n - k₀) := by
    have hden_pos : 0 < Real.sqrt (2 * Real.pi * ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ))) := by
      have hk_p : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀1
      have hnk_p : (0 : ℝ) < (n - k₀ : ℕ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hdiv_ge := div_le_div_of_nonneg_left (Real.exp_pos (-1 / 6)).le hden_pos hsqrt_le
    rw [← Real.exp_sub, show (-1 / 6 : ℝ) - 2 = -13 / 6 by norm_num] at hdiv_ge
    exact hdiv_ge.trans (robbins_choose_mul_pow_ge hk₀1 hk₀n)
  have hexp_kl :
      Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ))) =
        Real.exp (-((k₀ : ℝ) * Real.log (((k₀ : ℝ) / (n : ℝ)) / (p : ℝ)) +
          ((n - k₀ : ℕ) : ℝ) * Real.log ((1 - (k₀ : ℝ) / (n : ℝ)) / (1 - (p : ℝ))))) := by
    congr 1
    rw [InformationTheory.binaryKLDiv_def, mul_add, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ (k₀ : ℝ) hn_pos.ne']
    have h1nq : (n : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)) = ((n - k₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
    rw [h1nq]
  have hkl_bound := n_mul_binaryKLDiv_qHat_le hn hp0 hp1 hβ hpq₀ hq₀1 hεn h1q₀_ge
    hk₀1 hk₀n hq₀_le_qHat hqHat_lt
  have hkl_nn := InformationTheory.binaryKLDiv_nonneg
    ⟨(hp0.trans_le hpq₀).le, hq₀1.le⟩ ⟨hp0, hp1⟩
  have hfinal_le :
      zhangZhouLowerFactor β *
          Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
            InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
        Bin(n, p).real {k₀} := by
    rw [binomial_real_singleton, binomial_pmf_eq_tilted hp0 hp1 hqHat_mem.1 hqHat_mem.2, ← hexp_kl]
    have h1 := mul_le_mul_of_nonneg_right hpmf_qHat
      (Real.exp_pos (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ)))).le
    refine le_trans ?_ h1
    rw [zhangZhouLowerFactor_def, zhangZhouRateFactor_def, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    have hB_sq : 13 / 6 + (B + 3) ≤ 66 * B ^ 2 := by nlinarith [hB1]
    have hrate : 3 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) ≤
        10 * B * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
      have h3B : (3 : ℝ) ≤ 10 * B := by linarith
      nlinarith [mul_nonneg hn_pos.le hkl_nn]
    linarith
  exact hfinal_le.trans (measureReal_mono hsub_k₀)

private lemma zhangZhou_large_rem_term_ge {n k₀ m j : ℕ} {p : unitInterval} {S x : ℝ}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ + 1 ≤ n) (hm_le : m ≤ n - k₀ - 2) (hjm : j < m)
    (hS_pos : 0 < S) (hS_sq : S ^ 2 = (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) * (1 - (k₀ : ℝ) / (n : ℝ)))
    (hx_eq : x = Real.log (((k₀ : ℝ) / (n : ℝ)) * (1 - (p : ℝ)) /
      ((p : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)))))
    (hx_nn : 0 ≤ x) (hj_lt_S : (j : ℝ) < S) :
    (Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi * S)) *
        Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) +
          S * x)) ≤
      Bin(n, p).real {k₀ + j} := by
  let qHat : ℝ := (k₀ : ℝ) / (n : ℝ)
  let k : ℕ := k₀ + j
  let qTilde : ℝ := (k : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k := by omega
  have hkn : k + 1 ≤ n := by omega
  have hqHat_mem := qHat_mem_Ioo hk₀1 hk₀n
  have hqTilde_mem := qHat_mem_Ioo hk1 hkn
  have h1qHat_eq : 1 - qHat = ((n - k₀ : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [qHat]; rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
  have h1qTilde_eq : 1 - qTilde = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [qTilde]; rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
  have hvar_bound : (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 2 * S ^ 2 := by
    have hS2_eq : S ^ 2 = (k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ) := by
      rw [hS_sq]; change (n : ℝ) * qHat * (1 - qHat) = _
      rw [h1qHat_eq]; dsimp only [qHat]; field_simp [hn_pos.ne']
    rw [hS2_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [k, add_zero]
      linarith [(by positivity : 0 ≤ (k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ) / (n : ℝ))]
    · have hS_gt1 : 1 < S := (by exact_mod_cast hj_pos : (1 : ℝ) ≤ j).trans_lt hj_lt_S
      have hj_lt_k₀ : (j : ℝ) < k₀ := by
        have h1 : (j : ℝ) < S ^ 2 := hj_lt_S.trans (by nlinarith)
        rw [hS_sq] at h1
        have h2 := mul_le_of_le_one_right (mul_pos hn_pos hqHat_mem.1).le
          (sub_le_self 1 hqHat_mem.1.le)
        linarith [mul_div_cancel₀ (k₀ : ℝ) hn_pos.ne']
      have hk_lt_2k₀ : (k : ℝ) ≤ 2 * (k₀ : ℝ) := by dsimp only [k]; push_cast; linarith
      have hnk_le : ((n - k : ℕ) : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - k ≤ n - k₀)
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul hk_lt_2k₀ hnk_le (by positivity) (by positivity)
      linarith [div_mul_cancel₀ ((k₀ : ℝ) * ((n - k₀ : ℕ) : ℝ)) hn_pos.ne']
  have hsqrt_bound :
      Real.sqrt (2 * Real.pi * ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
        2 * Real.sqrt Real.pi * S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; nlinarith [Real.pi_pos]
  have hpmf_qTilde : Real.exp (-1 / 6) / (2 * Real.sqrt Real.pi * S) ≤
      (n.choose k : ℝ) * qTilde ^ k * (1 - qTilde) ^ (n - k) := by
    have hk_p : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hnk_p : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hsqrt_bound).trans
      (robbins_choose_mul_pow_ge hk1 hkn)
  have hkl_tilde_hat : (n : ℝ) * InformationTheory.binaryKLDiv qTilde qHat ≤ 1 := by
    have hle := InformationTheory.binaryKLDiv_le_sq_div_of_mem_Ioo hqTilde_mem hqHat_mem
    have hdiff_eq : qTilde - qHat = (j : ℝ) / (n : ℝ) := by
      dsimp only [qTilde, qHat, k]; push_cast; ring
    rw [hdiff_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
    have halg :
        (n : ℝ) * (((j : ℝ) / (n : ℝ)) ^ 2 / (qHat * (1 - qHat))) = (j : ℝ) ^ 2 / S ^ 2 := by
      rw [hS_sq]
      change (n : ℝ) * (((j : ℝ) / (n : ℝ)) ^ 2 / (qHat * (1 - qHat))) =
        (j : ℝ) ^ 2 / ((n : ℝ) * qHat * (1 - qHat))
      field_simp [hn_pos.ne', hqHat_mem.1.ne', (sub_pos.mpr hqHat_mem.2).ne']
    rw [halg] at hmul
    exact hmul.trans ((div_le_one (sq_pos_of_pos hS_pos)).mpr (by nlinarith))
  have hexp_kl1 :
      Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv qTilde qHat)) =
        Real.exp (-((k : ℝ) * Real.log (qTilde / qHat) +
          ((n - k : ℕ) : ℝ) * Real.log ((1 - qTilde) / (1 - qHat)))) := by
    congr 1
    rw [InformationTheory.binaryKLDiv_def, mul_add, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ (k : ℝ) hn_pos.ne', h1qTilde_eq, mul_div_cancel₀ _ hn_pos.ne']
  have hexp_kl2 :
      Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv qHat (p : ℝ) + (j : ℝ) * x)) =
        Real.exp (-((k : ℝ) * Real.log (qHat / (p : ℝ)) +
          ((n - k : ℕ) : ℝ) * Real.log ((1 - qHat) / (1 - (p : ℝ))))) := by
    congr 1
    have hnq1 : (n : ℝ) * (1 - qHat) = ((n - k₀ : ℕ) : ℝ) := by
      rw [h1qHat_eq, mul_div_cancel₀ _ hn_pos.ne']
    rw [InformationTheory.binaryKLDiv_def, mul_add, ← mul_assoc, ← mul_assoc,
      mul_div_cancel₀ (k₀ : ℝ) hn_pos.ne', hnq1, hx_eq]
    rw [show ((k₀ : ℝ) / (n : ℝ)) = qHat from rfl,
      Real.log_div (mul_pos hqHat_mem.1 (sub_pos.mpr hp1)).ne'
        (mul_pos hp0 (sub_pos.mpr hqHat_mem.2)).ne',
      Real.log_mul hqHat_mem.1.ne' (sub_pos.mpr hp1).ne',
      Real.log_mul hp0.ne' (sub_pos.mpr hqHat_mem.2).ne',
      Real.log_div hqHat_mem.1.ne' hp0.ne',
      Real.log_div (sub_pos.mpr hqHat_mem.2).ne' (sub_pos.mpr hp1).ne']
    have hk_cast : (k : ℝ) = (k₀ : ℝ) + j := by dsimp only [k]; push_cast; rfl
    have hnk_cast : ((n - k : ℕ) : ℝ) = ((n - k₀ : ℕ) : ℝ) - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; dsimp only [k]; push_cast; ring
    rw [hk_cast, hnk_cast]; ring
  have hexp_ge1 : Real.exp (-1) ≤
      Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv qTilde qHat)) := by
    rw [Real.exp_le_exp]; linarith
  have hexp_ge2 :
      Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv qHat (p : ℝ) + S * x)) ≤
        Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv qHat (p : ℝ) + (j : ℝ) * x)) := by
    rw [Real.exp_le_exp]; nlinarith
  rw [binomial_real_singleton, binomial_pmf_eq_tilted hp0 hp1 hqHat_mem.1 hqHat_mem.2,
    binomial_pmf_eq_tilted hqHat_mem.1 hqHat_mem.2 hqTilde_mem.1 hqTilde_mem.2,
    ← hexp_kl1, ← hexp_kl2]
  have hpmf_nn : 0 ≤ (n.choose k : ℝ) * qTilde ^ k * (1 - qTilde) ^ (n - k) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hqTilde_mem.1.le _))
      (pow_nonneg (sub_pos.mpr hqTilde_mem.2).le _)
  have hleft := mul_le_mul hpmf_qTilde hexp_ge1 (Real.exp_pos _).le hpmf_nn
  have hcomb := mul_le_mul hleft hexp_ge2 (Real.exp_pos _).le
    (mul_nonneg hpmf_nn (Real.exp_pos _).le)
  have hcoeff_eq :
      (Real.exp (-1 / 6) / (2 * Real.sqrt Real.pi * S)) * Real.exp (-1) =
        Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi * S) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  exact hcoeff_eq ▸ hcomb

private lemma zhangZhou_Sx_bound {n k₀ : ℕ} {p : ℝ} {B qHat S x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_le : p ≤ qHat) (hqHat_lt1 : qHat < 1)
    (hqHat_eq : qHat = (k₀ : ℝ) / (n : ℝ)) (hk₀1 : 1 ≤ k₀) (hn1 : 1 ≤ n)
    (hB1 : 1 < B) (h1qHat_ge : (5 / (6 * B)) * (1 - p) ≤ 1 - qHat)
    (hS_pos : 0 < S) (hS_sq : S ^ 2 = (n : ℝ) * qHat * (1 - qHat))
    (hx_eq : x = Real.log (qHat * (1 - p) / (p * (1 - qHat)))) (hx_nn : 0 ≤ x) :
    (n : ℝ) * InformationTheory.binaryKLDiv qHat p + S * x ≤
      (2 + 6 / 5 * B) * ((n : ℝ) * InformationTheory.binaryKLDiv qHat p) + 49 * B := by
  let η : ℝ := 5 / (6 * B)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hqHat_pos : 0 < qHat := hp0.trans_le hp_le
  have hkl_hat_nn := InformationTheory.binaryKLDiv_nonneg ⟨hqHat_pos.le, hqHat_lt1.le⟩ ⟨hp0, hp1⟩
  have hx_decomp : x = Real.log (qHat / p) + Real.log ((1 - p) / (1 - qHat)) := by
    rw [hx_eq, Real.log_div (mul_pos hqHat_pos (sub_pos.mpr hp1)).ne'
        (mul_pos hp0 (sub_pos.mpr hqHat_lt1)).ne',
      Real.log_mul hqHat_pos.ne' (sub_pos.mpr hp1).ne',
      Real.log_mul hp0.ne' (sub_pos.mpr hqHat_lt1).ne',
      Real.log_div hqHat_pos.ne' hp0.ne',
      Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hqHat_lt1).ne']
    ring
  rcases le_or_gt (Real.exp 2 * p) qHat with hbig | hsmall
  · have h2le : 2 ≤ Real.log (qHat / p) := by
      rw [Real.le_log_iff_exp_le (div_pos hqHat_pos hp0)]; exact (le_div_iff₀ hp0).mpr hbig
    have hS_le_nq : S ≤ (n : ℝ) * qHat := by
      have h1 := mul_le_of_le_one_right (mul_pos hn_pos hqHat_pos).le (sub_le_self 1 hqHat_pos.le)
      have hnq1 : 1 ≤ (n : ℝ) * qHat := by
        rw [hqHat_eq, mul_div_cancel₀ (k₀ : ℝ) hn_pos.ne']; exact_mod_cast hk₀1
      exact (sq_le_sq₀ hS_pos.le (mul_pos hn_pos hqHat_pos).le).mp (by rw [hS_sq]; nlinarith)
    have hkl_poiss := PaperLib.InformationTheory.binaryKLDiv_ge_mul_log_div_add_sub
      hqHat_pos.le hqHat_lt1.le hp0 hp1
    have hnq_log_le : (n : ℝ) * qHat * Real.log (qHat / p) ≤
        2 * ((n : ℝ) * InformationTheory.binaryKLDiv qHat p) := by
      have hhalf : (1 / 2 : ℝ) * qHat * Real.log (qHat / p) ≤
          InformationTheory.binaryKLDiv qHat p := by
        have h2 := mul_le_mul_of_nonneg_left
          (by linarith : (1 / 2 : ℝ) * Real.log (qHat / p) ≤ Real.log (qHat / p) - 1) hqHat_pos.le
        linarith
      linarith [mul_le_mul_of_nonneg_left hhalf hn_pos.le]
    have hlog_eta : Real.log ((1 - p) / (1 - qHat)) ≤ Real.log (1 / η) := by
      refine Real.log_le_log (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hqHat_lt1)) ?_
      rw [div_le_div_iff₀ (sub_pos.mpr hqHat_lt1) hη0, one_mul, mul_comm]; exact h1qHat_ge
    have hlog_eta_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη0).mpr hη1)
    have hx_le : x ≤ (1 + Real.log (1 / η) / 2) * Real.log (qHat / p) := by nlinarith
    have hSx_le : S * x ≤
        (2 + Real.log (1 / η)) * ((n : ℝ) * InformationTheory.binaryKLDiv qHat p) := by
      have h1 := mul_le_mul hS_le_nq hx_le hx_nn (mul_pos hn_pos hqHat_pos).le
      have h3 := mul_le_mul_of_nonneg_left hnq_log_le (by positivity : 0 ≤ 1 + Real.log (1 / η) / 2)
      linarith [show (n : ℝ) * qHat * ((1 + Real.log (1 / η) / 2) * Real.log (qHat / p)) =
        (1 + Real.log (1 / η) / 2) * ((n : ℝ) * qHat * Real.log (qHat / p)) by ring]
    have hlog_eta_le : Real.log (1 / η) ≤ 6 / 5 * B - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hη0)
      have hinv : 1 / η = 6 / 5 * B := by dsimp only [η]; field_simp
      linarith
    have hmain := mul_le_mul_of_nonneg_right (by linarith : 3 + Real.log (1 / η) ≤ 2 + 6 / 5 * B)
      (mul_nonneg hn_pos.le hkl_hat_nn)
    linarith [show (0 : ℝ) ≤ 49 * B by positivity]
  · have hx_le_1 : x ≤ (qHat - p) / (p * (1 - qHat)) := by
      have h1 : Real.log (qHat / p) ≤ (qHat - p) / p := by
        simpa [show qHat / p - 1 = (qHat - p) / p by field_simp [hp0.ne']] using
          Real.log_le_sub_one_of_pos (div_pos hqHat_pos hp0)
      have h2 : Real.log ((1 - p) / (1 - qHat)) ≤ (qHat - p) / (1 - qHat) := by
        simpa [show (1 - p) / (1 - qHat) - 1 = (qHat - p) / (1 - qHat) by
          field_simp [(sub_pos.mpr hqHat_lt1).ne']; ring] using
          Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hqHat_lt1))
      have h3 : (qHat - p) / p + (qHat - p) / (1 - qHat) =
          (qHat - p) * (1 - qHat + p) / (p * (1 - qHat)) := by
        field_simp [hp0.ne', (sub_pos.mpr hqHat_lt1).ne']
      have h4 : (qHat - p) * (1 - qHat + p) ≤ qHat - p := by nlinarith [sub_nonneg.mpr hp_le]
      linarith [div_le_div_of_nonneg_right h4 (mul_pos hp0 (sub_pos.mpr hqHat_lt1)).le]
    have hx_le_2 : x ≤ Real.exp 2 * (qHat - p) / (qHat * (1 - qHat)) := by
      have hden : qHat * (1 - qHat) ≤ Real.exp 2 * p * (1 - qHat) :=
        mul_le_mul_of_nonneg_right hsmall.le (sub_pos.mpr hqHat_lt1).le
      have hden2 : (qHat * (1 - qHat)) / Real.exp 2 ≤ p * (1 - qHat) := by
        rw [div_le_iff₀ (Real.exp_pos 2)]; exact hden.trans_eq (by ring)
      refine hx_le_1.trans ?_
      rw [show Real.exp 2 * (qHat - p) / (qHat * (1 - qHat)) =
          (qHat - p) / ((qHat * (1 - qHat)) / Real.exp 2) by
        field_simp [(Real.exp_pos 2).ne', hqHat_pos.ne', (sub_pos.mpr hqHat_lt1).ne']]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hp_le)
        (div_pos (mul_pos hqHat_pos (sub_pos.mpr hqHat_lt1)) (Real.exp_pos 2)) hden2
    have hkl_eta := InformationTheory.mul_sq_div_two_mul_le_binaryKLDiv
      hp0 hp_le hqHat_lt1 hη0 h1qHat_ge
    have hSx_sq : (S * x) ^ 2 ≤
        (Real.exp 4 / (2 * η)) * (4 * ((n : ℝ) * InformationTheory.binaryKLDiv qHat p)) := by
      have hsq1 := pow_le_pow_left₀ (mul_nonneg hS_pos.le hx_nn)
        (mul_le_mul_of_nonneg_left hx_le_2 hS_pos.le) 2
      have hexp4 : (Real.exp 2) ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hleft_eq : (S * (Real.exp 2 * (qHat - p) / (qHat * (1 - qHat)))) ^ 2 =
          (Real.exp 4 / (2 * η)) *
            (4 * ((n : ℝ) * (η * (qHat - p) ^ 2 / (2 * qHat * (1 - qHat))))) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, hS_sq, hexp4]
        field_simp [hη0.ne', hqHat_pos.ne', (sub_pos.mpr hqHat_lt1).ne']; ring
      have hright_le :
          (Real.exp 4 / (2 * η)) *
            (4 * ((n : ℝ) * (η * (qHat - p) ^ 2 / (2 * qHat * (1 - qHat))))) ≤
          (Real.exp 4 / (2 * η)) * (4 * ((n : ℝ) * InformationTheory.binaryKLDiv qHat p)) := by
        gcongr
      linarith
    have hSx_amgm :
        S * x ≤ Real.exp 4 / (2 * η) + (n : ℝ) * InformationTheory.binaryKLDiv qHat p := by
      by_contra hlt; push Not at hlt
      nlinarith [mul_neg_of_neg_of_pos
        (by linarith :
          Real.exp 4 / (2 * η) + (n : ℝ) * InformationTheory.binaryKLDiv qHat p - S * x < 0)
        (by positivity :
          0 < Real.exp 4 / (2 * η) + (n : ℝ) * InformationTheory.binaryKLDiv qHat p + S * x),
        sq_nonneg (Real.exp 4 / (2 * η) - (n : ℝ) * InformationTheory.binaryKLDiv qHat p)]
    have hexp4_lt : Real.exp 4 / (2 * η) ≤ 49 * B := by
      have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp4 : Real.exp 4 < 81 := by
        rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
        exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
      rw [show Real.exp 4 / (2 * η) = (3 * Real.exp 4 / 5) * B by dsimp only [η]; field_simp; ring]
      nlinarith
    have hmul_kl := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 + 6 / 5 * B)
      (mul_nonneg hn_pos.le hkl_hat_nn)
    linarith

private lemma zhangZhou_large_rem_case {n k₀ : ℕ} {p : unitInterval} {β q₀ : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hβ : 1 < β)
    (hpq₀ : (p : ℝ) ≤ q₀) (hq₀1 : q₀ < 1) (hεn : 1 / (n : ℝ) ≤ q₀)
    (h1q₀_ge : (1 - (p : ℝ)) / (β / (β - 1)) ≤ 1 - q₀)
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ + 1 ≤ n) (hrem : 5 ≤ n - k₀)
    (hq₀_le_qHat : q₀ ≤ (k₀ : ℝ) / (n : ℝ))
    (hqHat_lt : (k₀ : ℝ) / (n : ℝ) < q₀ + 1 / (n : ℝ))
    (hk_pred_lt : ((k₀ - 1 : ℕ) : ℝ) < (n : ℝ) * q₀) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
      Bin(n, p).real {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
  let B : ℝ := β / (β - 1)
  have hB1 : 1 < B := one_lt_beta_div hβ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hqHat_mem := qHat_mem_Ioo hk₀1 hk₀n
  have h1qHat_eq : 1 - (k₀ : ℝ) / (n : ℝ) = ((n - k₀ : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne']
  have h1qHat_ge : (5 / (6 * B)) * (1 - (p : ℝ)) ≤ 1 - (k₀ : ℝ) / (n : ℝ) := by
    have h1q₀_lt : 1 - q₀ < ((n - k₀ + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have hcast : ((n - k₀ + 1 : ℕ) : ℝ) = (n : ℝ) - ((k₀ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub hk₀1]; ring
      rw [hcast, lt_div_iff₀ hn_pos]; linarith
    have hratio : (5 / 6 : ℝ) * (((n - k₀ + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 - (k₀ : ℝ) / (n : ℝ) := by
      rw [h1qHat_eq]
      have hr : (5 : ℝ) ≤ (n - k₀ : ℕ) := by exact_mod_cast hrem
      have hr1 : ((n - k₀ + 1 : ℕ) : ℝ) = ((n - k₀ : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hr1, mul_div_assoc', div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    have hstep1 : (5 / (6 * B)) * (1 - (p : ℝ)) ≤ (5 / 6 : ℝ) * (1 - q₀) := by
      have h := mul_le_mul_of_nonneg_left h1q₀_ge (by norm_num : (0 : ℝ) ≤ 5 / 6)
      change (5 / 6 : ℝ) * ((1 - (p : ℝ)) / B) ≤ _ at h
      linarith [show (5 / 6 : ℝ) * ((1 - (p : ℝ)) / B) = (5 / (6 * B)) * (1 - (p : ℝ)) by ring]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left h1q₀_lt.le (by norm_num)).trans hratio)
  let S : ℝ := Real.sqrt ((n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) * (1 - (k₀ : ℝ) / (n : ℝ)))
  let m : ℕ := ⌈S⌉₊
  have hS_pos : 0 < S :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos hqHat_mem.1) (sub_pos.mpr hqHat_mem.2))
  have hS_sq : S ^ 2 = (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) * (1 - (k₀ : ℝ) / (n : ℝ)) :=
    Real.sq_sqrt (mul_nonneg (mul_pos hn_pos hqHat_mem.1).le (sub_pos.mpr hqHat_mem.2).le)
  have hm_le : m ≤ n - k₀ - 2 := by
    refine Nat.ceil_le.mpr ?_
    have hr5 : (5 : ℝ) ≤ (n - k₀ : ℕ) := by exact_mod_cast hrem
    have hvar_lt :
        (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) * (1 - (k₀ : ℝ) / (n : ℝ)) < ((n - k₀ : ℕ) : ℝ) := by
      rw [h1qHat_eq, show (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) * (((n - k₀ : ℕ) : ℝ) / (n : ℝ)) =
          ((k₀ : ℝ) / (n : ℝ)) * ((n - k₀ : ℕ) : ℝ) by field_simp [hn_pos.ne']]
      exact mul_lt_of_lt_one_left (by linarith) hqHat_mem.2
    have hsub_cast : ((n - k₀ - 2 : ℕ) : ℝ) = ((n - k₀ : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hS_lt_sq : S ^ 2 < ((n - k₀ - 2 : ℕ) : ℝ) ^ 2 := by rw [hS_sq, hsub_cast]; nlinarith
    exact ((Real.sqrt_lt' (Nat.cast_pos.mpr (by omega))).mpr (hS_sq ▸ hS_lt_sq)).le
  let x : ℝ :=
    Real.log (((k₀ : ℝ) / (n : ℝ)) * (1 - (p : ℝ)) / ((p : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ))))
  have hx_nn : 0 ≤ x := by
    refine Real.log_nonneg ((one_le_div (mul_pos hp0 (sub_pos.mpr hqHat_mem.2))).mpr ?_)
    nlinarith [hpq₀.trans hq₀_le_qHat]
  have hsum_le_tail :
      ∑ j ∈ Finset.range m, Bin(n, p).real {k₀ + j} ≤
        Bin(n, p).real {k : ℕ | (n : ℝ) * q₀ ≤ (k : ℝ)} := by
    have hdisj : PairwiseDisjoint (↑(Finset.range m) : Set ℕ) (fun j ↦ ({k₀ + j} : Set ℕ)) :=
      fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (by omega)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _)]
    refine measureReal_mono ?_
    intro k hk
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff] at hk
    rcases hk with ⟨j, _, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hk₀_ge : (n : ℝ) * q₀ ≤ k₀ := by
      simpa [mul_div_cancel₀ _ hn_pos.ne'] using mul_le_mul_of_nonneg_left hq₀_le_qHat hn_pos.le
    linarith [(by exact_mod_cast Nat.le_add_right k₀ j : (k₀ : ℝ) ≤ (k₀ + j : ℕ))]
  have hsum_ge :
      (Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi)) *
        Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) +
          S * x)) ≤
      ∑ j ∈ Finset.range m, Bin(n, p).real {k₀ + j} := by
    have hconst := Finset.sum_le_sum fun j hj ↦
      zhangZhou_large_rem_term_ge hp0 hp1 hk₀1 hk₀n hm_le (Finset.mem_range.mp hj)
        hS_pos hS_sq rfl hx_nn (Nat.lt_ceil.mp (Finset.mem_range.mp hj))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hconst
    have hid : (m : ℝ) * ((Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi * S)) *
          Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) +
            S * x))) =
        ((m : ℝ) / S) * ((Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi)) *
          Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) +
            S * x))) := by
      field_simp [hS_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hid] at hconst
    exact (le_mul_of_one_le_left (by positivity)
      ((one_le_div hS_pos).mpr (Nat.le_ceil S))).trans hconst
  have hexp_pref : Real.exp (-4) ≤ Real.exp (-7 / 6) / (2 * Real.sqrt Real.pi) := by
    have hsqrt_pi : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
    have h2pi_exp : 2 * Real.sqrt Real.pi < Real.exp 2 := by
      have hexp1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have hdiv := div_le_div_of_nonneg_left (Real.exp_pos (-7 / 6)).le (by positivity) h2pi_exp.le
    rw [← Real.exp_sub] at hdiv
    exact (Real.exp_le_exp.mpr (by norm_num)).trans hdiv
  have hSx_bound := zhangZhou_Sx_bound hp0 hp1 (hpq₀.trans hq₀_le_qHat) hqHat_mem.2 rfl
    hk₀1 (by omega) hB1 h1qHat_ge hS_pos hS_sq rfl hx_nn
  have hkl_bound := n_mul_binaryKLDiv_qHat_le hn hp0 hp1 hβ hpq₀ hq₀1 hεn h1q₀_ge
    hk₀1 hk₀n hq₀_le_qHat hqHat_lt
  have hkl_nn := InformationTheory.binaryKLDiv_nonneg
    ⟨(hp0.trans_le hpq₀).le, hq₀1.le⟩ ⟨hp0, hp1⟩
  have htotal_exp :
      4 + ((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) + S * x) ≤
        66 * B ^ 2 + 10 * B * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hkl_bound (by positivity : 0 ≤ 2 + 6 / 5 * B)
    have hconst_bound : 4 + (2 + 6 / 5 * B) * (B + 3) + 49 * B ≤ 66 * B ^ 2 := by nlinarith [hB1]
    have hrate_bound :
        (2 + 6 / 5 * B) * (3 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
          10 * B * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ) := by
      rw [show (2 + 6 / 5 * B) * (3 * (n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ)) =
          ((2 + 6 / 5 * B) * 3) * ((n : ℝ) * InformationTheory.binaryKLDiv q₀ (p : ℝ)) by ring]
      nlinarith [mul_nonneg hn_pos.le hkl_nn]
    linarith
  have hmain_exp :
      zhangZhouLowerFactor β *
          Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
            InformationTheory.binaryKLDiv q₀ (p : ℝ)) ≤
        Real.exp (-4) *
          Real.exp (-((n : ℝ) * InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) +
            S * x)) := by
    rw [zhangZhouLowerFactor_def, zhangZhouRateFactor_def, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith
  have hcomb := mul_le_mul_of_nonneg_right hexp_pref
    (Real.exp_pos (-((n : ℝ) *
      InformationTheory.binaryKLDiv ((k₀ : ℝ) / (n : ℝ)) (p : ℝ) + S * x))).le
  exact ((hmain_exp.trans hcomb).trans hsum_ge).trans hsum_le_tail

/-! ### Zhang–Zhou (2020) Theorem 9 and `HasLaw` / `iIndepFun` transfers -/

/-- **Zhang–Zhou (2020, Theorem 9) non-asymptotic binomial lower tail bound (explicit constants)**:
for `1 ≤ n`, `p : unitInterval` with `0 < (p : ℝ) < 1`, `1 < β`, `0 ≤ ε ≤ (1 - (p : ℝ)) / β`, and
`1 / (n : ℝ) ≤ ε + (p : ℝ)`,
`zhangZhouLowerFactor β * exp (-zhangZhouRateFactor β * n * binaryKLDiv (ε + p) p) ≤
  Bin(n, p).real {k : ℕ | n * (ε + p) ≤ k}`. -/
theorem binomial_real_ge_zhangZhou_of_const (n : ℕ) (p : unitInterval) {β ε : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hβ : 1 < β)
    (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β) (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} := by
  let q₀ : ℝ := ε + (p : ℝ)
  let B : ℝ := β / (β - 1)
  have hB_pos : 0 < B := div_pos (by linarith) (sub_pos.mpr hβ)
  have h1q₀_ge : (1 - (p : ℝ)) / B ≤ 1 - q₀ := by
    have heq : (1 - (p : ℝ)) / B = (1 - (p : ℝ)) - (1 - (p : ℝ)) / β := by
      dsimp only [B]; field_simp [(sub_pos.mpr hβ).ne', (by linarith : β ≠ 0)]
    dsimp only [q₀]; linarith
  have hq₀_lt1 : q₀ < 1 := sub_pos.mp ((div_pos (sub_pos.mpr hp1) hB_pos).trans_le h1q₀_ge)
  have hpq₀ : (p : ℝ) ≤ q₀ := le_add_of_nonneg_left hε0
  have hn2 : 2 ≤ n := by
    by_contra hn_lt
    have hn_eq : n = 1 := by omega
    subst hn_eq; norm_num [q₀] at hεn; linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let k₀ : ℕ := ⌈(n : ℝ) * q₀⌉₊
  have hnq₀_ge1 : 1 ≤ (n : ℝ) * q₀ :=
    (mul_one_div_cancel hn_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hεn hn_pos.le)
  have hk₀1 : 1 ≤ k₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hk₀n : k₀ ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hq₀_le_qHat : q₀ ≤ (k₀ : ℝ) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (mul_comm (n : ℝ) q₀ ▸ Nat.le_ceil ((n : ℝ) * q₀))
  have hqHat_lt : (k₀ : ℝ) / (n : ℝ) < q₀ + 1 / (n : ℝ) := by
    rw [div_lt_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne', mul_comm q₀ (n : ℝ)]
    exact Nat.ceil_lt_add_one (by linarith)
  have hk_pred_lt : ((k₀ - 1 : ℕ) : ℝ) < (n : ℝ) * q₀ :=
    Nat.lt_ceil.mp (Nat.sub_lt hk₀1 one_pos)
  rcases hk₀n.eq_or_lt with hk_eq | hk_lt
  · rw [hk_eq, Nat.cast_sub hn] at hk_pred_lt; push_cast at hk_pred_lt
    exact zhangZhou_boundary_case hn2 hp0 hp1 hβ hq₀_lt1 h1q₀_ge hk_pred_lt
  · rcases le_or_gt (n - k₀) 4 with hrem | hrem
    · exact zhangZhou_small_rem_case hn2 hp0 hp1 hβ hpq₀ hq₀_lt1 hεn h1q₀_ge
        hk₀1 hk_lt hrem hq₀_le_qHat hqHat_lt
    · exact zhangZhou_large_rem_case hn2 hp0 hp1 hβ hpq₀ hq₀_lt1 hεn h1q₀_ge
        hk₀1 hk_lt hrem hq₀_le_qHat hqHat_lt hk_pred_lt

/-- **Zhang–Zhou (2020, Theorem 9) non-asymptotic binomial lower tail bound (empirical-mean
form)**: for `1 ≤ n`, `p : unitInterval` with `0 < (p : ℝ) < 1`, `1 < β`,
`0 ≤ ε ≤ (1 - (p : ℝ)) / β`, and `1 / (n : ℝ) ≤ ε + (p : ℝ)`,
`zhangZhouLowerFactor β * exp (-zhangZhouRateFactor β * n * binaryKLDiv (ε + p) p) ≤
  Bin(n, p).real {k : ℕ | ε ≤ (k : ℝ) / n - p}`. -/
theorem binomial_real_div_sub_ge_zhangZhou_of_const (n : ℕ) (p : unitInterval) {β ε : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hβ : 1 < β)
    (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β) (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      Bin(n, p).real {k : ℕ | ε ≤ (k : ℝ) / (n : ℝ) - (p : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : ({k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) =
      {k : ℕ | ε ≤ (k : ℝ) / (n : ℝ) - (p : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq, le_sub_iff_add_le, le_div_iff₀ hn_pos, mul_comm (ε + (p : ℝ))]
  rw [← hset]
  exact binomial_real_ge_zhangZhou_of_const n p hn hp0 hp1 hβ hε0 hεβ hεn

/-- **Zhang–Zhou (2020, Theorem 9) non-asymptotic binomial lower tail bound (existential form)**:
for every `β > 1`, there exist constants `c > 0` and `C > 0` depending only on `β` such that for
all `n ≥ 1`, `p ∈ (0, 1)`, and `0 ≤ ε ≤ (1 - p) / β` with `1 / n ≤ ε + p`,
`c * exp (-C * n * binaryKLDiv (ε + p) p) ≤ Bin(n, p).real {k : ℕ | n * (ε + p) ≤ k}`. -/
theorem exists_zhangZhou_binomial_lower_tail {β : ℝ} (hβ : 1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (p : unitInterval) {ε : ℝ},
        1 ≤ n → 0 < (p : ℝ) → (p : ℝ) < 1 →
        0 ≤ ε → ε ≤ (1 - (p : ℝ)) / β → 1 / (n : ℝ) ≤ ε + (p : ℝ) →
        c * Real.exp (-C * (n : ℝ) * InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
          Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} :=
  ⟨zhangZhouLowerFactor β, zhangZhouRateFactor β,
    zhangZhouLowerFactor_pos β, zhangZhouRateFactor_pos hβ,
    fun n p _ hn hp0 hp1 hε0 hεβ hεn ↦
      binomial_real_ge_zhangZhou_of_const n p hn hp0 hp1 hβ hε0 hεβ hεn⟩

/-- **Zhang–Zhou binomial lower tail inequality for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_ge_zhangZhou_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {β ε : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hβ : 1 < β) (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β)
    (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      P.real {ω | (n : ℝ) * (ε + (p : ℝ)) ≤ (X ω : ℝ)} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)) .of_discrete]
  exact binomial_real_ge_zhangZhou_of_const n p hn hp0 hp1 hβ hε0 hεβ hεn

/-- **Zhang–Zhou empirical-mean lower tail inequality for `HasLaw X Bin(n, p) P`**. -/
theorem measureReal_div_sub_ge_zhangZhou_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {β ε : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hβ : 1 < β) (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β)
    (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      P.real {ω | ε ≤ (X ω : ℝ) / (n : ℝ) - (p : ℝ)} := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ ε ≤ (k : ℝ) / (n : ℝ) - (p : ℝ)) .of_discrete]
  exact binomial_real_div_sub_ge_zhangZhou_of_const n p hn hp0 hp1 hβ hε0 hεβ hεn

/-- **Zhang–Zhou binomial lower tail inequality for `HasLaw Y Bin(ℝ, n, p) P`**. -/
theorem measureReal_ge_zhangZhou_of_hasLaw_map_cast_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {β ε : ℝ}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hβ : 1 < β) (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β)
    (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      P.real {ω | (n : ℝ) * (ε + (p : ℝ)) ≤ Y ω} := by
  rw [hY.measureReal_eq (p := fun x : ℝ ↦ (n : ℝ) * (ε + (p : ℝ)) ≤ x) measurableSet_Ici,
    show {x : ℝ | (n : ℝ) * (ε + (p : ℝ)) ≤ x} = Set.Ici ((n : ℝ) * (ε + (p : ℝ))) from rfl,
    map_measureReal_apply .of_discrete measurableSet_Ici]
  exact binomial_real_ge_zhangZhou_of_const n p hn hp0 hp1 hβ hε0 hεβ hεn

/-- **Zhang–Zhou empirical-mean lower tail inequality for `HasLaw Y Bin(ℝ, n, p) P`**. -/
theorem measureReal_div_sub_ge_zhangZhou_of_hasLaw_map_cast_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {n : ℕ} {p : unitInterval} {β ε : ℝ}
    (hY : HasLaw Y Bin(ℝ, n, p) P) (hn : 1 ≤ n) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hβ : 1 < β) (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β)
    (hεn : 1 / (n : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (n : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      P.real {ω | ε ≤ Y ω / (n : ℝ) - (p : ℝ)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : {ω | (n : ℝ) * (ε + (p : ℝ)) ≤ Y ω} = {ω | ε ≤ Y ω / (n : ℝ) - (p : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_sub_iff_add_le, le_div_iff₀ hn_pos, mul_comm (ε + (p : ℝ))]
  rw [← hset]
  exact measureReal_ge_zhangZhou_of_hasLaw_map_cast_binomial hY hn hp0 hp1 hβ hε0 hεβ hεn

/-- **Zhang–Zhou empirical-mean lower tail inequality for finite sums of independent Bernoulli
random variables**: if `(X i)` is mutually independent on `(Ω, P)` with
`HasLaw (X i) Ber(1, 0, p) P` for every `i : ι` and `1 ≤ Fintype.card ι`, then
`zhangZhouLowerFactor β * exp (-zhangZhouRateFactor β * Fintype.card ι * binaryKLDiv (ε + p) p) ≤
  P.real {ω | ε ≤ (∑ i, (X i ω : ℝ)) / Fintype.card ι - p}`. -/
theorem iIndepFun.measureReal_sum_ge_zhangZhou_bernoulli
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℕ}
    {p : unitInterval} {β ε : ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) P)
    (hcard : 1 ≤ Fintype.card ι) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hβ : 1 < β) (hε0 : 0 ≤ ε) (hεβ : ε ≤ (1 - (p : ℝ)) / β)
    (hεn : 1 / (Fintype.card ι : ℝ) ≤ ε + (p : ℝ)) :
    zhangZhouLowerFactor β *
        Real.exp (-zhangZhouRateFactor β * (Fintype.card ι : ℝ) *
          InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) ≤
      P.real {ω | ε ≤ (∑ i : ι, (X i ω : ℝ)) / (Fintype.card ι : ℝ) - (p : ℝ)} := by
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  have hpred : {ω | ε ≤ ((∑ i : ι, X i ω : ℕ) : ℝ) / (Fintype.card ι : ℝ) - (p : ℝ)} =
      {ω | ε ≤ (∑ i : ι, (X i ω : ℝ)) / (Fintype.card ι : ℝ) - (p : ℝ)} := by
    ext ω; simp [Nat.cast_sum]
  rw [← hpred]
  exact measureReal_div_sub_ge_zhangZhou_of_hasLaw_binomial hsum hcard hp0 hp1 hβ hε0 hεβ hεn

/-! ### Non-vacuity, Okamoto sandwich, and hypothesis-sharpness witnesses -/

/-- **Non-vacuity and two-sided Zhang–Zhou / Okamoto sandwich witness**: on `Bin(4, 3 / 4)` with
`β = 2` and `ε = 1 / 8` (at the upper margin `(1 - 3 / 4) / 2`), all Zhang–Zhou hypotheses hold,
the exact tail mass is `81 / 256`, and it is strictly sandwiched between the positive Zhang–Zhou
lower bound and Okamoto's exponential upper bound `< 1`. -/
theorem zhangZhou_okamoto_sandwich_witness :
    ∃ p : unitInterval, (p : ℝ) = 3 / 4 ∧
      0 < zhangZhouLowerFactor 2 *
        Real.exp (-zhangZhouRateFactor 2 * (4 : ℝ) *
          InformationTheory.binaryKLDiv (1 / 8 + (p : ℝ)) (p : ℝ)) ∧
      zhangZhouLowerFactor 2 *
        Real.exp (-zhangZhouRateFactor 2 * (4 : ℝ) *
          InformationTheory.binaryKLDiv (1 / 8 + (p : ℝ)) (p : ℝ)) ≤
        Bin(4, p).real {k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} ∧
      Bin(4, p).real {k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} = 81 / 256 ∧
      Bin(4, p).real {k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} ≤
        Real.exp (-((4 : ℝ) * (1 / 8 : ℝ)) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ∧
      Real.exp (-((4 : ℝ) * (1 / 8 : ℝ)) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) < 1 := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 3 / 4 := rfl
  have hzz := binomial_real_ge_zhangZhou_of_const 4 p (β := 2) (ε := 1 / 8)
    (by omega) (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by norm_num)
    (by norm_num) (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  have hcongr : ({k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(4, p)]
      ({4} : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(4, p)))] with k hk
    dsimp at hk
    simp only [Set.mem_singleton_iff, hp]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
    by_contra hk_lt
    have hk3_r : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
    linarith
  have htail_eq : Bin(4, p).real {k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} = 81 / 256 := by
    rw [measureReal_congr hcongr, binomial_real_self, hp]; norm_num
  have hok : Bin(4, p).real {k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} ≤
      Real.exp (-((4 : ℝ) * (1 / 8 : ℝ)) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
    have hset : ({k : ℕ | (4 : ℝ) * (1 / 8 + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) =
        {k : ℕ | (4 : ℝ) * (p : ℝ) + (4 : ℝ) * (1 / 8 : ℝ) ≤ (k : ℝ)} := by
      ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hset]
    exact binomial_real_ge_add_le_exp_okamoto 4 p (t := (4 : ℝ) * (1 / 8 : ℝ))
      (by rw [hp]; norm_num) (by norm_num)
  have hlt1 :
      Real.exp (-((4 : ℝ) * (1 / 8 : ℝ)) ^ 2 / (2 * (4 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) < 1 := by
    rw [Real.exp_lt_one_iff, hp]; norm_num
  exact ⟨p, hp, mul_pos (zhangZhouLowerFactor_pos 2) (Real.exp_pos _), hzz, htail_eq, hok, hlt1⟩

/-- **Active `[Nontrivial]` interior multi-term `iIndepFun` witness**: on `Fin 10 → ℕ` with
independent `Ber(1, 0, 1 / 4)` coordinates (`β = 2`, `ε = 1 / 10`, threshold `k₀ = 4` with
`10 - k₀ = 6 ≥ 5`), all Zhang–Zhou hypotheses hold and the empirical-mean tail satisfies
`0 < zhangZhouLowerFactor 2 * exp (...) ≤ μ.real E < 1`. -/
theorem exists_nontrivial_zhangZhou_interior_witness :
    ∃ p : unitInterval,
      let μ : Measure (Fin 10 → ℕ) := Measure.pi fun _ : Fin 10 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 10 → (Fin 10 → ℕ) → ℕ := fun i ω ↦ ω i
      Nontrivial (Fin 10 → ℕ) ∧
        iIndepFun X μ ∧
        (∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) μ) ∧
        (p : ℝ) = 1 / 4 ∧
        0 < zhangZhouLowerFactor 2 *
          Real.exp (-zhangZhouRateFactor 2 * (10 : ℝ) *
            InformationTheory.binaryKLDiv (1 / 10 + (p : ℝ)) (p : ℝ)) ∧
        zhangZhouLowerFactor 2 *
          Real.exp (-zhangZhouRateFactor 2 * (10 : ℝ) *
            InformationTheory.binaryKLDiv (1 / 10 + (p : ℝ)) (p : ℝ)) ≤
          μ.real {ω | 1 / 10 ≤ (∑ i : Fin 10, (X i ω : ℝ)) / (10 : ℝ) - (p : ℝ)} ∧
        μ.real {ω | 1 / 10 ≤ (∑ i : Fin 10, (X i ω : ℝ)) / (10 : ℝ) - (p : ℝ)} < 1 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let μ : Measure (Fin 10 → ℕ) := Measure.pi fun _ : Fin 10 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 10 → (Fin 10 → ℕ) → ℕ := fun i ω ↦ ω i
  have hp : (p : ℝ) = 1 / 4 := rfl
  have hindep : iIndepFun X μ := iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX : ∀ i : Fin 10, HasLaw (X i) Ber((1 : ℕ), 0, p) μ :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 10 ↦ Ber((1 : ℕ), 0, p)) i).hasLaw
  have hzz := hindep.measureReal_sum_ge_zhangZhou_bernoulli hX (β := 2) (ε := 1 / 10)
    (by simp) (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by norm_num)
    (by norm_num) (by rw [hp]; norm_num) (by simp [hp])
  have hsum_law : HasLaw (fun ω : Fin 10 → ℕ ↦ ∑ i : Fin 10, X i ω) Bin(10, p) μ := by
    simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  have hlt1 : μ.real {ω | 1 / 10 ≤ (∑ i : Fin 10, (X i ω : ℝ)) / (10 : ℝ) - (p : ℝ)} < 1 := by
    have hE_eq : {ω : Fin 10 → ℕ | 1 / 10 ≤ (∑ i : Fin 10, (X i ω : ℝ)) / (10 : ℝ) - (p : ℝ)} =
        {ω : Fin 10 → ℕ |
          (10 : ℝ) * (1 / 10 + (p : ℝ)) ≤ ((∑ i : Fin 10, X i ω : ℕ) : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_sum]; constructor <;> intro h <;> linarith
    have hdisj : ({0} : Set ℕ) ⊆ {k : ℕ | (10 : ℝ) * (1 / 10 + (p : ℝ)) ≤ (k : ℝ)}ᶜ := by
      intro k hk; subst hk; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.cast_zero, hp]
      norm_num
    have hzero_pos : 0 < Bin(10, p).real {0} := by rw [binomial_real_zero, hp]; positivity
    have hcompl_pos := hzero_pos.trans_le (measureReal_mono hdisj)
    have hsum1 := measureReal_compl (μ := Bin(10, p))
      (s := {k : ℕ | (10 : ℝ) * (1 / 10 + (p : ℝ)) ≤ (k : ℝ)}) .of_discrete
    rw [probReal_univ] at hsum1
    rw [hE_eq, hsum_law.measureReal_eq
      (p := fun k : ℕ ↦ (10 : ℝ) * (1 / 10 + (p : ℝ)) ≤ (k : ℝ)) .of_discrete]
    linarith
  refine ⟨p, inferInstance, hindep, hX, hp,
    mul_pos (zhangZhouLowerFactor_pos 2) (Real.exp_pos _), ?_, hlt1⟩
  simpa [Fintype.card_fin] using hzz

/-- **Hypothesis-sharpness witness for `1 / n ≤ ε + p`**: for every `β > 1`, `c > 0`, and
`C : ℝ`, there exist `n = 1`, `p : unitInterval` with `0 < (p : ℝ) < 1`, and `ε = 0` satisfying
all hypotheses of Zhang–Zhou except `1 / n ≤ ε + p`, for which the lower tail inequality fails
strictly (`Bin(n, p).real {...} < c * exp (-C * n * binaryKLDiv (ε + p) p)`). -/
theorem zhangZhou_threshold_sharpness_witness {β c : ℝ} (C : ℝ) (hβ : 1 < β) (hc : 0 < c) :
    ∃ (n : ℕ) (p : unitInterval) (ε : ℝ),
      1 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 ≤ ε ∧ ε ≤ (1 - (p : ℝ)) / β ∧
      ¬ (1 / (n : ℝ) ≤ ε + (p : ℝ)) ∧
      Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} <
        c * Real.exp (-C * (n : ℝ) * InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) := by
  let pVal : ℝ := min (1 / 2) (c / 2)
  have hp0 : 0 < pVal := lt_min (by norm_num) (by linarith)
  have hp_half : pVal ≤ 1 / 2 := min_le_left _ _
  have hp1 : pVal < 1 := hp_half.trans_lt (by norm_num)
  let p : unitInterval := ⟨pVal, hp0.le, hp1.le⟩
  have hnot : ¬ ((1 : ℝ) / ((1 : ℕ) : ℝ) ≤ 0 + (p : ℝ)) := by
    simp only [Nat.cast_one, div_one, zero_add, not_le]; exact hp_half.trans_lt (by norm_num)
  have hcongr : ({k : ℕ | ((1 : ℕ) : ℝ) * (0 + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(1, p)]
      ({1} : Set ℕ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(1, p)))] with k hk
    dsimp at hk
    simp only [Set.mem_singleton_iff, Nat.cast_one, one_mul, zero_add]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simpa using hp1.le⟩
    rcases Nat.eq_zero_or_pos k with rfl | _
    · simp only [Nat.cast_zero] at h; linarith
    · omega
  have htail : Bin(1, p).real {k : ℕ | ((1 : ℕ) : ℝ) * (0 + (p : ℝ)) ≤ (k : ℝ)} = pVal := by
    rw [measureReal_congr hcongr, binomial_real_self, pow_one]
  have hrhs :
      c * Real.exp (-C * ((1 : ℕ) : ℝ) * InformationTheory.binaryKLDiv (0 + (p : ℝ)) (p : ℝ)) =
        c := by rw [zero_add, InformationTheory.binaryKLDiv_self, mul_zero, Real.exp_zero, mul_one]
  refine ⟨1, p, 0, le_rfl, hp0, hp1, le_rfl, div_nonneg (sub_pos.mpr hp1).le (by linarith),
    hnot, ?_⟩
  rw [htail, hrhs]; exact (min_le_right (1 / 2 : ℝ) (c / 2)).trans_lt (by linarith)

/-- **Hypothesis-sharpness witness for `ε ≤ (1 - p) / β`**: for every `β > 1`, `c > 0`, and
`C : ℝ`, taking `n = 2`, `p = 1 / 2`, and `ε = 3 / 4` satisfies all hypotheses of Zhang–Zhou except
`ε ≤ (1 - p) / β`, and gives tail mass `0` strictly below `c * exp (...)`. -/
theorem zhangZhou_upper_margin_sharpness_witness {β c : ℝ} (C : ℝ) (hβ : 1 < β) (hc : 0 < c) :
    ∃ (n : ℕ) (p : unitInterval) (ε : ℝ),
      1 ≤ n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 ≤ ε ∧ ¬ (ε ≤ (1 - (p : ℝ)) / β) ∧
      1 / (n : ℝ) ≤ ε + (p : ℝ) ∧
      Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} <
        c * Real.exp (-C * (n : ℝ) * InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hnot : ¬ ((3 / 4 : ℝ) ≤ (1 - (p : ℝ)) / β) := by
    rw [hp, not_le, div_lt_iff₀ (by linarith)]; linarith
  have hnull : Bin(2, p).real {k : ℕ | ((2 : ℕ) : ℝ) * (3 / 4 + (p : ℝ)) ≤ (k : ℝ)} = 0 := by
    have hcongr : ({k : ℕ | ((2 : ℕ) : ℝ) * (3 / 4 + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(2, p)]
        (∅ : Set ℕ) := by
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))] with k hk
      dsimp at hk
      simp only [Set.mem_empty_iff_false, iff_false, Nat.cast_ofNat, hp]
      intro h
      have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
      norm_num at h
      linarith
    rw [measureReal_congr hcongr, measureReal_empty]
  refine ⟨2, p, 3 / 4, by omega, by rw [hp]; norm_num, by rw [hp]; norm_num,
    by norm_num, hnot, by rw [hp]; norm_num, ?_⟩
  rw [hnull]; exact mul_pos hc (Real.exp_pos _)

/-- **Hypothesis-sharpness witness for `0 < (p : ℝ)`**: for every `β > 1`, `c > 0`, and `C : ℝ`,
taking `n = ⌈β⌉₊ ≥ 2`, `p = 0`, and `ε = 1 / β` satisfies all hypotheses of Zhang–Zhou except
`0 < (p : ℝ)` and gives tail mass `0` strictly below `c * exp (...)`. -/
theorem zhangZhou_pos_prob_sharpness_witness {β c : ℝ} (C : ℝ) (hβ : 1 < β) (hc : 0 < c) :
    ∃ (n : ℕ) (p : unitInterval) (ε : ℝ),
      1 ≤ n ∧ ¬ (0 < (p : ℝ)) ∧ (p : ℝ) < 1 ∧ 0 ≤ ε ∧ ε ≤ (1 - (p : ℝ)) / β ∧
      1 / (n : ℝ) ≤ ε + (p : ℝ) ∧
      Bin(n, p).real {k : ℕ | (n : ℝ) * (ε + (p : ℝ)) ≤ (k : ℝ)} <
        c * Real.exp (-C * (n : ℝ) * InformationTheory.binaryKLDiv (ε + (p : ℝ)) (p : ℝ)) := by
  let n : ℕ := ⌈β⌉₊
  let p : unitInterval := 0
  have hp : (p : ℝ) = 0 := rfl
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.mpr (by linarith)
  have hεn : 1 / (n : ℝ) ≤ 1 / β + (p : ℝ) := by
    rw [hp, add_zero]; exact one_div_le_one_div_of_le (by linarith) (Nat.le_ceil β)
  have hzero1 : Bin(n, p).real {0} = 1 := by rw [binomial_real_zero, hp, sub_zero, one_pow]
  have hnot0 : (0 : ℕ) ∉ ({k : ℕ | (n : ℝ) * (1 / β + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) := by
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, hp, add_zero, not_le]
    exact mul_pos (by positivity : (0 : ℝ) < n) (one_div_pos.mpr (by linarith))
  have hsub_compl : ({k : ℕ | (n : ℝ) * (1 / β + (p : ℝ)) ≤ (k : ℝ)} : Set ℕ) ⊆ ({0} : Set ℕ)ᶜ :=
    fun _ hk hk0 ↦ hnot0 (hk0 ▸ hk)
  have hcompl_zero : Bin(n, p).real ({0} : Set ℕ)ᶜ = 0 := by
    have h := measureReal_compl (μ := Bin(n, p)) (s := ({0} : Set ℕ)) (MeasurableSet.singleton 0)
    rw [probReal_univ, hzero1] at h; linarith
  have htail_zero : Bin(n, p).real {k : ℕ | (n : ℝ) * (1 / β + (p : ℝ)) ≤ (k : ℝ)} = 0 := by
    have hle := measureReal_mono hsub_compl (measure_ne_top Bin(n, p) _)
    linarith [measureReal_nonneg (μ := Bin(n, p))
      (s := {k : ℕ | (n : ℝ) * (1 / β + (p : ℝ)) ≤ (k : ℝ)})]
  refine ⟨n, p, 1 / β, hn1, by rw [hp]; norm_num, by rw [hp]; norm_num,
    one_div_nonneg.mpr (by linarith), by rw [hp, sub_zero, one_div], hεn, ?_⟩
  rw [htail_zero]; exact mul_pos hc (Real.exp_pos _)

end ProbabilityTheory
