module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Binomial Mittag-Leffler Functions and Their Laplace Transforms

Develops the complex and real binomial (two-variable) Mittag-Leffler function
$E_{(\nu_1, \nu_2), \mu}(z_1, z_2)$ introduced in the operational calculus for multi-term
fractional differential equations (Luchko--Gorenflo 1999; Hilfer 2017; Sandev--Tomovski 2019),
complementing `PaperLib.Analysis.SpecialFunctions.MittagLeffler`. All results are proved under
standard Lean axioms.

## Main declarations

- `Complex.binomialMittagLeffler`, `Real.binomialMittagLeffler`: complex and real binomial
  Mittag-Leffler functions, together with `Complex.ofReal_binomialMittagLeffler`,
  symmetry (`binomialMittagLeffler_comm`), single-variable/origin reductions
  (`binomialMittagLeffler_zero_right`, `binomialMittagLeffler_zero_left`,
  `binomialMittagLeffler_zero_zero`), and the exponential case
  (`binomialMittagLeffler_one_one_one`).
- `Complex.summable_norm_binomialMittagLeffler_term`, `Complex.hasSum_binomialMittagLeffler`,
  `Real.hasSum_binomialMittagLeffler`: absolute summability and series convergence for
  $\mathrm{Re}(\nu_1), \mathrm{Re}(\nu_2) > 0$.
- `Complex.binomialMittagLeffler_eq_tsum_prabhakar_left`,
  `Complex.binomialMittagLeffler_eq_tsum_prabhakar_right`,
  `Real.binomialMittagLeffler_eq_tsum_prabhakar_left`,
  `Real.binomialMittagLeffler_eq_tsum_prabhakar_right`: double-sum Prabhakar series
  representations in both summation orders.
- `Real.hasDerivAt_rpow_mul_binomialMittagLeffler`, `Real.hasDerivAt_binomialMittagLeffler_one`,
  `Real.continuousOn_rpow_mul_binomialMittagLeffler`,
  `Real.continuousOn_binomialMittagLeffler`,
  `Real.continuousOn_binomialMittagLeffler_one`: fractional power-kernel derivatives on
  $(0, \infty)$ and continuity on $(0, \infty)$ and $[0, \infty)$.
- `Real.integrableOn_exp_neg_mul_rpow_mul_binomialMittagLeffler`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_binomialMittagLeffler`,
  `Real.integrableOn_exp_neg_mul_inv_mul_binomialMittagLeffler_zero`,
  `LaplaceTransform.realLaplaceTransform_inv_mul_binomialMittagLeffler_zero`: half-line
  integrability and exact unilateral real Laplace transforms on
  $|a_1| s^{-\alpha_1} + |a_2| s^{-\alpha_2} < 1$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Nat Real Topology

namespace Complex

/-! ### Complex Definitions and Basic Identities -/

/-- Binomial (two-variable) complex Mittag-Leffler function
$E_{(\nu_1, \nu_2), \mu}(z_1, z_2) = \sum_{k=0}^\infty \sum_{l=0}^k
\binom{k}{l} \frac{z_1^l z_2^{k-l}}{\Gamma(\mu + \nu_1 l + \nu_2 (k - l))}$. -/
noncomputable def binomialMittagLeffler (ν₁ ν₂ μ z₁ z₂ : ℂ) : ℂ :=
  ∑' k : ℕ, ∑ l ∈ Finset.range (k + 1),
    ((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
      Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))

/-- Definitional unfolding of `Complex.binomialMittagLeffler`. -/
lemma binomialMittagLeffler_def (ν₁ ν₂ μ z₁ z₂ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ z₁ z₂ =
      ∑' k : ℕ, ∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
          Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)) := by
  rfl

/-- Symmetry of `Complex.binomialMittagLeffler` under swapping $(\nu_1, z_1) \leftrightarrow
(\nu_2, z_2)$. -/
theorem binomialMittagLeffler_comm (ν₁ ν₂ μ z₁ z₂ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ z₁ z₂ = binomialMittagLeffler ν₂ ν₁ μ z₂ z₁ := by
  rw [binomialMittagLeffler_def, binomialMittagLeffler_def]
  congr 1; ext k
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsub : k - (k - l) = l := Nat.sub_sub_self hle
  rw [Nat.add_sub_cancel, Nat.choose_symm hle, hsub]
  congr 1
  · ring
  · congr 1; ring

/-- Reduction $E_{(\nu_1, \nu_2), \mu}(z_1, 0) = E_{\nu_1, \mu}(z_1)$. -/
@[simp, grind =]
theorem binomialMittagLeffler_zero_right (ν₁ ν₂ μ z₁ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ z₁ 0 = mittagLeffler ν₁ μ z₁ := by
  rw [binomialMittagLeffler_def, mittagLeffler_def]
  congr 1; ext k
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro l hl hlk
    have hlt : l < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hlk
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hk; exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

/-- Reduction $E_{(\nu_1, \nu_2), \mu}(0, z_2) = E_{\nu_2, \mu}(z_2)$. -/
@[simp, grind =]
theorem binomialMittagLeffler_zero_left (ν₁ ν₂ μ z₂ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ 0 z₂ = mittagLeffler ν₂ μ z₂ := by
  rw [binomialMittagLeffler_comm, binomialMittagLeffler_zero_right]

/-- Origin evaluation $E_{(\nu_1, \nu_2), \mu}(0, 0) = \Gamma(\mu)^{-1}$. -/
@[grind =]
theorem binomialMittagLeffler_zero_zero (ν₁ ν₂ μ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ 0 0 = (Complex.Gamma μ)⁻¹ := by
  rw [binomialMittagLeffler_zero_right, mittagLeffler_zero]

/-- Exponential special case $E_{(1, 1), 1}(z_1, z_2) = \mathrm{e}^{z_1 + z_2}$. -/
@[simp]
theorem binomialMittagLeffler_one_one_one (z₁ z₂ : ℂ) :
    binomialMittagLeffler 1 1 1 z₁ z₂ = Complex.exp (z₁ + z₂) := by
  rw [binomialMittagLeffler_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  congr 1; ext k
  have hsum :
      ∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
          Complex.Gamma (1 + 1 * (l : ℂ) + 1 * ((k - l : ℕ) : ℂ)) =
      (∑ l ∈ Finset.range (k + 1), z₁ ^ l * z₂ ^ (k - l) * (Nat.choose k l : ℂ)) /
        (k.factorial : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have harg : (1 : ℂ) + 1 * (l : ℂ) + 1 * ((k - l : ℕ) : ℂ) = (k : ℂ) + 1 := by
      have hnat : l + (k - l) = k := Nat.add_sub_of_le hle
      have hcast : (l : ℂ) + ((k - l : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast hnat
      linear_combination hcast
    rw [harg, Complex.Gamma_nat_eq_factorial]
    congr 1; ring
  rw [hsum, ← add_pow]

end Complex

namespace Real

/-! ### Real Definitions and Basic Identities -/

/-- Binomial (two-variable) real Mittag-Leffler function $E_{(\nu_1, \nu_2), \mu}(x_1, x_2)$,
defined as the real part of `Complex.binomialMittagLeffler` along $\mathbb{R}$. -/
noncomputable def binomialMittagLeffler (ν₁ ν₂ μ x₁ x₂ : ℝ) : ℝ :=
  (Complex.binomialMittagLeffler ν₁ ν₂ μ x₁ x₂).re

/-- Definitional unfolding of `Real.binomialMittagLeffler`. -/
lemma binomialMittagLeffler_def (ν₁ ν₂ μ x₁ x₂ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ = (Complex.binomialMittagLeffler ν₁ ν₂ μ x₁ x₂).re := by
  rfl

/-- Symmetry of `Real.binomialMittagLeffler` under swapping $(\nu_1, x_1) \leftrightarrow
(\nu_2, x_2)$. -/
theorem binomialMittagLeffler_comm (ν₁ ν₂ μ x₁ x₂ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ = binomialMittagLeffler ν₂ ν₁ μ x₂ x₁ := by
  rw [binomialMittagLeffler_def, binomialMittagLeffler_def, Complex.binomialMittagLeffler_comm]

/-- Real reduction $E_{(\nu_1, \nu_2), \mu}(x_1, 0) = E_{\nu_1, \mu}(x_1)$. -/
@[simp, grind =]
theorem binomialMittagLeffler_zero_right (ν₁ ν₂ μ x₁ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ x₁ 0 = mittagLeffler ν₁ μ x₁ := by
  rw [binomialMittagLeffler_def, Complex.ofReal_zero, Complex.binomialMittagLeffler_zero_right,
    mittagLeffler_def]

/-- Real reduction $E_{(\nu_1, \nu_2), \mu}(0, x_2) = E_{\nu_2, \mu}(x_2)$. -/
@[simp, grind =]
theorem binomialMittagLeffler_zero_left (ν₁ ν₂ μ x₂ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ 0 x₂ = mittagLeffler ν₂ μ x₂ := by
  rw [binomialMittagLeffler_comm, binomialMittagLeffler_zero_right]

/-- Real origin evaluation $E_{(\nu_1, \nu_2), \mu}(0, 0) = \Gamma(\mu)^{-1}$. -/
@[grind =]
theorem binomialMittagLeffler_zero_zero (ν₁ ν₂ μ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ 0 0 = (Real.Gamma μ)⁻¹ := by
  rw [binomialMittagLeffler_zero_right, mittagLeffler_zero]

end Real

namespace Complex

private lemma ofReal_binomialMittagLeffler_term (ν₁ ν₂ μ x₁ x₂ : ℝ) (k : ℕ) :
    ((∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℝ) * x₁ ^ l * x₂ ^ (k - l)) /
          Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)) : ℝ) : ℂ) =
      ∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℂ) * (x₁ : ℂ) ^ l * (x₂ : ℂ) ^ (k - l)) /
          Complex.Gamma ((μ : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ)) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hG : (Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)) : ℂ) =
      Complex.Gamma ((μ : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ)) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [Complex.ofReal_div, hG]; push_cast; rfl

/-- Real coercion identity
`(Real.binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ : ℂ) = Complex.binomialMittagLeffler ν₁ ν₂ μ x₁ x₂`. -/
@[simp, norm_cast]
theorem ofReal_binomialMittagLeffler (ν₁ ν₂ μ x₁ x₂ : ℝ) :
    (Real.binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ : ℂ) = binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ := by
  have hval :
      binomialMittagLeffler (ν₁ : ℂ) (ν₂ : ℂ) (μ : ℂ) (x₁ : ℂ) (x₂ : ℂ) =
        ((∑' k : ℕ, ∑ l ∈ Finset.range (k + 1),
            ((Nat.choose k l : ℝ) * x₁ ^ l * x₂ ^ (k - l)) /
              Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)) : ℝ) : ℂ) := by
    rw [binomialMittagLeffler_def, ← funext (ofReal_binomialMittagLeffler_term ν₁ ν₂ μ x₁ x₂),
      Complex.ofReal_tsum]
  rw [Real.binomialMittagLeffler_def, hval, Complex.ofReal_re]

end Complex

namespace Real

/-- Real exponential special case $E_{(1, 1), 1}(x_1, x_2) = \mathrm{e}^{x_1 + x_2}$. -/
@[simp]
theorem binomialMittagLeffler_one_one_one (x₁ x₂ : ℝ) :
    binomialMittagLeffler 1 1 1 x₁ x₂ = Real.exp (x₁ + x₂) :=
  Complex.ofReal_injective <| by simp [Complex.ofReal_exp]

end Real

namespace Complex

/-! ### Absolute Summability and Prabhakar Series Representations -/

private lemma eventually_pow_le_norm_Gamma_binomial {ν₁ ν₂ : ℂ} (hν₁ : 0 < ν₁.re)
    (hν₂ : 0 < ν₂.re) (μ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ k : ℕ in atTop, ∀ l ≤ k,
      (2 * R + 2) ^ k ≤ ‖Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖ := by
  let α₀ : ℝ := min ν₁.re ν₂.re
  have hα₀ : 0 < α₀ := lt_min hν₁ hν₂
  let M : ℝ := max ‖ν₁‖ ‖ν₂‖
  have hM : 0 ≤ M := le_trans (norm_nonneg ν₁) (le_max_left _ _)
  let A : ℝ := α₀ / 2
  have hA : 0 < A := half_pos hα₀
  let K : ℝ := (π + 1) * (M + ‖μ‖ + 1) + Real.log (2 * R + 2) + 4
  have hlow_re : Tendsto (fun k : ℕ ↦ α₀ * (k : ℝ) + μ.re) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop' hα₀).atTop_add tendsto_const_nhds
  have hlow_log : Tendsto (fun k : ℕ ↦ Real.log (α₀ * (k : ℝ) + μ.re)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlow_re
  have hlin : ∀ᶠ k : ℕ in atTop, A * (k : ℝ) ≤ α₀ * (k : ℝ) + μ.re - 1 / 2 := by
    have hdiff : Tendsto (fun k : ℕ ↦ A * (k : ℝ) + (μ.re - 1 / 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop' hA).atTop_add tendsto_const_nhds
    filter_upwards [hdiff.eventually_ge_atTop 0] with k hk
    dsimp only [A] at hk ⊢; linarith
  filter_upwards [eventually_ge_atTop 1, hlow_re.eventually_ge_atTop 1,
    hlow_log.eventually_ge_atTop (K / A), hlin] with k hk1 hre1 hlog hre_lin l hlk
  let s : ℂ := μ + ν₁ * l + ν₂ * (k - l : ℕ)
  have hlk_cast : (l : ℝ) + ((k - l : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.add_sub_of_le hlk
  have hs_re_ge : α₀ * (k : ℝ) + μ.re ≤ s.re := by
    have hre : s.re = μ.re + ν₁.re * (l : ℝ) + ν₂.re * ((k - l : ℕ) : ℝ) := by simp [s]
    have h1 : α₀ * (l : ℝ) ≤ ν₁.re * (l : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg l)
    have h2 : α₀ * ((k - l : ℕ) : ℝ) ≤ ν₂.re * ((k - l : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg (k - l))
    rw [hre]; nlinarith [hlk_cast]
  have hs_pos : 0 < s.re := by linarith
  have hnorm1 : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  have harg : |s.arg| ≤ π - π / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_pos)]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖s‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have hsn_le : ‖s‖ ≤ (M + ‖μ‖ + 1) * (k : ℝ) := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1 : ‖ν₁‖ * (l : ℝ) ≤ M * (l : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg l)
    have h2 : ‖ν₂‖ * ((k - l : ℕ) : ℝ) ≤ M * ((k - l : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg (k - l))
    calc ‖s‖ ≤ ‖μ + ν₁ * l‖ + ‖ν₂ * (k - l : ℕ)‖ := norm_add_le _ _
      _ ≤ ‖μ‖ + ‖ν₁ * l‖ + ‖ν₂ * (k - l : ℕ)‖ := by gcongr; exact norm_add_le _ _
      _ = ‖μ‖ + ‖ν₁‖ * (l : ℝ) + ‖ν₂‖ * ((k - l : ℕ) : ℝ) := by simp
      _ ≤ ‖μ‖ + M * (k : ℝ) := by nlinarith [hlk_cast]
      _ ≤ (M + ‖μ‖ + 1) * (k : ℝ) := by nlinarith [norm_nonneg μ]
  have him_arg : |s.im * s.arg| ≤ π * ‖s‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (Complex.abs_arg_le_pi _) (Complex.abs_im_le_norm _)
      (abs_nonneg _) Real.pi_nonneg
  have hlog_s : K / A ≤ Real.log ‖s‖ :=
    hlog.trans (Real.log_le_log (by linarith) (hs_re_ge.trans (Complex.re_le_norm s)))
  have hmain : K * (k : ℝ) ≤ (s.re - 1 / 2) * Real.log ‖s‖ := by
    calc K * (k : ℝ) = (K / A) * (A * (k : ℝ)) := by field_simp [hA.ne']
      _ ≤ Real.log ‖s‖ * (s.re - 1 / 2) :=
          mul_le_mul hlog_s (hre_lin.trans (by linarith)) (by positivity) (Real.log_nonneg hnorm1)
      _ = (s.re - 1 / 2) * Real.log ‖s‖ := mul_comm _ _
  have hlogG : (k : ℝ) * Real.log (2 * R + 2) ≤ Real.log ‖Complex.Gamma s‖ := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
      div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
    have hpi1 : (π + 1) * ‖s‖ ≤ ((π + 1) * (M + ‖μ‖ + 1)) * (k : ℝ) := by
      calc (π + 1) * ‖s‖ ≤ (π + 1) * ((M + ‖μ‖ + 1) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsn_le (by positivity)
        _ = ((π + 1) * (M + ‖μ‖ + 1)) * (k : ℝ) := (mul_assoc _ _ _).symm
    have hlow := (abs_le.mp hst).1
    have hre_le := Complex.re_le_norm s
    have hpi2 : π * ‖s‖ + s.re ≤ (π + 1) * ‖s‖ := by nlinarith
    dsimp only [K] at hmain
    have hmain' : ((π + 1) * (M + ‖μ‖ + 1)) * (k : ℝ) +
        (k : ℝ) * Real.log (2 * R + 2) + 4 * (k : ℝ) ≤ (s.re - 1 / 2) * Real.log ‖s‖ := by
      linear_combination hmain
    linarith [(abs_le.mp him_arg).1, (abs_le.mp him_arg).2]
  have hG_pos : 0 < ‖Complex.Gamma s‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hs_pos)
  rw [← Real.exp_log hG_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- When $\mathrm{Re}(\nu_1) > 0$ and $\mathrm{Re}(\nu_2) > 0$, the binomial Mittag-Leffler series
is absolutely summable (with norm inside the inner binomial sum). -/
theorem summable_norm_binomialMittagLeffler_term {ν₁ ν₂ : ℂ} (hν₁ : 0 < ν₁.re) (hν₂ : 0 < ν₂.re)
    (μ z₁ z₂ : ℂ) :
    Summable fun k : ℕ ↦ ∑ l ∈ Finset.range (k + 1),
      ‖((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
        Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖ := by
  let R : ℝ := ‖z₁‖ + ‖z₂‖
  have hR : 0 ≤ R := by positivity
  have hev : ∀ᶠ k : ℕ in atTop,
      (∑ l ∈ Finset.range (k + 1),
        ‖((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
          Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖) ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [eventually_pow_le_norm_Gamma_binomial hν₁ hν₂ μ hR] with k hk
    have hterm : ∀ l ∈ Finset.range (k + 1),
        ‖((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
          Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖ ≤
          (‖z₁‖ ^ l * ‖z₂‖ ^ (k - l) * (Nat.choose k l : ℝ)) / (2 * R + 2) ^ k := by
      intro l hl
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hG : (2 * R + 2) ^ k ≤ ‖Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖ := hk l hle
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      have hnum : (Nat.choose k l : ℝ) * ‖z₁‖ ^ l * ‖z₂‖ ^ (k - l) =
          ‖z₁‖ ^ l * ‖z₂‖ ^ (k - l) * (Nat.choose k l : ℝ) := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hG
    calc (∑ l ∈ Finset.range (k + 1),
            ‖((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
              Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖)
        ≤ ∑ l ∈ Finset.range (k + 1),
            (‖z₁‖ ^ l * ‖z₂‖ ^ (k - l) * (Nat.choose k l : ℝ)) / (2 * R + 2) ^ k :=
          Finset.sum_le_sum hterm
      _ = R ^ k / (2 * R + 2) ^ k := by rw [← Finset.sum_div, ← add_pow]
      _ = (R / (2 * R + 2)) ^ k := (div_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) k
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (summable_geometric_two.comp_injective (add_left_injective N))

/-- When $\mathrm{Re}(\nu_1) > 0$ and $\mathrm{Re}(\nu_2) > 0$, the defining series sums to
`Complex.binomialMittagLeffler`. -/
theorem hasSum_binomialMittagLeffler {ν₁ ν₂ : ℂ} (hν₁ : 0 < ν₁.re) (hν₂ : 0 < ν₂.re)
    (μ z₁ z₂ : ℂ) :
    HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.range (k + 1),
      ((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
        Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)))
      (binomialMittagLeffler ν₁ ν₂ μ z₁ z₂) := by
  have hs : Summable fun k : ℕ ↦ ‖∑ l ∈ Finset.range (k + 1),
      ((Nat.choose k l : ℂ) * z₁ ^ l * z₂ ^ (k - l)) /
        Complex.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sum_le _ _)
      (summable_norm_binomialMittagLeffler_term hν₁ hν₂ μ z₁ z₂)
  exact hs.of_norm.hasSum

private lemma ascPochhammer_eval_one_add_nat (r j : ℕ) :
    (ascPochhammer ℂ j).eval (1 + (r : ℂ)) =
      (Nat.choose (r + j) r : ℂ) * (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    have hnat : Nat.choose (r + j) r * (r + j + 1) = Nat.choose (r + (j + 1)) r * (j + 1) := by
      have h := Nat.add_one_mul_choose_eq (r + j) j
      rw [← Nat.choose_symm_add (a := r) (b := j),
        show r + j + 1 = r + (j + 1) by omega,
        ← Nat.choose_symm_add (a := r) (b := j + 1)] at h
      linarith
    have hcast : (Nat.choose (r + j) r : ℂ) * ((r : ℂ) + (j : ℂ) + 1) =
        (Nat.choose (r + (j + 1)) r : ℂ) * ((j : ℂ) + 1) := by
      exact_mod_cast hnat
    push_cast
    linear_combination (j.factorial : ℂ) * hcast

private def triangleEquivProd : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.1, x.1 - x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv x := by
    rcases x with ⟨k, ⟨l, hl⟩⟩
    have hadd : l + (k - l) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hl)
    refine Sigma.ext hadd ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl
  right_inv p := Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2)

/-- Prabhakar series representation of `Complex.binomialMittagLeffler` summing over the first index
$r$ and expressing the inner sum via `Complex.prabhakar`. -/
theorem binomialMittagLeffler_eq_tsum_prabhakar_left {ν₁ ν₂ : ℂ} (hν₁ : 0 < ν₁.re)
    (hν₂ : 0 < ν₂.re) (μ z₁ z₂ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ z₁ z₂ =
      ∑' r : ℕ, z₁ ^ r * prabhakar ν₂ (ν₁ * r + μ) (1 + r) z₂ := by
  let f : ℕ × ℕ → ℂ := fun p ↦
    ((Nat.choose (p.1 + p.2) p.1 : ℂ) * z₁ ^ p.1 * z₂ ^ p.2) /
      Complex.Gamma (μ + ν₁ * p.1 + ν₂ * p.2)
  have hnorm_sigma : Summable fun x : Σ k : ℕ, Fin (k + 1) ↦ ‖f (triangleEquivProd x)‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine (summable_norm_binomialMittagLeffler_term hν₁ hν₂ μ z₁ z₂).congr fun k ↦ ?_
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hadd : l.1 + (k - l.1) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp l.2)
    simp [f, triangleEquivProd, hadd]
  have hf_norm : Summable fun p : ℕ × ℕ ↦ ‖f p‖ :=
    triangleEquivProd.summable_iff.mp hnorm_sigma
  have hf : Summable f := hf_norm.of_norm
  have hsigma : Summable fun x : Σ k : ℕ, Fin (k + 1) ↦ f (triangleEquivProd x) :=
    triangleEquivProd.summable_iff.mpr hf
  have h1 : binomialMittagLeffler ν₁ ν₂ μ z₁ z₂ =
      ∑' x : Σ k : ℕ, Fin (k + 1), f (triangleEquivProd x) := by
    rw [hsigma.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), binomialMittagLeffler_def]
    congr 1; ext k
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hadd : l.1 + (k - l.1) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp l.2)
    simp [f, triangleEquivProd, hadd]
  rw [h1, triangleEquivProd.tsum_eq f, hf.tsum_prod' (fun r ↦ hf.comp_injective
    (Prod.mk_right_injective r))]
  congr 1; ext r
  rw [prabhakar_def, ← tsum_mul_left]
  congr 1; ext j
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [ascPochhammer_eval_one_add_nat]
  have harg : ν₂ * (j : ℂ) + (ν₁ * (r : ℂ) + μ) = μ + ν₁ * (r : ℂ) + ν₂ * (j : ℂ) := by ring
  rw [harg]
  dsimp only [f]
  field_simp [hfac]

/-- Prabhakar series representation of `Complex.binomialMittagLeffler` summing over the second
index $r$ and expressing the inner sum via `Complex.prabhakar`. -/
theorem binomialMittagLeffler_eq_tsum_prabhakar_right {ν₁ ν₂ : ℂ} (hν₁ : 0 < ν₁.re)
    (hν₂ : 0 < ν₂.re) (μ z₁ z₂ : ℂ) :
    binomialMittagLeffler ν₁ ν₂ μ z₁ z₂ =
      ∑' r : ℕ, z₂ ^ r * prabhakar ν₁ (ν₂ * r + μ) (1 + r) z₁ := by
  rw [binomialMittagLeffler_comm, binomialMittagLeffler_eq_tsum_prabhakar_left hν₂ hν₁]

end Complex

namespace Real

/-- For $\nu_1, \nu_2 > 0$, the real binomial Mittag-Leffler series sums to
`Real.binomialMittagLeffler`. -/
theorem hasSum_binomialMittagLeffler {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (μ x₁ x₂ : ℝ) :
    HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.range (k + 1),
      ((Nat.choose k l : ℝ) * x₁ ^ l * x₂ ^ (k - l)) /
        Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)))
      (binomialMittagLeffler ν₁ ν₂ μ x₁ x₂) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [Complex.ofReal_binomialMittagLeffler]
  exact (Complex.hasSum_binomialMittagLeffler (ν₁ := (ν₁ : ℂ)) (ν₂ := (ν₂ : ℂ))
    (by simpa using hν₁) (by simpa using hν₂) μ x₁ x₂).congr_fun
    (Complex.ofReal_binomialMittagLeffler_term ν₁ ν₂ μ x₁ x₂)

/-- Prabhakar series representation of `Real.binomialMittagLeffler` summing over the first index
$r$. -/
theorem binomialMittagLeffler_eq_tsum_prabhakar_left {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ x₁ x₂ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ =
      ∑' r : ℕ, x₁ ^ r * prabhakar ν₂ (ν₁ * r + μ) (1 + r) x₂ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_binomialMittagLeffler,
    Complex.binomialMittagLeffler_eq_tsum_prabhakar_left (ν₁ := (ν₁ : ℂ)) (ν₂ := (ν₂ : ℂ))
      (by simpa using hν₁) (by simpa using hν₂) μ x₁ x₂,
    Complex.ofReal_tsum]
  congr 1; ext r
  push_cast
  rfl

/-- Prabhakar series representation of `Real.binomialMittagLeffler` summing over the second index
$r$. -/
theorem binomialMittagLeffler_eq_tsum_prabhakar_right {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ x₁ x₂ : ℝ) :
    binomialMittagLeffler ν₁ ν₂ μ x₁ x₂ =
      ∑' r : ℕ, x₂ ^ r * prabhakar ν₁ (ν₂ * r + μ) (1 + r) x₁ := by
  rw [binomialMittagLeffler_comm, binomialMittagLeffler_eq_tsum_prabhakar_left hν₂ hν₁]

/-! ### Continuity and Fractional Power-Kernel Differentiation -/

private lemma real_div_Gamma_add_one (p : ℝ) : p / Real.Gamma (p + 1) = 1 / Real.Gamma p := by
  apply Complex.ofReal_injective
  have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (p : ℂ)
  rw [Complex.Gamma_ofReal, show (p : ℂ) + 1 = ((p + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal] at h
  push_cast
  simpa [div_eq_mul_inv] using h.symm

private lemma rpow_mul_binomialMittagLeffler_eq_tsum {ν₁ ν₂ x : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ a b : ℝ) (hx : 0 < x) :
    x ^ (μ - 1) * binomialMittagLeffler ν₁ ν₂ μ (a * x ^ ν₁) (b * x ^ ν₂) =
      ∑' k : ℕ, ∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) /
          Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))) *
          x ^ (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ)) := by
  rw [← (hasSum_binomialMittagLeffler hν₁ hν₂ μ (a * x ^ ν₁) (b * x ^ ν₂)).tsum_eq,
    ← tsum_mul_left]
  congr 1; ext k
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : x ^ (μ - 1) * (x ^ ν₁) ^ l * (x ^ ν₂) ^ (k - l) =
      x ^ (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ)) := by
    rw [← Real.rpow_natCast (x ^ ν₁), ← Real.rpow_mul hx.le,
      ← Real.rpow_natCast (x ^ ν₂), ← Real.rpow_mul hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
  rw [mul_pow, mul_pow]
  calc x ^ (μ - 1) * ((Nat.choose k l : ℝ) * (a ^ l * (x ^ ν₁) ^ l) *
          (b ^ (k - l) * (x ^ ν₂) ^ (k - l)) / Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)))
      = ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) /
          Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))) *
          (x ^ (μ - 1) * (x ^ ν₁) ^ l * (x ^ ν₂) ^ (k - l)) := by ring
    _ = _ := by rw [hpow]

/-- Fractional power-kernel derivative on $(0, \infty)$: for $\nu_1, \nu_2 > 0$,
$\mu, a, b \in \mathbb{R}$, and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}x}\bigl[x^{\mu - 1} E_{(\nu_1, \nu_2), \mu}(a x^{\nu_1},
b x^{\nu_2})\bigr]_{x = t} = t^{\mu - 2} E_{(\nu_1, \nu_2), \mu - 1}(a t^{\nu_1},
b t^{\nu_2})$. -/
theorem hasDerivAt_rpow_mul_binomialMittagLeffler {ν₁ ν₂ t : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ a b : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun x : ℝ ↦ x ^ (μ - 1) * binomialMittagLeffler ν₁ ν₂ μ (a * x ^ ν₁) (b * x ^ ν₂))
      (t ^ (μ - 2) * binomialMittagLeffler ν₁ ν₂ (μ - 1) (a * t ^ ν₁) (b * t ^ ν₂)) t := by
  let f : ℕ → ℝ → ℝ := fun k x ↦ ∑ l ∈ Finset.range (k + 1),
    ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) /
      Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))) *
      x ^ (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ))
  let f' : ℕ → ℝ → ℝ := fun k x ↦ ∑ l ∈ Finset.range (k + 1),
    ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) /
      Real.Gamma (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ))) *
      x ^ (μ - 2 + ν₁ * l + ν₂ * (k - l : ℕ))
  let C : ℝ := max ((t / 2) ^ (μ - 2)) ((2 * t) ^ (μ - 2))
  let u : ℕ → ℝ := fun k ↦ C * ∑ l ∈ Finset.range (k + 1),
    ‖((Nat.choose k l : ℂ) * ((|a| * (2 * t) ^ ν₁ : ℝ) : ℂ) ^ l *
        ((|b| * (2 * t) ^ ν₂ : ℝ) : ℂ) ^ (k - l)) /
      Complex.Gamma (((μ - 1 : ℝ) : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ))‖
  have hu : Summable u :=
    (Complex.summable_norm_binomialMittagLeffler_term (ν₁ := (ν₁ : ℂ)) (ν₂ := (ν₂ : ℂ))
      (by simpa using hν₁) (by simpa using hν₂) (μ - 1 : ℝ)
      (|a| * (2 * t) ^ ν₁ : ℝ) (|b| * (2 * t) ^ ν₂ : ℝ)).mul_left C
  have hderiv : ∀ k : ℕ, ∀ x ∈ Ioo (t / 2) (2 * t), HasDerivAt (f k) (f' k x) x := by
    intro k x hx
    have hx_pos : 0 < x := lt_trans (half_pos ht) hx.1
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    let p : ℝ := μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ)
    have hpow := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')).const_mul
      ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) / Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)))
    refine hpow.congr_deriv ?_
    have hp1 : μ + ν₁ * l + ν₂ * (k - l : ℕ) = p + 1 := by dsimp only [p]; ring
    have hp2 : p - 1 = μ - 2 + ν₁ * l + ν₂ * (k - l : ℕ) := by dsimp only [p]; ring
    have hG := real_div_Gamma_add_one p
    rw [hp1, hp2]
    have hmul : (Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) / Real.Gamma (p + 1) *
        (p * x ^ (μ - 2 + ν₁ * l + ν₂ * (k - l : ℕ))) =
        (Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) * (p / Real.Gamma (p + 1)) *
          x ^ (μ - 2 + ν₁ * l + ν₂ * (k - l : ℕ)) := by ring
    rw [hmul, hG]
    dsimp only [p]; ring
  have hbound : ∀ k : ℕ, ∀ x ∈ Ioo (t / 2) (2 * t), ‖f' k x‖ ≤ u k := by
    intro k x hx
    have hx_pos : 0 < x := lt_trans (half_pos ht) hx.1
    have hC_ge : x ^ (μ - 2) ≤ C := by
      rcases le_total 0 (μ - 2) with hge | hle
      · exact (Real.rpow_le_rpow hx_pos.le hx.2.le hge).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos ht) hx.1.le hle).trans (le_max_left _ _)
    have hx1 : x ^ ν₁ ≤ (2 * t) ^ ν₁ := Real.rpow_le_rpow hx_pos.le hx.2.le hν₁.le
    have hx2 : x ^ ν₂ ≤ (2 * t) ^ ν₂ := Real.rpow_le_rpow hx_pos.le hx.2.le hν₂.le
    dsimp only [f', u]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hxp : x ^ (μ - 2 + ν₁ * l + ν₂ * (k - l : ℕ)) =
        x ^ (μ - 2) * (x ^ ν₁) ^ l * (x ^ ν₂) ^ (k - l) := by
      rw [← Real.rpow_natCast (x ^ ν₁), ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_natCast (x ^ ν₂), ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    have hnorm_rhs :
        ‖((Nat.choose k l : ℂ) * ((|a| * (2 * t) ^ ν₁ : ℝ) : ℂ) ^ l *
            ((|b| * (2 * t) ^ ν₂ : ℝ) : ℂ) ^ (k - l)) /
          Complex.Gamma (((μ - 1 : ℝ) : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ))‖ =
        (Nat.choose k l : ℝ) * (|a| * (2 * t) ^ ν₁) ^ l * (|b| * (2 * t) ^ ν₂) ^ (k - l) /
          |Real.Gamma (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ))| := by
      have hG : Complex.Gamma (((μ - 1 : ℝ) : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ)) =
          (Real.Gamma (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ)) : ℂ) := by
        rw [← Complex.Gamma_ofReal]; push_cast; rfl
      have hna : 0 ≤ |a| * (2 * t) ^ ν₁ := mul_nonneg (abs_nonneg a) (by positivity)
      have hnb : 0 ≤ |b| * (2 * t) ^ ν₂ := mul_nonneg (abs_nonneg b) (by positivity)
      rw [hG, norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hna, abs_of_nonneg hnb]
    rw [hxp, hnorm_rhs, norm_mul, norm_div, norm_mul, norm_mul, Real.norm_natCast, norm_pow,
      norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hx_pos _)
        (pow_pos (Real.rpow_pos_of_pos hx_pos _) _))
        (pow_pos (Real.rpow_pos_of_pos hx_pos _) _)), mul_pow, mul_pow]
    have h1 : (Nat.choose k l : ℝ) * |a| ^ l * |b| ^ (k - l) /
          |Real.Gamma (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ))| *
          (x ^ (μ - 2) * (x ^ ν₁) ^ l * (x ^ ν₂) ^ (k - l)) =
        x ^ (μ - 2) * ((Nat.choose k l : ℝ) * (|a| ^ l * (x ^ ν₁) ^ l) *
          (|b| ^ (k - l) * (x ^ ν₂) ^ (k - l)) /
          |Real.Gamma (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ))|) := by ring
    rw [h1]
    have hC_nn : 0 ≤ C := le_trans (Real.rpow_pos_of_pos (half_pos ht) _).le (le_max_left _ _)
    gcongr
  have ht_mem : t ∈ Ioo (t / 2) (2 * t) := ⟨half_lt_self ht, by linarith⟩
  have hconv_t : Summable fun k : ℕ ↦ f k t := by
    have hs := (hasSum_binomialMittagLeffler hν₁ hν₂ μ (a * t ^ ν₁) (b * t ^ ν₂)).summable.mul_left
      (t ^ (μ - 1))
    refine hs.congr fun k ↦ ?_
    dsimp only [f]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow : t ^ (μ - 1) * (t ^ ν₁) ^ l * (t ^ ν₂) ^ (k - l) =
        t ^ (μ - 1 + ν₁ * l + ν₂ * (k - l : ℕ)) := by
      rw [← Real.rpow_natCast (t ^ ν₁), ← Real.rpow_mul ht.le,
        ← Real.rpow_natCast (t ^ ν₂), ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht, ← Real.rpow_add ht]
    rw [mul_pow, mul_pow]
    calc t ^ (μ - 1) * ((Nat.choose k l : ℝ) * (a ^ l * (t ^ ν₁) ^ l) *
            (b ^ (k - l) * (t ^ ν₂) ^ (k - l)) / Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)))
        = ((Nat.choose k l : ℝ) * a ^ l * b ^ (k - l) /
            Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))) *
            (t ^ (μ - 1) * (t ^ ν₁) ^ l * (t ^ ν₂) ^ (k - l)) := by ring
      _ = _ := by rw [hpow]
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k x hx ↦ hderiv k x hx) (fun k x hx ↦ hbound k x hx) ht_mem hconv_t ht_mem
  have htsum_eq : (∑' k : ℕ, f' k t) =
      t ^ (μ - 2) * binomialMittagLeffler ν₁ ν₂ (μ - 1) (a * t ^ ν₁) (b * t ^ ν₂) := by
    have h := rpow_mul_binomialMittagLeffler_eq_tsum hν₁ hν₂ (μ - 1) a b ht
    rw [show μ - 1 - 1 = μ - 2 by ring] at h
    exact h.symm
  rw [htsum_eq] at hd_tsum
  refine hd_tsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with x hx
  exact rpow_mul_binomialMittagLeffler_eq_tsum hν₁ hν₂ μ a b (lt_trans (half_pos ht) hx.1)

/-- Derivative of the $\mu = 1$ binomial Mittag-Leffler kernel on $(0, \infty)$: for
$\nu_1, \nu_2 > 0$ and $t > 0$, $\frac{\mathrm{d}}{\mathrm{d}x} E_{(\nu_1, \nu_2), 1}(a x^{\nu_1},
b x^{\nu_2})\bigr|_{x = t} = t^{-1} E_{(\nu_1, \nu_2), 0}(a t^{\nu_1}, b t^{\nu_2})$. -/
theorem hasDerivAt_binomialMittagLeffler_one {ν₁ ν₂ t : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (a b : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ binomialMittagLeffler ν₁ ν₂ 1 (a * x ^ ν₁) (b * x ^ ν₂))
      (t⁻¹ * binomialMittagLeffler ν₁ ν₂ 0 (a * t ^ ν₁) (b * t ^ ν₂)) t := by
  have hd := hasDerivAt_rpow_mul_binomialMittagLeffler hν₁ hν₂ 1 a b ht
  have hfun : (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) *
      binomialMittagLeffler ν₁ ν₂ 1 (a * x ^ ν₁) (b * x ^ ν₂)) =
      fun x : ℝ ↦ binomialMittagLeffler ν₁ ν₂ 1 (a * x ^ ν₁) (b * x ^ ν₂) := by
    ext x; rw [sub_self, Real.rpow_zero, one_mul]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, sub_self]

/-- Continuity of $x \mapsto x^{\mu - 1} E_{(\nu_1, \nu_2), \mu}(a x^{\nu_1}, b x^{\nu_2})$ on
$(0, \infty)$ for $\nu_1, \nu_2 > 0$. -/
theorem continuousOn_rpow_mul_binomialMittagLeffler {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ a b : ℝ) :
    ContinuousOn
      (fun x : ℝ ↦ x ^ (μ - 1) * binomialMittagLeffler ν₁ ν₂ μ (a * x ^ ν₁) (b * x ^ ν₂))
      (Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_rpow_mul_binomialMittagLeffler hν₁ hν₂ μ a b ht).continuousAt
    |>.continuousWithinAt

/-- Continuity of $x \mapsto E_{(\nu_1, \nu_2), \mu}(a x^{\nu_1}, b x^{\nu_2})$ on $[0, \infty)$
for $\nu_1, \nu_2 > 0$ and $\mu \in \mathbb{R}$. -/
theorem continuousOn_binomialMittagLeffler {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (μ a b : ℝ) :
    ContinuousOn (fun x : ℝ ↦ binomialMittagLeffler ν₁ ν₂ μ (a * x ^ ν₁) (b * x ^ ν₂))
      (Ici 0) := by
  intro x hx
  let T : ℝ := x + 1
  have hT : 0 < T := by dsimp only [T]; linarith [mem_Ici.mp hx]
  let g : ℕ → ℝ → ℝ := fun k y ↦ ∑ l ∈ Finset.range (k + 1),
    ((Nat.choose k l : ℝ) * (a * y ^ ν₁) ^ l * (b * y ^ ν₂) ^ (k - l)) /
      Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ))
  let u : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.range (k + 1),
    ‖((Nat.choose k l : ℂ) * ((|a| * T ^ ν₁ : ℝ) : ℂ) ^ l *
        ((|b| * T ^ ν₂ : ℝ) : ℂ) ^ (k - l)) /
      Complex.Gamma ((μ : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ))‖
  have hu : Summable u :=
    Complex.summable_norm_binomialMittagLeffler_term (ν₁ := (ν₁ : ℂ)) (ν₂ := (ν₂ : ℂ))
      (by simpa using hν₁) (by simpa using hν₂) (μ : ℂ) (|a| * T ^ ν₁ : ℝ) (|b| * T ^ ν₂ : ℝ)
  have hcont_g : ∀ k : ℕ, ContinuousOn (g k) (Icc 0 T) := fun k ↦
    continuousOn_finsetSum _ fun l _ ↦
      (((continuousOn_const.mul ((continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₁.le)).pow l)).mul
        ((continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν₂.le)).pow (k - l))).div_const _)
  have hbound : ∀ k : ℕ, ∀ y ∈ Icc 0 T, ‖g k y‖ ≤ u k := by
    intro k y hy
    dsimp only [g, u]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hy1 : |a * y ^ ν₁| ≤ |a| * T ^ ν₁ := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 hν₁.le) (abs_nonneg a)
    have hy2 : |b * y ^ ν₂| ≤ |b| * T ^ ν₂ := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 hν₂.le) (abs_nonneg b)
    have hG : Complex.Gamma ((μ : ℂ) + (ν₁ : ℂ) * l + (ν₂ : ℂ) * (k - l : ℕ)) =
        (Real.Gamma (μ + ν₁ * l + ν₂ * (k - l : ℕ)) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hna : 0 ≤ |a| * T ^ ν₁ := mul_nonneg (abs_nonneg a) (by positivity)
    have hnb : 0 ≤ |b| * T ^ ν₂ := mul_nonneg (abs_nonneg b) (by positivity)
    rw [hG, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow, norm_pow, norm_pow,
      Complex.norm_real, Complex.norm_real, Complex.norm_real]
    simp_rw [Real.norm_eq_abs]
    rw [abs_of_nonneg hna, abs_of_nonneg hnb]
    gcongr
  have htsum_cont : ContinuousOn (fun y : ℝ ↦ ∑' k : ℕ, g k y) (Icc 0 T) :=
    continuousOn_tsum hcont_g hu hbound
  have heq : (fun y : ℝ ↦ binomialMittagLeffler ν₁ ν₂ μ (a * y ^ ν₁) (b * y ^ ν₂)) =
      fun y : ℝ ↦ ∑' k : ℕ, g k y :=
    funext fun y ↦ (hasSum_binomialMittagLeffler hν₁ hν₂ μ (a * y ^ ν₁) (b * y ^ ν₂)).tsum_eq.symm
  rw [heq]
  have hmem : Icc 0 T ∈ 𝓝[Ici 0] x := by
    rw [mem_nhdsWithin]
    refine ⟨Iio T, isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
  exact (htsum_cont x ⟨hx, le_of_lt (lt_add_one x)⟩).mono_of_mem_nhdsWithin hmem

/-- Continuity of $x \mapsto E_{(\nu_1, \nu_2), 1}(a x^{\nu_1}, b x^{\nu_2})$ on $[0, \infty)$ for
$\nu_1, \nu_2 > 0$ (including right-continuity at $x = 0$ with value $1$). -/
theorem continuousOn_binomialMittagLeffler_one {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (a b : ℝ) :
    ContinuousOn (fun x : ℝ ↦ binomialMittagLeffler ν₁ ν₂ 1 (a * x ^ ν₁) (b * x ^ ν₂))
      (Ici 0) :=
  continuousOn_binomialMittagLeffler hν₁ hν₂ 1 a b

/-! ### Real Laplace Transforms -/

private noncomputable def bmlLaplaceTerm (α₁ α₂ β a₁ a₂ s : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-s * t) * (t ^ (β - 1) * ∑ l ∈ Finset.range (k + 1),
    ((Nat.choose k l : ℝ) * (a₁ * t ^ α₁) ^ l * (a₂ * t ^ α₂) ^ (k - l)) /
      Real.Gamma (β + α₁ * l + α₂ * (k - l : ℕ)))

private lemma bmlLaplaceTerm_eq_on {α₁ α₂ β a₁ a₂ s t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (k : ℕ) :
    bmlLaplaceTerm α₁ α₂ β a₁ a₂ s k t =
      ∑ l ∈ Finset.range (k + 1),
        ((Nat.choose k l : ℝ) * a₁ ^ l * a₂ ^ (k - l) /
          Real.Gamma (β + α₁ * l + α₂ * (k - l : ℕ))) *
          (t ^ (β + α₁ * l + α₂ * (k - l : ℕ) - 1) * Real.exp (-(s * t))) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  dsimp only [bmlLaplaceTerm]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : t ^ (β + α₁ * l + α₂ * (k - l : ℕ) - 1) =
      t ^ (β - 1) * (t ^ α₁) ^ l * (t ^ α₂) ^ (k - l) := by
    rw [← Real.rpow_natCast (t ^ α₁), ← Real.rpow_mul ht0.le,
      ← Real.rpow_natCast (t ^ α₂), ← Real.rpow_mul ht0.le,
      ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1; ring
  rw [mul_pow, mul_pow, hpow, neg_mul]; ring

private lemma integrableOn_rpow_mul_exp_neg_mul {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(s * t))) (Ioi 0) := by
  have hscale : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (s * t) ^ (p - 1)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (p - 1)) 0 hs).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hp)).congr_fun
      (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hscale.const_mul (s ^ (-(p - 1)))) (fun t ht ↦ ?_)
    measurableSet_Ioi
  have hs_c : s ^ (-(p - 1)) * s ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  rw [Real.mul_rpow hs.le (mem_Ioi.mp ht).le, neg_mul]
  linear_combination t ^ (p - 1) * Real.exp (-(s * t)) * hs_c

private lemma integrableOn_bmlLaplaceTerm {α₁ α₂ β s : ℝ} (a₁ a₂ : ℝ) (hs : 0 < s) (k : ℕ)
    (hpos : ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ)) :
    IntegrableOn (bmlLaplaceTerm α₁ α₂ β a₁ a₂ s k) (Ioi 0) := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ l ∈ Finset.range (k + 1),
      ((Nat.choose k l : ℝ) * a₁ ^ l * a₂ ^ (k - l) /
        Real.Gamma (β + α₁ * l + α₂ * (k - l : ℕ))) *
        (t ^ (β + α₁ * l + α₂ * (k - l : ℕ) - 1) * Real.exp (-(s * t)))) (Ioi 0) :=
    integrable_finsetSum _ fun l hl ↦
      (integrableOn_rpow_mul_exp_neg_mul (hpos l hl) hs).const_mul _
  exact hsum.congr_fun (fun t ht ↦ (bmlLaplaceTerm_eq_on ht k).symm) measurableSet_Ioi

private lemma integral_bmlLaplaceTerm {α₁ α₂ β s : ℝ} (a₁ a₂ : ℝ) (hs : 0 < s) (k : ℕ)
    (hpos : ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ)) :
    (∫ t in Ioi (0 : ℝ), bmlLaplaceTerm α₁ α₂ β a₁ a₂ s k t) =
      s ^ (-β) * (a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂)) ^ k := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ bmlLaplaceTerm_eq_on ht k,
    integral_finsetSum _ fun l hl ↦
      (integrableOn_rpow_mul_exp_neg_mul (hpos l hl) hs).const_mul _,
    add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hp : 0 < β + α₁ * l + α₂ * (k - l : ℕ) := hpos l hl
  have hG_ne : Real.Gamma (β + α₁ * l + α₂ * (k - l : ℕ)) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hs]
  have hspow : (1 / s) ^ (β + α₁ * l + α₂ * (k - l : ℕ)) =
      s ^ (-β) * (s ^ (-α₁)) ^ l * (s ^ (-α₂)) ^ (k - l) := by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
      ← Real.rpow_natCast (s ^ (-α₁)), ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast (s ^ (-α₂)), ← Real.rpow_mul hs.le,
      ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1; ring
  rw [hspow, mul_pow, mul_pow]
  field_simp [hG_ne]

private lemma norm_bmlLaplaceTerm_le {α₁ α₂ β a₁ a₂ s t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) (k : ℕ)
    (hpos : ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ)) :
    ‖bmlLaplaceTerm α₁ α₂ β a₁ a₂ s k t‖ ≤ bmlLaplaceTerm α₁ α₂ β |a₁| |a₂| s k t := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [bmlLaplaceTerm_eq_on ht k, bmlLaplaceTerm_eq_on ht k]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  have hG : 0 < Real.Gamma (β + α₁ * l + α₂ * (k - l : ℕ)) := Real.Gamma_pos_of_pos (hpos l hl)
  rw [norm_mul, norm_div, norm_mul, norm_mul, Real.norm_natCast, norm_pow, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hG,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _))]

private lemma integral_norm_bmlLaplaceTerm_le {α₁ α₂ β s : ℝ} (a₁ a₂ : ℝ) (hs : 0 < s) (k : ℕ)
    (hpos : ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ)) :
    (∫ t in Ioi (0 : ℝ), ‖bmlLaplaceTerm α₁ α₂ β a₁ a₂ s k t‖) ≤
      s ^ (-β) * (|a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂)) ^ k := by
  rw [← integral_bmlLaplaceTerm |a₁| |a₂| hs k hpos]
  exact setIntegral_mono_on (integrableOn_bmlLaplaceTerm a₁ a₂ hs k hpos).norm
    (integrableOn_bmlLaplaceTerm |a₁| |a₂| hs k hpos) measurableSet_Ioi
    fun t ht ↦ norm_bmlLaplaceTerm_le ht k hpos

/-- Half-line integrability of the damped binomial Mittag-Leffler kernel for
$\alpha_1, \alpha_2, \beta > 0$ and $s > 0$ with $|a_1| s^{-\alpha_1} + |a_2| s^{-\alpha_2} < 1$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_binomialMittagLeffler {α₁ α₂ β a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (β - 1) * binomialMittagLeffler α₁ α₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂)))
      (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := bmlLaplaceTerm α₁ α₂ β a₁ a₂ s
  have hpos : ∀ k : ℕ, ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ) :=
    fun _ _ _ ↦ by positivity
  have hF_int : ∀ k : ℕ, Integrable (F k) μ :=
    fun k ↦ integrableOn_bmlLaplaceTerm a₁ a₂ hs k (hpos k)
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_norm_bmlLaplaceTerm_le a₁ a₂ hs k (hpos k))
      ((summable_geometric_of_lt_one (by positivity) hdom).mul_left (s ^ (-β)))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t ^ (β - 1) * binomialMittagLeffler α₁ α₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂))) μ :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_rpow_mul_binomialMittagLeffler hα₁ hα₂ β a₁ a₂)).aestronglyMeasurable
      measurableSet_Ioi
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖Real.exp (-s * t) *
        (t ^ (β - 1) * binomialMittagLeffler α₁ α₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂))‖ₑ) ≤ᵐ[μ]
      fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, bmlLaplaceTerm]
    rw [← (hasSum_binomialMittagLeffler hα₁ hα₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂)).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun k ↦ F k t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

private lemma integral_exp_neg_mul_rpow_mul_binomialMittagLeffler {α₁ α₂ β a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (t ^ (β - 1) * binomialMittagLeffler α₁ α₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂))) =
      s ^ (-β) / (1 - a₁ * s ^ (-α₁) - a₂ * s ^ (-α₂)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := bmlLaplaceTerm α₁ α₂ β a₁ a₂ s
  have hpos : ∀ k : ℕ, ∀ l ∈ Finset.range (k + 1), 0 < β + α₁ * l + α₂ * (k - l : ℕ) :=
    fun _ _ _ ↦ by positivity
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_norm_bmlLaplaceTerm_le a₁ a₂ hs k (hpos k))
      ((summable_geometric_of_lt_one (by positivity) hdom).mul_left (s ^ (-β)))
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_bmlLaplaceTerm a₁ a₂ hs k (hpos k)) hsum_norm
  have hint_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      (t ^ (β - 1) * binomialMittagLeffler α₁ α₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂))) =
      ∫ t, (∑' k : ℕ, F k t) ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [F, bmlLaplaceTerm]
      rw [← (hasSum_binomialMittagLeffler hα₁ hα₂ β (a₁ * t ^ α₁) (a₂ * t ^ α₂)).tsum_eq,
        ← tsum_mul_left, ← tsum_mul_left]
  let r : ℝ := a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs]
    calc |a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂)|
        ≤ |a₁ * s ^ (-α₁)| + |a₂ * s ^ (-α₂)| := abs_add_le _ _
      _ = |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _),
            abs_of_pos (Real.rpow_pos_of_pos hs _)]
      _ < 1 := hdom
  have hgeom := (hasSum_geometric_of_norm_lt_one hr).mul_left (s ^ (-β))
  rw [funext fun k ↦ integral_bmlLaplaceTerm a₁ a₂ hs k (hpos k)] at htsum
  rw [hint_eq, htsum.unique hgeom, ← div_eq_mul_inv]
  congr 1; dsimp only [r]; ring

private lemma bmlLaplaceTerm_zero_zero (α₁ α₂ a₁ a₂ s t : ℝ) :
    bmlLaplaceTerm α₁ α₂ 0 a₁ a₂ s 0 t = 0 := by
  simp [bmlLaplaceTerm]

private lemma pos_of_ne_zero_binomial {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {k l : ℕ} (hk : k ≠ 0) (hl : l ∈ Finset.range (k + 1)) :
    0 < (0 : ℝ) + α₁ * l + α₂ * (k - l : ℕ) := by
  have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rcases eq_or_ne l 0 with rfl | hl0
  · simp only [Nat.cast_zero, mul_zero, add_zero, Nat.sub_zero, zero_add]
    exact mul_pos hα₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  · have h1 : 0 < α₁ * (l : ℝ) := mul_pos hα₁ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl0))
    have h2 : 0 ≤ α₂ * ((k - l : ℕ) : ℝ) := by positivity
    linarith

/-- Half-line integrability of the damped singular kernel
$t \mapsto \mathrm{e}^{-s t} t^{-1} E_{(\alpha_1, \alpha_2), 0}(-a_1 t^{\alpha_1},
-a_2 t^{\alpha_2})$ for $\alpha_1, \alpha_2 > 0$ and $s > 0$ with
$|a_1| s^{-\alpha_1} + |a_2| s^{-\alpha_2} < 1$. -/
theorem integrableOn_exp_neg_mul_inv_mul_binomialMittagLeffler_zero {α₁ α₂ a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t⁻¹ * binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂)))
      (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℝ := bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have h0 : F 0 = fun _ ↦ 0 := funext fun t ↦ bmlLaplaceTerm_zero_zero α₁ α₂ (-a₁) (-a₂) s t
      rw [h0]; exact integrable_zero _ _ _
    · exact integrableOn_bmlLaplaceTerm (-a₁) (-a₂) hs k fun l hl ↦
        pos_of_ne_zero_binomial hα₁ hα₂ hk hl
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hdom)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [F, bmlLaplaceTerm_zero_zero]
    · simpa [Real.rpow_zero] using
        integral_norm_bmlLaplaceTerm_le (-a₁) (-a₂) hs k fun l hl ↦
          pos_of_ne_zero_binomial hα₁ hα₂ hk hl
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t) *
        (t⁻¹ * binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂))) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
      Continuous.continuousOn (by fun_prop)
    have hcont := hexp.mul (continuousOn_rpow_mul_binomialMittagLeffler hα₁ hα₂ 0 (-a₁) (-a₂))
    exact hcont.congr fun t _ ↦ by
      change Real.exp (-s * t) * (t⁻¹ * _) = Real.exp (-s * t) * (t ^ ((0 : ℝ) - 1) * _)
      rw [zero_sub, Real.rpow_neg_one]
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖Real.exp (-s * t) *
        (t⁻¹ * binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂))‖ₑ) ≤ᵐ[μ]
      fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, bmlLaplaceTerm]
    rw [← (hasSum_binomialMittagLeffler hα₁ hα₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂)).tsum_eq,
      ← Real.rpow_neg_one, ← zero_sub (1 : ℝ), ← tsum_mul_left, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun k ↦ F k t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ := by
    dsimp only [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

private lemma integral_exp_neg_mul_inv_mul_binomialMittagLeffler_zero {α₁ α₂ a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
        (t⁻¹ * binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂))) =
      (1 + a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂))⁻¹ - 1 := by
  have hF_int : ∀ k : ℕ, IntegrableOn (bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s k) (Ioi 0) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have h0 : bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s 0 = fun _ ↦ 0 :=
        funext fun t ↦ bmlLaplaceTerm_zero_zero α₁ α₂ (-a₁) (-a₂) s t
      rw [h0]; exact integrableOn_zero
    · exact integrableOn_bmlLaplaceTerm (-a₁) (-a₂) hs k fun l hl ↦
        pos_of_ne_zero_binomial hα₁ hα₂ hk hl
  have hsum_norm : Summable fun k : ℕ ↦
      ∫ t in Ioi (0 : ℝ), ‖bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s k t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by positivity) hdom)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [bmlLaplaceTerm_zero_zero]
    · simpa [Real.rpow_zero] using
        integral_norm_bmlLaplaceTerm_le (-a₁) (-a₂) hs k fun l hl ↦
          pos_of_ne_zero_binomial hα₁ hα₂ hk hl
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) *
      (t⁻¹ * binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂))) =
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ, bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s k t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [bmlLaplaceTerm]
      rw [← (hasSum_binomialMittagLeffler hα₁ hα₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂)).tsum_eq,
        ← Real.rpow_neg_one, ← zero_sub (1 : ℝ), ← tsum_mul_left, ← tsum_mul_left]
  let r : ℝ := (-a₁) * s ^ (-α₁) + (-a₂) * s ^ (-α₂)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs]
    calc |(-a₁) * s ^ (-α₁) + (-a₂) * s ^ (-α₂)|
        ≤ |(-a₁) * s ^ (-α₁)| + |(-a₂) * s ^ (-α₂)| := abs_add_le _ _
      _ = |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) := by
          rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs _),
            abs_of_pos (Real.rpow_pos_of_pos hs _)]
      _ < 1 := hdom
  have hterm_val : ∀ m : ℕ,
      (∫ t in Ioi (0 : ℝ), bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s (m + 1) t) = r ^ (m + 1) := by
    intro m
    have hm := integral_bmlLaplaceTerm (α₁ := α₁) (α₂ := α₂) (β := 0) (-a₁) (-a₂) hs (m + 1)
      fun l hl ↦ pos_of_ne_zero_binomial hα₁ hα₂ (Nat.succ_ne_zero m) hl
    rw [neg_zero, Real.rpow_zero, one_mul] at hm
    exact hm
  have htsum' : HasSum (fun m : ℕ ↦ r ^ (m + 1))
      (∫ t in Ioi (0 : ℝ), ∑' k : ℕ, bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s k t) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr htsum
    have h0 : (∫ t in Ioi (0 : ℝ), bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s 0 t) = 0 := by
      have hf0 : bmlLaplaceTerm α₁ α₂ 0 (-a₁) (-a₂) s 0 = fun _ ↦ 0 :=
        funext fun t ↦ bmlLaplaceTerm_zero_zero α₁ α₂ (-a₁) (-a₂) s t
      rw [hf0, integral_zero]
    rw [Finset.sum_range_one, h0, sub_zero] at h1
    exact h1.congr_fun fun m ↦ (hterm_val m).symm
  have hgeom : HasSum (fun m : ℕ ↦ r ^ (m + 1)) ((1 - r)⁻¹ - 1) := by
    have hg0 : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_norm_lt_one hr
    have hg1 : HasSum (fun m : ℕ ↦ r ^ (m + 1)) ((1 - r)⁻¹ - ∑ i ∈ Finset.range 1, r ^ i) :=
      (hasSum_nat_add_iff' 1).mpr hg0
    rw [Finset.sum_range_one, pow_zero] at hg1
    exact hg1
  rw [hint_eq, htsum'.unique hgeom]
  congr 2; dsimp only [r]; ring

end Real

namespace LaplaceTransform

/-- Unilateral real Laplace transform of the binomial Mittag-Leffler power kernel for
$\alpha_1, \alpha_2, \beta > 0$ and $s > 0$ with
$|a_1| s^{-\alpha_1} + |a_2| s^{-\alpha_2} < 1$. -/
theorem realLaplaceTransform_rpow_mul_binomialMittagLeffler {α₁ α₂ β a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ : 0 < β) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    realLaplaceTransform
      (fun t : ℝ ↦ t ^ (β - 1) * Real.binomialMittagLeffler α₁ α₂ β (-a₁ * t ^ α₁) (-a₂ * t ^ α₂))
      s = s ^ (-β) / (1 + a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂)) := by
  rw [realLaplaceTransform_def]
  have h := Real.integral_exp_neg_mul_rpow_mul_binomialMittagLeffler (a₁ := -a₁) (a₂ := -a₂)
    hα₁ hα₂ hβ hs (by simpa using hdom)
  rw [h]; congr 1; ring

/-- Unilateral real Laplace transform of the singular $\beta = 0$ binomial Mittag-Leffler kernel
$t \mapsto t^{-1} E_{(\alpha_1, \alpha_2), 0}(-a_1 t^{\alpha_1}, -a_2 t^{\alpha_2})$ for
$\alpha_1, \alpha_2 > 0$ and $s > 0$ with $|a_1| s^{-\alpha_1} + |a_2| s^{-\alpha_2} < 1$. -/
theorem realLaplaceTransform_inv_mul_binomialMittagLeffler_zero {α₁ α₂ a₁ a₂ s : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hs : 0 < s)
    (hdom : |a₁| * s ^ (-α₁) + |a₂| * s ^ (-α₂) < 1) :
    realLaplaceTransform
      (fun t : ℝ ↦ t⁻¹ * Real.binomialMittagLeffler α₁ α₂ 0 (-a₁ * t ^ α₁) (-a₂ * t ^ α₂)) s =
      (1 + a₁ * s ^ (-α₁) + a₂ * s ^ (-α₂))⁻¹ - 1 := by
  rw [realLaplaceTransform_def]
  exact Real.integral_exp_neg_mul_inv_mul_binomialMittagLeffler_zero hα₁ hα₂ hs hdom

end LaplaceTransform
