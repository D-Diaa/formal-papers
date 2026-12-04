/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Laplace Cap Moment Integrals and Variational Enclosure Extraction

Domain-agnostic asymptotic extraction and variational enclosure machinery for the
time-domain enclosure method in scalar parabolic/elliptic and coupled thermoelastic inverse
obstacle problems:
1. **Laplace cap moment integrals**
   $\mathcal{L}_j(R, \delta', \tau) =
     \int_{R - \delta'}^{R} (R - r)^j \mathrm{e}^{2\tau r}\,\mathrm{d}r$:
   nonnegativity, strict positivity, change of variables to $[0, \delta']$, exact
   integration-by-parts recurrence, closed forms for $j = 0, 1, 2$, sharp leading asymptotics
   $(2\tau)^{j+1}\mathrm{e}^{-2\tau R}\mathcal{L}_j(R,\delta',\tau) \to j!$, and eventual bounds.
2. **Logarithmic extraction and exponential threshold limits**: linear-$\tau$ and
   $\sqrt{\tau}$-scaled logarithmic extraction, exponential threshold dichotomy ($0$ vs.
   $\pm\infty$), eventual sign detection, and stability under subleading exponential remainders.
3. **Conductivity-jump predicates and abstract variational enclosure inequalities**:
   pointwise and almost-everywhere `HasNegativeConductivityJump`, `HasPositiveConductivityJump`,
   and `IsUniformlyEllipticOn` predicates; two-sided scalar variational enclosure bounds; and
   abstract thermoelastic $L^2$-coercivity and two-sided variational bounds.

## Main declarations
- `PaperLib.EnclosureMethod.laplaceCapIntegral`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_nonneg`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_pos`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_eq_exp_mul`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_succ`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_zero`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_one`,
  `PaperLib.EnclosureMethod.laplaceCapIntegral_two`,
  `PaperLib.EnclosureMethod.tendsto_laplaceCapIntegral_mul_pow`,
  `PaperLib.EnclosureMethod.eventually_lower_bound_laplaceCapIntegral`,
  `PaperLib.EnclosureMethod.eventually_upper_bound_laplaceCapIntegral`.
- `PaperLib.EnclosureMethod.tendsto_log_abs_div_tau_of_two_sided_exp_bounds`,
  `PaperLib.EnclosureMethod.tendsto_exp_mul_of_lt_threshold`,
  `PaperLib.EnclosureMethod.tendsto_exp_mul_atTop_of_gt_threshold`,
  `PaperLib.EnclosureMethod.tendsto_exp_mul_atBot_of_gt_threshold`,
  `PaperLib.EnclosureMethod.eventually_pos_of_lower_exp_bound`,
  `PaperLib.EnclosureMethod.eventually_neg_of_upper_exp_bound`,
  `PaperLib.EnclosureMethod.eventually_two_sided_bounds_of_perturbed`,
  `PaperLib.EnclosureMethod.eventually_two_sided_neg_bounds_of_perturbed`.
- `PaperLib.EnclosureMethod.tendsto_log_abs_div_sqrt_of_two_sided_exp_bounds`,
  `PaperLib.EnclosureMethod.tendsto_exp_sqrt_mul_of_lt_threshold`,
  `PaperLib.EnclosureMethod.tendsto_exp_sqrt_mul_atTop_of_gt_threshold`,
  `PaperLib.EnclosureMethod.tendsto_exp_sqrt_mul_atBot_of_gt_threshold`,
  `PaperLib.EnclosureMethod.eventually_pos_of_lower_sqrt_exp_bound`,
  `PaperLib.EnclosureMethod.eventually_neg_of_upper_sqrt_exp_bound`,
  `PaperLib.EnclosureMethod.eventually_two_sided_sqrt_bounds_of_perturbed`,
  `PaperLib.EnclosureMethod.eventually_two_sided_neg_sqrt_bounds_of_perturbed`.
- `PaperLib.EnclosureMethod.HasNegativeConductivityJump`,
  `PaperLib.EnclosureMethod.HasPositiveConductivityJump`,
  `PaperLib.EnclosureMethod.IsUniformlyEllipticOn`,
  `PaperLib.EnclosureMethod.HasNegativeConductivityJumpAE`,
  `PaperLib.EnclosureMethod.HasPositiveConductivityJumpAE`,
  `PaperLib.EnclosureMethod.IsUniformlyEllipticAE`,
  `PaperLib.EnclosureMethod.not_hasPositiveConductivityJump_of_hasNegative`,
  `PaperLib.EnclosureMethod.not_hasPositiveConductivityJumpAE_of_hasNegativeAE`.
- `PaperLib.EnclosureMethod.scalar_enclosure_upper_of_negative_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_lower_of_negative_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_lower_of_positive_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_upper_of_positive_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_two_sided_of_negative_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_two_sided_of_positive_jump`,
  `PaperLib.EnclosureMethod.scalar_enclosure_upper_of_negative_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_lower_of_negative_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_lower_of_positive_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_upper_of_positive_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_two_sided_of_negative_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_two_sided_of_positive_jump_ae`,
  `PaperLib.EnclosureMethod.scalar_enclosure_abs_upper_of_elliptic_ae`,
  `PaperLib.EnclosureMethod.thermoelastic_l2_coercivity_sum_le`,
  `PaperLib.EnclosureMethod.thermoelastic_weighted_l2_coercivity_le`,
  `PaperLib.EnclosureMethod.thermoelastic_enclosure_two_sided_bounds`,
  `PaperLib.EnclosureMethod.thermoelastic_enclosure_two_sided_bounds_of_ws0`.

## References
- V. Isakov, *Inverse Problems for Partial Differential Equations*, Applied Mathematical Sciences
  127, Springer, 1998. DOI: `10.1007/978-1-4899-0030-2`.
- M. Ikehata, *Reconstruction of the support function for inclusion from boundary measurements*,
  J. Inverse Ill-Posed Probl. 8 (2000), no. 4, 367–378. DOI: `10.1515/jiip.2000.8.4.367`.
- M. Ikehata, *An inverse source problem for the heat equation and the enclosure method*,
  Inverse Problems 23 (2006), no. 1, 183–202. DOI: `10.1088/0266-5611/23/1/009`.
- M. Ikehata and M. Kawashita, *The enclosure method for the heat equation*,
  Inverse Problems 25 (2009), no. 7, 075005. DOI: `10.1088/0266-5611/25/7/075005`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.EnclosureMethod

/-! ### 1. Laplace Cap Moment Integrals -/

/-- The $j$-th Laplace-type cap moment integral over $[R - \delta', R]$:
$\mathcal{L}_j(R, \delta', \tau) =
  \int_{R - \delta'}^{R} (R - r)^j \mathrm{e}^{2\tau r}\,\mathrm{d}r$. -/
def laplaceCapIntegral (R δ' τ : ℝ) (j : ℕ) : ℝ :=
  ∫ r in (R - δ')..R, (R - r) ^ j * Real.exp (2 * τ * r)

/-- Definitional unfolding of `laplaceCapIntegral`. -/
theorem laplaceCapIntegral_def (R δ' τ : ℝ) (j : ℕ) :
    laplaceCapIntegral R δ' τ j = ∫ r in (R - δ')..R, (R - r) ^ j * Real.exp (2 * τ * r) := by
  rfl

/-- The Laplace cap moment integral is nonnegative whenever `0 ≤ δ'`. -/
theorem laplaceCapIntegral_nonneg {R δ' τ : ℝ} (hδ' : 0 ≤ δ') (j : ℕ) :
    0 ≤ laplaceCapIntegral R δ' τ j := by
  rw [laplaceCapIntegral_def]
  refine intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ ?_
  have : 0 ≤ R - r := sub_nonneg.mpr hr.2
  positivity

/-- The Laplace cap moment integral is strictly positive whenever `0 < δ'`. -/
theorem laplaceCapIntegral_pos {R δ' τ : ℝ} (hδ' : 0 < δ') (j : ℕ) :
    0 < laplaceCapIntegral R δ' τ j := by
  rw [laplaceCapIntegral_def]
  have hcont : Continuous fun r : ℝ ↦ (R - r) ^ j * Real.exp (2 * τ * r) := by fun_prop
  refine intervalIntegral.integral_pos (by linarith) hcont.continuousOn
    (fun r hr ↦ by have : 0 ≤ R - r := sub_nonneg.mpr hr.2; positivity)
    ⟨R - δ' / 2, ⟨by linarith, by linarith⟩, by
      have : 0 < R - (R - δ' / 2) := by linarith
      positivity⟩

/-- Exact change of variables `u = R - r` factoring out `exp (2 * τ * R)`. -/
theorem laplaceCapIntegral_eq_exp_mul (R δ' τ : ℝ) (j : ℕ) :
    laplaceCapIntegral R δ' τ j =
      Real.exp (2 * τ * R) * ∫ u in (0 : ℝ)..δ', u ^ j * Real.exp (-(2 * τ) * u) := by
  rw [laplaceCapIntegral_def, ← intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ ↦ (R - r) ^ j * Real.exp (2 * τ * r)) R (a := 0) (b := δ')
  rw [sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [sub_sub_cancel]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_exp_two_mul_div (τ : ℝ) (hτ : τ ≠ 0) (r : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (2 * τ * x) / (2 * τ)) (Real.exp (2 * τ * r)) r := by
  have h1 : HasDerivAt (fun x ↦ 2 * τ * x) (2 * τ) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * τ)
  have h2τ : (2 * τ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hτ
  simpa [mul_div_cancel_right₀ _ h2τ] using h1.exp.div_const (2 * τ)

/-- Exact integration-by-parts recurrence for `laplaceCapIntegral` when `τ ≠ 0`. -/
theorem laplaceCapIntegral_succ {R δ' τ : ℝ} (hτ : τ ≠ 0) (j : ℕ) :
    laplaceCapIntegral R δ' τ (j + 1) =
      -(δ' ^ (j + 1) * Real.exp (2 * τ * (R - δ'))) / (2 * τ) +
        ((j + 1 : ℝ) / (2 * τ)) * laplaceCapIntegral R δ' τ j := by
  rw [laplaceCapIntegral_def, laplaceCapIntegral_def]
  have hu : ∀ r ∈ uIcc (R - δ') R,
      HasDerivAt (fun x ↦ (R - x) ^ (j + 1)) (-(j + 1 : ℝ) * (R - r) ^ j) r := fun r _ ↦ by
    have hsub : HasDerivAt (fun x ↦ R - x) (-1 : ℝ) r := by
      simpa using (hasDerivAt_id r).const_sub R
    convert hsub.pow (j + 1) using 1; push_cast; ring
  have hv : ∀ r ∈ uIcc (R - δ') R,
      HasDerivAt (fun x ↦ Real.exp (2 * τ * x) / (2 * τ)) (Real.exp (2 * τ * r)) r :=
    fun r _ ↦ hasDerivAt_exp_two_mul_div τ hτ r
  have hu' : IntervalIntegrable (fun x ↦ -(j + 1 : ℝ) * (R - x) ^ j) volume (R - δ') R :=
    (by fun_prop : Continuous fun x ↦ -(j + 1 : ℝ) * (R - x) ^ j).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun x ↦ Real.exp (2 * τ * x)) volume (R - δ') R :=
    (by fun_prop : Continuous fun x ↦ Real.exp (2 * τ * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
  have hcongr :
      ∫ x in (R - δ')..R, (-(j + 1 : ℝ) * (R - x) ^ j) * (Real.exp (2 * τ * x) / (2 * τ)) =
        -(((j + 1 : ℝ) / (2 * τ)) * ∫ x in (R - δ')..R, (R - x) ^ j * Real.exp (2 * τ * x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hcongr]; simp only [sub_self, zero_pow (Nat.succ_ne_zero j), zero_mul, sub_sub_cancel]; ring

/-- Closed form of the zeroth Laplace cap moment integral for `τ ≠ 0`. -/
theorem laplaceCapIntegral_zero {R δ' τ : ℝ} (hτ : τ ≠ 0) :
    laplaceCapIntegral R δ' τ 0 =
      (Real.exp (2 * τ * R) - Real.exp (2 * τ * (R - δ'))) / (2 * τ) := by
  rw [laplaceCapIntegral_def, intervalIntegral.integral_congr (fun r _ ↦ by simp :
      EqOn (fun r ↦ (R - r) ^ 0 * Real.exp (2 * τ * r)) (fun r ↦ Real.exp (2 * τ * r)) _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := R - δ') (b := R)
      (fun r _ ↦ hasDerivAt_exp_two_mul_div τ hτ r)
      ((by fun_prop : Continuous fun r ↦ Real.exp (2 * τ * r)).intervalIntegrable _ _), sub_div]

/-- Closed form of the first Laplace cap moment integral for `τ ≠ 0`. -/
theorem laplaceCapIntegral_one {R δ' τ : ℝ} (hτ : τ ≠ 0) :
    laplaceCapIntegral R δ' τ 1 =
      (Real.exp (2 * τ * R) - (1 + 2 * τ * δ') * Real.exp (2 * τ * (R - δ'))) / (2 * τ) ^ 2 := by
  rw [laplaceCapIntegral_succ hτ 0, laplaceCapIntegral_zero hτ]
  have h2τ : (2 * τ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hτ
  field_simp [h2τ]; ring

/-- Closed form of the second Laplace cap moment integral for `τ ≠ 0`. -/
theorem laplaceCapIntegral_two {R δ' τ : ℝ} (hτ : τ ≠ 0) :
    laplaceCapIntegral R δ' τ 2 =
      (2 * Real.exp (2 * τ * R) -
        (2 + 4 * τ * δ' + (2 * τ * δ') ^ 2) * Real.exp (2 * τ * (R - δ'))) / (2 * τ) ^ 3 := by
  rw [laplaceCapIntegral_succ hτ 1, laplaceCapIntegral_one hτ]
  have h2τ : (2 * τ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hτ
  field_simp [h2τ]; ring

private lemma tendsto_pow_mul_exp_neg_mul_atTop_zero (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ ↦ τ ^ n * Real.exp (-(b * τ))) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by rw [Real.rpow_natCast, neg_mul]

/-- Sharp leading asymptotic for the $j$-th Laplace cap moment integral:
$(2\tau)^{j+1} \mathrm{e}^{-2\tau R} \mathcal{L}_j(R, \delta', \tau) \to j!$
as $\tau \to \infty$. -/
theorem tendsto_laplaceCapIntegral_mul_pow {R δ' : ℝ} (hδ' : 0 < δ') (j : ℕ) :
    Tendsto (fun τ ↦ (2 * τ) ^ (j + 1) * Real.exp (-(2 * τ * R)) * laplaceCapIntegral R δ' τ j)
      atTop (𝓝 (Nat.factorial j : ℝ)) := by
  induction j with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one]
    have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-(2 * δ' * τ))) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_exp_neg_mul_atTop_zero 0 (by positivity : 0 < 2 * δ')
    refine (by simpa using tendsto_const_nhds.sub hexp :
        Tendsto (fun τ : ℝ ↦ 1 - Real.exp (-(2 * δ' * τ))) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [laplaceCapIntegral_zero hτ.ne']
    have h2τ : (2 * τ : ℝ) ≠ 0 := by positivity
    have hexp1 : Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * R) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * (R - δ')) =
        Real.exp (-(2 * δ' * τ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp1, ← hexp2]; field_simp [h2τ]; ring
  | succ j ih =>
    have hrem : Tendsto (fun τ : ℝ ↦ -(2 * δ') ^ (j + 1) * (τ ^ (j + 1) * Real.exp (-(2 * δ' * τ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_mul_atTop_zero (j + 1) (by positivity)).const_mul
        (-(2 * δ') ^ (j + 1))
    have hmain : Tendsto (fun τ : ℝ ↦ ((j + 1 : ℕ) : ℝ) *
        ((2 * τ) ^ (j + 1) * Real.exp (-(2 * τ * R)) * laplaceCapIntegral R δ' τ j))
        atTop (𝓝 ((Nat.factorial (j + 1) : ℕ) : ℝ)) := by
      simpa [Nat.factorial_succ, Nat.cast_mul] using ih.const_mul ((j + 1 : ℕ) : ℝ)
    have hsum := hrem.add hmain; rw [zero_add] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [laplaceCapIntegral_succ hτ.ne' j]
    have h2τ : (2 * τ : ℝ) ≠ 0 := by positivity
    have hexp : Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * (R - δ')) =
        Real.exp (-(2 * δ' * τ)) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp, mul_pow, pow_succ]; push_cast; field_simp [h2τ]; ring

/-- Explicit eventual lower bound on the $j$-th Laplace cap moment integral for `0 < δ'`. -/
theorem eventually_lower_bound_laplaceCapIntegral {R δ' : ℝ} (hδ' : 0 < δ') (j : ℕ) :
    ∀ᶠ τ in atTop, ((Nat.factorial j : ℝ) / 2) * Real.exp (2 * τ * R) / (2 * τ) ^ (j + 1) ≤
      laplaceCapIntegral R δ' τ j := by
  have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  filter_upwards [(tendsto_laplaceCapIntegral_mul_pow (R := R) hδ' j).eventually
    (Ici_mem_nhds (half_lt_self hfac)), eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 * τ) ^ (j + 1))]
  have hexp : Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * R) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (Nat.factorial j : ℝ) / 2 * Real.exp (2 * τ * R)
      ≤ (2 * τ) ^ (j + 1) * Real.exp (-(2 * τ * R)) * laplaceCapIntegral R δ' τ j *
          Real.exp (2 * τ * R) := mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le
    _ = laplaceCapIntegral R δ' τ j * (2 * τ) ^ (j + 1) *
          (Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * R)) := by ring
    _ = laplaceCapIntegral R δ' τ j * (2 * τ) ^ (j + 1) := by rw [hexp, mul_one]

/-- Explicit eventual upper bound on the $j$-th Laplace cap moment integral for `0 < δ'`. -/
theorem eventually_upper_bound_laplaceCapIntegral {R δ' : ℝ} (hδ' : 0 < δ') (j : ℕ) :
    ∀ᶠ τ in atTop, laplaceCapIntegral R δ' τ j ≤
      (2 * (Nat.factorial j : ℝ)) * Real.exp (2 * τ * R) / (2 * τ) ^ (j + 1) := by
  have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  filter_upwards [(tendsto_laplaceCapIntegral_mul_pow (R := R) hδ' j).eventually
    (Iic_mem_nhds (lt_two_mul_self hfac)), eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 * τ) ^ (j + 1))]
  have hexp : Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * R) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc laplaceCapIntegral R δ' τ j * (2 * τ) ^ (j + 1)
      = laplaceCapIntegral R δ' τ j * (2 * τ) ^ (j + 1) *
          (Real.exp (-(2 * τ * R)) * Real.exp (2 * τ * R)) := by rw [hexp, mul_one]
    _ = (2 * τ) ^ (j + 1) * Real.exp (-(2 * τ * R)) * laplaceCapIntegral R δ' τ j *
          Real.exp (2 * τ * R) := by ring
    _ ≤ (2 * (Nat.factorial j : ℝ)) * Real.exp (2 * τ * R) :=
        mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le

/-! ### 2. Enclosure Indicator Logarithmic Extraction and Threshold Limits -/

private lemma tendsto_log_div_self_atTop : Tendsto (fun τ : ℝ ↦ Real.log τ / τ) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp only [Real.rpow_one]

private lemma eventually_two_sided_of_perturbed_aux
    {I I_main φ ψ : ℝ → ℝ} {α β γ C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hφ : ∀ᶠ τ in atTop, 0 < φ τ)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * φ τ ≤ I_main τ)
    (h_hi : ∀ᶠ τ in atTop, I_main τ ≤ C₂ * τ ^ β * φ τ)
    (h_rem : ∀ᶠ τ in atTop, |I τ - I_main τ| ≤ C₃ * τ ^ γ * ψ τ)
    (h1 : Tendsto (fun τ : ℝ ↦ C₃ * (τ ^ (γ + α) * (ψ τ / φ τ))) atTop (𝓝 0))
    (h2 : Tendsto (fun τ : ℝ ↦ C₃ * (τ ^ (γ - β) * (ψ τ / φ τ))) atTop (𝓝 0)) :
    ∀ᶠ τ in atTop, (C₁ / 2) * τ ^ (-α) * φ τ ≤ I τ ∧ I τ ≤ (C₂ + 1) * τ ^ β * φ τ := by
  filter_upwards [hφ, h_lo, h_hi, h_rem, h1.eventually (Iic_mem_nhds (half_pos hC₁)),
    h2.eventually (Iic_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
    with τ hφp hlo hhi hrem hle1 hle2 hτpos
  have habs := abs_le.mp hrem
  have hpowα : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
  have hpowβ : 0 < τ ^ β := Real.rpow_pos_of_pos hτpos β
  have hrem_lo : C₃ * τ ^ γ * ψ τ ≤ (C₁ / 2) * τ ^ (-α) * φ τ := by
    have hpow : τ ^ (γ + α) * τ ^ (-α) = τ ^ γ := by rw [← Real.rpow_add hτpos]; congr 1; ring
    calc C₃ * τ ^ γ * ψ τ = C₃ * (τ ^ (γ + α) * τ ^ (-α)) * (ψ τ / φ τ * φ τ) := by
          rw [hpow, div_mul_cancel₀ _ hφp.ne']
      _ = C₃ * (τ ^ (γ + α) * (ψ τ / φ τ)) * (τ ^ (-α) * φ τ) := by ring
      _ ≤ (C₁ / 2) * (τ ^ (-α) * φ τ) := mul_le_mul_of_nonneg_right hle1 (mul_pos hpowα hφp).le
      _ = (C₁ / 2) * τ ^ (-α) * φ τ := by ring
  have hrem_hi : C₃ * τ ^ γ * ψ τ ≤ τ ^ β * φ τ := by
    have hpow : τ ^ (γ - β) * τ ^ β = τ ^ γ := by rw [← Real.rpow_add hτpos, sub_add_cancel]
    calc C₃ * τ ^ γ * ψ τ = C₃ * (τ ^ (γ - β) * τ ^ β) * (ψ τ / φ τ * φ τ) := by
          rw [hpow, div_mul_cancel₀ _ hφp.ne']
      _ = C₃ * (τ ^ (γ - β) * (ψ τ / φ τ)) * (τ ^ β * φ τ) := by ring
      _ ≤ 1 * (τ ^ β * φ τ) := mul_le_mul_of_nonneg_right hle2 (mul_pos hpowβ hφp).le
      _ = τ ^ β * φ τ := one_mul _
  constructor <;> linarith

/-! #### 2A. Linear-$\tau$ scale (wave and thermoelastic enclosure) -/

/-- Logarithmic extraction at linear-$\tau$ scale from two-sided polynomial-exponential bounds:
$\lim_{\tau \to \infty} \tau^{-1} \log |I(\tau)| = -2 c d$. -/
theorem tendsto_log_abs_div_tau_of_two_sided_exp_bounds
    {I : ℝ → ℝ} {c d α β C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ) ≤ |I τ|)
    (h_hi : ∀ᶠ τ in atTop, |I τ| ≤ C₂ * τ ^ β * Real.exp (-2 * c * d * τ)) :
    Tendsto (fun τ ↦ Real.log |I τ| / τ) atTop (𝓝 (-2 * c * d)) := by
  have h_lim (C p : ℝ) :
      Tendsto (fun τ : ℝ ↦ Real.log C / τ + p * (Real.log τ / τ) + (-2 * c * d))
        atTop (𝓝 (-2 * c * d)) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_id).add
      (tendsto_log_div_self_atTop.const_mul p)).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_lim C₁ (-α)) (h_lim C₂ β) ?_ ?_
  · filter_upwards [h_lo, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
    have hpow : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
    have hlog := Real.log_le_log (by positivity : 0 < C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ)) hτ
    rw [Real.log_mul (mul_pos hC₁ hpow).ne' (Real.exp_pos _).ne',
      Real.log_mul hC₁.ne' hpow.ne', Real.log_rpow hτpos, Real.log_exp] at hlog
    refine le_trans ?_ (div_le_div_of_nonneg_right hlog hτpos.le)
    have hτne : τ ≠ 0 := hτpos.ne'; field_simp [hτne]; ring_nf; exact le_rfl
  · filter_upwards [h_lo, h_hi, eventually_gt_atTop (0 : ℝ)] with τ hτlo hτhi hτpos
    have _hpow_lo : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
    have hpow_hi : 0 < τ ^ β := Real.rpow_pos_of_pos hτpos β
    have hlog := Real.log_le_log (lt_of_lt_of_le (by positivity) hτlo) hτhi
    rw [Real.log_mul (mul_pos hC₂ hpow_hi).ne' (Real.exp_pos _).ne',
      Real.log_mul hC₂.ne' hpow_hi.ne', Real.log_rpow hτpos, Real.log_exp] at hlog
    refine le_trans (div_le_div_of_nonneg_right hlog hτpos.le) ?_
    have hτne : τ ≠ 0 := hτpos.ne'; field_simp [hτne]; ring_nf; exact le_rfl

/-- Sub-threshold exponential decay at linear-$\tau$ scale: if $T < 2 c d$, then
$\mathrm{e}^{\tau T} I(\tau) \to 0$. -/
theorem tendsto_exp_mul_of_lt_threshold {I : ℝ → ℝ} {c d β C₂ T : ℝ}
    (h_hi : ∀ᶠ τ in atTop, |I τ| ≤ C₂ * τ ^ β * Real.exp (-2 * c * d * τ)) (hT : T < 2 * c * d) :
    Tendsto (fun τ ↦ Real.exp (τ * T) * I τ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun τ : ℝ ↦ C₂ * (τ ^ β * Real.exp (-(2 * c * d - T) * τ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β _ (sub_pos.mpr hT)).const_mul C₂
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h_hi] with τ hτ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (τ * T) * |I τ|
      ≤ Real.exp (τ * T) * (C₂ * τ ^ β * Real.exp (-2 * c * d * τ)) :=
        mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le
    _ = C₂ * (τ ^ β * (Real.exp (τ * T) * Real.exp (-2 * c * d * τ))) := by ring
    _ = C₂ * (τ ^ β * Real.exp (-(2 * c * d - T) * τ)) := by rw [← Real.exp_add]; congr 3; ring

/-- Super-threshold positive divergence at linear-$\tau$ scale: if $2 c d < T$ and $I(\tau)$
satisfies a positive exponential lower bound, then $\mathrm{e}^{\tau T} I(\tau) \to +\infty$. -/
theorem tendsto_exp_mul_atTop_of_gt_threshold {I : ℝ → ℝ} {c d α C₁ T : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ) ≤ I τ) (hT : 2 * c * d < T) :
    Tendsto (fun τ ↦ Real.exp (τ * T) * I τ) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_exp_mul_div_rpow_atTop α (T - 2 * c * d) (sub_pos.mpr hT)).const_mul_atTop hC₁)
  filter_upwards [h_lo, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  have hexp : Real.exp ((T - 2 * c * d) * τ) = Real.exp (τ * T) * Real.exp (-2 * c * d * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C₁ * (Real.exp ((T - 2 * c * d) * τ) / τ ^ α)
      = Real.exp (τ * T) * (C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ)) := by
        rw [Real.rpow_neg hτpos.le, div_eq_mul_inv, hexp]; ring
    _ ≤ Real.exp (τ * T) * I τ := mul_le_mul_of_nonneg_left hτ (Real.exp_pos _).le

/-- Super-threshold negative divergence at linear-$\tau$ scale: if $2 c d < T$ and $I(\tau)$
satisfies a negative exponential upper bound, then $\mathrm{e}^{\tau T} I(\tau) \to -\infty$. -/
theorem tendsto_exp_mul_atBot_of_gt_threshold {I : ℝ → ℝ} {c d α C₁ T : ℝ} (hC₁ : 0 < C₁)
    (h_hi : ∀ᶠ τ in atTop, I τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ)))
    (hT : 2 * c * d < T) : Tendsto (fun τ ↦ Real.exp (τ * T) * I τ) atTop atBot := by
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp
    (tendsto_exp_mul_atTop_of_gt_threshold hC₁ (h_hi.mono fun _ h ↦ le_neg.mp h) hT)

/-- Eventual strict positivity from a positive linear-$\tau$ exponential lower bound. -/
theorem eventually_pos_of_lower_exp_bound {I : ℝ → ℝ} {c d α C₁ : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ) ≤ I τ) :
    ∀ᶠ τ in atTop, 0 < I τ := by
  filter_upwards [h_lo, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  have : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
  exact lt_of_lt_of_le (by positivity) hτ

/-- Eventual strict negativity from a negative linear-$\tau$ exponential upper bound. -/
theorem eventually_neg_of_upper_exp_bound {I : ℝ → ℝ} {c d α C₁ : ℝ} (hC₁ : 0 < C₁)
    (h_hi : ∀ᶠ τ in atTop, I τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ))) :
    ∀ᶠ τ in atTop, I τ < 0 := by
  filter_upwards [h_hi, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  have : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
  have : 0 < C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ) := by positivity
  linarith

/-- Perturbation stability of positive two-sided linear-$\tau$ exponential bounds under a strictly
faster-decaying remainder ($2 c d < T_{\mathrm{rem}}$). -/
theorem eventually_two_sided_bounds_of_perturbed
    {I I_main : ℝ → ℝ} {c d α β γ C₁ C₂ C₃ T_rem : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ) ≤ I_main τ)
    (h_hi : ∀ᶠ τ in atTop, I_main τ ≤ C₂ * τ ^ β * Real.exp (-2 * c * d * τ))
    (h_rem : ∀ᶠ τ in atTop, |I τ - I_main τ| ≤ C₃ * τ ^ γ * Real.exp (-T_rem * τ))
    (hT : 2 * c * d < T_rem) :
    ∀ᶠ τ in atTop, (C₁ / 2) * τ ^ (-α) * Real.exp (-2 * c * d * τ) ≤ I τ ∧
      I τ ≤ (C₂ + 1) * τ ^ β * Real.exp (-2 * c * d * τ) := by
  have hδ : 0 < T_rem - 2 * c * d := sub_pos.mpr hT
  have hratio (τ : ℝ) : Real.exp (-T_rem * τ) / Real.exp (-2 * c * d * τ) =
      Real.exp (-(T_rem - 2 * c * d) * τ) := by rw [← Real.exp_sub]; congr 1; ring
  have hlim (p : ℝ) : Tendsto
      (fun τ : ℝ ↦ C₃ * (τ ^ p * (Real.exp (-T_rem * τ) / Real.exp (-2 * c * d * τ))))
      atTop (𝓝 0) :=
    (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p _ hδ).const_mul C₃ :
      Tendsto (fun τ : ℝ ↦ C₃ * (τ ^ p * Real.exp (-(T_rem - 2 * c * d) * τ)))
        atTop (𝓝 0)).congr fun τ ↦ by rw [← hratio τ]
  exact eventually_two_sided_of_perturbed_aux hC₁ (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    h_lo h_hi h_rem (hlim (γ + α)) (hlim (γ - β))

/-- Signed-negative dual of `eventually_two_sided_bounds_of_perturbed`. -/
theorem eventually_two_sided_neg_bounds_of_perturbed
    {I I_main : ℝ → ℝ} {c d α β γ C₁ C₂ C₃ T_rem : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, -(C₂ * τ ^ β * Real.exp (-2 * c * d * τ)) ≤ I_main τ)
    (h_hi : ∀ᶠ τ in atTop, I_main τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * c * d * τ)))
    (h_rem : ∀ᶠ τ in atTop, |I τ - I_main τ| ≤ C₃ * τ ^ γ * Real.exp (-T_rem * τ))
    (hT : 2 * c * d < T_rem) :
    ∀ᶠ τ in atTop, -((C₂ + 1) * τ ^ β * Real.exp (-2 * c * d * τ)) ≤ I τ ∧
      I τ ≤ -((C₁ / 2) * τ ^ (-α) * Real.exp (-2 * c * d * τ)) := by
  filter_upwards [eventually_two_sided_bounds_of_perturbed (I := fun τ ↦ -I τ)
    (I_main := fun τ ↦ -I_main τ) hC₁ (h_hi.mono fun _ h ↦ le_neg.mp h)
    (h_lo.mono fun _ h ↦ neg_le.mp h)
    (h_rem.mono fun τ h ↦ by rwa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]) hT] with τ ⟨h1, h2⟩
  exact ⟨neg_le.mp h2, le_neg.mp h1⟩

/-! #### 2B. Square-root-$\tau$ scale (parabolic / heat enclosure) -/

private lemma tendsto_sq_atTop : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ _ ↦ by simp

private lemma rpow_sq_eq {s : ℝ} (hs : 0 ≤ s) (p : ℝ) : (s ^ 2) ^ p = s ^ (2 * p) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]; norm_num

/-- Logarithmic extraction at $\sqrt{\tau}$-scale from two-sided parabolic exponential bounds:
$\lim_{\tau \to \infty} \tau^{-1/2} \log |I(\tau)| = -2 d$. -/
theorem tendsto_log_abs_div_sqrt_of_two_sided_exp_bounds
    {I : ℝ → ℝ} {d α β C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) ≤ |I τ|)
    (h_hi : ∀ᶠ τ in atTop, |I τ| ≤ C₂ * τ ^ β * Real.exp (-2 * d * Real.sqrt τ)) :
    Tendsto (fun τ ↦ Real.log |I τ| / Real.sqrt τ) atTop (𝓝 (-2 * d)) := by
  have hlo_s : ∀ᶠ s in atTop, C₁ * s ^ (-(2 * α)) * Real.exp (-2 * 1 * d * s) ≤ |I (s ^ 2)| := by
    filter_upwards [tendsto_sq_atTop.eventually h_lo, eventually_ge_atTop (0 : ℝ)] with s hs hs0
    simpa [Real.sqrt_sq hs0, rpow_sq_eq hs0 (-α), mul_neg] using hs
  have hhi_s : ∀ᶠ s in atTop, |I (s ^ 2)| ≤ C₂ * s ^ (2 * β) * Real.exp (-2 * 1 * d * s) := by
    filter_upwards [tendsto_sq_atTop.eventually h_hi, eventually_ge_atTop (0 : ℝ)] with s hs hs0
    simpa [Real.sqrt_sq hs0, rpow_sq_eq hs0 β] using hs
  have hlim_s := tendsto_log_abs_div_tau_of_two_sided_exp_bounds hC₁ hC₂ hlo_s hhi_s
  rw [mul_one] at hlim_s
  exact (hlim_s.comp Real.tendsto_sqrt_atTop).congr' <|
    (eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
      simp only [Function.comp_apply, Real.sq_sqrt hτ]

/-- Sub-threshold exponential decay at $\sqrt{\tau}$-scale: if $T < 2 d$, then
$\mathrm{e}^{\sqrt{\tau} T} I(\tau) \to 0$. -/
theorem tendsto_exp_sqrt_mul_of_lt_threshold {I : ℝ → ℝ} {d β C₂ T : ℝ}
    (h_hi : ∀ᶠ τ in atTop, |I τ| ≤ C₂ * τ ^ β * Real.exp (-2 * d * Real.sqrt τ)) (hT : T < 2 * d) :
    Tendsto (fun τ ↦ Real.exp (Real.sqrt τ * T) * I τ) atTop (𝓝 0) := by
  have hhi_s : ∀ᶠ s in atTop, |I (s ^ 2)| ≤ C₂ * s ^ (2 * β) * Real.exp (-2 * 1 * d * s) := by
    filter_upwards [tendsto_sq_atTop.eventually h_hi, eventually_ge_atTop (0 : ℝ)] with s hs hs0
    simpa [Real.sqrt_sq hs0, rpow_sq_eq hs0 β] using hs
  exact ((tendsto_exp_mul_of_lt_threshold (T := T) hhi_s (by linarith)).comp
    Real.tendsto_sqrt_atTop).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
        simp only [Function.comp_apply, Real.sq_sqrt hτ]

/-- Super-threshold positive divergence at $\sqrt{\tau}$-scale: if $2 d < T$ and $I(\tau)$
satisfies a positive $\sqrt{\tau}$-exponential lower bound, then
$\mathrm{e}^{\sqrt{\tau} T} I(\tau) \to +\infty$. -/
theorem tendsto_exp_sqrt_mul_atTop_of_gt_threshold {I : ℝ → ℝ} {d α C₁ T : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) ≤ I τ) (hT : 2 * d < T) :
    Tendsto (fun τ ↦ Real.exp (Real.sqrt τ * T) * I τ) atTop atTop := by
  have hlo_s : ∀ᶠ s in atTop, C₁ * s ^ (-(2 * α)) * Real.exp (-2 * 1 * d * s) ≤ I (s ^ 2) := by
    filter_upwards [tendsto_sq_atTop.eventually h_lo, eventually_ge_atTop (0 : ℝ)] with s hs hs0
    simpa [Real.sqrt_sq hs0, rpow_sq_eq hs0 (-α), mul_neg] using hs
  exact ((tendsto_exp_mul_atTop_of_gt_threshold (T := T) hC₁ hlo_s (by linarith)).comp
    Real.tendsto_sqrt_atTop).congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
        simp only [Function.comp_apply, Real.sq_sqrt hτ]

/-- Super-threshold negative divergence at $\sqrt{\tau}$-scale: if $2 d < T$ and $I(\tau)$
satisfies a negative $\sqrt{\tau}$-exponential upper bound, then
$\mathrm{e}^{\sqrt{\tau} T} I(\tau) \to -\infty$. -/
theorem tendsto_exp_sqrt_mul_atBot_of_gt_threshold {I : ℝ → ℝ} {d α C₁ T : ℝ} (hC₁ : 0 < C₁)
    (h_hi : ∀ᶠ τ in atTop, I τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ)))
    (hT : 2 * d < T) : Tendsto (fun τ ↦ Real.exp (Real.sqrt τ * T) * I τ) atTop atBot := by
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp
    (tendsto_exp_sqrt_mul_atTop_of_gt_threshold hC₁ (h_hi.mono fun _ h ↦ le_neg.mp h) hT)

/-- Eventual strict positivity from a positive $\sqrt{\tau}$-exponential lower bound. -/
theorem eventually_pos_of_lower_sqrt_exp_bound {I : ℝ → ℝ} {d α C₁ : ℝ} (hC₁ : 0 < C₁)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) ≤ I τ) :
    ∀ᶠ τ in atTop, 0 < I τ := by
  filter_upwards [h_lo, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  have : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
  exact lt_of_lt_of_le (by positivity) hτ

/-- Eventual strict negativity from a negative $\sqrt{\tau}$-exponential upper bound. -/
theorem eventually_neg_of_upper_sqrt_exp_bound {I : ℝ → ℝ} {d α C₁ : ℝ} (hC₁ : 0 < C₁)
    (h_hi : ∀ᶠ τ in atTop, I τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ))) :
    ∀ᶠ τ in atTop, I τ < 0 := by
  filter_upwards [h_hi, eventually_gt_atTop (0 : ℝ)] with τ hτ hτpos
  have : 0 < τ ^ (-α) := Real.rpow_pos_of_pos hτpos (-α)
  have : 0 < C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) := by positivity
  linarith

private lemma tendsto_rpow_mul_exp_sqrt_sub_linear_zero (p d : ℝ) {T_rem : ℝ} (hT : 0 < T_rem) :
    Tendsto (fun τ : ℝ ↦ τ ^ p * Real.exp (2 * d * Real.sqrt τ - T_rem * τ)) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦
      mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le) ?_
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (T_rem / 2) (half_pos hT))
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (4 * |d| / T_rem)),
    eventually_gt_atTop (0 : ℝ)] with τ hτs hτ
  have hmul : 4 * |d| ≤ T_rem * Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_left hτs hT.le; rwa [mul_div_cancel₀ _ hT.ne'] at this
  have h2d : 2 * d * Real.sqrt τ ≤ (T_rem / 2) * τ := calc
    2 * d * Real.sqrt τ ≤ (T_rem / 2) * Real.sqrt τ * Real.sqrt τ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self d]) (Real.sqrt_nonneg τ)
    _ = (T_rem / 2) * τ := by rw [mul_assoc, Real.mul_self_sqrt hτ.le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hτ.le _)

/-- Perturbation stability of positive two-sided $\sqrt{\tau}$-exponential bounds under a
linear-$\tau$ exponential remainder $O(\tau^\gamma \mathrm{e}^{-T_{\mathrm{rem}} \tau})$ for any
$T_{\mathrm{rem}} > 0$. -/
theorem eventually_two_sided_sqrt_bounds_of_perturbed
    {I I_main : ℝ → ℝ} {d α β γ C₁ C₂ C₃ T_rem : ℝ} (hC₁ : 0 < C₁) (hT : 0 < T_rem)
    (h_lo : ∀ᶠ τ in atTop, C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) ≤ I_main τ)
    (h_hi : ∀ᶠ τ in atTop, I_main τ ≤ C₂ * τ ^ β * Real.exp (-2 * d * Real.sqrt τ))
    (h_rem : ∀ᶠ τ in atTop, |I τ - I_main τ| ≤ C₃ * τ ^ γ * Real.exp (-T_rem * τ)) :
    ∀ᶠ τ in atTop, (C₁ / 2) * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ) ≤ I τ ∧
      I τ ≤ (C₂ + 1) * τ ^ β * Real.exp (-2 * d * Real.sqrt τ) := by
  have hratio (τ : ℝ) : Real.exp (-T_rem * τ) / Real.exp (-2 * d * Real.sqrt τ) =
      Real.exp (2 * d * Real.sqrt τ - T_rem * τ) := by rw [← Real.exp_sub]; congr 1; ring
  have hlim (p : ℝ) : Tendsto
      (fun τ : ℝ ↦ C₃ * (τ ^ p * (Real.exp (-T_rem * τ) / Real.exp (-2 * d * Real.sqrt τ))))
      atTop (𝓝 0) :=
    (by simpa using (tendsto_rpow_mul_exp_sqrt_sub_linear_zero p d hT).const_mul C₃ :
      Tendsto (fun τ : ℝ ↦ C₃ * (τ ^ p * Real.exp (2 * d * Real.sqrt τ - T_rem * τ)))
        atTop (𝓝 0)).congr fun τ ↦ by rw [← hratio τ]
  exact eventually_two_sided_of_perturbed_aux hC₁ (Eventually.of_forall fun _ ↦ Real.exp_pos _)
    h_lo h_hi h_rem (hlim (γ + α)) (hlim (γ - β))

/-- Signed-negative dual of `eventually_two_sided_sqrt_bounds_of_perturbed`. -/
theorem eventually_two_sided_neg_sqrt_bounds_of_perturbed
    {I I_main : ℝ → ℝ} {d α β γ C₁ C₂ C₃ T_rem : ℝ} (hC₁ : 0 < C₁) (hT : 0 < T_rem)
    (h_lo : ∀ᶠ τ in atTop, -(C₂ * τ ^ β * Real.exp (-2 * d * Real.sqrt τ)) ≤ I_main τ)
    (h_hi : ∀ᶠ τ in atTop, I_main τ ≤ -(C₁ * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ)))
    (h_rem : ∀ᶠ τ in atTop, |I τ - I_main τ| ≤ C₃ * τ ^ γ * Real.exp (-T_rem * τ)) :
    ∀ᶠ τ in atTop, -((C₂ + 1) * τ ^ β * Real.exp (-2 * d * Real.sqrt τ)) ≤ I τ ∧
      I τ ≤ -((C₁ / 2) * τ ^ (-α) * Real.exp (-2 * d * Real.sqrt τ)) := by
  filter_upwards [eventually_two_sided_sqrt_bounds_of_perturbed (I := fun τ ↦ -I τ)
    (I_main := fun τ ↦ -I_main τ) hC₁ hT (h_hi.mono fun _ h ↦ le_neg.mp h)
    (h_lo.mono fun _ h ↦ neg_le.mp h)
    (h_rem.mono fun τ h ↦ by rwa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm])] with τ ⟨h1, h2⟩
  exact ⟨neg_le.mp h2, le_neg.mp h1⟩

/-! ### 3. Conductivity-Jump Predicates and Variational Enclosure Inequalities -/

section ConductivityPredicates

variable {α : Type*}

/-- Uniform negative conductivity jump on an inclusion `D`: `∃ c > 0, ∀ x ∈ D, h x ≤ -c`. -/
def HasNegativeConductivityJump (D : Set α) (h : α → ℝ) : Prop := ∃ c > 0, ∀ x ∈ D, h x ≤ -c

/-- Uniform positive conductivity jump on an inclusion `D`: `∃ c > 0, ∀ x ∈ D, c ≤ h x`. -/
def HasPositiveConductivityJump (D : Set α) (h : α → ℝ) : Prop := ∃ c > 0, ∀ x ∈ D, c ≤ h x

/-- Uniform ellipticity of `γ` on `Ω`: `∃ c₀ c₁, 0 < c₀ ∧ ∀ x ∈ Ω, c₀ ≤ γ x ∧ γ x ≤ c₁`. -/
def IsUniformlyEllipticOn (Ω : Set α) (γ : α → ℝ) : Prop :=
  ∃ c₀ c₁, 0 < c₀ ∧ ∀ x ∈ Ω, c₀ ≤ γ x ∧ γ x ≤ c₁

/-- Definitional characterization of `HasNegativeConductivityJump`. -/
theorem hasNegativeConductivityJump_iff {D : Set α} {h : α → ℝ} :
    HasNegativeConductivityJump D h ↔ ∃ c > 0, ∀ x ∈ D, h x ≤ -c := Iff.rfl

/-- Definitional characterization of `HasPositiveConductivityJump`. -/
theorem hasPositiveConductivityJump_iff {D : Set α} {h : α → ℝ} :
    HasPositiveConductivityJump D h ↔ ∃ c > 0, ∀ x ∈ D, c ≤ h x := Iff.rfl

/-- Definitional characterization of `IsUniformlyEllipticOn`. -/
theorem isUniformlyEllipticOn_iff {Ω : Set α} {γ : α → ℝ} :
    IsUniformlyEllipticOn Ω γ ↔ ∃ c₀ c₁, 0 < c₀ ∧ ∀ x ∈ Ω, c₀ ≤ γ x ∧ γ x ≤ c₁ := Iff.rfl

/-- A negative conductivity jump for `h` is equivalent to a positive jump for `-h`. -/
theorem hasNegativeConductivityJump_iff_hasPositiveConductivityJump_neg {D : Set α} {h : α → ℝ} :
    HasNegativeConductivityJump D h ↔ HasPositiveConductivityJump D (fun x ↦ -h x) :=
  ⟨fun ⟨c, hc, hh⟩ ↦ ⟨c, hc, fun x hx ↦ le_neg.mp (hh x hx)⟩,
   fun ⟨c, hc, hh⟩ ↦ ⟨c, hc, fun x hx ↦ le_neg.mp (hh x hx)⟩⟩

/-- Monotonicity of `HasNegativeConductivityJump` under set inclusion. -/
theorem HasNegativeConductivityJump.mono {D₁ D₂ : Set α} {h : α → ℝ} (hsub : D₁ ⊆ D₂) :
    HasNegativeConductivityJump D₂ h → HasNegativeConductivityJump D₁ h :=
  fun ⟨c, hc, hle⟩ ↦ ⟨c, hc, fun x hx ↦ hle x (hsub hx)⟩

/-- Monotonicity of `HasPositiveConductivityJump` under set inclusion. -/
theorem HasPositiveConductivityJump.mono {D₁ D₂ : Set α} {h : α → ℝ} (hsub : D₁ ⊆ D₂) :
    HasPositiveConductivityJump D₂ h → HasPositiveConductivityJump D₁ h :=
  fun ⟨c, hc, hle⟩ ↦ ⟨c, hc, fun x hx ↦ hle x (hsub hx)⟩

/-- Monotonicity of `IsUniformlyEllipticOn` under set inclusion. -/
theorem IsUniformlyEllipticOn.mono {Ω₁ Ω₂ : Set α} {γ : α → ℝ} (hsub : Ω₁ ⊆ Ω₂) :
    IsUniformlyEllipticOn Ω₂ γ → IsUniformlyEllipticOn Ω₁ γ :=
  fun ⟨c₀, c₁, hc₀, hbounds⟩ ↦ ⟨c₀, c₁, hc₀, fun x hx ↦ hbounds x (hsub hx)⟩

/-- Negative and positive conductivity jumps are mutually exclusive on any nonempty inclusion. -/
theorem not_hasPositiveConductivityJump_of_hasNegative {D : Set α} {h : α → ℝ}
    (hD : D.Nonempty) (hneg : HasNegativeConductivityJump D h) :
    ¬ HasPositiveConductivityJump D h := fun ⟨_, _, hpos⟩ ↦ by
  obtain ⟨_, _, hle⟩ := hneg; obtain ⟨x, hx⟩ := hD; linarith [hle x hx, hpos x hx]

/-- Any nontrivial type admits a nonempty set and function with a negative conductivity jump. -/
theorem exists_hasNegativeConductivityJump [Nontrivial α] :
    ∃ (D : Set α) (h : α → ℝ), D.Nonempty ∧ HasNegativeConductivityJump D h :=
  ⟨Set.univ, fun _ ↦ -1, Set.univ_nonempty, 1, one_pos, fun _ _ ↦ le_rfl⟩

/-- Any nontrivial type admits a nonempty set and function with a positive conductivity jump. -/
theorem exists_hasPositiveConductivityJump [Nontrivial α] :
    ∃ (D : Set α) (h : α → ℝ), D.Nonempty ∧ HasPositiveConductivityJump D h :=
  ⟨Set.univ, fun _ ↦ 1, Set.univ_nonempty, 1, one_pos, fun _ _ ↦ le_rfl⟩

/-- The zero contrast does not have a negative conductivity jump on a nonempty set. -/
theorem not_hasNegativeConductivityJump_of_zero {D : Set α} (hD : D.Nonempty) :
    ¬ HasNegativeConductivityJump D (fun _ ↦ 0) :=
  fun ⟨_, _, hle⟩ ↦ by obtain ⟨x, hx⟩ := hD; linarith [hle x hx]

/-- The zero contrast does not have a positive conductivity jump on a nonempty set. -/
theorem not_hasPositiveConductivityJump_of_zero {D : Set α} (hD : D.Nonempty) :
    ¬ HasPositiveConductivityJump D (fun _ ↦ 0) :=
  fun ⟨_, _, hle⟩ ↦ by obtain ⟨x, hx⟩ := hD; linarith [hle x hx]

/-- Any nontrivial type admits a nonempty set and uniformly elliptic coefficient. -/
theorem exists_isUniformlyEllipticOn [Nontrivial α] :
    ∃ (Ω : Set α) (γ : α → ℝ), Ω.Nonempty ∧ IsUniformlyEllipticOn Ω γ :=
  ⟨Set.univ, fun _ ↦ 1, Set.univ_nonempty, 1, 1, one_pos, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- The zero coefficient is not uniformly elliptic on a nonempty set. -/
theorem not_isUniformlyEllipticOn_zero {Ω : Set α} (hΩ : Ω.Nonempty) :
    ¬ IsUniformlyEllipticOn Ω (fun _ ↦ 0) :=
  fun ⟨_, _, _, hbounds⟩ ↦ by obtain ⟨x, hx⟩ := hΩ; linarith [(hbounds x hx).1]

end ConductivityPredicates

section ConductivityPredicatesAE

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Almost-everywhere uniform negative conductivity jump on `D` with respect to `μ`:
`∃ c > 0, ∀ᵐ x ∂μ.restrict D, h x ≤ -c`. -/
def HasNegativeConductivityJumpAE (D : Set α) (h : α → ℝ) (μ : Measure α) : Prop :=
  ∃ c > 0, ∀ᵐ x ∂μ.restrict D, h x ≤ -c

/-- Almost-everywhere uniform positive conductivity jump on `D` with respect to `μ`:
`∃ c > 0, ∀ᵐ x ∂μ.restrict D, c ≤ h x`. -/
def HasPositiveConductivityJumpAE (D : Set α) (h : α → ℝ) (μ : Measure α) : Prop :=
  ∃ c > 0, ∀ᵐ x ∂μ.restrict D, c ≤ h x

/-- Almost-everywhere uniform ellipticity of `γ` on `Ω` with respect to `μ`:
`∃ c₀ c₁, 0 < c₀ ∧ ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ γ x ∧ γ x ≤ c₁`. -/
def IsUniformlyEllipticAE (Ω : Set α) (γ : α → ℝ) (μ : Measure α) : Prop :=
  ∃ c₀ c₁, 0 < c₀ ∧ ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ γ x ∧ γ x ≤ c₁

/-- Definitional characterization of `HasNegativeConductivityJumpAE`. -/
theorem hasNegativeConductivityJumpAE_iff {D : Set α} {h : α → ℝ} :
    HasNegativeConductivityJumpAE D h μ ↔ ∃ c > 0, ∀ᵐ x ∂μ.restrict D, h x ≤ -c := Iff.rfl

/-- Definitional characterization of `HasPositiveConductivityJumpAE`. -/
theorem hasPositiveConductivityJumpAE_iff {D : Set α} {h : α → ℝ} :
    HasPositiveConductivityJumpAE D h μ ↔ ∃ c > 0, ∀ᵐ x ∂μ.restrict D, c ≤ h x := Iff.rfl

/-- Definitional characterization of `IsUniformlyEllipticAE`. -/
theorem isUniformlyEllipticAE_iff {Ω : Set α} {γ : α → ℝ} :
    IsUniformlyEllipticAE Ω γ μ ↔
      ∃ c₀ c₁, 0 < c₀ ∧ ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ γ x ∧ γ x ≤ c₁ := Iff.rfl

/-- An almost-everywhere negative conductivity jump for `h` is equivalent to an almost-everywhere
positive jump for `-h`. -/
theorem hasNegativeConductivityJumpAE_iff_hasPositiveConductivityJumpAE_neg
    {D : Set α} {h : α → ℝ} :
    HasNegativeConductivityJumpAE D h μ ↔ HasPositiveConductivityJumpAE D (fun x ↦ -h x) μ := by
  constructor <;> rintro ⟨c, hc, hh⟩ <;> exact ⟨c, hc, hh.mono fun x hx ↦ le_neg.mp hx⟩

/-- A pointwise negative conductivity jump on a measurable set implies the almost-everywhere
negative jump. -/
theorem HasNegativeConductivityJump.ae {D : Set α} {h : α → ℝ} (hD : MeasurableSet D)
    (hneg : HasNegativeConductivityJump D h) : HasNegativeConductivityJumpAE D h μ :=
  let ⟨c, hc, hh⟩ := hneg; ⟨c, hc, ae_restrict_of_forall_mem hD hh⟩

/-- A pointwise positive conductivity jump on a measurable set implies the almost-everywhere
positive jump. -/
theorem HasPositiveConductivityJump.ae {D : Set α} {h : α → ℝ} (hD : MeasurableSet D)
    (hpos : HasPositiveConductivityJump D h) : HasPositiveConductivityJumpAE D h μ :=
  let ⟨c, hc, hh⟩ := hpos; ⟨c, hc, ae_restrict_of_forall_mem hD hh⟩

/-- Pointwise uniform ellipticity on a measurable set implies almost-everywhere uniform
ellipticity. -/
theorem IsUniformlyEllipticOn.ae {Ω : Set α} {γ : α → ℝ} (hΩ : MeasurableSet Ω)
    (hell : IsUniformlyEllipticOn Ω γ) : IsUniformlyEllipticAE Ω γ μ :=
  let ⟨c₀, c₁, hc₀, hbounds⟩ := hell; ⟨c₀, c₁, hc₀, ae_restrict_of_forall_mem hΩ hbounds⟩

/-- Monotonicity of `HasNegativeConductivityJumpAE` under set inclusion. -/
theorem HasNegativeConductivityJumpAE.mono {D₁ D₂ : Set α} {h : α → ℝ} (hsub : D₁ ⊆ D₂) :
    HasNegativeConductivityJumpAE D₂ h μ → HasNegativeConductivityJumpAE D₁ h μ :=
  fun ⟨c, hc, hle⟩ ↦ ⟨c, hc, hle.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩

/-- Monotonicity of `HasPositiveConductivityJumpAE` under set inclusion. -/
theorem HasPositiveConductivityJumpAE.mono {D₁ D₂ : Set α} {h : α → ℝ} (hsub : D₁ ⊆ D₂) :
    HasPositiveConductivityJumpAE D₂ h μ → HasPositiveConductivityJumpAE D₁ h μ :=
  fun ⟨c, hc, hle⟩ ↦ ⟨c, hc, hle.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩

/-- Monotonicity of `IsUniformlyEllipticAE` under set inclusion. -/
theorem IsUniformlyEllipticAE.mono {Ω₁ Ω₂ : Set α} {γ : α → ℝ} (hsub : Ω₁ ⊆ Ω₂) :
    IsUniformlyEllipticAE Ω₂ γ μ → IsUniformlyEllipticAE Ω₁ γ μ :=
  fun ⟨c₀, c₁, hc₀, hbounds⟩ ↦
    ⟨c₀, c₁, hc₀, hbounds.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩

/-- Almost-everywhere negative and positive conductivity jumps are mutually exclusive on any set
of positive measure. -/
theorem not_hasPositiveConductivityJumpAE_of_hasNegativeAE {D : Set α} {h : α → ℝ}
    (hμ : μ D ≠ 0) (hneg : HasNegativeConductivityJumpAE D h μ) :
    ¬ HasPositiveConductivityJumpAE D h μ := by
  intro ⟨c₂, hc₂, hge⟩
  obtain ⟨c₁, hc₁, hle⟩ := hneg
  have : (ae (μ.restrict D)).NeBot := ae_neBot.mpr (by rwa [ne_eq, Measure.restrict_eq_zero])
  obtain ⟨x, hx1, hx2⟩ := (hle.and hge).exists
  linarith

/-- The zero contrast does not have an almost-everywhere negative jump on a set of positive
measure. -/
theorem not_hasNegativeConductivityJumpAE_of_zero {D : Set α} (hμ : μ D ≠ 0) :
    ¬ HasNegativeConductivityJumpAE D (fun _ ↦ 0) μ := by
  intro ⟨c, hc, hle⟩
  have : (ae (μ.restrict D)).NeBot := ae_neBot.mpr (by rwa [ne_eq, Measure.restrict_eq_zero])
  obtain ⟨x, hx⟩ := hle.exists
  linarith

/-- The zero coefficient is not almost-everywhere uniformly elliptic on a set of positive
measure. -/
theorem not_isUniformlyEllipticAE_zero {Ω : Set α} (hμ : μ Ω ≠ 0) :
    ¬ IsUniformlyEllipticAE Ω (fun _ ↦ 0) μ := by
  intro ⟨c₀, _, hc₀, hbounds⟩
  have : (ae (μ.restrict Ω)).NeBot := ae_neBot.mpr (by rwa [ne_eq, Measure.restrict_eq_zero])
  obtain ⟨x, hx⟩ := hbounds.exists
  linarith [hx.1]

end ConductivityPredicatesAE

/-! #### 3A. Scalar Variational Enclosure Inequalities -/

section ScalarVariational

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Almost-everywhere upper scalar variational enclosure bound under `h ≤ -c`. -/
theorem scalar_enclosure_upper_of_negative_jump_ae {D : Set α} {h g : α → ℝ} {I E₁ R₁ c : ℝ}
    (h_id : I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁) (hE₁ : 0 ≤ E₁)
    (hg : ∀ᵐ x ∂μ.restrict D, 0 ≤ g x) (hh : ∀ᵐ x ∂μ.restrict D, h x ≤ -c)
    (hg_int : IntegrableOn g D μ) (hhg_int : IntegrableOn (fun x ↦ h x * g x) D μ) :
    I ≤ -c * (∫ x in D, g x ∂μ) + R₁ := by
  have hint := setIntegral_mono_ae_restrict hhg_int (hg_int.const_mul (-c))
    (by filter_upwards [hg, hh] with x hgx hhx; exact mul_le_mul_of_nonneg_right hhx hgx)
  rw [integral_const_mul] at hint; linarith

/-- Almost-everywhere lower scalar variational enclosure bound under `0 < c₀ ≤ 1 + h`. -/
theorem scalar_enclosure_lower_of_negative_jump_ae {D : Set α} {h g : α → ℝ} {I E₂ R₂ c₀ : ℝ}
    (h_id : I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂)
    (hE₂ : 0 ≤ E₂) (hc₀ : 0 < c₀) (hg : ∀ᵐ x ∂μ.restrict D, 0 ≤ g x)
    (h_ell : ∀ᵐ x ∂μ.restrict D, c₀ ≤ 1 + h x) (hg_int : IntegrableOn g D μ)
    (hhg_int : IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ) :
    (1 - 1 / c₀) * (∫ x in D, g x ∂μ) + R₂ ≤ I := by
  have hint := setIntegral_mono_ae_restrict (hg_int.const_mul (1 - 1 / c₀)) hhg_int (by
    filter_upwards [hg, h_ell] with x hgx h_ellx
    have h1h : 0 < 1 + h x := lt_of_lt_of_le hc₀ h_ellx
    have hratio : h x / (1 + h x) = 1 - 1 / (1 + h x) := by field_simp [h1h.ne']; ring
    exact mul_le_mul_of_nonneg_right
      (by rw [hratio]; linarith [one_div_le_one_div_of_le hc₀ h_ellx]) hgx)
  rw [integral_const_mul] at hint; linarith

/-- Almost-everywhere lower scalar variational enclosure bound under `0 < c ≤ h` and
`1 + h ≤ c₁`. -/
theorem scalar_enclosure_lower_of_positive_jump_ae {D : Set α} {h g : α → ℝ} {I E₂ R₂ c c₁ : ℝ}
    (h_id : I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂)
    (hE₂ : 0 ≤ E₂) (hc : 0 < c) (hg : ∀ᵐ x ∂μ.restrict D, 0 ≤ g x)
    (hh : ∀ᵐ x ∂μ.restrict D, c ≤ h x) (h_ub : ∀ᵐ x ∂μ.restrict D, 1 + h x ≤ c₁)
    (hg_int : IntegrableOn g D μ)
    (hhg_int : IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ) :
    (c / c₁) * (∫ x in D, g x ∂μ) + R₂ ≤ I := by
  have hint := setIntegral_mono_ae_restrict (hg_int.const_mul (c / c₁)) hhg_int (by
    filter_upwards [hg, hh, h_ub] with x hgx hhx h_ubx
    have h1h : 0 < 1 + h x := by linarith
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left hc.le h1h h_ubx).trans
        (div_le_div_of_nonneg_right hhx h1h.le)) hgx)
  rw [integral_const_mul] at hint; linarith

/-- Almost-everywhere upper scalar variational enclosure bound under `1 + h ≤ c₁`. -/
theorem scalar_enclosure_upper_of_positive_jump_ae {D : Set α} {h g : α → ℝ} {I E₁ R₁ c₁ : ℝ}
    (h_id : I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁) (hE₁ : 0 ≤ E₁)
    (hg : ∀ᵐ x ∂μ.restrict D, 0 ≤ g x) (h_ub : ∀ᵐ x ∂μ.restrict D, 1 + h x ≤ c₁)
    (hg_int : IntegrableOn g D μ) (hhg_int : IntegrableOn (fun x ↦ h x * g x) D μ) :
    I ≤ (c₁ - 1) * (∫ x in D, g x ∂μ) + R₁ := by
  have hint := setIntegral_mono_ae_restrict hhg_int (hg_int.const_mul (c₁ - 1)) (by
    filter_upwards [hg, h_ub] with x hgx h_ubx
    exact mul_le_mul_of_nonneg_right (by linarith) hgx)
  rw [integral_const_mul] at hint; linarith

/-- Uniform two-sided scalar enclosure bounds from `HasNegativeConductivityJumpAE` and
`IsUniformlyEllipticAE`. -/
theorem scalar_enclosure_two_sided_of_negative_jump_ae {D : Set α} {h : α → ℝ}
    (hneg : HasNegativeConductivityJumpAE D h μ)
    (hell : IsUniformlyEllipticAE D (fun x ↦ 1 + h x) μ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ (g : α → ℝ) (I E₁ E₂ R₁ R₂ : ℝ),
      I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁ →
      I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂ →
      0 ≤ E₁ → 0 ≤ E₂ → (∀ᵐ x ∂μ.restrict D, 0 ≤ g x) → IntegrableOn g D μ →
      IntegrableOn (fun x ↦ h x * g x) D μ →
      IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ →
      -c_hi * (∫ x in D, g x ∂μ) + R₂ ≤ I ∧ I ≤ -c_lo * (∫ x in D, g x ∂μ) + R₁ := by
  obtain ⟨c, hc, hh⟩ := hneg; obtain ⟨c₀, _, hc₀, hbounds⟩ := hell
  refine ⟨c, hc, max 1 (1 / c₀ - 1), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun g I E₁ E₂ R₁ R₂ h_id1 h_id2 hE₁ hE₂ hg hg_int hhg_int hhg_div_int ↦ ?_⟩
  have hup := scalar_enclosure_upper_of_negative_jump_ae h_id1 hE₁ hg hh hg_int hhg_int
  have hlo := scalar_enclosure_lower_of_negative_jump_ae h_id2 hE₂ hc₀ hg
    (hbounds.mono fun _ hx ↦ hx.1) hg_int hhg_div_int
  have hg_nonneg : 0 ≤ ∫ x in D, g x ∂μ := integral_nonneg_of_ae hg
  have hmax : -max 1 (1 / c₀ - 1) ≤ 1 - 1 / c₀ := by linarith [le_max_right (1 : ℝ) (1 / c₀ - 1)]
  exact ⟨by nlinarith, hup⟩

/-- Uniform two-sided scalar enclosure bounds from `HasPositiveConductivityJumpAE` and
`IsUniformlyEllipticAE`. -/
theorem scalar_enclosure_two_sided_of_positive_jump_ae {D : Set α} {h : α → ℝ}
    (hpos : HasPositiveConductivityJumpAE D h μ)
    (hell : IsUniformlyEllipticAE D (fun x ↦ 1 + h x) μ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ (g : α → ℝ) (I E₁ E₂ R₁ R₂ : ℝ),
      I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁ →
      I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂ →
      0 ≤ E₁ → 0 ≤ E₂ → (∀ᵐ x ∂μ.restrict D, 0 ≤ g x) → IntegrableOn g D μ →
      IntegrableOn (fun x ↦ h x * g x) D μ →
      IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ →
      c_lo * (∫ x in D, g x ∂μ) + R₂ ≤ I ∧ I ≤ c_hi * (∫ x in D, g x ∂μ) + R₁ := by
  obtain ⟨c, hc, hh⟩ := hpos; obtain ⟨_, c₁, _, hbounds⟩ := hell
  have hM : 0 < max (1 : ℝ) c₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨c / max 1 c₁, div_pos hc hM, max 1 (c₁ - 1), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun g I E₁ E₂ R₁ R₂ h_id1 h_id2 hE₁ hE₂ hg hg_int hhg_int hhg_div_int ↦ ?_⟩
  have hlo := scalar_enclosure_lower_of_positive_jump_ae (c₁ := max 1 c₁) h_id2 hE₂ hc hg hh
    (hbounds.mono fun _ hx ↦ hx.2.trans (le_max_right 1 c₁)) hg_int hhg_div_int
  have hup := scalar_enclosure_upper_of_positive_jump_ae h_id1 hE₁ hg
    (hbounds.mono fun _ hx ↦ hx.2) hg_int hhg_int
  have hg_nonneg : 0 ≤ ∫ x in D, g x ∂μ := integral_nonneg_of_ae hg
  have hmax : c₁ - 1 ≤ max 1 (c₁ - 1) := le_max_right _ _
  exact ⟨hlo, by nlinarith⟩

/-- Uniform absolute-value upper bound on `|I|` from `IsUniformlyEllipticAE` alone (requiring
neither a definite conductivity jump sign nor any lower geometric bound on `D`). -/
theorem scalar_enclosure_abs_upper_of_elliptic_ae {D : Set α} {h : α → ℝ}
    (hell : IsUniformlyEllipticAE D (fun x ↦ 1 + h x) μ) :
    ∃ c_hi > 0, ∀ (g : α → ℝ) (I E₁ E₂ R₁ R₂ : ℝ),
      I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁ →
      I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂ →
      0 ≤ E₁ → 0 ≤ E₂ → (∀ᵐ x ∂μ.restrict D, 0 ≤ g x) → IntegrableOn g D μ →
      IntegrableOn (fun x ↦ h x * g x) D μ →
      IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ →
      |I| ≤ c_hi * (∫ x in D, g x ∂μ) + max |R₁| |R₂| := by
  obtain ⟨c₀, c₁, hc₀, hbounds⟩ := hell
  set C : ℝ := max 1 (max (c₁ - 1) (1 / c₀ - 1))
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun g I E₁ E₂ R₁ R₂ h_id1 h_id2 hE₁ hE₂ hg hg_int hhg_int hhg_div_int ↦ ?_⟩
  have hup := scalar_enclosure_upper_of_positive_jump_ae h_id1 hE₁ hg
    (hbounds.mono fun _ hx ↦ hx.2) hg_int hhg_int
  have hlo := scalar_enclosure_lower_of_negative_jump_ae h_id2 hE₂ hc₀ hg
    (hbounds.mono fun _ hx ↦ hx.1) hg_int hhg_div_int
  have hg_nonneg : 0 ≤ ∫ x in D, g x ∂μ := integral_nonneg_of_ae hg
  have hC1 : c₁ - 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 1 / c₀ - 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  rw [abs_le]
  exact ⟨by
      linarith [mul_le_mul_of_nonneg_right hC2 hg_nonneg, neg_abs_le R₂, le_max_right |R₁| |R₂|],
    by linarith [mul_le_mul_of_nonneg_right hC1 hg_nonneg, le_abs_self R₁, le_max_left |R₁| |R₂|]⟩

/-- Upper scalar variational enclosure bound under a pointwise negative conductivity jump
`h ≤ -c`. -/
theorem scalar_enclosure_upper_of_negative_jump {D : Set α} {h g : α → ℝ} {I E₁ R₁ c : ℝ}
    (hD : MeasurableSet D) (h_id : I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁) (hE₁ : 0 ≤ E₁)
    (hg : ∀ x ∈ D, 0 ≤ g x) (hh : ∀ x ∈ D, h x ≤ -c)
    (hg_int : IntegrableOn g D μ) (hhg_int : IntegrableOn (fun x ↦ h x * g x) D μ) :
    I ≤ -c * (∫ x in D, g x ∂μ) + R₁ :=
  scalar_enclosure_upper_of_negative_jump_ae h_id hE₁ (ae_restrict_of_forall_mem hD hg)
    (ae_restrict_of_forall_mem hD hh) hg_int hhg_int

/-- Lower scalar variational enclosure bound under pointwise uniform ellipticity
`0 < c₀ ≤ 1 + h`. -/
theorem scalar_enclosure_lower_of_negative_jump {D : Set α} {h g : α → ℝ} {I E₂ R₂ c₀ : ℝ}
    (hD : MeasurableSet D) (h_id : I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂)
    (hE₂ : 0 ≤ E₂) (hc₀ : 0 < c₀) (hg : ∀ x ∈ D, 0 ≤ g x) (h_ell : ∀ x ∈ D, c₀ ≤ 1 + h x)
    (hg_int : IntegrableOn g D μ)
    (hhg_int : IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ) :
    (1 - 1 / c₀) * (∫ x in D, g x ∂μ) + R₂ ≤ I :=
  scalar_enclosure_lower_of_negative_jump_ae h_id hE₂ hc₀ (ae_restrict_of_forall_mem hD hg)
    (ae_restrict_of_forall_mem hD h_ell) hg_int hhg_int

/-- Lower scalar variational enclosure bound under pointwise `0 < c ≤ h` and `1 + h ≤ c₁`. -/
theorem scalar_enclosure_lower_of_positive_jump {D : Set α} {h g : α → ℝ} {I E₂ R₂ c c₁ : ℝ}
    (hD : MeasurableSet D) (h_id : I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂)
    (hE₂ : 0 ≤ E₂) (hc : 0 < c) (hg : ∀ x ∈ D, 0 ≤ g x)
    (hh : ∀ x ∈ D, c ≤ h x) (h_ub : ∀ x ∈ D, 1 + h x ≤ c₁)
    (hg_int : IntegrableOn g D μ)
    (hhg_int : IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ) :
    (c / c₁) * (∫ x in D, g x ∂μ) + R₂ ≤ I :=
  scalar_enclosure_lower_of_positive_jump_ae h_id hE₂ hc (ae_restrict_of_forall_mem hD hg)
    (ae_restrict_of_forall_mem hD hh) (ae_restrict_of_forall_mem hD h_ub) hg_int hhg_int

/-- Upper scalar variational enclosure bound under pointwise `1 + h ≤ c₁`. -/
theorem scalar_enclosure_upper_of_positive_jump {D : Set α} {h g : α → ℝ} {I E₁ R₁ c₁ : ℝ}
    (hD : MeasurableSet D) (h_id : I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁) (hE₁ : 0 ≤ E₁)
    (hg : ∀ x ∈ D, 0 ≤ g x) (h_ub : ∀ x ∈ D, 1 + h x ≤ c₁)
    (hg_int : IntegrableOn g D μ) (hhg_int : IntegrableOn (fun x ↦ h x * g x) D μ) :
    I ≤ (c₁ - 1) * (∫ x in D, g x ∂μ) + R₁ :=
  scalar_enclosure_upper_of_positive_jump_ae h_id hE₁ (ae_restrict_of_forall_mem hD hg)
    (ae_restrict_of_forall_mem hD h_ub) hg_int hhg_int

/-- Uniform two-sided scalar enclosure bounds from `HasNegativeConductivityJump` and
`IsUniformlyEllipticOn`. -/
theorem scalar_enclosure_two_sided_of_negative_jump {D : Set α} {h : α → ℝ} (hD : MeasurableSet D)
    (hneg : HasNegativeConductivityJump D h) (hell : IsUniformlyEllipticOn D (fun x ↦ 1 + h x)) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ (g : α → ℝ) (I E₁ E₂ R₁ R₂ : ℝ),
      I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁ →
      I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂ →
      0 ≤ E₁ → 0 ≤ E₂ → (∀ x ∈ D, 0 ≤ g x) → IntegrableOn g D μ →
      IntegrableOn (fun x ↦ h x * g x) D μ →
      IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ →
      -c_hi * (∫ x in D, g x ∂μ) + R₂ ≤ I ∧ I ≤ -c_lo * (∫ x in D, g x ∂μ) + R₁ := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, hbound⟩ :=
    scalar_enclosure_two_sided_of_negative_jump_ae (μ := μ) (hneg.ae hD) (hell.ae hD)
  exact ⟨c_lo, hc_lo, c_hi, hc_hi, fun g I E₁ E₂ R₁ R₂ h1 h2 hE₁ hE₂ hg ↦
    hbound g I E₁ E₂ R₁ R₂ h1 h2 hE₁ hE₂ (ae_restrict_of_forall_mem hD hg)⟩

/-- Uniform two-sided scalar enclosure bounds from `HasPositiveConductivityJump` and
`IsUniformlyEllipticOn`. -/
theorem scalar_enclosure_two_sided_of_positive_jump {D : Set α} {h : α → ℝ} (hD : MeasurableSet D)
    (hpos : HasPositiveConductivityJump D h) (hell : IsUniformlyEllipticOn D (fun x ↦ 1 + h x)) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ (g : α → ℝ) (I E₁ E₂ R₁ R₂ : ℝ),
      I = (∫ x in D, h x * g x ∂μ) - E₁ + R₁ →
      I = (∫ x in D, (h x / (1 + h x)) * g x ∂μ) + E₂ + R₂ →
      0 ≤ E₁ → 0 ≤ E₂ → (∀ x ∈ D, 0 ≤ g x) → IntegrableOn g D μ →
      IntegrableOn (fun x ↦ h x * g x) D μ →
      IntegrableOn (fun x ↦ (h x / (1 + h x)) * g x) D μ →
      c_lo * (∫ x in D, g x ∂μ) + R₂ ≤ I ∧ I ≤ c_hi * (∫ x in D, g x ∂μ) + R₁ := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, hbound⟩ :=
    scalar_enclosure_two_sided_of_positive_jump_ae (μ := μ) (hpos.ae hD) (hell.ae hD)
  exact ⟨c_lo, hc_lo, c_hi, hc_hi, fun g I E₁ E₂ R₁ R₂ h1 h2 hE₁ hE₂ hg ↦
    hbound g I E₁ E₂ R₁ R₂ h1 h2 hE₁ hE₂ (ae_restrict_of_forall_mem hD hg)⟩

end ScalarVariational

/-! #### 3B. Abstract Thermoelastic Energy Coercivity and Variational Bounds -/

/-- Weighted thermoelastic $L^2$-energy coercivity inequality absorbing a nonnegative weight `w`
onto the constant term so the energy absorption coefficient stays `1 / 2`. -/
theorem thermoelastic_weighted_l2_coercivity_le {ρ c θ₀ τ E e R_norm S_norm w : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hθ : 0 < θ₀) (hτ : 0 < τ) (hE : 0 ≤ E) (he : 0 ≤ e) (hw : 0 ≤ w)
    (hR : R_norm ≤ Real.sqrt E / (Real.sqrt ρ * τ))
    (hS : S_norm ≤ Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ))) :
    w * (R_norm + S_norm) ≤
      w ^ 2 * (1 / (ρ * τ ^ 2) + θ₀ / c) / 2 + (E + e / (θ₀ * τ)) / 2 := by
  have h1 : w * (Real.sqrt E / (Real.sqrt ρ * τ)) ≤ (w ^ 2 / (ρ * τ ^ 2) + E) / 2 := by
    have hsq := two_mul_le_add_sq (w / (Real.sqrt ρ * τ)) (Real.sqrt E)
    rw [div_pow, mul_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt hE] at hsq
    have : w * (Real.sqrt E / (Real.sqrt ρ * τ)) = (w / (Real.sqrt ρ * τ)) * Real.sqrt E := by ring
    linarith
  have h2 : w * (Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ))) ≤
      (w ^ 2 * (θ₀ / c) + e / (θ₀ * τ)) / 2 := by
    have hsq := two_mul_le_add_sq (w * Real.sqrt (θ₀ / c)) (Real.sqrt (e / (θ₀ * τ)))
    rw [mul_pow, Real.sq_sqrt (div_nonneg hθ.le hc.le),
      Real.sq_sqrt (div_nonneg he (mul_nonneg hθ.le hτ.le))] at hsq
    have : w * (Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ))) =
        (w * Real.sqrt (θ₀ / c)) * Real.sqrt (e / (θ₀ * τ)) := by ring
    linarith
  have hmul : w * (R_norm + S_norm) ≤ w * (Real.sqrt E / (Real.sqrt ρ * τ)) +
      w * (Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ))) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hR hS) hw
  have hsum : (w ^ 2 / (ρ * τ ^ 2) + E) / 2 + (w ^ 2 * (θ₀ / c) + e / (θ₀ * τ)) / 2 =
      w ^ 2 * (1 / (ρ * τ ^ 2) + θ₀ / c) / 2 + (E + e / (θ₀ * τ)) / 2 := by ring
  linarith

/-- Unweighted thermoelastic $L^2$-energy coercivity inequality (`w = 1` specialization). -/
theorem thermoelastic_l2_coercivity_sum_le {ρ c θ₀ τ E e R_norm S_norm : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hθ : 0 < θ₀) (hτ : 0 < τ) (hE : 0 ≤ E) (he : 0 ≤ e)
    (hR : R_norm ≤ Real.sqrt E / (Real.sqrt ρ * τ))
    (hS : S_norm ≤ Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ))) :
    R_norm + S_norm ≤ (1 / (ρ * τ ^ 2) + θ₀ / c) / 2 + (E + e / (θ₀ * τ)) / 2 := by
  simpa using thermoelastic_weighted_l2_coercivity_le hρ hc hθ hτ hE he zero_le_one hR hS

/-- Two-sided abstract thermoelastic enclosure bounds on `I` in terms of `J`, `W₀`, and
exponentially damped remainders. -/
theorem thermoelastic_enclosure_two_sided_bounds
    {ρ c θ₀ τ T C₀ C₁ I J E e W₀ R_norm S_norm : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hθ : 0 < θ₀) (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    (hE : 0 ≤ E) (he : 0 ≤ e)
    (hR : R_norm ≤ Real.sqrt E / (Real.sqrt ρ * τ))
    (hS : S_norm ≤ Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ)))
    (h_id : |I - (J + (E + e / (θ₀ * τ)))| ≤ C₀ * Real.exp (-τ * T) * (W₀ + R_norm + S_norm))
    (h_en : E + e / (θ₀ * τ) ≤ C₁ * (τ ^ 2 * J + τ ^ 2 * Real.exp (-2 * τ * T))) :
    J - C₀ * Real.exp (-τ * T) * W₀ -
        (C₀ ^ 2 / 2) * (1 / (ρ * τ ^ 2) + θ₀ / c) * Real.exp (-2 * τ * T) ≤ I ∧
      I ≤ (1 + (3 / 2) * C₁ * τ ^ 2) * J + C₀ * Real.exp (-τ * T) * W₀ +
        ((3 / 2) * C₁ * τ ^ 2 + (C₀ ^ 2 / 2) * (1 / (ρ * τ ^ 2) + θ₀ / c)) *
          Real.exp (-2 * τ * T) := by
  have hw : 0 ≤ C₀ * Real.exp (-τ * T) := mul_nonneg hC₀ (Real.exp_pos _).le
  have hcoerc := thermoelastic_weighted_l2_coercivity_le hρ hc hθ hτ hE he hw hR hS
  have hexp_sq : (C₀ * Real.exp (-τ * T)) ^ 2 = C₀ ^ 2 * Real.exp (-2 * τ * T) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [hexp_sq] at hcoerc
  have habs := abs_le.mp h_id
  have hsplit : C₀ * Real.exp (-τ * T) * (W₀ + R_norm + S_norm) =
      C₀ * Real.exp (-τ * T) * W₀ + C₀ * Real.exp (-τ * T) * (R_norm + S_norm) := by ring
  rw [hsplit] at habs
  have hEe_nonneg : 0 ≤ E + e / (θ₀ * τ) := add_nonneg hE (div_nonneg he (mul_pos hθ hτ).le)
  have _hcoeff_eq : C₀ ^ 2 * Real.exp (-2 * τ * T) * (1 / (ρ * τ ^ 2) + θ₀ / c) / 2 =
      (C₀ ^ 2 / 2) * (1 / (ρ * τ ^ 2) + θ₀ / c) * Real.exp (-2 * τ * T) := by ring
  constructor <;> linarith

/-- Two-sided thermoelastic enclosure bounds in terms of the leading shear-wave quantities
`N_s0` ($\|w_{s0}\|_{L^2(D)}^2$), `G_s0` ($\|\nabla w_{s0}\|_{L^2(D)}^2$), and `W_s0`
($\|w_{s0}\|_{L^2(\Omega)}$). -/
theorem thermoelastic_enclosure_two_sided_bounds_of_ws0
    {ρ c θ₀ τ T C₀ C₁ C_eps C_Jlo C_Jhi I J E e W₀ W_s0 N_s0 G_s0 R_norm S_norm : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hθ : 0 < θ₀) (hτ : 0 < τ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hE : 0 ≤ E) (he : 0 ≤ e)
    (hR : R_norm ≤ Real.sqrt E / (Real.sqrt ρ * τ))
    (hS : S_norm ≤ Real.sqrt (θ₀ / c) * Real.sqrt (e / (θ₀ * τ)))
    (h_id : |I - (J + (E + e / (θ₀ * τ)))| ≤ C₀ * Real.exp (-τ * T) * (W₀ + R_norm + S_norm))
    (h_en : E + e / (θ₀ * τ) ≤ C₁ * (τ ^ 2 * J + τ ^ 2 * Real.exp (-2 * τ * T)))
    (hW₀ : W₀ ≤ W_s0 + C_eps * τ⁻¹ * Real.exp (-τ * T))
    (hJ_lo : ρ * τ ^ 2 * N_s0 - C_Jlo * Real.exp (-2 * τ * T) ≤ J)
    (hJ_hi : J ≤ C_Jhi * (G_s0 + τ ^ 2 * N_s0 + Real.exp (-2 * τ * T))) :
    ρ * τ ^ 2 * N_s0 - C₀ * Real.exp (-τ * T) * W_s0 -
        (C_Jlo + C₀ * C_eps * τ⁻¹ + (C₀ ^ 2 / 2) * (1 / (ρ * τ ^ 2) + θ₀ / c)) *
          Real.exp (-2 * τ * T) ≤ I ∧
      I ≤ (1 + (3 / 2) * C₁ * τ ^ 2) * C_Jhi * (G_s0 + τ ^ 2 * N_s0) +
        C₀ * Real.exp (-τ * T) * W_s0 +
        ((1 + (3 / 2) * C₁ * τ ^ 2) * C_Jhi + C₀ * C_eps * τ⁻¹ +
          (3 / 2) * C₁ * τ ^ 2 + (C₀ ^ 2 / 2) * (1 / (ρ * τ ^ 2) + θ₀ / c)) *
          Real.exp (-2 * τ * T) := by
  obtain ⟨hlo, hhi⟩ :=
    thermoelastic_enclosure_two_sided_bounds hρ hc hθ hτ hC₀ hE he hR hS h_id h_en
  have hexp_mul : Real.exp (-τ * T) * Real.exp (-τ * T) = Real.exp (-2 * τ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hW_bound : C₀ * Real.exp (-τ * T) * W₀ ≤
      C₀ * Real.exp (-τ * T) * W_s0 + C₀ * C_eps * τ⁻¹ * Real.exp (-2 * τ * T) := calc
    C₀ * Real.exp (-τ * T) * W₀
        ≤ C₀ * Real.exp (-τ * T) * (W_s0 + C_eps * τ⁻¹ * Real.exp (-τ * T)) :=
          mul_le_mul_of_nonneg_left hW₀ (mul_nonneg hC₀ (Real.exp_pos _).le)
    _ = C₀ * Real.exp (-τ * T) * W_s0 +
          C₀ * C_eps * τ⁻¹ * (Real.exp (-τ * T) * Real.exp (-τ * T)) := by ring
    _ = C₀ * Real.exp (-τ * T) * W_s0 + C₀ * C_eps * τ⁻¹ * Real.exp (-2 * τ * T) := by rw [hexp_mul]
  have hJ_bound := mul_le_mul_of_nonneg_left hJ_hi (by positivity : 0 ≤ 1 + (3 / 2) * C₁ * τ ^ 2)
  constructor <;> linarith

end PaperLib.EnclosureMethod
