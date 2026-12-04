/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.SecondOrderTweedie

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Reverse Kernel Fourth-Moment Control and Second-Order Witnesses

This module establishes uniform fourth-moment bounds for the reverse Ornstein--Uhlenbeck (OU)
Markov kernel `PaperLib.ProbabilityTheory.ouReverseKernel (ouLaw P σ₀) σ u` under strong posterior
log-concavity, together with exact second-order Tweedie witnesses on `stdGaussian E` and
`Measure.dirac (0 : ℝ)`:

- `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_sub`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_pow_four_mul_exp_neg_mul_norm_sq`: scaled isotropic
  Gaussian normalizing and fourth-moment integrals.
- `PaperLib.ProbabilityTheory.integral_norm_sub_pow_four_ouReverseKernel_le`: uniform fourth-moment
  bound around the MAP/tilt minimizer $x^\star$ when $\|\nabla^2 \log q_P(y, \sigma_0)\| \le L < (1
  - \sigma^2) / \sigma^2$.
- `PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le` and
`PaperLib.ProbabilityTheory.integral_norm_sub_mean_pow_four_ouReverseKernel_le`: centering-free
pairwise and posterior-mean fourth-moment bounds with explicit factor $16$.
- `PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le_of_le` and
`PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le_sigma_pow_four`:
small-noise $O(\sigma^4)$ fourth-moment estimates when $2 L \sigma^2 \le (1 - \sigma^2)/2$ and
$\sigma^2 \le 1/2$.
- `PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_stdGaussian`,
  `PaperLib.ProbabilityTheory.secondOrderTweedie_stdGaussian_norm_sq`,
  `PaperLib.ProbabilityTheory.ouScore_ouLaw_stdGaussian`,
`PaperLib.ProbabilityTheory.ouSmoothedPDF_dirac_zero`,
`PaperLib.ProbabilityTheory.ouScore_dirac_zero`,
`PaperLib.ProbabilityTheory.ouLogHessian_dirac_zero`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_dirac_zero`,
`PaperLib.ProbabilityTheory.ouResidual_dirac_zero`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_dirac_zero`: exact second-order Tweedie
verifications on `stdGaussian E` and `Measure.dirac (0 : ℝ)`.

## Main declarations

- `PaperLib.ProbabilityTheory.integral_exp_neg_mul_norm_sq_sub`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_pow_four_mul_exp_neg_mul_norm_sq`.
- `PaperLib.ProbabilityTheory.integral_norm_sub_pow_four_ouReverseKernel_le`,
  `PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le`,
  `PaperLib.ProbabilityTheory.integral_norm_sub_mean_pow_four_ouReverseKernel_le`,
  `PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le_of_le`,
`PaperLib.ProbabilityTheory.integral_integral_norm_sub_pow_four_ouReverseKernel_le_sigma_pow_four`.
- `PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_stdGaussian`,
  `PaperLib.ProbabilityTheory.secondOrderTweedie_stdGaussian_norm_sq`,
  `PaperLib.ProbabilityTheory.secondOrderTweedie_dirac_zero`,
  `PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_dirac_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section ReverseKernelFourthMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_norm_pow_four_stdGaussian :
    ∫ z : E, ‖z‖ ^ 4 ∂(stdGaussian E) =
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) := by
  let d : ℕ := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm : Measurable (fun x : Fin d → ℝ ↦ ∑ i, x i • b i) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map hm.aemeasurable (by fun_prop)]
  have hnorm4 : (fun x : Fin d → ℝ ↦ ‖∑ i, x i • b i‖ ^ 4) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, x i ^ 2 * x j ^ 2 := by
    ext x
    have h2 : ‖∑ i, x i • b i‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum (fun i ↦ x i) (fun i ↦ x i)
        Finset.univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [conj_trivial, ← sq]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq, Finset.sum_mul_sum]
  have hint4 : ∀ i : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i ^ 4) μ := fun i ↦ by
    have h1 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
      refine (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
        (by norm_num) |>.congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [id_eq, Real.norm_eq_abs]
      have h4 : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs]
      ring
    dsimp only [μ]
    exact integrable_comp_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) (i := i) h1
  have hint_prod : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ x i ^ 2 * x j ^ 2) μ := by
    intro i j
    refine (((hint4 i).add (hint4 j)).div_const 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq : 0 ≤ (x i ^ 2 - x j ^ 2) ^ 2 := sq_nonneg _
    have h4 : x i ^ 2 * x i ^ 2 = x i ^ 4 := by ring
    have h4' : x j ^ 2 * x j ^ 2 = x j ^ 4 := by ring
    simp only [Pi.add_apply]
    linarith [hsq, h4, h4']
  rw [hnorm4, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_prod _ j]
  have hterm : ∀ i j : Fin d,
      (∫ x : Fin d → ℝ, x i ^ 2 * x j ^ 2 ∂μ) = if i = j then (3 : ℝ) else 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hprod_eq : (fun x : Fin d → ℝ ↦ x i ^ 2 * x i ^ 2) =
          fun x ↦ ∏ k : Fin d, if k = i then x k ^ 4 else (1 : ℝ) := by
        ext x; rw [Finset.prod_ite_eq' Finset.univ i fun k ↦ x k ^ 4]; simp; ring
      have h0 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
        simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      dsimp only [μ]
      rw [hprod_eq, integral_fintype_prod_eq_prod (fun k t ↦ if k = i then t ^ 4 else (1 : ℝ)),
        Finset.prod_eq_single i]
      · simp [h0]
      · intro k _ hk; simp [hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ite_false]
      have hprod_eq : (fun x : Fin d → ℝ ↦ x i ^ 2 * x j ^ 2) =
          fun x ↦ ∏ k : Fin d, if k = i then x k ^ 2 else if k = j then x k ^ 2 else (1 : ℝ) := by
        ext x
        have hsplit : (∏ k : Fin d, if k = i then x k ^ 2 else
            if k = j then x k ^ 2 else (1 : ℝ)) =
            (x i ^ 2) * ∏ k ∈ Finset.univ.erase i, if k = j then x k ^ 2 else (1 : ℝ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [ite_true]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          simp [Finset.ne_of_mem_erase hk]
        rw [hsplit, Finset.prod_ite_eq' (Finset.univ.erase i) j fun k ↦ x k ^ 2]
        simp [Ne.symm hij]
      have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
      dsimp only [μ]
      rw [hprod_eq, integral_fintype_prod_eq_prod
        (fun k t ↦ if k = i then t ^ 2 else if k = j then t ^ 2 else (1 : ℝ))]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      by_cases hki : k = i
      · simp [hki, h2]
      · by_cases hkj : k = j
        · simp [hkj, h2]
        · simp [hki, hkj]
  simp_rw [hterm]
  have hsum : ∀ i : Fin d,
      (∑ j : Fin d, if i = j then (3 : ℝ) else 1) = (d : ℝ) + 2 := fun i ↦ by
    have hsplit : (fun j : Fin d ↦ if i = j then (3 : ℝ) else 1) =
        fun j ↦ (1 : ℝ) + if i = j then 2 else 0 := funext fun j ↦ by split_ifs <;> norm_num
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq]
    simp
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [d]

private lemma map_add_smul_inv_sqrt_stdGaussian {a : ℝ} (ha : 0 < a) (x₀ : E) :
    (stdGaussian E).map (fun z : E ↦ x₀ + (√a)⁻¹ • z) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        ((2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-a / 2 * ‖x - x₀‖ ^ 2)) := by
  have hmap := map_add_smul_stdGaussian (E := E) (inv_pos.mpr (Real.sqrt_pos.mpr ha)) x₀
  have hτ_sq : ((√a)⁻¹) ^ 2 = a⁻¹ := by rw [inv_pow, sq_sqrt ha.le]
  refine hmap.trans (withDensity_congr_ae (ae_of_all _ fun x ↦ ?_))
  rw [hτ_sq]
  refine congrArg ENNReal.ofReal (congrArg _ (congrArg exp ?_))
  field_simp [ha.ne']

/-- Gaussian normalizing integral `∫ x : E, exp (-a / 2 * ‖x - x₀‖ ^ 2) =
(2 * π * a⁻¹) ^ (d / 2)` for `a > 0`. -/
theorem integral_exp_neg_mul_norm_sq_sub {a : ℝ} (ha : 0 < a) (x₀ : E) :
    ∫ x : E, exp (-a / 2 * ‖x - x₀‖ ^ 2) =
      (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let c : ℝ := (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have h1 := TauCeti.Probability.integral_withDensity_ofReal
    (Continuous.aemeasurable (by fun_prop))
    (ae_of_all _ fun _ ↦ by positivity) (fun _ : E ↦ (1 : ℝ)) (μ := volume)
    (ρ := fun x ↦ c * exp (-a / 2 * ‖x - x₀‖ ^ 2))
  rw [show (volume.withDensity fun x ↦ ENNReal.ofReal (c * exp (-a / 2 * ‖x - x₀‖ ^ 2))) =
        (stdGaussian E).map (fun z : E ↦ x₀ + (√a)⁻¹ • z) from
      (map_add_smul_inv_sqrt_stdGaussian ha x₀).symm] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul] at h1
  have hc_int : c * ∫ x : E, exp (-a / 2 * ‖x - x₀‖ ^ 2) = 1 := h1.symm
  have hc_inv : c⁻¹ = (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    simp only [c, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * a⁻¹)]
    congr 1; ring
  calc ∫ x : E, exp (-a / 2 * ‖x - x₀‖ ^ 2)
      = c⁻¹ * (c * ∫ x : E, exp (-a / 2 * ‖x - x₀‖ ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ = c⁻¹ := by rw [hc_int, mul_one]
    _ = (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := hc_inv

private lemma integrable_exp_neg_mul_norm_sq_sub {a : ℝ} (ha : 0 < a) (x₀ : E) :
    Integrable (fun x : E ↦ exp (-a / 2 * ‖x - x₀‖ ^ 2)) volume := by
  let c : ℝ := (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have : IsFiniteMeasure ((stdGaussian E).map (fun z ↦ x₀ + (√a)⁻¹ • z)) := by infer_instance
  have hint := TauCeti.Probability.integrable_of_eq_withDensity
    (map_add_smul_inv_sqrt_stdGaussian ha x₀) (Continuous.aemeasurable (by fun_prop))
    (ae_of_all _ fun _ ↦ by positivity)
  have hc_cancel : c⁻¹ * (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 :=
    inv_mul_cancel₀ hc_pos.ne'
  refine (hint.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc, hc_cancel, one_mul]

/-- Fourth-moment Gaussian integral `∫ x : E, ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2)`
for `a > 0`. -/
theorem integral_norm_sub_pow_four_mul_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (x₀ : E) :
    ∫ x : E, ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2) =
      (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) * (a⁻¹) ^ 2 *
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  let τ : ℝ := (√a)⁻¹
  have hτ : 0 < τ := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hτ_four : τ ^ 4 = (a⁻¹) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, inv_pow, sq_sqrt ha.le]
  let c : ℝ := (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hI := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (ρ := fun x ↦ c * exp (-a / 2 * ‖x - x₀‖ ^ 2))
    (Continuous.aemeasurable (by fun_prop)) (ae_of_all _ fun _ ↦ by positivity)
    (fun x : E ↦ ‖x - x₀‖ ^ 4)
  rw [← map_add_smul_inv_sqrt_stdGaussian ha x₀, integral_map (by fun_prop) (by fun_prop)] at hI
  have h_lhs : (∫ z : E, ‖x₀ + τ • z - x₀‖ ^ 4 ∂(stdGaussian E)) =
      (a⁻¹) ^ 2 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
    have hpt : (fun z : E ↦ ‖x₀ + τ • z - x₀‖ ^ 4) = fun z ↦ τ ^ 4 * ‖z‖ ^ 4 := by
      ext z; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [hpt, integral_const_mul, hτ_four, integral_norm_pow_four_stdGaussian]
  have h_rhs :
      (∫ x : E, (c * exp (-a / 2 * ‖x - x₀‖ ^ 2)) • ‖x - x₀‖ ^ 4) =
        c * ∫ x : E, ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2) := by
    rw [← integral_const_mul]; congr 1; ext x; simp only [smul_eq_mul]; ring
  rw [h_lhs, h_rhs] at hI
  have hc_inv : c⁻¹ = (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    simp only [c, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π * a⁻¹)]; congr 1; ring
  calc ∫ x : E, ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2)
      = c⁻¹ * (c * ∫ x : E, ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ = (2 * π * a⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) * (a⁻¹) ^ 2 *
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
        rw [← hI, hc_inv]; ring

private lemma integrable_norm_sub_pow_four_mul_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) (x₀ : E) :
    Integrable (fun x : E ↦ ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2)) volume := by
  let τ : ℝ := (√a)⁻¹
  have hτ : 0 < τ := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  let c : ℝ := (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have h_std_int : Integrable (fun z : E ↦ ‖x₀ + τ • z - x₀‖ ^ 4) (stdGaussian E) := by
    have hpt : (fun z : E ↦ ‖x₀ + τ • z - x₀‖ ^ 4) = fun z ↦ τ ^ 4 * ‖z‖ ^ 4 := by
      ext z; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [hpt]
    exact ((IsGaussian.memLp_id (μ := stdGaussian E) 4 (by simp)).integrable_norm_pow
      (by norm_num)).const_mul _
  have hmap_int : Integrable (fun x : E ↦ ‖x - x₀‖ ^ 4)
      ((stdGaussian E).map (fun z ↦ x₀ + τ • z)) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_std_int
  rw [map_add_smul_inv_sqrt_stdGaussian ha x₀, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (Continuous.aemeasurable (by fun_prop)) (ae_of_all _ fun _ ↦ by positivity)] at hmap_int
  have hc_cancel : (2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) * c⁻¹ = 1 :=
    mul_inv_cancel₀ hc_pos.ne'
  refine (hmap_int.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  simp only [smul_eq_mul]
  calc c⁻¹ * ((2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-a / 2 * ‖x - x₀‖ ^ 2) *
          ‖x - x₀‖ ^ 4)
      = ((2 * π * a⁻¹) ^ (-(Module.finrank ℝ E : ℝ) / 2) * c⁻¹) *
          (‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2)) := by ring
    _ = ‖x - x₀‖ ^ 4 * exp (-a / 2 * ‖x - x₀‖ ^ 2) := by rw [hc_cancel, one_mul]

private lemma exists_global_min_tilted_potential (P : Measure E) [IsProbabilityMeasure P]
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (v : E) {s : ℝ} (hs : 0 < s) :
    ∃ xstar : E, IsMinOn (fun x ↦ -Real.log (ouSmoothedPDF P σ₀ x) - expQuadLinearWeight v s x)
      Set.univ xstar := by
  let V : E → ℝ := fun x ↦ -Real.log (ouSmoothedPDF P σ₀ x) - expQuadLinearWeight v s x
  let B : ℝ := (2 * π * σ₀ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hV_cont : Continuous V :=
    ((continuous_ouSmoothedPDF P σ₀).log fun x ↦ (ouSmoothedPDF_pos P hσ₀ x).ne').neg.sub
      (continuous_expQuadLinearWeight v s)
  let K : ℝ := max 0 (V 0 + Real.log B + 1)
  let R : ℝ := max (4 * ‖v‖ / s) (√(4 * K / s))
  have hR_nonneg : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) R := by simp [hR_nonneg]
  obtain ⟨xstar, _, hxstar_min⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, h0_mem⟩ hV_cont.continuousOn
  refine ⟨xstar, fun x _ ↦ ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · exact hxstar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hxR)
  · have hR_lt : R < ‖x‖ := lt_of_not_ge hxR
    have h1 : 4 * ‖v‖ / s < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hR_lt
    have h2 : √(4 * K / s) < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hR_lt
    have hsq : 4 * K / s < ‖x‖ ^ 2 := by
      have hK_nn : 0 ≤ 4 * K / s := by positivity
      have hsq1 : (√(4 * K / s)) ^ 2 = 4 * K / s := Real.sq_sqrt hK_nn
      nlinarith [Real.sqrt_nonneg (4 * K / s), norm_nonneg x]
    have hvx : ‖v‖ * ‖x‖ ≤ (s / 4) * ‖x‖ ^ 2 := by
      have hv4 : 4 * ‖v‖ ≤ s * ‖x‖ := by rw [div_lt_iff₀ hs] at h1; linarith
      nlinarith [norm_nonneg x]
    have hlog : -Real.log B ≤ -Real.log (ouSmoothedPDF P σ₀ x) :=
      neg_le_neg (Real.log_le_log (ouSmoothedPDF_pos P hσ₀ x) (ouSmoothedPDF_le P hσ₀ x))
    have hVx : -Real.log B + (s / 4) * ‖x‖ ^ 2 ≤ V x := by
      have hcs : -(‖v‖ * ‖x‖) ≤ -⟪v, x⟫ := neg_le_neg (real_inner_le_norm v x)
      calc -Real.log B + (s / 4) * ‖x‖ ^ 2 ≤ -Real.log B - ‖v‖ * ‖x‖ + (s / 2) * ‖x‖ ^ 2 := by
            linarith
        _ ≤ -Real.log (ouSmoothedPDF P σ₀ x) - ⟪v, x⟫ + (s / 2) * ‖x‖ ^ 2 := by linarith
        _ = V x := by simp [V, expQuadLinearWeight_def]; ring
    have hV0_lt : V 0 < V x := by
      have hK1 : V 0 + Real.log B < K := by linarith [le_max_right (0 : ℝ) (V 0 + Real.log B + 1)]
      have hsx : K < (s / 4) * ‖x‖ ^ 2 := by rw [div_lt_iff₀ hs] at hsq; linarith
      linarith
    exact (hxstar_min h0_mem).trans hV0_lt.le

/-- **Reverse kernel fourth-moment bound around the MAP/tilt mode**:
for any probability measure `P`, `σ₀ > 0`, `0 < σ < 1`, global log-Hessian bound
`∀ y, ‖ouLogHessian P σ₀ y‖ ≤ L`, and `L < (1 - σ ^ 2) / σ ^ 2`, putting
`α := (1 - σ ^ 2) / σ ^ 2 - L > 0` and `M := (1 - σ ^ 2) / σ ^ 2 + L`, for every `u : E`
there exists a global minimizer `xstar : E` of the tilted log-density potential such that
`∫ x, ‖x - xstar‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
  (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
    (M / α) ^ ((Module.finrank ℝ E : ℝ) / 2) / α ^ 2`. -/
theorem integral_norm_sub_pow_four_ouReverseKernel_le (P : Measure E) [IsProbabilityMeasure P]
    {σ₀ σ L : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hL : ∀ y : E, ‖ouLogHessian P σ₀ y‖ ≤ L)
    (hα : L < (1 - σ ^ 2) / σ ^ 2) (u : E) :
    ∃ xstar : E,
      ∫ x, ‖x - xstar‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (((1 - σ ^ 2) / σ ^ 2 + L) / ((1 - σ ^ 2) / σ ^ 2 - L)) ^
            ((Module.finrank ℝ E : ℝ) / 2) /
          ((1 - σ ^ 2) / σ ^ 2 - L) ^ 2 := by
  let s : ℝ := (1 - σ ^ 2) / σ ^ 2
  let v : E := (√(1 - σ ^ 2) / σ ^ 2) • u
  let α : ℝ := s - L
  let M : ℝ := s + L
  let q₀ : E → ℝ := ouSmoothedPDF P σ₀
  let V : E → ℝ := fun x ↦ -Real.log (q₀ x) - expQuadLinearWeight v s x
  have hs_pos : 0 < s := div_pos (by nlinarith) (sq_pos_of_pos hσ)
  have hL_nonneg : 0 ≤ L := (norm_nonneg (ouLogHessian P σ₀ 0)).trans (hL 0)
  have hα_pos : 0 < α := sub_pos.mpr hα
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg hs_pos hL_nonneg
  have hV_diff : ∀ x : E, HasGradientAt V (s • x - v - ouScore P σ₀ x) x := fun x ↦ by
    have h1 : HasGradientAt (fun y ↦ -Real.log (q₀ y)) (-ouScore P σ₀ x) x := by
      have hg := hasGradientAt_log_ouSmoothedPDF P hσ₀ x
      rw [ouScore_def, hg.gradient, hasGradientAt_iff_hasFDerivAt, map_neg]
      exact hg.hasFDerivAt.neg
    have h2 : HasGradientAt (fun y ↦ -expQuadLinearWeight v s y) (s • x - v) x := by
      have hquad := TauCeti.hasGradientAt_mul_norm_sq_add (E := E) s 0 x
      have hlin : HasGradientAt (fun y : E ↦ ⟪v, y⟫) v x := by
        rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ v).hasFDerivAt
      have heq : (fun y : E ↦ -expQuadLinearWeight v s y) =
          fun y ↦ (s / 2 * ‖y‖ ^ 2 + 0) - ⟪v, y⟫ := by
        ext y; simp [expQuadLinearWeight_def]
      rw [heq, hasGradientAt_iff_hasFDerivAt, map_sub]
      exact hquad.hasFDerivAt.sub hlin.hasFDerivAt
    have hV_eq : V = fun y ↦ -Real.log (q₀ y) + -expQuadLinearWeight v s y := by
      ext y; simp [V, sub_eq_add_neg]
    have hgrad_eq : s • x - v - ouScore P σ₀ x = -ouScore P σ₀ x + (s • x - v) := by abel
    rw [hV_eq, hgrad_eq, hasGradientAt_iff_hasFDerivAt, map_add]
    exact h1.hasFDerivAt.add h2.hasFDerivAt
  obtain ⟨xstar, hxstar_univ⟩ := exists_global_min_tilted_potential P hσ₀ v hs_pos
  have hgrad_zero : s • xstar - v - ouScore P σ₀ xstar = 0 := by
    have hf0 := (hxstar_univ.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
      (hV_diff xstar).hasFDerivAt
    exact (toDual ℝ E).injective (by simpa using hf0)
  have hscore_lip : ∀ y z : E, ‖ouScore P σ₀ y - ouScore P σ₀ z‖ ≤ L * ‖y - z‖ := fun y z ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ differentiableAt_ouScore P hσ₀ w)
      (fun w _ ↦ by simpa only [ouLogHessian_def] using hL w) convex_univ trivial trivial
  have hquad_bounds : ∀ x : E,
      (α / 2) * ‖x - xstar‖ ^ 2 ≤ V x - V xstar ∧ V x - V xstar ≤ (M / 2) * ‖x - xstar‖ ^ 2 := by
    intro x
    let γ : ℝ → E := fun t ↦ xstar + t • (x - xstar)
    let φ : ℝ → ℝ := fun t ↦ V (γ t)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - xstar) t := fun t ↦ by
      change HasDerivAt (fun r : ℝ ↦ xstar + r • (x - xstar)) (x - xstar) t
      simpa using ((hasDerivAt_id t).smul_const (x - xstar)).const_add xstar
    have hφ_deriv : ∀ t : ℝ,
        HasDerivAt φ ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫ t := fun t ↦ by
      have hcomp := (hV_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      simpa only [Function.comp_def, toDual_apply_apply] using hcomp
    have hφ'_cont : Continuous (fun t : ℝ ↦ ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫) := by
      have hγ_cont : Continuous γ := by unfold γ; fun_prop
      fun_prop
    have hFTC : V x - V xstar =
        ∫ t in (0 : ℝ)..1, ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫ := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
        (hφ'_cont.intervalIntegrable 0 1)
      have h0 : φ 0 = V xstar := by simp [φ, γ]
      have h1 : φ 1 = V x := by simp [φ, γ]
      rw [h0, h1] at hsub; exact hsub.symm
    have hpt_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (t * α * ‖x - xstar‖ ^ 2) ≤ ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫ ∧
          ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫ ≤ t * M * ‖x - xstar‖ ^ 2 := by
      intro t ht
      have hdiff_g : s • γ t - v - ouScore P σ₀ (γ t) =
          (t * s) • (x - xstar) - (ouScore P σ₀ (γ t) - ouScore P σ₀ xstar) := by
        have hz : s • γ t - v - ouScore P σ₀ (γ t) =
            (s • γ t - v - ouScore P σ₀ (γ t)) - (s • xstar - v - ouScore P σ₀ xstar) := by
          rw [hgrad_zero, sub_zero]
        rw [hz]
        simp only [γ, smul_add, smul_smul, mul_comm s t]
        abel_nf
      rw [hdiff_g, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hlip_t : |⟪ouScore P σ₀ (γ t) - ouScore P σ₀ xstar, x - xstar⟫| ≤
          t * L * ‖x - xstar‖ ^ 2 := by
        have hγ_sub : ‖γ t - xstar‖ = t * ‖x - xstar‖ := by
          simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        calc |⟪ouScore P σ₀ (γ t) - ouScore P σ₀ xstar, x - xstar⟫|
            ≤ ‖ouScore P σ₀ (γ t) - ouScore P σ₀ xstar‖ * ‖x - xstar‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L * ‖γ t - xstar‖) * ‖x - xstar‖ :=
              mul_le_mul_of_nonneg_right (hscore_lip (γ t) xstar) (norm_nonneg _)
          _ = t * L * ‖x - xstar‖ ^ 2 := by rw [hγ_sub]; ring
      have hneg := neg_le_of_abs_le hlip_t
      have hpos := le_of_abs_le hlip_t
      exact ⟨by simp only [α]; linarith, by simp only [M]; linarith⟩
    have hint_t : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by norm_num
    have hint_low : (∫ t in (0 : ℝ)..1, t * α * ‖x - xstar‖ ^ 2) = (α / 2) * ‖x - xstar‖ ^ 2 := by
      have hmul : (fun t : ℝ ↦ t * α * ‖x - xstar‖ ^ 2) = fun t ↦ (α * ‖x - xstar‖ ^ 2) * t := by
        ext t; ring
      rw [hmul, intervalIntegral.integral_const_mul, hint_t]; ring
    have hint_high : (∫ t in (0 : ℝ)..1, t * M * ‖x - xstar‖ ^ 2) = (M / 2) * ‖x - xstar‖ ^ 2 := by
      have hmul : (fun t : ℝ ↦ t * M * ‖x - xstar‖ ^ 2) = fun t ↦ (M * ‖x - xstar‖ ^ 2) * t := by
        ext t; ring
      rw [hmul, intervalIntegral.integral_const_mul, hint_t]; ring
    have hlow : (α / 2) * ‖x - xstar‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..1, ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫ := by
      rw [← hint_low]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun t : ℝ ↦ t * α * ‖x - xstar‖ ^ 2).intervalIntegrable 0 1)
        (hφ'_cont.intervalIntegrable 0 1) (fun t ht ↦ (hpt_bounds t ht).1)
    have hhigh : (∫ t in (0 : ℝ)..1, ⟪s • γ t - v - ouScore P σ₀ (γ t), x - xstar⟫) ≤
        (M / 2) * ‖x - xstar‖ ^ 2 := by
      rw [← hint_high]
      exact intervalIntegral.integral_mono_on zero_le_one
        (hφ'_cont.intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ t * M * ‖x - xstar‖ ^ 2).intervalIntegrable 0 1)
        (fun t ht ↦ (hpt_bounds t ht).2)
    rw [hFTC]
    exact ⟨hlow, hhigh⟩
  refine ⟨xstar, ?_⟩
  rw [ouReverseKernel_apply_of_mem_Ioc (ouLaw P σ₀) hσ hσ₁.le u, ouLaw_eq_withDensity P hσ₀,
    integral_expQuadLinearTilt_withDensity_ofReal
      (measurable_ouSmoothedPDF P σ₀).aemeasurable (ae_of_all _ (ouSmoothedPDF_nonneg P σ₀))
      v s (fun x ↦ ‖x - xstar‖ ^ 4)]
  have h_dens_exp : ∀ x : E,
      q₀ x * exp (expQuadLinearWeight v s x) = exp (-V xstar) * exp (-(V x - V xstar)) := by
    intro x
    calc q₀ x * exp (expQuadLinearWeight v s x)
        = exp (Real.log (q₀ x)) * exp (expQuadLinearWeight v s x) := by
          rw [exp_log (ouSmoothedPDF_pos P hσ₀ x)]
      _ = exp (-V x) := by rw [← exp_add]; congr 1; simp [V]; ring
      _ = exp (-V xstar + -(V x - V xstar)) := by congr 1; ring
      _ = exp (-V xstar) * exp (-(V x - V xstar)) := exp_add _ _
  have hnum_eq :
      (∫ x, (q₀ x * exp (expQuadLinearWeight v s x) /
          ∫ y, q₀ y * exp (expQuadLinearWeight v s y)) • ‖x - xstar‖ ^ 4) =
        (∫ x, exp (-(V x - V xstar)) * ‖x - xstar‖ ^ 4) / ∫ y, exp (-(V y - V xstar)) := by
    have hden_eq : (∫ y, q₀ y * exp (expQuadLinearWeight v s y)) =
        exp (-V xstar) * ∫ y, exp (-(V y - V xstar)) := by
      simp_rw [h_dens_exp, integral_const_mul]
    have hnum_pt : (fun x ↦ (q₀ x * exp (expQuadLinearWeight v s x) /
          ∫ y, q₀ y * exp (expQuadLinearWeight v s y)) • ‖x - xstar‖ ^ 4) =
        fun x ↦ (∫ y, exp (-(V y - V xstar)))⁻¹ * (exp (-(V x - V xstar)) * ‖x - xstar‖ ^ 4) := by
      ext x; rw [hden_eq, h_dens_exp, smul_eq_mul]; field_simp [(exp_pos (-V xstar)).ne']
    rw [hnum_pt, integral_const_mul, div_eq_inv_mul]
  rw [hnum_eq]
  have hV_diff_cont : Continuous (fun x ↦ exp (-(V x - V xstar))) :=
    Real.continuous_exp.comp
      (((continuous_ouSmoothedPDF P σ₀).log fun x ↦ (ouSmoothedPDF_pos P hσ₀ x).ne').neg.sub
        (continuous_expQuadLinearWeight v s) |>.sub continuous_const |>.neg)
  have hint_V : Integrable (fun x ↦ exp (-(V x - V xstar))) volume := by
    refine (integrable_exp_neg_mul_norm_sq_sub hα_pos xstar).mono' hV_diff_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]; linarith [(hquad_bounds x).1]
  have hint_V4 : Integrable (fun x ↦ exp (-(V x - V xstar)) * ‖x - xstar‖ ^ 4) volume := by
    refine (integrable_norm_sub_pow_four_mul_exp_neg_mul_norm_sq hα_pos xstar).mono'
      (hV_diff_cont.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg (norm_nonneg _) 4)),
      mul_comm (‖x - xstar‖ ^ 4)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [(hquad_bounds x).1]))
      (pow_nonneg (norm_nonneg _) 4)
  have hnum_le :
      ∫ x, exp (-(V x - V xstar)) * ‖x - xstar‖ ^ 4 ≤
        (2 * π * α⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) * (α⁻¹) ^ 2 *
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
    rw [← integral_norm_sub_pow_four_mul_exp_neg_mul_norm_sq hα_pos xstar]
    refine integral_mono hint_V4 (integrable_norm_sub_pow_four_mul_exp_neg_mul_norm_sq hα_pos xstar)
      fun x ↦ ?_
    rw [mul_comm (‖x - xstar‖ ^ 4)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [(hquad_bounds x).1]))
      (pow_nonneg (norm_nonneg _) 4)
  have hden_ge :
      (2 * π * M⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) ≤ ∫ y, exp (-(V y - V xstar)) := by
    rw [← integral_exp_neg_mul_norm_sq_sub hM_pos xstar]
    exact integral_mono (integrable_exp_neg_mul_norm_sq_sub hM_pos xstar) hint_V fun y ↦
      exp_le_exp.mpr (by linarith [(hquad_bounds y).2])
  have hdiv :
      (∫ x, exp (-(V x - V xstar)) * ‖x - xstar‖ ^ 4) / ∫ y, exp (-(V y - V xstar)) ≤
        ((2 * π * α⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) * (α⁻¹) ^ 2 *
            ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) /
          (2 * π * M⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  refine hdiv.trans_eq ?_
  have hrpow :
      (2 * π * α⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (2 * π * M⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) =
        (M / α) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hα_pos.ne', hM_pos.ne']
  calc ((2 * π * α⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) * (α⁻¹) ^ 2 *
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))) /
        (2 * π * M⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2)
      = ((2 * π * α⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2) /
            (2 * π * M⁻¹) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
          ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) * (α⁻¹) ^ 2 := by ring
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (M / α) ^ ((Module.finrank ℝ E : ℝ) / 2) / α ^ 2 := by
        rw [hrpow, inv_pow]; ring

private lemma pow_four_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by ring
  nlinarith [h, sq_nonneg (a - b), mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]

private lemma integrable_norm_sub_pow_four {R : Measure E} [IsFiniteMeasure R]
    (hint4_norm : Integrable (fun z : E ↦ ‖z‖ ^ 4) R) (x₀ : E) :
    Integrable (fun z : E ↦ ‖z - x₀‖ ^ 4) R := by
  refine ((hint4_norm.const_mul 8).add (integrable_const (8 * ‖x₀‖ ^ 4))).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  calc ‖z - x₀‖ ^ 4 ≤ (‖z‖ + ‖x₀‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4
    _ ≤ 8 * (‖z‖ ^ 4 + ‖x₀‖ ^ 4) := pow_four_add_le ‖z‖ ‖x₀‖ (norm_nonneg z) (norm_nonneg x₀)
    _ = 8 * ‖z‖ ^ 4 + 8 * ‖x₀‖ ^ 4 := by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuous_integral_norm_sub_pow_four {R : Measure E} [IsFiniteMeasure R]
    (hint4_norm : Integrable (fun z : E ↦ ‖z‖ ^ 4) R) :
    Continuous (fun x : E ↦ ∫ y, ‖x - y‖ ^ 4 ∂R) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (bound := fun y ↦ 8 * (‖x₀‖ + 1) ^ 4 + 8 * ‖y‖ ^ 4)
    (Filter.Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun y ↦ ‖x - y‖ ^ 4).aestronglyMeasurable)
    ?_ ((integrable_const _).add (hint4_norm.const_mul 8))
    (ae_of_all _ fun y ↦ (by fun_prop : Continuous fun x ↦ ‖x - y‖ ^ 4).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  refine ae_of_all _ fun y ↦ ?_
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  have hx1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have htri := norm_sub_norm_le x x₀
    linarith
  calc ‖x - y‖ ^ 4 ≤ (‖x‖ + ‖y‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4
    _ ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := pow_four_add_le ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)
    _ ≤ 8 * (‖x₀‖ + 1) ^ 4 + 8 * ‖y‖ ^ 4 := by
        linarith [pow_le_pow_left₀ (norm_nonneg x) hx_norm 4]

/-- **Pairwise reverse-kernel fourth-moment bound** (independent of the centering point `xstar`):
under `hα : L < (1 - σ ^ 2) / σ ^ 2` with `α := (1 - σ ^ 2) / σ ^ 2 - L` and
`M := (1 - σ ^ 2) / σ ^ 2 + L`,
`∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
    ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
  16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
    (M / α) ^ ((Module.finrank ℝ E : ℝ) / 2) / α ^ 2)`. -/
theorem integral_integral_norm_sub_pow_four_ouReverseKernel_le (P : Measure E)
    [IsProbabilityMeasure P] {σ₀ σ L : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hL : ∀ y : E, ‖ouLogHessian P σ₀ y‖ ≤ L)
    (hα : L < (1 - σ ^ 2) / σ ^ 2) (u : E) :
    ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
        ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
      16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        (((1 - σ ^ 2) / σ ^ 2 + L) / ((1 - σ ^ 2) / σ ^ 2 - L)) ^
          ((Module.finrank ℝ E : ℝ) / 2) /
        ((1 - σ ^ 2) / σ ^ 2 - L) ^ 2) := by
  let R := ouReverseKernel (ouLaw P σ₀) σ u
  have : IsProbabilityMeasure R := inferInstance
  obtain ⟨xstar, hxstar⟩ := integral_norm_sub_pow_four_ouReverseKernel_le P hσ₀ hσ hσ₁ hL hα u
  have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hσ)
  have hint4_norm : Integrable (fun z : E ↦ ‖z‖ ^ 4) R := by
    dsimp only [R]
    rw [ouReverseKernel_apply_of_mem_Ioc _ hσ hσ₁.le u]
    exact integrable_norm_pow_expQuadLinearTilt _ _ hs 4
  have hint4 : Integrable (fun z : E ↦ ‖z - xstar‖ ^ 4) R :=
    integrable_norm_sub_pow_four hint4_norm xstar
  have hxy_le : ∀ x y : E, ‖x - y‖ ^ 4 ≤ 8 * ‖x - xstar‖ ^ 4 + 8 * ‖y - xstar‖ ^ 4 := by
    intro x y
    have htri : ‖x - y‖ ≤ ‖x - xstar‖ + ‖y - xstar‖ := by
      calc ‖x - y‖ = ‖(x - xstar) - (y - xstar)‖ := by abel_nf
        _ ≤ ‖x - xstar‖ + ‖y - xstar‖ := norm_sub_le _ _
    calc ‖x - y‖ ^ 4 ≤ (‖x - xstar‖ + ‖y - xstar‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
      _ ≤ 8 * (‖x - xstar‖ ^ 4 + ‖y - xstar‖ ^ 4) :=
          pow_four_add_le ‖x - xstar‖ ‖y - xstar‖ (norm_nonneg _) (norm_nonneg _)
      _ = 8 * ‖x - xstar‖ ^ 4 + 8 * ‖y - xstar‖ ^ 4 := by ring
  have hinner_le : ∀ x : E,
      ∫ y, ‖x - y‖ ^ 4 ∂R ≤ 8 * ‖x - xstar‖ ^ 4 + 8 * ∫ y, ‖y - xstar‖ ^ 4 ∂R := by
    intro x
    have hint_xy : Integrable (fun y : E ↦ ‖x - y‖ ^ 4) R := by
      refine ((hint4.const_mul 8).add (integrable_const (8 * ‖x - xstar‖ ^ 4))).mono'
        (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      simp only [Pi.add_apply]
      linarith [hxy_le x y]
    calc ∫ y, ‖x - y‖ ^ 4 ∂R
        ≤ ∫ y, (8 * ‖x - xstar‖ ^ 4 + 8 * ‖y - xstar‖ ^ 4) ∂R :=
          integral_mono hint_xy ((integrable_const _).add (hint4.const_mul 8)) (hxy_le x)
      _ = 8 * ‖x - xstar‖ ^ 4 + 8 * ∫ y, ‖y - xstar‖ ^ 4 ∂R := by
          rw [integral_add (integrable_const _) (hint4.const_mul 8), integral_const,
            integral_const_mul, probReal_univ, one_smul]
  have hint_outer : Integrable (fun x : E ↦ ∫ y, ‖x - y‖ ^ 4 ∂R) R := by
    refine ((hint4.const_mul 8).add (integrable_const (8 * ∫ y, ‖y - xstar‖ ^ 4 ∂R))).mono'
      (continuous_integral_norm_sub_pow_four hint4_norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ pow_nonneg (norm_nonneg _) 4)]
    exact hinner_le x
  calc ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂R ∂R
      ≤ ∫ x, (8 * ‖x - xstar‖ ^ 4 + 8 * ∫ y, ‖y - xstar‖ ^ 4 ∂R) ∂R :=
        integral_mono hint_outer ((hint4.const_mul 8).add (integrable_const _)) hinner_le
    _ = 16 * ∫ x, ‖x - xstar‖ ^ 4 ∂R := by
        rw [integral_add (hint4.const_mul 8) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxstar (by norm_num)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma sq_integral_le_integral_sq {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m : ℝ := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by
    ext x; ring
  have h1 : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ := hf2.sub (hf.const_mul (2 * m))
  rw [hexp, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnn
  linarith

/-- **Central fourth-moment bound around the posterior mean** `∫ y, y ∂R`:
under `hα : L < (1 - σ ^ 2) / σ ^ 2` with `α := (1 - σ ^ 2) / σ ^ 2 - L` and
`M := (1 - σ ^ 2) / σ ^ 2 + L`,
`∫ x, ‖x - ∫ y, y ∂(ouReverseKernel (ouLaw P σ₀) σ u)‖ ^ 4
    ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
  16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
    (M / α) ^ ((Module.finrank ℝ E : ℝ) / 2) / α ^ 2)`. -/
theorem integral_norm_sub_mean_pow_four_ouReverseKernel_le (P : Measure E)
    [IsProbabilityMeasure P] {σ₀ σ L : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hL : ∀ y : E, ‖ouLogHessian P σ₀ y‖ ≤ L)
    (hα : L < (1 - σ ^ 2) / σ ^ 2) (u : E) :
    ∫ x, ‖x - ∫ y, y ∂(ouReverseKernel (ouLaw P σ₀) σ u)‖ ^ 4
        ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
      16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        (((1 - σ ^ 2) / σ ^ 2 + L) / ((1 - σ ^ 2) / σ ^ 2 - L)) ^
          ((Module.finrank ℝ E : ℝ) / 2) /
        ((1 - σ ^ 2) / σ ^ 2 - L) ^ 2) := by
  let R := ouReverseKernel (ouLaw P σ₀) σ u
  have : IsProbabilityMeasure R := inferInstance
  let m : E := ∫ y, y ∂R
  have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hσ)
  have hint_id : Integrable (fun y : E ↦ y) R :=
    integrable_id_ouReverseKernel (ouLaw P σ₀) hσ hσ₁ u
  have hint4_norm : Integrable (fun z : E ↦ ‖z‖ ^ 4) R := by
    dsimp only [R]
    rw [ouReverseKernel_apply_of_mem_Ioc _ hσ hσ₁.le u]
    exact integrable_norm_pow_expQuadLinearTilt _ _ hs 4
  have hint4_x : ∀ x : E, Integrable (fun y : E ↦ ‖x - y‖ ^ 4) R := fun x ↦ by
    simpa only [norm_sub_rev] using integrable_norm_sub_pow_four hint4_norm x
  have hint4_m : Integrable (fun x : E ↦ ‖x - m‖ ^ 4) R :=
    integrable_norm_sub_pow_four hint4_norm m
  have hpt : ∀ x : E, ‖x - m‖ ^ 4 ≤ ∫ y, ‖x - y‖ ^ 4 ∂R := by
    intro x
    have hm_eq : x - m = ∫ y, (x - y) ∂R := by
      rw [integral_sub (integrable_const x) hint_id, integral_const, probReal_univ, one_smul]
    have h1 : ‖x - m‖ ≤ ∫ y, ‖x - y‖ ∂R := by
      rw [hm_eq]; exact norm_integral_le_integral_norm _
    have h_int1 : Integrable (fun y : E ↦ ‖x - y‖) R :=
      ((integrable_const ‖x‖).add hint_id.norm).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    have h_int2 : Integrable (fun y : E ↦ ‖x - y‖ ^ 2) R := by
      refine ((integrable_const (1 : ℝ)).add (hint4_x x)).mono' (by fun_prop)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖x - y‖ ^ 2 - 1)]
    have hj1 := sq_integral_le_integral_sq h_int1 (by simpa only [sq] using h_int2)
    have hj2 := sq_integral_le_integral_sq h_int2 (by
      refine (hint4_x x).congr (ae_of_all _ fun y ↦ ?_)
      ring)
    have hpow2 : ‖x - m‖ ^ 2 ≤ (∫ y, ‖x - y‖ ∂R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖x - m‖ ^ 4 = (‖x - m‖ ^ 2) ^ 2 := by ring
      _ ≤ (∫ y, ‖x - y‖ ^ 2 ∂R) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) (hpow2.trans hj1) 2
      _ ≤ ∫ y, (‖x - y‖ ^ 2) ^ 2 ∂R := hj2
      _ = ∫ y, ‖x - y‖ ^ 4 ∂R := by congr 1; ext y; ring
  have houter_int : Integrable (fun x : E ↦ ∫ y, ‖x - y‖ ^ 4 ∂R) R := by
    have hle : ∀ x : E, ∫ y, ‖x - y‖ ^ 4 ∂R ≤ 8 * ‖x‖ ^ 4 + 8 * ∫ y, ‖y‖ ^ 4 ∂R := fun x ↦ by
      calc ∫ y, ‖x - y‖ ^ 4 ∂R ≤ ∫ y, (8 * ‖x‖ ^ 4 + 8 * ‖y‖ ^ 4) ∂R :=
            integral_mono (hint4_x x) ((integrable_const _).add (hint4_norm.const_mul 8)) fun y ↦ by
              calc ‖x - y‖ ^ 4 ≤ (‖x‖ + ‖y‖) ^ 4 :=
                    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4
                _ ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) :=
                    pow_four_add_le ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)
                _ = 8 * ‖x‖ ^ 4 + 8 * ‖y‖ ^ 4 := by ring
        _ = 8 * ‖x‖ ^ 4 + 8 * ∫ y, ‖y‖ ^ 4 ∂R := by
            rw [integral_add (integrable_const _) (hint4_norm.const_mul 8), integral_const,
              integral_const_mul, probReal_univ, one_smul]
    refine ((hint4_norm.const_mul 8).add (integrable_const (8 * ∫ y, ‖y‖ ^ 4 ∂R))).mono'
      (continuous_integral_norm_sub_pow_four hint4_norm).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ pow_nonneg (norm_nonneg _) 4)]
    exact hle x
  exact (integral_mono hint4_m houter_int hpt).trans
    (integral_integral_norm_sub_pow_four_ouReverseKernel_le P hσ₀ hσ hσ₁ hL hα u)

/-- **Small-noise reverse-kernel fourth-moment bound** when `2 * L * σ ^ 2 ≤ (1 - σ ^ 2) / 2`:
`∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
    ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
  36 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
    (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2`. -/
theorem integral_integral_norm_sub_pow_four_ouReverseKernel_le_of_le (P : Measure E)
    [IsProbabilityMeasure P] {σ₀ σ L : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hL : ∀ y : E, ‖ouLogHessian P σ₀ y‖ ≤ L)
    (hsmall : 2 * L * σ ^ 2 ≤ (1 - σ ^ 2) / 2) (u : E) :
    ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
        ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
      36 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2 := by
  let s : ℝ := (1 - σ ^ 2) / σ ^ 2
  have h1s : 0 < 1 - σ ^ 2 := by nlinarith
  have hs_pos : 0 < s := div_pos h1s (sq_pos_of_pos hσ)
  have hL_nonneg : 0 ≤ L := (norm_nonneg (ouLogHessian P σ₀ 0)).trans (hL 0)
  have hL_le : L ≤ s / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    simp only [s]; rw [le_div_iff₀ (sq_pos_of_pos hσ)]; linarith
  have hα : L < s := lt_of_le_of_lt hL_le (by linarith)
  have hbound :
      ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
          ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
        16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          ((s + L) / (s - L)) ^ ((Module.finrank ℝ E : ℝ) / 2) / (s - L) ^ 2) :=
    integral_integral_norm_sub_pow_four_ouReverseKernel_le P hσ₀ hσ hσ₁ hL hα u
  have hα_ge : (2 / 3 : ℝ) * s ≤ s - L := by linarith
  have hratio : (s + L) / (s - L) ≤ 2 := by rw [div_le_iff₀ (sub_pos.mpr hα)]; linarith
  have hinv_le : ((s - L) ^ 2)⁻¹ ≤ (9 / 4 : ℝ) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2 := by
    have h1 : (s - L)⁻¹ ≤ ((2 / 3 : ℝ) * s)⁻¹ := inv_anti₀ (by positivity) hα_ge
    have h2 : ((2 / 3 : ℝ) * s)⁻¹ = (3 / 2 : ℝ) * (σ ^ 2 / (1 - σ ^ 2)) := by
      simp only [s]; field_simp [hσ.ne', h1s.ne']
    rw [← inv_pow]
    have h3 : (s - L)⁻¹ ^ 2 ≤ ((3 / 2 : ℝ) * (σ ^ 2 / (1 - σ ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hα).le) (h1.trans_eq h2) 2
    linarith [h3]
  have hrpow : ((s + L) / (s - L)) ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_le_rpow (div_nonneg (add_nonneg hs_pos.le hL_nonneg) (sub_pos.mpr hα).le) hratio
      (by positivity)
  calc ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
          ∂(ouReverseKernel (ouLaw P σ₀) σ u)
      ≤ 16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          ((s + L) / (s - L)) ^ ((Module.finrank ℝ E : ℝ) / 2) * ((s - L) ^ 2)⁻¹) := by
          simpa only [div_eq_mul_inv] using hbound
    _ ≤ 16 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ((9 / 4 : ℝ) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2)) := by gcongr
    _ = 36 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2 := by ring

/-- **Explicit `O(σ ^ 4)` small-noise reverse-kernel fourth-moment bound** when
`2 * L * σ ^ 2 ≤ (1 - σ ^ 2) / 2` and `σ ^ 2 ≤ 1 / 2`. -/
theorem integral_integral_norm_sub_pow_four_ouReverseKernel_le_sigma_pow_four (P : Measure E)
    [IsProbabilityMeasure P] {σ₀ σ L : ℝ} (hσ₀ : 0 < σ₀) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hσ_half : σ ^ 2 ≤ 1 / 2) (hL : ∀ y : E, ‖ouLogHessian P σ₀ y‖ ≤ L)
    (hsmall : 2 * L * σ ^ 2 ≤ (1 - σ ^ 2) / 2) (u : E) :
    ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
        ∂(ouReverseKernel (ouLaw P σ₀) σ u) ≤
      144 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * σ ^ 4 := by
  have hratio : (σ ^ 2 / (1 - σ ^ 2)) ^ 2 ≤ 4 * σ ^ 4 := by
    have h1 : σ ^ 2 / (1 - σ ^ 2) ≤ 2 * σ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg σ]
    have h2 : (σ ^ 2 / (1 - σ ^ 2)) ^ 2 ≤ (2 * σ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (sq_nonneg σ) (by linarith)) h1 2
    linarith [h2]
  have hbase :=
    integral_integral_norm_sub_pow_four_ouReverseKernel_le_of_le P hσ₀ hσ hσ₁ hL hsmall u
  calc ∫ x, ∫ y, ‖x - y‖ ^ 4 ∂(ouReverseKernel (ouLaw P σ₀) σ u)
          ∂(ouReverseKernel (ouLaw P σ₀) σ u)
      ≤ 36 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (σ ^ 2 / (1 - σ ^ 2)) ^ 2 := hbase
    _ ≤ 36 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * (4 * σ ^ 4) := by gcongr
    _ = 144 * ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2)) * σ ^ 4 := by ring

end ReverseKernelFourthMoment

section SecondOrderWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact second-order Tweedie directional variance on `stdGaussian E`:
`∫ x, ⟪v, ouResidual (stdGaussian E) σ u x⟫ ^ 2 ∂(ouReverseKernel (stdGaussian E) σ u) =
  (1 - σ ^ 2) * σ ^ 2 * ‖v‖ ^ 2` for `0 < σ ≤ 1`. -/
theorem secondOrderTweedie_norm_sq_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v : E) :
    ∫ x, ⟪v, ouResidual (stdGaussian E) σ u x⟫ ^ 2 ∂(ouReverseKernel (stdGaussian E) σ u) =
      (1 - σ ^ 2) * σ ^ 2 * ‖v‖ ^ 2 := by
  rw [secondOrderTweedie_norm_sq (stdGaussian E) hσ₀ hσ₁ u v,
    ouLogHessian_stdGaussian hσ₀ hσ₁ u, neg_apply, ContinuousLinearMap.id_apply,
    inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- Exact second-order Tweedie trace variance on `stdGaussian E`:
`∫ x, ‖ouResidual (stdGaussian E) σ u x‖ ^ 2 ∂(ouReverseKernel (stdGaussian E) σ u) =
  (Module.finrank ℝ E : ℝ) * (1 - σ ^ 2) * σ ^ 2` for `0 < σ ≤ 1`. -/
theorem secondOrderTweedie_stdGaussian_norm_sq {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∫ x, ‖ouResidual (stdGaussian E) σ u x‖ ^ 2 ∂(ouReverseKernel (stdGaussian E) σ u) =
      (Module.finrank ℝ E : ℝ) * (1 - σ ^ 2) * σ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have hsum_fn : (fun x ↦ ‖ouResidual (stdGaussian E) σ u x‖ ^ 2) =
      fun x ↦ ∑ i, ⟪b i, ouResidual (stdGaussian E) σ u x⟫ ^ 2 := by
    ext x; exact (b.sum_sq_inner_right (ouResidual (stdGaussian E) σ u x)).symm
  have hint_i : ∀ i, Integrable (fun x ↦ ⟪b i, ouResidual (stdGaussian E) σ u x⟫ ^ 2)
      (ouReverseKernel (stdGaussian E) σ u) := fun i ↦ by
    simpa only [sq] using
      integrable_inner_mul_inner_ouResidual (stdGaussian E) hσ₀ hσ₁ u (b i) (b i)
  rw [hsum_fn, integral_finsetSum _ fun i _ ↦ hint_i i]
  simp_rw [secondOrderTweedie_norm_sq_stdGaussian hσ₀ hσ₁ u (b _),
    b.orthonormal.norm_eq_one, one_pow, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Iterated OU score of `stdGaussian E` equals `-u` for `0 ≤ σ₁ ≤ 1` and `0 < σ₂ ≤ 1`. -/
theorem ouScore_ouLaw_stdGaussian {σ₁ σ₂ : ℝ} (hσ₁₀ : 0 ≤ σ₁) (hσ₁₁ : σ₁ ≤ 1)
    (hσ₂₀ : 0 < σ₂) (hσ₂₁ : σ₂ ≤ 1) (u : E) :
    ouScore (ouLaw (stdGaussian E) σ₁) σ₂ u = -u := by
  rw [ouLaw_stdGaussian hσ₁₀ hσ₁₁, ouScore_stdGaussian hσ₂₀ hσ₂₁ u]

/-- Closed-form smoothed density of the Dirac mass `Measure.dirac (0 : ℝ)` for `σ > 0`. -/
@[simp]
theorem ouSmoothedPDF_dirac_zero {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ouSmoothedPDF (Measure.dirac (0 : ℝ)) σ u =
      (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2) * exp (-u ^ 2 / (2 * σ ^ 2)) := by
  rw [ouSmoothedPDF_def, integral_dirac, ouKernelPDF_of_pos hσ]; simp

/-- Exact score of `Measure.dirac (0 : ℝ)` for `σ > 0`:
`ouScore (Measure.dirac (0 : ℝ)) σ u = -(σ ^ 2)⁻¹ * u`. -/
theorem ouScore_dirac_zero {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ouScore (Measure.dirac (0 : ℝ)) σ u = -(σ ^ 2)⁻¹ * u := by
  let c : ℝ := Real.log ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 2))
  have hfun : (fun y : ℝ ↦ Real.log (ouSmoothedPDF (Measure.dirac (0 : ℝ)) σ y)) =
      fun y ↦ (-(σ ^ 2)⁻¹ / 2) * ‖y‖ ^ 2 + c := by
    ext y
    rw [ouSmoothedPDF_dirac_zero hσ y, Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp, Real.norm_eq_abs, sq_abs]
    simp only [c]; ring
  rw [ouScore_def, hfun, TauCeti.gradient_mul_norm_sq_add (-(σ ^ 2)⁻¹) c u, smul_eq_mul]

/-- Exact log-Hessian of `Measure.dirac (0 : ℝ)` for `σ > 0`:
`ouLogHessian (Measure.dirac (0 : ℝ)) σ u = -(σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ`. -/
theorem ouLogHessian_dirac_zero {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ouLogHessian (Measure.dirac (0 : ℝ)) σ u = -(σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  have hfun : ouScore (Measure.dirac (0 : ℝ)) σ = fun y : ℝ ↦ -(σ ^ 2)⁻¹ • y := by
    ext y; simpa [smul_eq_mul] using ouScore_dirac_zero hσ y
  have hder : HasFDerivAt (fun y : ℝ ↦ -(σ ^ 2)⁻¹ • y)
      (-(σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) u :=
    (hasFDerivAt_id u).const_smul (-(σ ^ 2)⁻¹)
  rw [ouLogHessian_def, hfun, hder.fderiv]

/-- Exact second-order Tweedie cancellation for `Measure.dirac (0 : ℝ)`:
`σ ^ 4 * ouLogHessian (Measure.dirac (0 : ℝ)) σ u 1 + σ ^ 2 = 0` for `0 < σ`. -/
theorem secondOrderTweedie_dirac_zero {σ : ℝ} (hσ₀ : 0 < σ) (u : ℝ) :
    σ ^ 4 * ouLogHessian (Measure.dirac (0 : ℝ)) σ u 1 + σ ^ 2 = 0 := by
  rw [ouLogHessian_dirac_zero hσ₀ u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  field_simp [hσ₀.ne']; ring

/-- The OU residual of `Measure.dirac (0 : ℝ)` vanishes at `x = 0` for `0 < σ`. -/
theorem ouResidual_dirac_zero {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    ouResidual (Measure.dirac (0 : ℝ)) σ u 0 = 0 := by
  rw [ouResidual_def, ouScore_dirac_zero hσ u]
  simp only [smul_eq_mul]; field_simp [hσ.ne']; ring

/-- Exact vanishing of the second-order Tweedie directional variance on `Measure.dirac (0 : ℝ)`
for `0 < σ ≤ 1`. -/
theorem secondOrderTweedie_norm_sq_dirac_zero {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v : ℝ) :
    ∫ x, ⟪v, ouResidual (Measure.dirac (0 : ℝ)) σ u x⟫ ^ 2
        ∂(ouReverseKernel (Measure.dirac (0 : ℝ)) σ u) = 0 := by
  rw [secondOrderTweedie_norm_sq (Measure.dirac (0 : ℝ)) hσ₀ hσ₁ u v,
    ouLogHessian_dirac_zero hσ₀ u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  field_simp [hσ₀.ne']; ring

end SecondOrderWitnesses

end PaperLib.ProbabilityTheory
