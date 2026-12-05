/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Gaussian.TruncatedGaussianCGF.Properties

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Truncated Isotropic Gaussians: $\chi^2_d$ Moments, Shifted-Ball Tails, and Tilted Variance

This module establishes the $\chi^2_d$ exponential moments at rate $1/4$ under `stdGaussian E`,
exponential tail and truncated second-moment bounds for shifted Euclidean balls, and quantitative
tilted variance and boundary radial-gradient estimates for ball-truncated isotropic Gaussians,
proved under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.integrable_exp_norm_sq_div_four_stdGaussian`,
  `PaperLib.ProbabilityTheory.integral_exp_norm_sq_div_four_stdGaussian`,
  `PaperLib.ProbabilityTheory.integrable_norm_sq_mul_exp_norm_sq_div_four_stdGaussian`,
  `PaperLib.ProbabilityTheory.integral_norm_sq_mul_exp_norm_sq_div_four_stdGaussian`:
  exact $\chi^2_d$ exponential moments at rate $1/4$ under `stdGaussian E`.
* `PaperLib.ProbabilityTheory.stdGaussian_compl_shiftedBall_le`,
  `PaperLib.ProbabilityTheory.setIntegral_compl_shiftedBall_inner_sq_le`,
  `PaperLib.ProbabilityTheory.sq_setIntegral_compl_shiftedBall_inner_le`:
  tail and truncated moment bounds for shifted Euclidean balls.
* `PaperLib.ProbabilityTheory.stdGaussian_shiftedBall_measure_ge`,
  `PaperLib.ProbabilityTheory.secondDeriv_truncatedGaussianCGF_slice_bounds`,
  `PaperLib.ProbabilityTheory.norm_gradient_truncatedGaussianCGF_sub_smul_le`:
  tilted variance and boundary radial-gradient estimates.

## References

* W. Azizian, F. Iutzeler, J. Malick, and P. Mertikopoulos, *The Rate of Convergence of
  Differentially Private Stochastic Gradient Methods*, ICML 2024, Lemma F.2.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.

## Tags

Gaussian measure, chi-squared moment, shifted ball tail, truncated Gaussian
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 4. Exponential Moments of $\chi^2_d$ and Shifted-Ball Tail Estimates -/

section ExponentialMomentsAndTail

private lemma integrable_exp_div_four_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    funext x
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

private lemma integral_exp_div_four_gaussianReal :
    ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4)) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    funext x
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 4)]
  have hratio : Real.pi / (1 / 4 : ℝ) = 2 * (2 * Real.pi) := by ring
  have hsqrt : Real.sqrt (Real.pi / (1 / 4 : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
    rw [hratio, Real.sqrt_mul (by norm_num)]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [hsqrt]
  field_simp [hpi.ne']

private lemma integrable_sq_gaussianReal :
    Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hdom : Integrable (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2))) (volume : Measure ℝ) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).const_mul _
  refine hdom.mono (by fun_prop) (.of_forall fun y ↦ ?_)
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc,
    mul_le_mul_iff_right₀ (by positivity)]
  have hexp_le : y ^ 2 / 4 ≤ Real.exp (y ^ 2 / 4) := by linarith [Real.add_one_le_exp (y ^ 2 / 4)]
  have hpow_le : y ^ 2 ≤ 4 * Real.exp (y ^ 2 / 4) := by linarith
  calc
    Real.exp (-(y ^ 2 / 2)) * y ^ 2
        ≤ Real.exp (-(y ^ 2 / 2)) * (4 * Real.exp (y ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_nonneg _)
    _ = 4 * Real.exp (-(1 / 4 : ℝ) * y ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma integral_sq_gaussianReal :
    ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using integrable_sq_gaussianReal
  have hsub := variance_eq_sub hmem
  simp only [Pi.pow_apply, id_eq] at hsub
  rw [hvar, integral_id_gaussianReal] at hsub
  linarith

private lemma integrable_sq_mul_exp_div_four_gaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hdom : Integrable (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      (8 * Real.exp (-(1 / 8 : ℝ) * x ^ 2))) (volume : Measure ℝ) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _).const_mul _
  refine hdom.mono (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hexp_eq : Real.exp (-(x ^ 2 / 2)) * (x ^ 2 * Real.exp (x ^ 2 / 4)) =
      x ^ 2 * Real.exp (-(x ^ 2 / 4)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 1; ring_nf
  rw [mul_assoc, hexp_eq, mul_le_mul_iff_right₀ (by positivity)]
  have hexp_le : x ^ 2 / 8 ≤ Real.exp (x ^ 2 / 8) := by linarith [Real.add_one_le_exp (x ^ 2 / 8)]
  have hpow_le : x ^ 2 ≤ 8 * Real.exp (x ^ 2 / 8) := by linarith
  calc
    x ^ 2 * Real.exp (-(x ^ 2 / 4))
        ≤ 8 * Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = 8 * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integral_sq_mul_exp_div_four_gaussianReal :
    ∫ x : ℝ, x ^ 2 * Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = 2 * Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  let g : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 y • y ^ 2
  have hg_int : ∫ y : ℝ, g y = 1 := by
    rw [← integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_sq_gaussianReal
  have hcomp := MeasureTheory.Measure.integral_comp_mul_left g (Real.sqrt 2)⁻¹
  have hsqrt : |((Real.sqrt 2)⁻¹)⁻¹| = Real.sqrt 2 := by
    rw [inv_inv, abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [hsqrt, smul_eq_mul, hg_int, mul_one] at hcomp
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x ^ 2 * Real.exp (x ^ 2 / 4))) =
      fun x : ℝ ↦ 2 * g ((Real.sqrt 2)⁻¹ * x) := by
    funext x
    simp only [g, smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : ((Real.sqrt 2)⁻¹ * x) ^ 2 = x ^ 2 / 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hsq]
    have hexp : Real.exp (-(x ^ 2 / 2 / 2)) = Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [heq, integral_const_mul, hcomp]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sum_orthonormalBasis_sq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (x : Fin d → ℝ) :
    ‖∑ i : Fin d, x i • b i‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ j : Fin d, ⟪x i • b i, x j • b j⟫_ℝ =
      if j = i then x i ^ 2 else 0 := fun j ↦ by
    rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases hij : i = j
    · subst hij; simp [sq]
    · simp [hij, Ne.symm hij]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For any finite-dimensional real inner product space `E`, `z ↦ exp (‖z‖^2 / 4)` is
`stdGaussian E`-integrable. -/
theorem integrable_exp_norm_sq_div_four_stdGaussian :
    Integrable (fun z : E ↦ Real.exp (‖z‖ ^ 2 / 4)) (stdGaussian E) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hconst : (fun z : E ↦ Real.exp (‖z‖ ^ 2 / 4)) = fun _ ↦ 1 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [hconst]
    exact integrable_const 1
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x ↦ ∑ i, x i • b i
    have hφ_meas : Measurable φ := by fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integrable_map_measure (by fun_prop) hφ_meas.aemeasurable]
    have hprod : ((fun z : E ↦ Real.exp (‖z‖ ^ 2 / 4)) ∘ φ) =
        fun x ↦ ∏ i, Real.exp (x i ^ 2 / 4) := by
      ext x
      simp only [Function.comp_apply]
      rw [norm_sum_orthonormalBasis_sq b x, Finset.sum_div, Real.exp_sum]
    rw [hprod]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_div_four_gaussianReal

/-- Exact $\chi^2_d$ exponential moment at rate $1/4$:
`∫ z, exp (‖z‖^2 / 4) ∂(stdGaussian E) = 2 ^ (d / 2)`. -/
theorem integral_exp_norm_sq_div_four_stdGaussian :
    ∫ z : E, Real.exp (‖z‖ ^ 2 / 4) ∂(stdGaussian E) =
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hconst : (fun z : E ↦ Real.exp (‖z‖ ^ 2 / 4)) = fun _ ↦ 1 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [hconst, hd]
    simp
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x ↦ ∑ i, x i • b i
    have hφ_meas : Measurable φ := by fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map hφ_meas.aemeasurable (by fun_prop)]
    have hprod : (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ Real.exp (‖φ x‖ ^ 2 / 4)) =
        fun x ↦ ∏ i, Real.exp (x i ^ 2 / 4) := by
      ext x
      rw [norm_sum_orthonormalBasis_sq b x, Finset.sum_div, Real.exp_sum]
    rw [hprod, integral_fintype_prod_eq_prod (fun _ y ↦ Real.exp (y ^ 2 / 4))]
    simp_rw [integral_exp_div_four_gaussianReal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf

/-- For any finite-dimensional real inner product space `E`, `z ↦ ‖z‖^2 * exp (‖z‖^2 / 4)` is
`stdGaussian E`-integrable. -/
theorem integrable_norm_sq_mul_exp_norm_sq_div_four_stdGaussian :
    Integrable (fun z : E ↦ ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) (stdGaussian E) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hconst : (fun z : E ↦ ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) = fun _ ↦ 0 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [hconst]
    exact integrable_zero _ _ _
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x ↦ ∑ i, x i • b i
    have hφ_meas : Measurable φ := by fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integrable_map_measure (by fun_prop) hφ_meas.aemeasurable]
    let F : Fin (Module.finrank ℝ E) → (Fin (Module.finrank ℝ E) → ℝ) → ℝ :=
      fun i x ↦ ∏ j : Fin (Module.finrank ℝ E),
        (if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4))
    have hsum : ((fun z : E ↦ ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) ∘ φ) =
        fun x ↦ ∑ i, F i x := by
      ext x
      simp only [Function.comp_apply]
      rw [norm_sum_orthonormalBasis_sq b x, Finset.sum_div, Real.exp_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.exp (x j ^ 2 / 4)) (Finset.mem_univ i)]
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4))
        (Finset.mem_univ i)]
      simp only [ite_true]
      have hprod_erase : (∏ j ∈ Finset.univ.erase i,
          if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4)) =
          ∏ j ∈ Finset.univ.erase i, Real.exp (x j ^ 2 / 4) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hprod_erase]
      ring
    have hint_F : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (F i) (Measure.pi fun _ ↦ gaussianReal 0 1) := fun i ↦
      Integrable.fintype_prod
        (f := fun j (y : ℝ) ↦ if j = i then y ^ 2 * Real.exp (y ^ 2 / 4) else Real.exp (y ^ 2 / 4))
        fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using integrable_sq_mul_exp_div_four_gaussianReal
          · simpa [hji] using integrable_exp_div_four_gaussianReal
    have h_sum_int : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Integrable (fun x ↦ ∑ i ∈ s, F i x) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
          ext x; exact Finset.sum_insert ha
        rw [heq]
        exact (hint_F a).add ih
    rw [hsum]
    exact h_sum_int Finset.univ

/-- Exact $\chi^2_d$ weighted exponential moment at rate $1/4$:
`∫ z, ‖z‖^2 * exp (‖z‖^2 / 4) ∂(stdGaussian E) = d * 2 ^ (d / 2 + 1)`. -/
theorem integral_norm_sq_mul_exp_norm_sq_div_four_stdGaussian :
    ∫ z : E, ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4) ∂(stdGaussian E) =
      (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hconst : (fun z : E ↦ ‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) = fun _ ↦ 0 := by
      ext z; simp [Subsingleton.elim z 0]
    rw [hconst, hd]
    simp
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
    let φ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun x ↦ ∑ i, x i • b i
    have hφ_meas : Measurable φ := by fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map hφ_meas.aemeasurable (by fun_prop)]
    let F : Fin (Module.finrank ℝ E) → (Fin (Module.finrank ℝ E) → ℝ) → ℝ :=
      fun i x ↦ ∏ j : Fin (Module.finrank ℝ E),
        (if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4))
    have hsum : (fun x : Fin (Module.finrank ℝ E) → ℝ ↦ ‖φ x‖ ^ 2 * Real.exp (‖φ x‖ ^ 2 / 4)) =
        fun x ↦ ∑ i, F i x := by
      ext x
      rw [norm_sum_orthonormalBasis_sq b x, Finset.sum_div, Real.exp_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.exp (x j ^ 2 / 4)) (Finset.mem_univ i)]
      dsimp only [F]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4))
        (Finset.mem_univ i)]
      simp only [ite_true]
      have hprod_erase : (∏ j ∈ Finset.univ.erase i,
          if j = i then x j ^ 2 * Real.exp (x j ^ 2 / 4) else Real.exp (x j ^ 2 / 4)) =
          ∏ j ∈ Finset.univ.erase i, Real.exp (x j ^ 2 / 4) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hprod_erase]
      ring
    have hint_F : ∀ i : Fin (Module.finrank ℝ E),
        Integrable (F i) (Measure.pi fun _ ↦ gaussianReal 0 1) := fun i ↦
      Integrable.fintype_prod
        (f := fun j (y : ℝ) ↦ if j = i then y ^ 2 * Real.exp (y ^ 2 / 4) else Real.exp (y ^ 2 / 4))
        fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using integrable_sq_mul_exp_div_four_gaussianReal
          · simpa [hji] using integrable_exp_div_four_gaussianReal
    have h_sum_int : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Integrable (fun x ↦ ∑ i ∈ s, F i x) (Measure.pi fun _ ↦ gaussianReal 0 1) ∧
          ∫ x : Fin (Module.finrank ℝ E) → ℝ, (∑ i ∈ s, F i x)
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
            ∑ i ∈ s, ∫ x : Fin (Module.finrank ℝ E) → ℝ, F i x
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
          ext x; exact Finset.sum_insert ha
        rw [heq]
        refine ⟨(hint_F a).add ih.1, ?_⟩
        rw [integral_add (hint_F a) ih.1, ih.2, Finset.sum_insert ha]
    rw [hsum, (h_sum_int Finset.univ).2]
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        ∫ x : Fin (Module.finrank ℝ E) → ℝ, F i x ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
          (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := fun i ↦ by
      dsimp only [F]
      rw [integral_fintype_prod_eq_prod
          (fun j y ↦ if j = i then y ^ 2 * Real.exp (y ^ 2 / 4) else Real.exp (y ^ 2 / 4)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      have h1 : ∫ y : ℝ, y ^ 2 * Real.exp (y ^ 2 / 4) ∂(gaussianReal 0 1) = 2 * Real.sqrt 2 :=
        integral_sq_mul_exp_div_four_gaussianReal
      have hrest : (∏ j ∈ Finset.univ.erase i, ∫ y : ℝ,
          (if j = i then y ^ 2 * Real.exp (y ^ 2 / 4) else Real.exp (y ^ 2 / 4))
            ∂(gaussianReal 0 1)) =
          Real.sqrt 2 ^ (Module.finrank ℝ E - 1) := by
        have hcongr : ∀ j ∈ Finset.univ.erase i,
            (∫ y : ℝ, (if j = i then y ^ 2 * Real.exp (y ^ 2 / 4) else Real.exp (y ^ 2 / 4))
              ∂(gaussianReal 0 1)) = Real.sqrt 2 := fun j hj ↦ by
          simp [(Finset.mem_erase.mp hj).1, integral_exp_div_four_gaussianReal]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [h1, hrest, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd), Nat.cast_one]
      rw [hcast]
      calc
        2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 / 2 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))
            = (2 : ℝ) ^ (1 : ℝ) *
                ((2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
                ring_nf
        _ = (2 : ℝ) ^ (1 : ℝ) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) / 2) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ ((1 : ℝ) + ((1 / 2 : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
              congr 1; ring
    simp [hterm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma compl_shiftedBall_subset_norm_gt {v R : ℝ} (hv : 0 < v) {m : E}
    (hm : ‖m‖ ≤ R / 2) :
    {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ ⊆ {z : E | R / (2 * Real.sqrt v) < ‖z‖} := by
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
  by_contra hle
  rw [not_lt] at hle
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have htri : ‖m + Real.sqrt v • z‖ ≤ R := calc
    ‖m + Real.sqrt v • z‖ ≤ ‖m‖ + ‖Real.sqrt v • z‖ := norm_add_le _ _
    _ = ‖m‖ + Real.sqrt v * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    _ ≤ R / 2 + Real.sqrt v * (R / (2 * Real.sqrt v)) := by gcongr
    _ = R := by field_simp [hs.ne']; ring
  exact absurd htri (not_le_of_gt hz)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_le_exp_sub_of_norm_gt {v R : ℝ} (hv : 0 < v) (hR : 0 < R) {z : E}
    (hz : R / (2 * Real.sqrt v) < ‖z‖) :
    1 ≤ Real.exp (-R ^ 2 / (16 * v)) * Real.exp (‖z‖ ^ 2 / 4) := by
  have hr : 0 < R / (2 * Real.sqrt v) := div_pos hR (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv))
  have hsq : R ^ 2 / (4 * v) ≤ ‖z‖ ^ 2 := by
    have h1 : (R / (2 * Real.sqrt v)) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    have h2 : (R / (2 * Real.sqrt v)) ^ 2 = R ^ 2 / (4 * v) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hv.le]; ring
    linarith
  have hdiv : R ^ 2 / (16 * v) ≤ ‖z‖ ^ 2 / 4 := by
    have hq : R ^ 2 / (16 * v) = (R ^ 2 / (4 * v)) / 4 := by ring
    linarith
  have harg : 0 ≤ -R ^ 2 / (16 * v) + ‖z‖ ^ 2 / 4 := by
    rw [neg_div]
    linarith
  rw [← Real.exp_add]
  exact Real.one_le_exp harg

/-- Tail probability bound for the complement of a shifted ball `{z : E | ‖m + √v • z‖ ≤ R}`
under `stdGaussian E` when `‖m‖ ≤ R / 2`. -/
theorem stdGaussian_compl_shiftedBall_le {v R : ℝ} (hv : 0 < v) (hR : 0 < R) {m : E}
    (hm : ‖m‖ ≤ R / 2) :
    (stdGaussian E {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ).toReal ≤
      (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-R ^ 2 / (16 * v)) := by
  let A : Set E := {z : E | ‖m + Real.sqrt v • z‖ ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
  calc
    (stdGaussian E Aᶜ).toReal
        = ∫ z : E, Aᶜ.indicator (1 : E → ℝ) z ∂(stdGaussian E) := by
            rw [integral_indicator_one hA.compl, Measure.real_def]
    _ ≤ ∫ z : E, E₀ * Real.exp (‖z‖ ^ 2 / 4) ∂(stdGaussian E) := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hA.compl)
            (integrable_exp_norm_sq_div_four_stdGaussian.const_mul E₀) fun z ↦ ?_
          by_cases hz : z ∈ Aᶜ
          · rw [Set.indicator_of_mem hz, Pi.one_apply]
            exact one_le_exp_sub_of_norm_gt hv hR (compl_shiftedBall_subset_norm_gt hv hm hz)
          · rw [Set.indicator_of_notMem hz]
            positivity
    _ = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * E₀ := by
          rw [integral_const_mul, integral_exp_norm_sq_div_four_stdGaussian, mul_comm]

/-- Truncated second-moment bound for linear observables `z ↦ ⟪u, z⟫` (`‖u‖ = 1`) on the
complement of a shifted ball `{z : E | ‖m + √v • z‖ ≤ R}` when `‖m‖ ≤ R / 2`. -/
theorem setIntegral_compl_shiftedBall_inner_sq_le {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    {m u : E} (hm : ‖m‖ ≤ R / 2) (hu : ‖u‖ = 1) :
    ∫ z in {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) ≤
      (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) *
        Real.exp (-R ^ 2 / (16 * v)) := by
  let A : Set E := {z : E | ‖m + Real.sqrt v • z‖ ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
  have hdom : Integrable (fun z : E ↦ E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)))
      (stdGaussian E) :=
    integrable_norm_sq_mul_exp_norm_sq_div_four_stdGaussian.const_mul E₀
  have hint_ind : Integrable (Aᶜ.indicator fun z : E ↦ ⟪u, z⟫_ℝ ^ 2) (stdGaussian E) := by
    refine hdom.mono ((by fun_prop : Measurable fun z : E ↦ ⟪u, z⟫_ℝ ^ 2).indicator
      hA.compl).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hnorm_rhs : ‖E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4))‖ =
        E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm_rhs]
    by_cases hz : z ∈ Aᶜ
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h := abs_real_inner_le_norm u z
        rw [hu, one_mul] at h
        nlinarith [sq_abs ⟪u, z⟫_ℝ, abs_nonneg ⟪u, z⟫_ℝ]
      have h1 := one_le_exp_sub_of_norm_gt hv hR (compl_shiftedBall_subset_norm_gt hv hm hz)
      calc
        ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * 1 := by linarith
        _ ≤ ‖z‖ ^ 2 * (E₀ * Real.exp (‖z‖ ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) := by ring
    · rw [Set.indicator_of_notMem hz, norm_zero]
      positivity
  calc
    ∫ z in Aᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E)
        = ∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ ^ 2) z ∂(stdGaussian E) := by
            rw [integral_indicator hA.compl]
    _ ≤ ∫ z : E, E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) ∂(stdGaussian E) := by
          refine integral_mono hint_ind hdom fun z ↦ ?_
          by_cases hz : z ∈ Aᶜ
          · rw [Set.indicator_of_mem hz]
            have hcs : ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
              have h := abs_real_inner_le_norm u z
              rw [hu, one_mul] at h
              nlinarith [sq_abs ⟪u, z⟫_ℝ, abs_nonneg ⟪u, z⟫_ℝ]
            have h1 := one_le_exp_sub_of_norm_gt hv hR (compl_shiftedBall_subset_norm_gt hv hm hz)
            calc
              ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * 1 := by linarith
              _ ≤ ‖z‖ ^ 2 * (E₀ * Real.exp (‖z‖ ^ 2 / 4)) :=
                    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
              _ = E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) := by ring
          · rw [Set.indicator_of_notMem hz]
            positivity
    _ = (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 1) * E₀ := by
          rw [integral_const_mul, integral_norm_sq_mul_exp_norm_sq_div_four_stdGaussian, mul_comm]

/-- Cauchy--Schwarz bound on the truncated first moment of `z ↦ ⟪u, z⟫` over `Aᶜ`. -/
theorem sq_setIntegral_compl_shiftedBall_inner_le {v R : ℝ} (hv : 0 < v) (hR : 0 < R)
    {m u : E} (hm : ‖m‖ ≤ R / 2) (hu : ‖u‖ = 1) :
    (∫ z in {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ, ⟪u, z⟫_ℝ ∂(stdGaussian E)) ^ 2 ≤
      (stdGaussian E {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ).toReal *
        ∫ z in {z : E | ‖m + Real.sqrt v • z‖ ≤ R}ᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) := by
  let A : Set E := {z : E | ‖m + Real.sqrt v • z‖ ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  let f : E → ℝ := Aᶜ.indicator fun z : E ↦ |⟪u, z⟫_ℝ|
  let g : E → ℝ := Aᶜ.indicator (1 : E → ℝ)
  have hf_meas : Measurable f :=
    ((continuous_const.inner continuous_id).abs.measurable).indicator hA.compl
  have hg_meas : Measurable g := measurable_const.indicator hA.compl
  have hf_sq_int : Integrable (fun z : E ↦ f z ^ 2) (stdGaussian E) := by
    have heq : (fun z : E ↦ f z ^ 2) = Aᶜ.indicator fun z : E ↦ ⟪u, z⟫_ℝ ^ 2 := by
      ext z
      by_cases hz : z ∈ Aᶜ <;> simp [f, hz, sq_abs]
    rw [heq]
    let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
    have hdom : Integrable (fun z : E ↦ E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)))
        (stdGaussian E) :=
      integrable_norm_sq_mul_exp_norm_sq_div_four_stdGaussian.const_mul E₀
    refine hdom.mono ((by fun_prop : Measurable fun z : E ↦ ⟪u, z⟫_ℝ ^ 2).indicator
      hA.compl).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hnorm_rhs : ‖E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4))‖ =
        E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) :=
      Real.norm_of_nonneg (by positivity)
    rw [hnorm_rhs]
    by_cases hz : z ∈ Aᶜ
    · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      have hcs : ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h := abs_real_inner_le_norm u z
        rw [hu, one_mul] at h
        nlinarith [sq_abs ⟪u, z⟫_ℝ, abs_nonneg ⟪u, z⟫_ℝ]
      have h1 := one_le_exp_sub_of_norm_gt hv hR (compl_shiftedBall_subset_norm_gt hv hm hz)
      calc
        ⟪u, z⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * 1 := by linarith
        _ ≤ ‖z‖ ^ 2 * (E₀ * Real.exp (‖z‖ ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = E₀ * (‖z‖ ^ 2 * Real.exp (‖z‖ ^ 2 / 4)) := by ring
    · rw [Set.indicator_of_notMem hz, norm_zero]
      positivity
  have hf_lp : MemLp f 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
    exact hf_sq_int
  have hg_lp : MemLp g 2 (stdGaussian E) := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    have heq : (fun z : E ↦ g z ^ 2) = g := by
      ext z
      by_cases hz : z ∈ Aᶜ <;> simp [g, hz]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator hA.compl
  have hf_lp' : MemLp f (ENNReal.ofReal 2) (stdGaussian E) := by simpa using hf_lp
  have hg_lp' : MemLp g (ENNReal.ofReal 2) (stdGaussian E) := by simpa using hg_lp
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := stdGaussian E) (f := f) (g := g) Real.HolderConjugate.two_two
    (.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
    (.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    hf_lp' hg_lp'
  have hfg_eq : (fun z : E ↦ f z * g z) = Aᶜ.indicator fun z : E ↦ |⟪u, z⟫_ℝ| := by
    ext z
    by_cases hz : z ∈ Aᶜ <;> simp [f, g, hz]
  have hsq_lhs : (∫ z in Aᶜ, ⟪u, z⟫_ℝ ∂(stdGaussian E)) ^ 2 ≤
      (∫ z : E, f z * g z ∂(stdGaussian E)) ^ 2 := by
    have h_abs : |∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z ∂(stdGaussian E)| ≤
        ∫ z : E, Aᶜ.indicator (fun z : E ↦ |⟪u, z⟫_ℝ|) z ∂(stdGaussian E) := by
      calc
        |∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z ∂(stdGaussian E)|
            ≤ ∫ z : E, ‖Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z‖ ∂(stdGaussian E) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (Aᶜ.indicator fun z : E ↦ ⟪u, z⟫_ℝ)
        _ = ∫ z : E, Aᶜ.indicator (fun z : E ↦ |⟪u, z⟫_ℝ|) z ∂(stdGaussian E) := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              by_cases hz : z ∈ Aᶜ <;> simp [hz]
    have h_eq_ind : ∫ z in Aᶜ, ⟪u, z⟫_ℝ ∂(stdGaussian E) =
        ∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z ∂(stdGaussian E) :=
      (integral_indicator hA.compl).symm
    rw [h_eq_ind, hfg_eq]
    nlinarith [sq_abs (∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z ∂(stdGaussian E)),
      abs_nonneg (∫ z : E, Aᶜ.indicator (fun z : E ↦ ⟪u, z⟫_ℝ) z ∂(stdGaussian E))]
  have hsq_rhs : (∫ z : E, f z * g z ∂(stdGaussian E)) ^ 2 ≤
      (∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) *
        (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) := by
    have hnonneg : 0 ≤ ∫ z : E, f z * g z ∂(stdGaussian E) :=
      integral_nonneg fun z ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
    have hsq := mul_self_le_mul_self hnonneg hholder
    have heq_r : ((∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) *
          (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ))) *
        ((∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) *
          (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ))) =
        (∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) *
          (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) := by
      have hf_nn : 0 ≤ ∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E) :=
        integral_nonneg fun z ↦ Real.rpow_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) z) _
      have hg_nn : 0 ≤ ∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E) :=
        integral_nonneg fun z ↦ Real.rpow_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z) _
      calc
        _ = ((∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) *
              (∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ))) *
            ((∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ)) *
              (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E)) ^ (1 / (2 : ℝ))) := by ring
        _ = _ := by
              rw [← Real.rpow_add' hf_nn (by norm_num), ← Real.rpow_add' hg_nn (by norm_num)]
              norm_num
    rw [sq]
    exact hsq.trans_eq heq_r
  have hf_int_eq : ∫ z : E, f z ^ (2 : ℝ) ∂(stdGaussian E) =
      ∫ z in Aᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) := by
    have heq : (fun z : E ↦ f z ^ (2 : ℝ)) = Aᶜ.indicator fun z : E ↦ ⟪u, z⟫_ℝ ^ 2 := by
      ext z
      by_cases hz : z ∈ Aᶜ <;> simp [f, hz, sq_abs]
    rw [heq, integral_indicator hA.compl]
  have hg_int_eq : ∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E) = (stdGaussian E Aᶜ).toReal := by
    have heq : (fun z : E ↦ g z ^ (2 : ℝ)) = Aᶜ.indicator (1 : E → ℝ) := by
      ext z
      by_cases hz : z ∈ Aᶜ <;> simp [g, hz]
    rw [heq, integral_indicator_one hA.compl, Measure.real_def]
  rw [← hf_int_eq, ← hg_int_eq, mul_comm (∫ z : E, g z ^ (2 : ℝ) ∂(stdGaussian E))]
  exact hsq_lhs.trans hsq_rhs

end ExponentialMomentsAndTail

/-! ### 5. Tilted Variance and Boundary Radial-Gradient Estimates -/

section TiltedVarianceAndGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_map_inner {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun z : E ↦ ⟪u, z⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have hL : (fun z : E ↦ ⟪u, z⟫_ℝ) = L := rfl
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu] at hmap
  simpa [hL] using hmap

/-- Positivity of `R` from the threshold inequality `R ≥ 4 √v √((d + 3) log 2 + log (d + 1))`. -/
theorem pos_radius_of_threshold {d : ℕ} {v R : ℝ} (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) ≤
      R) :
    0 < R := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have harg : 0 < ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) hlog2) hlogd1
  have hsqrt : 0 < Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) :=
    Real.sqrt_pos.mpr harg
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hs) hsqrt]

/-- Shifted-ball measure and truncation-error bounds under the radius threshold hypothesis
`R ≥ 4 * √v * √((d + 3) * log 2 + log (d + 1))` when `d ≥ 1`. -/
theorem stdGaussian_shiftedBall_measure_ge (hd : 1 ≤ Module.finrank ℝ E) {v R : ℝ}
    (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R) :
    0 < R ∧
      let E₀ := Real.exp (-R ^ 2 / (16 * v))
      let ε₀ := (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2) * E₀
      ε₀ ≤ (1 / 2) * truncatedGaussianError E v R ∧
      (1 / 2) * truncatedGaussianError E v R ≤ 1 / 2 ∧
      ∀ q : E, ‖q‖ ≤ R / (2 * v) →
        let A := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
        (stdGaussian E Aᶜ).toReal ≤ (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * E₀ ∧
        (stdGaussian E Aᶜ).toReal ≤ 1 / 16 ∧
        15 / 16 ≤ (stdGaussian E A).toReal := by
  have hR : 0 < R := pos_radius_of_threshold hv hR_lb
  refine ⟨hR, ?_⟩
  dsimp only
  let d : ℕ := Module.finrank ℝ E
  let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
  let ε₀ : ℝ := (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * E₀
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have harg_nn : 0 ≤ ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) :=
    add_nonneg (mul_nonneg (by linarith) hlog2.le) hlogd1
  have hsq_ineq :
      (4 * Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) ^ 2 ≤
        R ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg v))
      (Real.sqrt_nonneg (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)))]
  have hsq_lhs :
      (4 * Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) ^ 2 =
        16 * v * (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt harg_nn]
    ring
  have hdiv_ineq : ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) ≤ R ^ 2 / (16 * v) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hE₀_le : E₀ ≤ ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1))⁻¹ := by
    have hlog_eq : Real.log ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1)) =
        ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    have hexp : Real.exp (-R ^ 2 / (16 * v)) ≤
        Real.exp (-(((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      linarith
    rwa [← hlog_eq, Real.exp_neg, Real.exp_log (by positivity)] at hexp
  have herr_le : truncatedGaussianError E v R ≤ 1 := by
    rw [truncatedGaussianError_def]
    have h1 := mul_le_mul_of_nonneg_right hE₀_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 3) *
      ((d : ℝ) + 1))
    rw [inv_mul_cancel₀ (by positivity)] at h1
    simpa [E₀, d, mul_assoc] using h1
  have hpow_le : (2 : ℝ) ^ ((d : ℝ) / 2 + 2) ≤ (2 : ℝ) ^ (d + 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (d + 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith
  have hε₀_le : ε₀ ≤ (1 / 2) * truncatedGaussianError E v R := by
    rw [truncatedGaussianError_def]
    have hmul : (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2) ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ (d + 2) := by
      refine mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
    have hmulE := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-R ^ 2 / (16 * v))).le
    have hrhs : (1 / 2 : ℝ) * (Real.exp (-R ^ 2 / (16 * v)) * (2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1)) =
        ((d : ℝ) + 1) * (2 : ℝ) ^ (d + 2) * Real.exp (-R ^ 2 / (16 * v)) := by
      have hpow : (2 : ℝ) ^ (d + 3) = 2 * (2 : ℝ) ^ (d + 2) := by rw [pow_succ']
      rw [hpow]
      ring
    rw [hrhs]
    simpa [ε₀, E₀, d] using hmulE
  refine ⟨hε₀_le, by linarith, ?_⟩
  intro q hq
  let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
  have hm : ‖v • q‖ ≤ R / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hv.le]
    calc
      v * ‖q‖ ≤ v * (R / (2 * v)) := mul_le_mul_of_nonneg_left hq hv.le
      _ = R / 2 := by field_simp [hv.ne']
  have htail := stdGaussian_compl_shiftedBall_le (E := E) hv hR hm
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  have h16_pow : (16 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1) := by
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hpow2 : (2 : ℝ) ^ (3.5 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2_35 : (8 : ℝ) ≤ (2 : ℝ) ^ (3.5 : ℝ) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    nlinarith
  have htail16 : (2 : ℝ) ^ ((d : ℝ) / 2) * E₀ ≤ 1 / 16 := by
    have hstep := mul_le_mul_of_nonneg_left hE₀_le
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2))
    have hpow_sum : (2 : ℝ) ^ (d + 3) = (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 3) := by
      rw [← Real.rpow_natCast (2 : ℝ) (d + 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hsimp : (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1))⁻¹ =
        ((2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1))⁻¹ := by
      rw [hpow_sum]
      field_simp [(by positivity : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0)]
    rw [hsimp] at hstep
    have hinv : ((2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1))⁻¹ ≤ (16 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) h16_pow
    linarith [show (16 : ℝ)⁻¹ = 1 / 16 by norm_num]
  have hAc_le16 : (stdGaussian E Aᶜ).toReal ≤ 1 / 16 := htail.trans htail16
  have hsum_prob : (stdGaussian E A).toReal + (stdGaussian E Aᶜ).toReal = 1 := by
    have hcompl : (stdGaussian E Aᶜ) = 1 - stdGaussian E A := by
      simpa using measure_compl hA_meas (measure_ne_top (stdGaussian E) A)
    have hle1 : stdGaussian E A ≤ 1 :=
      (measure_mono (Set.subset_univ A)).trans (measure_univ (μ := stdGaussian E)).le
    have h1 := congrArg ENNReal.toReal hcompl
    rw [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    linarith
  refine ⟨htail, hAc_le16, by linarith⟩

/-- Second-derivative variance bounds along rays `t ↦ H(t • p)` for `‖p‖ ≤ R / (2 * v)` and
`t ∈ [0, 1]`. -/
theorem secondDeriv_truncatedGaussianCGF_slice_bounds (hd : 1 ≤ Module.finrank ℝ E) {v R : ℝ}
    (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R)
    {p : E} (hp : ‖p‖ ≤ R / (2 * v)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let ε₀ := (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2 + 2) *
      Real.exp (-R ^ 2 / (16 * v))
    (1 - ε₀) * v * ‖p‖ ^ 2 ≤
        deriv (deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p))) t ∧
      deriv (deriv (fun s : ℝ ↦ truncatedGaussianCGF E v R (s • p))) t ≤
        (1 + ε₀) * v * ‖p‖ ^ 2 := by
  obtain ⟨hR, -, -, hmeas_tail⟩ := stdGaussian_shiftedBall_measure_ge hd hv hR_lb
  by_cases hp0 : p = 0
  · subst hp0
    simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    have hconst : (fun s : ℝ ↦ truncatedGaussianCGF E v R (0 : E)) = fun _ ↦ 0 := by
      ext _; exact truncatedGaussianCGF_zero hv hR
    simp [hconst]
  · let d : ℕ := Module.finrank ℝ E
    let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
    let ε₀ : ℝ := (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * E₀
    let q : E := t • p
    have hq_norm : ‖q‖ ≤ R / (2 * v) := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc
        t * ‖p‖ ≤ 1 * ‖p‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg p)
        _ = ‖p‖ := one_mul _
        _ ≤ R / (2 * v) := hp
    obtain ⟨htail_exp, hAc_16, hA_15⟩ := hmeas_tail q hq_norm
    let A : Set E := {z : E | ‖v • q + Real.sqrt v • z‖ ≤ R}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
        measurable_const
    have hA_pos : 0 < stdGaussian E A := (stdGaussian_shiftedBallEvent_pos (E := E) hv hR q).1
    have hprob_cond : IsProbabilityMeasure ((stdGaussian E)[|A]) :=
      cond_isProbabilityMeasure hA_pos.ne'
    let u : E := ‖p‖⁻¹ • p
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hp0
    let X : E → ℝ := fun z ↦ ⟪u, z⟫_ℝ
    let T : E → E := fun z ↦ v • q + Real.sqrt v • z
    have hT_meas : Measurable T := (continuous_const.add (continuous_const_smul _)).measurable
    have hp_eq : p = ‖p‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0)]
    have hcomp_eq : (fun w : E ↦ ⟪p, w⟫_ℝ) ∘ T =
        fun z : E ↦ ⟪p, v • q⟫_ℝ + (Real.sqrt v * ‖p‖) * X z := by
      ext z
      simp only [Function.comp_apply, T, X, inner_add_right, real_inner_smul_right]
      nth_rw 2 [hp_eq]
      rw [real_inner_smul_left]
      ring
    have hvar_eq : Var[fun w : E ↦ ⟪p, w⟫_ℝ; truncatedGaussianTilted E v R q] =
        v * ‖p‖ ^ 2 * Var[X; (stdGaussian E)[|A]] := by
      rw [truncatedGaussianTilted_eq_map_cond hv hR q,
        variance_map (by fun_prop) hT_meas.aemeasurable, hcomp_eq,
        variance_const_add (by fun_prop) _, variance_const_mul]
      congr 1
      rw [mul_pow, Real.sq_sqrt hv.le]
    rw [secondDeriv_truncatedGaussianCGF_slice hv hR p t, hvar_eq]
    have hX_map : (stdGaussian E).map X = gaussianReal 0 1 := stdGaussian_map_inner hu
    have hX_memLp : MemLp X 2 (stdGaussian E) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      change Integrable ((fun y : ℝ ↦ y ^ 2) ∘ X) (stdGaussian E)
      rw [← integrable_map_measure (by fun_prop) (by fun_prop : Measurable X).aemeasurable, hX_map]
      exact integrable_sq_gaussianReal
    have hX_int1 : Integrable X (stdGaussian E) := hX_memLp.integrable one_le_two
    have hX_int2 : Integrable (fun z : E ↦ X z ^ 2) (stdGaussian E) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)] at hX_memLp
      simpa using hX_memLp
    have hEX : ∫ z : E, X z ∂(stdGaussian E) = 0 := by
      change ∫ z : E, id (X z) ∂(stdGaussian E) = 0
      rw [← integral_map (by fun_prop : Measurable X).aemeasurable
        (by fun_prop : Continuous (id : ℝ → ℝ)).aestronglyMeasurable, hX_map]
      exact integral_id_gaussianReal
    have hEX2 : ∫ z : E, X z ^ 2 ∂(stdGaussian E) = 1 := by
      change ∫ z : E, (fun y : ℝ ↦ y ^ 2) (X z) ∂(stdGaussian E) = 1
      rw [← integral_map (by fun_prop : Measurable X).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).aestronglyMeasurable, hX_map]
      exact integral_sq_gaussianReal
    have hX_memLp_cond : MemLp X 2 ((stdGaussian E)[|A]) := by
      rw [memLp_two_iff_integrable_sq (by fun_prop), ProbabilityTheory.cond]
      exact (hX_int2.restrict).smul_measure (ENNReal.inv_ne_top.mpr hA_pos.ne')
    have hpA_pos : 0 < (stdGaussian E A).toReal :=
      ENNReal.toReal_pos hA_pos.ne' (measure_ne_top _ _)
    have hvar_cond : Var[X; (stdGaussian E)[|A]] =
        (stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ^ 2 ∂(stdGaussian E)) -
          ((stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ∂(stdGaussian E))) ^ 2 := by
      rw [variance_eq_sub hX_memLp_cond, ProbabilityTheory.cond, integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, smul_eq_mul]
      simp only [Pi.pow_apply]
    have hsplit1 : ∫ z in A, X z ∂(stdGaussian E) = -∫ z in Aᶜ, X z ∂(stdGaussian E) := by
      have h := integral_add_compl hA_meas hX_int1
      linarith [hEX]
    have hsplit2 : ∫ z in A, X z ^ 2 ∂(stdGaussian E) =
        1 - ∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E) := by
      have h := integral_add_compl hA_meas hX_int2
      linarith [hEX2]
    have hI2_le1 : ∫ z in A, X z ^ 2 ∂(stdGaussian E) ≤ 1 := by
      have hnn : 0 ≤ ∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E) := integral_nonneg fun _ ↦ sq_nonneg _
      linarith [hsplit2]
    have hAc_eq : (stdGaussian E Aᶜ).toReal = 1 - (stdGaussian E A).toReal := by
      have hcompl : (stdGaussian E Aᶜ) = 1 - stdGaussian E A := by
        simpa using measure_compl hA_meas (measure_ne_top (stdGaussian E) A)
      have hle1 : stdGaussian E A ≤ 1 :=
        (measure_mono (Set.subset_univ A)).trans (measure_univ (μ := stdGaussian E)).le
      have h1 := congrArg ENNReal.toReal hcompl
      rwa [ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one] at h1
    have hpA_le1 : (stdGaussian E A).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono (Set.subset_univ A)).trans (measure_univ (μ := stdGaussian E)).le)
      simpa using h
    have hvar_upper : Var[X; (stdGaussian E)[|A]] ≤ 1 + ε₀ := by
      have hpA_half : (1 / 2 : ℝ) ≤ (stdGaussian E A).toReal := by linarith
      have hsub_nn : 0 ≤ ((stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ∂(stdGaussian E))) ^ 2 :=
        sq_nonneg _
      have hinv_le : (stdGaussian E A).toReal⁻¹ ≤ 1 + 2 * (stdGaussian E Aᶜ).toReal := by
        have hid : (stdGaussian E A).toReal⁻¹ =
            1 + (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal := by
          rw [hAc_eq]
          field_simp [hpA_pos.ne']
          ring
        have hdiv : (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ≤
            2 * (stdGaussian E Aᶜ).toReal := by
          rw [div_le_iff₀ hpA_pos]
          nlinarith [ENNReal.toReal_nonneg (a := stdGaussian E Aᶜ)]
        linarith
      have hpow_mono : (2 : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2) := by
        have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have h2 : (2 : ℝ) ^ ((d : ℝ) / 2 + 2) = 2 * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) := by
          rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((d : ℝ) / 2 + 1)]
      have h2tail : 2 * (stdGaussian E Aᶜ).toReal ≤ ε₀ := by
        calc
          2 * (stdGaussian E Aᶜ).toReal ≤ 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) := by linarith
          _ = (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * E₀ := by
                rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
          _ ≤ (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 2) * E₀ :=
                mul_le_mul_of_nonneg_right hpow_mono (Real.exp_pos _).le
      calc
        Var[X; (stdGaussian E)[|A]]
            ≤ (stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ^ 2 ∂(stdGaussian E)) := by linarith
        _ ≤ (stdGaussian E A).toReal⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hI2_le1 (inv_nonneg.mpr hpA_pos.le)
        _ = (stdGaussian E A).toReal⁻¹ := mul_one _
        _ ≤ 1 + 2 * (stdGaussian E Aᶜ).toReal := hinv_le
        _ ≤ 1 + ε₀ := by linarith
    have hvar_lower : 1 - ε₀ ≤ Var[X; (stdGaussian E)[|A]] := by
      have hm_v : ‖v • q‖ ≤ R / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hv.le]
        calc
          v * ‖q‖ ≤ v * (R / (2 * v)) := mul_le_mul_of_nonneg_left hq_norm hv.le
          _ = R / 2 := by field_simp [hv.ne']
      have hcs := sq_setIntegral_compl_shiftedBall_inner_le (E := E) hv hR hm_v hu
      have hI2c := setIntegral_compl_shiftedBall_inner_sq_le (E := E) hv hR hm_v hu
      have h1_le_inv : 1 ≤ (stdGaussian E A).toReal⁻¹ := by
        rw [one_le_inv₀ hpA_pos]
        exact hpA_le1
      have hterm1 : ∫ z in A, X z ^ 2 ∂(stdGaussian E) ≤
          (stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ^ 2 ∂(stdGaussian E)) :=
        le_mul_of_one_le_left (integral_nonneg fun _ ↦ sq_nonneg _) h1_le_inv
      have hterm2 : ((stdGaussian E A).toReal⁻¹ * (∫ z in A, X z ∂(stdGaussian E))) ^ 2 ≤
          ((stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ^ 2) *
            ∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E) := by
        rw [hsplit1, mul_neg, neg_sq, mul_pow, inv_pow]
        have hstep : ((stdGaussian E A).toReal ^ 2)⁻¹ * (∫ z in Aᶜ, X z ∂(stdGaussian E)) ^ 2 ≤
            ((stdGaussian E A).toReal ^ 2)⁻¹ *
              ((stdGaussian E Aᶜ).toReal * ∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (stdGaussian E A).toReal))
        exact hstep.trans_eq (by ring)
      have hcoeff : 1 + (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ^ 2 ≤ 2 := by
        have hnum : (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ^ 2 ≤
            (1 / 16 : ℝ) / (15 / 16 : ℝ) ^ 2 := by
          refine div_le_div₀ (by norm_num) hAc_16 (by positivity) ?_
          nlinarith
        linarith
      have hI2c_nn : 0 ≤ ∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E) := integral_nonneg fun _ ↦ sq_nonneg _
      have h2I2c : (1 + (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ^ 2) *
          (∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E)) ≤ ε₀ := by
        calc
          (1 + (stdGaussian E Aᶜ).toReal / (stdGaussian E A).toReal ^ 2) *
              (∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E))
              ≤ 2 * (∫ z in Aᶜ, X z ^ 2 ∂(stdGaussian E)) :=
                mul_le_mul_of_nonneg_right hcoeff hI2c_nn
          _ ≤ 2 * ((d : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * E₀) := by linarith
          _ = ε₀ := by
                have h2 : (2 : ℝ) ^ ((d : ℝ) / 2 + 2) = 2 * (2 : ℝ) ^ ((d : ℝ) / 2 + 1) := by
                  rw [show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
                    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
                  ring
                dsimp only [ε₀]
                rw [h2]; ring
      linarith [hvar_cond, hsplit2, hterm1, hterm2]
    have hcoeff_nn : 0 ≤ v * ‖p‖ ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Boundary radial-gradient estimate: at `‖p‖ = R / (2 * v)`, `‖∇H(p) - v p‖ < R / 4`. -/
theorem norm_gradient_truncatedGaussianCGF_sub_smul_le (hd : 1 ≤ Module.finrank ℝ E) {v R : ℝ}
    (hv : 0 < v)
    (hR_lb : 4 * Real.sqrt v *
      Real.sqrt (((Module.finrank ℝ E : ℝ) + 3) * Real.log 2 +
        Real.log ((Module.finrank ℝ E : ℝ) + 1)) ≤ R)
    {p : E} (hp : ‖p‖ = R / (2 * v)) :
    let E₀ := Real.exp (-R ^ 2 / (16 * v))
    let B := 16 * Real.sqrt v / 15 *
      Real.sqrt ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) * E₀)
    ‖∇ (truncatedGaussianCGF E v R) p - v • p‖ ≤ B ∧ B < R / 4 := by
  obtain ⟨hR, -, -, hmeas_tail⟩ := stdGaussian_shiftedBall_measure_ge hd hv hR_lb
  obtain ⟨htail_exp, hAc_16, hA_15⟩ := hmeas_tail p hp.le
  let d : ℕ := Module.finrank ℝ E
  let E₀ : ℝ := Real.exp (-R ^ 2 / (16 * v))
  let A : Set E := {z : E | ‖v • p + Real.sqrt v • z‖ ≤ R}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_const.add (continuous_const_smul _)).norm.measurable
      measurable_const
  have hA_pos : 0 < stdGaussian E A := (stdGaussian_shiftedBallEvent_pos (E := E) hv hR p).1
  have hpA_pos : 0 < (stdGaussian E A).toReal := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top _ _)
  have hint_id : Integrable (fun z : E ↦ z) (stdGaussian E) := by
    have hdom : Integrable (fun z : E ↦ (1 : ℝ) + 4 * Real.exp (‖z‖ ^ 2 / 4)) (stdGaussian E) :=
      (integrable_const _).add (integrable_exp_norm_sq_div_four_stdGaussian.const_mul 4)
    refine hdom.mono measurable_id.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_le : ‖z‖ ^ 2 / 4 ≤ Real.exp (‖z‖ ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (‖z‖ ^ 2 / 4)]
    have hsq : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    linarith
  have hint_zero : ∫ z : E, z ∂(stdGaussian E) = 0 := by
    have hsym : ∫ z : E, z ∂(stdGaussian E) = ∫ z : E, -z ∂(stdGaussian E) := by
      conv_lhs => rw [← map_neg_stdGaussian (E := E)]
      exact integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    rw [integral_neg] at hsym
    have h2 : (2 : ℝ) • ∫ z : E, z ∂(stdGaussian E) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hsym
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  let T : E → E := fun z ↦ v • p + Real.sqrt v • z
  have hT_meas : Measurable T := (continuous_const.add (continuous_const_smul _)).measurable
  have hgrad_diff : ∇ (truncatedGaussianCGF E v R) p - v • p =
      -(Real.sqrt v * (stdGaussian E A).toReal⁻¹) • ∫ z in Aᶜ, z ∂(stdGaussian E) := by
    rw [gradient_truncatedGaussianCGF hv hR p, truncatedGaussianTilted_eq_map_cond hv hR p]
    have hmap_int : ∫ w : E, w ∂(Measure.map T ((stdGaussian E)[|A])) =
        ∫ z : E, T z ∂((stdGaussian E)[|A]) := by
      change ∫ w : E, id w ∂(Measure.map T ((stdGaussian E)[|A])) = _
      exact integral_map hT_meas.aemeasurable measurable_id.aestronglyMeasurable
    rw [show (Measure.map (fun z : E ↦ v • p + Real.sqrt v • z) ((stdGaussian E)[|A])) =
        Measure.map T ((stdGaussian E)[|A]) from rfl, hmap_int]
    have hcond_T : ∫ z : E, T z ∂((stdGaussian E)[|A]) =
        v • p + (Real.sqrt v * (stdGaussian E A).toReal⁻¹) •
          ∫ z in A, z ∂(stdGaussian E) := by
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv]
      have hadd : ∫ z in A, T z ∂(stdGaussian E) =
          ∫ z in A, v • p ∂(stdGaussian E) +
            ∫ z in A, Real.sqrt v • z ∂(stdGaussian E) :=
        integral_add (integrable_const _).restrict (hint_id.smul (Real.sqrt v)).restrict
      dsimp only [T] at hadd ⊢
      rw [hadd, integral_const, integral_smul, Measure.real_def, Measure.restrict_apply_univ,
        smul_add, smul_smul, inv_mul_cancel₀ hpA_pos.ne', one_smul, smul_smul]
      congr 1
      rw [mul_comm]
    have hsplit : ∫ z in A, z ∂(stdGaussian E) = -∫ z in Aᶜ, z ∂(stdGaussian E) := by
      have h := integral_add_compl hA_meas hint_id
      exact eq_neg_of_add_eq_zero_left (by simpa [hint_zero] using h)
    rw [hcond_T, hsplit, smul_neg, neg_smul]
    abel
  let y : E := ∫ z in Aᶜ, z ∂(stdGaussian E)
  have hy_norm : ‖y‖ ≤ Real.sqrt (stdGaussian E Aᶜ).toReal := by
    by_cases hy0 : y = 0
    · simp [hy0, Real.sqrt_nonneg]
    · let u : E := ‖y‖⁻¹ • y
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hy0
      have hy_inner : ‖y‖ = ∫ z in Aᶜ, ⟪u, z⟫_ℝ ∂(stdGaussian E) := by
        rw [integral_inner hint_id.restrict u]
        dsimp only [y, u]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        field_simp [hpos.ne']
      have hm : ‖v • p‖ ≤ R / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hv.le, hp]
        exact le_of_eq (by field_simp [hv.ne'])
      have hcs := sq_setIntegral_compl_shiftedBall_inner_le (E := E) hv hR hm hu
      have hX_map : (stdGaussian E).map (fun z : E ↦ ⟪u, z⟫_ℝ) = gaussianReal 0 1 :=
        stdGaussian_map_inner hu
      have hEX2 : ∫ z : E, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) = 1 := by
        change ∫ z : E, (fun t : ℝ ↦ t ^ 2) (⟪u, z⟫_ℝ) ∂(stdGaussian E) = 1
        rw [← integral_map (by fun_prop : Measurable fun z : E ↦ ⟪u, z⟫_ℝ).aemeasurable
          (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable, hX_map]
        exact integral_sq_gaussianReal
      have hI2_le1 : ∫ z in Aᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) ≤ 1 := by
        have hint2 : Integrable (fun z : E ↦ ⟪u, z⟫_ℝ ^ 2) (stdGaussian E) := by
          change Integrable ((fun t : ℝ ↦ t ^ 2) ∘ fun z : E ↦ ⟪u, z⟫_ℝ) (stdGaussian E)
          rw [← integrable_map_measure (by fun_prop)
            (by fun_prop : Measurable fun z : E ↦ ⟪u, z⟫_ℝ).aemeasurable, hX_map]
          exact integrable_sq_gaussianReal
        calc
          ∫ z in Aᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E)
              ≤ ∫ z : E, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) :=
                setIntegral_le_integral hint2 (.of_forall fun _ ↦ sq_nonneg _)
          _ = 1 := hEX2
      have hsq : ‖y‖ ^ 2 ≤ (stdGaussian E Aᶜ).toReal := by
        rw [hy_inner]
        calc
          (∫ z in Aᶜ, ⟪u, z⟫_ℝ ∂(stdGaussian E)) ^ 2
              ≤ (stdGaussian E Aᶜ).toReal * ∫ z in Aᶜ, ⟪u, z⟫_ℝ ^ 2 ∂(stdGaussian E) := hcs
          _ ≤ (stdGaussian E Aᶜ).toReal * 1 :=
                mul_le_mul_of_nonneg_left hI2_le1 ENNReal.toReal_nonneg
          _ = (stdGaussian E Aᶜ).toReal := mul_one _
      exact Real.le_sqrt_of_sq_le hsq
  have hnorm_diff : ‖∇ (truncatedGaussianCGF E v R) p - v • p‖ ≤
      16 * Real.sqrt v / 15 * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) := by
    rw [hgrad_diff, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hpA_pos.le))]
    have hinv_le : (stdGaussian E A).toReal⁻¹ ≤ 16 / 15 := by
      rw [inv_le_iff_one_le_mul₀' hpA_pos]
      linarith
    have hsqrt_le : Real.sqrt (stdGaussian E Aᶜ).toReal ≤
        Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) :=
      Real.sqrt_le_sqrt htail_exp
    calc
      Real.sqrt v * (stdGaussian E A).toReal⁻¹ * ‖y‖
          ≤ Real.sqrt v * (16 / 15) * ‖y‖ := by gcongr
      _ ≤ Real.sqrt v * (16 / 15) * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) := by
            gcongr; exact hy_norm.trans hsqrt_le
      _ = 16 * Real.sqrt v / 15 * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) := by ring
  have hB_lt_sqrtv : 16 * Real.sqrt v / 15 * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) <
      Real.sqrt v := by
    have hE₀_le16 : (2 : ℝ) ^ ((d : ℝ) / 2) * E₀ ≤ 1 / 16 := by
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogd1 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
      have harg_nn : 0 ≤ ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) :=
        add_nonneg (mul_nonneg (by linarith) hlog2.le) hlogd1
      have hsq_ineq :
          (4 * Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) ^ 2 ≤
            R ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg v))
          (Real.sqrt_nonneg (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)))]
      have hsq_lhs :
          (4 * Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) ^ 2 =
            16 * v * (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt harg_nn]
        ring
      have hdiv_ineq : ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) ≤ R ^ 2 / (16 * v) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hE₀_le : E₀ ≤ ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1))⁻¹ := by
        have hlog_eq : Real.log ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1)) =
            ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast; ring
        have hexp : Real.exp (-R ^ 2 / (16 * v)) ≤
            Real.exp (-(((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div]; linarith
        rwa [← hlog_eq, Real.exp_neg, Real.exp_log (by positivity)] at hexp
      have h16_pow : (16 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1) := by
        have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hpow2 : (2 : ℝ) ^ (3.5 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2 + 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2_35 : (8 : ℝ) ≤ (2 : ℝ) ^ (3.5 : ℝ) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        nlinarith
      have hstep := mul_le_mul_of_nonneg_left hE₀_le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2))
      have hpow_sum : (2 : ℝ) ^ (d + 3) =
          (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 + 3) := by
        rw [← Real.rpow_natCast (2 : ℝ) (d + 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have hsimp : (2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ (d + 3) * ((d : ℝ) + 1))⁻¹ =
          ((2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1))⁻¹ := by
        rw [hpow_sum]
        field_simp [(by positivity : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0)]
      rw [hsimp] at hstep
      have hinv : ((2 : ℝ) ^ ((d : ℝ) / 2 + 3) * ((d : ℝ) + 1))⁻¹ ≤ (16 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) h16_pow
      linarith [show (16 : ℝ)⁻¹ = 1 / 16 by norm_num]
    have hsqrt16 : Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀) ≤ 1 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    calc
      16 * Real.sqrt v / 15 * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) / 2) * E₀)
          ≤ 16 * Real.sqrt v / 15 * (1 / 4) := by gcongr
      _ = 4 / 15 * Real.sqrt v := by ring
      _ < Real.sqrt v := by linarith [Real.sqrt_pos.mpr hv]
  have hsqrtv_lt_R4 : Real.sqrt v < R / 4 := by
    have hexp_lt4 : Real.exp 1 < 4 := by
      have hb := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
      have hsum : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / m.factorial) = 8 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      rw [hsum, abs_sub_le_iff] at hb
      linarith
    have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlogd1_ge : Real.log 2 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have harg_gt1 : 1 < ((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1) := by nlinarith
    have hsqrt_gt1 : 1 < Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) harg_gt1
    have hR4 : Real.sqrt v * Real.sqrt (((d : ℝ) + 3) * Real.log 2 + Real.log ((d : ℝ) + 1)) ≤
        R / 4 := by linarith
    have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    nlinarith
  exact ⟨hnorm_diff, hB_lt_sqrtv.trans hsqrtv_lt_R4⟩

end TiltedVarianceAndGradient

end PaperLib.ProbabilityTheory
