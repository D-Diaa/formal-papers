/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian $L^r$-Poincaré Inequality for Isotropic Gaussian Measures

This module establishes the dimension-free $L^r$-Poincaré inequality ($1 \le r < \infty$) for
standard and isotropic centered Gaussian probability measures on finite-dimensional real inner
product spaces via Pisier's rotational interpolation method, together with its specialization to
smooth compactly supported functions on Euclidean space and linear lower-bound sharpness witnesses.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.gaussianAbsMoment`: the $r$-th absolute moment
  $M_r = \int_{\mathbb{R}} |t|^r\,d\mathcal{N}(0, 1)(t)$ of the one-dimensional standard Gaussian.
* `PaperLib.ProbabilityTheory.isotropicGaussian`: the isotropic centered Gaussian probability
  measure $N_\xi = (x \mapsto \xi x)_* \gamma_E$ on a finite-dimensional real inner product space.

## Main results

* `PaperLib.ProbabilityTheory.integrable_abs_rpow_gaussianReal_zero_one`,
  `PaperLib.ProbabilityTheory.gaussianAbsMoment_pos`,
  `PaperLib.ProbabilityTheory.integrable_abs_inner_rpow_stdGaussian`,
  `PaperLib.ProbabilityTheory.integral_abs_inner_rpow_stdGaussian`,
  `PaperLib.ProbabilityTheory.integrable_norm_rpow_stdGaussian`: finiteness, strict positivity,
  and rotational scaling of one-dimensional, directional, and norm Gaussian $r$-th moments.
* `PaperLib.ProbabilityTheory.integral_abs_sub_integral_rpow_stdGaussian_le`,
  `PaperLib.ProbabilityTheory.eLpNorm_sub_integral_stdGaussian_le_of_bdd`: Gaussian
  $L^r$-Poincaré inequality for $C^1$ functions with uniformly bounded values and gradient.
* `PaperLib.ProbabilityTheory.stdGaussian_lr_poincare`: extension via smooth radial cutoffs and
  dominated convergence to all $C^1$ functions $f \in L^r(\gamma_E)$ with
  $\nabla f \in L^r(\gamma_E; E)$.
* `PaperLib.ProbabilityTheory.isotropicGaussian_lr_poincare`: scaling extension to isotropic
  centered Gaussian measures $N_\xi$ ($\xi > 0$).
* `PaperLib.ProbabilityTheory.euclidean_ccinfty_isotropicGaussian_lr_poincare`: specialization to
  $\mathcal{N}(0, \xi^2 I_d)$ and $C_c^\infty(\mathbb{R}^d)$ for $d \ge 1$.
* `PaperLib.ProbabilityTheory.exists_ccinfty_isotropicGaussian_lr_poincare_pos`,
  `PaperLib.ProbabilityTheory.isotropicGaussian_coord_moments`,
  `PaperLib.ProbabilityTheory.isotropicGaussian_poincare_const_lower_bound`: non-vacuity in
  $C_c^\infty(\mathbb{R}^d)$ and sharp linear lower bound $D \ge \xi M_r^{1/r}$.

## References

* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis
  (Varenna, 1985), Lecture Notes in Math. 1206, Springer, 1986, pp. 167–241,
  `doi:10.1007/BFb0076302`.
* E. Milman, *On the role of convexity in isoperimetry, spectral gap and concentration*,
  Invent. Math. 177 (2009), no. 1, 1–43, Theorem 2.4, `doi:10.1007/s00222-009-0175-9`.
* M. Ledoux, *The Concentration of Measure Phenomenon*, Math. Surveys Monogr. 89, Amer. Math.
  Soc., 2001, `doi:10.1090/surv/089`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford Univ. Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* V. I. Bogachev, *Gaussian Measures*, Math. Surveys Monogr. 62, Amer. Math. Soc., 1998,
  `doi:10.1090/surv/062`.

## Tags

Gaussian Poincaré inequality, Pisier rotational interpolation, absolute Gaussian moments,
isotropic Gaussian measure
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace PaperLib.ProbabilityTheory

/-! ### 1. One-Dimensional and Directional Gaussian Absolute Moments -/

section Moments

/-- The $r$-th absolute moment $M_r = \int_{\mathbb{R}} |t|^r\,d\mathcal{N}(0, 1)(t)$ of the
one-dimensional standard normal distribution. -/
def gaussianAbsMoment (r : ℝ) : ℝ :=
  ∫ t : ℝ, |t| ^ r ∂(gaussianReal 0 1)

/-- For every $1 \le r < \infty$, the function $t \mapsto |t|^r$ is integrable under the
one-dimensional standard Gaussian measure `gaussianReal 0 1`. -/
theorem integrable_abs_rpow_gaussianReal_zero_one {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun t : ℝ ↦ |t| ^ r) (gaussianReal 0 1) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrpow : ∀ u : ℝ, 0 ≤ u → u ^ r ≤ r ^ r * Real.exp u := by
    intro u hu
    have h1 : u / r ≤ Real.exp (u / r) := by
      have := Real.add_one_le_exp (u / r)
      linarith
    have h2 : (u / r) ^ r ≤ (Real.exp (u / r)) ^ r :=
      Real.rpow_le_rpow (div_nonneg hu hr0.le) h1 hr0.le
    rw [Real.div_rpow hu hr0.le, ← Real.exp_mul, div_mul_cancel₀ _ hr0.ne'] at h2
    have h3 := (div_le_iff₀ (Real.rpow_pos_of_pos hr0 r)).mp h2
    linarith
  have hdom : Integrable (fun t : ℝ ↦
      (r ^ r * Real.exp 1 * (√(2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hsmul : Integrable (fun t : ℝ ↦ |t| ^ r * (gaussianPDF 0 1 t).toReal) volume := by
    refine hdom.mono'
      (((continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable).mul
        (measurable_gaussianPDF 0 1).ennreal_toReal.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ ?_)
    have hpdf_nonneg : 0 ≤ gaussianPDFReal 0 1 t := gaussianPDFReal_nonneg 0 1 t
    rw [toReal_gaussianPDF, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) hpdf_nonneg)]
    have hlin : |t| ≤ 1 + t ^ 2 / 4 := by
      have hsq : 0 ≤ (|t| - 2) ^ 2 := sq_nonneg _
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    calc |t| ^ r * gaussianPDFReal 0 1 t
        = (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * |t| ^ r := by
          simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
          ring
      _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * (r ^ r * Real.exp |t|) := by
          gcongr
          exact hrpow |t| (abs_nonneg t)
      _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
            (r ^ r * Real.exp (1 + t ^ 2 / 4)) := by
          gcongr
      _ = (r ^ r * Real.exp 1 * (√(2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [Real.exp_add]
          have hexp : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 4) =
              Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [← Real.exp_add]
            ring_nf
          calc (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
                (r ^ r * (Real.exp 1 * Real.exp (t ^ 2 / 4)))
              = (r ^ r * Real.exp 1 * (√(2 * Real.pi))⁻¹) *
                  (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 4)) := by ring
            _ = (r ^ r * Real.exp 1 * (√(2 * Real.pi))⁻¹) *
                  Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
                rw [hexp]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mpr hsmul

/-- For every $1 \le r < \infty$, the Gaussian $r$-th absolute moment `gaussianAbsMoment r` is
strictly positive. -/
theorem gaussianAbsMoment_pos {r : ℝ} (hr : 1 ≤ r) : 0 < gaussianAbsMoment r := by
  have hint_g : Integrable (fun t : ℝ ↦ |t| ^ r) (gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal_zero_one hr
  have heq : gaussianAbsMoment r = ∫ t : ℝ, |t| ^ r * gaussianPDFReal 0 1 t := by
    rw [gaussianAbsMoment, integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext t; rw [smul_eq_mul, mul_comm]
  have hint_pdf : Integrable (fun t : ℝ ↦ |t| ^ r * gaussianPDFReal 0 1 t) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint_g
    have hsmul := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp hint_g
    simpa [toReal_gaussianPDF] using hsmul
  have hnonneg : 0 ≤ fun t : ℝ ↦ |t| ^ r * gaussianPDFReal 0 1 t := fun t ↦
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 t)
  have hset_le : ∫ t in Set.Icc (1 : ℝ) 2, |t| ^ r * gaussianPDFReal 0 1 t ≤
      ∫ t : ℝ, |t| ^ r * gaussianPDFReal 0 1 t :=
    setIntegral_le_integral hint_pdf (ae_of_all _ hnonneg)
  let c : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-2)
  have hc_pos : 0 < c := by positivity
  have hc_le : ∀ t ∈ Set.Icc (1 : ℝ) 2, c ≤ |t| ^ r * gaussianPDFReal 0 1 t := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    have habs_ge : 1 ≤ |t| := ht1.trans (le_abs_self t)
    have hrpow_ge : 1 ≤ |t| ^ r := Real.one_le_rpow habs_ge (zero_le_one.trans hr)
    have htsq : -2 ≤ -t ^ 2 / 2 := by nlinarith
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr htsq
    have hpdf_ge : c ≤ gaussianPDFReal 0 1 t := by
      simp only [c, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    calc c = 1 * c := (one_mul c).symm
      _ ≤ |t| ^ r * gaussianPDFReal 0 1 t :=
          mul_le_mul hrpow_ge hpdf_ge hc_pos.le (by positivity)
  have hc_int : ∫ _t in Set.Icc (1 : ℝ) 2, c ≤
      ∫ t in Set.Icc (1 : ℝ) 2, |t| ^ r * gaussianPDFReal 0 1 t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_pdf.integrableOn measurableSet_Icc hc_le
  have hc_val : ∫ _t in Set.Icc (1 : ℝ) 2, c = c := by
    simp only [MeasureTheory.integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      Set.univ_inter, Real.volume_real_Icc, smul_eq_mul]
    norm_num
  linarith

section InnerAndNormMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_innerSL_stdGaussian (w : E) :
    (stdGaussian E).map (innerSL ℝ w) =
      (gaussianReal 0 1).map (fun s : ℝ ↦ ‖w‖ * s) := by
  have h1 := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm ℝ w] at h1
  have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) ‖w‖
  rw [h1, h2]
  congr 1 <;> [simp; (ext; simp)]

/-- For every finite-dimensional real inner product space `E`, vector `w : E`, and `1 ≤ r`, the
directional absolute power `y ↦ |⟪w, y⟫| ^ r` is integrable under `stdGaussian E`. -/
theorem integrable_abs_inner_rpow_stdGaussian {r : ℝ} (hr : 1 ≤ r) (w : E) :
    Integrable (fun y : E ↦ |⟪w, y⟫| ^ r) (stdGaussian E) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let L : StrongDual ℝ E := innerSL ℝ w
  have hS : Integrable (fun s : ℝ ↦ |‖w‖ * s| ^ r) (gaussianReal 0 1) := by
    have heq : (fun s : ℝ ↦ |‖w‖ * s| ^ r) = fun s : ℝ ↦ ‖w‖ ^ r * |s| ^ r := by
      ext s
      rw [abs_mul, abs_of_nonneg (norm_nonneg w), Real.mul_rpow (norm_nonneg w) (abs_nonneg s)]
    rw [heq]
    exact (integrable_abs_rpow_gaussianReal_zero_one hr).const_mul _
  have hmapS : Integrable (fun t : ℝ ↦ |t| ^ r)
      ((gaussianReal 0 1).map (fun s : ℝ ↦ ‖w‖ * s)) := by
    rw [integrable_map_measure
      (continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable
      (measurable_const_mul ‖w‖).aemeasurable]
    exact hS
  rw [← map_innerSL_stdGaussian w] at hmapS
  have hcomp := (integrable_map_measure
    (continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable
    L.continuous.measurable.aemeasurable).mp hmapS
  simpa only [Function.comp_def, L, coe_innerSL_apply] using hcomp

/-- For every finite-dimensional real inner product space `E`, vector `w : E`, and `1 ≤ r`,
`∫ y : E, |⟪w, y⟫| ^ r ∂(stdGaussian E) = gaussianAbsMoment r * ‖w‖ ^ r`. -/
theorem integral_abs_inner_rpow_stdGaussian {r : ℝ} (hr : 1 ≤ r) (w : E) :
    ∫ y : E, |⟪w, y⟫| ^ r ∂(stdGaussian E) = gaussianAbsMoment r * ‖w‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let L : StrongDual ℝ E := innerSL ℝ w
  have hcont : Continuous (fun t : ℝ ↦ |t| ^ r) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le
  calc ∫ y : E, |⟪w, y⟫| ^ r ∂(stdGaussian E)
      = ∫ y : E, |L y| ^ r ∂(stdGaussian E) := by simp [L]
    _ = ∫ t : ℝ, |t| ^ r ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.measurable.aemeasurable hcont.aestronglyMeasurable]
    _ = ∫ t : ℝ, |t| ^ r ∂((gaussianReal 0 1).map (fun s : ℝ ↦ ‖w‖ * s)) := by
        rw [map_innerSL_stdGaussian w]
    _ = ∫ s : ℝ, |‖w‖ * s| ^ r ∂(gaussianReal 0 1) := by
        rw [integral_map (measurable_const_mul ‖w‖).aemeasurable hcont.aestronglyMeasurable]
    _ = ∫ s : ℝ, ‖w‖ ^ r * |s| ^ r ∂(gaussianReal 0 1) := by
        congr 1; ext s
        rw [abs_mul, abs_of_nonneg (norm_nonneg w), Real.mul_rpow (norm_nonneg w) (abs_nonneg s)]
    _ = ‖w‖ ^ r * gaussianAbsMoment r := integral_const_mul _ _
    _ = gaussianAbsMoment r * ‖w‖ ^ r := mul_comm _ _

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    √(∑ i ∈ s, a i) ≤ ∑ i ∈ s, √(a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hj0 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
      have hs0 : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hadd : √(a j + ∑ i ∈ s, a i) ≤ √(a j) + √(∑ i ∈ s, a i) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [Real.mul_self_sqrt hj0, Real.mul_self_sqrt hs0,
          Real.sqrt_nonneg (a j), Real.sqrt_nonneg (∑ i ∈ s, a i)]
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact hadd.trans (add_le_add le_rfl (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)))

/-- For every finite-dimensional real inner product space `E` and `1 ≤ r`, the norm power
`x ↦ ‖x‖ ^ r` is integrable under `stdGaussian E`. -/
theorem integrable_norm_rpow_stdGaussian {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun x : E ↦ ‖x‖ ^ r) (stdGaussian E) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ r) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hr0.le
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hzero : (fun x : E ↦ ‖x‖ ^ r) = 0 := funext fun x ↦ by
      simp [Subsingleton.elim x 0, hr0.ne']
    rw [hzero]
    exact integrable_zero _ _ _
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let b := stdOrthonormalBasis ℝ E
    let d : ℕ := Module.finrank ℝ E
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hsum_raw : Integrable (fun x : E ↦ ∑ i : Fin d, |⟪b i, x⟫| ^ r) (stdGaussian E) := by
      have hfin : ∀ s : Finset (Fin d),
          Integrable (fun x : E ↦ ∑ i ∈ s, |⟪b i, x⟫| ^ r) (stdGaussian E) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
            simpa only [Finset.sum_insert hj] using
              (integrable_abs_inner_rpow_stdGaussian hr (b j)).fun_add ih
      exact hfin Finset.univ
    have hsum_int : Integrable (fun x : E ↦ (d : ℝ) ^ (r - 1) *
        ∑ i : Fin d, |⟪b i, x⟫| ^ r) (stdGaussian E) :=
      hsum_raw.const_mul _
    refine hsum_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hparseval : ‖x‖ ^ 2 = ∑ i : Fin d, |⟪b i, x⟫| ^ 2 := by
      simpa [sq_abs] using (b.sum_sq_norm_inner_right x).symm
    have hsqrt_le : ‖x‖ ≤ ∑ i : Fin d, |⟪b i, x⟫| := by
      calc ‖x‖ = √(‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ = √(∑ i : Fin d, |⟪b i, x⟫| ^ 2) := by rw [hparseval]
        _ ≤ ∑ i : Fin d, √(|⟪b i, x⟫| ^ 2) :=
            sqrt_sum_le_sum_sqrt Finset.univ (fun i _ ↦ sq_nonneg _)
        _ = ∑ i : Fin d, |⟪b i, x⟫| := by
            refine Finset.sum_congr rfl fun i _ ↦ Real.sqrt_sq (abs_nonneg _)
    have hjensen : (d : ℝ)⁻¹ ^ r * (∑ i : Fin d, |⟪b i, x⟫|) ^ r ≤
        (d : ℝ)⁻¹ * ∑ i : Fin d, |⟪b i, x⟫| ^ r := by
      have hconv := (convexOn_rpow hr).map_sum_le
        (t := (Finset.univ : Finset (Fin d)))
        (w := fun _ ↦ (d : ℝ)⁻¹)
        (p := fun i ↦ |⟪b i, x⟫|)
        (fun _ _ ↦ by positivity)
        (by simp [d, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_real.ne'])
        (fun _ _ ↦ abs_nonneg _)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      rwa [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hconv
    have h1 : ‖x‖ ^ r ≤ (∑ i : Fin d, |⟪b i, x⟫|) ^ r :=
      Real.rpow_le_rpow (norm_nonneg x) hsqrt_le hr0.le
    have hmul : (d : ℝ) ^ r * ((d : ℝ)⁻¹ ^ r * (∑ i : Fin d, |⟪b i, x⟫|) ^ r) ≤
        (d : ℝ) ^ r * ((d : ℝ)⁻¹ * ∑ i : Fin d, |⟪b i, x⟫| ^ r) :=
      mul_le_mul_of_nonneg_left hjensen (by positivity)
    have hlhs : (d : ℝ) ^ r * ((d : ℝ)⁻¹ ^ r * (∑ i : Fin d, |⟪b i, x⟫|) ^ r) =
        (∑ i : Fin d, |⟪b i, x⟫|) ^ r := by
      rw [← mul_assoc, ← Real.mul_rpow hd_real.le (by positivity),
        mul_inv_cancel₀ hd_real.ne', Real.one_rpow, one_mul]
    have hrhs : (d : ℝ) ^ r * ((d : ℝ)⁻¹ * ∑ i : Fin d, |⟪b i, x⟫| ^ r) =
        (d : ℝ) ^ (r - 1) * ∑ i : Fin d, |⟪b i, x⟫| ^ r := by
      rw [← mul_assoc, Real.rpow_sub hd_real, Real.rpow_one, div_eq_mul_inv]
    linarith

end InnerAndNormMoments

end Moments

/-! ### 2. Gaussian $L^r$-Poincaré Inequality for Bounded $C^1$ Functions -/

section BoundedPoincare

private lemma rpow_integral_le_integral_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {g : α → ℝ}
    (hg_nonneg : ∀ a, 0 ≤ g a) (hg_int : Integrable g μ)
    (hg_pow_int : Integrable (fun a ↦ (g a) ^ r) μ) :
    (∫ a, g a ∂μ) ^ r ≤ ∫ a, (g a) ^ r ∂μ := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ r) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hr0).continuousOn
  exact (convexOn_rpow hr).map_integral_le hcont isClosed_Ici
    (ae_of_all _ hg_nonneg) hg_int hg_pow_int

private lemma abs_integral_Ioc_rpow_le {r : ℝ} (hr : 1 ≤ r) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    |∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ| ^ r ≤
      (Real.pi / 2) ^ (r - 1) *
        ∫ θ : ℝ, |φ θ| ^ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  let ν₀ : Measure ℝ := ENNReal.ofReal (2 / Real.pi) • μI
  have hμI_mass : μI Set.univ = ENNReal.ofReal (Real.pi / 2) := by
    simp [μI, Real.volume_Ioc]
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    rw [smul_apply, smul_eq_mul, hμI_mass, ← ENNReal.ofReal_mul (by positivity),
      show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], ENNReal.ofReal_one]⟩
  have habs_le : |∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ| ≤ ∫ θ : ℝ, |φ θ| ∂μI := by
    have hnorm : |∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ| ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), |φ θ| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := φ) Real.pi_div_two_pos.le
    exact hnorm.trans_eq (intervalIntegral.integral_of_le Real.pi_div_two_pos.le)
  have hpow_le : |∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ| ^ r ≤ (∫ θ : ℝ, |φ θ| ∂μI) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) habs_le hr0.le
  have habs_int_μI : Integrable (fun θ : ℝ ↦ |φ θ|) μI :=
    (continuous_abs.comp hφ).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpow_int_μI : Integrable (fun θ : ℝ ↦ |φ θ| ^ r) μI :=
    ((continuous_abs.comp hφ).rpow_const
      fun _ ↦ Or.inr hr0.le).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hjensen := rpow_integral_le_integral_rpow (μ := ν₀) hr (g := fun θ ↦ |φ θ|)
    (fun _ ↦ abs_nonneg _) (habs_int_μI.smul_measure ENNReal.ofReal_ne_top)
    (hpow_int_μI.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hjensen
  have hpi_pos : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hscale := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ (Real.pi / 2) ^ r)
  have hlhs : (Real.pi / 2) ^ r * ((2 / Real.pi) * ∫ θ : ℝ, |φ θ| ∂μI) ^ r =
      (∫ θ : ℝ, |φ θ| ∂μI) ^ r := by
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _),
      ← mul_assoc, ← Real.mul_rpow hpi_pos.le (by positivity),
      show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
      Real.one_rpow, one_mul]
  have hrhs : (Real.pi / 2) ^ r * ((2 / Real.pi) * ∫ θ : ℝ, |φ θ| ^ r ∂μI) =
      (Real.pi / 2) ^ (r - 1) * ∫ θ : ℝ, |φ θ| ^ r ∂μI := by
    rw [← mul_assoc, Real.rpow_sub hpi_pos, Real.rpow_one]
    field_simp [Real.pi_ne_zero]
  linarith

private lemma eLpNorm_toReal_eq_rpow_integral {α F : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] {f : α → F} {r : ℝ} (hr0 : 0 < r)
    (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ a, ‖f a‖ ^ r ∂μ) ^ (1 / r) := by
  have hint : Integrable (fun a ↦ ‖f a‖ ^ r) μ := by
    simpa only [ENNReal.toReal_ofReal hr0.le] using
      hf.integrable_norm_rpow (by simp [hr0]) (by simp)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr0.le,
    show ∫⁻ a, ‖f a‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ a, ‖f a‖ ^ r ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun a ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le],
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian $L^r$-Poincaré inequality for bounded $C^1$ functions ($r$-th moment form)**:
for $1 \le r < \infty$ and $f \in C^1(E, \mathbb{R})$ with uniformly bounded values and gradient,
$\int_E |f(x) - \int_E f\,d\gamma_E|^r\,d\gamma_E(x) \le
(\pi/2)^r M_r \int_E \|\nabla f(x)\|^r\,d\gamma_E(x)$. -/
theorem integral_abs_sub_integral_rpow_stdGaussian_le
    {r : ℝ} (hr : 1 ≤ r) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) (hg_bdd : ∃ L, ∀ x, ‖gradient f x‖ ≤ L) :
    ∫ x : E, |f x - ∫ y : E, f y ∂(stdGaussian E)| ^ r ∂(stdGaussian E) ≤
      (Real.pi / 2) ^ r * gaussianAbsMoment r *
        ∫ x : E, ‖gradient f x‖ ^ r ∂(stdGaussian E) := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨L, hL⟩ := hg_bdd
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set γ : Measure E := stdGaussian E
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  -- Orthogonal rotation kernel `G θ (x, y) = |⟪∇f (cos θ•x + sin θ•y), -sin θ•x + cos θ•y⟫|^r`.
  let G : ℝ → E × E → ℝ := fun θ p ↦
    |⟪gradient f (Real.cos θ • p.1 + Real.sin θ • p.2),
      (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫| ^ r
  have hG_cont : Continuous (Function.uncurry G) :=
    (continuous_abs.comp ((hgrad_cont.comp (by fun_prop :
      Continuous fun q : ℝ × (E × E) ↦ Real.cos q.1 • q.2.1 + Real.sin q.1 • q.2.2)).inner
      (by fun_prop))).rpow_const fun _ ↦ Or.inr hr0.le
  set μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  have hμI_fin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  -- Step 1: Pointwise FTC + Jensen bound for `|f y - f x| ^ r`.
  have hpt : ∀ p : E × E,
      |f p.2 - f p.1| ^ r ≤ (Real.pi / 2) ^ (r - 1) * ∫ θ : ℝ, G θ p ∂μI := by
    intro p
    let path : ℝ → E := fun θ ↦ Real.cos θ • p.1 + Real.sin θ • p.2
    let gθ : ℝ → ℝ := fun θ ↦ ⟪gradient f (path θ), (-Real.sin θ) • p.1 + Real.cos θ • p.2⟫
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt (f ∘ path) (gθ θ) θ := fun θ _ ↦
      (((hf.differentiable one_ne_zero (path θ)).hasGradientAt).hasFDerivAt.comp_hasDerivAt θ
        (((Real.hasDerivAt_cos θ).smul_const p.1).add
          ((Real.hasDerivAt_sin θ).smul_const p.2)))
    have hgθ_cont : Continuous gθ := (hgrad_cont.comp (by fun_prop)).inner (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hgθ_cont.intervalIntegrable _ _)
    simp only [Function.comp_apply, path, Real.cos_zero, zero_smul, Real.sin_zero, add_zero,
      one_smul, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_add] at hftc
    rw [← hftc]
    exact abs_integral_Ioc_rpow_le hr hgθ_cont
  -- Step 2: Joint integrability of `G` on `μI × (γ × γ)`.
  have hnorm_sum_int : Integrable (fun p : E × E ↦ ‖p.1‖ ^ r + ‖p.2‖ ^ r) (γ.prod γ) :=
    ((measurePreserving_fst (μ := γ) (ν := γ)).integrable_comp_of_integrable
      (integrable_norm_rpow_stdGaussian hr)).add
      ((measurePreserving_snd (μ := γ) (ν := γ)).integrable_comp_of_integrable
        (integrable_norm_rpow_stdGaussian hr))
  have hG_bound : ∀ θ (p : E × E), G θ p ≤ (L ^ r * 2 ^ (r - 1)) * (‖p.1‖ ^ r + ‖p.2‖ ^ r) := by
    intro θ p
    have hy_le : ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_neg]
      linarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg p.1),
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg p.2)]
    have hsum_pow : (‖p.1‖ + ‖p.2‖) ^ r ≤ 2 ^ (r - 1) * (‖p.1‖ ^ r + ‖p.2‖ ^ r) := by
      have hconv := (convexOn_rpow hr).map_sum_le (t := ({0, 1} : Finset (Fin 2)))
        (w := fun _ ↦ (2 : ℝ)⁻¹) (p := ![‖p.1‖, ‖p.2‖]) (fun _ _ ↦ by positivity)
        (by norm_num) (fun i _ ↦ by fin_cases i <;> exact norm_nonneg _)
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.zero_ne_one, not_false_eq_true,
        Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        ← mul_add] at hconv
      rw [Real.mul_rpow (by positivity) (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 ^ r)
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        show (2 : ℝ) * 2⁻¹ = 1 by norm_num, Real.one_rpow, one_mul] at hmul
      rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv, mul_assoc]
      exact hmul
    calc G θ p
        ≤ (‖gradient f (Real.cos θ • p.1 + Real.sin θ • p.2)‖ *
            ‖(-Real.sin θ) • p.1 + Real.cos θ • p.2‖) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hr0.le
      _ ≤ (L * (‖p.1‖ + ‖p.2‖)) ^ r := Real.rpow_le_rpow (by positivity)
          (mul_le_mul (hL _) hy_le (norm_nonneg _) hL0) hr0.le
      _ = L ^ r * (‖p.1‖ + ‖p.2‖) ^ r :=
          Real.mul_rpow hL0 (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (L ^ r * 2 ^ (r - 1)) * (‖p.1‖ ^ r + ‖p.2‖ ^ r) := by
          linarith [mul_le_mul_of_nonneg_left hsum_pow (by positivity : 0 ≤ L ^ r)]
  have hG_int_prod : Integrable (Function.uncurry G) (μI.prod (γ.prod γ)) := by
    have hdom := (integrable_const (1 : ℝ) (μ := μI)).mul_prod
      (hnorm_sum_int.const_mul (L ^ r * 2 ^ (r - 1)))
    simp only [one_mul] at hdom
    refine hdom.mono' hG_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hG_bound q.1 q.2
  have hf_sub_int : Integrable (fun p : E × E ↦ |f p.2 - f p.1| ^ r) (γ.prod γ) := by
    refine Integrable.of_bound
      ((continuous_abs.comp ((hf.continuous.comp continuous_snd).sub
        (hf.continuous.comp continuous_fst))).rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable
      ((2 * M) ^ r) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hM p.1, hM p.2])) hr0.le
  -- Step 3: Rotational invariance evaluates the inner integral independently of `θ`.
  have hrot_eval : ∀ θ : ℝ,
      ∫ p : E × E, G θ p ∂(γ.prod γ) =
        gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ := by
    intro θ
    have hrot : (γ.prod γ).map (ContinuousLinearMap.rotation θ) = γ.prod γ :=
      IsGaussian.map_rotation_eq_self (μ := γ) integral_id_stdGaussian θ
    let H : E × E → ℝ := fun q ↦ |⟪gradient f q.1, q.2⟫| ^ r
    have hH_cont : Continuous H :=
      (continuous_abs.comp ((hgrad_cont.comp continuous_fst).inner continuous_snd)).rpow_const
        fun _ ↦ Or.inr hr0.le
    have hG_eq : ∀ p : E × E, G θ p = H (ContinuousLinearMap.rotation θ p) := fun p ↦ by
      simp [G, H, ContinuousLinearMap.rotation_apply, neg_smul]
    have hH_int : Integrable H (γ.prod γ) := by
      refine (hnorm_sum_int.const_mul (L ^ r)).mono' hH_cont.aestronglyMeasurable
        (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc H q
          ≤ (L * ‖q.2‖) ^ r := Real.rpow_le_rpow (abs_nonneg _)
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _))) hr0.le
        _ = L ^ r * ‖q.2‖ ^ r := Real.mul_rpow hL0 (norm_nonneg _)
        _ ≤ L ^ r * (‖q.1‖ ^ r + ‖q.2‖ ^ r) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    calc ∫ p : E × E, G θ p ∂(γ.prod γ)
        = ∫ p : E × E, H (ContinuousLinearMap.rotation θ p) ∂(γ.prod γ) := by simp_rw [hG_eq]
      _ = ∫ q : E × E, H q ∂((γ.prod γ).map (ContinuousLinearMap.rotation θ)) :=
            (integral_map (ContinuousLinearMap.rotation θ).continuous.measurable.aemeasurable
              (by rw [hrot]; exact hH_cont.aestronglyMeasurable)).symm
      _ = ∫ q : E × E, H q ∂(γ.prod γ) := by rw [hrot]
      _ = ∫ x : E, ∫ y : E, |⟪gradient f x, y⟫| ^ r ∂γ ∂γ := integral_prod H hH_int
      _ = ∫ x : E, gaussianAbsMoment r * ‖gradient f x‖ ^ r ∂γ :=
            integral_congr_ae (ae_of_all _ fun x ↦ integral_abs_inner_rpow_stdGaussian hr _)
      _ = gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ := integral_const_mul _ _
  -- Step 4: Integrate over `γ.prod γ` and swap with `μI`.
  have hμI_real : μI.real Set.univ = Real.pi / 2 := by
    simp [μI, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal Real.pi_div_two_pos.le]
  have hdouble :
      ∫ x : E, ∫ y : E, |f y - f x| ^ r ∂γ ∂γ ≤
        (Real.pi / 2) ^ r * gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ := by
    have hpi : (Real.pi / 2) ^ (r - 1) * (Real.pi / 2) = (Real.pi / 2) ^ r := by
      rw [Real.rpow_sub Real.pi_div_two_pos, Real.rpow_one,
        div_mul_cancel₀ _ Real.pi_div_two_pos.ne']
    calc ∫ x : E, ∫ y : E, |f y - f x| ^ r ∂γ ∂γ
        = ∫ p : E × E, |f p.2 - f p.1| ^ r ∂(γ.prod γ) := (integral_prod _ hf_sub_int).symm
      _ ≤ ∫ p : E × E, (Real.pi / 2) ^ (r - 1) * ∫ θ : ℝ, G θ p ∂μI ∂(γ.prod γ) :=
          integral_mono hf_sub_int (hG_int_prod.integral_prod_right.const_mul _) hpt
      _ = (Real.pi / 2) ^ (r - 1) * ∫ p : E × E, (∫ θ : ℝ, G θ p ∂μI) ∂(γ.prod γ) :=
          integral_const_mul _ _
      _ = (Real.pi / 2) ^ (r - 1) * ∫ θ : ℝ, (∫ p : E × E, G θ p ∂(γ.prod γ)) ∂μI := by
          rw [integral_integral_swap hG_int_prod]
      _ = (Real.pi / 2) ^ (r - 1) *
            ∫ _θ : ℝ, (gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ) ∂μI := by
          congr 1; exact integral_congr_ae (ae_of_all _ fun θ ↦ hrot_eval θ)
      _ = (Real.pi / 2) ^ (r - 1) *
            ((Real.pi / 2) * (gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ)) := by
          rw [integral_const, smul_eq_mul, hμI_real]
      _ = (Real.pi / 2) ^ r * gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ := by
          rw [← mul_assoc, hpi, mul_assoc]
  -- Step 5: Apply Jensen's inequality in `y` for `u ↦ u ^ r`.
  have hf_int : Integrable f γ :=
    Integrable.of_bound hf.continuous.aestronglyMeasurable M (ae_of_all _ hM)
  have houter_lhs : Integrable (fun x : E ↦ |f x - ∫ y : E, f y ∂γ| ^ r) γ :=
    Integrable.of_bound
      ((continuous_abs.comp (hf.continuous.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr hr0.le).aestronglyMeasurable ((M + |∫ y : E, f y ∂γ|) ^ r)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hM x) le_rfl))
          hr0.le)
  have houter_rhs : Integrable (fun x : E ↦ ∫ y : E, |f y - f x| ^ r ∂γ) γ :=
    hf_sub_int.integral_prod_left
  have hpointwise_jensen : ∀ x : E,
      |f x - ∫ y : E, f y ∂γ| ^ r ≤ ∫ y : E, |f y - f x| ^ r ∂γ := by
    intro x
    have hsub_eq : f x - ∫ y : E, f y ∂γ = ∫ y : E, (f x - f y) ∂γ := by
      rw [integral_sub (integrable_const _) hf_int, integral_const]; simp [Measure.real]
    have habs_int_y : Integrable (fun y : E ↦ |f y - f x|) γ :=
      Integrable.of_bound
        (continuous_abs.comp (hf.continuous.sub continuous_const)).aestronglyMeasurable (2 * M)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          exact (abs_sub _ _).trans (by linarith [hM y, hM x]))
    have hpow_int_y : Integrable (fun y : E ↦ |f y - f x| ^ r) γ :=
      Integrable.of_bound
        ((continuous_abs.comp (hf.continuous.sub continuous_const)).rpow_const
          fun _ ↦ Or.inr hr0.le).aestronglyMeasurable ((2 * M) ^ r)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hM y, hM x]))
            hr0.le)
    have habs_le_y : |f x - ∫ y : E, f y ∂γ| ≤ ∫ y : E, |f y - f x| ∂γ := by
      rw [hsub_eq]
      exact abs_integral_le_integral_abs.trans_eq (by congr 1; ext y; exact abs_sub_comm _ _)
    exact (Real.rpow_le_rpow (abs_nonneg _) habs_le_y hr0.le).trans
      (rpow_integral_le_integral_rpow (μ := γ) hr (fun _ ↦ abs_nonneg _) habs_int_y hpow_int_y)
  exact (integral_mono houter_lhs houter_rhs hpointwise_jensen).trans hdouble

/-- **Gaussian $L^r$-Poincaré inequality for bounded $C^1$ functions ($L^r$-norm form)**:
for $1 \le r < \infty$ and $f \in C^1(E, \mathbb{R})$ with uniformly bounded values and gradient,
`‖f - ∫ f ∂γ‖_{L^r(γ)} ≤ (π / 2) * M_r^(1/r) * ‖∇ f‖_{L^r(γ)}`. -/
theorem eLpNorm_sub_integral_stdGaussian_le_of_bdd
    {r : ℝ} (hr : 1 ≤ r) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) (hg_bdd : ∃ L, ∀ x, ‖gradient f x‖ ≤ L) :
    (eLpNorm (fun x ↦ f x - ∫ y : E, f y ∂(stdGaussian E))
        (ENNReal.ofReal r) (stdGaussian E)).toReal ≤
      (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
        (eLpNorm (gradient f) (ENNReal.ofReal r) (stdGaussian E)).toReal := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨L, hL⟩ := hg_bdd
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set γ : Measure E := stdGaussian E
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hmem_lhs : MemLp (fun x ↦ f x - ∫ y : E, f y ∂γ) (ENNReal.ofReal r) γ :=
    MemLp.of_bound (hf.continuous.sub continuous_const).aestronglyMeasurable
      (M + |∫ y : E, f y ∂γ|) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (hM x) le_rfl))
  have hmem_rhs : MemLp (gradient f) (ENNReal.ofReal r) γ :=
    MemLp.of_bound hgrad_cont.aestronglyMeasurable L (ae_of_all _ hL)
  rw [eLpNorm_toReal_eq_rpow_integral hr0 hmem_lhs, eLpNorm_toReal_eq_rpow_integral hr0 hmem_rhs]
  have hmom' : ∫ x : E, ‖f x - ∫ y : E, f y ∂γ‖ ^ r ∂γ ≤
      (Real.pi / 2) ^ r * gaussianAbsMoment r * ∫ x : E, ‖gradient f x‖ ^ r ∂γ := by
    simpa only [Real.norm_eq_abs] using
      integral_abs_sub_integral_rpow_stdGaussian_le hr hf ⟨M, hM⟩ ⟨L, hL⟩
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hmom'
    (one_div_nonneg.mpr hr0.le)
  have hMr_nonneg : 0 ≤ gaussianAbsMoment r := (gaussianAbsMoment_pos hr).le
  have hG_nonneg : 0 ≤ ∫ x : E, ‖gradient f x‖ ^ r ∂γ := integral_nonneg fun _ ↦ by positivity
  rw [Real.mul_rpow (by positivity) hG_nonneg,
    Real.mul_rpow (by positivity) hMr_nonneg,
    ← Real.rpow_mul Real.pi_div_two_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one] at hpow
  exact hpow

end BoundedPoincare

/-! ### 3. Extension to $L^r$-Sobolev $C^1$ Functions -/

section SobolevPoincare

private lemma gradient_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun y ↦ φ y * ψ y) x = φ x • gradient ψ x + ψ x • gradient φ x := by
  have h := (hφ.hasGradientAt.hasFDerivAt).mul (hψ.hasGradientAt.hasFDerivAt)
  have h' : HasFDerivAt (fun y ↦ φ y * ψ y)
      (InnerProductSpace.toDual ℝ E (φ x • gradient ψ x + ψ x • gradient φ x)) x := by
    convert h using 1; rw [map_add, map_smul, map_smul]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h'.hasGradientAt.gradient

private lemma eLpNorm_toReal_add_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {r : ℝ} (hr : 1 ≤ r) {u v : α → F}
    (hu : MemLp u (ENNReal.ofReal r) μ) (hv : MemLp v (ENNReal.ofReal r) μ) :
    (eLpNorm (fun x ↦ u x + v x) (ENNReal.ofReal r) μ).toReal ≤
      (eLpNorm u (ENNReal.ofReal r) μ).toReal + (eLpNorm v (ENNReal.ofReal r) μ).toReal := by
  have hr1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hadd : eLpNorm (u + v) (ENNReal.ofReal r) μ ≤
      eLpNorm u (ENNReal.ofReal r) μ + eLpNorm v (ENNReal.ofReal r) μ :=
    eLpNorm_add_le hr1
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩) hadd
  rwa [ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top] at hle

private lemma memLp_and_eLpNorm_toReal_le_const_mul {α F G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r c : ℝ} (hc : 0 ≤ c) {u : α → F} {v : α → G} (hv : MemLp v (ENNReal.ofReal r) μ)
    (hu_meas : AEStronglyMeasurable u μ) (hbound : ∀ x, ‖u x‖ ≤ c * ‖v x‖) :
    MemLp u (ENNReal.ofReal r) μ ∧
      (eLpNorm u (ENNReal.ofReal r) μ).toReal ≤ c * (eLpNorm v (ENNReal.ofReal r) μ).toReal := by
  have hmono : eLpNorm u (ENNReal.ofReal r) μ ≤
      eLpNorm (fun x ↦ c • v x) (ENNReal.ofReal r) μ := by
    refine eLpNorm_mono_ae hu_meas (ae_of_all _ fun x ↦ ?_)
    calc ‖u x‖ ≤ c * ‖v x‖ := hbound x
      _ = ‖c • v x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hconst : eLpNorm (fun x ↦ c • v x) (ENNReal.ofReal r) μ =
      ENNReal.ofReal c * eLpNorm v (ENNReal.ofReal r) μ := by
    rw [show (fun x ↦ c • v x) = c • v from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
  have hne_top : ENNReal.ofReal c * eLpNorm v (ENNReal.ofReal r) μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top
  refine ⟨(hv.norm.const_mul c).mono' hu_meas (ae_of_all _ hbound), ?_⟩
  rw [hconst] at hmono
  have hle := ENNReal.toReal_mono hne_top hmono
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hle

private lemma eLpNorm_sub_const_tri {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) (hr0 : 0 < r) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) μ) (hg : MemLp g (ENNReal.ofReal r) μ) (c d : ℝ) :
    (eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal r) μ).toReal ≤
      (eLpNorm (fun x ↦ g x - d) (ENNReal.ofReal r) μ).toReal +
        (eLpNorm (fun x ↦ f x - g x) (ENNReal.ofReal r) μ).toReal + |d - c| := by
  have htri1 :
      (eLpNorm (fun x ↦ f x - c) (ENNReal.ofReal r) μ).toReal ≤
        (eLpNorm (fun x ↦ (g x - d) + (d - c)) (ENNReal.ofReal r) μ).toReal +
          (eLpNorm (fun x ↦ f x - g x) (ENNReal.ofReal r) μ).toReal := by
    have hdecomp : (fun x ↦ f x - c) = fun x ↦ ((g x - d) + (d - c)) + (f x - g x) := by
      ext x; ring
    rw [hdecomp]
    exact eLpNorm_toReal_add_le hr ((hg.sub (memLp_const d)).add (memLp_const (d - c))) (hf.sub hg)
  have htri2 :
      (eLpNorm (fun x ↦ (g x - d) + (d - c)) (ENNReal.ofReal r) μ).toReal ≤
        (eLpNorm (fun x ↦ g x - d) (ENNReal.ofReal r) μ).toReal + |d - c| := by
    have hle := eLpNorm_toReal_add_le hr (hg.sub (memLp_const d)) (memLp_const (d - c))
    have hconst : (eLpNorm (fun _ : α ↦ d - c) (ENNReal.ofReal r) μ).toReal = |d - c| := by
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hr0).ne' (NeZero.ne μ), measure_univ,
        ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    rwa [hconst] at hle
  linarith

private lemma memLp_of_hasCompactSupport {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {r : ℝ} {g : E → F} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    MemLp g (ENNReal.ofReal r) μ := by
  obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
  exact MemLp.of_bound hg_cont.aestronglyMeasurable M (ae_of_all _ hM)

private lemma memLp_gradient_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {r : ℝ} {g : E → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) :
    MemLp (gradient g) (ENNReal.ofReal r) μ := by
  have hgrad_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_cd.continuous_fderiv one_ne_zero)
  have hgrad_cs : HasCompactSupport (gradient g) := by
    refine HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx ↦ ?_
    by_contra hnot
    have hev : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hx ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).gradient
  exact memLp_of_hasCompactSupport hgrad_cont hgrad_cs

private lemma tendsto_integral_cutoff_mul {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {χ : ℕ → E → ℝ} {g : E → ℝ}
    (hg_int : Integrable g μ) (hχ_cont : ∀ n, Continuous (χ n))
    (hχ_range : ∀ n x, χ n x ∈ Icc 0 1)
    (hχ_one : ∀ n, EqOn (χ n) 1 (Metric.closedBall 0 ((n : ℝ) + 1))) :
    Tendsto (fun n ↦ ∫ y : E, χ n y * g y ∂μ) atTop (𝓝 (∫ y : E, g y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖g y‖)
    (fun n ↦ ((hχ_cont n).aestronglyMeasurable).mul hg_int.aestronglyMeasurable)
    hg_int.norm (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · have hmem := hχ_range n y
    have habs : |χ n y| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) habs
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hmem : y ∈ Metric.closedBall (0 : E) ((n : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    simp [show χ n y = 1 from hχ_one n hmem]

private lemma tendsto_eLpNorm_sub_cutoff_mul {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {r : ℝ} (hr0 : 0 < r) {χ : ℕ → E → ℝ} {g : E → ℝ}
    (hg_cont : Continuous g) (hg_mem : MemLp g (ENNReal.ofReal r) μ)
    (hχ_cont : ∀ n, Continuous (χ n)) (hχ_range : ∀ n x, χ n x ∈ Icc 0 1)
    (hχ_one : ∀ n, EqOn (χ n) 1 (Metric.closedBall 0 ((n : ℝ) + 1)))
    (hgn_bdd : ∀ n, ∃ M, ∀ x, ‖χ n x * g x‖ ≤ M) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ g x - χ n x * g x) (ENNReal.ofReal r) μ).toReal)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n ↦ ∫ x : E, ‖χ n x * g x - g x‖ ^ r ∂μ) atTop (𝓝 0) := by
    have hbound_int : Integrable (fun x : E ↦ ‖g x‖ ^ r) μ := by
      simpa only [ENNReal.toReal_ofReal hr0.le] using
        hg_mem.integrable_norm_rpow (by simp [hr0]) (by simp)
    have h0 : ∫ _x : E, (0 : ℝ) ∂μ = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ r)
      (fun n ↦ ((((hχ_cont n).mul hg_cont).sub hg_cont).norm.rpow_const
        fun _ ↦ Or.inr hr0.le).aestronglyMeasurable)
      hbound_int (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr0.le
      have hmem := hχ_range n x
      have hsub_le : |χ n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      calc ‖χ n x * g x - g x‖ = ‖(χ n x - 1) * g x‖ := by congr 1; ring
        _ = |χ n x - 1| * ‖g x‖ := by rw [norm_mul, Real.norm_eq_abs]
        _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
        _ = ‖g x‖ := one_mul _
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hmem : x ∈ Metric.closedBall (0 : E) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      simp [show χ n x = 1 from hχ_one n hmem, Real.zero_rpow hr0.ne']
  have heq : (fun n ↦ (eLpNorm (fun x ↦ g x - χ n x * g x) (ENNReal.ofReal r) μ).toReal) =
      fun n ↦ (∫ x : E, ‖χ n x * g x - g x‖ ^ r ∂μ) ^ (1 / r) := by
    ext n
    obtain ⟨M, hM⟩ := hgn_bdd n
    have hmem_fn : MemLp (fun x ↦ χ n x * g x) (ENNReal.ofReal r) μ :=
      MemLp.of_bound ((hχ_cont n).mul hg_cont).aestronglyMeasurable M (ae_of_all _ hM)
    rw [show (fun x ↦ g x - χ n x * g x) = g - (fun x ↦ χ n x * g x) from rfl,
      eLpNorm_toReal_eq_rpow_integral hr0 (hg_mem.sub hmem_fn)]
    congr 1; congr 1; ext x; dsimp only [Pi.sub_apply]; rw [norm_sub_rev]
  rw [heq]
  have h0 : (0 : ℝ) ^ (1 / r) = 0 := Real.zero_rpow (one_div_pos.mpr hr0).ne'
  rw [← h0]
  exact hpow.rpow_const (Or.inr (one_div_nonneg.mpr hr0.le))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gaussian $L^r$-Poincaré inequality for $L^r$-Sobolev $C^1$ functions**:
for $1 \le r < \infty$ and $f \in C^1(E, \mathbb{R})$ with $f \in L^r(\gamma_E)$ and
$\nabla f \in L^r(\gamma_E; E)$, $f$ is $\gamma_E$-integrable and
`‖f - ∫ f ∂γ‖_{L^r(γ)} ≤ (π / 2) * M_r^(1/r) * ‖∇ f‖_{L^r(γ)}`. -/
theorem stdGaussian_lr_poincare
    {r : ℝ} (hr : 1 ≤ r) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f (ENNReal.ofReal r) (stdGaussian E))
    (hg_mem : MemLp (gradient f) (ENNReal.ofReal r) (stdGaussian E)) :
    Integrable f (stdGaussian E) ∧
      (eLpNorm (fun x ↦ f x - ∫ y : E, f y ∂(stdGaussian E))
          (ENNReal.ofReal r) (stdGaussian E)).toReal ≤
        (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
          (eLpNorm (gradient f) (ENNReal.ofReal r) (stdGaussian E)).toReal := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  set γ : Measure E := stdGaussian E
  have hf_int : Integrable f γ := hf_mem.integrable hr1
  refine ⟨hf_int, ?_⟩
  obtain ⟨c, hc0, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  choose χ hχ_cd hχ_range hχ_eqOne hχ_supp hχ_grad _ using
    fun n : ℕ ↦ hcut (0 : E) (r := (n : ℝ) + 1) (R := 2 * ((n : ℝ) + 1))
      (by positivity) (by linarith)
  let fn : ℕ → E → ℝ := fun n x ↦ χ n x * f x
  have hχ_c1 : ∀ n : ℕ, ContDiff ℝ 1 (χ n) := fun n ↦ (hχ_cd n).of_le (by simp)
  have hfn_cd : ∀ n : ℕ, ContDiff ℝ 1 (fn n) := fun n ↦ (hχ_c1 n).mul hf
  have hfn_cs : ∀ n : ℕ, HasCompactSupport (fn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (Set.Subset.trans (subset_tsupport (fn n))
        (Set.Subset.trans (tsupport_mul_subset_left (f := χ n) (g := f)) (hχ_supp n)))
  have hfn_bdd : ∀ n : ℕ, ∃ M, ∀ x, |fn n x| ≤ M := fun n ↦ by
    simpa only [Real.norm_eq_abs] using
      (hfn_cs n).exists_bound_of_continuous (hfn_cd n).continuous
  have hfn_grad_bdd : ∀ n : ℕ, ∃ L, ∀ x, ‖gradient (fn n) x‖ ≤ L := fun n ↦ by
    have hcont : Continuous (gradient (fn n)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hfn_cd n).continuous_fderiv one_ne_zero)
    have hcs : HasCompactSupport (gradient (fn n)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
      by_contra hnot
      have hev : fn n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm ↦
        hnot (Set.Subset.trans (tsupport_mul_subset_left (f := χ n) (g := f)) (hχ_supp n) hm)
      exact hx ((hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).gradient
    exact hcs.exists_bound_of_continuous hcont
  -- Step 1: Uniform bound on `‖∇ f_n‖_{L^r(γ)}` via product rule + Minkowski.
  let Cr : ℝ := (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r)
  have hCr_nn : 0 ≤ Cr := by positivity [gaussianAbsMoment_pos hr]
  have hχ_abs : ∀ (n : ℕ) (x : E), |χ n x| ≤ 1 := fun n x ↦ by
    have hmem := hχ_range n (Set.mem_range_self x)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  have hχ_grad_bound : ∀ (n : ℕ) (x : E), ‖gradient (χ n) x‖ ≤ c / ((n : ℝ) + 1) := fun n x ↦ by
    have hg_le := hχ_grad n x
    rwa [show 2 * ((n : ℝ) + 1) - ((n : ℝ) + 1) = (n : ℝ) + 1 by ring] at hg_le
  have hfn_grad_norm : ∀ n : ℕ,
      (eLpNorm (gradient (fn n)) (ENNReal.ofReal r) γ).toReal ≤
        (eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal +
          (c / ((n : ℝ) + 1)) * (eLpNorm f (ENNReal.ofReal r) γ).toReal := by
    intro n
    have hgrad_cont : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    have hχ_grad_cont : Continuous (gradient (χ n)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp ((hχ_c1 n).continuous_fderiv one_ne_zero)
    have hm1 : AEStronglyMeasurable (fun x ↦ χ n x • gradient f x) γ :=
      ((hχ_cd n).continuous.smul hgrad_cont).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ f x • gradient (χ n) x) γ :=
      (hf.continuous.smul hχ_grad_cont).aestronglyMeasurable
    obtain ⟨hterm1_mem, h1_le⟩ := memLp_and_eLpNorm_toReal_le_const_mul (c := 1) zero_le_one
      hg_mem hm1 fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_abs n x)
    rw [one_mul] at h1_le
    have hc_nn : 0 ≤ c / ((n : ℝ) + 1) := div_nonneg hc0 (by positivity)
    obtain ⟨hterm2_mem, h2_le⟩ := memLp_and_eLpNorm_toReal_le_const_mul hc_nn hf_mem hm2 fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hχ_grad_bound n x) (abs_nonneg _)
    have hadd_le := eLpNorm_toReal_add_le hr hterm1_mem hterm2_mem
    have hfn_eq : gradient (fn n) = fun x ↦ χ n x • gradient f x + f x • gradient (χ n) x := by
      ext x
      exact gradient_mul ((hχ_c1 n).differentiable one_ne_zero x)
        (hf.differentiable one_ne_zero x)
    rw [hfn_eq]
    exact hadd_le.trans (add_le_add h1_le h2_le)
  -- Step 2: Convergence `f_n → f` in `L^1(γ)` and `L^r(γ)` via dominated convergence.
  have hfn_int_tendsto : Tendsto (fun n : ℕ ↦ ∫ y : E, fn n y ∂γ) atTop (𝓝 (∫ y : E, f y ∂γ)) :=
    tendsto_integral_cutoff_mul hf_int (fun n ↦ (hχ_cd n).continuous)
      (fun n x ↦ hχ_range n (Set.mem_range_self x)) hχ_eqOne
  have hfn_diff_eLpNorm_tendsto :
      Tendsto (fun n : ℕ ↦ (eLpNorm (fun x ↦ f x - fn n x) (ENNReal.ofReal r) γ).toReal)
        atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_cutoff_mul hr0 hf.continuous hf_mem (fun n ↦ (hχ_cd n).continuous)
      (fun n x ↦ hχ_range n (Set.mem_range_self x)) hχ_eqOne
      (fun n ↦ by simpa only [Real.norm_eq_abs] using hfn_bdd n)
  -- Step 3: Pass the bounded Poincaré inequality to the limit `n → ∞`.
  have hbound_n : ∀ n : ℕ,
      (eLpNorm (fun x ↦ f x - ∫ y : E, f y ∂γ) (ENNReal.ofReal r) γ).toReal ≤
        Cr * ((eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal +
          (c / ((n : ℝ) + 1)) * (eLpNorm f (ENNReal.ofReal r) γ).toReal) +
          (eLpNorm (fun x ↦ f x - fn n x) (ENNReal.ofReal r) γ).toReal +
          |∫ y : E, fn n y ∂γ - ∫ y : E, f y ∂γ| := by
    intro n
    have hmem_fn : MemLp (fn n) (ENNReal.ofReal r) γ :=
      memLp_of_hasCompactSupport (hfn_cd n).continuous (hfn_cs n)
    have htri := eLpNorm_sub_const_tri hr hr0 hf_mem hmem_fn (∫ y : E, f y ∂γ) (∫ y : E, fn n y ∂γ)
    have hpoinc_n := eLpNorm_sub_integral_stdGaussian_le_of_bdd hr (hfn_cd n)
      (hfn_bdd n) (hfn_grad_bdd n)
    have hpoinc_n' :
        (eLpNorm (fun x ↦ fn n x - ∫ y : E, fn n y ∂γ) (ENNReal.ofReal r) γ).toReal ≤
          Cr * ((eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal +
            (c / ((n : ℝ) + 1)) * (eLpNorm f (ENNReal.ofReal r) γ).toReal) :=
      hpoinc_n.trans (mul_le_mul_of_nonneg_left (hfn_grad_norm n) hCr_nn)
    linarith
  have hc_div_tendsto : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hRHS_tendsto :
      Tendsto (fun n : ℕ ↦
        Cr * ((eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal +
          (c / ((n : ℝ) + 1)) * (eLpNorm f (ENNReal.ofReal r) γ).toReal) +
          (eLpNorm (fun x ↦ f x - fn n x) (ENNReal.ofReal r) γ).toReal +
          |∫ y : E, fn n y ∂γ - ∫ y : E, f y ∂γ|)
        atTop (𝓝 (Cr * (eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal)) := by
    have h1 :=
      ((hc_div_tendsto.mul
        (tendsto_const_nhds (x := (eLpNorm f (ENNReal.ofReal r) γ).toReal))).const_add
        (eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal).const_mul Cr
    have h2 := (hfn_int_tendsto.sub (tendsto_const_nhds (x := ∫ y : E, f y ∂γ))).abs
    simpa [zero_mul, add_zero, sub_self, abs_zero] using
      (h1.add hfn_diff_eLpNorm_tendsto).add h2
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_tendsto
    (Filter.Eventually.of_forall hbound_n)

end SobolevPoincare

/-! ### 4. Isotropic Centered Gaussian $L^r$-Poincaré Inequality -/

section IsotropicPoincare

/-- The isotropic centered Gaussian probability measure $N_\xi = (x \mapsto \xi x)_* \gamma_E$
on a finite-dimensional real inner product space `E`. -/
def isotropicGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (ξ : ℝ) : Measure E :=
  (stdGaussian E).map (fun x : E ↦ ξ • x)

/-- `isotropicGaussian E ξ` is a probability measure. -/
theorem isProbabilityMeasure_isotropicGaussian
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ξ : ℝ) :
    IsProbabilityMeasure (isotropicGaussian E ξ) :=
  ⟨by rw [isotropicGaussian, Measure.map_apply (continuous_const_smul ξ).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

/-- **Isotropic centered Gaussian $L^r$-Poincaré inequality**:
for $1 \le r < \infty$, $\xi > 0$, and $\psi \in C^1(E, \mathbb{R})$ with
$\psi \in L^r(N_\xi)$ and $\nabla \psi \in L^r(N_\xi; E)$, $\psi$ is $N_\xi$-integrable and
`‖ψ - ∫ ψ ∂N_ξ‖_{L^r(N_ξ)} ≤ ξ * (π / 2) * M_r^(1/r) * ‖∇ ψ‖_{L^r(N_ξ)}`. -/
theorem isotropicGaussian_lr_poincare
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r ξ : ℝ} (hr : 1 ≤ r) (hξ : 0 < ξ) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_mem : MemLp ψ (ENNReal.ofReal r) (isotropicGaussian E ξ))
    (hgψ_mem : MemLp (gradient ψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)) :
    Integrable ψ (isotropicGaussian E ξ) ∧
      (eLpNorm (fun x ↦ ψ x - ∫ y : E, ψ y ∂(isotropicGaussian E ξ))
          (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal ≤
        ξ * (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
          (eLpNorm (gradient ψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal := by
  have : IsProbabilityMeasure (isotropicGaussian E ξ) := isProbabilityMeasure_isotropicGaussian E ξ
  have hr1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hψ_int : Integrable ψ (isotropicGaussian E ξ) := hψ_mem.integrable hr1
  refine ⟨hψ_int, ?_⟩
  set γ : Measure E := stdGaussian E
  let S : E → E := fun x ↦ ξ • x
  have hS_meas : Measurable S := (continuous_const_smul ξ).measurable
  let f : E → ℝ := fun x ↦ ψ (S x)
  have hf_cd : ContDiff ℝ 1 f := hψ.comp (contDiff_id.const_smul ξ)
  have hgrad_f : gradient f = fun x ↦ ξ • gradient ψ (S x) := by
    ext x
    have hψ_at : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E (gradient ψ (S x))) (S x) :=
      ((hψ.differentiable one_ne_zero (S x)).hasGradientAt).hasFDerivAt
    have hS_at : HasFDerivAt S (ξ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul ξ
    have hcomp : HasFDerivAt f ((InnerProductSpace.toDual ℝ E (gradient ψ (S x))).comp
        (ξ • ContinuousLinearMap.id ℝ E)) x := hψ_at.comp x hS_at
    have hgrad_at : HasGradientAt f (ξ • gradient ψ (S x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hcomp using 1
      ext v
      simp
    exact hgrad_at.gradient
  have hf_mem : MemLp f (ENNReal.ofReal r) γ :=
    (memLp_map_measure_iff hψ_mem.aestronglyMeasurable hS_meas.aemeasurable).mp hψ_mem
  have hgradψ_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hgψ_comp_mem : MemLp (fun x ↦ gradient ψ (S x)) (ENNReal.ofReal r) γ :=
    (memLp_map_measure_iff hgψ_mem.aestronglyMeasurable hS_meas.aemeasurable).mp hgψ_mem
  have hg_mem : MemLp (gradient f) (ENNReal.ofReal r) γ := by
    rw [hgrad_f]
    exact hgψ_comp_mem.const_smul ξ
  let mψ : ℝ := ∫ y : E, ψ y ∂(isotropicGaussian E ξ)
  have hint_eq : ∫ x : E, f x ∂γ = mψ := by
    rw [show mψ = ∫ y : E, ψ y ∂(isotropicGaussian E ξ) from rfl, isotropicGaussian,
      integral_map hS_meas.aemeasurable hψ.continuous.aestronglyMeasurable]
  have hlhs_eq :
      (eLpNorm (fun x ↦ f x - ∫ y : E, f y ∂γ) (ENNReal.ofReal r) γ).toReal =
        (eLpNorm (fun x ↦ ψ x - mψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal := by
    have hm : AEStronglyMeasurable (fun x : E ↦ ψ x - mψ) (isotropicGaussian E ξ) :=
      (hψ.continuous.sub continuous_const).aestronglyMeasurable
    rw [hint_eq, isotropicGaussian,
      show (fun x ↦ f x - mψ) = (fun x ↦ ψ x - mψ) ∘ S from rfl,
      ← eLpNorm_map_measure hm hS_meas.aemeasurable]
  have hrhs_eq :
      (eLpNorm (gradient f) (ENNReal.ofReal r) γ).toReal =
        ξ * (eLpNorm (gradient ψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal := by
    rw [hgrad_f, show (fun x ↦ ξ • gradient ψ (S x)) = ξ • (fun x ↦ gradient ψ (S x)) from rfl,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hξ.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hξ.le, isotropicGaussian,
      show (fun x ↦ gradient ψ (S x)) = (gradient ψ) ∘ S from rfl,
      ← eLpNorm_map_measure hgradψ_cont.aestronglyMeasurable hS_meas.aemeasurable]
  have hpoinc := (stdGaussian_lr_poincare hr hf_cd hf_mem hg_mem).2
  rw [hlhs_eq, hrhs_eq] at hpoinc
  calc (eLpNorm (fun x ↦ ψ x - mψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal
      ≤ (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
          (ξ * (eLpNorm (gradient ψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal) := hpoinc
    _ = ξ * (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
          (eLpNorm (gradient ψ) (ENNReal.ofReal r) (isotropicGaussian E ξ)).toReal := by ring

end IsotropicPoincare

/-! ### 5. Euclidean $C_c^\infty(\mathbb{R}^d)$ Specialization -/

section EuclideanCcinfty

/-- Identification of the multivariate normal law `multivariateGaussian 0 (ξ^2 • 1)` on
`EuclideanSpace ℝ (Fin d)` with `isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ`. -/
lemma multivariateGaussian_smul_one_eq_isotropicGaussian (d : ℕ) (ξ : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((ξ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (R := ℝ))
    (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0
  rw [multivariateGaussian_zero_one] at hmap
  have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Matrix.toEuclideanLin (ξ • (1 : Matrix (Fin d) (Fin d) ℝ))) x + 0) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ ξ • x := by
    ext x i; simp
  have hcov : (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)) * 1 *
      (ξ • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose =
      (ξ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, sq]
  rw [hlin, hcov, map_zero, zero_add] at hmap
  exact hmap.symm

/-- **Isotropic Gaussian $L^r$-Poincaré inequality on $\mathbb{R}^d$ for smooth compactly
supported functions**: for every dimension $d \ge 1$, exponent $1 \le r < \infty$, and $\xi > 0$,
there exists $D > 0$ depending only on $d, r, \xi$ (specifically $D = \xi \frac{\pi}{2} M_r^{1/r}$)
such that `‖ψ - ∫ ψ ∂N_ξ‖_{L^r(N_ξ)} ≤ D * ‖∇ ψ‖_{L^r(N_ξ)}` for all `ψ ∈ C_c^\infty(ℝ^d)`. -/
theorem euclidean_ccinfty_isotropicGaussian_lr_poincare
    {d : ℕ} (_hd : 1 ≤ d) {r ξ : ℝ} (hr : 1 ≤ r) (hξ : 0 < ξ) :
    ∃ D : ℝ, 0 < D ∧ ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (eLpNorm (fun x ↦ ψ x - ∫ y, ψ y ∂(multivariateGaussian 0 ((ξ ^ 2) • 1)))
          (ENNReal.ofReal r) (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal ≤
        D * (eLpNorm (gradient ψ) (ENNReal.ofReal r)
          (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal := by
  let D : ℝ := ξ * (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r)
  have hMr : 0 < gaussianAbsMoment r := gaussianAbsMoment_pos hr
  have hD : 0 < D := by positivity
  refine ⟨D, hD, fun ψ hψ_cd hψ_supp ↦ ?_⟩
  rw [multivariateGaussian_smul_one_eq_isotropicGaussian d ξ]
  have : IsProbabilityMeasure (isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ) :=
    isProbabilityMeasure_isotropicGaussian _ ξ
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hψ_mem : MemLp ψ (ENNReal.ofReal r) (isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ) :=
    memLp_of_hasCompactSupport hψ_cd.continuous hψ_supp
  have hg_mem : MemLp (gradient ψ) (ENNReal.ofReal r)
      (isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ) :=
    memLp_gradient_of_hasCompactSupport hψ_c1 hψ_supp
  exact (isotropicGaussian_lr_poincare hr hξ hψ_c1 hψ_mem hg_mem).2

end EuclideanCcinfty

/-! ### 6. Non-Vacuity and Linear Lower-Bound Sharpness -/

section Witnesses

private lemma measure_pos_isotropicGaussian_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ξ : ℝ} (hξ : 0 < ξ) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < isotropicGaussian E ξ U := by
  rw [isotropicGaussian, Measure.map_apply (continuous_const_smul ξ).measurable hU.measurableSet]
  have hpre_open : IsOpen ((fun x : E ↦ ξ • x) ⁻¹' U) :=
    hU.preimage (continuous_const_smul ξ)
  obtain ⟨x₀, hx₀⟩ := hne
  have hpre_ne : ((fun x : E ↦ ξ • x) ⁻¹' U).Nonempty :=
    ⟨ξ⁻¹ • x₀, by simp [Set.mem_preimage, smul_smul, hξ.ne', hx₀]⟩
  obtain ⟨y, hy⟩ := hpre_ne
  have hy_supp : y ∈ (stdGaussian E).support :=
    TauCeti.Probability.support_stdGaussian E ▸ Set.mem_univ y
  rw [Measure.mem_support_iff] at hy_supp
  have hev : ∀ᶠ s in (𝓝 y).smallSets, s ⊆ (fun x : E ↦ ξ • x) ⁻¹' U :=
    eventually_smallSets.mpr ⟨_, hpre_open.mem_nhds hy, fun _ h ↦ h⟩
  obtain ⟨V, hV, hVU⟩ := (hy_supp.and_eventually hev).exists
  exact lt_of_lt_of_le hV (measure_mono hVU)

/-- **Non-vacuity in $C_c^\infty(\mathbb{R}^d)$**: for $d \ge 1$, $1 \le r < \infty$, and $\xi > 0$,
there exists $\psi \in C_c^\infty(\mathbb{R}^d)$ for which both sides of the Gaussian
$L^r$-Poincaré inequality are strictly positive. -/
theorem exists_ccinfty_isotropicGaussian_lr_poincare_pos
    {d : ℕ} (hd : 1 ≤ d) {r ξ : ℝ} (hr : 1 ≤ r) (hξ : 0 < ξ) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 < (eLpNorm (fun x ↦ ψ x - ∫ y, ψ y ∂(multivariateGaussian 0 ((ξ ^ 2) • 1)))
        (ENNReal.ofReal r) (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal ∧
      (eLpNorm (fun x ↦ ψ x - ∫ y, ψ y ∂(multivariateGaussian 0 ((ξ ^ 2) • 1)))
        (ENNReal.ofReal r) (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal ≤
        ξ * (Real.pi / 2) * (gaussianAbsMoment r) ^ (1 / r) *
          (eLpNorm (gradient ψ) (ENNReal.ofReal r)
            (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨_, _, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin d))
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_supp, _, _⟩ :=
    hcut (0 : EuclideanSpace ℝ (Fin d)) (r := 1) (R := 2) zero_le_one one_lt_two
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (Set.Subset.trans (subset_tsupport ψ) hψ_supp)
  rw [multivariateGaussian_smul_one_eq_isotropicGaussian d ξ]
  set N : Measure (EuclideanSpace ℝ (Fin d)) := isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ
  have : IsProbabilityMeasure N := isProbabilityMeasure_isotropicGaussian _ ξ
  have hψ_bdd : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ hψ_range (Set.mem_range_self x)
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hψ_mem : MemLp ψ (ENNReal.ofReal r) N := memLp_of_hasCompactSupport hψ_cd.continuous hψ_cs
  have hg_mem : MemLp (gradient ψ) (ENNReal.ofReal r) N :=
    memLp_gradient_of_hasCompactSupport hψ_c1 hψ_cs
  have hupper := (isotropicGaussian_lr_poincare hr hξ hψ_c1 hψ_mem hg_mem).2
  let c : ℝ := ∫ y, ψ y ∂N
  have hball_pos : 0 < N (Metric.ball 0 1) :=
    measure_pos_isotropicGaussian_of_isOpen hξ Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hext_ne : ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 3, by
      simp [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]; norm_num⟩
  have hext_pos : 0 < N (Metric.closedBall 0 2)ᶜ :=
    measure_pos_isotropicGaussian_of_isOpen hξ Metric.isClosed_closedBall.isOpen_compl hext_ne
  have hc_lt_one : c < 1 := by
    have hle : c ≤ ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).indicator 1 x ∂N := by
      refine integral_mono (hψ_mem.integrable (by simpa using ENNReal.ofReal_le_ofReal hr))
        ((integrable_const 1).indicator measurableSet_closedBall) fun x ↦ ?_
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2
      · simp [hx, (hψ_bdd x).2]
      · have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψ_supp hmem)
        simp [hx, hzero]
    have hind : ∫ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).indicator 1 x ∂N =
        N.real (Metric.closedBall 0 2) := by
      simp [integral_indicator measurableSet_closedBall, Measure.real]
    have hreal_ext : 0 < N.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2)ᶜ :=
      ENNReal.toReal_pos hext_pos.ne' (measure_ne_top N _)
    have hcompl := measureReal_compl (μ := N)
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) measurableSet_closedBall
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hind hreal_ext hcompl
    linarith
  have hmom_pos : 0 < ∫ x, |ψ x - c| ^ r ∂N := by
    have hint_lhs : Integrable (fun x ↦ |ψ x - c| ^ r) N := by
      have hpow := (hψ_mem.sub (memLp_const c)).integrable_norm_rpow (by simp [hr0]) (by simp)
      simpa only [ENNReal.toReal_ofReal hr0.le, Pi.sub_apply, Real.norm_eq_abs] using hpow
    have hset_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, |ψ x - c| ^ r ∂N ≤
        ∫ x, |ψ x - c| ^ r ∂N :=
      setIntegral_le_integral hint_lhs (ae_of_all _ fun _ ↦ by positivity)
    have hball_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, |ψ x - c| ^ r ∂N =
        (1 - c) ^ r * N.real (Metric.ball 0 1) := by
      have hcongr : Set.EqOn (fun x ↦ |ψ x - c| ^ r) (fun _ ↦ (1 - c) ^ r)
          (Metric.ball 0 1) := fun x hx ↦ by
        have h1 : ψ x = 1 := hψ_one (Metric.ball_subset_closedBall hx)
        dsimp only; rw [h1, abs_of_nonneg (sub_nonneg.mpr hc_lt_one.le)]
      rw [setIntegral_congr_fun measurableSet_ball hcongr, setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real]
    have hreal_ball : 0 < N.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ENNReal.toReal_pos hball_pos.ne' (measure_ne_top N _)
    have h1c_pos : 0 < (1 - c) ^ r := Real.rpow_pos_of_pos (sub_pos.mpr hc_lt_one) r
    linarith [mul_pos h1c_pos hreal_ball]
  have hlhs_pos : 0 < (eLpNorm (fun x ↦ ψ x - c) (ENNReal.ofReal r) N).toReal := by
    rw [show (fun x ↦ ψ x - c) = ψ - fun _ ↦ c from rfl,
      eLpNorm_toReal_eq_rpow_integral hr0 (hψ_mem.sub (memLp_const c))]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using Real.rpow_pos_of_pos hmom_pos (1 / r)
  exact ⟨ψ, hψ_cd, hψ_cs, hlhs_pos, hupper⟩

/-- **Coordinate-functional moments under `multivariateGaussian 0 (ξ^2 • 1)`**: for $d \ge 1$,
$1 \le r < \infty$, and $\xi > 0$, the first coordinate linear functional `ℓ x = ⟪e₁, x⟫` satisfies
`ℓ ∈ C^∞ ∩ L^r(N_ξ)`, `∇ℓ ≡ e₁`, `∫ ℓ dN_ξ = 0`, `‖∇ℓ‖_{L^r(N_ξ)} = 1`, and
`‖ℓ‖_{L^r(N_ξ)} = ξ * M_r^(1/r)`. -/
theorem isotropicGaussian_coord_moments
    {d : ℕ} (hd : 1 ≤ d) {r ξ : ℝ} (hr : 1 ≤ r) (hξ : 0 < ξ) :
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪e₁, x⟫
    let N : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 ((ξ ^ 2) • 1)
    ContDiff ℝ ∞ ℓ ∧
      MemLp ℓ (ENNReal.ofReal r) N ∧
      (∀ x, gradient ℓ x = e₁) ∧
      ∫ x, ℓ x ∂N = 0 ∧
      (eLpNorm (gradient ℓ) (ENNReal.ofReal r) N).toReal = 1 ∧
      (eLpNorm ℓ (ENNReal.ofReal r) N).toReal = ξ * (gaussianAbsMoment r) ^ (1 / r) := by
  intro e₁ ℓ N
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hN_eq : N = isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ :=
    multivariateGaussian_smul_one_eq_isotropicGaussian d ξ
  have : IsProbabilityMeasure N := by rw [hN_eq]; exact isProbabilityMeasure_isotropicGaussian _ ξ
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hℓ_eq : ℓ = (innerSL ℝ e₁) := by ext x; simp [ℓ]
  have hℓ_cd : ContDiff ℝ ∞ ℓ := by rw [hℓ_eq]; exact (innerSL ℝ e₁).contDiff.of_le le_top
  have hℓ_grad : ∀ x, gradient ℓ x = e₁ := fun x ↦ by
    have h' : HasFDerivAt ℓ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) e₁) x := by
      rw [hℓ_eq]; exact (innerSL ℝ e₁).hasFDerivAt (x := x)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h'.hasGradientAt.gradient
  let S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ξ • x
  have hS_meas : Measurable S := (continuous_const_smul ξ).measurable
  have hℓ_int_pow : Integrable (fun x ↦ |ℓ x| ^ r) N := by
    rw [hN_eq, isotropicGaussian,
      integrable_map_measure (g := fun x ↦ |ℓ x| ^ r)
        ((continuous_abs.comp hℓ_cd.continuous).rpow_const
          fun _ ↦ Or.inr hr0.le).aestronglyMeasurable hS_meas.aemeasurable]
    have heq : (fun x ↦ |ℓ (S x)| ^ r) = fun x ↦ ξ ^ r * |⟪e₁, x⟫| ^ r := by
      ext x
      simp [ℓ, S, real_inner_smul_right, abs_mul, abs_of_nonneg hξ.le,
        Real.mul_rpow hξ.le (abs_nonneg _)]
    rw [show (fun x ↦ |ℓ x| ^ r) ∘ S = fun x ↦ |ℓ (S x)| ^ r from rfl, heq]
    exact (integrable_abs_inner_rpow_stdGaussian hr e₁).const_mul _
  have hℓ_mem : MemLp ℓ (ENNReal.ofReal r) N := by
    have hℓ_pow : Integrable (fun x ↦ ‖ℓ x‖ ^ (ENNReal.ofReal r).toReal) N := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using hℓ_int_pow
    exact (integrable_norm_rpow_iff hℓ_cd.continuous.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mp hℓ_pow
  have hℓ_mean : ∫ x, ℓ x ∂N = 0 := by
    rw [hN_eq, isotropicGaussian,
      integral_map hS_meas.aemeasurable hℓ_cd.continuous.aestronglyMeasurable]
    have heq : (fun x ↦ ℓ (S x)) = fun x ↦ ξ * (innerSL ℝ e₁ x) := by
      ext x; simp [ℓ, S, real_inner_smul_right]
    rw [heq, integral_const_mul, integral_strongDual_stdGaussian, mul_zero]
  have hgrad_norm : (eLpNorm (gradient ℓ) (ENNReal.ofReal r) N).toReal = 1 := by
    have heq : gradient ℓ = fun _ ↦ e₁ := funext hℓ_grad
    rw [heq, eLpNorm_const _ (ENNReal.ofReal_pos.mpr hr0).ne' (NeZero.ne N), measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, he₁_norm, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hℓ_norm : (eLpNorm ℓ (ENNReal.ofReal r) N).toReal = ξ * (gaussianAbsMoment r) ^ (1 / r) := by
    rw [eLpNorm_toReal_eq_rpow_integral hr0 hℓ_mem]
    have hint : ∫ x, ‖ℓ x‖ ^ r ∂N = ξ ^ r * gaussianAbsMoment r := by
      simp only [Real.norm_eq_abs]
      rw [hN_eq, isotropicGaussian,
        integral_map (f := fun x ↦ |ℓ x| ^ r) hS_meas.aemeasurable
          ((continuous_abs.comp hℓ_cd.continuous).rpow_const
            fun _ ↦ Or.inr hr0.le).aestronglyMeasurable]
      have heq : (fun x ↦ |ℓ (S x)| ^ r) = fun x ↦ ξ ^ r * |⟪e₁, x⟫| ^ r := by
        ext x
        simp [ℓ, S, real_inner_smul_right, abs_mul, abs_of_nonneg hξ.le,
          Real.mul_rpow hξ.le (abs_nonneg _)]
      rw [heq, integral_const_mul, integral_abs_inner_rpow_stdGaussian hr e₁, he₁_norm,
        Real.one_rpow, mul_one]
    rw [hint, Real.mul_rpow (by positivity) (gaussianAbsMoment_pos hr).le,
      ← Real.rpow_mul hξ.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  exact ⟨hℓ_cd, hℓ_mem, hℓ_grad, hℓ_mean, hgrad_norm, hℓ_norm⟩

/-- **Linear lower-bound sharpness in $\xi$ and $M_r^{1/r}$**: for $d \ge 1$, $1 \le r < \infty$,
and $\xi > 0$, any constant $D$ satisfying the $C_c^\infty(\mathbb{R}^d)$ Gaussian $L^r$-Poincaré
inequality under `multivariateGaussian 0 (ξ^2 • 1)` must satisfy `ξ * M_r^(1/r) ≤ D`. -/
theorem isotropicGaussian_poincare_const_lower_bound
    {d : ℕ} (hd : 1 ≤ d) {r ξ D : ℝ} (hr : 1 ≤ r) (hξ : 0 < ξ)
    (hD : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (eLpNorm (fun x ↦ ψ x - ∫ y, ψ y ∂(multivariateGaussian 0 ((ξ ^ 2) • 1)))
          (ENNReal.ofReal r) (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal ≤
        D * (eLpNorm (gradient ψ) (ENNReal.ofReal r)
          (multivariateGaussian 0 ((ξ ^ 2) • 1))).toReal) :
    ξ * (gaussianAbsMoment r) ^ (1 / r) ≤ D := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set N : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 ((ξ ^ 2) • 1)
  have hN_eq : N = isotropicGaussian (EuclideanSpace ℝ (Fin d)) ξ :=
    multivariateGaussian_smul_one_eq_isotropicGaussian d ξ
  have : IsProbabilityMeasure N := by rw [hN_eq]; exact isProbabilityMeasure_isotropicGaussian _ ξ
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let ℓ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪e₁, x⟫
  obtain ⟨hℓ_cd, hℓ_mem, hℓ_grad, hℓ_mean, hgrad_norm, hℓ_norm⟩ :=
    isotropicGaussian_coord_moments hd hr hξ
  obtain ⟨c, hc0, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin d))
  choose χ hχ_cd hχ_range hχ_eqOne hχ_supp hχ_grad _ using
    fun n : ℕ ↦ hcut (0 : EuclideanSpace ℝ (Fin d)) (r := (n : ℝ) + 1) (R := 2 * ((n : ℝ) + 1))
      (by positivity) (by linarith)
  let ℓn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ χ n x * ℓ x
  have hχ_c1 : ∀ n : ℕ, ContDiff ℝ 1 (χ n) := fun n ↦ (hχ_cd n).of_le (by simp)
  have hℓn_cd : ∀ n : ℕ, ContDiff ℝ ∞ (ℓn n) := fun n ↦ (hχ_cd n).mul hℓ_cd
  have hℓn_cs : ∀ n : ℕ, HasCompactSupport (ℓn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (Set.Subset.trans (subset_tsupport (ℓn n))
        (Set.Subset.trans (tsupport_mul_subset_left (f := χ n) (g := ℓ)) (hχ_supp n)))
  have hmem_n : ∀ n : ℕ, MemLp (ℓn n) (ENNReal.ofReal r) N := fun n ↦
    memLp_of_hasCompactSupport (hℓn_cd n).continuous (hℓn_cs n)
  have hmem_gn : ∀ n : ℕ, MemLp (gradient (ℓn n)) (ENNReal.ofReal r) N := fun n ↦
    memLp_gradient_of_hasCompactSupport ((hℓn_cd n).of_le (by simp)) (hℓn_cs n)
  have he₁_val :
      (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ e₁) (ENNReal.ofReal r) N).toReal = 1 := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ e₁) = gradient ℓ from (funext hℓ_grad).symm]
    exact hgrad_norm
  have hℓn_int_tendsto : Tendsto (fun n : ℕ ↦ ∫ y, ℓn n y ∂N) atTop (𝓝 0) := by
    rw [← hℓ_mean]
    exact tendsto_integral_cutoff_mul
      (hℓ_mem.integrable (by simpa using ENNReal.ofReal_le_ofReal hr))
      (fun n ↦ (hχ_cd n).continuous) (fun n x ↦ hχ_range n (Set.mem_range_self x)) hχ_eqOne
  have hℓn_diff_tendsto :
      Tendsto (fun n : ℕ ↦ (eLpNorm (fun x ↦ ℓ x - ℓn n x) (ENNReal.ofReal r) N).toReal)
        atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_cutoff_mul hr0 hℓ_cd.continuous hℓ_mem (fun n ↦ (hχ_cd n).continuous)
      (fun n x ↦ hχ_range n (Set.mem_range_self x)) hχ_eqOne
      (fun n ↦ (hℓn_cs n).exists_bound_of_continuous (hℓn_cd n).continuous)
  have hgrad_diff_tendsto :
      Tendsto (fun n : ℕ ↦ (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal)
        atTop (𝓝 0) := by
    have hgrad_eq : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), gradient (ℓn n) x - e₁ =
        (χ n x - 1) • e₁ + ℓ x • gradient (χ n) x := fun n x ↦ by
      rw [gradient_mul ((hχ_c1 n).differentiable one_ne_zero x)
        ((hℓ_cd.of_le (by simp)).differentiable one_ne_zero x), hℓ_grad x, sub_smul, one_smul]
      exact add_sub_right_comm _ _ _
    have hχ_grad_cont : ∀ n : ℕ, Continuous (gradient (χ n)) := fun n ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        ((hχ_c1 n).continuous_fderiv one_ne_zero)
    have ht1_eq : ∀ n : ℕ, (eLpNorm (fun x ↦ (χ n x - 1) • e₁) (ENNReal.ofReal r) N).toReal =
        (eLpNorm (fun x ↦ (1 : ℝ) - χ n x * 1) (ENNReal.ofReal r) N).toReal := fun n ↦
      congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (((hχ_cd n).continuous.sub continuous_const).smul continuous_const).aestronglyMeasurable
        (continuous_const.sub ((hχ_cd n).continuous.mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
            abs_sub_comm]))
    have ht1_tendsto :
        Tendsto (fun n : ℕ ↦ (eLpNorm (fun x ↦ (χ n x - 1) • e₁) (ENNReal.ofReal r) N).toReal)
          atTop (𝓝 0) := by
      simp_rw [ht1_eq]
      exact tendsto_eLpNorm_sub_cutoff_mul hr0 continuous_const (memLp_const 1)
        (fun n ↦ (hχ_cd n).continuous) (fun n x ↦ hχ_range n (Set.mem_range_self x))
        hχ_eqOne (fun n ↦ ⟨1, fun x ↦ by
          have hm := hχ_range n (Set.mem_range_self x)
          simpa [Real.norm_eq_abs, abs_of_nonneg hm.1] using hm.2⟩)
    have hχ_grad_bound : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
        ‖gradient (χ n) x‖ ≤ c / ((n : ℝ) + 1) := fun n x ↦ by
      have hg_le := hχ_grad n x
      rwa [show 2 * ((n : ℝ) + 1) - ((n : ℝ) + 1) = (n : ℝ) + 1 by ring] at hg_le
    have hsum_le : ∀ n : ℕ,
        (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal ≤
          (eLpNorm (fun x ↦ (χ n x - 1) • e₁) (ENNReal.ofReal r) N).toReal +
            (c / ((n : ℝ) + 1)) * (eLpNorm ℓ (ENNReal.ofReal r) N).toReal := by
      intro n
      have hmem1 : MemLp (fun x ↦ (χ n x - 1) • e₁) (ENNReal.ofReal r) N :=
        MemLp.of_bound
          (((hχ_cd n).continuous.sub continuous_const).smul continuous_const).aestronglyMeasurable
          ‖e₁‖ (ae_of_all _ fun x ↦ by
            have hmem := hχ_range n (Set.mem_range_self x)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩))
      have hc_nn : 0 ≤ c / ((n : ℝ) + 1) := div_nonneg hc0 (by positivity)
      obtain ⟨hmem2, ht2_le⟩ := memLp_and_eLpNorm_toReal_le_const_mul hc_nn hℓ_mem
        (hℓ_cd.continuous.smul (hχ_grad_cont n)).aestronglyMeasurable fun x ↦ by
          change ‖ℓ x • gradient (χ n) x‖ ≤ c / ((n : ℝ) + 1) * ‖ℓ x‖
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hχ_grad_bound n x) (abs_nonneg _)
      have heq : (fun x ↦ gradient (ℓn n) x - e₁) =
          fun x ↦ (χ n x - 1) • e₁ + ℓ x • gradient (χ n) x := funext (hgrad_eq n)
      rw [heq]
      exact (eLpNorm_toReal_add_le hr hmem1 hmem2).trans (add_le_add le_rfl ht2_le)
    have hc_div : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrhs_tendsto :
        Tendsto (fun n : ℕ ↦ (eLpNorm (fun x ↦ (χ n x - 1) • e₁) (ENNReal.ofReal r) N).toReal +
            (c / ((n : ℝ) + 1)) * (eLpNorm ℓ (ENNReal.ofReal r) N).toReal)
          atTop (𝓝 0) := by
      simpa using ht1_tendsto.add (hc_div.mul tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
      (fun _ ↦ ENNReal.toReal_nonneg) hsum_le
  -- Combine triangle inequality with `hD (ℓn n)` and pass to `n → ∞`.
  have hLHS_n : ∀ n : ℕ,
      (eLpNorm ℓ (ENNReal.ofReal r) N).toReal ≤
        (eLpNorm (fun x ↦ ℓn n x - ∫ y, ℓn n y ∂N) (ENNReal.ofReal r) N).toReal +
          (eLpNorm (fun x ↦ ℓ x - ℓn n x) (ENNReal.ofReal r) N).toReal +
          |∫ y, ℓn n y ∂N| := fun n ↦ by
    simpa only [sub_zero] using
      eLpNorm_sub_const_tri hr hr0 hℓ_mem (hmem_n n) 0 (∫ y, ℓn n y ∂N)
  have hgrad_n_le : ∀ n : ℕ,
      (eLpNorm (gradient (ℓn n)) (ENNReal.ofReal r) N).toReal ≤
        1 + (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal := by
    intro n
    have hadd : (eLpNorm (gradient (ℓn n)) (ENNReal.ofReal r) N).toReal ≤
        (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ e₁) (ENNReal.ofReal r) N).toReal +
          (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal := by
      conv_lhs =>
        rw [show gradient (ℓn n) = fun x ↦ e₁ + (gradient (ℓn n) x - e₁) from
          funext fun _ ↦ (add_sub_cancel _ _).symm]
      exact eLpNorm_toReal_add_le hr (memLp_const e₁) ((hmem_gn n).sub (memLp_const e₁))
    rwa [he₁_val] at hadd
  have hD_nonneg : 0 ≤ D := by
    by_contra! hD_neg'
    have htri : ∀ n : ℕ,
        1 - (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal ≤
          (eLpNorm (gradient (ℓn n)) (ENNReal.ofReal r) N).toReal := by
      intro n
      have hadd : (eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ e₁) (ENNReal.ofReal r) N).toReal ≤
          (eLpNorm (gradient (ℓn n)) (ENNReal.ofReal r) N).toReal +
            (eLpNorm (fun x ↦ e₁ - gradient (ℓn n) x) (ENNReal.ofReal r) N).toReal := by
        conv_lhs =>
          rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ e₁) =
            fun x ↦ gradient (ℓn n) x + (e₁ - gradient (ℓn n) x) from
            funext fun _ ↦ (add_sub_cancel _ _).symm]
        exact eLpNorm_toReal_add_le hr (hmem_gn n) ((memLp_const e₁).sub (hmem_gn n))
      have hrev : (eLpNorm (fun x ↦ e₁ - gradient (ℓn n) x) (ENNReal.ofReal r) N).toReal =
          (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal :=
        congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          ((memLp_const e₁).sub (hmem_gn n)).aestronglyMeasurable
          ((hmem_gn n).sub (memLp_const e₁)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ norm_sub_rev _ _))
      linarith
    obtain ⟨n, hn⟩ :=
      (hgrad_diff_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hgn_pos : 0 < (eLpNorm (gradient (ℓn n)) (ENNReal.ofReal r) N).toReal := by
      linarith [htri n]
    have hneg := mul_neg_of_neg_of_pos hD_neg' hgn_pos
    have hnn : 0 ≤ (eLpNorm (fun x ↦ ℓn n x - ∫ y, ℓn n y ∂N) (ENNReal.ofReal r) N).toReal :=
      ENNReal.toReal_nonneg
    linarith [hD (ℓn n) (hℓn_cd n) (hℓn_cs n)]
  have hfinal_n : ∀ n : ℕ,
      (eLpNorm ℓ (ENNReal.ofReal r) N).toReal ≤
        D * (1 + (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal) +
          (eLpNorm (fun x ↦ ℓ x - ℓn n x) (ENNReal.ofReal r) N).toReal +
          |∫ y, ℓn n y ∂N| := fun n ↦
    (hLHS_n n).trans (by
      gcongr; exact (hD (ℓn n) (hℓn_cd n) (hℓn_cs n)).trans
        (mul_le_mul_of_nonneg_left (hgrad_n_le n) hD_nonneg))
  have hRHS_tendsto :
      Tendsto (fun n : ℕ ↦
        D * (1 + (eLpNorm (fun x ↦ gradient (ℓn n) x - e₁) (ENNReal.ofReal r) N).toReal) +
          (eLpNorm (fun x ↦ ℓ x - ℓn n x) (ENNReal.ofReal r) N).toReal +
          |∫ y, ℓn n y ∂N|)
        atTop (𝓝 D) := by
    simpa using
      (((hgrad_diff_tendsto.const_add 1).const_mul D).add hℓn_diff_tendsto).add
        hℓn_int_tendsto.abs
  rw [← hℓ_norm]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_tendsto
    (Filter.Eventually.of_forall hfinal_n)

end Witnesses

end PaperLib.ProbabilityTheory
