module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical
public import PaperLib.Probability.Diffusion.UnadjustedLangevin.Gibbs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Gibbs Measure Invariance for Overdamped Langevin Diffusions

This module proves that the Boltzmann–Gibbs probability measure
`MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U` is an invariant distribution for
the pathwise overdamped Langevin stochastic differential equation
`dY_t = -∇U(Y_t) dt + √2 dW_t` on `EuclideanSpace ℝ (Fin d)` whenever `U` is differentiable,
`μ`-strongly convex on `univ` (`0 < μ`), and has `L`-Lipschitz gradient:

1. **Generator stationarity and Fubini independence**: shows via coordinate integration by parts
   that `∫ x, L_U φ(x) ∂(gibbsMeasure volume 1 U) = 0` for all `C²` test functions `φ` with
   bounded first and second derivatives, and establishes Fubini independence for `pathwiseFlow` at
   random initial states independent of the driving Brownian motion `W`.
2. **Smooth Gibbs invariance**: differentiates
   `s ↦ ∫ x, E[φ₀(Φ_s(x))] ∂(gibbsMeasure volume 1 U)` under the integral sign via the classical
   Kolmogorov backward PDE (`hasDerivAt_integral_pathwiseFlow`) and uses characteristic functions
   (`Measure.ext_of_charFun`) to establish Gibbs invariance for smooth potentials with bounded
   third derivatives.
3. **General Gibbs invariance via mollification**: lifts invariance to arbitrary differentiable
   `μ`-strongly convex potentials with `L`-Lipschitz gradient
   (`PaperLib.ProbabilityTheory.hasLaw_langevinFlow_diffSqrt_gibbsMeasure` and
   `PaperLib.ProbabilityTheory.hasLaw_langevinFlow_gibbsMeasure`) via smooth bump mollification.

## Main results

* `PaperLib.ProbabilityTheory.hasLaw_langevinFlow_diffSqrt_gibbsMeasure_of_contDiff`,
  `PaperLib.ProbabilityTheory.hasLaw_langevinFlow_diffSqrt_gibbsMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_langevinFlow_gibbsMeasure`.

## References

* A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin
  algorithm*, Ann. Appl. Probab. 27 (2017), 1551–1587, DOI: 10.1214/16-AAP1238.
* A. S. Dalalyan and A. Karagulyan, *User-friendly guarantees for the Langevin Monte Carlo with
  inaccurate gradient*, Stochastic Process. Appl. 129 (2019), 5278–5311,
  DOI: 10.1016/j.spa.2019.02.016.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Springer, 1998,
  DOI: 10.1007/978-1-4612-0949-2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Real

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Generator stationarity, Fubini independence, and smooth invariance -/

section SmoothInvariance

private lemma inner_gradient_eq_sum_fderiv_single {d : ℕ} (f g : Euc(d) → ℝ) (x : Euc(d)) :
    ⟪gradient f x, gradient g x⟫_ℝ =
      ∑ i : Fin d,
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, gradient_apply_eq_fderiv_single, mul_comm]

private lemma lineDeriv_fderiv_apply {d : ℕ} {φ : Euc(d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (v x : Euc(d)) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v) (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
  have h1 : HasFDerivAt (fun z : Euc(d) ↦ fderiv ℝ φ z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  simpa [Function.comp_def] using h1.comp_hasDerivAt_of_eq 0 hline (by simp)

private lemma integral_kolmogorovOperator_gibbsMeasure_eq_zero {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {φ : Euc(d) → ℝ} {M₁ M₂ : ℝ} (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_d1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ M₁) (hφ_d2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ M₂)
    (s : ℝ) :
    ∫ x : Euc(d), kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ)
        (fun z ↦ -gradient U z) s x (φ x) (∇ φ x)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ φ) s x)
        ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) = 0 := by
  have hexp_int := Measure.integrable_exp_neg_of_strongConvexOn hU_sc hμ
  have h0_int := integrable_norm_pow_mul_exp_neg hμ hU_sc 0
  have h1_int := integrable_norm_pow_mul_exp_neg hμ hU_sc 1
  have hgrad_growth : ∀ x : Euc(d), ‖gradient U x‖ ≤ ‖gradient U 0‖ + L * ‖x‖ := fun x ↦ by
    have h1 := hU_lip.dist_le_mul x 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    linarith [norm_sub_norm_le (gradient U x) (gradient U 0)]
  have hφ_c1 : ContDiff ℝ 1 φ := hφ_c2.of_le one_le_two
  have hibp : ∀ i : Fin d,
      ∫ x : Euc(d),
        (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
          fderiv ℝ φ x (EuclideanSpace.single i 1) * gradient U x i) *
          Real.exp (-U x) ∂volume = 0 := by
    intro i
    let e : Euc(d) := EuclideanSpace.single i (1 : ℝ)
    have hfg' : Integrable (fun x : Euc(d) ↦
        fderiv ℝ φ x e * (-gradient U x i * Real.exp (-U x))) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          fderiv ℝ φ x e * (-gradient U x i * Real.exp (-U x))) volume :=
        (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero)).mul
          ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            hU_lip.continuous).neg).mul
            (Real.continuous_exp.comp hU_diff.continuous.neg))).aestronglyMeasurable
      have hdom_int : Integrable (fun x : Euc(d) ↦
          (max M₁ 0 * ‖gradient U 0‖ + max M₁ 0 * (L : ℝ) * ‖x‖) * Real.exp (-U x)) volume := by
        have heq : (fun x : Euc(d) ↦
            (max M₁ 0 * ‖gradient U 0‖ + max M₁ 0 * (L : ℝ) * ‖x‖) * Real.exp (-U x)) =
            fun x ↦ (max M₁ 0 * ‖gradient U 0‖) * (‖x‖ ^ 0 * Real.exp (-U x)) +
              (max M₁ 0 * (L : ℝ)) * (‖x‖ ^ 1 * Real.exp (-U x)) := by
          ext x; simp; ring
        rw [heq]
        exact (h0_int.const_mul _).add (h1_int.const_mul _)
      refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
      have hf1 : |fderiv ℝ φ x e| ≤ max M₁ 0 := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ φ x e‖
            ≤ ‖fderiv ℝ φ x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
          _ ≤ max M₁ 0 * 1 := by
              rw [norm_single_fin]
              exact mul_le_mul_of_nonneg_right ((hφ_d1 x).trans (le_max_left _ _)) zero_le_one
          _ = max M₁ 0 := mul_one _
      have hg1 : |gradient U x i| ≤ ‖gradient U 0‖ + (L : ℝ) * ‖x‖ :=
        (PiLp.norm_apply_le (gradient U x) i).trans (hgrad_growth x)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hmul := mul_le_mul hf1 hg1 (abs_nonneg _) (le_max_right M₁ 0)
      nlinarith [(Real.exp_pos (-U x)).le]
    have hf'g : Integrable (fun x : Euc(d) ↦
        fderiv ℝ (fderiv ℝ φ) x e e * Real.exp (-U x)) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          fderiv ℝ (fderiv ℝ φ) x e e * Real.exp (-U x)) volume :=
        (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ) e).continuous.comp
            ((hφ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))).mul
          (Real.continuous_exp.comp hU_diff.continuous.neg)).aestronglyMeasurable
      refine (hexp_int.const_mul (max M₂ 0)).mono' hmeas (.of_forall fun x ↦ ?_)
      have hf2 : ‖fderiv ℝ (fderiv ℝ φ) x e e‖ ≤ max M₂ 0 := by
        calc ‖fderiv ℝ (fderiv ℝ φ) x e e‖
            ≤ ‖fderiv ℝ (fderiv ℝ φ) x e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
          _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖e‖) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ e) (norm_nonneg e)
          _ ≤ max M₂ 0 * 1 * 1 := by
              rw [norm_single_fin]
              gcongr
              exact (hφ_d2 x).trans (le_max_left _ _)
          _ = max M₂ 0 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hf2 (Real.exp_pos _).le
    have hfg : Integrable (fun x : Euc(d) ↦ fderiv ℝ φ x e * Real.exp (-U x)) volume := by
      have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
          fderiv ℝ φ x e * Real.exp (-U x)) volume :=
        (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero)).mul
          (Real.continuous_exp.comp hU_diff.continuous.neg)).aestronglyMeasurable
      refine (hexp_int.const_mul (max M₁ 0)).mono' hmeas (.of_forall fun x ↦ ?_)
      have hf1 : |fderiv ℝ φ x e| ≤ max M₁ 0 := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ φ x e‖
            ≤ ‖fderiv ℝ φ x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
          _ ≤ max M₁ 0 * 1 := by
              rw [norm_single_fin]
              exact mul_le_mul_of_nonneg_right ((hφ_d1 x).trans (le_max_left _ _)) zero_le_one
          _ = max M₁ 0 := mul_one _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hf1 (Real.exp_pos _).le
    have hg_deriv : ∀ x : Euc(d), HasDerivAt (fun t : ℝ ↦ Real.exp (-U (x + t • e)))
        (-gradient U x i * Real.exp (-U x)) 0 := fun x ↦ by
      simpa only [e, ← gradient_apply_eq_fderiv_single U x i] using
        lineDeriv_exp_neg hU_diff e x
    have hparts := integral_mul_lineDeriv_eq_neg i (lineDeriv_fderiv_apply hφ_c2 e)
      hg_deriv hfg' hf'g hfg
    have heq_sub : (fun x : Euc(d) ↦
        (fderiv ℝ (fderiv ℝ φ) x e e - fderiv ℝ φ x e * gradient U x i) * Real.exp (-U x)) =
        fun x ↦ fderiv ℝ (fderiv ℝ φ) x e e * Real.exp (-U x) +
          fderiv ℝ φ x e * (-gradient U x i * Real.exp (-U x)) := by
      ext x; ring
    rw [heq_sub, integral_add hf'g hfg', hparts, add_neg_cancel]
  have hkop_eq : ∀ x : Euc(d),
      kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ) (fun z ↦ -gradient U z) s x
        (φ x) (∇ φ x) (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ φ) s x) =
      ∑ i : Fin d,
        (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
          fderiv ℝ φ x (EuclideanSpace.single i 1) * gradient U x i) := by
    intro x
    simp only [kolmogorovOperator_apply, TauCeti.PDE.spatialHessianMatrix_apply,
      inner_neg_right, inner_gradient_eq_sum_fderiv_single, Matrix.one_apply,
      gradient_apply_eq_fderiv_single]
    have hdiag : (∑ i : Fin d, ∑ j : Fin d,
        (if i = j then (1 : ℝ) else 0) *
          fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hdiag, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [MeasureTheory.gibbsMeasure_def, integral_tilted]
  simp_rw [one_mul, smul_eq_mul, hkop_eq, div_eq_inv_mul, mul_assoc, integral_const_mul,
    mul_comm (Real.exp (-U _)), Finset.sum_mul]
  rw [integral_finsetSum Finset.univ]
  · simp [hibp]
  · intro i _
    have hmeas : AEStronglyMeasurable (fun x : Euc(d) ↦
        (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
          fderiv ℝ φ x (EuclideanSpace.single i 1) * gradient U x i) *
          Real.exp (-U x)) volume := by
      have hc2 : Continuous (fun x : Euc(d) ↦
          fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          ((ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ)
            (EuclideanSpace.single i 1)).continuous.comp
            ((hφ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero))
      have hc1 : Continuous (fun x : Euc(d) ↦
          fderiv ℝ φ x (EuclideanSpace.single i 1) * gradient U x i) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hU_lip.continuous)
      exact ((hc2.sub hc1).mul
        (Real.continuous_exp.comp hU_diff.continuous.neg)).aestronglyMeasurable
    have hdom_int : Integrable (fun x : Euc(d) ↦
        (max M₂ 0 + max M₁ 0 * ‖gradient U 0‖ + max M₁ 0 * (L : ℝ) * ‖x‖) *
          Real.exp (-U x)) volume := by
      have heq : (fun x : Euc(d) ↦
          (max M₂ 0 + max M₁ 0 * ‖gradient U 0‖ + max M₁ 0 * (L : ℝ) * ‖x‖) *
            Real.exp (-U x)) =
          fun x ↦ (max M₂ 0 + max M₁ 0 * ‖gradient U 0‖) * (‖x‖ ^ 0 * Real.exp (-U x)) +
            (max M₁ 0 * (L : ℝ)) * (‖x‖ ^ 1 * Real.exp (-U x)) := by
        ext x; simp; ring
      rw [heq]
      exact (h0_int.const_mul _).add (h1_int.const_mul _)
    refine hdom_int.mono' hmeas (.of_forall fun x ↦ ?_)
    let e : Euc(d) := EuclideanSpace.single i 1
    have hf2 : |fderiv ℝ (fderiv ℝ φ) x e e| ≤ max M₂ 0 := by
      calc |fderiv ℝ (fderiv ℝ φ) x e e|
          = ‖fderiv ℝ (fderiv ℝ φ) x e e‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) x e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖e‖) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ e) (norm_nonneg e)
        _ ≤ max M₂ 0 * 1 * 1 := by
            rw [norm_single_fin]
            gcongr
            exact (hφ_d2 x).trans (le_max_left _ _)
        _ = max M₂ 0 := by ring
    have hf1 : |fderiv ℝ φ x e| ≤ max M₁ 0 := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ φ x e‖
          ≤ ‖fderiv ℝ φ x‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
        _ ≤ max M₁ 0 * 1 := by
            rw [norm_single_fin]
            exact mul_le_mul_of_nonneg_right ((hφ_d1 x).trans (le_max_left _ _)) zero_le_one
        _ = max M₁ 0 := mul_one _
    have hg1 : |gradient U x i| ≤ ‖gradient U 0‖ + (L : ℝ) * ‖x‖ :=
      (PiLp.norm_apply_le (gradient U x) i).trans (hgrad_growth x)
    have hmul : |fderiv ℝ φ x e * gradient U x i| ≤
        max M₁ 0 * ‖gradient U 0‖ + max M₁ 0 * (L : ℝ) * ‖x‖ := by
      rw [abs_mul]
      have hm := mul_le_mul hf1 hg1 (abs_nonneg _) (le_max_right M₁ 0)
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri := (abs_sub _ _).trans (add_le_add hf2 hmul)
    exact mul_le_mul_of_nonneg_right (htri.trans_eq (by ring)) (Real.exp_pos _).le

private lemma one_add_mul_sum_pow {r : ℝ} (k : ℕ) :
    1 + r * ∑ j ∈ Finset.range k, (1 + r) ^ j = (1 + r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    ring

private lemma eulerGridState_eq_sum_add_sub {d : ℕ} (h : ℝ) (φ₁ : Euc(d) → Euc(d))
    (B : Matrix (Fin d) (Fin d) ℝ) (w : ℝ → Euc(d)) (x : Euc(d)) (k : ℕ) :
    eulerGridState h φ₁ B w x k =
      x + (∑ j ∈ Finset.range k, h • φ₁ (eulerGridState h φ₁ B w x j)) +
        Matrix.toEuclideanLin B (w ((k : ℝ) * h) - w 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [eulerGridState_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rw [ih]
    simp only [map_sub]
    module

private lemma eulerGridState_norm_le_of_lipschitz {d : ℕ} {h T M_w : ℝ} (hh : 0 < h)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {w : ℝ → Euc(d)}
    (hw_le : ∀ s ∈ Icc 0 T, ‖Matrix.toEuclideanLin B (w s)‖ ≤ M_w)
    (x : Euc(d)) (k : ℕ) (hk : (k : ℝ) * h ≤ T) :
    ‖eulerGridState h φ₁ B w x k‖ ≤
      (‖x‖ + T * ‖φ₁ 0‖ + 2 * M_w) * (1 + h * K) ^ k := by
  let C : ℝ := ‖x‖ + T * ‖φ₁ 0‖ + 2 * M_w
  have hT0 : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh.le).trans hk
  have hMw0 : 0 ≤ M_w := (norm_nonneg _).trans (hw_le 0 ⟨le_rfl, hT0⟩)
  have hC : 0 ≤ C := by positivity
  have hlip : ∀ z : Euc(d), ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.dist_le_mul z 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
    linarith [norm_sub_norm_le (φ₁ z) (φ₁ 0)]
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hmT : (m : ℝ) * h ≤ T := hk
    rw [eulerGridState_eq_sum_add_sub, map_sub]
    have hw_m : ‖Matrix.toEuclideanLin B (w ((m : ℝ) * h))‖ ≤ M_w :=
      hw_le ((m : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg m) hh.le, hmT⟩
    have hw_0 : ‖Matrix.toEuclideanLin B (w 0)‖ ≤ M_w := hw_le 0 ⟨le_rfl, hT0⟩
    have hsum_le : ‖∑ j ∈ Finset.range m, h • φ₁ (eulerGridState h φ₁ B w x j)‖ ≤
        T * ‖φ₁ 0‖ + (h * K) * ∑ j ∈ Finset.range m, C * (1 + h * K) ^ j := by
      calc ‖∑ j ∈ Finset.range m, h • φ₁ (eulerGridState h φ₁ B w x j)‖
          ≤ ∑ j ∈ Finset.range m, ‖h • φ₁ (eulerGridState h φ₁ B w x j)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range m, h * ‖φ₁ (eulerGridState h φ₁ B w x j)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg hh.le]
        _ ≤ ∑ j ∈ Finset.range m, (h * ‖φ₁ 0‖ + (h * K) * (C * (1 + h * K) ^ j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j < m := Finset.mem_range.mp hj
            have hjT : (j : ℝ) * h ≤ T :=
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_lt.le) hh.le).trans hmT
            have h1 := hlip (eulerGridState h φ₁ B w x j)
            have h2 := ih j hj_lt hjT
            have hmul := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
            have hle_j : ‖φ₁ (eulerGridState h φ₁ B w x j)‖ ≤
                ‖φ₁ 0‖ + K * (C * (1 + h * K) ^ j) := by linarith
            have hmul2 := mul_le_mul_of_nonneg_left hle_j hh.le
            linarith
        _ = (m : ℝ) * h * ‖φ₁ 0‖ + (h * K) * ∑ j ∈ Finset.range m, C * (1 + h * K) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ T * ‖φ₁ 0‖ + (h * K) * ∑ j ∈ Finset.range m, C * (1 + h * K) ^ j := by
            gcongr
    have htri1 := norm_add_le
      (x + ∑ j ∈ Finset.range m, h • φ₁ (eulerGridState h φ₁ B w x j))
      (Matrix.toEuclideanLin B (w ((m : ℝ) * h)) - Matrix.toEuclideanLin B (w 0))
    have htri2 := norm_add_le x (∑ j ∈ Finset.range m, h • φ₁ (eulerGridState h φ₁ B w x j))
    have hsub_w : ‖Matrix.toEuclideanLin B (w ((m : ℝ) * h)) - Matrix.toEuclideanLin B (w 0)‖ ≤
        2 * M_w := by
      linarith [norm_sub_le (Matrix.toEuclideanLin B (w ((m : ℝ) * h)))
        (Matrix.toEuclideanLin B (w 0))]
    calc ‖x + (∑ j ∈ Finset.range m, h • φ₁ (eulerGridState h φ₁ B w x j)) +
          (Matrix.toEuclideanLin B (w ((m : ℝ) * h)) - Matrix.toEuclideanLin B (w 0))‖
        ≤ C + (h * K) * ∑ j ∈ Finset.range m, C * (1 + h * K) ^ j := by
          dsimp [C]; linarith
      _ = C * (1 + (h * K) * ∑ j ∈ Finset.range m, (1 + h * K) ^ j) := by
          rw [← Finset.mul_sum]; ring
      _ = C * (1 + h * K) ^ m := by rw [one_add_mul_sum_pow m]

private lemma tendsto_eulerProcessPath_of_continuous {d : ℕ}
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {w : ℝ → Euc(d)} (hw0 : w 0 = 0) (hw : Continuous w)
    (x : Euc(d)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ eulerProcessPath ((t + 1) / ((n : ℝ) + 1)) φ₁ B w x t)
      atTop (𝓝 (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (w s)) x t)) := by
  let h_n : ℕ → ℝ := fun n ↦ (t + 1) / ((n : ℝ) + 1)
  let Bw : ℝ → Euc(d) := fun s ↦ Matrix.toEuclideanLin B (w s)
  have hBw_cont : Continuous Bw :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp hw
  have hBw0 : Bw 0 = 0 := by simp [Bw, hw0]
  let X : ℝ → Unit → Euc(d) := fun s _ ↦ pathwiseFlow φ₁ Bw x s
  have hX : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ id B (fun s _ ↦ w s) X := by
    rw [isAdditiveNoiseProcess_iff]
    exact ⟨fun _ ↦ (continuous_pathwiseFlow φ₁ hBw_cont x).continuousOn, fun s _ _ ↦ by
      simpa [X, Bw, hBw0] using pathwiseFlow_eq_integral hφ₁ hBw_cont x s⟩
  obtain ⟨Mw, hMw⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hBw_cont.continuousOn
  have hBw_le : ∀ s ∈ Icc 0 t, ‖Bw s‖ ≤ max Mw 0 := fun s hs ↦ (hMw s hs).trans (le_max_left _ _)
  let C_grid : ℝ := (‖x‖ + t * ‖φ₁ 0‖ + 2 * max Mw 0) * Real.exp (K * t)
  have hMw0 : 0 ≤ max Mw 0 := le_max_right _ _
  have hC_grid : 0 ≤ C_grid := by positivity
  let C_bound : ℝ := C_grid + (t + 1) * (‖φ₁ 0‖ + K * C_grid) + 2 * max Mw 0
  have hY_bound : ∀ (n : ℕ) (s : ℝ), s ∈ Icc 0 t →
      ‖eulerProcessPath (h_n n) φ₁ B w x s‖ ≤ C_bound := by
    intro n s hs
    have hhn : 0 < h_n n := by positivity
    have hhn_le : h_n n ≤ t + 1 := by
      dsimp [h_n]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hk_le : (⌊s / h_n n⌋₊ : ℝ) * h_n n ≤ t :=
      ((le_div_iff₀ hhn).mp (Nat.floor_le (div_nonneg hs.1 hhn.le))).trans hs.2
    have hgrid := eulerGridState_norm_le_of_lipschitz hhn hφ₁ B hBw_le x ⌊s / h_n n⌋₊ hk_le
    have hpow_exp : (1 + h_n n * K) ^ ⌊s / h_n n⌋₊ ≤ Real.exp (K * t) := by
      have h1 : 1 + h_n n * (K : ℝ) ≤ Real.exp (h_n n * K) := by
        linarith [Real.add_one_le_exp (h_n n * (K : ℝ))]
      have h2 : (1 + h_n n * (K : ℝ)) ^ ⌊s / h_n n⌋₊ ≤
          Real.exp (h_n n * K) ^ ⌊s / h_n n⌋₊ :=
        pow_le_pow_left₀ (by positivity) h1 _
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hmul : ((⌊s / h_n n⌋₊ : ℕ) : ℝ) * (h_n n * (K : ℝ)) =
          ((⌊s / h_n n⌋₊ : ℝ) * h_n n) * (K : ℝ) := by ring
      rw [hmul, mul_comm (K : ℝ) t]
      exact mul_le_mul_of_nonneg_right hk_le K.coe_nonneg
    have hgrid_bd : ‖eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊‖ ≤ C_grid :=
      hgrid.trans (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
    have hdt_nn : 0 ≤ s - eulerGridFloor (h_n n) s := sub_nonneg.mpr (eulerGridFloor_le _ hs.1)
    have hdt_le : s - eulerGridFloor (h_n n) s ≤ h_n n := sub_eulerGridFloor_le hhn s
    have hχs : eulerGridFloor (h_n n) s ∈ Icc 0 t :=
      ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩
    have hlip_g : ‖φ₁ (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊)‖ ≤
        ‖φ₁ 0‖ + K * C_grid := by
      have h1 := hφ₁.dist_le_mul (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
      have h2 := norm_sub_norm_le (φ₁ (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊)) (φ₁ 0)
      have h4 := mul_le_mul_of_nonneg_left hgrid_bd K.coe_nonneg
      linarith
    rw [eulerProcessPath_def]
    have htri1 := norm_add_le
      (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊ +
        (s - eulerGridFloor (h_n n) s) • φ₁ (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊))
      (Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h_n n) s)))
    have htri2 := norm_add_le
      (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊)
      ((s - eulerGridFloor (h_n n) s) • φ₁ (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊))
    rw [map_sub] at htri1
    rw [norm_smul, Real.norm_of_nonneg hdt_nn] at htri2
    have h1 : (s - eulerGridFloor (h_n n) s) *
        ‖φ₁ (eulerGridState (h_n n) φ₁ B w x ⌊s / h_n n⌋₊)‖ ≤
        (t + 1) * (‖φ₁ 0‖ + K * C_grid) :=
      mul_le_mul (hdt_le.trans hhn_le) hlip_g (norm_nonneg _) (by positivity)
    have h2 : ‖Bw s - Bw (eulerGridFloor (h_n n) s)‖ ≤ 2 * max Mw 0 := by
      linarith [norm_sub_le (Bw s) (Bw (eulerGridFloor (h_n n) s)), hBw_le s hs,
        hBw_le (eulerGridFloor (h_n n) s) hχs]
    rw [map_sub]
    dsimp [Bw] at h2
    dsimp [C_bound]
    linarith
  let C_err : ℝ := Real.exp (K * t) * K * t + 1
  have hC_err_pos : 0 < C_err := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hBw_cont.continuousOn)
    (ε / (2 * C_err)) (by positivity)
  let M_drift : ℝ := ‖φ₁ 0‖ + K * max C_bound 0 + 1
  have hM_drift_pos : 0 < M_drift := by positivity
  let δ₀ : ℝ := min δ (ε / (2 * C_err * M_drift))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t + 1) / δ₀)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hhn_pos : 0 < h_n n := by positivity
  have hhn_lt : h_n n < δ₀ := by
    rw [show h_n n = (t + 1) / ((n : ℝ) + 1) from rfl, div_lt_iff₀ (by positivity)]
    have h1 : (t + 1) / δ₀ < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    exact ((div_lt_iff₀ hδ₀_pos).mp h1).trans_eq (mul_comm _ _)
  let Y : ℝ → Unit → Euc(d) := eulerProcess (h_n n) φ₁ B (fun r _ ↦ w r) x
  have hY : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ (eulerGridFloor (h_n n)) B
      (fun r _ ↦ w r) Y :=
    isAdditiveNoiseProcess_eulerProcess hhn_pos φ₁ B (fun _ ↦ hw0) (fun _ ↦ hw) x
  have hpert := norm_sub_le_exp_mul_integral_of_isAdditiveNoiseProcess K.coe_nonneg
    hφ₁.norm_sub_le (measurable_eulerGridFloor (h_n n))
    (fun s hs ↦ ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩)
    hX hY ⟨ht, le_rfl⟩ ()
  have hstep_le : ∀ s ∈ Icc 0 t,
      ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖ ≤ ε / C_err := fun s hs ↦ by
    rw [sub_eulerGridFloor_eq_of_isAdditiveNoiseProcess hhn_pos hY hs ()]
    have hdt_nn : 0 ≤ s - eulerGridFloor (h_n n) s := sub_nonneg.mpr (eulerGridFloor_le _ hs.1)
    have hdt_le : s - eulerGridFloor (h_n n) s ≤ h_n n := sub_eulerGridFloor_le hhn_pos s
    have hχs : eulerGridFloor (h_n n) s ∈ Icc 0 t :=
      ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hs.1).trans hs.2⟩
    have hdrift : ‖(s - eulerGridFloor (h_n n) s) • φ₁ (Y (eulerGridFloor (h_n n) s) ())‖ ≤
        ε / (2 * C_err) := by
      rw [norm_smul, Real.norm_of_nonneg hdt_nn]
      have h1 : ‖φ₁ (Y (eulerGridFloor (h_n n) s) ())‖ ≤ M_drift := by
        have ha := hφ₁.norm_sub_le (Y (eulerGridFloor (h_n n) s) ()) 0
        have hb := norm_sub_norm_le (φ₁ (Y (eulerGridFloor (h_n n) s) ())) (φ₁ 0)
        simp only [sub_zero] at ha
        have hc : ‖Y (eulerGridFloor (h_n n) s) ()‖ ≤ max C_bound 0 := by
          simpa only [Y, eulerProcess_apply] using
            (hY_bound n (eulerGridFloor (h_n n) s) hχs).trans (le_max_left C_bound 0)
        have hd := mul_le_mul_of_nonneg_left hc K.coe_nonneg
        dsimp only [M_drift]; linarith
      calc (s - eulerGridFloor (h_n n) s) * ‖φ₁ (Y (eulerGridFloor (h_n n) s) ())‖
          ≤ h_n n * M_drift := mul_le_mul hdt_le h1 (norm_nonneg _) hhn_pos.le
        _ ≤ (ε / (2 * C_err * M_drift)) * M_drift :=
            mul_le_mul_of_nonneg_right (hhn_lt.le.trans (min_le_right _ _)) hM_drift_pos.le
        _ = ε / (2 * C_err) := by field_simp [hM_drift_pos.ne']
    have hnoise : ‖Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h_n n) s))‖ ≤
        ε / (2 * C_err) := by
      have hdist : dist s (eulerGridFloor (h_n n) s) < δ := by
        rw [Real.dist_eq, abs_of_nonneg hdt_nn]
        exact hdt_le.trans_lt (hhn_lt.trans_le (min_le_left _ _))
      simpa [Bw, dist_eq_norm, map_sub] using (hδ s hs (eulerGridFloor (h_n n) s) hχs hdist).le
    have htri := norm_add_le
      ((s - eulerGridFloor (h_n n) s) • φ₁ (Y (eulerGridFloor (h_n n) s) ()))
      (Matrix.toEuclideanLin B (w s - w (eulerGridFloor (h_n n) s)))
    have hhalf : ε / (2 * C_err) + ε / (2 * C_err) = ε / C_err := by field_simp; ring
    linarith
  have hint_le : ∫ s in (0 : ℝ)..t, ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖ ≤
      t * (ε / C_err) := by
    have hcontY : ContinuousOn (fun s ↦ Y s ()) (Icc 0 t) := hY.continuousOn_path ()
    have h2 : IntervalIntegrable (fun s ↦ Y (eulerGridFloor (h_n n) s) ()) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hpi : Measurable ((Icc 0 t).piecewise (fun s ↦ Y s ()) 0) :=
        hcontY.measurable_piecewise continuousOn_const measurableSet_Icc
      obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontY
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((hpi.comp (measurable_eulerGridFloor (h_n n))).aestronglyMeasurable.congr <|
          (ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
            Set.piecewise_eq_of_mem _ _ _
              ⟨eulerGridFloor_nonneg _ _, (eulerGridFloor_le _ hq.1.le).trans hq.2⟩)
        |My| ((ae_restrict_mem measurableSet_Ioc).mono fun q hq ↦
          (hMy _ ⟨eulerGridFloor_nonneg _ _,
            (eulerGridFloor_le _ hq.1.le).trans hq.2⟩).trans (le_abs_self _))
    calc ∫ s in (0 : ℝ)..t, ‖Y s () - Y (eulerGridFloor (h_n n) s) ()‖
        ≤ ∫ _s in (0 : ℝ)..t, (ε / C_err) :=
          intervalIntegral.integral_mono_on ht
            ((hcontY.intervalIntegrable_of_Icc ht).sub h2).norm intervalIntegrable_const hstep_le
      _ = t * (ε / C_err) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [dist_comm, dist_eq_norm, ← eulerProcess_apply (h_n n) φ₁ B (fun r (_ : Unit) ↦ w r) x t ()]
  have hbound_tot : ‖X t () - Y t ()‖ ≤ (Real.exp (K * t) * K * t) * (ε / C_err) := by
    have h1 := mul_le_mul_of_nonneg_left hint_le
      (mul_nonneg (Real.exp_pos (K * t)).le K.coe_nonneg)
    linarith
  have hfrac : (Real.exp (K * t) * K * t) / C_err < 1 := by
    rw [div_lt_one hC_err_pos]; dsimp only [C_err]; linarith
  change ‖X t () - Y t ()‖ < ε
  calc ‖X t () - Y t ()‖ ≤ (Real.exp (K * t) * K * t) * (ε / C_err) := hbound_tot
    _ = ((Real.exp (K * t) * K * t) / C_err) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
    _ = ε := one_mul ε

private lemma measurable_eulerProcessPath_uncurry {d : ℕ} (h : ℝ)
    {φ₁ : Euc(d) → Euc(d)} (hφ₁ : Measurable φ₁) (B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Measurable (fun p : Euc(d) × (ℝ → Euc(d)) ↦ eulerProcessPath h φ₁ B p.2 p.1 t) := by
  have hgrid : ∀ k : ℕ, Measurable (fun p : Euc(d) × (ℝ → Euc(d)) ↦
      eulerGridState h φ₁ B p.2 p.1 k) := by
    intro k
    induction k with
    | zero =>
      simp only [eulerGridState_zero]
      exact measurable_fst
    | succ k ih =>
      simp only [eulerGridState_succ]
      exact (ih.add ((hφ₁.comp ih).const_smul h)).add
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
          (((measurable_pi_apply (((k : ℝ) + 1) * h)).comp measurable_snd).sub
            ((measurable_pi_apply ((k : ℝ) * h)).comp measurable_snd)))
  have hk := hgrid ⌊t / h⌋₊
  simp only [eulerProcessPath_def]
  exact (hk.add ((hφ₁.comp hk).const_smul (t - eulerGridFloor h t))).add
    ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.measurable.comp
      (((measurable_pi_apply t).comp measurable_snd).sub
        ((measurable_pi_apply (eulerGridFloor h t)).comp measurable_snd)))

private lemma aemeasurable_pathwiseFlow_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {Y₀ : Ω → Euc(d)} (hY₀ : AEMeasurable Y₀ P)
    {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (fun w ↦
      pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s w)) (Y₀ w) t) P := by
  let G : ℕ → Euc(d) × (ℝ → Euc(d)) → Euc(d) := fun n p ↦
    eulerProcessPath ((t + 1) / ((n : ℝ) + 1)) φ₁ B p.2 p.1 t
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    measurable_eulerProcessPath_uncurry ((t + 1) / ((n : ℝ) + 1)) hφ₁.continuous.measurable B t
  have hW_meas : Measurable (fun w (s : ℝ) ↦ W s w) := measurable_pi_iff.mpr hW.measurable_eval
  exact aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (hG_meas n).comp_aemeasurable (hY₀.prodMk hW_meas.aemeasurable))
    (.of_forall fun w ↦ tendsto_eulerProcessPath_of_continuous hφ₁ B
      (hW.init_zero w) (hW.continuous_path w) (Y₀ w) ht)

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integral_pathwiseFlow_comp_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    (B : Matrix (Fin d) (Fin d) ℝ) {Y₀ : Ω → Euc(d)} {ν : Measure (Euc(d))}
    [IsProbabilityMeasure ν] (hY₀ : HasLaw Y₀ ν P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P)
    {φ₀ : Euc(d) → ℝ} (hφ₀_cont : Continuous φ₀) {M₀ : ℝ} (hφ₀_bd : ∀ z, |φ₀ z| ≤ M₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ w, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s w)) (Y₀ w) t) ∂P =
      ∫ x, (∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t) ∂P)
        ∂ν := by
  have _ := hW.isProbabilityMeasure
  let G : ℕ → Euc(d) × (ℝ → Euc(d)) → Euc(d) := fun n p ↦
    eulerProcessPath ((t + 1) / ((n : ℝ) + 1)) φ₁ B p.2 p.1 t
  have hG_meas : ∀ n, Measurable (G n) := fun n ↦
    measurable_eulerProcessPath_uncurry ((t + 1) / ((n : ℝ) + 1)) hφ₁.continuous.measurable B t
  let W_proc : Ω → (ℝ → Euc(d)) := fun w s ↦ W s w
  have hW_meas : Measurable W_proc := measurable_pi_iff.mpr hW.measurable_eval
  have hlim_lhs : Tendsto (fun n ↦ ∫ w, φ₀ (G n (Y₀ w, W_proc w)) ∂P) atTop
      (𝓝 (∫ w, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s w)) (Y₀ w) t) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun n ↦ ((hφ₀_cont.measurable.comp (hG_meas n)).comp_aemeasurable
        (hY₀.aemeasurable.prodMk hW_meas.aemeasurable)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact (hφ₀_bd _).trans (le_max_left _ _)
    · exact hφ₀_cont.continuousAt.tendsto.comp
        (tendsto_eulerProcessPath_of_continuous hφ₁ B (hW.init_zero w) (hW.continuous_path w)
          (Y₀ w) ht)
  let μ_W : Measure (ℝ → Euc(d)) := P.map W_proc
  have _ : IsProbabilityMeasure μ_W := isProbabilityMeasure_map_of_aemeasurable hW_meas.aemeasurable
  have hprod_eq : P.map (fun w ↦ (Y₀ w, W_proc w)) = ν.prod μ_W := by
    rw [← hY₀.map_eq]
    exact hindep.map_prod_eq_prod_map_map hY₀.aemeasurable hW_meas.aemeasurable
  have hstep_eq : ∀ n, ∫ w, φ₀ (G n (Y₀ w, W_proc w)) ∂P =
      ∫ x, (∫ a, φ₀ (G n (x, W_proc a)) ∂P) ∂ν := fun n ↦ by
    have hcomp_meas : Measurable (fun p : Euc(d) × (ℝ → Euc(d)) ↦ φ₀ (G n p)) :=
      hφ₀_cont.measurable.comp (hG_meas n)
    have hint_prod : Integrable (fun p : Euc(d) × (ℝ → Euc(d)) ↦ φ₀ (G n p)) (ν.prod μ_W) :=
      Integrable.of_bound hcomp_meas.aestronglyMeasurable (max M₀ 0)
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
    rw [← integral_map (hY₀.aemeasurable.prodMk hW_meas.aemeasurable)
      hcomp_meas.aestronglyMeasurable, hprod_eq, integral_prod _ hint_prod]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact integral_map hW_meas.aemeasurable
      (hcomp_meas.comp measurable_prodMk_left).aestronglyMeasurable
  have hlim_inner : ∀ x : Euc(d), Tendsto (fun n ↦ ∫ a, φ₀ (G n (x, W_proc a)) ∂P) atTop
      (𝓝 (∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t) ∂P)) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun n ↦ ((hφ₀_cont.measurable.comp ((hG_meas n).comp
        measurable_prodMk_left)).comp_aemeasurable hW_meas.aemeasurable).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun a ↦ ?_) (.of_forall fun a ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact (hφ₀_bd _).trans (le_max_left _ _)
    · exact hφ₀_cont.continuousAt.tendsto.comp
        (tendsto_eulerProcessPath_of_continuous hφ₁ B (hW.init_zero a) (hW.continuous_path a)
          x ht)
  have hlim_rhs : Tendsto (fun n ↦ ∫ x, (∫ a, φ₀ (G n (x, W_proc a)) ∂P) ∂ν) atTop
      (𝓝 (∫ x, (∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x t) ∂P)
        ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall hlim_inner)
    · have hcomp_meas : Measurable (fun p : Euc(d) × (ℝ → Euc(d)) ↦ φ₀ (G n p)) :=
        hφ₀_cont.measurable.comp (hG_meas n)
      have hint_prod : Integrable (fun p : Euc(d) × (ℝ → Euc(d)) ↦ φ₀ (G n p)) (ν.prod μ_W) :=
        Integrable.of_bound hcomp_meas.aestronglyMeasurable (max M₀ 0)
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
      refine hint_prod.integral_prod_left.aestronglyMeasurable.congr (.of_forall fun x ↦ ?_)
      exact integral_map hW_meas.aemeasurable
        (hcomp_meas.comp measurable_prodMk_left).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc ‖∫ a, φ₀ (G n (x, W_proc a)) ∂P‖
          ≤ ∫ _a, max M₀ 0 ∂P := norm_integral_le_of_norm_le (integrable_const _)
              (.of_forall fun _ ↦ by
                rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
        _ = max M₀ 0 := by simp
  simp_rw [hstep_eq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma contDiff_and_bounds_cos_inner {d : ℕ} (ξ : Euc(d)) :
    ContDiff ℝ 2 (fun x : Euc(d) ↦ Real.cos ⟪x, ξ⟫_ℝ) ∧
      (∀ x, |Real.cos ⟪x, ξ⟫_ℝ| ≤ 1) ∧
      (∀ x, ‖fderiv ℝ (fun z : Euc(d) ↦ Real.cos ⟪z, ξ⟫_ℝ) x‖ ≤ ‖ξ‖) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (fun z : Euc(d) ↦ Real.cos ⟪z, ξ⟫_ℝ) x‖ ≤ ‖ξ‖ ^ 2) := by
  let Lξ : Euc(d) →L[ℝ] ℝ := innerSL ℝ ξ
  have hLξ_eq : (fun x : Euc(d) ↦ Real.cos ⟪x, ξ⟫_ℝ) = fun x ↦ Real.cos (Lξ x) := by
    ext x; simp [Lξ, real_inner_comm]
  rw [hLξ_eq]
  have hc2 : ContDiff ℝ 2 (fun x : Euc(d) ↦ Real.cos (Lξ x)) :=
    (Real.contDiff_cos (n := 2)).comp (Lξ.contDiff (n := 2))
  have hLξ_norm : ‖Lξ‖ ≤ ‖ξ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun x ↦ by
      simpa [Lξ] using abs_real_inner_le_norm ξ x
  have hf1_eq : fderiv ℝ (fun x : Euc(d) ↦ Real.cos (Lξ x)) =
      fun x ↦ (-Real.sin (Lξ x)) • Lξ := by
    ext x u
    have hd : HasFDerivAt (fun z : Euc(d) ↦ Real.cos (Lξ z)) ((-Real.sin (Lξ x)) • Lξ) x :=
      (Real.hasDerivAt_cos (Lξ x)).comp_hasFDerivAt x Lξ.hasFDerivAt
    rw [hd.fderiv]
  have hf2_eq : fderiv ℝ (fderiv ℝ (fun x : Euc(d) ↦ Real.cos (Lξ x))) =
      fun x ↦ ((-Real.cos (Lξ x)) • Lξ).smulRight Lξ := by
    rw [hf1_eq]
    ext x u v
    have hd1 : HasFDerivAt (fun z : Euc(d) ↦ -Real.sin (Lξ z)) ((-Real.cos (Lξ x)) • Lξ) x := by
      have h := (Real.hasDerivAt_sin (Lξ x)).neg.comp_hasFDerivAt x Lξ.hasFDerivAt
      simpa [Function.comp_def] using h
    have hd2 : HasFDerivAt (fun z : Euc(d) ↦ (-Real.sin (Lξ z)) • Lξ)
        (((-Real.cos (Lξ x)) • Lξ).smulRight Lξ) x :=
      hd1.smul_const Lξ
    rw [hd2.fderiv]
  refine ⟨hc2, fun x ↦ Real.abs_cos_le_one _, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hf1_eq, norm_smul, Real.norm_eq_abs, abs_neg]
    exact (mul_le_mul (Real.abs_sin_le_one _) hLξ_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hf2_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖ξ‖) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg ‖ξ‖) (norm_nonneg u))
      fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_neg]
    have h1 : |Real.cos (Lξ x)| ≤ 1 := Real.abs_cos_le_one _
    have h2 : |Lξ u| ≤ ‖ξ‖ * ‖u‖ := (Lξ.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hLξ_norm (norm_nonneg u))
    have h3 : |Lξ v| ≤ ‖ξ‖ * ‖v‖ := (Lξ.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hLξ_norm (norm_nonneg v))
    calc |Real.cos (Lξ x)| * |Lξ u| * |Lξ v|
        ≤ 1 * (‖ξ‖ * ‖u‖) * (‖ξ‖ * ‖v‖) := by gcongr
      _ = ‖ξ‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma contDiff_and_bounds_sin_inner {d : ℕ} (ξ : Euc(d)) :
    ContDiff ℝ 2 (fun x : Euc(d) ↦ Real.sin ⟪x, ξ⟫_ℝ) ∧
      (∀ x, |Real.sin ⟪x, ξ⟫_ℝ| ≤ 1) ∧
      (∀ x, ‖fderiv ℝ (fun z : Euc(d) ↦ Real.sin ⟪z, ξ⟫_ℝ) x‖ ≤ ‖ξ‖) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 (fun z : Euc(d) ↦ Real.sin ⟪z, ξ⟫_ℝ) x‖ ≤ ‖ξ‖ ^ 2) := by
  let Lξ : Euc(d) →L[ℝ] ℝ := innerSL ℝ ξ
  have hLξ_eq : (fun x : Euc(d) ↦ Real.sin ⟪x, ξ⟫_ℝ) = fun x ↦ Real.sin (Lξ x) := by
    ext x; simp [Lξ, real_inner_comm]
  rw [hLξ_eq]
  have hc2 : ContDiff ℝ 2 (fun x : Euc(d) ↦ Real.sin (Lξ x)) :=
    (Real.contDiff_sin (n := 2)).comp (Lξ.contDiff (n := 2))
  have hLξ_norm : ‖Lξ‖ ≤ ‖ξ‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun x ↦ by
      simpa [Lξ] using abs_real_inner_le_norm ξ x
  have hf1_eq : fderiv ℝ (fun x : Euc(d) ↦ Real.sin (Lξ x)) =
      fun x ↦ (Real.cos (Lξ x)) • Lξ := by
    ext x u
    have hd : HasFDerivAt (fun z : Euc(d) ↦ Real.sin (Lξ z)) ((Real.cos (Lξ x)) • Lξ) x :=
      (Real.hasDerivAt_sin (Lξ x)).comp_hasFDerivAt x Lξ.hasFDerivAt
    rw [hd.fderiv]
  have hf2_eq : fderiv ℝ (fderiv ℝ (fun x : Euc(d) ↦ Real.sin (Lξ x))) =
      fun x ↦ ((-Real.sin (Lξ x)) • Lξ).smulRight Lξ := by
    rw [hf1_eq]
    ext x u v
    have hd1 : HasFDerivAt (fun z : Euc(d) ↦ Real.cos (Lξ z)) ((-Real.sin (Lξ x)) • Lξ) x := by
      have h := (Real.hasDerivAt_cos (Lξ x)).comp_hasFDerivAt x Lξ.hasFDerivAt
      simpa [Function.comp_def] using h
    have hd2 : HasFDerivAt (fun z : Euc(d) ↦ (Real.cos (Lξ z)) • Lξ)
        (((-Real.sin (Lξ x)) • Lξ).smulRight Lξ) x :=
      hd1.smul_const Lξ
    rw [hd2.fderiv]
  refine ⟨hc2, fun x ↦ Real.abs_sin_le_one _, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hf1_eq, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_cos_le_one _) hLξ_norm (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hf2_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖ξ‖) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg ‖ξ‖) (norm_nonneg u))
      fun v ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_neg]
    have h1 : |Real.sin (Lξ x)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Lξ u| ≤ ‖ξ‖ * ‖u‖ := (Lξ.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hLξ_norm (norm_nonneg u))
    have h3 : |Lξ v| ≤ ‖ξ‖ * ‖v‖ := (Lξ.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hLξ_norm (norm_nonneg v))
    calc |Real.sin (Lξ x)| * |Lξ u| * |Lξ v|
        ≤ 1 * (‖ξ‖ * ‖u‖) * (‖ξ‖ * ‖v‖) := by gcongr
      _ = ‖ξ‖ ^ 2 * ‖u‖ * ‖v‖ := by ring

private lemma integral_semigroup_gibbsMeasure_eq_of_contDiff {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0} {M₃ : ℝ}
    (hμ : 0 < μ) (hU_c3 : ContDiff ℝ 3 U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    (hU_d3 : ∀ x : Euc(d), ‖iteratedFDeriv ℝ 3 U x‖ ≤ M₃)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {K₀ K₁ K₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ K₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ K₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (∫ a, φ₀ (pathwiseFlow (fun z ↦ -gradient U z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) x t) ∂P)
      ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) =
    ∫ x, φ₀ x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  have _ := hW.isProbabilityMeasure
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let φ₁ : Euc(d) → Euc(d) := fun z ↦ -gradient U z
  have hφ₁_lip : LipschitzWith L φ₁ := hU_lip.neg
  have hφ₁_c2 : ContDiff ℝ 2 φ₁ := by
    change ContDiff ℝ 2 (fun z ↦ -((InnerProductSpace.toDual ℝ (Euc(d))).symm (fderiv ℝ U z)))
    exact (((InnerProductSpace.toDual ℝ (Euc(d))).symm.contDiff).comp
      (hU_c3.fderiv_right (m := 2) (by norm_num))).neg
  let S : (Euc(d) →L[ℝ] ℝ) →L[ℝ] Euc(d) :=
    (InnerProductSpace.toDual ℝ (Euc(d))).symm.toContinuousLinearMap
  let comp_S : ((Euc(d)) →L[ℝ] (Euc(d) →L[ℝ] ℝ)) →L[ℝ] (Euc(d) →L[ℝ] Euc(d)) :=
    ContinuousLinearMap.compL ℝ (Euc(d)) (Euc(d) →L[ℝ] ℝ) (Euc(d)) S
  let L₂ : ℝ := ‖comp_S‖ * max M₃ 0
  have hL₂ : 0 ≤ L₂ := by positivity
  have hφ₁_d2 : ∀ y : Euc(d), ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ L₂ := fun y ↦ by
    have hneg_norm : ‖iteratedFDeriv ℝ 2 φ₁ y‖ = ‖iteratedFDeriv ℝ 2 (gradient U) y‖ := by
      change ‖iteratedFDeriv ℝ 2 (-gradient U) y‖ = _
      rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
    rw [hneg_norm]
    have hgrad_eq : gradient U = fun z ↦ S (fderiv ℝ U z) := rfl
    have hfd1_eq : fderiv ℝ (fun z ↦ S (fderiv ℝ U z)) =
        fun z ↦ comp_S (fderiv ℝ (fderiv ℝ U) z) := by
      ext z u v
      have h1 : fderiv ℝ (fun z ↦ S (fderiv ℝ U z)) z = S.comp (fderiv ℝ (fderiv ℝ U) z) :=
        (S.hasFDerivAt.comp z
          (((hU_c3.fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero) z).hasFDerivAt).fderiv
      rw [h1]
      rfl
    have hfd2_eq : fderiv ℝ (fderiv ℝ (fun z ↦ S (fderiv ℝ U z))) y =
        comp_S.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) y) := by
      rw [hfd1_eq]
      exact (comp_S.hasFDerivAt.comp y
        (((hU_c3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiable one_ne_zero y).hasFDerivAt).fderiv
    rw [hgrad_eq, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2_eq]
    calc ‖comp_S.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ U)) y)‖
        ≤ ‖comp_S‖ * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ U)) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖comp_S‖ * ‖iteratedFDeriv ℝ 3 U y‖ := by
          congr 1
          rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      _ ≤ ‖comp_S‖ * max M₃ 0 :=
          mul_le_mul_of_nonneg_left ((hU_d3 y).trans (le_max_left _ _)) (norm_nonneg _)
      _ = L₂ := rfl
  let v : ℝ → Euc(d) → ℝ := fun s y ↦
    ∫ a, φ₀ (pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) y s) ∂P
  let F : ℝ → ℝ := fun s ↦
    ∫ x, v s x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U)
  have hv_bd : ∀ s y, |v s y| ≤ max K₀ 0 := fun s y ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖v s y‖
        ≤ ∫ _a, max K₀ 0 ∂P := norm_integral_le_of_norm_le (integrable_const _)
            (.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
      _ = max K₀ 0 := by simp
  have hv_cont_on : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) :=
    hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hφ₁_lip (diffSqrt 1)
  have hv_cont_slice : ∀ s ≥ 0, Continuous (v s) := fun s hs ↦
    continuousOn_univ.mp
      (hv_cont_on.comp (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨hs, mem_univ x⟩)
  have hF_cont : ContinuousOn F (Ici 0) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ max K₀ 0)
      (fun s hs ↦ (hv_cont_slice s hs).aestronglyMeasurable)
      (fun s _ ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hv_bd s x)
      (integrable_const _) ?_
    exact .of_forall fun x ↦ hv_cont_on.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, mem_univ x⟩
  have hF_deriv : ∀ s > 0, HasDerivAt F 0 s := by
    intro s hs
    let F' : ℝ → Euc(d) → ℝ := fun r x ↦
      kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ) φ₁ r x (v r x) (∇ (v r) x)
        (TauCeti.PDE.spatialHessianMatrix v r x)
    have hreg_s := hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd
      hK₁ hK₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt 1) hs.le
    have hF'_meas : AEStronglyMeasurable (F' s)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
      have h1 : Continuous (fun x ↦ fderiv ℝ (v s) x (φ₁ x)) :=
        isBoundedBilinearMap_apply.continuous.comp
          (((hreg_s.2.1.of_le one_le_two).continuous_fderiv one_ne_zero).prodMk hφ₁_lip.continuous)
      have h2 : Continuous (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) i j *
            fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) :=
        continuousOn_univ.mp
          (continuousOn_finsetSum Finset.univ fun i _ ↦
            continuousOn_finsetSum Finset.univ fun j _ ↦
              (continuous_const.mul
                ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
                  ((ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ)
                    (EuclideanSpace.single i 1)).continuous.comp
                    ((hreg_s.2.1.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
                      one_ne_zero)))).continuousOn)
      have heq : F' s = fun x ↦ fderiv ℝ (v s) x (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) i j *
            fderiv ℝ (fderiv ℝ (v s)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) :=
        funext fun x ↦ by
          simp only [F', kolmogorovOperator_apply, inner_gradient_left,
            TauCeti.PDE.spatialHessianMatrix_apply]
      rw [heq]
      exact (h1.add h2).aestronglyMeasurable
    let C₁ : ℝ := K₁ * Real.exp (L * (2 * s))
    let C₂ : ℝ := K₂ * Real.exp (2 * L * (2 * s)) + K₁ * (L₂ * (2 * s) * Real.exp (3 * L * (2 * s)))
    let C_bound : ℝ := C₁ * (‖φ₁ 0‖ + 1) + C₁ * L + (d : ℝ) * (d : ℝ) * C₂
    have hC₁ : 0 ≤ C₁ := by positivity
    have hC₂ : 0 ≤ C₂ := by positivity
    have hC_bound : 0 ≤ C_bound := by positivity
    let bound : Euc(d) → ℝ := fun x ↦ C_bound * (1 + ‖x‖)
    have hbound_int :
        Integrable bound (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
      have heq : bound = fun x ↦ C_bound * (‖x‖ ^ 0) + C_bound * (‖x‖ ^ 1) := by
        ext x; simp [bound]; ring
      rw [heq]
      exact ((integrable_norm_pow_gibbsMeasure hμ hU_sc 0).const_mul _).add
        ((integrable_norm_pow_gibbsMeasure hμ hU_sc 1).const_mul _)
    have hF_meas_nhds : ∀ᶠ r in 𝓝 s,
        AEStronglyMeasurable (v r)
          (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact (hv_cont_slice r hr.le).aestronglyMeasurable
    have hF_int_s :
        Integrable (v s) (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      Integrable.of_bound (hv_cont_slice s hs.le).aestronglyMeasurable
        (max K₀ 0) (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hv_bd s x)
    have h_dom : ∀ᵐ x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U),
        ∀ r ∈ Metric.ball s (s / 2), ‖F' r x‖ ≤ bound x := by
      refine .of_forall fun x r hr ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr
      have hr_pos : 0 < r := by linarith
      have hr_le : r ≤ 2 * s := by linarith
      have hreg_r := hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd
        hK₁ hK₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt 1) hr_pos.le
      have hv_d1 : ‖fderiv ℝ (v r) x‖ ≤ C₁ := by
        have h1 : ‖fderiv ℝ (v r) x‖ ≤ K₁ * Real.exp (L * r) := by
          simpa [v, gradient] using hW.norm_gradient_integral_pathwiseFlow_le
            (hφ₀_c2.of_le one_le_two) hφ₀_bd hK₁ hφ₀_d1 hφ₁_lip (hφ₁_c2.of_le one_le_two)
            (diffSqrt 1) hr_pos.le x
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_le L.coe_nonneg)) hK₁)
      have hv_d2 : ‖fderiv ℝ (fderiv ℝ (v r)) x‖ ≤ C₂ := by
        have h1 := hreg_r.2.2 x
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h1
        refine h1.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [L.coe_nonneg])) hK₂
        · refine mul_le_mul_of_nonneg_left ?_ hK₁
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr_le hL₂)
            (Real.exp_le_exp.mpr (by nlinarith [L.coe_nonneg]))
            (Real.exp_pos _).le (by positivity)
      have hφ₁_le : ‖φ₁ x‖ ≤ ‖φ₁ 0‖ + 1 + L * ‖x‖ := by
        have h1 := hφ₁_lip.dist_le_mul x 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
        linarith [norm_sub_norm_le (φ₁ x) (φ₁ 0)]
      have hterm1 : |fderiv ℝ (v r) x (φ₁ x)| ≤ C₁ * (‖φ₁ 0‖ + 1) + C₁ * L * ‖x‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (v r) x (φ₁ x)‖
            ≤ ‖fderiv ℝ (v r) x‖ * ‖φ₁ x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₁ * (‖φ₁ 0‖ + 1 + L * ‖x‖) :=
              mul_le_mul hv_d1 hφ₁_le (norm_nonneg _) hC₁
          _ = C₁ * (‖φ₁ 0‖ + 1) + C₁ * L * ‖x‖ := by ring
      have hterm2 : |∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)| ≤ (d : ℝ) * (d : ℝ) * C₂ := by
        calc |∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
              fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)|
            ≤ ∑ i : Fin d, |∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
                fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i j *
                fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1)| :=
                Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C₂ := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                have h1ij : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
                  rw [Matrix.one_apply]
                  split_ifs <;> norm_num
                have h2ij : |fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
                    (EuclideanSpace.single j 1)| ≤ C₂ := by
                  rw [← Real.norm_eq_abs]
                  calc ‖fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
                        (EuclideanSpace.single j 1)‖
                      ≤ ‖fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)‖ *
                          ‖(EuclideanSpace.single j (1 : ℝ) : Euc(d))‖ :=
                          ContinuousLinearMap.le_opNorm _ _
                    _ ≤ (‖fderiv ℝ (fderiv ℝ (v r)) x‖ *
                          ‖(EuclideanSpace.single i (1 : ℝ) : Euc(d))‖) *
                          ‖(EuclideanSpace.single j (1 : ℝ) : Euc(d))‖ :=
                          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
                            (norm_nonneg _)
                    _ ≤ C₂ * 1 * 1 := by
                          rw [norm_single_fin i, norm_single_fin j]
                          gcongr
                    _ = C₂ := by ring
                rw [abs_mul]
                exact (mul_le_mul h1ij h2ij (abs_nonneg _) zero_le_one).trans_eq (one_mul C₂)
          _ = (d : ℝ) * (d : ℝ) * C₂ := by simp; ring
      have hF'eq : F' r x = fderiv ℝ (v r) x (φ₁ x) + ∑ i : Fin d, ∑ j : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) i j *
            fderiv ℝ (fderiv ℝ (v r)) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) := by
        simp only [F', kolmogorovOperator_apply, inner_gradient_left,
          TauCeti.PDE.spatialHessianMatrix_apply]
      rw [Real.norm_eq_abs, hF'eq]
      have htri := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      have hnorm0 : 0 ≤ ‖x‖ := norm_nonneg x
      have hC1_0 : 0 ≤ C₁ * (‖φ₁ 0‖ + 1) := by positivity
      have hCL : 0 ≤ C₁ * L := mul_nonneg hC₁ L.coe_nonneg
      have hddC2 : 0 ≤ (d : ℝ) * (d : ℝ) * C₂ := by positivity
      dsimp [bound, C_bound]
      nlinarith
    have h_diff : ∀ᵐ x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U),
        ∀ r ∈ Metric.ball s (s / 2), HasDerivAt (fun q ↦ v q x) (F' r x) r := by
      refine .of_forall fun x r hr ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr
      have hr_pos : 0 < r := by linarith
      exact hW.hasDerivAt_integral_pathwiseFlow Matrix.PosSemidef.one hφ₀_c2 hφ₀_bd hK₁ hK₂
        hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 hr_pos x
    obtain ⟨_, hderiv_s⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s (half_pos hs)) hF_meas_nhds hF_int_s hF'_meas h_dom hbound_int
      h_diff
    have hint_zero :
        ∫ x, F' s x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) = 0 := by
      have hv_s_d1 : ∀ y, ‖fderiv ℝ (v s) y‖ ≤ K₁ * Real.exp (L * s) := fun y ↦ by
        simpa [v, gradient] using hW.norm_gradient_integral_pathwiseFlow_le
          (hφ₀_c2.of_le one_le_two) hφ₀_bd hK₁ hφ₀_d1 hφ₁_lip (hφ₁_c2.of_le one_le_two)
          (diffSqrt 1) hs.le y
      have hv_s_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (v s)) y‖ ≤
          K₂ * Real.exp (2 * L * s) + K₁ * (L₂ * s * Real.exp (3 * L * s)) := fun y ↦ by
        have h1 := hreg_s.2.2 y
        rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h1
      have heq_kop : ∀ x, F' s x = kolmogorovOperator (1 : Matrix (Fin d) (Fin d) ℝ)
          (fun z ↦ -gradient U z) 0 x (v s x) (∇ (v s) x)
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ v s) 0 x) := fun x ↦ by
        simp only [F', kolmogorovOperator_apply, TauCeti.PDE.spatialHessianMatrix_apply, φ₁]
      simp_rw [heq_kop]
      exact integral_kolmogorovOperator_gibbsMeasure_eq_zero hμ
        (hU_c3.differentiable (by norm_num)) hU_sc hU_lip hreg_s.2.1 hv_s_d1 hv_s_d2 0
    rwa [hint_zero] at hderiv_s
  have hF_eq : F t = F 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · have hconst : ∀ s ∈ Ioo 0 t, F s = F t := fun s hs ↦ by
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) hs.2
          (hF_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1.le)))
          (fun r hr ↦ hF_deriv r (hs.1.trans hr.1))
        have hsub0 : (F t - F s) / (t - s) = 0 := hc.symm
        rw [div_eq_zero_iff] at hsub0
        rcases hsub0 with h0 | h0
        · exact (sub_eq_zero.mp h0).symm
        · exact absurd (sub_eq_zero.mp h0).symm hs.2.ne
      have h_ev : (fun _ : ℝ ↦ F t) =ᶠ[𝓝[>] (0 : ℝ)] F := by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with s hs
        exact (hconst s hs).symm
      have htend0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
        (hF_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have htendt : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F t)) :=
        tendsto_const_nhds.congr' h_ev
      exact (tendsto_nhds_unique htend0 htendt).symm
  have hF0 :
      F 0 = ∫ x, φ₀ x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    dsimp [F, v]
    simp only [pathwiseFlow_zero, integral_const, probReal_univ, one_smul]
  exact hF_eq.trans hF0

/-- **Smooth Gibbs invariance for overdamped Langevin diffusions**: if `U` is `ContDiff ℝ 3` with
`StrongConvexOn univ μ U` (`0 < μ`), `LipschitzWith L (gradient U)`, and uniformly bounded third
derivative, then `MeasureTheory.gibbsMeasure volume 1 U` is invariant under the pathwise Langevin
flow driven by `diffSqrt 1` (`√2 • W`). -/
theorem hasLaw_langevinFlow_diffSqrt_gibbsMeasure_of_contDiff {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0} {M₃ : ℝ}
    (hμ : 0 < μ) (hU_c3 : ContDiff ℝ 3 U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    (hU_d3 : ∀ x : Euc(d), ‖iteratedFDeriv ℝ 3 U x‖ ≤ M₃)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun w ↦ pathwiseFlow (fun x ↦ -gradient U x)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P := by
  have _ := hW.isProbabilityMeasure
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let Z : Ω → Euc(d) := fun w ↦ pathwiseFlow (fun x ↦ -gradient U x)
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t
  have hZ_meas : AEMeasurable Z P :=
    aemeasurable_pathwiseFlow_comp hW hU_lip.neg (diffSqrt 1) hY₀.aemeasurable ht
  refine ⟨hZ_meas, ?_⟩
  have _ : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_aemeasurable hZ_meas
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hcf_map : charFun (P.map Z) ξ =
      ((∫ w, Real.cos ⟪Z w, ξ⟫_ℝ ∂P : ℝ) : ℂ) +
        ((∫ w, Real.sin ⟪Z w, ξ⟫_ℝ ∂P : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply, integral_map hZ_meas (by fun_prop)]
    have hexp_eq : (fun w ↦ Complex.exp ((⟪Z w, ξ⟫_ℝ : ℂ) * Complex.I)) =
        fun w ↦ Complex.ofRealCLM (Real.cos ⟪Z w, ξ⟫_ℝ) +
          Complex.ofRealCLM (Real.sin ⟪Z w, ξ⟫_ℝ) * Complex.I := by
      ext w
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rfl
    have hcos_int : Integrable (fun w ↦ Real.cos ⟪Z w, ξ⟫_ℝ) P :=
      Integrable.of_bound ((Real.continuous_cos.comp
        (continuous_id.inner continuous_const)).measurable.comp_aemeasurable
        hZ_meas).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin_int : Integrable (fun w ↦ Real.sin ⟪Z w, ξ⟫_ℝ) P :=
      Integrable.of_bound ((Real.continuous_sin.comp
        (continuous_id.inner continuous_const)).measurable.comp_aemeasurable
        hZ_meas).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [hexp_eq, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).mul_const _),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hcos_int,
      Complex.ofRealCLM.integral_comp_comm hsin_int]
    rfl
  have hcf_gibbs :
      charFun (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ξ =
      ((∫ x, Real.cos ⟪x, ξ⟫_ℝ
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) : ℝ) : ℂ) +
        ((∫ x, Real.sin ⟪x, ξ⟫_ℝ
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) : ℝ) : ℂ) *
          Complex.I := by
    rw [charFun_apply]
    have hexp_eq : (fun x : Euc(d) ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
        fun x ↦ Complex.ofRealCLM (Real.cos ⟪x, ξ⟫_ℝ) +
          Complex.ofRealCLM (Real.sin ⟪x, ξ⟫_ℝ) * Complex.I := by
      ext x
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rfl
    have hcos_int : Integrable (fun x : Euc(d) ↦ Real.cos ⟪x, ξ⟫_ℝ)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      Integrable.of_bound (Real.continuous_cos.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin_int : Integrable (fun x : Euc(d) ↦ Real.sin ⟪x, ξ⟫_ℝ)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      Integrable.of_bound (Real.continuous_sin.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [hexp_eq, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).mul_const _),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hcos_int,
      Complex.ofRealCLM.integral_comp_comm hsin_int]
    rfl
  obtain ⟨hcos_c2, hcos_bd, hcos_d1, hcos_d2⟩ := contDiff_and_bounds_cos_inner ξ
  obtain ⟨hsin_c2, hsin_bd, hsin_d1, hsin_d2⟩ := contDiff_and_bounds_sin_inner ξ
  have hcos_eq : ∫ w, Real.cos ⟪Z w, ξ⟫_ℝ ∂P =
      ∫ x, Real.cos ⟪x, ξ⟫_ℝ ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    change ∫ w, Real.cos ⟪pathwiseFlow (-gradient U)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t, ξ⟫_ℝ ∂P = _
    rw [integral_pathwiseFlow_comp_of_indepFun hW hU_lip.neg (diffSqrt 1) hY₀ hindep
      hcos_c2.continuous hcos_bd ht]
    exact integral_semigroup_gibbsMeasure_eq_of_contDiff hμ hU_c3 hU_sc hU_lip hU_d3
      hW hcos_c2 hcos_bd (norm_nonneg ξ) (sq_nonneg ‖ξ‖) hcos_d1 hcos_d2 ht
  have hsin_eq : ∫ w, Real.sin ⟪Z w, ξ⟫_ℝ ∂P =
      ∫ x, Real.sin ⟪x, ξ⟫_ℝ ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    change ∫ w, Real.sin ⟪pathwiseFlow (-gradient U)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t, ξ⟫_ℝ ∂P = _
    rw [integral_pathwiseFlow_comp_of_indepFun hW hU_lip.neg (diffSqrt 1) hY₀ hindep
      hsin_c2.continuous hsin_bd ht]
    exact integral_semigroup_gibbsMeasure_eq_of_contDiff hμ hU_c3 hU_sc hU_lip hU_d3
      hW hsin_c2 hsin_bd (norm_nonneg ξ) (sq_nonneg ‖ξ‖) hsin_d1 hsin_d2 ht
  rw [hcf_map, hcf_gibbs, hcos_eq, hsin_eq]

end SmoothInvariance

/-! ### Section 2: General Gibbs invariance via mollification -/

section GeneralInvariance

private lemma integral_semigroup_gibbsMeasure_eq {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {K₀ K₁ K₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ K₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ K₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (∫ a, φ₀ (pathwiseFlow (fun z ↦ -gradient U z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) x t) ∂P)
      ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) =
    ∫ x, φ₀ x ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
  have _ := hW.isProbabilityMeasure
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let U_n : ℕ → Euc(d) → ℝ := fun n ↦ mollifyPotential (ε n) U
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨C, hC⟩ := exists_uniform_exp_neg_le_mollifyPotential hμ hU_sc
  have h0_dom := integrable_norm_rpow_mul_exp_neg_two_norm (d := d) le_rfl
  let v : (Euc(d) → ℝ) → Euc(d) → ℝ := fun V x ↦
    ∫ a, φ₀ (pathwiseFlow (fun z ↦ -gradient V z)
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) x t) ∂P
  have hv_bd : ∀ V x, |v V x| ≤ max K₀ 0 := fun V x ↦ by
    rw [← Real.norm_eq_abs]
    calc ‖v V x‖
        ≤ ∫ _a, max K₀ 0 ∂P := norm_integral_le_of_norm_le (integrable_const _)
            (.of_forall fun _ ↦ by
              rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
      _ = max K₀ 0 := by simp
  have hsmooth_eq : ∀ n : ℕ,
      ∫ x : Euc(d), v (U_n n) x * Real.exp (-U_n n x) ∂volume =
        ∫ x : Euc(d), φ₀ x * Real.exp (-U_n n x) ∂volume := by
    intro n
    have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
    have hc3 : ContDiff ℝ 3 (U_n n) := hc_inf.of_le (by simp)
    have hsc := strongConvexOn_mollifyPotential (hε_pos n) hU_sc
    have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
    obtain ⟨_, ⟨M₃, hM₃⟩⟩ :=
      exists_bound_iteratedFDeriv_mollifyPotential (hε_pos n) hU_diff hU_lip
    have heq := integral_semigroup_gibbsMeasure_eq_of_contDiff hμ hc3 hsc hlip hM₃
      hW hφ₀_c2 hφ₀_bd hK₁ hK₂ hφ₀_d1 hφ₀_d2 ht
    have hexp_n := Measure.integrable_exp_neg_of_strongConvexOn hsc hμ
    have hZ_pos : 0 < ∫ x : Euc(d), Real.exp (-U_n n x) ∂volume :=
      MeasureTheory.integral_exp_pos hexp_n
    rw [MeasureTheory.gibbsMeasure_def, integral_tilted, integral_tilted] at heq
    simp_rw [one_mul, smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul,
      mul_comm (Real.exp (-U_n n _))] at heq
    exact mul_left_cancel₀ (inv_ne_zero hZ_pos.ne') heq
  have hv_cont : ∀ {V : Euc(d) → ℝ} {LV : ℝ≥0}, LipschitzWith LV (gradient V) →
      Continuous (v V) := fun {V} {LV} hV_lip ↦
    continuousOn_univ.mp
      ((hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd
        hV_lip.neg (diffSqrt 1)).comp (continuousOn_const.prodMk continuousOn_id)
        fun x _ ↦ ⟨ht, mem_univ x⟩)
  have hv_lim : ∀ x : Euc(d), Tendsto (fun n : ℕ ↦ v (U_n n) x) atTop (𝓝 (v U x)) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max K₀ 0) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ .of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact (hφ₀_bd _).trans (le_max_left _ _))
      (.of_forall fun a ↦ ?_)
    · have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
      exact (hφ₀_c2.continuous.measurable.comp
        (hW.measurable_pathwiseFlow hlip.neg (diffSqrt 1) x ht)).aestronglyMeasurable
    · refine hφ₀_c2.continuous.continuousAt.tendsto.comp ?_
      rw [Metric.tendsto_nhds]
      intro η hη
      have hBw : Continuous (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) :=
        (Matrix.toEuclideanLin (diffSqrt 1)).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)
      let C_flow : ℝ := (L : ℝ) * t * Real.exp (L * t)
      obtain ⟨N, hN⟩ := exists_nat_gt (C_flow / η)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hpert := norm_pathwiseFlow_sub_le (T := t) (δ_φ := (L : ℝ) * ε n) (δ_w := 0)
        (by positivity)
        (lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip).neg
        hU_lip.neg
        (fun z ↦ by
          change ‖-gradient (U_n n) z - -gradient U z‖ ≤ (L : ℝ) * ε n
          rw [neg_sub_neg, norm_sub_rev]
          exact norm_gradient_mollifyPotential_sub_le (hε_pos n) hU_diff hU_lip z)
        hBw hBw (fun _ _ ↦ by simp) x x ⟨ht, le_rfl⟩
      simp only [sub_self, norm_zero, zero_add, add_zero] at hpert
      have hε_bound : C_flow * ε n < η := by
        dsimp [ε]
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have h1 : C_flow / η < (n : ℝ) + 1 :=
          hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
        exact ((div_lt_iff₀ hη).mp h1).trans_eq (mul_comm _ _)
      have hle_tot : ‖pathwiseFlow (fun z ↦ -gradient (U_n n) z)
            (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) x t -
          pathwiseFlow (fun z ↦ -gradient U z)
            (fun r ↦ Matrix.toEuclideanLin (diffSqrt 1) (W r a)) x t‖ ≤ C_flow * ε n :=
        hpert.trans_eq (by dsimp [C_flow]; ring)
      exact hle_tot.trans_lt hε_bound
  let dom : Euc(d) → ℝ := fun x ↦
    max K₀ 0 * Real.exp C * (‖x‖ ^ (0 : ℝ) * Real.exp (-2 * ‖x‖))
  have hdom_int : Integrable dom volume := h0_dom.const_mul (max K₀ 0 * Real.exp C)
  have htend_lhs : Tendsto (fun n : ℕ ↦
      ∫ x : Euc(d), v (U_n n) x * Real.exp (-U_n n x) ∂volume) atTop
      (𝓝 (∫ x : Euc(d), v U x * Real.exp (-U x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence dom (fun n ↦ ?_) hdom_int
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
      have hlip := lipschitzWith_gradient_mollifyPotential (hε_pos n) hU_diff hU_lip
      exact ((hv_cont hlip).mul
        (Real.continuous_exp.comp hc_inf.continuous.neg)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hv_bd (U_n n) x
      have h2 := hC (hε_pos n) (hε_le n) x
      calc |v (U_n n) x| * Real.exp (-U_n n x)
          ≤ max K₀ 0 * (Real.exp C * Real.exp (-2 * ‖x‖)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (le_max_right _ _)
        _ = dom x := by simp [dom]; ring
    · exact (hv_lim x).mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_mollifyPotential hU_diff.continuous x).neg)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ∫ x : Euc(d), φ₀ x * Real.exp (-U_n n x) ∂volume) atTop
      (𝓝 (∫ x : Euc(d), φ₀ x * Real.exp (-U x) ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence dom (fun n ↦ ?_) hdom_int
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have hc_inf := contDiff_mollifyPotential (hε_pos n) hU_diff.continuous
      exact (hφ₀_c2.continuous.mul
        (Real.continuous_exp.comp hc_inf.continuous.neg)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |φ₀ x| ≤ max K₀ 0 := (hφ₀_bd x).trans (le_max_left _ _)
      have h2 := hC (hε_pos n) (hε_le n) x
      calc |φ₀ x| * Real.exp (-U_n n x)
          ≤ max K₀ 0 * (Real.exp C * Real.exp (-2 * ‖x‖)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (le_max_right _ _)
        _ = dom x := by simp [dom]; ring
    · exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_mollifyPotential hU_diff.continuous x).neg)
  simp_rw [hsmooth_eq] at htend_lhs
  have hvol_eq := tendsto_nhds_unique htend_lhs htend_rhs
  rw [MeasureTheory.gibbsMeasure_def, integral_tilted, integral_tilted]
  simp_rw [one_mul, smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul,
    mul_comm (Real.exp (-U _))]
  exact congrArg ((∫ x : Euc(d), Real.exp (-U x) ∂volume)⁻¹ * ·) hvol_eq

/-- **Gibbs invariance for overdamped Langevin diffusions driven by `diffSqrt 1`**: for any
differentiable `U : EuclideanSpace ℝ (Fin d) → ℝ` with `StrongConvexOn univ μ U` (`0 < μ`) and
`LipschitzWith L (gradient U)`, if `Y₀ ~ MeasureTheory.gibbsMeasure volume 1 U` is independent of
the standard Brownian motion `W`, then at every `t ≥ 0`,
`pathwiseFlow (fun x ↦ -gradient U x) (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t`
has law `MeasureTheory.gibbsMeasure volume 1 U`. -/
theorem hasLaw_langevinFlow_diffSqrt_gibbsMeasure {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun w ↦ pathwiseFlow (fun x ↦ -gradient U x)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P := by
  have _ := hW.isProbabilityMeasure
  have _ := isProbabilityMeasure_gibbsMeasure hμ hU_sc
  let Z : Ω → Euc(d) := fun w ↦ pathwiseFlow (fun x ↦ -gradient U x)
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t
  have hZ_meas : AEMeasurable Z P :=
    aemeasurable_pathwiseFlow_comp hW hU_lip.neg (diffSqrt 1) hY₀.aemeasurable ht
  refine ⟨hZ_meas, ?_⟩
  have _ : IsProbabilityMeasure (P.map Z) := isProbabilityMeasure_map_of_aemeasurable hZ_meas
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hcf_map : charFun (P.map Z) ξ =
      ((∫ w, Real.cos ⟪Z w, ξ⟫_ℝ ∂P : ℝ) : ℂ) +
        ((∫ w, Real.sin ⟪Z w, ξ⟫_ℝ ∂P : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply, integral_map hZ_meas (by fun_prop)]
    have hexp_eq : (fun w ↦ Complex.exp ((⟪Z w, ξ⟫_ℝ : ℂ) * Complex.I)) =
        fun w ↦ Complex.ofRealCLM (Real.cos ⟪Z w, ξ⟫_ℝ) +
          Complex.ofRealCLM (Real.sin ⟪Z w, ξ⟫_ℝ) * Complex.I := by
      ext w
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rfl
    have hcos_int : Integrable (fun w ↦ Real.cos ⟪Z w, ξ⟫_ℝ) P :=
      Integrable.of_bound ((Real.continuous_cos.comp
        (continuous_id.inner continuous_const)).measurable.comp_aemeasurable
        hZ_meas).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin_int : Integrable (fun w ↦ Real.sin ⟪Z w, ξ⟫_ℝ) P :=
      Integrable.of_bound ((Real.continuous_sin.comp
        (continuous_id.inner continuous_const)).measurable.comp_aemeasurable
        hZ_meas).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [hexp_eq, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).mul_const _),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hcos_int,
      Complex.ofRealCLM.integral_comp_comm hsin_int]
    rfl
  have hcf_gibbs :
      charFun (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) ξ =
      ((∫ x, Real.cos ⟪x, ξ⟫_ℝ
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) : ℝ) : ℂ) +
        ((∫ x, Real.sin ⟪x, ξ⟫_ℝ
          ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) : ℝ) : ℂ) *
          Complex.I := by
    rw [charFun_apply]
    have hexp_eq : (fun x : Euc(d) ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) =
        fun x ↦ Complex.ofRealCLM (Real.cos ⟪x, ξ⟫_ℝ) +
          Complex.ofRealCLM (Real.sin ⟪x, ξ⟫_ℝ) * Complex.I := by
      ext x
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rfl
    have hcos_int : Integrable (fun x : Euc(d) ↦ Real.cos ⟪x, ξ⟫_ℝ)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      Integrable.of_bound (Real.continuous_cos.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin_int : Integrable (fun x : Euc(d) ↦ Real.sin ⟪x, ξ⟫_ℝ)
        (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) :=
      Integrable.of_bound (Real.continuous_sin.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [hexp_eq, integral_add (Complex.ofRealCLM.integrable_comp hcos_int)
        ((Complex.ofRealCLM.integrable_comp hsin_int).mul_const _),
      integral_mul_const, Complex.ofRealCLM.integral_comp_comm hcos_int,
      Complex.ofRealCLM.integral_comp_comm hsin_int]
    rfl
  obtain ⟨hcos_c2, hcos_bd, hcos_d1, hcos_d2⟩ := contDiff_and_bounds_cos_inner ξ
  obtain ⟨hsin_c2, hsin_bd, hsin_d1, hsin_d2⟩ := contDiff_and_bounds_sin_inner ξ
  have hcos_eq : ∫ w, Real.cos ⟪Z w, ξ⟫_ℝ ∂P =
      ∫ x, Real.cos ⟪x, ξ⟫_ℝ ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    change ∫ w, Real.cos ⟪pathwiseFlow (-gradient U)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t, ξ⟫_ℝ ∂P = _
    rw [integral_pathwiseFlow_comp_of_indepFun hW hU_lip.neg (diffSqrt 1) hY₀ hindep
      hcos_c2.continuous hcos_bd ht]
    exact integral_semigroup_gibbsMeasure_eq hμ hU_diff hU_sc hU_lip
      hW hcos_c2 hcos_bd (norm_nonneg ξ) (sq_nonneg ‖ξ‖) hcos_d1 hcos_d2 ht
  have hsin_eq : ∫ w, Real.sin ⟪Z w, ξ⟫_ℝ ∂P =
      ∫ x, Real.sin ⟪x, ξ⟫_ℝ ∂(MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) := by
    change ∫ w, Real.sin ⟪pathwiseFlow (-gradient U)
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t, ξ⟫_ℝ ∂P = _
    rw [integral_pathwiseFlow_comp_of_indepFun hW hU_lip.neg (diffSqrt 1) hY₀ hindep
      hsin_c2.continuous hsin_bd ht]
    exact integral_semigroup_gibbsMeasure_eq hμ hU_diff hU_sc hU_lip
      hW hsin_c2 hsin_bd (norm_nonneg ξ) (sq_nonneg ‖ξ‖) hsin_d1 hsin_d2 ht
  rw [hcf_map, hcf_gibbs, hcos_eq, hsin_eq]

/-- **Gibbs invariance for overdamped Langevin diffusions**: for any differentiable
`U : EuclideanSpace ℝ (Fin d) → ℝ` with `StrongConvexOn univ μ U` (`0 < μ`) and
`LipschitzWith L (gradient U)`, if `Y₀ ~ MeasureTheory.gibbsMeasure volume 1 U` is independent of
the standard Brownian motion `W`, then at every `t ≥ 0`,
`pathwiseFlow (fun x ↦ -gradient U x) (fun s ↦ √2 • W s w) (Y₀ w) t` has law
`MeasureTheory.gibbsMeasure volume 1 U`. -/
theorem hasLaw_langevinFlow_gibbsMeasure {d : ℕ}
    {U : Euc(d) → ℝ} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hU_diff : Differentiable ℝ U) (hU_sc : StrongConvexOn univ μ U)
    (hU_lip : LipschitzWith L (gradient U))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ → Ω → Euc(d)} (hW : IsStandardBrownianVec W P)
    {Y₀ : Ω → Euc(d)}
    (hY₀ : HasLaw Y₀ (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P)
    (hindep : IndepFun Y₀ (fun w s ↦ W s w) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun w ↦ pathwiseFlow (fun x ↦ -gradient U x) (fun s ↦ √2 • W s w) (Y₀ w) t)
      (MeasureTheory.gibbsMeasure (volume : Measure (Euc(d))) 1 U) P := by
  have heq : (fun w ↦ pathwiseFlow (fun x ↦ -gradient U x) (fun s ↦ √2 • W s w) (Y₀ w) t) =
      fun w ↦ pathwiseFlow (fun x ↦ -gradient U x)
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt 1) (W s w)) (Y₀ w) t := by
    ext w
    simp [diffSqrt_one, map_smul]
  rw [heq]
  exact hasLaw_langevinFlow_diffSqrt_gibbsMeasure hμ hU_diff hU_sc hU_lip hW hY₀ hindep ht

end GeneralInvariance

end PaperLib.ProbabilityTheory
