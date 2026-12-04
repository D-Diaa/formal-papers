module

public import PaperLib.Analysis.Matrix.TensorIntegral.DoubleTensorIntegral
public import PaperLib.LinearAlgebra.Tensor.BipartiteEinsteinNorms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Tensor Integrals, Tail Bounds, and Mean-Square Continuity

This module develops scalar expectation identities, deterministic tensor-norm estimates,
concentration tail bounds, and $r$-th mean convergence for spectral tensor integrals and
directional Fréchet derivatives on random Hermitian bipartite tensors, all under standard Lean
axioms.

## Main definitions

* `PaperLib.BipartiteTensor.{TendstoInMean, directionalDeriv, quasiDirectionalDeriv}`: $r$-th
  mean convergence and directional/quasi-commutator Fréchet derivatives of `cfcTensor`.

## Main results

* Scalar expectations: `PaperLib.MeasureTheory.{integral_abs_add_div_two_le,
  integral_abs_eq_integral_Ioi_pdf, integral_sqrt_mul_eq_of_indepFun,
  integral_sqrt_eq_integral_Ioi_pdf, integral_harmonicMean_eq_of_indepFun,
  integral_exp_neg_mul_inv_eq_integral_Ioi_pdf, integral_div_eq_div_add_tendsto_tsum}`.
* Deterministic norm bounds: `PaperLib.BipartiteTensor.{norm_doubleTensorIntegral_le,
  norm_doubleTensorIntegral_le_of_bound, norm_cfcTensor_sub_cfcTensor_le,
  norm_mul_cfcTensor_sub_cfcTensor_mul_le, norm_tripleTensorIntegral_le,
  norm_tripleTensorIntegral_le_of_bound, abs_eigenvalue₀_le_tensorNorm,
  norm_doubleTensorIntegral_dividedDiff₁_le_linear,
  norm_doubleTensorIntegral_sub_doubleTensorIntegral_le}`.
* Tail probability bounds: `PaperLib.BipartiteTensor.{prob_tensorNorm_doubleTensorIntegral_ge_le',
  prob_tensorNorm_doubleTensorIntegral_ge_le, prob_tensorNorm_cfcTensor_sub_ge_le,
  prob_tensorNorm_mul_cfcTensor_sub_ge_le}`.
* Mean convergence & directional derivatives: `PaperLib.BipartiteTensor.{tendstoInMean_def,
  tendstoInMean_doubleTensorIntegral, directionalDeriv_def, quasiDirectionalDeriv_def,
  directionalDeriv_eq_doubleTensorIntegral, quasiDirectionalDeriv_eq_doubleTensorIntegral,
  tendstoInMean_smul_cfcTensor_sub, tendstoInMean_smul_mul_cfcTensor_sub_quasi,
  prob_tensorNorm_directionalDeriv_ge_le, prob_tensorNorm_quasiDirectionalDeriv_ge_le}`.

## References

* R. Bhatia, *Matrix Analysis* (Springer, 1997, `doi:10.1007/978-1-4612-0653-8`).
* V. V. Peller, *Multiple operator integrals and higher operator derivatives* (JFA, 2006,
  `doi:10.1016/j.jfa.2005.09.003`).
* D. Potapov & F. Sukochev, *Operator-Lipschitz functions in Schatten-von Neumann classes*
  (Acta Math., 2011, `doi:10.1007/s11511-012-0072-8`).
* J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices* (FoCM, 2012,
  `doi:10.1007/s10208-011-9099-z`).
* R. Vershynin, *High-Dimensional Probability* (Cambridge, 2018, `doi:10.1017/9781108231596`).
-/

public section

open Filter Set
open _root_.MeasureTheory _root_.Real
open ProbabilityTheory (IndepFun)
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Scalar Random Variable Expectation Identities -/

namespace PaperLib.MeasureTheory

section ScalarExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Expectation of the absolute value of the average of two integrable real random variables:
`∫ ω, |(X ω + Y ω) / 2| ∂μ ≤ (1 / 2) * (∫ ω, |X ω| ∂μ + ∫ ω, |Y ω| ∂μ)`. -/
theorem integral_abs_add_div_two_le {X Y : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    ∫ ω, |(X ω + Y ω) / 2| ∂μ ≤ (1 / 2 : ℝ) * (∫ ω, |X ω| ∂μ + ∫ ω, |Y ω| ∂μ) := by
  have hle : ∀ ω, |(X ω + Y ω) / 2| ≤ (1 / 2 : ℝ) * (|X ω| + |Y ω|) := fun ω ↦ by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_add_le (X ω) (Y ω)) (by norm_num)
  calc
    ∫ ω, |(X ω + Y ω) / 2| ∂μ
        ≤ ∫ ω, (1 / 2 : ℝ) * (|X ω| + |Y ω|) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg _)
          ((hX.abs.add hY.abs).const_mul (1 / 2)) (ae_of_all _ hle)
    _ = (1 / 2 : ℝ) * (∫ ω, |X ω| ∂μ + ∫ ω, |Y ω| ∂μ) := by
        rw [integral_const_mul, integral_add hX.abs hY.abs]

private lemma integrableOn_neg_Ioi_iff {g : ℝ → ℝ} :
    IntegrableOn g (Set.Iio 0) ↔ IntegrableOn (fun t ↦ g (-t)) (Set.Ioi 0) := by
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by ext x; simp
  rw [← hpre]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ : ℝ ≃ₜ ℝ).measurableEmbedding (s := Set.Iio 0) (f := g)).symm

private lemma integral_neg_Ioi {g : ℝ → ℝ} :
    (∫ x in Set.Iio (0 : ℝ), g x) = ∫ t in Set.Ioi (0 : ℝ), g (-t) := by
  have himg : Neg.neg '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
  simp

/-- Folded density formula for `∫ ω, |X ω| ∂μ`:
`∫ ω, |X ω| ∂μ = ∫ t in Set.Ioi 0, t * ((pdf X μ volume t).toReal + (pdf X μ volume (-t)).toReal)`.
-/
theorem integral_abs_eq_integral_Ioi_pdf [IsFiniteMeasure μ] (X : Ω → ℝ)
    [HasPDF X μ volume] :
    ∫ ω, |X ω| ∂μ =
      ∫ t in Set.Ioi (0 : ℝ),
        t * ((_root_.MeasureTheory.pdf X μ volume t).toReal +
          (_root_.MeasureTheory.pdf X μ volume (-t)).toReal) := by
  let p : ℝ → ℝ := fun x ↦ (_root_.MeasureTheory.pdf X μ volume x).toReal
  have hp_nonneg : ∀ x, 0 ≤ p x := fun _ ↦ ENNReal.toReal_nonneg
  have hp_meas : Measurable p := (_root_.MeasureTheory.measurable_pdf X μ volume).ennreal_toReal
  have hlotus : ∫ ω, |X ω| ∂μ = ∫ x, p x * |x| := by
    simpa [p, smul_eq_mul] using
      (_root_.MeasureTheory.pdf.integral_pdf_smul (ℙ := μ) (μ := volume) (X := X)
        (f := fun x : ℝ ↦ |x|) (by fun_prop)).symm
  rw [hlotus]
  have hIic_eq : IntegrableOn (fun x ↦ p x * |x|) (Set.Iic 0) ↔
      IntegrableOn (fun x ↦ p x * |x|) (Set.Iio 0) :=
    integrableOn_Iic_iff_integrableOn_Iio
  have hneg_eq : (fun t : ℝ ↦ p (-t) * |-t|) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ t * p (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abs_neg, abs_of_pos ht, mul_comm]
  have hpos_eq : (fun t : ℝ ↦ p t * |t|) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ t * p t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [abs_of_pos ht, mul_comm]
  by_cases hint : Integrable (fun x ↦ p x * |x|)
  · have hpos : IntegrableOn (fun t ↦ t * p t) (Set.Ioi 0) :=
      hint.integrableOn.congr hpos_eq
    have hneg : IntegrableOn (fun t ↦ t * p (-t)) (Set.Ioi 0) :=
      (integrableOn_neg_Ioi_iff.mp (hIic_eq.mp hint.integrableOn)).congr hneg_eq
    have hsplit : (∫ x, p x * |x|) =
        (∫ x in Set.Iio (0 : ℝ), p x * |x|) + ∫ x in Set.Ioi (0 : ℝ), p x * |x| := by
      rw [← integral_add_compl measurableSet_Ioi hint, Set.compl_Ioi,
        integral_Iic_eq_integral_Iio, add_comm]
    rw [hsplit, integral_neg_Ioi, integral_congr_ae hneg_eq, integral_congr_ae hpos_eq,
      add_comm, ← integral_add hpos hneg]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  · rw [integral_undef hint]
    have hrhs_not : ¬ IntegrableOn (fun t ↦ t * (p t + p (-t))) (Set.Ioi 0) := by
      intro hrhs
      have hdom : ∀ (q : ℝ → ℝ), (∀ x, 0 ≤ q x) → (∀ x, q x ≤ p x + p (-x)) →
          ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖t * q t‖ ≤ t * (p t + p (-t)) := by
        intro q hq1 hq2
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [_root_.Real.norm_of_nonneg (mul_nonneg ht.le (hq1 t))]
        exact mul_le_mul_of_nonneg_left (hq2 t) ht.le
      have hpos : IntegrableOn (fun x ↦ p x * |x|) (Set.Ioi 0) :=
        (hrhs.mono' (by fun_prop) (hdom p hp_nonneg fun x ↦
          le_add_of_nonneg_right (hp_nonneg (-x)))).congr hpos_eq.symm
      have hneg : IntegrableOn (fun x ↦ p x * |x|) (Set.Iic 0) :=
        hIic_eq.mpr (integrableOn_neg_Ioi_iff.mpr ((hrhs.mono' (by fun_prop)
          (hdom (fun x ↦ p (-x)) (fun x ↦ hp_nonneg (-x)) fun x ↦
            le_add_of_nonneg_left (hp_nonneg x))).congr hneg_eq.symm))
      exact hint (integrableOn_univ.mp ((Set.Iic_union_Ioi (a := (0 : ℝ))) ▸
        integrableOn_union.mpr ⟨hneg, hpos⟩))
    exact (integral_undef hrhs_not).symm

/-- Factorization of `∫ ω, Real.sqrt (X ω * Y ω) ∂μ` for independent nonnegative random
variables. -/
theorem integral_sqrt_mul_eq_of_indepFun {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) (_hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hIntX : Integrable (fun ω ↦ _root_.Real.sqrt (X ω)) μ)
    (hIntY : Integrable (fun ω ↦ _root_.Real.sqrt (Y ω)) μ) :
    ∫ ω, _root_.Real.sqrt (X ω * Y ω) ∂μ =
      (∫ ω, _root_.Real.sqrt (X ω) ∂μ) * ∫ ω, _root_.Real.sqrt (Y ω) ∂μ := by
  have hae : (fun ω ↦ _root_.Real.sqrt (X ω * Y ω)) =ᵐ[μ]
      fun ω ↦ _root_.Real.sqrt (X ω) * _root_.Real.sqrt (Y ω) := by
    filter_upwards [hX0] with ω hω
    exact _root_.Real.sqrt_mul hω (Y ω)
  rw [integral_congr_ae hae]
  exact (hXY.comp _root_.Real.continuous_sqrt.measurable
    _root_.Real.continuous_sqrt.measurable).integral_mul_eq_mul_integral
    hIntX.aestronglyMeasurable hIntY.aestronglyMeasurable

/-- Positive-half-line density formula for `∫ ω, Real.sqrt (X ω) ∂μ`:
`∫ ω, Real.sqrt (X ω) ∂μ = ∫ t in Set.Ioi 0, Real.sqrt t * (pdf X μ volume t).toReal`. -/
theorem integral_sqrt_eq_integral_Ioi_pdf [IsFiniteMeasure μ] (X : Ω → ℝ)
    (_hX0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) [HasPDF X μ volume] :
    ∫ ω, _root_.Real.sqrt (X ω) ∂μ =
      ∫ t in Set.Ioi (0 : ℝ),
        _root_.Real.sqrt t * (_root_.MeasureTheory.pdf X μ volume t).toReal := by
  have hlotus : ∫ ω, _root_.Real.sqrt (X ω) ∂μ =
      ∫ t, _root_.Real.sqrt t * (_root_.MeasureTheory.pdf X μ volume t).toReal := by
    simpa [smul_eq_mul, mul_comm] using
      (_root_.MeasureTheory.pdf.integral_pdf_smul (ℙ := μ) (μ := volume) (X := X)
        (f := _root_.Real.sqrt) (by fun_prop)).symm
  rw [hlotus]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
  rw [Set.mem_Ioi, not_lt] at ht
  rw [_root_.Real.sqrt_eq_zero_of_nonpos ht, zero_mul]

private lemma integral_exp_neg_mul_Ioi_self {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), _root_.Real.exp (-t * a)) = a⁻¹ := by
  have heq : (fun t : ℝ ↦ _root_.Real.exp (-t * a)) = fun t : ℝ ↦ _root_.Real.exp ((-a) * t) := by
    ext t; ring_nf
  rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, _root_.Real.exp_zero,
    neg_div_neg_eq, one_div]

private lemma integral_exp_neg_mul_Ioi_left {a : ℝ} (ha : 0 < a) :
    (∫ s in Set.Ioi (0 : ℝ), _root_.Real.exp (-a * s)) = a⁻¹ := by
  simpa [mul_comm] using integral_exp_neg_mul_Ioi_self ha

private lemma lintegral_integral_swap_nonneg [IsFiniteMeasure μ] {F : Ω → ℝ → ℝ}
    (hF_nonneg : ∀ ω t, 0 ≤ F ω t) (hF_meas : Measurable (Function.uncurry F))
    (hF_int_t : ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ F ω t) (Set.Ioi 0))
    (hF_int_ω : ∀ t ∈ Set.Ioi (0 : ℝ), Integrable (fun ω ↦ F ω t) μ) :
    ∫ ω, (∫ t in Set.Ioi (0 : ℝ), F ω t) ∂μ =
      ∫ t in Set.Ioi (0 : ℝ), (∫ ω, F ω t ∂μ) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun ω t ↦ ENNReal.ofReal (F ω t))
    (by exact (Measurable.ennreal_ofReal hF_meas).aemeasurable)
  have hlhs : (∫⁻ ω, ∫⁻ t, ENNReal.ofReal (F ω t) ∂ν ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (∫ t, F ω t ∂ν) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF_int_t] with ω hω
    exact (ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun t ↦ hF_nonneg ω t)).symm
  have hrhs : (∫⁻ t, ∫⁻ ω, ENNReal.ofReal (F ω t) ∂μ ∂ν) =
      ∫⁻ t, ENNReal.ofReal (∫ ω, F ω t ∂μ) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ofReal_integral_eq_lintegral_ofReal (hF_int_ω t ht)
      (ae_of_all _ fun ω ↦ hF_nonneg ω t)).symm
  rw [hlhs, hrhs] at htonelli
  change (∫ ω, ∫ t, F ω t ∂ν ∂μ) = ∫ t, ∫ ω, F ω t ∂μ ∂ν
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω ↦ integral_nonneg fun t ↦ hF_nonneg ω t)
    hF_meas.aestronglyMeasurable.integral_prod_right',
    integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t ↦ integral_nonneg fun ω ↦ hF_nonneg ω t)
    (hF_meas.comp measurable_swap).aestronglyMeasurable.integral_prod_right']
  exact congrArg ENNReal.toReal htonelli

/-- Laplace integral representation of the harmonic mean of two independent positive random
variables:
`∫ ω, 2 / ((X ω)⁻¹ + (Y ω)⁻¹) ∂μ =`
`2 * ∫ t in Set.Ioi 0, (∫ ω, Real.exp (-t * (X ω)⁻¹) ∂μ) * ∫ ω, Real.exp (-t * (Y ω)⁻¹) ∂μ`.
-/
theorem integral_harmonicMean_eq_of_indepFun [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX0 : ∀ᵐ ω ∂μ, 0 < X ω) (hY0 : ∀ᵐ ω ∂μ, 0 < Y ω) :
    ∫ ω, 2 / ((X ω)⁻¹ + (Y ω)⁻¹) ∂μ =
      2 * ∫ t in Set.Ioi (0 : ℝ),
        (∫ ω, _root_.Real.exp (-t * (X ω)⁻¹) ∂μ) * ∫ ω, _root_.Real.exp (-t * (Y ω)⁻¹) ∂μ := by
  let F : Ω → ℝ → ℝ := fun ω t ↦ _root_.Real.exp (-t * (X ω)⁻¹) * _root_.Real.exp (-t * (Y ω)⁻¹)
  have hF_nonneg : ∀ ω t, 0 ≤ F ω t :=
    fun ω t ↦ mul_nonneg (_root_.Real.exp_pos _).le (_root_.Real.exp_pos _).le
  have hF_meas : Measurable (Function.uncurry F) := by fun_prop
  have hae_eq : (fun ω ↦ 2 / ((X ω)⁻¹ + (Y ω)⁻¹)) =ᵐ[μ]
      fun ω ↦ 2 * ∫ t in Set.Ioi (0 : ℝ), F ω t := by
    filter_upwards [hX0, hY0] with ω hXω hYω
    have ha : 0 < (X ω)⁻¹ + (Y ω)⁻¹ := add_pos (inv_pos.mpr hXω) (inv_pos.mpr hYω)
    have hF_exp : (fun t : ℝ ↦ F ω t) = fun t : ℝ ↦ _root_.Real.exp (-t * ((X ω)⁻¹ + (Y ω)⁻¹)) := by
      ext t; dsimp only [F]; rw [← _root_.Real.exp_add]; ring_nf
    rw [hF_exp, integral_exp_neg_mul_Ioi_self ha, div_eq_mul_inv]
  have hF_int_t : ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ F ω t) (Set.Ioi 0) := by
    filter_upwards [hX0, hY0] with ω hXω hYω
    have ha : 0 < (X ω)⁻¹ + (Y ω)⁻¹ := add_pos (inv_pos.mpr hXω) (inv_pos.mpr hYω)
    have hF_exp : (fun t : ℝ ↦ F ω t) = fun t : ℝ ↦ _root_.Real.exp (-((X ω)⁻¹ + (Y ω)⁻¹) * t) := by
      ext t; dsimp only [F]; rw [← _root_.Real.exp_add]; ring_nf
    rw [hF_exp]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  have hF_int_ω : ∀ t ∈ Set.Ioi (0 : ℝ), Integrable (fun ω ↦ F ω t) μ := fun t ht ↦ by
    have hbd : ∀ {Z : Ω → ℝ}, Measurable Z → (∀ᵐ ω ∂μ, 0 < Z ω) →
        Integrable (fun ω ↦ _root_.Real.exp (-t * (Z ω)⁻¹)) μ := fun hZm hZ0 ↦ by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [hZ0] with ω hZω
      rw [_root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le, _root_.Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (inv_pos.mpr hZω).le
    exact (hXY.comp (by fun_prop : Measurable fun x : ℝ ↦ _root_.Real.exp (-t * x⁻¹))
      (by fun_prop : Measurable fun y : ℝ ↦ _root_.Real.exp (-t * y⁻¹))).integrable_mul
      (hbd hX_meas hX0) (hbd hY_meas hY0)
  rw [integral_congr_ae hae_eq, integral_const_mul,
    lintegral_integral_swap_nonneg hF_nonneg hF_meas hF_int_t hF_int_ω]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  exact (hXY.comp (by fun_prop : Measurable fun x : ℝ ↦ _root_.Real.exp (-t * x⁻¹))
    (by fun_prop : Measurable fun y : ℝ ↦ _root_.Real.exp (-t * y⁻¹))).integral_mul_eq_mul_integral
    (by fun_prop) (by fun_prop)

/-- Reciprocal-variable density formula for `∫ ω, Real.exp (-t * (X ω)⁻¹) ∂μ`:
`∫ ω, Real.exp (-t * (X ω)⁻¹) ∂μ =`
`∫ w in Set.Ioi 0, (Real.exp (-t * w) / w ^ 2) * (pdf X μ volume w⁻¹).toReal`. -/
theorem integral_exp_neg_mul_inv_eq_integral_Ioi_pdf [IsFiniteMeasure μ] (X : Ω → ℝ)
    (hX0 : ∀ᵐ ω ∂μ, 0 < X ω) [HasPDF X μ volume] (t : ℝ) :
    ∫ ω, _root_.Real.exp (-t * (X ω)⁻¹) ∂μ =
      ∫ w in Set.Ioi (0 : ℝ),
        (_root_.Real.exp (-t * w) / w ^ 2) * (_root_.MeasureTheory.pdf X μ volume w⁻¹).toReal := by
  let p : ℝ → ℝ := fun x ↦ (_root_.MeasureTheory.pdf X μ volume x).toReal
  have hlotus : ∫ ω, _root_.Real.exp (-t * (X ω)⁻¹) ∂μ =
      ∫ x, p x * _root_.Real.exp (-t * x⁻¹) := by
    simpa [p, smul_eq_mul] using
      (_root_.MeasureTheory.pdf.integral_pdf_smul (ℙ := μ) (μ := volume) (X := X)
        (f := fun x : ℝ ↦ _root_.Real.exp (-t * x⁻¹)) (by fun_prop)).symm
  have hnull_Iic : ∫⁻ x in Set.Iic (0 : ℝ), _root_.MeasureTheory.pdf X μ volume x = 0 := by
    rw [← _root_.MeasureTheory.map_eq_setLIntegral_pdf X μ volume measurableSet_Iic,
      Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X μ volume) measurableSet_Iic]
    exact measure_mono_null (fun ω hω ↦ not_lt.mpr hω) (ae_iff.mp hX0)
  have hae_Iic : (fun x ↦ p x * _root_.Real.exp (-t * x⁻¹)) =ᵐ[volume.restrict (Set.Iic 0)] 0 := by
    filter_upwards [(lintegral_eq_zero_iff'
      (_root_.MeasureTheory.measurable_pdf X μ volume).aemeasurable).mp hnull_Iic] with x hx
    simp [p, hx]
  have hIoi_eq : (∫ x, p x * _root_.Real.exp (-t * x⁻¹)) =
      ∫ x in Set.Ioi (0 : ℝ), p x * _root_.Real.exp (-t * x⁻¹) := by
    by_cases hint : Integrable (fun x ↦ p x * _root_.Real.exp (-t * x⁻¹))
    · rw [← integral_add_compl measurableSet_Ioi hint, Set.compl_Ioi,
        integral_congr_ae hae_Iic]
      simp only [Pi.zero_apply, integral_zero, add_zero]
    · have hrhs_not : ¬ IntegrableOn (fun x ↦ p x * _root_.Real.exp (-t * x⁻¹)) (Set.Ioi 0) :=
        fun hIoi ↦ hint (integrableOn_univ.mp ((Set.Iic_union_Ioi (a := (0 : ℝ))) ▸
          integrableOn_union.mpr ⟨integrableOn_zero.congr_fun_ae hae_Iic.symm, hIoi⟩))
      rw [integral_undef hint, integral_undef hrhs_not]
  rw [hlotus, hIoi_eq]
  have himg : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
  conv_lhs =>
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ (hasDerivAt_inv (ne_of_gt hw)).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ inv_injective h)]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg w)), smul_eq_mul, inv_inv]
  ring

private lemma integral_exp_neg_mul_one_sub_exp_pow (ε : ℝ) (hε : 0 < ε) :
    ∀ (n : ℕ) {α : ℝ}, 0 < α →
      (∫ s in Set.Ioi (0 : ℝ), _root_.Real.exp (-α * s) * (1 - _root_.Real.exp (-ε * s)) ^ n) =
        ((n.factorial : ℝ) * ε ^ n) /
          ∏ j ∈ Finset.range (n + 1), (α + (j : ℝ) * ε) := by
  intro n
  induction n with
  | zero =>
    intro α hα
    simpa using integral_exp_neg_mul_Ioi_left hα
  | succ n ih =>
    intro α hα
    have hint : ∀ {β : ℝ}, 0 < β →
        IntegrableOn (fun s : ℝ ↦ _root_.Real.exp (-β * s) * (1 - _root_.Real.exp (-ε * s)) ^ n)
          (Set.Ioi 0) := fun hβ ↦ by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have h1 : 0 ≤ 1 - _root_.Real.exp (-ε * s) := sub_nonneg.mpr
        (_root_.Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hs.le))
      rw [norm_mul, _root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le,
        _root_.Real.norm_of_nonneg (pow_nonneg h1 n)]
      exact mul_le_of_le_one_right (_root_.Real.exp_pos _).le
        (pow_le_one₀ h1 (sub_le_self 1 (_root_.Real.exp_pos _).le))
    have hsplit :
        (fun s : ℝ ↦ _root_.Real.exp (-α * s) * (1 - _root_.Real.exp (-ε * s)) ^ (n + 1)) =
        fun s : ℝ ↦ _root_.Real.exp (-α * s) * (1 - _root_.Real.exp (-ε * s)) ^ n -
          _root_.Real.exp (-(α + ε) * s) * (1 - _root_.Real.exp (-ε * s)) ^ n := by
      ext s; rw [pow_succ', neg_add, add_mul, _root_.Real.exp_add]; ring
    rw [hsplit, integral_sub (hint hα) (hint (add_pos hα hε)), ih hα, ih (add_pos hα hε)]
    set P : ℝ := ∏ j ∈ Finset.range (n + 2), (α + (j : ℝ) * ε)
    have hP1 : (∏ j ∈ Finset.range (n + 1), (α + (j : ℝ) * ε)) *
        (α + ((n + 1 : ℕ) : ℝ) * ε) = P :=
      (Finset.prod_range_succ (fun j : ℕ ↦ α + (j : ℝ) * ε) (n + 1)).symm
    have hP2 : α * (∏ j ∈ Finset.range (n + 1), ((α + ε) + (j : ℝ) * ε)) = P := by
      have h1 : (∏ j ∈ Finset.range (n + 1), ((α + ε) + (j : ℝ) * ε)) =
          ∏ j ∈ Finset.range (n + 1), (α + ((j + 1 : ℕ) : ℝ) * ε) :=
        Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
      have h2 := Finset.prod_range_succ' (fun j : ℕ ↦ α + (j : ℝ) * ε) (n + 1)
      simp only [CharP.cast_eq_zero, zero_mul, add_zero] at h2
      rw [h1]
      simpa [P, _root_.mul_comm α] using h2.symm
    have hf1 : ((n.factorial : ℝ) * ε ^ n) /
        (∏ j ∈ Finset.range (n + 1), (α + (j : ℝ) * ε)) =
        ((n.factorial : ℝ) * ε ^ n * (α + ((n + 1 : ℕ) : ℝ) * ε)) / P := by
      rw [← hP1, mul_div_mul_right _ _ (by positivity)]
    have hf2 : ((n.factorial : ℝ) * ε ^ n) /
        (∏ j ∈ Finset.range (n + 1), ((α + ε) + (j : ℝ) * ε)) =
        ((n.factorial : ℝ) * ε ^ n * α) / P := by
      rw [← hP2, _root_.mul_comm α _, mul_div_mul_right _ _ hα.ne']
    rw [hf1, hf2, ← sub_div, Nat.factorial_succ, pow_succ']
    push_cast
    ring_nf

/-- Newton forward-difference Laplace ratio formula for dependent random variables:
for positive `Y` bounded below a.e. by `c > 0` with finite exponential moments
`∫ ω, |X ω| * Real.exp (t * |Y ω|) ∂μ < ∞` and `∫ ω, Real.exp (t * |Y ω|) ∂μ < ∞` for all
`t > 0`, letting `μX = ∫ ω, X ω ∂μ`, `μY = ∫ ω, Y ω ∂μ`, `X' ω = X ω - μX`, and
`Y' ω = Y ω - μY`, the Newton factorial series converges to `∫ ω, X ω / Y ω ∂μ` as `ε → 0⁺`.
-/
theorem integral_div_eq_div_add_tendsto_tsum [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    {c : ℝ} (hc : 0 < c) (hY_pos : ∀ᵐ ω ∂μ, c ≤ Y ω)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hExpX : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ |X ω| * _root_.Real.exp (t * |Y ω|)) μ)
    (hExpY : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ _root_.Real.exp (t * |Y ω|)) μ) :
    let μX : ℝ := ∫ ω, X ω ∂μ
    let μY : ℝ := ∫ ω, Y ω ∂μ
    let X' : Ω → ℝ := fun ω ↦ X ω - μX
    let Y' : Ω → ℝ := fun ω ↦ Y ω - μY
    Filter.Tendsto
      (fun ε : ℝ ↦ μX / μY +
        ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) *
          (μX * (∫ ω, Y' ω ^ (n + 1) ∂μ) + ∫ ω, X' ω * Y' ω ^ (n + 1) ∂μ)) /
          (∏ j ∈ Finset.range (n + 2), (μY + (j : ℝ) * ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ ω, X ω / Y ω ∂μ)) := by
  intro μX μY X' Y'
  let X₀ : Ω → ℝ := hX.aestronglyMeasurable.mk X
  let Y₀ : Ω → ℝ := hY.aestronglyMeasurable.mk Y
  have hXX₀ : X =ᵐ[μ] X₀ := hX.aestronglyMeasurable.ae_eq_mk
  have hYY₀ : Y =ᵐ[μ] Y₀ := hY.aestronglyMeasurable.ae_eq_mk
  have hX₀_meas : Measurable X₀ := hX.aestronglyMeasurable.measurable_mk
  have hY₀_meas : Measurable Y₀ := hY.aestronglyMeasurable.measurable_mk
  have hc_le_μY : c ≤ μY := by
    simpa [μY] using integral_mono_ae (integrable_const c) hY hY_pos
  have hμY_pos : 0 < μY := hc.trans_le hc_le_μY
  let Y'₀ : Ω → ℝ := fun ω ↦ Y₀ ω - μY
  have hExpX₀ : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ |X₀ ω| * _root_.Real.exp (t * |Y'₀ ω|)) μ :=
    fun t ht ↦ by
      refine ((hExpX t ht).const_mul (_root_.Real.exp (t * |μY|))).mono' (by fun_prop) ?_
      filter_upwards [hXX₀, hYY₀] with ω hXω hYω
      have htri : |Y'₀ ω| ≤ |Y ω| + |μY| := by
        simpa [Y'₀, ← hYω] using abs_sub (Y ω) μY
      rw [norm_mul, _root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le]
      have hle₁ : ‖|X₀ ω|‖ ≤ |X ω| := by rw [_root_.Real.norm_eq_abs, abs_abs, hXω]
      have hle₂ : _root_.Real.exp (t * |Y'₀ ω|) ≤ _root_.Real.exp (t * (|Y ω| + |μY|)) :=
        _root_.Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri ht.le)
      exact (mul_le_mul hle₁ hle₂ (_root_.Real.exp_pos _).le (abs_nonneg _)).trans_eq
        (by rw [mul_add, _root_.Real.exp_add]; ring)
  have hExpY₀ : Integrable (fun ω ↦ _root_.Real.exp |Y'₀ ω|) μ := by
    refine ((hExpY 1 one_pos).const_mul (_root_.Real.exp |μY|)).mono' (by fun_prop) ?_
    filter_upwards [hYY₀] with ω hYω
    have htri : |Y'₀ ω| ≤ |Y ω| + |μY| := by
      simpa [Y'₀, ← hYω] using abs_sub (Y ω) μY
    rw [_root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le, one_mul]
    calc _root_.Real.exp |Y'₀ ω| ≤ _root_.Real.exp (|Y ω| + |μY|) := _root_.Real.exp_le_exp.mpr htri
      _ = _root_.Real.exp |μY| * _root_.Real.exp |Y ω| := by rw [_root_.Real.exp_add, mul_comm]
  have hInt_powY : ∀ m : ℕ, Integrable (fun ω ↦ Y'₀ ω ^ m) μ := fun m ↦ by
    refine (hExpY₀.const_mul (m.factorial : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with ω
    rw [norm_pow, _root_.Real.norm_eq_abs]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
      (_root_.Real.pow_div_factorial_le_exp (x := |Y'₀ ω|) (abs_nonneg _) m)).trans_eq
      (mul_comm _ _)
  have hInt_powXY : ∀ m : ℕ, Integrable (fun ω ↦ X₀ ω * Y'₀ ω ^ m) μ := fun m ↦ by
    refine ((hExpX₀ 1 one_pos).const_mul (m.factorial : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with ω
    rw [norm_mul, _root_.Real.norm_eq_abs, norm_pow, _root_.Real.norm_eq_abs, one_mul]
    have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
      (_root_.Real.pow_div_factorial_le_exp (x := |Y'₀ ω|) (abs_nonneg _) m)
    calc |X₀ ω| * |Y'₀ ω| ^ m ≤ |X₀ ω| * (_root_.Real.exp |Y'₀ ω| * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      _ = (m.factorial : ℝ) * (|X₀ ω| * _root_.Real.exp |Y'₀ ω|) := by ring
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hseries_eq : ∀ ε ∈ Set.Ioi (0 : ℝ),
      μX / μY +
        (∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) *
          (μX * (∫ ω, Y' ω ^ (n + 1) ∂μ) + ∫ ω, X' ω * Y' ω ^ (n + 1) ∂μ)) /
          (∏ j ∈ Finset.range (n + 2), (μY + (j : ℝ) * ε))) =
        ∫ ω, (∫ s in Set.Ioi (0 : ℝ),
          X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε))) ∂μ := by
    intro ε (hε : 0 < ε)
    let F : ℕ → Ω × ℝ → ℝ := fun m q ↦
      ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (X₀ q.1 * Y'₀ q.1 ^ m) *
        (_root_.Real.exp (-μY * q.2) * (1 - _root_.Real.exp (-ε * q.2)) ^ m)
    have hF_meas : ∀ m, AEStronglyMeasurable (F m) (μ.prod ν) := fun m ↦
      (by fun_prop : Measurable (F m)).aestronglyMeasurable
    have hF_bound : ∀ m (ω : Ω) {s : ℝ}, s ∈ Set.Ioi (0 : ℝ) →
        ‖F m (ω, s)‖ ≤
          (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) * _root_.Real.exp (-μY * s) :=
      fun m ω s hs ↦ by
        have h1 : 0 ≤ 1 - _root_.Real.exp (-ε * s) := sub_nonneg.mpr
          (_root_.Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hs.le))
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
          _root_.Real.norm_of_nonneg (by positivity), norm_mul, _root_.Real.norm_eq_abs, norm_pow,
          _root_.Real.norm_eq_abs, norm_mul, _root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le,
          norm_pow, _root_.Real.norm_of_nonneg h1]
        have hpow1 : (1 - _root_.Real.exp (-ε * s)) ^ m ≤ 1 :=
          pow_le_one₀ h1 (sub_le_self 1 (_root_.Real.exp_pos _).le)
        calc (1 / ((m.factorial : ℝ) * ε ^ m)) * (|X₀ ω| * |Y'₀ ω| ^ m) *
              (_root_.Real.exp (-μY * s) * (1 - _root_.Real.exp (-ε * s)) ^ m)
            ≤ (1 / ((m.factorial : ℝ) * ε ^ m)) * (|X₀ ω| * |Y'₀ ω| ^ m) *
                (_root_.Real.exp (-μY * s) * 1) := by gcongr
          _ = (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) * _root_.Real.exp (-μY * s) := by
                rw [div_pow]; ring
    have h_tsum_ne_top : (∑' m : ℕ, ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν)) ≠ ∞ := by
      have hle_m : ∀ m : ℕ, ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν) ≤
          (∫⁻ ω, ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) ∂μ) *
            (∫⁻ s, ENNReal.ofReal (_root_.Real.exp (-μY * s)) ∂ν) := fun m ↦ by
        have hae : (fun q : Ω × ℝ ↦ ‖F m q‖ₑ) ≤ᵐ[μ.prod ν]
            fun q : Ω × ℝ ↦
              ENNReal.ofReal (|X₀ q.1| * ((|Y'₀ q.1| / ε) ^ m / (m.factorial : ℝ))) *
                ENNReal.ofReal (_root_.Real.exp (-μY * q.2)) := by
          have hnull : (μ.prod ν) {q : Ω × ℝ | q.2 ∈ Set.Ioi (0 : ℝ)}ᶜ = 0 := by
            rw [show {q : Ω × ℝ | q.2 ∈ Set.Ioi (0 : ℝ)}ᶜ =
              (Set.univ : Set Ω) ×ˢ (Set.Ioi (0 : ℝ))ᶜ from by ext q; simp, Measure.prod_prod,
              Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_Ioi,
              Set.Iic_inter_Ioi, Set.Ioc_self, measure_empty, mul_zero]
          change ∀ᵐ q ∂(μ.prod ν), ‖F m q‖ₑ ≤
            ENNReal.ofReal (|X₀ q.1| * ((|Y'₀ q.1| / ε) ^ m / (m.factorial : ℝ))) *
              ENNReal.ofReal (_root_.Real.exp (-μY * q.2))
          rw [ae_iff]
          refine measure_mono_null (fun q hq ↦ ?_) hnull
          by_cases hq2 : q.2 ∈ Set.Ioi (0 : ℝ)
          · exfalso; apply hq
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hF_bound m q.1 hq2)
          · exact hq2
        calc ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν)
            ≤ ∫⁻ q, ENNReal.ofReal (|X₀ q.1| * ((|Y'₀ q.1| / ε) ^ m / (m.factorial : ℝ))) *
                ENNReal.ofReal (_root_.Real.exp (-μY * q.2)) ∂(μ.prod ν) := lintegral_mono_ae hae
          _ = (∫⁻ ω, ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) ∂μ) *
                (∫⁻ s, ENNReal.ofReal (_root_.Real.exp (-μY * s)) ∂ν) :=
              lintegral_prod_mul
                (f := fun ω ↦ ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))))
                (g := fun s ↦ ENNReal.ofReal (_root_.Real.exp (-μY * s)))
                (by fun_prop) (by fun_prop)
      have hω_sum : (∑' m : ℕ,
          ∫⁻ ω, ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) ∂μ) < ∞ := by
        rw [← lintegral_tsum (fun m ↦ by fun_prop)]
        have heq_ω : (fun ω ↦ ∑' m : ℕ,
            ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ)))) =
            fun ω ↦ ENNReal.ofReal (|X₀ ω| * _root_.Real.exp ((1 / ε) * |Y'₀ ω|)) := by
          ext ω
          have hsum : Summable (fun m : ℕ ↦ |X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) :=
            (_root_.Real.summable_pow_div_factorial (|Y'₀ ω| / ε)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum, tsum_mul_left,
            _root_.Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ), one_div_mul_eq_div]
        rw [heq_ω]
        have hfi := (hExpX₀ (1 / ε) (one_div_pos.mpr hε)).hasFiniteIntegral
        rw [HasFiniteIntegral] at hfi
        refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfi
        rw [_root_.Real.eNorm_of_nonneg (mul_nonneg (abs_nonneg _) (_root_.Real.exp_pos _).le)]
      have hν_fin : (∫⁻ s, ENNReal.ofReal (_root_.Real.exp (-μY * s)) ∂ν) < ∞ := by
        have hfi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμY_pos) 0).hasFiniteIntegral
        rw [HasFiniteIntegral] at hfi
        refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) hfi
        rw [_root_.Real.eNorm_of_nonneg (_root_.Real.exp_pos _).le]
      have h_tsum_lt : (∑' m : ℕ, ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν)) < ∞ := by
        calc (∑' m : ℕ, ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν))
            ≤ ∑' m : ℕ,
                (∫⁻ ω, ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) ∂μ) *
                  (∫⁻ s, ENNReal.ofReal (_root_.Real.exp (-μY * s)) ∂ν) := tsum_le_tsum hle_m
          _ = (∑' m : ℕ,
                ∫⁻ ω, ENNReal.ofReal (|X₀ ω| * ((|Y'₀ ω| / ε) ^ m / (m.factorial : ℝ))) ∂μ) *
                (∫⁻ s, ENNReal.ofReal (_root_.Real.exp (-μY * s)) ∂ν) := ENNReal.tsum_mul_right
          _ < ∞ := ENNReal.mul_lt_top hω_sum hν_fin
      exact h_tsum_lt.ne
    have hF_int : ∀ m : ℕ, Integrable (F m) (μ.prod ν) := fun m ↦
      ⟨hF_meas m, lt_of_le_of_lt (le_tsum (fun k ↦ ∫⁻ q, ‖F k q‖ₑ ∂(μ.prod ν)) m)
        (lt_top_iff_ne_top.mpr h_tsum_ne_top)⟩
    have hF_sum_eq : (fun q : Ω × ℝ ↦ ∑' m : ℕ, F m q) =
        fun q : Ω × ℝ ↦ X₀ q.1 *
          _root_.Real.exp (-μY * q.2 - Y'₀ q.1 * ((1 - _root_.Real.exp (-ε * q.2)) / ε)) := by
      ext ⟨ω, s⟩
      have hterm : (fun m : ℕ ↦ F m (ω, s)) = fun m : ℕ ↦
          (X₀ ω * _root_.Real.exp (-μY * s)) *
            ((-Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε)) ^ m / (m.factorial : ℝ)) := by
        ext m; dsimp only [F]; rw [mul_pow, neg_pow, div_pow]; ring_nf
      rw [hterm, tsum_mul_left,
        ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
          (-Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε)),
        ← _root_.Real.exp_eq_exp_ℝ, _root_.mul_assoc, ← _root_.Real.exp_add]
      dsimp only
      congr 2
      ring_nf
    have h_tsum_swap := _root_.MeasureTheory.integral_tsum hF_meas h_tsum_ne_top
    have h_prod_sum : Integrable (fun q : Ω × ℝ ↦ ∑' m : ℕ, F m q) (μ.prod ν) := by
      refine ⟨AEStronglyMeasurable.tsum hF_meas, ?_⟩
      calc ∫⁻ q, ‖∑' m : ℕ, F m q‖ₑ ∂(μ.prod ν)
          ≤ ∫⁻ q, ∑' m : ℕ, ‖F m q‖ₑ ∂(μ.prod ν) :=
            lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm
        _ = ∑' m : ℕ, ∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν) := lintegral_tsum (fun m ↦ (hF_meas m).eNorm)
        _ < ∞ := lt_top_iff_ne_top.mpr h_tsum_ne_top
    rw [hF_sum_eq] at h_prod_sum h_tsum_swap
    rw [← integral_prod _ h_prod_sum, h_tsum_swap]
    have h_term_eval : ∀ m : ℕ, (∫ q : Ω × ℝ, F m q ∂(μ.prod ν)) =
        ((-1 : ℝ) ^ m * (∫ ω, X₀ ω * Y'₀ ω ^ m ∂μ)) /
          ∏ j ∈ Finset.range (m + 1), (μY + (j : ℝ) * ε) := fun m ↦ by
      dsimp only [F]
      rw [integral_prod_mul
        (f := fun ω ↦ ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)) * (X₀ ω * Y'₀ ω ^ m))
        (g := fun s ↦ _root_.Real.exp (-μY * s) * (1 - _root_.Real.exp (-ε * s)) ^ m),
        integral_const_mul, integral_exp_neg_mul_one_sub_exp_pow ε hε m hμY_pos,
        _root_.mul_comm ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ε ^ m)),
        _root_.mul_assoc (∫ a, X₀ a * Y'₀ a ^ m ∂μ),
        div_mul_div_cancel₀ (by positivity : (m.factorial : ℝ) * ε ^ m ≠ 0)]
      ring
    simp_rw [h_term_eval]
    have hsumm : Summable (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (∫ ω, X₀ ω * Y'₀ ω ^ m ∂μ)) /
          ∏ j ∈ Finset.range (m + 1), (μY + (j : ℝ) * ε)) := by
      refine (Summable.of_norm_bounded
        (g := fun m : ℕ ↦ (∫⁻ q, ‖F m q‖ₑ ∂(μ.prod ν)).toReal)
        (ENNReal.summable_toReal h_tsum_ne_top) fun m ↦ ?_).congr h_term_eval
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int m),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact norm_integral_le_integral_norm _
    rw [hsumm.tsum_eq_zero_add]
    have h0 : ((-1 : ℝ) ^ 0 * (∫ ω, X₀ ω * Y'₀ ω ^ 0 ∂μ)) /
        ∏ j ∈ Finset.range (0 + 1), (μY + (j : ℝ) * ε) = μX / μY := by
      simp [μX, integral_congr_ae hXX₀.symm]
    rw [h0]
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 2
    have hX_split : (fun ω ↦ X₀ ω * Y'₀ ω ^ (n + 1)) =
        fun ω ↦ μX * Y'₀ ω ^ (n + 1) + (X₀ ω - μX) * Y'₀ ω ^ (n + 1) := by ext ω; ring
    have hInt_diff : Integrable (fun ω ↦ (X₀ ω - μX) * Y'₀ ω ^ (n + 1)) μ := by
      rw [show (fun ω ↦ (X₀ ω - μX) * Y'₀ ω ^ (n + 1)) =
        fun ω ↦ X₀ ω * Y'₀ ω ^ (n + 1) - μX * Y'₀ ω ^ (n + 1) from by ext ω; ring]
      exact (hInt_powXY (n + 1)).sub ((hInt_powY (n + 1)).const_mul μX)
    rw [hX_split, integral_add ((hInt_powY (n + 1)).const_mul μX) hInt_diff, integral_const_mul]
    rw [integral_congr_ae (hYY₀.mono fun ω hω ↦
        show Y'₀ ω ^ (n + 1) = Y' ω ^ (n + 1) from by simp [Y'₀, Y', hω]),
      integral_congr_ae ((hXX₀.and hYY₀).mono fun ω ⟨h1, h2⟩ ↦
        show (X₀ ω - μX) * Y'₀ ω ^ (n + 1) = X' ω * Y' ω ^ (n + 1) from by
          simp [Y'₀, X', Y', h1, h2])]
  let G : ℝ → Ω → ℝ := fun ε ω ↦ ∫ s in Set.Ioi (0 : ℝ),
    X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε))
  have hG_meas : ∀ ε, AEStronglyMeasurable (G ε) μ := fun ε ↦
    (by
      fun_prop : Measurable fun q : Ω × ℝ ↦
        X₀ q.1 * _root_.Real.exp (-μY * q.2 - Y'₀ q.1 * ((1 - _root_.Real.exp (-ε * q.2)) / ε))
    ).aestronglyMeasurable.integral_prod_right'
  have hY₀_pos : ∀ᵐ ω ∂μ, c ≤ Y₀ ω := hY_pos.mp (hYY₀.mono fun ω h1 h2 ↦ h1 ▸ h2)
  have hexp_le : ∀ {ε s : ℝ} {ω : Ω}, 0 < ε → 0 < s → c ≤ Y₀ ω →
      -μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε) ≤ -c * s := by
    intro ε s ω hε hs hYc
    rcases le_total 0 (Y'₀ ω) with hYp | hYn
    · have hfrac : 0 ≤ (1 - _root_.Real.exp (-ε * s)) / ε :=
        div_nonneg (sub_nonneg.mpr (_root_.Real.exp_le_one_iff.mpr (by nlinarith))) hε.le
      nlinarith
    · have hfrac : (1 - _root_.Real.exp (-ε * s)) / ε ≤ s :=
        (div_le_iff₀ hε).mpr (by linarith [_root_.Real.add_one_le_exp (-ε * s)])
      have hprod : (-Y'₀ ω) * ((1 - _root_.Real.exp (-ε * s)) / ε) ≤ (-Y'₀ ω) * s :=
        mul_le_mul_of_nonneg_left hfrac (neg_nonneg.mpr hYn)
      nlinarith
  have hG_bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ ω ∂μ, ‖G ε ω‖ ≤ |X₀ ω| / c := by
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
    filter_upwards [hY₀_pos] with ω hYc
    have hint_dom : IntegrableOn (fun s : ℝ ↦ |X₀ ω| * _root_.Real.exp (-c * s)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul |X₀ ω|
    calc ‖G ε ω‖
        ≤ ∫ s in Set.Ioi (0 : ℝ),
            ‖X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), |X₀ ω| * _root_.Real.exp (-c * s) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_dom
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
              dsimp only
              rw [norm_mul, _root_.Real.norm_eq_abs,
                _root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_left (_root_.Real.exp_le_exp.mpr (hexp_le hε hs hYc))
                (abs_nonneg _))
      _ = |X₀ ω| / c := by
          rw [integral_const_mul, integral_exp_neg_mul_Ioi_left hc, div_eq_mul_inv]
  have hG_lim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun ε ↦ G ε ω) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (X₀ ω / Y₀ ω)) := by
    filter_upwards [hY₀_pos] with ω hYc
    have hYω_pos : 0 < Y₀ ω := hc.trans_le hYc
    have hdom_s : IntegrableOn (fun s : ℝ ↦ |X₀ ω| * _root_.Real.exp (-c * s)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul |X₀ ω|
    have hbound_s : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ᵐ s ∂ν, ‖X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε))‖ ≤
          |X₀ ω| * _root_.Real.exp (-c * s) := by
      refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, _root_.Real.norm_eq_abs, _root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (_root_.Real.exp_le_exp.mpr (hexp_le hε hs hYc))
        (abs_nonneg _)
    have hlim_s : ∀ᵐ s ∂ν, Filter.Tendsto
        (fun ε ↦ X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (X₀ ω * _root_.Real.exp (-Y₀ ω * s))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hderiv : HasDerivAt (fun x : ℝ ↦ _root_.Real.exp (-x * s)) (-s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const s).exp
      have hslope : Filter.Tendsto (fun ε : ℝ ↦ (1 - _root_.Real.exp (-ε * s)) / ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds s) := by
        have ht0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
          (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
        rw [show (fun ε : ℝ ↦ (1 - _root_.Real.exp (-ε * s)) / ε) =
          fun ε : ℝ ↦ -(ε⁻¹ • (_root_.Real.exp (-ε * s) - 1)) from by
          ext ε; rw [smul_eq_mul]; ring]
        simpa using ht0.neg
      have hexp_lim : Filter.Tendsto
          (fun ε : ℝ ↦
            X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (X₀ ω * _root_.Real.exp (-μY * s - Y'₀ ω * s))) :=
        tendsto_const_nhds.mul
          ((_root_.Real.continuous_exp.tendsto (-μY * s - Y'₀ ω * s)).comp
            (tendsto_const_nhds.sub (tendsto_const_nhds.mul hslope)))
      rwa [show -μY * s - Y'₀ ω * s = -Y₀ ω * s from by simp [Y'₀]; ring] at hexp_lim
    have hdct_s := tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ |X₀ ω| * _root_.Real.exp (-c * s))
      (Eventually.of_forall fun ε ↦ (by fun_prop : Measurable fun s : ℝ ↦
        X₀ ω * _root_.Real.exp
          (-μY * s - Y'₀ ω * ((1 - _root_.Real.exp (-ε * s)) / ε))).aestronglyMeasurable)
      hbound_s hdom_s hlim_s
    rwa [show (∫ s in Set.Ioi (0 : ℝ), X₀ ω * _root_.Real.exp (-Y₀ ω * s)) = X₀ ω / Y₀ ω from by
      rw [integral_const_mul, integral_exp_neg_mul_Ioi_left hYω_pos, div_eq_mul_inv]] at hdct_s
  have hdct_ω := tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ |X₀ ω| / c) (Eventually.of_forall hG_meas) hG_bound
    ((hX.congr hXX₀).abs.div_const c) hG_lim
  rw [← integral_congr_ae ((hXX₀.and hYY₀).mono fun ω ⟨h1, h2⟩ ↦ by rw [h1, h2])]
  exact hdct_ω.congr' (Filter.EventuallyEq.symm
    (eventually_nhdsWithin_of_forall (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)) hseries_eq))

end ScalarExpectation

end PaperLib.MeasureTheory

/-! ### 2. Deterministic Norm Estimates for Spectral Tensor Integrals -/

namespace PaperLib.BipartiteTensor

open _root_.BipartiteTensor
open PaperLib.Real

section DeterministicNorms

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ}

/-- Tensor seminorm bound for `doubleTensorIntegral ψ A B X` in terms of the spectral kernel
sum `∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|`. -/
theorem norm_doubleTensorIntegral_le (ρ : TensorSeminorm 𝕜 I I) (ψ : ℝ → ℝ → ℝ)
    {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ (doubleTensorIntegral ψ A B X) ≤
      (∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|) * tensorNorm ρ X := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp
  obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  rw [doubleTensorIntegral_eq_sum ψ u _ hu v _ hv X]
  calc
    tensorNorm ρ (∑ i, ∑ j, (ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) : 𝕜) •
        ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j)))
        ≤ ∑ i, tensorNorm ρ (∑ j, (ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) : 𝕜) •
            ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))) :=
          tensorNorm_sum_le ρ Finset.univ _
    _ ≤ ∑ i, ∑ j, tensorNorm ρ ((ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) : 𝕜) •
          ((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))) :=
          Finset.sum_le_sum fun i _ ↦ tensorNorm_sum_le ρ Finset.univ _
    _ = ∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)| *
          tensorNorm ρ (((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [tensorNorm_smul, RCLike.norm_ofReal]
    _ ≤ ∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)| * tensorNorm ρ X :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (tensorNorm_isProj_mul_isProj_le ρ
              (isProj_rankOne_of_norm_eq_one (u.orthonormal.norm_eq_one i)) X
              (isProj_rankOne_of_norm_eq_one (v.orthonormal.norm_eq_one j))) (abs_nonneg _)
    _ = (∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|) * tensorNorm ρ X := by
          simp_rw [← Finset.sum_mul]

/-- Uniform kernel bound for `doubleTensorIntegral ψ A B X`. -/
theorem norm_doubleTensorIntegral_le_of_bound (ρ : TensorSeminorm 𝕜 I I) (ψ : ℝ → ℝ → ℝ)
    {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) {M : ℝ}
    (hM : ∀ i j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)| ≤ M) :
    tensorNorm ρ (doubleTensorIntegral ψ A B X) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M * tensorNorm ρ X := by
  have hsum : (∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M := by
    calc (∑ i, ∑ j, |ψ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|)
        ≤ ∑ _i : Fin (Fintype.card (MultiIdx N I)),
            ∑ _j : Fin (Fintype.card (MultiIdx N I)), M :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hM i j
      _ = (Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M := by simp [sq]; ring
  exact (norm_doubleTensorIntegral_le ρ ψ hA hB X).trans
    (mul_le_mul_of_nonneg_right hsum (tensorNorm_nonneg ρ X))

/-- Tensor seminorm perturbation bound for `cfcTensor f A - cfcTensor f B`. -/
theorem norm_cfcTensor_sub_cfcTensor_le (ρ : TensorSeminorm 𝕜 I I) (f : ℝ → ℝ)
    {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian) {M : ℝ}
    (hM : ∀ i j, |dividedDiff₁ f (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)| ≤ M) :
    tensorNorm ρ (cfcTensor f A - cfcTensor f B) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M * tensorNorm ρ (A - B) := by
  rw [cfcTensor_sub_cfcTensor f hA hB]
  exact norm_doubleTensorIntegral_le_of_bound ρ (dividedDiff₁ f) hA hB (A - B) hM

/-- Tensor seminorm perturbation bound for `D.mul (cfcTensor f A) - (cfcTensor f B).mul D`. -/
theorem norm_mul_cfcTensor_sub_cfcTensor_mul_le (ρ : TensorSeminorm 𝕜 I I) (f : ℝ → ℝ)
    {A B : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (D : BipartiteTensor 𝕜 I I) {M : ℝ}
    (hM : ∀ i j, |dividedDiff₁ f (hB.eigenvalues₀ i) (hA.eigenvalues₀ j)| ≤ M) :
    tensorNorm ρ (D.mul (cfcTensor f A) - (cfcTensor f B).mul D) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M * tensorNorm ρ (D.mul A - B.mul D) := by
  rw [mul_cfcTensor_sub_cfcTensor_mul f hA hB D]
  exact norm_doubleTensorIntegral_le_of_bound ρ (dividedDiff₁ f) hB hA (D.mul A - B.mul D) hM

/-- Normalized tensor norm bound for `tripleTensorIntegral φ A B C X Y` in terms of the
three-index spectral kernel sum. -/
theorem norm_tripleTensorIntegral_le (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    (φ : ℝ → ℝ → ℝ → ℝ) {A B C : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (X Y : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ (tripleTensorIntegral φ A B C X Y) ≤
      (∑ i, ∑ j, ∑ l, |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)|) *
        tensorNorm ρ X * tensorNorm ρ Y := by
  obtain ⟨u, hu, _⟩ := hA.exists_eigenDecomp
  obtain ⟨v, hv, _⟩ := hB.exists_eigenDecomp
  obtain ⟨w, hw, _⟩ := hC.exists_eigenDecomp
  rw [tripleTensorIntegral_eq_sum φ u _ hu v _ hv w _ hw X Y]
  have hterm : ∀ i j l,
      tensorNorm ρ
        (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
          (rankOne (w l) (w l))) ≤
        tensorNorm ρ X * tensorNorm ρ Y := fun i j l ↦
    (tensorNorm_mul_isProj_le ρ _
      (isProj_rankOne_of_norm_eq_one (w.orthonormal.norm_eq_one l))).trans
      ((tensorNorm_mul_le ρ _ Y).trans (mul_le_mul_of_nonneg_right
        (tensorNorm_isProj_mul_isProj_le ρ
          (isProj_rankOne_of_norm_eq_one (u.orthonormal.norm_eq_one i)) X
          (isProj_rankOne_of_norm_eq_one (v.orthonormal.norm_eq_one j)))
        (tensorNorm_nonneg ρ Y)))
  calc
    tensorNorm ρ (∑ i, ∑ j, ∑ l,
        (φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l) : 𝕜) •
          (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
            (rankOne (w l) (w l))))
        ≤ ∑ i, tensorNorm ρ (∑ j, ∑ l,
            (φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l) : 𝕜) •
              (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
                (rankOne (w l) (w l)))) :=
          tensorNorm_sum_le ρ Finset.univ _
    _ ≤ ∑ i, ∑ j, tensorNorm ρ (∑ l,
          (φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l) : 𝕜) •
            (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
              (rankOne (w l) (w l)))) :=
          Finset.sum_le_sum fun i _ ↦ tensorNorm_sum_le ρ Finset.univ _
    _ ≤ ∑ i, ∑ j, ∑ l,
          tensorNorm ρ ((φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l) : 𝕜) •
            (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
              (rankOne (w l) (w l)))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            tensorNorm_sum_le ρ Finset.univ _
    _ = ∑ i, ∑ j, ∑ l,
          |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)| *
            tensorNorm ρ (((((rankOne (u i) (u i)).mul X).mul (rankOne (v j) (v j))).mul Y).mul
              (rankOne (w l) (w l))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun l _ ↦ by rw [tensorNorm_smul, RCLike.norm_ofReal]
    _ ≤ ∑ i, ∑ j, ∑ l,
          |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)| *
            (tensorNorm ρ X * tensorNorm ρ Y) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hterm i j l) (abs_nonneg _)
    _ = (∑ i, ∑ j, ∑ l, |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)|) *
          (tensorNorm ρ X * tensorNorm ρ Y) := by
          simp_rw [← Finset.sum_mul]
    _ = (∑ i, ∑ j, ∑ l, |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)|) *
          tensorNorm ρ X * tensorNorm ρ Y := (_root_.mul_assoc _ _ _).symm

/-- Uniform kernel bound for `tripleTensorIntegral φ A B C X Y`. -/
theorem norm_tripleTensorIntegral_le_of_bound (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    (φ : ℝ → ℝ → ℝ → ℝ) {A B C : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (X Y : BipartiteTensor 𝕜 I I) {M : ℝ}
    (hM : ∀ i j l, |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)| ≤ M) :
    tensorNorm ρ (tripleTensorIntegral φ A B C X Y) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X * tensorNorm ρ Y := by
  have hsum : (∑ i, ∑ j, ∑ l,
      |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)|) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M := by
    calc (∑ i, ∑ j, ∑ l, |φ (hA.eigenvalues₀ i) (hB.eigenvalues₀ j) (hC.eigenvalues₀ l)|)
        ≤ ∑ _i : Fin (Fintype.card (MultiIdx N I)),
            ∑ _j : Fin (Fintype.card (MultiIdx N I)),
              ∑ _l : Fin (Fintype.card (MultiIdx N I)), M :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun l _ ↦ hM i j l
      _ = (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M := by simp [pow_three]; ring
  have hle := mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (tensorNorm_nonneg ρ X) (tensorNorm_nonneg ρ Y))
  rw [← _root_.mul_assoc, ← _root_.mul_assoc] at hle
  exact (norm_tripleTensorIntegral_le ρ φ hA hB hC X Y).trans hle

/-- Every ordered eigenvalue of a Hermitian tensor `A` is bounded in modulus by `tensorNorm ρ A`
for any normalized unitarily invariant tensor norm `ρ`. -/
theorem abs_eigenvalue₀_le_tensorNorm (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {A : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (MultiIdx N I))) :
    |hA.eigenvalues₀ i| ≤ tensorNorm ρ A := by
  obtain ⟨u, _, heig⟩ := hA.exists_eigenDecomp
  have hlin : A.toEuclideanLin (u i) = (hA.eigenvalues₀ i : 𝕜) • u i := by
    ext k
    simpa only [toEuclideanLin_apply, Matrix.mulVec, dotProduct, toMatrix_apply,
      Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using congrFun (heig i) k
  have hu1 : ‖u i‖ = 1 := u.orthonormal.norm_eq_one i
  calc |hA.eigenvalues₀ i|
      = ‖(hA.eigenvalues₀ i : 𝕜) • u i‖ := by
        rw [norm_smul, RCLike.norm_ofReal, hu1, _root_.mul_one]
    _ = ‖A.toEuclideanLin (u i)‖ := by rw [hlin]
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖u i‖ :=
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm (u i)
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by rw [hu1, _root_.mul_one]
    _ ≤ tensorNorm ρ A := opNorm_le_tensorNorm ρ A

/-- Linear-growth norm bound for `doubleTensorIntegral (dividedDiff₁ f) A B X` when `f` is `C²`
with uniformly bounded second-order divided differences. -/
theorem norm_doubleTensorIntegral_dividedDiff₁_le_linear (ρ : TensorSeminorm 𝕜 I I)
    [IsNormalizedTensorNorm ρ] {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M) {A B : BipartiteTensor 𝕜 I I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (X : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) A B X) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 2 *
        (|deriv f 0| + M * (tensorNorm ρ A + tensorNorm ρ B)) * tensorNorm ρ X := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 0)
  refine norm_doubleTensorIntegral_le_of_bound ρ (dividedDiff₁ f) hA hB X fun i j ↦ ?_
  calc |dividedDiff₁ f (hA.eigenvalues₀ i) (hB.eigenvalues₀ j)|
      ≤ |deriv f 0| + M * (|hA.eigenvalues₀ i| + |hB.eigenvalues₀ j|) :=
        abs_dividedDiff₁_le_add_of_dividedDiff₂_le hf hM _ _
    _ ≤ |deriv f 0| + M * (tensorNorm ρ A + tensorNorm ρ B) := by
        gcongr
        · exact abs_eigenvalue₀_le_tensorNorm ρ hA i
        · exact abs_eigenvalue₀_le_tensorNorm ρ hB j

/-- Lipschitz-type perturbation bound for `doubleTensorIntegral (dividedDiff₁ f)` in both
Hermitian spectral arguments `(A, B)`. -/
theorem norm_doubleTensorIntegral_sub_doubleTensorIntegral_le (ρ : TensorSeminorm 𝕜 I I)
    [IsNormalizedTensorNorm ρ] {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M) {A₁ A₂ B₁ B₂ : BipartiteTensor 𝕜 I I}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (X : BipartiteTensor 𝕜 I I) :
    tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) A₁ B₁ X -
        doubleTensorIntegral (dividedDiff₁ f) A₂ B₂ X) ≤
      (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X *
        (tensorNorm ρ (A₁ - A₂) + tensorNorm ρ (B₁ - B₂)) := by
  rw [doubleTensorIntegral_sub_doubleTensorIntegral hf hA₁ hA₂ hB₁ hB₂ X]
  have h1 := norm_tripleTensorIntegral_le_of_bound ρ (dividedDiff₂ f) hA₁ hA₂ hB₁ (A₁ - A₂) X
    fun _ _ _ ↦ hM _ _ _
  have h2 := norm_tripleTensorIntegral_le_of_bound ρ (dividedDiff₂ f) hA₂ hB₁ hB₂ X (B₁ - B₂)
    fun _ _ _ ↦ hM _ _ _
  calc
    tensorNorm ρ (tripleTensorIntegral (dividedDiff₂ f) A₁ A₂ B₁ (A₁ - A₂) X +
        tripleTensorIntegral (dividedDiff₂ f) A₂ B₁ B₂ X (B₁ - B₂))
        ≤ tensorNorm ρ (tripleTensorIntegral (dividedDiff₂ f) A₁ A₂ B₁ (A₁ - A₂) X) +
            tensorNorm ρ (tripleTensorIntegral (dividedDiff₂ f) A₂ B₁ B₂ X (B₁ - B₂)) :=
          tensorNorm_add_le ρ _ _
    _ ≤ (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ (A₁ - A₂) * tensorNorm ρ X +
          (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X * tensorNorm ρ (B₁ - B₂) :=
          add_le_add h1 h2
    _ = (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X *
          (tensorNorm ρ (A₁ - A₂) + tensorNorm ρ (B₁ - B₂)) := by ring

end DeterministicNorms

/-! ### 3. Random DTI Tail Bounds -/

section TailBounds

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma prob_ge_le_of_integral_le {μ : Measure Ω}
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    {h : Ω → ℝ} (hh_int : Integrable h μ) (hgh : ∀ᵐ ω ∂μ, g ω ≤ h ω)
    {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ g ω} ≤ (∫ ω, h ω ∂μ) / θ := by
  have hg_int : Integrable g μ := by
    refine hh_int.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hgh] with ω hω
    rw [_root_.Real.norm_of_nonneg (hg_nonneg ω)]
    exact hω
  exact (le_div_iff₀' hθ).mpr ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg_nonneg)
    hg_int θ).trans (integral_mono_ae hg_int hh_int hgh))

/-- Tail probability bound for random double spectral tensor integrals (tight spectral-sum form):
`μ.real {ω | θ ≤ tensorNorm ρ (doubleTensorIntegral ψ (A ω) (B ω) X)} ≤`
`(tensorNorm ρ X / θ) * ∑ i, ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ`.
-/
theorem prob_tensorNorm_doubleTensorIntegral_ge_le' {μ : Measure Ω}
    (ρ : TensorSeminorm 𝕜 I I) (ψ : ℝ → ℝ → ℝ)
    {A B : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (hψ : Measurable (Function.uncurry ψ))
    (hInt : ∀ i j, Integrable (fun ω ↦ ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)) μ)
    (X : BipartiteTensor 𝕜 I I) {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (doubleTensorIntegral ψ (A ω) (B ω) X)} ≤
      (tensorNorm ρ X / θ) *
        ∑ i, ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ := by
  have hg_meas : Measurable (fun ω ↦ tensorNorm ρ (doubleTensorIntegral ψ (A ω) (B ω) X)) :=
    (measurable_tensorNorm ρ).comp
      ((measurable_doubleTensorIntegral hψ).comp (hA_meas.prodMk (hB_meas.prodMk measurable_const)))
  have hh_int : Integrable
      (fun ω ↦ (∑ i, ∑ j, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)|) *
        tensorNorm ρ X) μ :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hInt i j).abs).mul_const _
  have hle := prob_ge_le_of_integral_le hg_meas (fun ω ↦ tensorNorm_nonneg ρ _) hh_int
    (ae_of_all _ fun ω ↦ norm_doubleTensorIntegral_le ρ ψ (hA ω) (hB ω) X) hθ
  have hint_eq : (∫ ω, (∑ i, ∑ j, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)|) *
      tensorNorm ρ X ∂μ) / θ =
      (tensorNorm ρ X / θ) *
        ∑ i, ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ := by
    rw [integral_mul_const]
    have hsum1 : (∫ ω, ∑ i, ∑ j, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ) =
        ∑ i, ∫ ω, ∑ j, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ :=
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hInt i j).abs
    have hsum2 : ∀ i, (∫ ω, ∑ j, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ) =
        ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ := fun i ↦
      integral_finsetSum _ fun j _ ↦ (hInt i j).abs
    simp_rw [hsum1, hsum2]
    ring
  exact hle.trans_eq hint_eq

/-- Tail probability bound for random double spectral tensor integrals:
`μ.real {ω | θ ≤ tensorNorm ρ (doubleTensorIntegral ψ (A ω) (B ω) X)} ≤`
`((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ X / θ) *`
`∑ i, ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ`. -/
theorem prob_tensorNorm_doubleTensorIntegral_ge_le {μ : Measure Ω}
    (ρ : TensorSeminorm 𝕜 I I) (ψ : ℝ → ℝ → ℝ)
    {A B : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (hψ : Measurable (Function.uncurry ψ))
    (hInt : ∀ i j, Integrable (fun ω ↦ ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)) μ)
    (X : BipartiteTensor 𝕜 I I) {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (doubleTensorIntegral ψ (A ω) (B ω) X)} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ X / θ) *
        ∑ i, ∑ j, ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ := by
  have htight := prob_tensorNorm_doubleTensorIntegral_ge_le' ρ ψ hA_meas hB_meas hA hB hψ hInt X hθ
  rcases isEmpty_or_nonempty (MultiIdx N I) with hempty | hne
  · simpa [Fintype.card_eq_zero] using htight
  · have hcard : (1 : ℝ) ≤ (Fintype.card (MultiIdx N I) : ℝ) ^ 2 := by
      have h1r : (1 : ℝ) ≤ Fintype.card (MultiIdx N I) := Nat.one_le_cast.mpr Fintype.card_pos
      nlinarith
    have hsum_nonneg : 0 ≤ ∑ i, ∑ j,
        ∫ ω, |ψ ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ∂μ :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        integral_nonneg fun ω ↦ abs_nonneg _
    exact htight.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (tensorNorm_nonneg ρ X) hcard) hθ.le) hsum_nonneg)

/-- Tail probability bound for functional-calculus perturbations
`cfcTensor f (A ω) - cfcTensor f (B ω)`. -/
theorem prob_tensorNorm_cfcTensor_sub_ge_le {μ : Measure Ω}
    (ρ : TensorSeminorm 𝕜 I I) (f : ℝ → ℝ)
    {A B : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (hf : Differentiable ℝ f)
    (hInt : Integrable (fun ω ↦ tensorNorm ρ (A ω - B ω)) μ) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∀ i j, |dividedDiff₁ f ((hA ω).eigenvalues₀ i) ((hB ω).eigenvalues₀ j)| ≤ M)
    {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (cfcTensor f (A ω) - cfcTensor f (B ω))} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M / θ) *
        ∫ ω, tensorNorm ρ (A ω - B ω) ∂μ := by
  simp_rw [cfcTensor_sub_cfcTensor f (hA _) (hB _)]
  have hg_meas : Measurable
      (fun ω ↦ tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) (A ω - B ω))) :=
    (measurable_tensorNorm ρ).comp ((measurable_doubleTensorIntegral (ψ := dividedDiff₁ f)
      (measurable_dividedDiff₁ hf)).comp (hA_meas.prodMk (hB_meas.prodMk (hA_meas.sub hB_meas))))
  have hae : ∀ᵐ ω ∂μ,
      tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) (A ω - B ω)) ≤
        ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M) * tensorNorm ρ (A ω - B ω) :=
    hM.mono fun ω hMω ↦
      norm_doubleTensorIntegral_le_of_bound ρ (dividedDiff₁ f) (hA ω) (hB ω) (A ω - B ω) hMω
  have hle := prob_ge_le_of_integral_le hg_meas (fun ω ↦ tensorNorm_nonneg ρ _)
    (hInt.const_mul _) hae hθ
  rwa [integral_const_mul, mul_div_right_comm] at hle

/-- Tail probability bound for intertwiner commutator perturbations
`D.mul (cfcTensor f (A ω)) - (cfcTensor f (B ω)).mul D`. -/
theorem prob_tensorNorm_mul_cfcTensor_sub_ge_le {μ : Measure Ω}
    (ρ : TensorSeminorm 𝕜 I I) (f : ℝ → ℝ)
    {A B : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (D : BipartiteTensor 𝕜 I I) (hf : Differentiable ℝ f)
    (hInt : Integrable (fun ω ↦ tensorNorm ρ (D.mul (A ω) - (B ω).mul D)) μ) {M : ℝ}
    (hM : ∀ᵐ ω ∂μ, ∀ i j, |dividedDiff₁ f ((hB ω).eigenvalues₀ i) ((hA ω).eigenvalues₀ j)| ≤ M)
    {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (D.mul (cfcTensor f (A ω)) - (cfcTensor f (B ω)).mul D)} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M / θ) *
        ∫ ω, tensorNorm ρ (D.mul (A ω) - (B ω).mul D) ∂μ := by
  simp_rw [mul_cfcTensor_sub_cfcTensor_mul f (hA _) (hB _) D]
  have hcont₁ : Continuous (fun X : BipartiteTensor 𝕜 I I ↦ D.mul X) := by
    have heq : (fun X : BipartiteTensor 𝕜 I I ↦ D.mul X) =
        fun X ↦ ofMatrix (D.toMatrix * X.toMatrix) :=
      funext fun X ↦ by rw [← ofMatrix_toMatrix (D.mul X), toMatrix_mul]
    rw [heq]
    exact continuous_ofMatrix.comp (continuous_const.mul continuous_toMatrix)
  have hcont₂ : Continuous (fun X : BipartiteTensor 𝕜 I I ↦ X.mul D) := by
    have heq : (fun X : BipartiteTensor 𝕜 I I ↦ X.mul D) =
        fun X ↦ ofMatrix (X.toMatrix * D.toMatrix) :=
      funext fun X ↦ by rw [← ofMatrix_toMatrix (X.mul D), toMatrix_mul]
    rw [heq]
    exact continuous_ofMatrix.comp (continuous_toMatrix.mul continuous_const)
  have hmul_meas : Measurable (fun ω ↦ D.mul (A ω) - (B ω).mul D) :=
    (hcont₁.measurable.comp hA_meas).sub (hcont₂.measurable.comp hB_meas)
  have hg_meas : Measurable (fun ω ↦ tensorNorm ρ
      (doubleTensorIntegral (dividedDiff₁ f) (B ω) (A ω) (D.mul (A ω) - (B ω).mul D))) :=
    (measurable_tensorNorm ρ).comp ((measurable_doubleTensorIntegral (ψ := dividedDiff₁ f)
      (measurable_dividedDiff₁ hf)).comp (hB_meas.prodMk (hA_meas.prodMk hmul_meas)))
  have hae : ∀ᵐ ω ∂μ, tensorNorm ρ
      (doubleTensorIntegral (dividedDiff₁ f) (B ω) (A ω) (D.mul (A ω) - (B ω).mul D)) ≤
        ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * M) *
          tensorNorm ρ (D.mul (A ω) - (B ω).mul D) :=
    hM.mono fun ω hMω ↦ norm_doubleTensorIntegral_le_of_bound ρ (dividedDiff₁ f) (hB ω) (hA ω)
      (D.mul (A ω) - (B ω).mul D) hMω
  have hle := prob_ge_le_of_integral_le hg_meas (fun ω ↦ tensorNorm_nonneg ρ _)
    (hInt.const_mul _) hae hθ
  rwa [integral_const_mul, mul_div_right_comm] at hle

end TailBounds

/-! ### 4. Convergence in r-th Mean and Directional Derivatives -/

section MeanConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {I : Fin N → ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Convergence in $r$-th mean (`TendstoInMean ρ r μ X Y`) of a sequence of random bipartite
tensors `X : ℕ → Ω → BipartiteTensor 𝕜 I J` to `Y : Ω → BipartiteTensor 𝕜 I J` with respect to
tensor seminorm `ρ`:
`Filter.Tendsto (fun n ↦ ∫ ω, tensorNorm ρ (X n ω - Y ω) ^ r ∂μ) Filter.atTop (nhds 0)`. -/
def TendstoInMean {J : Fin N → ℕ} (ρ : TensorSeminorm 𝕜 I J) (r : ℝ) (μ : Measure Ω)
    (X : ℕ → Ω → BipartiteTensor 𝕜 I J) (Y : Ω → BipartiteTensor 𝕜 I J) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ ∫ ω, tensorNorm ρ (X n ω - Y ω) ^ r ∂μ) Filter.atTop (nhds 0)

/-- Definitional unfolding of `TendstoInMean`. -/
theorem tendstoInMean_def {J : Fin N → ℕ} (ρ : TensorSeminorm 𝕜 I J) (r : ℝ) (μ : Measure Ω)
    (X : ℕ → Ω → BipartiteTensor 𝕜 I J) (Y : Ω → BipartiteTensor 𝕜 I J) :
    TendstoInMean ρ r μ X Y ↔
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω, tensorNorm ρ (X n ω - Y ω) ^ r ∂μ) Filter.atTop (nhds 0) := by
  rfl

private lemma tendstoInMean_of_ae_bound_mul {J : Fin N → ℕ} (ρ : TensorSeminorm 𝕜 I J) (r : ℝ)
    {μ : Measure Ω} {X : ℕ → Ω → BipartiteTensor 𝕜 I J} {Y : Ω → BipartiteTensor 𝕜 I J}
    {c : ℕ → ℝ} (hc_lim : Filter.Tendsto c Filter.atTop (nhds 0))
    {G : Ω → ℝ} (hG_int : Integrable G μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, tensorNorm ρ (X n ω - Y ω) ^ r ≤ c n * G ω) :
    TendstoInMean ρ r μ X Y := by
  have hnonneg : ∀ n ω, 0 ≤ tensorNorm ρ (X n ω - Y ω) ^ r := fun n ω ↦
    _root_.Real.rpow_nonneg (tensorNorm_nonneg ρ _) r
  have hint_le : ∀ n, ∫ ω, tensorNorm ρ (X n ω - Y ω) ^ r ∂μ ≤ c n * ∫ ω, G ω ∂μ := fun n ↦ by
    calc ∫ ω, tensorNorm ρ (X n ω - Y ω) ^ r ∂μ
        ≤ ∫ ω, c n * G ω ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ (hnonneg n)) (hG_int.const_mul (c n)) (hbound n)
      _ = c n * ∫ ω, G ω ∂μ := integral_const_mul (c n) G
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ integral_nonneg (hnonneg n)) hint_le
  simpa using hc_lim.mul_const (∫ ω, G ω ∂μ)

private lemma add_rpow_le_two_rpow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r ≤
      (1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r :=
    (convexOn_rpow hr).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
      (by norm_num) (by norm_num) (by norm_num)
  have hmul : (a + b) ^ r = (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r := by
    rw [← _root_.Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  rw [hmul]
  calc (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r
      ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) := by gcongr
    _ = ((2 : ℝ) ^ r * (2 : ℝ)⁻¹) * (a ^ r + b ^ r) := by ring
    _ = (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) := by
          rw [← _root_.Real.rpow_neg_one, ← _root_.Real.rpow_add two_pos, sub_eq_add_neg]

/-- Convergence in $r$-th mean (`1 ≤ r`) of random double spectral tensor integrals
`doubleTensorIntegral (dividedDiff₁ f) (A_n ω) (B_n ω) X` whenever `f` is `C²` with uniformly
bounded second-order divided differences and `A_n → A`, `B_n → B` in $r$-th mean. -/
theorem tendstoInMean_doubleTensorIntegral {μ : Measure Ω} {r : ℝ} (hr : 1 ≤ r)
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A_n B_n : ℕ → Ω → BipartiteTensor 𝕜 I I} {A B : Ω → BipartiteTensor 𝕜 I I}
    (hA_n : ∀ n ω, (A_n n ω).IsHermitian) (hB_n : ∀ n ω, (B_n n ω).IsHermitian)
    (hA : ∀ ω, (A ω).IsHermitian) (hB : ∀ ω, (B ω).IsHermitian)
    (hLimA : TendstoInMean ρ r μ A_n A) (hLimB : TendstoInMean ρ r μ B_n B)
    (hIntA : ∀ n, Integrable (fun ω ↦ tensorNorm ρ (A_n n ω - A ω) ^ r) μ)
    (hIntB : ∀ n, Integrable (fun ω ↦ tensorNorm ρ (B_n n ω - B ω) ^ r) μ)
    (X : BipartiteTensor 𝕜 I I) :
    TendstoInMean ρ r μ
      (fun n ω ↦ doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X)
      (fun ω ↦ doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 0)
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  let K : ℝ := (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) hM0) (tensorNorm_nonneg ρ X)
  let C : ℝ := K ^ r * (2 : ℝ) ^ (r - 1)
  have hpt : ∀ n ω,
      tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X -
        doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) ^ r ≤
        C * (tensorNorm ρ (A_n n ω - A ω) ^ r + tensorNorm ρ (B_n n ω - B ω) ^ r) := fun n ω ↦ by
    have hnorm := norm_doubleTensorIntegral_sub_doubleTensorIntegral_le ρ hf hM
      (hA_n n ω) (hA ω) (hB_n n ω) (hB ω) X
    calc
      tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X -
          doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) ^ r
          ≤ (K * (tensorNorm ρ (A_n n ω - A ω) + tensorNorm ρ (B_n n ω - B ω))) ^ r :=
            _root_.Real.rpow_le_rpow (tensorNorm_nonneg ρ _) hnorm hr0
      _ = K ^ r * (tensorNorm ρ (A_n n ω - A ω) + tensorNorm ρ (B_n n ω - B ω)) ^ r :=
            _root_.Real.mul_rpow hK0 (add_nonneg (tensorNorm_nonneg ρ _) (tensorNorm_nonneg ρ _))
      _ ≤ K ^ r * ((2 : ℝ) ^ (r - 1) *
            (tensorNorm ρ (A_n n ω - A ω) ^ r + tensorNorm ρ (B_n n ω - B ω) ^ r)) := by
            gcongr
            exact add_rpow_le_two_rpow_mul (tensorNorm_nonneg ρ _) (tensorNorm_nonneg ρ _) hr
      _ = C * (tensorNorm ρ (A_n n ω - A ω) ^ r + tensorNorm ρ (B_n n ω - B ω) ^ r) := by ring
  have hnonneg : ∀ n ω,
      0 ≤ tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X -
        doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) ^ r := fun n ω ↦
    _root_.Real.rpow_nonneg (tensorNorm_nonneg ρ _) r
  have hint_le : ∀ n,
      (∫ ω, tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X -
        doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) ^ r ∂μ) ≤
        C * ((∫ ω, tensorNorm ρ (A_n n ω - A ω) ^ r ∂μ) +
          (∫ ω, tensorNorm ρ (B_n n ω - B ω) ^ r ∂μ)) := fun n ↦ by
    calc
      (∫ ω, tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A_n n ω) (B_n n ω) X -
          doubleTensorIntegral (dividedDiff₁ f) (A ω) (B ω) X) ^ r ∂μ)
          ≤ ∫ ω, C * (tensorNorm ρ (A_n n ω - A ω) ^ r +
              tensorNorm ρ (B_n n ω - B ω) ^ r) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ (hnonneg n))
              (((hIntA n).add (hIntB n)).const_mul C) (ae_of_all _ (hpt n))
      _ = C * ((∫ ω, tensorNorm ρ (A_n n ω - A ω) ^ r ∂μ) +
            (∫ ω, tensorNorm ρ (B_n n ω - B ω) ^ r ∂μ)) := by
          rw [integral_const_mul, integral_add (hIntA n) (hIntB n)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ integral_nonneg (hnonneg n)) hint_le
  simpa using (hLimA.add hLimB).const_mul C

/-- Directional Fréchet derivative of `cfcTensor f` at `A` in direction `X`:
`Filter.limUnder (nhdsWithin 0 {0}ᶜ)` of
`fun t : ℝ ↦ (t⁻¹ : 𝕜) • (cfcTensor f (A + (t : 𝕜) • X) - cfcTensor f A)`. -/
noncomputable def directionalDeriv (f : ℝ → ℝ) (A X : BipartiteTensor 𝕜 I I) :
    BipartiteTensor 𝕜 I I :=
  Filter.limUnder (nhdsWithin 0 {0}ᶜ)
    fun t : ℝ ↦ (t⁻¹ : 𝕜) • (cfcTensor f (A + (t : 𝕜) • X) - cfcTensor f A)

/-- Definitional unfolding of `directionalDeriv`. -/
theorem directionalDeriv_def (f : ℝ → ℝ) (A X : BipartiteTensor 𝕜 I I) :
    directionalDeriv (𝕜 := 𝕜) f A X =
      Filter.limUnder (nhdsWithin 0 {0}ᶜ)
        fun t : ℝ ↦ (t⁻¹ : 𝕜) • (cfcTensor f (A + (t : 𝕜) • X) - cfcTensor f A) := by
  rfl

/-- Quasi-commutator directional derivative of `cfcTensor f` at `A` in direction `X` with
multiplier `D`:
`Filter.limUnder (nhdsWithin 0 {0}ᶜ)` of
`fun t : ℝ ↦ (t⁻¹ : 𝕜) • (D.mul (cfcTensor f (A + (t : 𝕜) • X)) - (cfcTensor f A).mul D)`. -/
noncomputable def quasiDirectionalDeriv (f : ℝ → ℝ) (D A X : BipartiteTensor 𝕜 I I) :
    BipartiteTensor 𝕜 I I :=
  Filter.limUnder (nhdsWithin 0 {0}ᶜ)
    fun t : ℝ ↦ (t⁻¹ : 𝕜) • (D.mul (cfcTensor f (A + (t : 𝕜) • X)) - (cfcTensor f A).mul D)

/-- Definitional unfolding of `quasiDirectionalDeriv`. -/
theorem quasiDirectionalDeriv_def (f : ℝ → ℝ) (D A X : BipartiteTensor 𝕜 I I) :
    quasiDirectionalDeriv (𝕜 := 𝕜) f D A X =
      Filter.limUnder (nhdsWithin 0 {0}ᶜ)
        fun t : ℝ ↦
          (t⁻¹ : 𝕜) • (D.mul (cfcTensor f (A + (t : 𝕜) • X)) - (cfcTensor f A).mul D) := by
  rfl

/-- For `C¹` `f` and Hermitian `A, X`, `directionalDeriv f A X` equals the double spectral tensor
integral `doubleTensorIntegral (dividedDiff₁ f) A A X`. -/
@[simp]
theorem directionalDeriv_eq_doubleTensorIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {A X : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hX : X.IsHermitian) :
    directionalDeriv f A X = doubleTensorIntegral (dividedDiff₁ f) A A X :=
  (tendsto_smul_cfcTensor_sub hf hA hX).limUnder_eq

/-- For `C¹` `f`, Hermitian `A, X`, and `D` commuting with `A` (`D.mul A = A.mul D`),
`quasiDirectionalDeriv f D A X` equals `doubleTensorIntegral (dividedDiff₁ f) A A (D.mul X)`. -/
@[simp]
theorem quasiDirectionalDeriv_eq_doubleTensorIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {A D X : BipartiteTensor 𝕜 I I} (hA : A.IsHermitian) (hX : X.IsHermitian)
    (hcomm : D.mul A = A.mul D) :
    quasiDirectionalDeriv f D A X = doubleTensorIntegral (dividedDiff₁ f) A A (D.mul X) :=
  (tendsto_smul_mul_cfcTensor_sub_quasi hf hA hX hcomm).limUnder_eq

/-- Convergence in $r$-th mean (`0 < r`) of directional difference quotients
`((t n)⁻¹ : 𝕜) • (cfcTensor f (A ω + (t n : 𝕜) • X) - cfcTensor f (A ω))` to
`directionalDeriv f (A ω) X` along any nonzero sequence `t n → 0` when `f` is `C²` with
uniformly bounded second-order divided differences. -/
theorem tendstoInMean_smul_cfcTensor_sub {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A : Ω → BipartiteTensor 𝕜 I I} (hA : ∀ ω, (A ω).IsHermitian)
    {X : BipartiteTensor 𝕜 I I} (hX : X.IsHermitian)
    {t : ℕ → ℝ} (ht_lim : Filter.Tendsto t Filter.atTop (nhds 0)) (ht_ne : ∀ n, t n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    TendstoInMean ρ r μ
      (fun n ω ↦ ((t n)⁻¹ : 𝕜) • (cfcTensor f (A ω + (t n : 𝕜) • X) - cfcTensor f (A ω)))
      (fun ω ↦ directionalDeriv f (A ω) X) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 0)
  let K : ℝ := (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ X ^ 2
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) hM0) (sq_nonneg _)
  have hc_lim : Filter.Tendsto (fun n : ℕ ↦ |t n| ^ r) Filter.atTop (nhds 0) := by
    simpa [_root_.Real.zero_rpow hr.ne'] using ht_lim.abs.rpow_const (Or.inr hr.le)
  refine tendstoInMean_of_ae_bound_mul ρ r hc_lim (integrable_const (K ^ r)) fun n ↦
    ae_of_all _ fun ω ↦ ?_
  have hdiff_eq : ((t n)⁻¹ : 𝕜) • (cfcTensor f (A ω + (t n : 𝕜) • X) - cfcTensor f (A ω)) -
      directionalDeriv f (A ω) X =
      doubleTensorIntegral (dividedDiff₁ f) (A ω + (t n : 𝕜) • X) (A ω) X -
        doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω) X := by
    rw [directionalDeriv_eq_doubleTensorIntegral (hf.of_le (by norm_num)) (hA ω) hX,
      cfcTensor_sub_cfcTensor f ((hA ω).add (hX.smul_real (t n))) (hA ω), add_sub_cancel_left,
      doubleTensorIntegral_smul_left, smul_smul,
      inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (ht_ne n)), one_smul]
  have hnorm_le :
      tensorNorm ρ (((t n)⁻¹ : 𝕜) • (cfcTensor f (A ω + (t n : 𝕜) • X) - cfcTensor f (A ω)) -
        directionalDeriv f (A ω) X) ≤ |t n| * K := by
    rw [hdiff_eq]
    have h1 := norm_doubleTensorIntegral_sub_doubleTensorIntegral_le ρ hf hM
      ((hA ω).add (hX.smul_real (t n))) (hA ω) (hA ω) (hA ω) X
    rw [add_sub_cancel_left, sub_self, tensorNorm_zero, add_zero, tensorNorm_smul,
      RCLike.norm_ofReal] at h1
    exact h1.trans_eq (by dsimp only [K]; ring)
  calc
    tensorNorm ρ (((t n)⁻¹ : 𝕜) • (cfcTensor f (A ω + (t n : 𝕜) • X) - cfcTensor f (A ω)) -
        directionalDeriv f (A ω) X) ^ r
        ≤ (|t n| * K) ^ r := _root_.Real.rpow_le_rpow (tensorNorm_nonneg ρ _) hnorm_le hr.le
    _ = |t n| ^ r * K ^ r := _root_.Real.mul_rpow (abs_nonneg _) hK0

/-- Convergence in $r$-th mean (`0 < r`) of quasi-commutator directional difference quotients
`((t n)⁻¹ : 𝕜) • (D.mul (cfcTensor f (A ω + (t n : 𝕜) • X)) - (cfcTensor f (A ω)).mul D)` to
`quasiDirectionalDeriv f D (A ω) X` along any nonzero sequence `t n → 0`. -/
theorem tendstoInMean_smul_mul_cfcTensor_sub_quasi {μ : Measure Ω} [IsFiniteMeasure μ]
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A : Ω → BipartiteTensor 𝕜 I I} (hA : ∀ ω, (A ω).IsHermitian)
    {D X : BipartiteTensor 𝕜 I I} (hX : X.IsHermitian)
    (hcomm : ∀ ω, D.mul (A ω) = (A ω).mul D)
    {t : ℕ → ℝ} (ht_lim : Filter.Tendsto t Filter.atTop (nhds 0)) (ht_ne : ∀ n, t n ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    TendstoInMean ρ r μ
      (fun n ω ↦ ((t n)⁻¹ : 𝕜) •
        (D.mul (cfcTensor f (A ω + (t n : 𝕜) • X)) - (cfcTensor f (A ω)).mul D))
      (fun ω ↦ quasiDirectionalDeriv f D (A ω) X) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 0)
  let K : ℝ :=
    (Fintype.card (MultiIdx N I) : ℝ) ^ 3 * M * tensorNorm ρ (D.mul X) * tensorNorm ρ X
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hM0) (tensorNorm_nonneg ρ _))
      (tensorNorm_nonneg ρ X)
  have hc_lim : Filter.Tendsto (fun n : ℕ ↦ |t n| ^ r) Filter.atTop (nhds 0) := by
    simpa [_root_.Real.zero_rpow hr.ne'] using ht_lim.abs.rpow_const (Or.inr hr.le)
  refine tendstoInMean_of_ae_bound_mul ρ r hc_lim (integrable_const (K ^ r)) fun n ↦
    ae_of_all _ fun ω ↦ ?_
  have hdiff_eq :
      ((t n)⁻¹ : 𝕜) • (D.mul (cfcTensor f (A ω + (t n : 𝕜) • X)) - (cfcTensor f (A ω)).mul D) -
        quasiDirectionalDeriv f D (A ω) X =
      doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω + (t n : 𝕜) • X) (D.mul X) -
        doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω) (D.mul X) := by
    rw [quasiDirectionalDeriv_eq_doubleTensorIntegral (hf.of_le (by norm_num)) (hA ω) hX
      (hcomm ω), mul_cfcTensor_sub_cfcTensor_mul f ((hA ω).add (hX.smul_real (t n))) (hA ω) D,
      _root_.BipartiteTensor.mul_add, _root_.BipartiteTensor.mul_smul, hcomm ω,
      add_sub_cancel_left, doubleTensorIntegral_smul_left, smul_smul,
      inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (ht_ne n)), one_smul]
  have hnorm_le :
      tensorNorm ρ (((t n)⁻¹ : 𝕜) •
        (D.mul (cfcTensor f (A ω + (t n : 𝕜) • X)) - (cfcTensor f (A ω)).mul D) -
        quasiDirectionalDeriv f D (A ω) X) ≤ |t n| * K := by
    rw [hdiff_eq]
    have h1 := norm_doubleTensorIntegral_sub_doubleTensorIntegral_le ρ hf hM
      (hA ω) (hA ω) ((hA ω).add (hX.smul_real (t n))) (hA ω) (D.mul X)
    rw [sub_self, tensorNorm_zero, zero_add, add_sub_cancel_left, tensorNorm_smul,
      RCLike.norm_ofReal] at h1
    exact h1.trans_eq (by dsimp only [K]; ring)
  calc
    tensorNorm ρ (((t n)⁻¹ : 𝕜) •
        (D.mul (cfcTensor f (A ω + (t n : 𝕜) • X)) - (cfcTensor f (A ω)).mul D) -
        quasiDirectionalDeriv f D (A ω) X) ^ r
        ≤ (|t n| * K) ^ r := _root_.Real.rpow_le_rpow (tensorNorm_nonneg ρ _) hnorm_le hr.le
    _ = |t n| ^ r * K ^ r := _root_.Real.mul_rpow (abs_nonneg _) hK0

private lemma prob_tensorNorm_doubleTensorIntegral_dividedDiff₁_diag_ge_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hA : ∀ ω, (A ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ tensorNorm ρ (A ω)) μ)
    (Z : BipartiteTensor 𝕜 I I) {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω) Z)} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ Z / θ) *
        (|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ) := by
  have hf1 : Differentiable ℝ f := (hf.of_le (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg_meas : Measurable
      (fun ω ↦ tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω) Z)) :=
    (measurable_tensorNorm ρ).comp ((measurable_doubleTensorIntegral (ψ := dividedDiff₁ f)
      (measurable_dividedDiff₁ hf1)).comp (hA_meas.prodMk (hA_meas.prodMk measurable_const)))
  have hdom_int : Integrable (fun ω ↦ (Fintype.card (MultiIdx N I) : ℝ) ^ 2 *
      (|deriv f 0| + 2 * M * tensorNorm ρ (A ω)) * tensorNorm ρ Z) μ :=
    (((integrable_const |deriv f 0|).add (hInt.const_mul (2 * M))).const_mul _).mul_const _
  have hae : ∀ᵐ ω ∂μ,
      tensorNorm ρ (doubleTensorIntegral (dividedDiff₁ f) (A ω) (A ω) Z) ≤
        (Fintype.card (MultiIdx N I) : ℝ) ^ 2 *
          (|deriv f 0| + 2 * M * tensorNorm ρ (A ω)) * tensorNorm ρ Z :=
    ae_of_all _ fun ω ↦
      (norm_doubleTensorIntegral_dividedDiff₁_le_linear ρ hf hM (hA ω) (hA ω) Z).trans_eq
        (by ring)
  have hle := prob_ge_le_of_integral_le hg_meas (fun ω ↦ tensorNorm_nonneg ρ _) hdom_int hae hθ
  have hint_eq : (∫ ω, (Fintype.card (MultiIdx N I) : ℝ) ^ 2 *
      (|deriv f 0| + 2 * M * tensorNorm ρ (A ω)) * tensorNorm ρ Z ∂μ) / θ =
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ Z / θ) *
        (|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ) := by
    rw [integral_mul_const, integral_const_mul,
      integral_add (integrable_const |deriv f 0|) (hInt.const_mul (2 * M)),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, _root_.one_mul,
      integral_const_mul]
    ring
  exact hle.trans_eq hint_eq

/-- Tail probability bound for random directional Fréchet derivatives
`directionalDeriv f (A ω) X`:
`μ.real {ω | θ ≤ tensorNorm ρ (directionalDeriv f (A ω) X)} ≤`
`((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ X / θ) *`
`(|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ)`. -/
theorem prob_tensorNorm_directionalDeriv_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hA : ∀ ω, (A ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ tensorNorm ρ (A ω)) μ)
    {X : BipartiteTensor 𝕜 I I} (hX : X.IsHermitian) {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (directionalDeriv f (A ω) X)} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ X / θ) *
        (|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ) := by
  simp_rw [directionalDeriv_eq_doubleTensorIntegral (hf.of_le (by norm_num)) (hA _) hX]
  exact prob_tensorNorm_doubleTensorIntegral_dividedDiff₁_diag_ge_le ρ hf hM hA_meas hA hInt X hθ

/-- Tail probability bound for random quasi-commutator directional derivatives
`quasiDirectionalDeriv f D (A ω) X`:
`μ.real {ω | θ ≤ tensorNorm ρ (quasiDirectionalDeriv f D (A ω) X)} ≤`
`((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ (D.mul X) / θ) *`
`(|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ)`. -/
theorem prob_tensorNorm_quasiDirectionalDeriv_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ρ : TensorSeminorm 𝕜 I I) [IsNormalizedTensorNorm ρ]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ} (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M)
    {A : Ω → BipartiteTensor 𝕜 I I} (hA_meas : Measurable A) (hA : ∀ ω, (A ω).IsHermitian)
    (hInt : Integrable (fun ω ↦ tensorNorm ρ (A ω)) μ)
    (D : BipartiteTensor 𝕜 I I) {X : BipartiteTensor 𝕜 I I} (hX : X.IsHermitian)
    (hcomm : ∀ ω, D.mul (A ω) = (A ω).mul D) {θ : ℝ} (hθ : 0 < θ) :
    μ.real {ω | θ ≤ tensorNorm ρ (quasiDirectionalDeriv f D (A ω) X)} ≤
      ((Fintype.card (MultiIdx N I) : ℝ) ^ 2 * tensorNorm ρ (D.mul X) / θ) *
        (|deriv f 0| + 2 * M * ∫ ω, tensorNorm ρ (A ω) ∂μ) := by
  simp_rw [quasiDirectionalDeriv_eq_doubleTensorIntegral (hf.of_le (by norm_num)) (hA _) hX
    (hcomm _)]
  exact prob_tensorNorm_doubleTensorIntegral_dividedDiff₁_diag_ge_le ρ hf hM hA_meas hA hInt
    (D.mul X) hθ

end MeanConvergence

end PaperLib.BipartiteTensor
