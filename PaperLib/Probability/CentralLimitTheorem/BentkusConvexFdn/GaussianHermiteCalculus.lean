module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothingCore1
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Convolution and Hermite Derivative Calculus

Gaussian smoothing and Hermite derivative calculus in `EuclideanSpace ℝ (Fin d)` for Stein and
Ornstein–Uhlenbeck interpolation of bounded `C^{1,1}` test functions, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `gaussSmooth`, `gaussSmoothHess`, `hermite3Mixed`, `gaussSmoothThird`.

## Main results

* `integral_abs_gaussianReal_le`, `integral_abs_inner_stdGaussian_le`,
  `integral_pow_six_gaussianReal`, `integral_abs_hermite3Mixed_le`.
* `hasDerivAt_gaussSmooth_first`, `integral_inner_grad_eq_hermite1`,
  `hasDerivAt_gaussSmooth_grad`, `gaussSmoothHess_diag_eq_hermite2`,
  `hasDerivAt_gaussSmoothHess_diag`.
* `map_add_smul_multivariateGaussian_stdGaussian`,
  `integral_multivariateGaussian_gaussSmoothThird_le`.
* `abs_integral_gaussSmoothThird_sub_le`, `abs_integral_gaussSmoothHess_sub_le_of_lip_shell`.

## References

* V. Bentkus (2003), *On the dependence of the Berry–Esseen bound on dimension*,
  J. Statist. Plann. Inference 113(2), 385–402, DOI `10.1016/s0378-3758(02)00094-0`.
* M. Raič (2019), *A multivariate Berry–Esseen theorem with explicit constants*,
  Bernoulli 25(4A), 2824–2853, DOI `10.3150/18-bej1072`.
* R. N. Bhattacharya and R. Ranga Rao (2010), *Normal Approximation and Asymptotic Expansions*,
  SIAM, DOI `10.1137/1.9780898719895`.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianHermiteCalculus

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix MatrixOrder
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing

/-! ### Section 1: Definitions -/

/-- Gaussian smoothing of `φ` at scale `σ` evaluated at `y`. -/
@[expose] noncomputable def gaussSmooth {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, φ (y + σ • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Smoothed Hessian bilinear form associated to a vector field `g` at scale `σ`. -/
@[expose] noncomputable def gaussSmoothHess {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (y v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ⁻¹ * ∫ z, ⟪g (y + σ • z), v⟫_ℝ * ⟪z, w⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Mixed third-order probabilists' Hermite kernel `H_3(z; u, v)`. -/
@[expose] noncomputable def hermite3Mixed {d : ℕ} (z u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪z, u⟫_ℝ * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) - 2 * ⟪u, v⟫_ℝ * ⟪z, v⟫_ℝ

/-- Smoothed mixed third derivative associated to `φ` at scale `σ`. -/
@[expose] noncomputable def gaussSmoothThird {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (y u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ⁻¹ ^ 3 * ∫ z, φ (y + σ • z) * hermite3Mixed z u v
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The mixed third-order Hermite kernel vanishes when its first direction `u` is zero. -/
@[simp] theorem hermite3Mixed_zero_left {d : ℕ} (z v : EuclideanSpace ℝ (Fin d)) :
    hermite3Mixed z 0 v = 0 := by simp [hermite3Mixed]

/-- The mixed third-order Hermite kernel vanishes when its second direction `v` is zero. -/
@[simp] theorem hermite3Mixed_zero_right {d : ℕ} (z u : EuclideanSpace ℝ (Fin d)) :
    hermite3Mixed z u 0 = 0 := by simp [hermite3Mixed]

/-! ### Section 2: One-Dimensional Gaussian Moments and Hermite `L^1` Bounds -/

private lemma orthSplit_fst {d : ℕ} (e z : EuclideanSpace ℝ (Fin d)) :
    (orthSplit e z).1 = ⟪z, e⟫_ℝ := rfl

private lemma orthSplit_snd {d : ℕ} (e z : EuclideanSpace ℝ (Fin d)) :
    (orthSplit e z).2 = (ℝ ∙ e)ᗮ.orthogonalProjectionOnto z := rfl

private lemma integral_gaussianReal_eq (f : ℝ → ℝ) :
    ∫ t : ℝ, f t ∂(gaussianReal 0 1) = ∫ t : ℝ, f t * gaussianPDFReal 0 1 t := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun t => by
    dsimp only; rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t),
      smul_eq_mul, mul_comm])

private lemma integrable_gaussianReal_of_pdf {P : ℝ → ℝ}
    (hP : Integrable (fun t => P t * gaussianPDFReal 0 1 t) volume) :
    Integrable P (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  exact hP.congr (ae_of_all _ fun t => by
    dsimp only
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), mul_comm])

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k) (gaussianReal 0 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_rpow
      (by exact_mod_cast hk) ENNReal.coe_ne_top).mono' (by fun_prop)
      (ae_of_all _ fun t => by simp [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast])

private lemma stdGaussian_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    (stdGaussian E).map (fun z => ⟪z, v⟫_ℝ) = gaussianReal 0 (⟨‖v‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
  set var : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg _⟩
  have hmeas : Measurable (fun z : E => ⟪z, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have : IsProbabilityMeasure ((stdGaussian E).map (fun z => ⟪z, v⟫_ℝ)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_gaussianReal]
  have hchar := charFun_stdGaussian (E := E) (t • v); rw [charFun_apply] at hchar
  rw [show (fun x : E => Complex.exp (↑⟪⟪x, v⟫_ℝ, t⟫_ℝ * Complex.I)) =
      fun x : E => Complex.exp (↑⟪x, t • v⟫_ℝ * Complex.I) from
    funext fun x => by simp [real_inner_smul_right, mul_comm], hchar]
  simp only [Complex.ofReal_zero, norm_smul, Real.norm_eq_abs, Complex.ofReal_mul]; congr 1
  have hv : (var : ℝ) = ‖v‖ ^ 2 := rfl
  rw [hv, mul_pow, ← Complex.ofReal_pow, sq_abs]; push_cast; ring

private lemma integral_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    ∫ z, ⟪z, v⟫_ℝ ∂(stdGaussian E) = 0 := by
  set var : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg _⟩
  have h := integral_map (μ := stdGaussian E) (φ := fun z : E => ⟪z, v⟫_ℝ)
    (continuous_id.inner continuous_const).measurable.aemeasurable (f := id)
    measurable_id.aestronglyMeasurable
  rw [stdGaussian_map_inner v] at h
  change ∫ y : ℝ, y ∂(gaussianReal 0 var) = ∫ x : E, ⟪x, v⟫_ℝ ∂(stdGaussian E) at h
  rw [← h]; exact integral_id_gaussianReal

private lemma integral_inner_sq_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    ∫ z, ⟪z, v⟫_ℝ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  set var : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg _⟩
  have h := integral_map (μ := stdGaussian E) (φ := fun z : E => ⟪z, v⟫_ℝ)
    (continuous_id.inner continuous_const).measurable.aemeasurable (f := fun t : ℝ => t ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable
  rw [stdGaussian_map_inner v] at h
  have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := var) (2 : ℝ≥0))
  simp only [Pi.pow_apply, id_eq] at hv
  rw [variance_id_gaussianReal, integral_id_gaussianReal] at hv
  have hv' : (var : ℝ) = ‖v‖ ^ 2 := rfl; rw [hv', zero_pow (by norm_num), sub_zero] at hv
  change ∫ y : ℝ, y ^ 2 ∂(gaussianReal 0 var) = ∫ x : E, ⟪x, v⟫_ℝ ^ 2 ∂(stdGaussian E) at h
  rw [← h, ← hv]

private lemma memLp_inner_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) (p : ℝ≥0) :
    MemLp (fun z => ⟪z, v⟫_ℝ) (p : ℝ≥0∞) (stdGaussian E) := by
  set var : ℝ≥0 := ⟨‖v‖ ^ 2, sq_nonneg _⟩
  have h := memLp_id_gaussianReal (μ := 0) (v := var) p; rw [← stdGaussian_map_inner v] at h
  exact (memLp_map_measure_iff h.aestronglyMeasurable
    (continuous_id.inner continuous_const).measurable.aemeasurable).mp h

private lemma orthDecomp_inner {d : ℕ} {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ +
      ⟪(ℝ ∙ e)ᗮ.orthogonalProjectionOnto x, (ℝ ∙ e)ᗮ.orthogonalProjectionOnto y⟫_ℝ ∧
    ‖y‖ ^ 2 = ⟪y, e⟫_ℝ ^ 2 + ‖(ℝ ∙ e)ᗮ.orthogonalProjectionOnto y‖ ^ 2 := by
  have horth : ∀ (a : ℝ) (w : (ℝ ∙ e)ᗮ), ⟪a • e, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
    fun a w => by rw [inner_smul_left, w.2 e (Submodule.mem_span_singleton_self e), mul_zero]
  have horth2 : ∀ (a : ℝ) (w : (ℝ ∙ e)ᗮ), ⟪(w : EuclideanSpace ℝ (Fin d)), a • e⟫_ℝ = 0 :=
    fun a w => by rw [real_inner_comm, horth]
  have hx := eq_inner_smul_add_orthProj he x; have hy := eq_inner_smul_add_orthProj he y
  constructor
  · conv_lhs => rw [hx, hy]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth2, add_zero, zero_add,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he]
    simp only [RCLike.conj_to_real, one_pow, mul_one]; rfl
  · conv_lhs => rw [hy]
    rw [norm_add_sq_real, horth, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]; simp

/-- The first absolute moment of the standard one-dimensional Gaussian distribution is at most
`4 / 5`. -/
theorem integral_abs_gaussianReal_le :
    ∫ t : ℝ, |t| ∂(gaussianReal 0 1) ≤ 4 / 5 := by
  rw [integral_gaussianReal_eq]
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := fun t => by
    simp [gaussianPDFReal_def]
  have hint_all : Integrable (fun t : ℝ => |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2))) volume := by
    simpa [hpdf] using integrable_poly_mul_gaussianPDFReal (fun t => |t|)
      continuous_abs.measurable 1 fun v => by
        rw [abs_abs]; nlinarith [sq_nonneg (|v| - 1), sq_abs v, sq_nonneg (v ^ 2 - 1)]
  simp_rw [hpdf]
  have hint_pos : IntegrableOn (fun t : ℝ => t * exp (-t ^ 2 / 2)) (Ioi 0) volume := by
    refine ((hint_all.integrableOn (s := Ioi (0 : ℝ))).const_mul (√(2 * π))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    dsimp only; rw [abs_of_pos ht]; field_simp
  have hIoi : ∫ t in Ioi (0 : ℝ), t * exp (-t ^ 2 / 2) = 1 := by
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s => -exp (-s ^ 2 / 2)) (t * exp (-t ^ 2 / 2)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
      convert h1.exp.neg using 1; ring
    have htop : Tendsto (fun s : ℝ => -exp (-s ^ 2 / 2)) atTop (𝓝 0) := by
      have h1 := tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
      have h2 := h1.atBot_div_const (by norm_num : (0 : ℝ) < 2)
      simpa [neg_div] using (tendsto_exp_atBot.comp h2).neg
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_pos htop
  have hwhole : ∫ t : ℝ, |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2)) = 2 * (√(2 * π))⁻¹ := by
    have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint_all
    rw [compl_Iic] at hsplit; rw [← hsplit]
    have hleft : ∫ t in Iic (0 : ℝ), |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2)) =
        ∫ t in Ioi (0 : ℝ), |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2)) := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hneg := integral_map (μ := (volume : Measure ℝ)) (φ := Neg.neg)
        hmp.measurable.aemeasurable (f := (Iio (0 : ℝ)).indicator
          (fun t : ℝ => |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2))))
        ((continuous_abs.measurable.mul (by fun_prop)).indicator measurableSet_Iio
          |>.aestronglyMeasurable)
      rw [hmp.map_eq] at hneg; rw [hneg]
      congr 1; ext t; by_cases ht : (0 : ℝ) < t
      · simp [Set.indicator, ht, neg_lt_zero.mpr ht]
      · simp [Set.indicator, ht, not_lt.mpr (neg_nonneg.mpr (not_lt.mp ht))]
    rw [hleft, ← two_mul, show ∫ t in Ioi (0 : ℝ), |t| * ((√(2 * π))⁻¹ * exp (-t ^ 2 / 2)) =
        (√(2 * π))⁻¹ * ∫ t in Ioi (0 : ℝ), t * exp (-t ^ 2 / 2) by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]; ring,
      hIoi, mul_one]
  rw [hwhole]
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hsq : (2 * (√(2 * π))⁻¹) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      show (2 : ℝ) ^ 2 * (2 * π)⁻¹ = 4 / (2 * π) by ring, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [sq_nonneg (2 * (√(2 * π))⁻¹ - 4 / 5), show (0 : ℝ) ≤ 2 * (√(2 * π))⁻¹ by positivity]

/-- For every `w ∈ ℝ^d`, `∫ z, |⟪z, w⟫| ∂γ_d ≤ (4 / 5) * ‖w‖`. -/
theorem integral_abs_inner_stdGaussian_le {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ∫ z, |⟪z, w⟫_ℝ| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ (4 / 5) * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set e : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hwn.ne']
    have hmp := measurePreserving_orthSplit he
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d), |⟪z, w⟫_ℝ| = ‖w‖ * |(orthSplit e z).1| from
      fun z => by rw [orthSplit_fst]; simp [e, inner_smul_right, abs_mul, ← mul_assoc,
        mul_inv_cancel₀ hwn.ne'], integral_const_mul]
    have hm : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ => |p.1|) :=
      (continuous_abs.comp continuous_fst).measurable
    have hmap := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (φ := orthSplit e)
      hmp.measurable.aemeasurable (f := fun p : ℝ × (ℝ ∙ e)ᗮ => |p.1|) hm.aestronglyMeasurable
    have hint : Integrable (fun p : ℝ × (ℝ ∙ e)ᗮ => |p.1|)
        ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) := by
      simpa using (((memLp_id_gaussianReal (1 : ℝ≥0)).integrable le_rfl).abs).comp_fst
        (stdGaussian (ℝ ∙ e)ᗮ)
    rw [← hmap, hmp.map_eq, integral_prod _ hint]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [mul_le_mul_of_nonneg_left integral_abs_gaussianReal_le hwn.le]

/-- The sixth moment of the standard one-dimensional Gaussian distribution is `15`. -/
theorem integral_pow_six_gaussianReal :
    ∫ t : ℝ, t ^ 6 ∂(gaussianReal 0 1) = 15 := by
  rw [integral_gaussianReal_eq]
  have hpdf : ∀ t, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := fun _ => by
    simp [gaussianPDFReal_def]
  let F : ℝ → ℝ := fun s => -(s ^ 5 + 5 * s ^ 3 + 15 * s) * exp (-s ^ 2 / 2)
  have hdom_poly : ∀ (q : ℝ → ℝ), (∀ t, |q t| ≤ 10000 * (1 + (1 / 12 : ℝ) * t ^ 2) ^ 3) →
      ∀ t, ‖q t * exp (-t ^ 2 / 2)‖ ≤ 10000 * exp (-(1 / 4 : ℝ) * t ^ 2) := fun q hq t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : 1 + (1 / 12 : ℝ) * t ^ 2 ≤ exp ((1 / 12 : ℝ) * t ^ 2) := by
      linarith [add_one_le_exp ((1 / 12 : ℝ) * t ^ 2)]
    have h3 : (1 + (1 / 12 : ℝ) * t ^ 2) ^ 3 ≤ exp ((1 / 4 : ℝ) * t ^ 2) :=
      (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
    calc |q t| * exp (-t ^ 2 / 2) ≤ 10000 * exp ((1 / 4 : ℝ) * t ^ 2) * exp (-t ^ 2 / 2) := by
          nlinarith [hq t, exp_pos (-t ^ 2 / 2)]
      _ = 10000 * exp (-(1 / 4 : ℝ) * t ^ 2) := by rw [mul_assoc, ← exp_add]; congr 2; ring
  have hint6 : Integrable (fun t : ℝ => (t ^ 6 - 15) * exp (-t ^ 2 / 2)) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 10000).mono'
      (by fun_prop) (ae_of_all _ (hdom_poly _ fun t => by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3)]))
  have hderiv : ∀ t : ℝ, HasDerivAt F ((t ^ 6 - 15) * exp (-t ^ 2 / 2)) t := fun t => by
    have hp : HasDerivAt (fun s : ℝ => -(s ^ 5 + 5 * s ^ 3 + 15 * s))
        (-(5 * t ^ 4 + 15 * t ^ 2 + 15)) t :=
      (((hasDerivAt_pow 5 t).add ((hasDerivAt_pow 3 t).const_mul 5)).add
        ((hasDerivAt_id t).const_mul 15)).neg.congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have he : HasDerivAt (fun s : ℝ => exp (-s ^ 2 / 2)) (-t * exp (-t ^ 2 / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
      convert h1.exp using 1; ring
    convert hp.mul he using 1; ring
  have hlim_top : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm (hdom_poly (fun s => -(s ^ 5 + 5 * s ^ 3 + 15 * s)) fun s => by
      rw [abs_neg, abs_le]; constructor <;> nlinarith [sq_nonneg s, sq_nonneg (s - 1),
        sq_nonneg (s + 1), sq_nonneg (s ^ 2 - 1), sq_nonneg (s ^ 3 - 1), sq_nonneg (s ^ 3 + 1)])
      (by
        have hsq := (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
          (by norm_num : -(1 / 4 : ℝ) < 0)
        simpa using (tendsto_exp_atBot.comp hsq).const_mul (10000 : ℝ))
  have hlim_bot : Tendsto F atBot (𝓝 0) := by
    rw [show F = fun s => -(F (-s)) from funext fun _ => by dsimp [F]; rw [neg_sq]; ring]
    simpa using (hlim_top.comp tendsto_neg_atBot_atTop).neg
  have hzero : ∫ t : ℝ, (t ^ 6 - 15) * exp (-t ^ 2 / 2) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint6 hlim_bot hlim_top
  have h1 : ∫ t : ℝ, gaussianPDFReal 0 1 t = 1 := by
    have h := integral_gaussianReal_eq (fun _ => (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, one_mul] at h; exact h.symm
  have hint6_pdf : Integrable (fun t : ℝ => (t ^ 6 - 15) * gaussianPDFReal 0 1 t) volume :=
    (hint6.const_mul (√(2 * π))⁻¹).congr (ae_of_all _ fun t => by dsimp only; rw [hpdf]; ring)
  rw [show ∫ t : ℝ, t ^ 6 * gaussianPDFReal 0 1 t =
      (∫ t : ℝ, (t ^ 6 - 15) * gaussianPDFReal 0 1 t) + ∫ t : ℝ, 15 * gaussianPDFReal 0 1 t by
      rw [← integral_add hint6_pdf ((integrable_gaussianPDFReal 0 1).const_mul 15)]
      congr 1; ext t; ring,
    show ∫ t : ℝ, (t ^ 6 - 15) * gaussianPDFReal 0 1 t = 0 by
      rw [show (fun t : ℝ => (t ^ 6 - 15) * gaussianPDFReal 0 1 t) =
          fun t => (√(2 * π))⁻¹ * ((t ^ 6 - 15) * exp (-t ^ 2 / 2)) from
        funext fun t => by rw [hpdf]; ring, integral_const_mul, hzero, mul_zero],
    zero_add, integral_const_mul, h1, mul_one]

private lemma memLp_two_hermite3Mixed {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z => hermite3Mixed z u v) 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : ENNReal.HolderTriple 6 6 3 := ⟨by
    rw [← ENNReal.coe_ofNat (n := 6), ← ENNReal.coe_ofNat (n := 3),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1; norm_num⟩
  have : ENNReal.HolderTriple 6 3 2 := ⟨by
    rw [← ENNReal.coe_ofNat (n := 6), ← ENNReal.coe_ofNat (n := 3), ← ENNReal.coe_ofNat (n := 2),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
    congr 1; norm_num⟩
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hu : MemLp (fun z => ⟪z, u⟫_ℝ) 6 γ := by simpa using memLp_inner_stdGaussian u 6
  have hv : MemLp (fun z => ⟪z, v⟫_ℝ) 6 γ := by simpa using memLp_inner_stdGaussian v 6
  have hv2 : MemLp (fun z => ⟪z, v⟫_ℝ ^ 2) 3 γ := by
    simpa [Pi.mul_def, sq] using hv.mul hv (p := 6) (q := 6) (r := 3)
  have h1 : MemLp (fun z => ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ ^ 2) 2 γ := by
    simpa [Pi.mul_def] using hu.mul hv2 (p := 6) (q := 3) (r := 2)
  exact ((h1.sub ((hu.mono_exponent (by norm_num)).mul_const (‖v‖ ^ 2))).sub
    ((hv.mono_exponent (by norm_num)).const_mul (2 * ⟪u, v⟫_ℝ))).ae_eq
      (ae_of_all _ fun z => by dsimp only [hermite3Mixed, Pi.sub_apply]; ring)

/-- `L^1` bound for the mixed third-order probabilists' Hermite kernel under `stdGaussian`:
`∫ z, |hermite3Mixed z u v| ∂γ_d ≤ √6 * ‖u‖ * ‖v‖ ^ 2`. -/
theorem integral_abs_hermite3Mixed_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, |hermite3Mixed z u v| ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      √6 * ‖u‖ * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [hermite3Mixed]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set e : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
    set α : ℝ := ⟪u, e⟫_ℝ
    set u_perp : (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto u
    have hu_norm_sq : ‖u‖ ^ 2 = α ^ 2 + ‖u_perp‖ ^ 2 := (orthDecomp_inner he u u).2
    have hmp := measurePreserving_orthSplit he
    let f : ℝ × (ℝ ∙ e)ᗮ → ℝ := fun p =>
      ‖v‖ ^ 2 * (α * (p.1 ^ 3 - 3 * p.1) + ⟪p.2, u_perp⟫_ℝ * (p.1 ^ 2 - 1))
    have hcomp : ∀ z : EuclideanSpace ℝ (Fin d),
        hermite3Mixed z u v = f (orthSplit e z) := fun z => by
      have hzv : ⟪z, v⟫_ℝ = ‖v‖ * (orthSplit e z).1 := by
        conv_lhs => rw [hv_eq]
        rw [inner_smul_right]; rfl
      have huv : ⟪u, v⟫_ℝ = ‖v‖ * α := by
        conv_lhs => rw [hv_eq]
        rw [inner_smul_right]
      have hzu : ⟪z, u⟫_ℝ = α * (orthSplit e z).1 + ⟪(orthSplit e z).2, u_perp⟫_ℝ := by
        rw [orthSplit_fst, orthSplit_snd]
        simpa [α, u_perp, mul_comm] using (orthDecomp_inner he z u).1
      dsimp only [hermite3Mixed, f]; rw [hzv, huv, hzu]; ring
    have hsq_eq : ∫ z, hermite3Mixed z u v ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
        ‖v‖ ^ 4 * (6 * α ^ 2 + 2 * ‖u_perp‖ ^ 2) := by
      simp_rw [hcomp]
      have hf2m : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ => f p ^ 2) := by dsimp only [f]; fun_prop
      rw [← integral_map hmp.measurable.aemeasurable hf2m.aestronglyMeasurable, hmp.map_eq]
      have hp := integrable_pow_gaussianReal
      have hw6 : Integrable (fun w : ℝ => (w ^ 3 - 3 * w) ^ 2) (gaussianReal 0 1) :=
        (((hp 6).sub ((hp 4).const_mul 6)).add ((hp 2).const_mul 9)).congr
          (ae_of_all _ fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hw5 : Integrable (fun w : ℝ => (w ^ 3 - 3 * w) * (w ^ 2 - 1)) (gaussianReal 0 1) :=
        (((hp 5).sub ((hp 3).const_mul 4)).add ((hp 1).const_mul 3)).congr
          (ae_of_all _ fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hw4 : Integrable (fun w : ℝ => (w ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
        (((hp 4).sub ((hp 2).const_mul 2)).add (integrable_const 1)).congr
          (ae_of_all _ fun _ => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hy1 := (memLp_inner_stdGaussian u_perp 1).integrable le_rfl
      have hy2 : Integrable (fun y : (ℝ ∙ e)ᗮ => ⟪y, u_perp⟫_ℝ ^ 2) (stdGaussian (ℝ ∙ e)ᗮ) := by
        have hm2 : MemLp (fun y : (ℝ ∙ e)ᗮ => ⟪y, u_perp⟫_ℝ) 2 (stdGaussian (ℝ ∙ e)ᗮ) := by
          simpa using memLp_inner_stdGaussian u_perp 2
        simpa [Pi.mul_def, sq] using hm2.integrable_mul hm2
      have ht1 := (hw6.mul_prod (integrable_const (1 : ℝ) (μ := stdGaussian (ℝ ∙ e)ᗮ))).const_mul
        (‖v‖ ^ 4 * α ^ 2)
      have ht2 := (hw5.mul_prod hy1).const_mul (2 * ‖v‖ ^ 4 * α)
      have ht3 := (hw4.mul_prod hy2).const_mul (‖v‖ ^ 4)
      have ht12 : Integrable (fun p : ℝ × (ℝ ∙ e)ᗮ =>
          (‖v‖ ^ 4 * α ^ 2) * ((p.1 ^ 3 - 3 * p.1) ^ 2 * (1 : ℝ)) +
          (2 * ‖v‖ ^ 4 * α) * (((p.1 ^ 3 - 3 * p.1) * (p.1 ^ 2 - 1)) * ⟪p.2, u_perp⟫_ℝ))
          ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) := ht1.add ht2
      rw [show (fun p : ℝ × (ℝ ∙ e)ᗮ => f p ^ 2) = fun p =>
          ((‖v‖ ^ 4 * α ^ 2) * ((p.1 ^ 3 - 3 * p.1) ^ 2 * (1 : ℝ)) +
          (2 * ‖v‖ ^ 4 * α) * (((p.1 ^ 3 - 3 * p.1) * (p.1 ^ 2 - 1)) * ⟪p.2, u_perp⟫_ℝ)) +
          ‖v‖ ^ 4 * ((p.1 ^ 2 - 1) ^ 2 * ⟪p.2, u_perp⟫_ℝ ^ 2) from funext fun _ => by
            dsimp [f]; ring,
        integral_add ht12 ht3, integral_add ht1 ht2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_prod_mul (f := fun w : ℝ => (w ^ 3 - 3 * w) ^ 2)
          (g := fun _ : (ℝ ∙ e)ᗮ => (1 : ℝ)),
        integral_prod_mul (f := fun w : ℝ => (w ^ 3 - 3 * w) * (w ^ 2 - 1))
          (g := fun y : (ℝ ∙ e)ᗮ => ⟪y, u_perp⟫_ℝ),
        integral_prod_mul (f := fun w : ℝ => (w ^ 2 - 1) ^ 2)
          (g := fun y : (ℝ ∙ e)ᗮ => ⟪y, u_perp⟫_ℝ ^ 2),
        integral_inner_stdGaussian u_perp, integral_inner_sq_stdGaussian u_perp,
        show ∫ w : ℝ, (w ^ 3 - 3 * w) ^ 2 ∂(gaussianReal 0 1) = 6 by
          have h64 : Integrable (fun w : ℝ => w ^ 6 - 6 * w ^ 4) (gaussianReal 0 1) :=
            (hp 6).sub ((hp 4).const_mul 6)
          rw [show (fun w : ℝ => (w ^ 3 - 3 * w) ^ 2) = fun w => w ^ 6 - 6 * w ^ 4 + 9 * w ^ 2 from
            funext fun _ => by ring, integral_add h64 ((hp 2).const_mul 9),
            integral_sub (hp 6) ((hp 4).const_mul 6), integral_const_mul, integral_const_mul,
            integral_pow_six_gaussianReal, integral_pow_four_gaussianReal,
            integral_sq_gaussianReal]; ring,
        show ∫ w : ℝ, (w ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) = 2 by
          have h42 : Integrable (fun w : ℝ => w ^ 4 - 2 * w ^ 2) (gaussianReal 0 1) :=
            (hp 4).sub ((hp 2).const_mul 2)
          rw [show (fun w : ℝ => (w ^ 2 - 1) ^ 2) = fun w => w ^ 4 - 2 * w ^ 2 + 1 from
            funext fun _ => by ring, integral_add h42 (integrable_const 1),
            integral_sub (hp 4) ((hp 2).const_mul 2), integral_const_mul,
            integral_pow_four_gaussianReal, integral_sq_gaussianReal]
          simp only [integral_const, probReal_univ, one_smul]; ring]
      simp only [integral_const, probReal_univ, one_smul]; ring
    have hsq_le : ∫ z, hermite3Mixed z u v ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        6 * ‖u‖ ^ 2 * ‖v‖ ^ 4 := by
      rw [hsq_eq, hu_norm_sq]; nlinarith [sq_nonneg ‖u_perp‖, sq_nonneg (‖v‖ ^ 2)]
    have hcs : (∫ z, |hermite3Mixed z u v| ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) ^ 2 ≤
        ∫ z, hermite3Mixed z u v ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hvar : 0 ≤ Var[|fun z => hermite3Mixed z u v|;
          stdGaussian (EuclideanSpace ℝ (Fin d))] := variance_nonneg _ _
      rw [variance_eq_sub (memLp_two_hermite3Mixed u v).abs] at hvar
      simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hvar; linarith
    have hrhs_sq : (√6 * ‖u‖ * ‖v‖ ^ 2) ^ 2 = 6 * ‖u‖ ^ 2 * ‖v‖ ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    nlinarith [sq_nonneg ((∫ z, |hermite3Mixed z u v| ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) -
      √6 * ‖u‖ * ‖v‖ ^ 2), show (0 : ℝ) ≤ √6 * ‖u‖ * ‖v‖ ^ 2 by positivity,
      integral_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
        fun z => abs_nonneg (hermite3Mixed z u v)]

/-! ### Section 3: Gaussian Integration by Parts and Directional Derivatives -/

private lemma shift_pdf_poly_dom (a₀ w b : ℝ) (hb : b ∈ Metric.ball a₀ 1) :
    ‖(w - b) * gaussianPDFReal 0 1 (w - b)‖ ≤
      (√(2 * π))⁻¹ * 32 * exp (1 / 2) * exp (-(1 / 8 : ℝ) * (w - a₀) ^ 2) ∧
    ‖((w - b) ^ 2 - 1) * gaussianPDFReal 0 1 (w - b)‖ ≤
      (√(2 * π))⁻¹ * 48 * exp (1 / 2) * exp (-(1 / 8 : ℝ) * (w - a₀) ^ 2) := by
  set u : ℝ := w - b; set v : ℝ := w - a₀
  have huv : |u - v| < 1 := by
    rw [show u - v = -(b - a₀) by dsimp [u, v]; ring, abs_neg]; simpa [Real.dist_eq] using hb
  have hexp : exp (-u ^ 2 / 2) ≤ exp (1 / 2) * exp (-(1 / 4 : ℝ) * v ^ 2) := by
    rw [← exp_add]; apply exp_le_exp.mpr
    have : (u - v) ^ 2 ≤ 1 := by nlinarith [sq_abs (u - v), abs_nonneg (u - v)]
    nlinarith [sq_nonneg (2 * u - v)]
  have hpoly_exp : (1 + (1 / 16 : ℝ) * v ^ 2) ^ 2 ≤ exp ((1 / 8 : ℝ) * v ^ 2) := by
    have h1 : 1 + (1 / 16 : ℝ) * v ^ 2 ≤ exp ((1 / 16 : ℝ) * v ^ 2) := by
      linarith [add_one_le_exp ((1 / 16 : ℝ) * v ^ 2)]
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
  have hu_le : |u| ≤ |v| + 1 := by
    have := abs_le.mp huv.le; rw [abs_le]; constructor <;> linarith [neg_abs_le v, le_abs_self v]
  have hpdf : gaussianPDFReal 0 1 u ≤
      (√(2 * π))⁻¹ * (exp (1 / 2) * exp (-(1 / 4 : ℝ) * v ^ 2)) := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]; gcongr
  have hcomb : ∀ C : ℝ, 0 ≤ C → ∀ q : ℝ, |q| ≤ C * (1 + (1 / 16 : ℝ) * v ^ 2) ^ 2 →
      ‖q * gaussianPDFReal 0 1 u‖ ≤
        (√(2 * π))⁻¹ * C * exp (1 / 2) * exp (-(1 / 8 : ℝ) * v ^ 2) := fun C hC q hq => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    have hmul := mul_le_mul (hq.trans (mul_le_mul_of_nonneg_left hpoly_exp hC)) hpdf
      (gaussianPDFReal_nonneg _ _ _) (by positivity)
    refine hmul.trans_eq ?_
    have hexp_comb : exp ((1 / 8 : ℝ) * v ^ 2) * exp (-(1 / 4 : ℝ) * v ^ 2) =
        exp (-(1 / 8 : ℝ) * v ^ 2) := by rw [← exp_add]; congr 1; ring
    rw [← hexp_comb]; ring
  refine ⟨hcomb 32 (by norm_num) u
      (by nlinarith [sq_nonneg (|v| - 1), sq_abs v, sq_nonneg (v ^ 2)]),
    hcomb 48 (by norm_num) (u ^ 2 - 1) ?_⟩
  have hu2 : u ^ 2 ≤ 2 * v ^ 2 + 2 := by
    nlinarith [sq_abs u, sq_abs v, sq_nonneg (|v| - 1), abs_nonneg u, abs_nonneg v]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg (v ^ 2)]

private lemma hasDerivAt_integral_shift_pdf {H P P' : ℝ → ℝ} {K C : ℝ} (a₀ : ℝ)
    (hH_meas : Measurable H) (hH_bdd : ∀ w, |H w| ≤ K)
    (hP_meas : Measurable P) (hP'_meas : Measurable P')
    (hP_int : Integrable (fun t => P t * gaussianPDFReal 0 1 t) volume)
    (hderiv : ∀ w b, HasDerivAt (fun s => P (w - s) * gaussianPDFReal 0 1 (w - s))
      (P' (w - b) * gaussianPDFReal 0 1 (w - b)) b)
    (hdom : ∀ b ∈ Metric.ball a₀ 1, ∀ w,
      ‖P' (w - b) * gaussianPDFReal 0 1 (w - b)‖ ≤ C * exp (-(1 / 8 : ℝ) * (w - a₀) ^ 2)) :
    HasDerivAt
      (fun b => ∫ w : ℝ, H w * (P (w - b) * gaussianPDFReal 0 1 (w - b)))
      (∫ w : ℝ, H w * (P' (w - a₀) * gaussianPDFReal 0 1 (w - a₀))) a₀ := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hH_bdd 0)
  have hm : ∀ (Q : ℝ → ℝ) (b : ℝ), Measurable Q →
      AEStronglyMeasurable (fun w => H w * (Q (w - b) * gaussianPDFReal 0 1 (w - b))) volume :=
    fun Q b hQ => (hH_meas.mul ((hQ.comp (measurable_id.sub measurable_const)).mul
      ((measurable_gaussianPDFReal 0 1).comp (measurable_id.sub measurable_const))))
      |>.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := a₀)
    (F := fun b w => H w * (P (w - b) * gaussianPDFReal 0 1 (w - b)))
    (F' := fun b w => H w * (P' (w - b) * gaussianPDFReal 0 1 (w - b)))
    (s := Metric.ball a₀ 1) (Metric.ball_mem_nhds a₀ zero_lt_one)
    (bound := fun w => K * C * exp (-(1 / 8 : ℝ) * (w - a₀) ^ 2))
    (Eventually.of_forall fun b => hm P b hP_meas)
    (((hP_int.comp_sub_right a₀).norm.const_mul K).mono' (hm P a₀ hP_meas) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hH_bdd w) (abs_nonneg _)))
    (hm P' a₀ hP'_meas) (ae_of_all _ fun w b hb => by
      rw [norm_mul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (hH_bdd w) (hdom b hb w) (norm_nonneg _) hK)
    (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right a₀).const_mul _)
    (ae_of_all _ fun w b _ => (hderiv w b).const_mul (H w))).2

private lemma integral_orthSplit_general {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B)
    (σ : ℝ) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (y : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {P : ℝ → ℝ} (hP_meas : Measurable P)
    (hP_int : Integrable (fun t => P t * gaussianPDFReal 0 1 t) volume)
    {ψ : (ℝ ∙ e)ᗮ → ℝ} (hψ_int : Integrable ψ (stdGaussian (ℝ ∙ e)ᗮ)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
        h (y + (b * σ) • e + σ • z) * (P ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ w : ℝ, (∫ z_perp : (ℝ ∙ e)ᗮ,
          h (y + σ • (w • e + (z_perp : EuclideanSpace ℝ (Fin d)))) * ψ z_perp
          ∂(stdGaussian (ℝ ∙ e)ᗮ)) * (P (w - b) * gaussianPDFReal 0 1 (w - b)) := by
  have hmp := measurePreserving_orthSplit he
  let F : ℝ × (ℝ ∙ e)ᗮ → ℝ := fun p =>
    h (y + (b * σ) • e + σ • (p.1 • e + (p.2 : EuclideanSpace ℝ (Fin d)))) * (P p.1 * ψ p.2)
  simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d),
      h (y + (b * σ) • e + σ • z) * (P ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z)) =
        F (orthSplit e z) from fun z => by
    dsimp only [F]; rw [orthSplit_fst, orthSplit_snd, ← eq_inner_smul_add_orthProj he z]]
  have hF_meas : AEStronglyMeasurable F ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) :=
    (hh_meas.comp (by fun_prop)).aestronglyMeasurable.mul
      ((hP_meas.comp measurable_fst).aestronglyMeasurable.mul hψ_int.aestronglyMeasurable.comp_snd)
  have hF_int : Integrable F ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ e)ᗮ)) :=
    (((integrable_gaussianReal_of_pdf hP_int).norm.mul_prod hψ_int.norm).const_mul B).mono'
      hF_meas (ae_of_all _ fun p => by
        dsimp only [F]; rw [norm_mul, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hh_bdd _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF_meas),
    hmp.map_eq, integral_prod _ hF_int, integral_gaussianReal_eq,
    show (fun t : ℝ => (∫ z_perp : (ℝ ∙ e)ᗮ, F (t, z_perp) ∂(stdGaussian (ℝ ∙ e)ᗮ)) *
        gaussianPDFReal 0 1 t) = fun t =>
        (∫ z_perp : (ℝ ∙ e)ᗮ, h (y + σ • ((t + b) • e + (z_perp : EuclideanSpace ℝ (Fin d)))) *
          ψ z_perp ∂(stdGaussian (ℝ ∙ e)ᗮ)) * (P t * gaussianPDFReal 0 1 t) from funext fun t => by
      have : ∀ z_perp : (ℝ ∙ e)ᗮ, F (t, z_perp) =
          P t * (h (y + σ • ((t + b) • e + (z_perp : EuclideanSpace ℝ (Fin d)))) * ψ z_perp) := by
        intro z_perp; dsimp only [F]
        rw [show y + (b * σ) • e + σ • (t • e + (z_perp : EuclideanSpace ℝ (Fin d))) =
            y + σ • ((t + b) • e + (z_perp : EuclideanSpace ℝ (Fin d))) by
          rw [smul_add, smul_add, add_smul, smul_add, smul_smul, smul_smul]; ring_nf; abel]; ring
      simp_rw [this, integral_const_mul]; ring,
    ← integral_sub_right_eq_self _ b]
  congr 1; ext w; simp [sub_add_cancel]

private lemma hasDerivAt_orthSplit_piece {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B)
    {σ : ℝ} (hσ : 0 < σ) {e u : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) (hu : u = ‖u‖ • e)
    (y : EuclideanSpace ℝ (Fin d)) (a : ℝ)
    {P P' : ℝ → ℝ} {ψ : (ℝ ∙ e)ᗮ → ℝ} {C : ℝ}
    (hPm : Measurable P) (hP'm : Measurable P')
    (hPint : Integrable (fun t => P t * gaussianPDFReal 0 1 t) volume)
    (hP'int : Integrable (fun t => P' t * gaussianPDFReal 0 1 t) volume)
    (hd : ∀ t b, HasDerivAt (fun s => P (t - s) * gaussianPDFReal 0 1 (t - s))
      (P' (t - b) * gaussianPDFReal 0 1 (t - b)) b)
    (hdom : ∀ b ∈ Metric.ball (a * ‖u‖ / σ) 1, ∀ t,
      ‖P' (t - b) * gaussianPDFReal 0 1 (t - b)‖ ≤
        C * exp (-(1 / 8 : ℝ) * (t - a * ‖u‖ / σ) ^ 2))
    (hψm : Measurable ψ) (hψint : Integrable ψ (stdGaussian (ℝ ∙ e)ᗮ)) :
    HasDerivAt
      (fun s => ∫ z, h (y + s • u + σ • z) *
        (P ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      ((‖u‖ / σ) * ∫ z, h (y + a • u + σ • z) *
        (P' ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) a := by
  have hshift : ∀ s : ℝ, y + s • u = y + (s * ‖u‖ / σ * σ) • e := fun s => by
    rw [div_mul_cancel₀ _ hσ.ne', mul_smul, ← hu]
  set H : ℝ → ℝ := fun t =>
    ∫ z_perp : (ℝ ∙ e)ᗮ, h (y + σ • (t • e + (z_perp : EuclideanSpace ℝ (Fin d)))) * ψ z_perp
      ∂(stdGaussian (ℝ ∙ e)ᗮ)
  have hH_meas : Measurable H := by
    have hm : Measurable (fun p : ℝ × (ℝ ∙ e)ᗮ =>
        h (y + σ • (p.1 • e + (p.2 : EuclideanSpace ℝ (Fin d)))) * ψ p.2) :=
      (hh_meas.comp (by fun_prop)).mul (hψm.comp measurable_snd)
    simpa [H] using hm.stronglyMeasurable.integral_prod_right'.measurable
  have hH_bdd : ∀ t, |H t| ≤ B * ∫ z_perp : (ℝ ∙ e)ᗮ, |ψ z_perp| ∂(stdGaussian (ℝ ∙ e)ᗮ) :=
    fun t => abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hψint.abs.const_mul B)
        (ae_of_all _ fun _ => by
          dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hh_bdd _) (abs_nonneg _)))
        |>.trans (by rw [integral_const_mul])
  rw [show (fun s : ℝ => ∫ z, h (y + s • u + σ • z) *
        (P ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z)) ∂(stdGaussian _)) =
      fun s => ∫ t : ℝ, H t * (P (t - s * ‖u‖ / σ) * gaussianPDFReal 0 1 (t - s * ‖u‖ / σ)) from
    funext fun s => by
      rw [hshift s]; exact integral_orthSplit_general hh_meas hh_bdd σ he y _ hPm hPint hψint]
  have hd_inner := hasDerivAt_integral_shift_pdf (a * ‖u‖ / σ) hH_meas hH_bdd hPm hP'm hPint hd hdom
  refine (hd_inner.comp a
    (by simpa using ((hasDerivAt_id a).mul_const ‖u‖).div_const σ)).congr_deriv ?_
  have h2 := integral_orthSplit_general hh_meas hh_bdd σ he y (a * ‖u‖ / σ) hP'm hP'int hψint
  rw [← hshift a] at h2; rw [← h2]; ring

private lemma integrable_poly_id_pdf :
    Integrable (fun t : ℝ => t * gaussianPDFReal 0 1 t) volume :=
  integrable_poly_mul_gaussianPDFReal (fun t => t) measurable_id 1 fun w => by
    nlinarith [sq_nonneg (|w| - 1), sq_abs w, sq_nonneg (w ^ 2 - 1)]

private lemma integrable_poly_h2_pdf :
    Integrable (fun t : ℝ => (t ^ 2 - 1) * gaussianPDFReal 0 1 t) volume :=
  integrable_poly_mul_gaussianPDFReal (fun t => t ^ 2 - 1) (by fun_prop) 2 fun w => by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg w, sq_nonneg (w ^ 2 - 1)]

private lemma integrable_poly_h3_pdf :
    Integrable (fun t : ℝ => (t ^ 3 - 3 * t) * gaussianPDFReal 0 1 t) volume :=
  integrable_poly_mul_gaussianPDFReal (fun t => t ^ 3 - 3 * t) (by fun_prop) 4 abs_hermite3_le

private lemma hasDerivAt_gaussSmooth_of_bdd {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B)
    {σ : ℝ} (hσ : 0 < σ) (y w : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt (fun s => gaussSmooth h σ (y + s • w))
      (σ⁻¹ * ∫ z, h (y + a • w + σ • z) * ⟪z, w⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) a := by
  by_cases hw : w = 0
  · subst hw; simp [gaussSmooth, hasDerivAt_const]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set e : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hwn.ne']
    have hw_eq : w = ‖w‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hwn.ne']
    have hd := hasDerivAt_orthSplit_piece hh_meas hh_bdd hσ he hw_eq y a
      (P := fun _ => (1 : ℝ)) (P' := fun t => t) (ψ := fun _ => (1 : ℝ))
      (C := (√(2 * π))⁻¹ * 32 * exp (1 / 2)) measurable_const measurable_id
      (by simpa using integrable_gaussianPDFReal 0 1) integrable_poly_id_pdf
      (fun t b => by simpa using (hasDerivAt_gaussianPDFReal_shift t b).1)
      (fun b hb t => (shift_pdf_poly_dom (a * ‖w‖ / σ) t b hb).1)
      measurable_const (integrable_const 1)
    simp only [mul_one] at hd
    refine hd.congr_deriv ?_
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, w⟫_ℝ = ‖w‖ * ⟪z, e⟫_ℝ from fun z => by
      simp [e, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hwn.ne'],
      ← mul_assoc, mul_comm (h _) ‖w‖, mul_assoc, integral_const_mul]; ring

private lemma hasDerivAt_gaussSmooth_hermite1_of_bdd {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B)
    {σ : ℝ} (hσ : 0 < σ) (y v : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt
      (fun s => σ⁻¹ * ∫ z, h (y + s • v + σ • z) * ⟪z, v⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (σ⁻¹ ^ 2 * ∫ z, h (y + a • v + σ • z) * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) a := by
  by_cases hv : v = 0
  · subst hv; simp [hasDerivAt_const]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set e : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
    have hd := (hasDerivAt_orthSplit_piece hh_meas hh_bdd hσ he hv_eq y a
      (P := fun t => t) (P' := fun t => t ^ 2 - 1) (ψ := fun _ => (1 : ℝ))
      (C := (√(2 * π))⁻¹ * 48 * exp (1 / 2)) measurable_id (by fun_prop)
      integrable_poly_id_pdf integrable_poly_h2_pdf
      (fun t b => (hasDerivAt_gaussianPDFReal_shift t b).2.1)
      (fun b hb t => (shift_pdf_poly_dom (a * ‖v‖ / σ) t b hb).2)
      measurable_const (integrable_const 1)).const_mul (σ⁻¹ * ‖v‖)
    simp only [mul_one] at hd
    have hzv : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, v⟫_ℝ = ‖v‖ * ⟪z, e⟫_ℝ := fun z => by
      simp [e, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hvn.ne']
    rw [show (fun s : ℝ => σ⁻¹ * ‖v‖ * ∫ z, h (y + s • v + σ • z) * ⟪z, e⟫_ℝ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
        fun s : ℝ => σ⁻¹ * ∫ z, h (y + s • v + σ • z) * ⟪z, v⟫_ℝ
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) from funext fun s => by
      simp_rw [hzv, ← mul_assoc, mul_comm (h _) ‖v‖, mul_assoc, integral_const_mul]] at hd
    refine hd.congr_deriv ?_
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d),
        ⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2 = ‖v‖ ^ 2 * (⟪z, e⟫_ℝ ^ 2 - 1) from fun z => by
      rw [hzv z]; ring, ← mul_assoc, mul_comm (h _) (‖v‖ ^ 2), mul_assoc, integral_const_mul]
    ring

private lemma hasDerivAt_gaussSmooth_hermite2_of_bdd {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ x, |h x| ≤ B)
    {σ : ℝ} (hσ : 0 < σ) (y u v : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt
      (fun s => σ⁻¹ ^ 2 * ∫ z, h (y + s • u + σ • z) * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (gaussSmoothThird h σ (y + a • u) u v) a := by
  by_cases hu : u = 0
  · subst hu; simp [gaussSmoothThird, hermite3Mixed, hasDerivAt_const]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set e : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hun.ne']
    have hu_eq : u = ‖u‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hun.ne']
    set c : ℝ := ⟪v, e⟫_ℝ
    set v_perp : (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto v
    have hv_norm_sq : ‖v‖ ^ 2 = c ^ 2 + ‖v_perp‖ ^ 2 := (orthDecomp_inner he v v).2
    have hzv_split : ∀ z : EuclideanSpace ℝ (Fin d),
        ⟪z, v⟫_ℝ = c * ⟪z, e⟫_ℝ + ⟪(ℝ ∙ e)ᗮ.orthogonalProjectionOnto z, v_perp⟫_ℝ := fun z => by
      simpa [c, v_perp, mul_comm] using (orthDecomp_inner he z v).1
    let ψ₁ : (ℝ ∙ e)ᗮ → ℝ := fun _ => c ^ 2
    let ψ₂ : (ℝ ∙ e)ᗮ → ℝ := fun y' => 2 * c * ⟪y', v_perp⟫_ℝ
    let ψ₃ : (ℝ ∙ e)ᗮ → ℝ := fun y' => ⟪y', v_perp⟫_ℝ ^ 2 - ‖v_perp‖ ^ 2
    have hψ₁_int : Integrable ψ₁ (stdGaussian (ℝ ∙ e)ᗮ) := integrable_const _
    have hψ₂_int : Integrable ψ₂ (stdGaussian (ℝ ∙ e)ᗮ) :=
      ((memLp_inner_stdGaussian v_perp 1).integrable le_rfl).const_mul _
    have hψ₃_int : Integrable ψ₃ (stdGaussian (ℝ ∙ e)ᗮ) := by
      have hm2 : MemLp (fun y' : (ℝ ∙ e)ᗮ => ⟪y', v_perp⟫_ℝ) 2 (stdGaussian (ℝ ∙ e)ᗮ) := by
        simpa using memLp_inner_stdGaussian v_perp 2
      have hsq : Integrable (fun y' : (ℝ ∙ e)ᗮ => ⟪y', v_perp⟫_ℝ ^ 2) (stdGaussian (ℝ ∙ e)ᗮ) := by
        simpa [Pi.mul_def, sq] using hm2.integrable_mul hm2
      exact hsq.sub (integrable_const _)
    have hd1 := hasDerivAt_orthSplit_piece hh_meas hh_bdd hσ he hu_eq y a
      (P := fun t => t ^ 2 - 1) (P' := fun t => t ^ 3 - 3 * t) (ψ := ψ₁)
      (C := (√(2 * π))⁻¹ * 256 * exp (1 / 4)) (by fun_prop) (by fun_prop)
      integrable_poly_h2_pdf integrable_poly_h3_pdf
      (fun t b => (hasDerivAt_gaussianPDFReal_shift t b).2.2)
      (fun b hb t => hermite3_gaussianPDFReal_bound (a * ‖u‖ / σ) t b hb) measurable_const hψ₁_int
    have hd2 := hasDerivAt_orthSplit_piece hh_meas hh_bdd hσ he hu_eq y a
      (P := fun t => t) (P' := fun t => t ^ 2 - 1) (ψ := ψ₂)
      (C := (√(2 * π))⁻¹ * 48 * exp (1 / 2)) measurable_id (by fun_prop)
      integrable_poly_id_pdf integrable_poly_h2_pdf
      (fun t b => (hasDerivAt_gaussianPDFReal_shift t b).2.1)
      (fun b hb t => (shift_pdf_poly_dom (a * ‖u‖ / σ) t b hb).2)
      (by dsimp [ψ₂]; fun_prop) hψ₂_int
    have hd3 := hasDerivAt_orthSplit_piece hh_meas hh_bdd hσ he hu_eq y a
      (P := fun _ => (1 : ℝ)) (P' := fun t => t) (ψ := ψ₃)
      (C := (√(2 * π))⁻¹ * 32 * exp (1 / 2)) measurable_const measurable_id
      (by simpa using integrable_gaussianPDFReal 0 1) integrable_poly_id_pdf
      (fun t b => by simpa using (hasDerivAt_gaussianPDFReal_shift t b).1)
      (fun b hb t => (shift_pdf_poly_dom (a * ‖u‖ / σ) t b hb).1)
      (by dsimp [ψ₃]; fun_prop) hψ₃_int
    have hint_term : ∀ (s : ℝ) (P : ℝ → ℝ) (ψ : (ℝ ∙ e)ᗮ → ℝ),
        Measurable P → Integrable (fun t => P t * gaussianPDFReal 0 1 t) volume →
        Measurable ψ → Integrable ψ (stdGaussian (ℝ ∙ e)ᗮ) →
        Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
          h (y + s • u + σ • z) * (P ⟪z, e⟫_ℝ * ψ ((ℝ ∙ e)ᗮ.orthogonalProjectionOnto z)))
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      intro s P ψ hPm hPint hψm hψint
      have hmp := measurePreserving_orthSplit he
      refine ((hmp.integrable_comp_of_integrable
          ((integrable_gaussianReal_of_pdf hPint).abs.mul_prod hψint.abs)).const_mul B).mono'
        ((hh_meas.comp (by fun_prop)).mul ((hPm.comp (by fun_prop)).mul
          (hψm.comp (measurable_snd.comp hmp.measurable)))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hh_bdd _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    let πe := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
    have hsum := ((hd1.add hd2).add hd3).const_mul (σ⁻¹ ^ 2)
    have hfun_eq : (fun s : ℝ => σ⁻¹ ^ 2 *
          (((∫ z, h (y + s • u + σ • z) * ((⟪z, e⟫_ℝ ^ 2 - 1) * ψ₁ (πe z)) ∂(stdGaussian _)) +
            (∫ z, h (y + s • u + σ • z) * (⟪z, e⟫_ℝ * ψ₂ (πe z)) ∂(stdGaussian _))) +
            (∫ z, h (y + s • u + σ • z) * ((1 : ℝ) * ψ₃ (πe z)) ∂(stdGaussian _)))) =
        fun s => σ⁻¹ ^ 2 * ∫ z, h (y + s • u + σ • z) * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := funext fun s => by
      congr 1
      have i1 := hint_term s (fun t => t ^ 2 - 1) ψ₁ (by fun_prop) integrable_poly_h2_pdf
        measurable_const hψ₁_int
      have i2 := hint_term s (fun t => t) ψ₂ measurable_id integrable_poly_id_pdf
        (by dsimp [ψ₂]; fun_prop) hψ₂_int
      have i3 := hint_term s (fun _ => (1 : ℝ)) ψ₃ measurable_const
        (by simpa using integrable_gaussianPDFReal 0 1) (by dsimp [ψ₃]; fun_prop) hψ₃_int
      have i12 : Integrable (fun z => h (y + s • u + σ • z) * ((⟪z, e⟫_ℝ ^ 2 - 1) * ψ₁ (πe z)) +
          h (y + s • u + σ • z) * (⟪z, e⟫_ℝ * ψ₂ (πe z))) (stdGaussian _) := i1.add i2
      rw [← integral_add i1 i2, ← integral_add i12 i3]
      exact integral_congr_ae (ae_of_all _ fun z => by
        dsimp only [ψ₁, ψ₂, ψ₃, πe]; rw [hzv_split z, hv_norm_sq]; ring)
    have hsum' := hsum.congr_of_eventuallyEq (Eventually.of_forall (congrFun hfun_eq.symm))
    refine hsum'.congr_deriv ?_
    have i1' := hint_term a (fun t => t ^ 3 - 3 * t) ψ₁ (by fun_prop) integrable_poly_h3_pdf
      measurable_const hψ₁_int
    have i2' := hint_term a (fun t => t ^ 2 - 1) ψ₂ (by fun_prop) integrable_poly_h2_pdf
      (by dsimp [ψ₂]; fun_prop) hψ₂_int
    have i3' := hint_term a (fun t => t) ψ₃ measurable_id integrable_poly_id_pdf
      (by dsimp [ψ₃]; fun_prop) hψ₃_int
    have i12' : Integrable (fun z => h (y + a • u + σ • z) *
        ((⟪z, e⟫_ℝ ^ 3 - 3 * ⟪z, e⟫_ℝ) * ψ₁ (πe z)) +
        h (y + a • u + σ • z) * ((⟪z, e⟫_ℝ ^ 2 - 1) * ψ₂ (πe z))) (stdGaussian _) := i1'.add i2'
    have hadd_d : ∀ x₁ x₂ x₃ : ℝ, (‖u‖ / σ) * x₁ + (‖u‖ / σ) * x₂ + (‖u‖ / σ) * x₃ =
        σ⁻¹ * (‖u‖ * (x₁ + x₂ + x₃)) := fun _ _ _ => by ring
    dsimp only [gaussSmoothThird]
    rw [hadd_d, ← integral_add i1' i2', ← integral_add i12' i3', ← integral_const_mul]
    rw [show ∫ z, ‖u‖ * (h (y + a • u + σ • z) * ((⟪z, e⟫_ℝ ^ 3 - 3 * ⟪z, e⟫_ℝ) * ψ₁ (πe z)) +
          h (y + a • u + σ • z) * ((⟪z, e⟫_ℝ ^ 2 - 1) * ψ₂ (πe z)) +
          h (y + a • u + σ • z) * (⟪z, e⟫_ℝ * ψ₃ (πe z))) ∂(stdGaussian _) =
        ∫ z, h (y + a • u + σ • z) * hermite3Mixed z u v ∂(stdGaussian _) from
      integral_congr_ae (ae_of_all _ fun z => by
        have hzu : ⟪z, u⟫_ℝ = ‖u‖ * ⟪z, e⟫_ℝ := by
          simp [e, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hun.ne']
        have huv : ⟪u, v⟫_ℝ = ‖u‖ * c := by
          simp [c, e, inner_smul_right, real_inner_comm, ← mul_assoc, mul_inv_cancel₀ hun.ne']
        dsimp only [hermite3Mixed, ψ₁, ψ₂, ψ₃, πe]; rw [hzu, huv, hzv_split z, hv_norm_sq]; ring)]
    ring

/-- First directional derivative of `gaussSmooth φ σ` by differentiating under the integral sign. -/
theorem hasDerivAt_gaussSmooth_first {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    (σ : ℝ) (y v : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt (fun s => gaussSmooth φ σ (y + s • v))
      (∫ z, ⟪g (y + a • v + σ • z), v⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) a := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_deriv x).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (x₀ := a)
    (F := fun s z => φ (y + s • v + σ • z)) (F' := fun s z => ⟪g (y + s • v + σ • z), v⟫_ℝ)
    (s := univ) Filter.univ_mem (bound := fun _ => M * ‖v‖)
    (Eventually.of_forall fun s => (hφ_cont.comp (by fun_prop)).aestronglyMeasurable)
    ((integrable_const B).mono' (hφ_cont.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hφ_bdd _))
    ((hg_cont.comp (by fun_prop)).inner continuous_const).aestronglyMeasurable
    (ae_of_all _ fun z s _ => by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hg_bdd _) (norm_nonneg _)))
    (integrable_const _) (ae_of_all _ fun z s _ => by
      have hline : HasDerivAt (fun r : ℝ => y + r • v + σ • z) v s := by
        simpa using (((hasDerivAt_id s).smul_const v).const_add y).add_const (σ • z)
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hφ_deriv (y + s • v + σ • z)).comp_hasDerivAt s hline)).2

/-- First-order Gaussian integration by parts:
`∫ z, ⟪g (y + σ • z), v⟫ ∂γ_d = σ⁻¹ * ∫ z, φ (y + σ • z) * ⟪z, v⟫ ∂γ_d`. -/
theorem integral_inner_grad_eq_hermite1 {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (y v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ⟪g (y + σ • z), v⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      σ⁻¹ * ∫ z, φ (y + σ • z) * ⟪z, v⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_deriv x).continuousAt
  simpa using (hasDerivAt_gaussSmooth_first hφ_bdd hφ_deriv hg_cont hg_bdd σ y v 0).unique
    (hasDerivAt_gaussSmooth_of_bdd hφ_cont.measurable hφ_bdd hσ y v 0)

/-- Directional derivative of the smoothed gradient along `w`. -/
theorem hasDerivAt_gaussSmooth_grad {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (y v w : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt
      (fun s => ∫ z, ⟪g (y + s • w + σ • z), v⟫_ℝ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (gaussSmoothHess g σ (y + a • w) v w) a := by
  simpa [gaussSmooth, gaussSmoothHess] using hasDerivAt_gaussSmooth_of_bdd
    (h := fun x => ⟪g x, v⟫_ℝ) (B := M * ‖v‖) (hg_cont.inner continuous_const).measurable
    (fun x => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hg_bdd x) (norm_nonneg _))) hσ y w a

/-- Second-order diagonal Hermite identity for `gaussSmoothHess`. -/
theorem gaussSmoothHess_diag_eq_hermite2 {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (y v : EuclideanSpace ℝ (Fin d)) :
    gaussSmoothHess g σ y v v =
      σ⁻¹ ^ 2 * ∫ z, φ (y + σ • z) * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_deriv x).continuousAt
  have h1 := hasDerivAt_gaussSmooth_grad hg_cont hg_bdd hσ y v v 0
  rw [show (fun s : ℝ => ∫ z, ⟪g (y + s • v + σ • z), v⟫_ℝ ∂(stdGaussian _)) =
      fun s : ℝ => σ⁻¹ * ∫ z, φ (y + s • v + σ • z) * ⟪z, v⟫_ℝ ∂(stdGaussian _) from funext fun s =>
      integral_inner_grad_eq_hermite1 hφ_bdd hφ_deriv hg_cont hg_bdd hσ (y + s • v) v] at h1
  simpa using h1.unique (hasDerivAt_gaussSmooth_hermite1_of_bdd hφ_cont.measurable hφ_bdd hσ y v 0)

/-- Directional derivative of the diagonal smoothed Hessian `y ↦ gaussSmoothHess g σ y v v`
along `u` equals `gaussSmoothThird φ σ y u v`. -/
theorem hasDerivAt_gaussSmoothHess_diag {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B M : ℝ}
    (hφ_bdd : ∀ x, |φ x| ≤ B) (hφ_deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x)
    (hg_cont : Continuous g) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {σ : ℝ} (hσ : 0 < σ) (y u v : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    HasDerivAt (fun s => gaussSmoothHess g σ (y + s • u) v v)
      (gaussSmoothThird φ σ (y + a • u) u v) a := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ_deriv x).continuousAt
  rw [show (fun s : ℝ => gaussSmoothHess g σ (y + s • u) v v) =
      fun s : ℝ => σ⁻¹ ^ 2 * ∫ z, φ (y + s • u + σ • z) * (⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) from funext fun s =>
      gaussSmoothHess_diag_eq_hermite2 hφ_bdd hφ_deriv hg_cont hg_bdd hσ (y + s • u) v]
  exact hasDerivAt_gaussSmooth_hermite2_of_bdd hφ_cont.measurable hφ_bdd hσ y u v a

/-! ### Section 4: Gaussian Convolution and Variance-One Cancellation -/

private lemma posDef_convex_comb_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t • S + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  add_comm (t • S) _ ▸ (Matrix.PosDef.one.smul (by linarith : 0 < 1 - t)).add_posSemidef
    (hS.smul ht0)

private lemma toEuclideanCLM_sqrt_mul_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹ x) =
      x ∧
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M) x) =
      x := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M :=
    CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef)
  have hunit : IsUnit (CFC.sqrt M).det := isUnit_iff_ne_zero.mpr fun h0 => by
    have : M.det = 0 := by rw [← hsq, Matrix.det_mul, h0, zero_mul]
    linarith [hM.det_pos]
  exact ⟨by rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_nonsing_inv _ hunit, map_one, one_apply_eq_self],
    by rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul _ hunit, map_one, one_apply_eq_self]⟩

/-- Gaussian convolution law: if `X ~ N(0, S)` and `Z ~ γ_d` are independent, then
`√t • X + √(1 - t) • Z ~ N(0, t • S + (1 - t) • 1)`. -/
theorem map_add_smul_multivariateGaussian_stdGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((multivariateGaussian 0 S).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p => √t • p.1 + √(1 - t) • p.2) =
      multivariateGaussian 0 (t • S + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hM := posDef_convex_comb_one hS ht0 ht1
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      √t • p.1 + √(1 - t) • p.2) := by fun_prop
  have : IsProbabilityMeasure
      (((multivariateGaussian 0 S).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p => √t • p.1 + √(1 - t) • p.2)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun; ext ξ
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hM.posSemidef,
    show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        Complex.exp (↑⟪√t • p.1 + √(1 - t) • p.2, ξ⟫_ℝ * Complex.I)) =
      fun p => Complex.exp (↑⟪p.1, √t • ξ⟫_ℝ * Complex.I) *
        Complex.exp (↑⟪p.2, √(1 - t) • ξ⟫_ℝ * Complex.I) from funext fun p => by
      rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right]; push_cast; ring_nf]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Complex.exp (↑⟪p.1, √t • ξ⟫_ℝ * Complex.I) * Complex.exp (↑⟪p.2, √(1 - t) • ξ⟫_ℝ * Complex.I))
      ((multivariateGaussian 0 S).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [integral_prod _ hint]; simp_rw [integral_const_mul, integral_mul_const]
  have hc1 := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hS (√t • ξ)
  have hc2 := charFun_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (√(1 - t) • ξ)
  rw [charFun_apply] at hc1 hc2; rw [hc1, hc2, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]; congr 1
  have hdot1 : (√t • ξ).ofLp ⬝ᵥ S *ᵥ (√t • ξ).ofLp = t * (ξ.ofLp ⬝ᵥ S *ᵥ ξ.ofLp) := by
    change (√t • ξ.ofLp) ⬝ᵥ S *ᵥ (√t • ξ.ofLp) = _
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt ht0]
  have hnorm2 : (↑‖√(1 - t) • ξ‖ : ℂ) ^ 2 =
      ↑((1 - t) * (ξ.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp)) := by
    exact_mod_cast show ‖√(1 - t) • ξ‖ ^ 2 =
        (1 - t) * (ξ.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith),
        Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
  rw [hdot1, hnorm2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; push_cast; ring

private lemma integral_deriv_eq_of_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {F F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {G G' : EuclideanSpace ℝ (Fin d) → ℝ} (dir : EuclideanSpace ℝ (Fin d)) (K : ℝ)
    (heq : ∀ y, ∫ z₁, F z₁ y ∂μ = G y) (hFm : ∀ y, Measurable (fun z₁ => F z₁ y))
    (hF'm : ∀ y, Measurable (fun z₁ => F' z₁ y)) (hFb : ∀ z₁ y, |F z₁ y| ≤ K)
    (hF'b : ∀ z₁ y, |F' z₁ y| ≤ K)
    (hFd : ∀ z₁ y (s : ℝ), HasDerivAt (fun r : ℝ => F z₁ (y + r • dir)) (F' z₁ (y + s • dir)) s)
    (hGd : ∀ y, HasDerivAt (fun r : ℝ => G (y + r • dir)) (G' y) 0) :
    ∀ y, ∫ z₁, F' z₁ y ∂μ = G' y := fun y => by
  have hd_lhs : HasDerivAt (fun s : ℝ => ∫ z₁, F z₁ (y + s • dir) ∂μ) (∫ z₁, F' z₁ y ∂μ) 0 := by
    simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
      (F := fun s z₁ => F z₁ (y + s • dir)) (F' := fun s z₁ => F' z₁ (y + s • dir))
      (s := univ) Filter.univ_mem (bound := fun _ => K)
      (Eventually.of_forall fun s => (hFm (y + s • dir)).aestronglyMeasurable)
      ((integrable_const K).mono' (hFm (y + (0 : ℝ) • dir)).aestronglyMeasurable
        (ae_of_all _ fun z₁ => by rw [Real.norm_eq_abs]; exact hFb z₁ _))
      (hF'm (y + (0 : ℝ) • dir)).aestronglyMeasurable
      (ae_of_all _ fun z₁ s _ => by rw [Real.norm_eq_abs]; exact hF'b z₁ _)
      (integrable_const K) (ae_of_all _ fun z₁ s _ => hFd z₁ y s)).2
  rw [show (fun s : ℝ => ∫ z₁, F z₁ (y + s • dir) ∂μ) = fun s => G (y + s • dir) from
    funext fun s => heq (y + s • dir)] at hd_lhs
  exact hd_lhs.unique (hGd y)

/-- Variance-one cancellation bound for `gaussSmoothThird`: averaging `gaussSmoothThird φ σ` at
scale `σ = √(1 - t)` against `√t • Z` (`Z ~ N(0, S)`) cancels the `σ⁻³` blow-up and yields a
bound controlled solely by `‖(t • S + (1 - t) • 1)^{-1/2}‖^3`. -/
theorem integral_multivariateGaussian_gaussSmoothThird_le {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ 1)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (w u v : EuclideanSpace ℝ (Fin d)) :
    |∫ z, gaussSmoothThird φ √(1 - t) (√t • z + w) u v ∂(multivariateGaussian 0 S)| ≤
      √6 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt (t • S + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)))⁻¹‖ ^ 3 *
        ‖u‖ * ‖v‖ ^ 2 := by
  set σ : ℝ := √(1 - t); have hσ : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  set M : Matrix (Fin d) (Fin d) ℝ := t • S + (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM : M.PosDef := posDef_convex_comb_one hS ht0 ht1
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)
  set B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt M)⁻¹
  let φ' : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ (A x)
  have hφ'_meas : Measurable φ' := hφ_meas.comp A.continuous.measurable
  have hφ'_bdd : ∀ x, |φ' x| ≤ 1 := fun x => hφ_bdd (A x)
  have hF0 : ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ z₁, gaussSmooth φ σ (√t • z₁ + y) ∂(multivariateGaussian 0 S) =
        gaussSmooth φ' 1 (B y) := fun y => by
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        φ (y + (√t • p.1 + σ • p.2))) ((multivariateGaussian 0 S).prod (stdGaussian _)) :=
      (integrable_const 1).mono' (hφ_meas.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hφ_bdd _)
    rw [show ∫ z₁, gaussSmooth φ σ (√t • z₁ + y) ∂(multivariateGaussian 0 S) =
        ∫ p, φ (y + (√t • p.1 + σ • p.2)) ∂((multivariateGaussian 0 S).prod (stdGaussian _)) by
      rw [integral_prod _ hprod_int]; congr 1; ext z₁; dsimp [gaussSmooth]
      congr 1; ext z₂; congr 1; abel]
    have h2 := integral_map (μ := (multivariateGaussian 0 S).prod (stdGaussian _))
      (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        √t • p.1 + σ • p.2)).aemeasurable (f := fun x => φ (y + x))
      (hφ_meas.comp (by fun_prop)).aestronglyMeasurable
    rw [map_add_smul_multivariateGaussian_stdGaussian hS ht0 ht1] at h2; rw [← h2]
    have h3 := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
      (φ := fun z => (0 : EuclideanSpace ℝ (Fin d)) + A z)
      (continuous_const.add A.continuous).measurable.aemeasurable (f := fun x => φ (y + x))
      (hφ_meas.comp (by fun_prop)).aestronglyMeasurable
    change ∫ x, φ (y + x) ∂((stdGaussian _).map
      (fun z => (0 : EuclideanSpace ℝ (Fin d)) + A z)) = _
    rw [h3]; exact integral_congr_ae (ae_of_all _ fun z => by
      dsimp [gaussSmooth, φ']
      rw [zero_add, one_smul, map_add, (toEuclideanCLM_sqrt_mul_inv hM y).1])
  have hb0 : ∀ y, |gaussSmooth φ σ y| ≤ 1 := fun y => abs_integral_le_integral_abs.trans <|
    (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const 1) (ae_of_all _ fun _ => hφ_bdd _)).trans (by simp)
  have hb1 : ∀ y, |σ⁻¹ * ∫ z₂, φ (y + σ • z₂) * ⟪z₂, v⟫_ℝ ∂(stdGaussian _)| ≤
      σ⁻¹ * ((4 / 5) * ‖v‖) := fun y => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hσ)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((memLp_inner_stdGaussian v 1).integrable le_rfl).abs (ae_of_all _ fun _ => by
          dsimp only; rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right (hφ_bdd _) (abs_nonneg _))).trans
        (integral_abs_inner_stdGaussian_le v)) (by positivity)
  have hb2 : ∀ y, |σ⁻¹ ^ 2 * ∫ z₂, φ (y + σ • z₂) * (⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) ∂(stdGaussian _)| ≤
      σ⁻¹ ^ 2 * (2 * ‖v‖ ^ 2) := fun y => by
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ) 2)]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (by positivity)
    have hint_sq : Integrable (fun z₂ : EuclideanSpace ℝ (Fin d) => ⟪z₂, v⟫_ℝ ^ 2)
        (stdGaussian _) := by
      have hm2 : MemLp (fun z₂ : EuclideanSpace ℝ (Fin d) => ⟪z₂, v⟫_ℝ) 2 (stdGaussian _) := by
        simpa using memLp_inner_stdGaussian v 2
      simpa [Pi.mul_def, sq] using hm2.integrable_mul hm2
    calc ∫ z₂, |φ (y + σ • z₂) * (⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2)| ∂(stdGaussian _)
        ≤ ∫ z₂, (⟪z₂, v⟫_ℝ ^ 2 + ‖v‖ ^ 2) ∂(stdGaussian _) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hint_sq.add (integrable_const _)) (ae_of_all _ fun z₂ => by
              dsimp only; rw [abs_mul]
              have h1 := mul_le_mul_of_nonneg_right (hφ_bdd (y + σ • z₂))
                (abs_nonneg (⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2))
              have h2 : |⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2| ≤ ⟪z₂, v⟫_ℝ ^ 2 + ‖v‖ ^ 2 := by
                rw [abs_le]; constructor <;> nlinarith [sq_nonneg ⟪z₂, v⟫_ℝ, sq_nonneg ‖v‖]
              linarith)
      _ = 2 * ‖v‖ ^ 2 := by
          rw [integral_add hint_sq (integrable_const _), integral_inner_sq_stdGaussian]; simp; ring
  have hb3 : ∀ y, |gaussSmoothThird φ σ y u v| ≤ σ⁻¹ ^ 3 * (√6 * ‖u‖ * ‖v‖ ^ 2) := fun y => by
    dsimp [gaussSmoothThird]; rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ) 3)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((memLp_two_hermite3Mixed u v).integrable (by norm_num)).abs (ae_of_all _ fun _ => by
          dsimp only; rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right (hφ_bdd _) (abs_nonneg _))).trans
        (integral_abs_hermite3Mixed_le u v)) (by positivity)
  have hm_int : ∀ (y : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d) → ℝ), Measurable q →
      Measurable (fun z₁ => ∫ z₂, φ (√t • z₁ + y + σ • z₂) * q z₂ ∂(stdGaussian _)) :=
    fun y q hq => ((hφ_meas.comp (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) => √t • p.1 + y + σ • p.2))).mul
      (hq.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hF1 := integral_deriv_eq_of_eq v (max 1 (σ⁻¹ * ((4 / 5) * ‖v‖))) hF0
    (fun y => by simpa [gaussSmooth] using hm_int y (fun _ => 1) measurable_const)
    (fun y => (hm_int y (fun z₂ => ⟪z₂, v⟫_ℝ) (by fun_prop)).const_mul σ⁻¹)
    (fun _ _ => (hb0 _).trans (le_max_left _ _)) (fun _ _ => (hb1 _).trans (le_max_right _ _))
    (fun z₁ y s => by simpa [add_assoc] using
      hasDerivAt_gaussSmooth_of_bdd hφ_meas hφ_bdd hσ (√t • z₁ + y) v s)
    (fun y => by
      rw [show (fun r : ℝ => gaussSmooth φ' 1 (B (y + r • v))) =
        fun r => gaussSmooth φ' 1 (B y + r • B v) from funext fun _ => by simp [map_add, map_smul]]
      simpa using hasDerivAt_gaussSmooth_of_bdd hφ'_meas hφ'_bdd one_pos (B y) (B v) 0)
  have hF2 := integral_deriv_eq_of_eq v
    (max (σ⁻¹ * ((4 / 5) * ‖v‖)) (σ⁻¹ ^ 2 * (2 * ‖v‖ ^ 2))) hF1
    (fun y => (hm_int y (fun z₂ => ⟪z₂, v⟫_ℝ) (by fun_prop)).const_mul σ⁻¹)
    (fun y => (hm_int y (fun z₂ => ⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) (by fun_prop)).const_mul (σ⁻¹ ^ 2))
    (fun _ _ => (hb1 _).trans (le_max_left _ _)) (fun _ _ => (hb2 _).trans (le_max_right _ _))
    (fun z₁ y s => by simpa [add_assoc] using
      hasDerivAt_gaussSmooth_hermite1_of_bdd hφ_meas hφ_bdd hσ (√t • z₁ + y) v s)
    (fun y => by
      rw [show (fun r : ℝ => ∫ z₂, φ' (B (y + r • v) + z₂) * ⟪z₂, B v⟫_ℝ ∂(stdGaussian _)) =
        fun r => (1 : ℝ)⁻¹ * ∫ z₂, φ' (B y + r • B v + (1 : ℝ) • z₂) * ⟪z₂, B v⟫_ℝ
          ∂(stdGaussian _) from funext fun _ => by simp [map_add, map_smul]]
      simpa using hasDerivAt_gaussSmooth_hermite1_of_bdd hφ'_meas hφ'_bdd one_pos (B y) (B v) 0)
  have hF3 : ∫ z, gaussSmoothThird φ σ (√t • z + w) u v ∂(multivariateGaussian 0 S) =
      gaussSmoothThird φ' 1 (B w) (B u) (B v) := by
    dsimp only [gaussSmoothThird]
    simpa only [inv_one, one_pow, one_mul, one_smul] using integral_deriv_eq_of_eq u
      (max (σ⁻¹ ^ 2 * (2 * ‖v‖ ^ 2)) (σ⁻¹ ^ 3 * (√6 * ‖u‖ * ‖v‖ ^ 2))) hF2
      (fun y => (hm_int y (fun z₂ => ⟪z₂, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) (by fun_prop)).const_mul (σ⁻¹ ^ 2))
      (fun y => (hm_int y (fun z₂ => hermite3Mixed z₂ u v)
        (by unfold hermite3Mixed; fun_prop)).const_mul (σ⁻¹ ^ 3))
      (fun _ _ => (hb2 _).trans (le_max_left _ _)) (fun _ _ => (hb3 _).trans (le_max_right _ _))
      (fun z₁ y s => by simpa [gaussSmoothThird, add_assoc] using
        hasDerivAt_gaussSmooth_hermite2_of_bdd hφ_meas hφ_bdd hσ (√t • z₁ + y) u v s)
      (fun y => by
        rw [show (fun r : ℝ => ∫ z₂, φ' (B (y + r • u) + z₂) *
            (⟪z₂, B v⟫_ℝ ^ 2 - ‖B v‖ ^ 2) ∂(stdGaussian _)) =
          fun r => (1 : ℝ)⁻¹ ^ 2 * ∫ z₂, φ' (B y + r • B u + (1 : ℝ) • z₂) *
            (⟪z₂, B v⟫_ℝ ^ 2 - ‖B v‖ ^ 2) ∂(stdGaussian _) from
          funext fun _ => by simp [map_add, map_smul]]
        simpa [gaussSmoothThird] using hasDerivAt_gaussSmooth_hermite2_of_bdd hφ'_meas hφ'_bdd
          one_pos (B y) (B u) (B v) 0) w
  rw [hF3]; dsimp only [gaussSmoothThird]; rw [inv_one, one_pow, one_mul]
  calc |∫ z, φ' (B w + (1 : ℝ) • z) * hermite3Mixed z (B u) (B v) ∂(stdGaussian _)|
      ≤ ∫ z, |φ' (B w + (1 : ℝ) • z) * hermite3Mixed z (B u) (B v)| ∂(stdGaussian _) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, |hermite3Mixed z (B u) (B v)| ∂(stdGaussian _) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((memLp_two_hermite3Mixed (B u) (B v)).integrable (by norm_num)).abs
          (ae_of_all _ fun _ => by
            dsimp only; rw [abs_mul]
            simpa using mul_le_mul_of_nonneg_right (hφ'_bdd _) (abs_nonneg _))
    _ ≤ √6 * ‖B u‖ * ‖B v‖ ^ 2 := integral_abs_hermite3Mixed_le (B u) (B v)
    _ ≤ √6 * (‖B‖ * ‖u‖) * (‖B‖ * ‖v‖) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (B.le_opNorm u) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) 2) (by positivity) (by positivity)
    _ = √6 * ‖B‖ ^ 3 * ‖u‖ * ‖v‖ ^ 2 := by ring

/-! ### Section 5: Large-Scale Comparison and Small-Scale Shell Bounds -/

/-- Large-scale comparison bound for `gaussSmoothThird` under an affine layer-cake discrepancy
hypothesis between `W_law` and `multivariateGaussian 0 S`. -/
theorem abs_integral_gaussSmoothThird_sub_le {d : ℕ}
    (W_law : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure W_law]
    (S : Matrix (Fin d) (Fin d) ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ} {B D : ℝ}
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ B)
    (hφ_layer : ∀ (a : ℝ) (c : EuclideanSpace ℝ (Fin d)),
      |∫ x, φ (a • x + c) ∂W_law - ∫ x, φ (a • x + c) ∂(multivariateGaussian 0 S)| ≤ D)
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) (w u v : EuclideanSpace ℝ (Fin d)) :
    |∫ x, gaussSmoothThird φ σ (√t • x + w) u v ∂W_law -
        ∫ x, gaussSmoothThird φ σ (√t • x + w) u v ∂(multivariateGaussian 0 S)| ≤
      √6 * σ⁻¹ ^ 3 * D * ‖u‖ * ‖v‖ ^ 2 := by
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hφ_layer 0 0)
  have hint_h3 : Integrable (fun z => |hermite3Mixed z u v|)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((memLp_two_hermite3Mixed u v).integrable (by norm_num)).abs
  let E : Measure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun μ z => ∫ x, φ (√t • x + (w + σ • z)) ∂μ
  have hswap : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      ∫ x, gaussSmoothThird φ σ (√t • x + w) u v ∂μ =
        σ⁻¹ ^ 3 * ∫ z, E μ z * hermite3Mixed z u v ∂(stdGaussian _) := by
    intro μ _; dsimp [gaussSmoothThird, E]; rw [integral_const_mul]; congr 1
    have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        φ (√t • p.1 + w + σ • p.2) * hermite3Mixed p.2 u v) (μ.prod (stdGaussian _)) :=
      ((hint_h3.comp_snd μ).const_mul B).mono'
        ((hφ_meas.comp (by fun_prop)).mul
          (by unfold hermite3Mixed; fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hφ_bdd _) (abs_nonneg _))
    rw [integral_integral_swap hint]; congr 1; ext z; simp_rw [add_assoc, integral_mul_const]
  have hint_z : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      Integrable (fun z => E μ z * hermite3Mixed z u v) (stdGaussian _) := by
    intro μ _
    have hmz : Measurable (E μ) :=
      (hφ_meas.comp (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => √t • p.2 + (w + σ • p.1)))).stronglyMeasurable
        |>.integral_prod_right'.measurable
    refine (hint_h3.const_mul B).mono'
      (hmz.mul (by unfold hermite3Mixed; fun_prop)).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_integral_le_integral_abs.trans <|
          (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
            (ae_of_all _ fun _ => hφ_bdd _)).trans (by simp)) (abs_nonneg _))
  rw [hswap W_law, hswap (multivariateGaussian 0 S), ← mul_sub,
    ← integral_sub (hint_z W_law) (hint_z (multivariateGaussian 0 S)),
    show (fun z => E W_law z * hermite3Mixed z u v -
      E (multivariateGaussian 0 S) z * hermite3Mixed z u v) =
      fun z => (E W_law z - E (multivariateGaussian 0 S) z) * hermite3Mixed z u v from
      funext fun _ => by ring, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ) 3)]
  calc σ⁻¹ ^ 3 * |∫ z, (E W_law z - E (multivariateGaussian 0 S) z) * hermite3Mixed z u v
          ∂(stdGaussian _)|
      ≤ σ⁻¹ ^ 3 * ∫ z, |(E W_law z - E (multivariateGaussian 0 S) z) * hermite3Mixed z u v|
          ∂(stdGaussian _) := mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ ≤ σ⁻¹ ^ 3 * ∫ z, D * |hermite3Mixed z u v| ∂(stdGaussian _) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (hint_h3.const_mul D) (ae_of_all _ fun z => by
            dsimp only [E]; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hφ_layer √t (w + σ • z)) (abs_nonneg _)))
          (by positivity)
    _ = σ⁻¹ ^ 3 * (D * ∫ z, |hermite3Mixed z u v| ∂(stdGaussian _)) := by rw [integral_const_mul]
    _ ≤ σ⁻¹ ^ 3 * (D * (√6 * ‖u‖ * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_abs_hermite3Mixed_le u v) hD) (by positivity)
    _ = √6 * σ⁻¹ ^ 3 * D * ‖u‖ * ‖v‖ ^ 2 := by ring

private lemma convex_thickening {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex ℝ K) {ε : ℝ} : Convex ℝ (Metric.thickening ε K) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [Metric.mem_thickening_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨y₁, hy₁, hd₁⟩; rcases hx₂ with ⟨y₂, hy₂, hd₂⟩
  refine ⟨a • y₁ + b • y₂, hK hy₁ hy₂ ha hb hab, ?_⟩
  rw [dist_eq_norm] at hd₁ hd₂ ⊢
  rw [show (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) by
    rw [smul_sub, smul_sub]; abel]
  calc ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
    _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ε + b * ε := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'; simp [hd₂]
        · linarith [mul_lt_mul_of_pos_left hd₁ ha', mul_le_mul_of_nonneg_left hd₂.le hb]
    _ = ε := by rw [← add_mul, hab, one_mul]

private lemma whitened_outer_shell_le {d : ℕ}
    (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hAB : ∀ x, A (B x) = x) (hBA : ∀ x, B (A x) = x) (hB_pos : 0 < ‖B‖)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    (c : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ⁻¹' ((fun x => √t • x + c) ⁻¹'
        Metric.thickening ε K \ (fun x => √t • x + c) ⁻¹' K)) ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) * (‖B‖ * ε / √t) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => √t • x + c
  let K' : Set (EuclideanSpace ℝ (Fin d)) := A ⁻¹' (f ⁻¹' K)
  have hK'_conv : Convex ℝ K' := fun x₁ hx₁ x₂ hx₂ a b ha hb hab => by
    change √t • A (a • x₁ + b • x₂) + c ∈ K
    rw [show √t • A (a • x₁ + b • x₂) + c = a • (√t • A x₁ + c) + b • (√t • A x₂ + c) by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, smul_add, smul_comm √t a, smul_comm √t b]
      conv_lhs => rw [show c = a • c + b • c by rw [← add_smul, hab, one_smul]]
      abel]
    exact hK hx₁ hx₂ ha hb hab
  have hsub : A ⁻¹' (f ⁻¹' Metric.thickening ε K \ f ⁻¹' K) ⊆
      Metric.thickening (‖B‖ * ε / √t) K' \ K' := by
    rintro z ⟨hz₂, hz₁⟩; refine ⟨?_, hz₁⟩
    rw [Set.mem_preimage, Metric.mem_thickening_iff] at hz₂
    rcases hz₂ with ⟨y, hyK, hd'⟩; dsimp only [f] at hd'; rw [Metric.mem_thickening_iff]
    refine ⟨(√t)⁻¹ • B (y - c), ?_, ?_⟩
    · change √t • A ((√t)⁻¹ • B (y - c)) + c ∈ K
      have h1 : A ((√t)⁻¹ • B (y - c)) = (√t)⁻¹ • (y - c) := by rw [map_smul, hAB]
      rw [h1, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul, sub_add_cancel]
      exact hyK
    · rw [dist_eq_norm] at hd' ⊢
      have hz_eq : z = (√t)⁻¹ • B (√t • A z) := by
        rw [map_smul, hBA z, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]
      have hdiff : z - (√t)⁻¹ • B (y - c) = (√t)⁻¹ • B ((√t • A z + c) - y) := by
        conv_lhs => rw [hz_eq]
        rw [← smul_sub, ← map_sub]; congr 2; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (√t)⁻¹ * ‖B ((√t • A z + c) - y)‖
          ≤ (√t)⁻¹ * (‖B‖ * ‖(√t • A z + c) - y‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm _) (by positivity)
        _ < (√t)⁻¹ * (‖B‖ * ε) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hd' hB_pos) (by positivity)
        _ = ‖B‖ * ε / √t := by ring
  exact (measureReal_mono hsub).trans (gaussian_outer_shell_le K' hK'_conv (by positivity))

private lemma shell_measureReal_le {d : ℕ} (hd : d ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) (hK_meas : MeasurableSet K)
    {ε D t : ℝ} (hε : 0 < ε) (ht : 0 < t) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (W_law : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure W_law]
    (hΔ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → MeasurableSet C →
      |W_law.real C - (multivariateGaussian 0 S).real C| ≤ D) (c : EuclideanSpace ℝ (Fin d)) :
    W_law.real {x | √t • x + c ∈ Metric.thickening ε K \ K} ≤
      5 * (d : ℝ) ^ (1 / 4 : ℝ) *
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖ * ε / √t) + 2 * D := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹
  have hAB : ∀ x, A (B x) = x := fun x => (toEuclideanCLM_sqrt_mul_inv hS x).1
  have hBA : ∀ x, B (A x) = x := fun x => (toEuclideanCLM_sqrt_mul_inv hS x).2
  have hB_pos : 0 < ‖B‖ := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hAe0 : 0 < ‖A e0‖ := by
      by_contra hle; push Not at hle
      have h0 : e0 = 0 := by rw [← hBA e0, norm_le_zero_iff.mp hle, map_zero]
      rw [h0, norm_zero] at he0; norm_num at he0
    have h1 : 1 ≤ ‖B‖ * ‖A e0‖ := by have := B.le_opNorm (A e0); rwa [hBA e0, he0] at this
    nlinarith
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => √t • x + c
  let E₁ := f ⁻¹' K; let E₂ := f ⁻¹' Metric.thickening ε K
  have hE₁_sub : E₁ ⊆ E₂ := fun _ hx => Metric.self_subset_thickening hε K hx
  have hf_meas : Measurable f := by dsimp only [f]; fun_prop
  have hE₁_meas : MeasurableSet E₁ := hK_meas.preimage hf_meas
  have hE₂_meas : MeasurableSet E₂ := Metric.isOpen_thickening.measurableSet.preimage hf_meas
  have hpre : ∀ {C : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ C → Convex ℝ (f ⁻¹' C) := by
    intro C hC x₁ hx₁ x₂ hx₂ a b ha hb hab; change √t • (a • x₁ + b • x₂) + c ∈ C
    rw [show √t • (a • x₁ + b • x₂) + c = a • (√t • x₁ + c) + b • (√t • x₂ + c) by
      rw [smul_add, smul_add, smul_add, smul_comm √t a, smul_comm √t b]
      conv_lhs => rw [show c = a • c + b • c by rw [← add_smul, hab, one_smul]]
      abel]; exact hC hx₁ hx₂ ha hb hab
  change W_law.real (E₂ \ E₁) ≤ _; rw [measureReal_sdiff hE₁_sub hE₁_meas]
  have hΔ1 := (abs_le.mp (hΔ E₁ (hpre hK) hE₁_meas)).1
  have hΔ2 := (abs_le.mp (hΔ E₂ (hpre (convex_thickening hK)) hE₂_meas)).2
  have hG_diff := (measureReal_sdiff (μ := multivariateGaussian 0 S) hE₁_sub hE₁_meas).symm
  have hG_map : (multivariateGaussian 0 S).real (E₂ \ E₁) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A ⁻¹' (E₂ \ E₁)) := by
    have hAm : Measurable (fun z => (0 : EuclideanSpace ℝ (Fin d)) + A z) :=
      (continuous_const.add A.continuous).measurable
    change ((stdGaussian _).map (fun z => (0 : EuclideanSpace ℝ (Fin d)) + A z)).real (E₂ \ E₁) = _
    rw [Measure.real, Measure.map_apply hAm (hE₂_meas.diff hE₁_meas)]; simp [Measure.real]
  have hG_bound := hG_map ▸ whitened_outer_shell_le A B hAB hBA hB_pos hK hε.le ht c
  linarith

/-- Small-scale Hessian increment bound for a Lipschitz vector field supported in the outer
`ε`-shell of a measurable convex set `K`, controlled by the convex-set discrepancy `D` and the
Ball–Nazarov Gaussian surface area bound. -/
theorem abs_integral_gaussSmoothHess_sub_le_of_lip_shell {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L M ε D : ℝ}
    (hL : 0 ≤ L) (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (hg_bdd : ∀ x, ‖g x‖ ≤ M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) (hK_meas : MeasurableSet K)
    (hε : 0 < ε) (hg_supp : ∀ x, x ∉ Metric.thickening ε K \ K → g x = 0)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (W_law : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure W_law]
    (hΔ : ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → MeasurableSet C →
      |W_law.real C - (multivariateGaussian 0 S).real C| ≤ D)
    {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) (w u v : EuclideanSpace ℝ (Fin d)) :
    |∫ x, (gaussSmoothHess g σ (√t • x + w + u) v v -
        gaussSmoothHess g σ (√t • x + w) v v) ∂W_law| ≤
      σ⁻¹ * L * ‖u‖ * (4 / 5) * ‖v‖ ^ 2 * 2 *
        (5 * (d : ℝ) ^ (1 / 4 : ℝ) *
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖ * ε / √t) + 2 * D) := by
  by_cases hd : d = 0
  · subst hd; have hu0 : u = 0 := Subsingleton.elim u 0; subst hu0; simp
  · have hD : 0 ≤ D := by simpa using hΔ ∅ convex_empty MeasurableSet.empty
    set M_op : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹‖
    set L' : ℝ≥0 := ⟨L, hL⟩; have hL' : (L' : ℝ) = L := rfl
    have hg_cont : Continuous g := (LipschitzWith.of_dist_le_mul (K := L') fun x y => by
      rw [hL', dist_eq_norm, dist_eq_norm]; exact hg_lip x y).continuous
    set T : Set (EuclideanSpace ℝ (Fin d)) := Metric.thickening ε K \ K
    have hT_meas : MeasurableSet T := Metric.isOpen_thickening.measurableSet.diff hK_meas
    let ind : EuclideanSpace ℝ (Fin d) → ℝ := T.indicator (fun _ => (1 : ℝ))
    let S_ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x z =>
      ind (√t • x + w + u + σ • z) + ind (√t • x + w + σ • z)
    have h1_nn : ∀ p, 0 ≤ ind p := Set.indicator_nonneg fun _ _ => zero_le_one
    have h1_le : ∀ p, ind p ≤ 1 := fun p => (le_abs_self _).trans (abs_indicator_one_le T p)
    have hS_nn : ∀ x z, 0 ≤ S_ind x z := fun x z => add_nonneg (h1_nn _) (h1_nn _)
    have hS_le : ∀ x z, S_ind x z ≤ 2 := fun x z => by
      dsimp only [S_ind]
      linarith [h1_le (√t • x + w + u + σ • z), h1_le (√t • x + w + σ • z)]
    have hpt : ∀ p₁ p₂, ‖g p₁ - g p₂‖ ≤ L * ‖p₁ - p₂‖ * (ind p₁ + ind p₂) := by
      intro p₁ p₂; by_cases h1 : p₁ ∈ T
      · exact (hg_lip p₁ p₂).trans (le_mul_of_one_le_right (by positivity)
          (by dsimp [ind]; rw [Set.indicator_of_mem h1]; linarith [h1_nn p₂]))
      · by_cases h2 : p₂ ∈ T
        · exact (hg_lip p₁ p₂).trans (le_mul_of_one_le_right (by positivity)
            (by dsimp [ind]; rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]; norm_num))
        · rw [hg_supp p₁ h1, hg_supp p₂ h2, sub_self, norm_zero]
          dsimp [ind]; rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; simp
    have hS_meas_z : ∀ x, Measurable (fun z => S_ind x z) := fun x =>
      ((measurable_const.indicator hT_meas).comp (by fun_prop)).add
        ((measurable_const.indicator hT_meas).comp (by fun_prop))
    have hdiff_hess : ∀ x : EuclideanSpace ℝ (Fin d),
        |gaussSmoothHess g σ (√t • x + w + u) v v - gaussSmoothHess g σ (√t • x + w) v v| ≤
          σ⁻¹ * (L * ‖u‖ * ‖v‖) * ∫ z, |⟪z, v⟫_ℝ| * S_ind x z ∂(stdGaussian _) := fun x => by
      dsimp only [gaussSmoothHess]
      have hint_g : ∀ y : EuclideanSpace ℝ (Fin d),
          Integrable (fun z => ⟪g (y + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ) (stdGaussian _) := fun y =>
        (((memLp_inner_stdGaussian v 1).integrable le_rfl).abs.const_mul (M * ‖v‖)).mono'
          (((hg_cont.comp (by fun_prop)).inner continuous_const).mul
            (continuous_id.inner continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun _ => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hg_bdd _) (norm_nonneg _))) (abs_nonneg _))
      rw [← mul_sub, ← integral_sub (hint_g _) (hint_g _), abs_mul,
        abs_of_pos (inv_pos.mpr hσ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) ?_ (ae_of_all _ fun z => ?_))
      · refine (((memLp_inner_stdGaussian v 1).integrable le_rfl).abs.const_mul
          (2 * (L * ‖u‖ * ‖v‖))).mono'
          ((measurable_const.mul ((continuous_abs.comp (continuous_id.inner continuous_const))
            |>.measurable.mul (hS_meas_z x)))).aestronglyMeasurable (ae_of_all _ fun z => by
            have := hS_nn x z
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            calc L * ‖u‖ * ‖v‖ * (|⟪z, v⟫_ℝ| * S_ind x z)
                ≤ L * ‖u‖ * ‖v‖ * (|⟪z, v⟫_ℝ| * 2) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hS_le x z) (abs_nonneg _)) (by positivity)
              _ = 2 * (L * ‖u‖ * ‖v‖) * |⟪z, v⟫_ℝ| := by ring)
      · dsimp only
        rw [show ⟪g (√t • x + w + u + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ -
            ⟪g (√t • x + w + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ =
            ⟪g (√t • x + w + u + σ • z) - g (√t • x + w + σ • z), v⟫_ℝ * ⟪z, v⟫_ℝ by
          rw [inner_sub_left]; ring, abs_mul]
        have h2 := hpt (√t • x + w + u + σ • z) (√t • x + w + σ • z)
        rw [show (√t • x + w + u + σ • z) - (√t • x + w + σ • z) = u by abel] at h2
        calc |⟪g (√t • x + w + u + σ • z) - g (√t • x + w + σ • z), v⟫_ℝ| * |⟪z, v⟫_ℝ|
            ≤ ‖g (√t • x + w + u + σ • z) - g (√t • x + w + σ • z)‖ * ‖v‖ * |⟪z, v⟫_ℝ| :=
              mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ (L * ‖u‖ * S_ind x z) * ‖v‖ * |⟪z, v⟫_ℝ| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
                (abs_nonneg _)
          _ = L * ‖u‖ * ‖v‖ * (|⟪z, v⟫_ℝ| * S_ind x z) := by ring
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          |⟪p.2, v⟫_ℝ| * S_ind p.1 p.2) (W_law.prod (stdGaussian _)) :=
      ((((memLp_inner_stdGaussian v 1).integrable le_rfl).abs.comp_snd W_law).const_mul 2).mono'
        (((continuous_abs.comp (continuous_id.inner continuous_const)).measurable.comp
          measurable_snd).mul (((measurable_const.indicator hT_meas).comp (by fun_prop)).add
            ((measurable_const.indicator hT_meas).comp (by fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          have := hS_nn p.1 p.2; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [hS_le p.1 p.2, abs_nonneg ⟪p.2, v⟫_ℝ])
    calc |∫ x, (gaussSmoothHess g σ (√t • x + w + u) v v -
            gaussSmoothHess g σ (√t • x + w) v v) ∂W_law|
        ≤ ∫ x, |gaussSmoothHess g σ (√t • x + w + u) v v -
            gaussSmoothHess g σ (√t • x + w) v v| ∂W_law := abs_integral_le_integral_abs
      _ ≤ ∫ x, σ⁻¹ * (L * ‖u‖ * ‖v‖) * ∫ z, |⟪z, v⟫_ℝ| * S_ind x z ∂(stdGaussian _) ∂W_law :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hint_prod.integral_prod_left.const_mul _) (ae_of_all _ hdiff_hess)
      _ = σ⁻¹ * (L * ‖u‖ * ‖v‖) * ∫ z, ∫ x, |⟪z, v⟫_ℝ| * S_ind x z ∂W_law ∂(stdGaussian _) := by
          rw [integral_const_mul, integral_integral_swap hint_prod]
      _ ≤ σ⁻¹ * (L * ‖u‖ * ‖v‖) * ∫ z, |⟪z, v⟫_ℝ| *
            (2 * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (M_op * ε / √t) + 2 * D)) ∂(stdGaussian _) := by
          refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (ae_of_all _ fun z => integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hS_nn x z))
            (((memLp_inner_stdGaussian v 1).integrable le_rfl).abs.mul_const _)
            (ae_of_all _ fun z => ?_)) (by positivity)
          dsimp only; rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hi : ∀ c : EuclideanSpace ℝ (Fin d), Integrable (fun x => ind (√t • x + c)) W_law :=
            fun c => (integrable_const 1).mono'
              ((measurable_const.indicator hT_meas).comp (by fun_prop)).aestronglyMeasurable
              (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_indicator_one_le T _)
          have hprob : ∀ c : EuclideanSpace ℝ (Fin d),
              ∫ x, ind (√t • x + c) ∂W_law = W_law.real {x | √t • x + c ∈ T} := fun c => by
            have heq : (fun x => ind (√t • x + c)) =
                ((fun x => √t • x + c) ⁻¹' T).indicator (fun _ => (1 : ℝ)) :=
              funext fun x => by by_cases hx : √t • x + c ∈ T <;> simp [ind, Set.indicator, hx]
            rw [heq, integral_indicator (hT_meas.preimage (by fun_prop)),
              setIntegral_const, smul_eq_mul, mul_one]; rfl
          rw [show (fun x => S_ind x z) = fun x => ind (√t • x + (w + u + σ • z)) +
                ind (√t • x + (w + σ • z)) from funext fun _ => by dsimp [S_ind]; congr 2 <;> abel,
            integral_add (hi _) (hi _), hprob _, hprob _]
          linarith [shell_measureReal_le hd hK hK_meas hε ht hS W_law hΔ (w + u + σ • z),
            shell_measureReal_le hd hK hK_meas hε ht hS W_law hΔ (w + σ • z)]
      _ = σ⁻¹ * (L * ‖u‖ * ‖v‖) * ((∫ z, |⟪z, v⟫_ℝ| ∂(stdGaussian _)) *
            (2 * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (M_op * ε / √t) + 2 * D))) := by
          rw [integral_mul_const]
      _ ≤ σ⁻¹ * (L * ‖u‖ * ‖v‖) * (((4 / 5) * ‖v‖) *
            (2 * (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (M_op * ε / √t) + 2 * D))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (integral_abs_inner_stdGaussian_le v) (by positivity)) (by positivity)
      _ = σ⁻¹ * L * ‖u‖ * (4 / 5) * ‖v‖ ^ 2 * 2 *
            (5 * (d : ℝ) ^ (1 / 4 : ℝ) * (M_op * ε / √t) + 2 * D) := by ring

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

private example :
    ∃ (d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (y u v : EuclideanSpace ℝ (Fin d)) (σ : ℝ),
      0 < σ ∧ (∀ x, |φ x| ≤ 1) ∧ (∀ x, HasFDerivAt φ (innerSL ℝ (g x)) x) ∧
      Continuous g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      HasDerivAt (fun s : ℝ => gaussSmoothHess g σ (y + s • u) v v)
        (gaussSmoothThird φ σ y u v) 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z => Real.sin (z 0)) (innerSL ℝ (Real.cos (x 0) • e)) x := fun x => by
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) => z 0) (innerSL ℝ e) x := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 1) => z 0) = (innerSL ℝ e) from funext fun z => by
        simp [e, innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_right]]
      exact (innerSL ℝ e).hasFDerivAt
    have hc := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hcoord
    rwa [show Real.cos (x 0) • (innerSL ℝ e) = innerSL ℝ (Real.cos (x 0) • e) from by
      ext z; simp [innerSL_apply_apply]] at hc
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos (x 0) • e) :=
    (Real.continuous_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).smul continuous_const
  have hgbdd : ∀ x : EuclideanSpace ℝ (Fin 1), ‖Real.cos (x 0) • e‖ ≤ 1 := fun x => by
    rw [norm_smul, Real.norm_eq_abs, show ‖e‖ = 1 by simp [e], mul_one]
    exact Real.abs_cos_le_one (x 0)
  exact ⟨1, fun x => Real.sin (x 0), fun x => Real.cos (x 0) • e, 0, e, e, 1, one_pos,
    fun x => Real.abs_sin_le_one (x 0), hderiv, hcont, hgbdd, by
    simpa using hasDerivAt_gaussSmoothHess_diag (B := 1) (M := 1)
      (fun x => Real.abs_sin_le_one (x 0)) hderiv hcont hgbdd one_pos 0 e e 0⟩

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianHermiteCalculus
