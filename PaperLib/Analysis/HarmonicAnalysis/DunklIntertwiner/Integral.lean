module

public import PaperLib.Analysis.HarmonicAnalysis.DunklIntertwiner.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Beta-Kernel Integral Intertwiner and Gaussian `L²` Theory

Develops the Beta-kernel integral representation `PaperLib.Real.dunklIntertwinerIntegral` of the
one-dimensional Dunkl intertwining operator for `0 < μ`, its `C^1` intertwining identity with
`_root_.Polynomial.dunklAnalyticOp`, its agreement with `PaperLib.Polynomial.dunklIntertwiner` on
`ℝ[X]`, the complete orthonormal physicists' Hermite Hilbert basis
`PaperLib.MeasureTheory.physicistsHermiteHilbertBasis` of
`Lp 𝕜 2 PaperLib.MeasureTheory.gaussianExpSqMeasure`, and the bounded continuous linear extension
`PaperLib.Real.dunklIntertwinerCLM` on `Lp ℝ 2 PaperLib.MeasureTheory.gaussianExpSqMeasure`.

## Main declarations

* `PaperLib.Real.dunklIntertwinerConst`, `PaperLib.Real.dunklIntertwinerConst_def`,
  `PaperLib.Real.dunklIntertwinerConst_pos`, `PaperLib.Real.dunklIntertwinerConst_eq_gamma_div`,
  `PaperLib.Real.dunklIntertwinerKernel`, `PaperLib.Real.dunklIntertwinerKernel_def`,
  `PaperLib.Real.dunklIntertwinerKernel_pos`, `PaperLib.Real.dunklIntertwinerKernel_nonneg`,
  `PaperLib.Real.intervalIntegrable_abs_rpow_mul_dunklIntertwinerKernel`,
  `PaperLib.Real.integrableOn_abs_rpow_mul_dunklIntertwinerKernel`,
  `PaperLib.Real.intervalIntegrable_dunklIntertwinerKernel`,
  `PaperLib.Real.integral_abs_rpow_mul_dunklIntertwinerKernel`,
  `PaperLib.Real.integral_dunklIntertwinerKernel`,
  `PaperLib.Real.integral_pow_mul_dunklIntertwinerKernel`.
* `PaperLib.Real.dunklIntertwinerIntegral`, `PaperLib.Real.dunklIntertwinerIntegral_def`,
  `PaperLib.Real.dunklIntertwinerIntegral_zero_at`, `PaperLib.Real.dunklIntertwinerIntegral_neg`,
  `PaperLib.Real.dunklIntertwinerIntegral_pow`,
  `PaperLib.Real.eval_dunklIntertwiner_eq_dunklIntertwinerIntegral`,
  `PaperLib.Real.continuous_dunklIntertwinerIntegral`,
  `PaperLib.Real.hasDerivAt_dunklIntertwinerIntegral`,
  `PaperLib.Real.contDiff_dunklIntertwinerIntegral`,
  `PaperLib.Real.dunklAnalyticOp_dunklIntertwinerIntegral`.
* `PaperLib.MeasureTheory.gaussianExpSqMeasure`,
  `PaperLib.MeasureTheory.gaussianExpSqMeasure_def`,
  `PaperLib.MeasureTheory.instIsNegInvariant_gaussianExpSqMeasure`,
  `PaperLib.MeasureTheory.physicistsHermiteNormConst`,
  `PaperLib.MeasureTheory.physicistsHermiteNormConst_def`,
  `PaperLib.MeasureTheory.physicistsHermiteNormConst_pos`,
  `PaperLib.MeasureTheory.integral_physicistsHermite_mul_exp_neg_sq`,
  `PaperLib.MeasureTheory.physicistsHermiteHilbertBasis`,
  `PaperLib.MeasureTheory.coeFn_physicistsHermiteHilbertBasis`,
  `PaperLib.MeasureTheory.memLp_poly_gaussianExpSqMeasure`,
  `PaperLib.MeasureTheory.polyToGaussianLp`, `PaperLib.MeasureTheory.polyToGaussianLp_def`,
  `PaperLib.MeasureTheory.polyToGaussianLp_apply`,
  `PaperLib.MeasureTheory.physicistsHermiteHilbertBasis_eq_smul_polyToGaussianLp`,
  `PaperLib.MeasureTheory.dense_span_physicistsHermite`.
* `PaperLib.Real.dunklIntertwinerBound`, `PaperLib.Real.dunklIntertwinerBound_def`,
  `PaperLib.Real.dunklIntertwinerBound_pos`,
  `PaperLib.Real.integral_abs_rpow_neg_half_mul_dunklIntertwinerKernel`,
  `PaperLib.Real.memLp_dunklIntertwinerIntegral`, `PaperLib.Real.dunklIntertwinerCLM`,
  `PaperLib.Real.norm_dunklIntertwinerCLM_le`, `PaperLib.Real.coeFn_dunklIntertwinerCLM`,
  `PaperLib.Real.dunklIntertwinerCLM_polyToGaussianLp`.

## References

* C. F. Dunkl, *Integral Kernels with Reflection Group Invariance*, Canad. J. Math. 43 (1991),
  no. 6, 1213–1227, doi:10.4153/cjm-1991-069-8.
* M. Rösler, *Positivity of Dunkl's intertwining operator*, Duke Math. J. 98 (1999), no. 3,
  445–463, doi:10.1215/s0012-7094-99-09813-7.
* M. Rösler, *A positive radial product formula for the Dunkl kernel*, Trans. Amer. Math. Soc.
  355 (2003), no. 6, 2413–2438, doi:10.1090/s0002-9947-03-03235-5.
* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed., Cambridge
  University Press, 2014, doi:10.1017/cbo9781107786134.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, doi:10.1515/9781400883899.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter Finset _root_.MeasureTheory ProbabilityTheory _root_.Polynomial Set
open scoped ENNReal NNReal Nat Topology

/-! ### Section 1: Beta-Kernel Normalization and Moment Integrals -/

namespace PaperLib.Real

/-- Normalization constant `b_μ = 2^{-2μ} * Γ(2μ + 1) / (Γ(μ) * Γ(μ + 1))` of the one-dimensional
Dunkl Beta intertwining kernel. -/
def dunklIntertwinerConst (μ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(2 * μ)) * _root_.Real.Gamma (2 * μ + 1) /
    (_root_.Real.Gamma μ * _root_.Real.Gamma (μ + 1))

/-- Definitional expansion of `PaperLib.Real.dunklIntertwinerConst`. -/
theorem dunklIntertwinerConst_def (μ : ℝ) :
    dunklIntertwinerConst μ =
      (2 : ℝ) ^ (-(2 * μ)) * _root_.Real.Gamma (2 * μ + 1) /
        (_root_.Real.Gamma μ * _root_.Real.Gamma (μ + 1)) := by rfl

/-- Legendre duplication simplification for `0 < μ`:
`2^{-2μ} Γ(2μ + 1) / (Γ(μ) Γ(μ + 1)) = Γ(μ + 1/2) / (√π * Γ(μ))`. -/
theorem dunklIntertwinerConst_eq_gamma_div {μ : ℝ} (hμ : 0 < μ) :
    dunklIntertwinerConst μ =
      _root_.Real.Gamma (μ + 1 / 2) / (_root_.Real.sqrt _root_.Real.pi * _root_.Real.Gamma μ) := by
  have hdup := _root_.Real.Gamma_mul_Gamma_add_half μ
  have hpow : (2 : ℝ) ^ (1 - 2 * μ) = 2 * (2 : ℝ) ^ (-(2 * μ)) := by
    rw [sub_eq_add_neg, _root_.Real.rpow_add two_pos, _root_.Real.rpow_one]
  have hΓμ : _root_.Real.Gamma μ ≠ 0 := (_root_.Real.Gamma_pos_of_pos hμ).ne'
  have h2μ : 2 * μ ≠ 0 := (mul_pos two_pos hμ).ne'
  have hsqrt : _root_.Real.sqrt _root_.Real.pi ≠ 0 :=
    (_root_.Real.sqrt_pos.mpr _root_.Real.pi_pos).ne'
  rw [dunklIntertwinerConst_def, _root_.Real.Gamma_add_one h2μ, _root_.Real.Gamma_add_one hμ.ne',
    div_eq_div_iff (mul_ne_zero hΓμ (mul_ne_zero hμ.ne' hΓμ)) (mul_ne_zero hsqrt hΓμ)]
  have hdup' : _root_.Real.Gamma μ * _root_.Real.Gamma (μ + 1 / 2) =
      _root_.Real.Gamma (2 * μ) * (2 * (2 : ℝ) ^ (-(2 * μ))) * _root_.Real.sqrt _root_.Real.pi := by
    rw [← hpow]; exact hdup
  linear_combination (-(μ * _root_.Real.Gamma μ)) * hdup'

/-- Positivity of `PaperLib.Real.dunklIntertwinerConst μ` for `0 < μ`. -/
theorem dunklIntertwinerConst_pos {μ : ℝ} (hμ : 0 < μ) : 0 < dunklIntertwinerConst μ := by
  rw [dunklIntertwinerConst_eq_gamma_div hμ]
  exact div_pos (_root_.Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (_root_.Real.sqrt_pos.mpr _root_.Real.pi_pos) (_root_.Real.Gamma_pos_of_pos hμ))

/-- Asymmetric Beta intertwining kernel `K_μ(t) = b_μ * (1 - t) ^ (μ - 1) * (1 + t) ^ μ`. -/
def dunklIntertwinerKernel (μ t : ℝ) : ℝ :=
  dunklIntertwinerConst μ * (1 - t) ^ (μ - 1) * (1 + t) ^ μ

/-- Definitional expansion of `PaperLib.Real.dunklIntertwinerKernel`. -/
theorem dunklIntertwinerKernel_def (μ t : ℝ) :
    dunklIntertwinerKernel μ t =
      dunklIntertwinerConst μ * (1 - t) ^ (μ - 1) * (1 + t) ^ μ := by rfl

/-- Strict positivity of `dunklIntertwinerKernel μ t` on `(-1, 1)` for `0 < μ`. -/
theorem dunklIntertwinerKernel_pos {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 < dunklIntertwinerKernel μ t :=
  mul_pos (mul_pos (dunklIntertwinerConst_pos hμ)
    (_root_.Real.rpow_pos_of_pos (by linarith [ht.2]) _))
    (_root_.Real.rpow_pos_of_pos (by linarith [ht.1]) _)

/-- Nonnegativity of `dunklIntertwinerKernel μ t` on `[-1, 1]` for `0 < μ`. -/
theorem dunklIntertwinerKernel_nonneg {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ dunklIntertwinerKernel μ t :=
  mul_nonneg (mul_nonneg (dunklIntertwinerConst_pos hμ).le
    (_root_.Real.rpow_nonneg (by linarith [ht.2]) _))
      (_root_.Real.rpow_nonneg (by linarith [ht.1]) _)

private lemma dunklIntertwinerKernel_eq_one_sub_sq {μ t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    dunklIntertwinerKernel μ t =
      dunklIntertwinerConst μ * (1 - t ^ 2) ^ (μ - 1) * (1 + t) := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hpt : 0 < 1 + t := by linarith [ht.1]
  have hsq : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have hpow : (1 + t) ^ μ = (1 + t) ^ (μ - 1) * (1 + t) := by
    rw [← _root_.Real.rpow_add_one hpt.ne', sub_add_cancel]
  rw [dunklIntertwinerKernel_def, hsq, _root_.Real.mul_rpow h1t.le hpt.le, hpow]
  ring

private lemma measurable_dunklIntertwinerKernel (μ : ℝ) :
    Measurable (dunklIntertwinerKernel μ) := by
  have h : dunklIntertwinerKernel μ = fun t ↦
      dunklIntertwinerConst μ * (1 - t) ^ (μ - 1) * (1 + t) ^ μ := by
    ext t; rw [dunklIntertwinerKernel_def]
  rw [h]
  exact ((measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
    ((measurable_const.add measurable_id).pow_const _))

/-- Interval integrability of `|t| ^ α * K_μ(t)` on `[-1, 1]` for `0 < μ` and `-1 < α`. -/
theorem intervalIntegrable_abs_rpow_mul_dunklIntertwinerKernel {μ α : ℝ} (hμ : 0 < μ)
    (hα : -1 < α) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ t) volume (-1) 1 := by
  have hleft :
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ t) volume (-1) 0 := by
    have hsing := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := (-1 : ℝ)) (q := (0 : ℝ)) (α := μ) (β := α) (by linarith) hα
    have hcont : ContinuousOn (fun t : ℝ ↦ dunklIntertwinerConst μ * (1 - t) ^ (μ - 1))
        (Set.uIcc (-1 : ℝ) 0) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_)
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      exact Or.inl (by linarith [ht.2])
    refine IntervalIntegrable.congr_uIoo (IntervalIntegrable.mul_continuousOn hsing hcont)
      fun t ht ↦ ?_
    rw [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    rw [dunklIntertwinerKernel_def, sub_neg_eq_add, abs_of_pos (by linarith [ht.1] : 0 < t + 1),
      add_comm t 1, sub_zero]
    ring
  have hright :
      IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ t) volume 0 1 := by
    have hsing := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := (0 : ℝ)) (q := (1 : ℝ)) (α := α) (β := μ - 1) hα (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ dunklIntertwinerConst μ * (1 + t) ^ μ)
        (Set.uIcc (0 : ℝ) 1) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_)
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact Or.inl (by linarith [ht.1])
    refine IntervalIntegrable.congr_uIoo (IntervalIntegrable.mul_continuousOn hsing hcont)
      fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    rw [dunklIntertwinerKernel_def, sub_zero, abs_sub_comm,
      abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
    ring
  exact hleft.trans hright

/-- Open-interval integrability of `|t| ^ α * K_μ(t)` on `(-1, 1)` for `0 < μ` and `-1 < α`. -/
theorem integrableOn_abs_rpow_mul_dunklIntertwinerKernel {μ α : ℝ} (hμ : 0 < μ) (hα : -1 < α) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ t) (Ioo (-1) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    (intervalIntegrable_abs_rpow_mul_dunklIntertwinerKernel hμ hα)

/-- Interval integrability of `K_μ(t)` on `[-1, 1]` for `0 < μ`. -/
theorem intervalIntegrable_dunklIntertwinerKernel {μ : ℝ} (hμ : 0 < μ) :
    IntervalIntegrable (dunklIntertwinerKernel μ) volume (-1) 1 := by
  simpa using intervalIntegrable_abs_rpow_mul_dunklIntertwinerKernel hμ (α := 0) (by norm_num)

private lemma intervalIntegrable_cont_mul_kernel {μ : ℝ} (hμ : 0 < μ) {h : ℝ → ℝ}
    (hh : Continuous h) :
    IntervalIntegrable (fun t : ℝ ↦ h t * dunklIntertwinerKernel μ t) volume (-1) 1 :=
  IntervalIntegrable.continuousOn_mul (intervalIntegrable_dunklIntertwinerKernel hμ) hh.continuousOn

private lemma integral_rpow_mul_one_sub_sq_Ioo {α μ : ℝ} (hα : -1 < α) (hμ : 0 < μ) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ α * (1 - t ^ 2) ^ (μ - 1) =
      ProbabilityTheory.beta ((α + 1) / 2) μ / 2 := by
  have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    have hfun : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t ^ (2 : ℝ) :=
      funext fun t ↦ (_root_.Real.rpow_two t).symm
    rw [hfun]
    exact _root_.Real.image_rpow_Ioo_zero_one two_pos
  have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    have hx' : 0 ≤ x := hx.1.le
    have hy' : 0 ≤ y := hy.1.le
    nlinarith [sq_nonneg (x - y)]
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * t) (Ioo 0 1) t :=
    fun t _ ↦ ((hasDerivAt_pow 2 t).congr_deriv (by norm_num)).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun s : ℝ ↦ s ^ ((α + 1) / 2 - 1) * (1 - s) ^ (μ - 1))
  rw [himg] at hcov
  have hpt :
      ∫ t in Ioo (0 : ℝ) 1,
          |2 * t| • ((t ^ 2) ^ ((α + 1) / 2 - 1) * (1 - t ^ 2) ^ (μ - 1)) =
        2 * ∫ t in Ioo (0 : ℝ) 1, t ^ α * (1 - t ^ 2) ^ (μ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos ht0), ← _root_.Real.rpow_two t,
      ← _root_.Real.rpow_mul ht0.le]
    have hexp : t * t ^ ((2 : ℝ) * ((α + 1) / 2 - 1)) = t ^ α := by
      rw [mul_comm, ← _root_.Real.rpow_add_one ht0.ne']
      congr 1; ring
    rw [← hexp]; ring
  have hrhs :
      ∫ s in Ioo (0 : ℝ) 1, s ^ ((α + 1) / 2 - 1) * (1 - s) ^ (μ - 1) =
        ProbabilityTheory.beta ((α + 1) / 2) μ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hμ
  rw [← hcov, hrhs] at hpt
  linarith

/-- **Unified Beta-kernel absolute-power moment**: for `0 < μ` and `-1 < α`,
`∫ t in (-1 : ℝ)..1, |t| ^ α * K_μ(t) = b_μ * Β((α + 1) / 2, μ)`. -/
theorem integral_abs_rpow_mul_dunklIntertwinerKernel {μ α : ℝ} (hμ : 0 < μ) (hα : -1 < α) :
    ∫ t in (-1 : ℝ)..1, |t| ^ α * dunklIntertwinerKernel μ t =
      dunklIntertwinerConst μ * ProbabilityTheory.beta ((α + 1) / 2) μ := by
  have hint := integrableOn_abs_rpow_mul_dunklIntertwinerKernel hμ hα
  have hsplit :
      ∫ t in (-1 : ℝ)..1, |t| ^ α * dunklIntertwinerKernel μ t =
        ∫ t in Ioo (-1 : ℝ) 1, |t| ^ α * dunklIntertwinerKernel μ t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hint_even :
      IntegrableOn (fun t : ℝ ↦ dunklIntertwinerConst μ * (|t| ^ α * (1 - t ^ 2) ^ (μ - 1)))
        (Ioo (-1) 1) := by
    have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ (-t))
        (Ioo (-1) 1) := by
      have hcomp := (IntervalIntegrable.iff_comp_neg (a := (1 : ℝ)) (b := -1)
        (f := fun t : ℝ ↦ |t| ^ α * dunklIntertwinerKernel μ t)
        (by rw [min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]; simp)).mp
        (intervalIntegrable_abs_rpow_mul_dunklIntertwinerKernel hμ hα).symm
      rw [neg_neg] at hcomp
      exact IntegrableOn.congr_fun
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hcomp)
        (fun t _ ↦ by simp) measurableSet_Ioo
    refine IntegrableOn.congr_fun ((hint.add hneg).div_const 2) (fun t ht ↦ ?_) measurableSet_Ioo
    have hnt : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp only [Pi.add_apply]
    rw [dunklIntertwinerKernel_eq_one_sub_sq ht, dunklIntertwinerKernel_eq_one_sub_sq hnt, neg_sq]
    ring
  have hint_odd :
      IntegrableOn (fun t : ℝ ↦ dunklIntertwinerConst μ * (|t| ^ α * t * (1 - t ^ 2) ^ (μ - 1)))
        (Ioo (-1) 1) := by
    refine IntegrableOn.congr_fun (hint.sub hint_even) (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [Pi.sub_apply]
    rw [dunklIntertwinerKernel_eq_one_sub_sq ht]
    ring
  have hdecomp :
      ∫ t in Ioo (-1 : ℝ) 1, |t| ^ α * dunklIntertwinerKernel μ t =
        (∫ t in Ioo (-1 : ℝ) 1, dunklIntertwinerConst μ * (|t| ^ α * (1 - t ^ 2) ^ (μ - 1))) +
          ∫ t in Ioo (-1 : ℝ) 1,
            dunklIntertwinerConst μ * (|t| ^ α * t * (1 - t ^ 2) ^ (μ - 1)) := by
    rw [← integral_add hint_even hint_odd]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [dunklIntertwinerKernel_eq_one_sub_sq ht]
    ring
  have hodd_zero :
      ∫ t in Ioo (-1 : ℝ) 1,
          dunklIntertwinerConst μ * (|t| ^ α * t * (1 - t ^ 2) ^ (μ - 1)) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_eq_zero_of_odd (fun t ↦ by simp) 1
  have heven_val :
      ∫ t in Ioo (-1 : ℝ) 1, dunklIntertwinerConst μ * (|t| ^ α * (1 - t ^ 2) ^ (μ - 1)) =
        dunklIntertwinerConst μ * ProbabilityTheory.beta ((α + 1) / 2) μ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul]
    have hint_symm :
        IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * (1 - t ^ 2) ^ (μ - 1)) volume (-1) 1 := by
      have hpos := dunklIntertwinerConst_pos hμ
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact IntegrableOn.congr_fun (hint_even.const_mul (dunklIntertwinerConst μ)⁻¹)
        (fun t _ ↦ by field_simp [hpos.ne']) measurableSet_Ioo
    have h01 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * (1 - t ^ 2) ^ (μ - 1)) volume 0 1 :=
      hint_symm.mono_set (Set.uIcc_subset_uIcc (by norm_num [Set.uIcc_of_le]) Set.right_mem_uIcc)
    have hneg0 : IntervalIntegrable (fun t : ℝ ↦ |t| ^ α * (1 - t ^ 2) ^ (μ - 1)) volume (-1) 0 :=
      hint_symm.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by norm_num [Set.uIcc_of_le]))
    have hcomp : ∫ t in (-1 : ℝ)..0, |t| ^ α * (1 - t ^ 2) ^ (μ - 1) =
        ∫ t in (0 : ℝ)..1, |t| ^ α * (1 - t ^ 2) ^ (μ - 1) := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun t : ℝ ↦ |t| ^ α * (1 - t ^ 2) ^ (μ - 1))
      simpa [neg_zero, abs_neg, neg_sq] using hc.symm
    have h01_eq : ∫ t in (0 : ℝ)..1, |t| ^ α * (1 - t ^ 2) ^ (μ - 1) =
        ∫ t in Ioo (0 : ℝ) 1, t ^ α * (1 - t ^ 2) ^ (μ - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg0 h01, hcomp, h01_eq,
      integral_rpow_mul_one_sub_sq_Ioo hα hμ]
    ring
  rw [hsplit, hdecomp, hodd_zero, add_zero, heven_val]

/-- Probability normalization of the Beta intertwining kernel for `0 < μ`:
`∫ t in (-1 : ℝ)..1, K_μ(t) = 1`. -/
theorem integral_dunklIntertwinerKernel {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (-1 : ℝ)..1, dunklIntertwinerKernel μ t = 1 := by
  have h := integral_abs_rpow_mul_dunklIntertwinerKernel hμ (α := 0) (by norm_num)
  simp only [_root_.Real.rpow_zero, one_mul, zero_add] at h
  rw [h, dunklIntertwinerConst_eq_gamma_div hμ, ProbabilityTheory.beta,
    _root_.Real.Gamma_one_half_eq]
  have hΓμ : _root_.Real.Gamma μ ≠ 0 := (_root_.Real.Gamma_pos_of_pos hμ).ne'
  have hΓh : _root_.Real.Gamma (1 / 2 + μ) ≠ 0 := (_root_.Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : _root_.Real.sqrt _root_.Real.pi ≠ 0 :=
    (_root_.Real.sqrt_pos.mpr _root_.Real.pi_pos).ne'
  rw [add_comm (1 / 2) μ] at hΓh ⊢
  field_simp [hΓμ, hΓh, hsqrt]

/-- **Monomial moments of the Beta intertwining kernel**: for `0 < μ` and `k : ℕ`,
`∫ t in (-1 : ℝ)..1, t ^ k * K_μ(t) = PaperLib.Polynomial.dunklIntertwinerCoeff ℝ μ k`. -/
theorem integral_pow_mul_dunklIntertwinerKernel {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ k * dunklIntertwinerKernel μ t =
      PaperLib.Polynomial.dunklIntertwinerCoeff ℝ μ k := by
  have heval_even : ∀ m : ℕ,
      ∫ t in (-1 : ℝ)..1, t ^ (2 * m) * dunklIntertwinerKernel μ t =
        PaperLib.Polynomial.dunklIntertwinerCoeff ℝ μ (2 * m) := by
    intro m
    have h := integral_abs_rpow_mul_dunklIntertwinerKernel hμ (α := ((2 * m : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m)])
    have hpt : ∀ t : ℝ, |t| ^ ((2 * m : ℕ) : ℝ) * dunklIntertwinerKernel μ t =
        t ^ (2 * m) * dunklIntertwinerKernel μ t := fun t ↦ by
      rw [_root_.Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hpt] at h
    rw [h, dunklIntertwinerConst_eq_gamma_div hμ, ProbabilityTheory.beta,
      show (((2 * m : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (m : ℝ) by push_cast; ring,
      show (1 / 2 : ℝ) + (m : ℝ) + μ = (μ + 1 / 2) + (m : ℝ) by ring,
      PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul]
    have hpoch1 : (ascPochhammer ℝ m).eval (2⁻¹ : ℝ) =
        _root_.Real.Gamma (1 / 2 + (m : ℝ)) / _root_.Real.Gamma (1 / 2) := by
      rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
      exact (_root_.Real.Gamma_add_nat_div_Gamma_eq (n := m) (1 / 2) fun j ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) j]).symm
    have hpoch2 : (ascPochhammer ℝ m).eval (μ + 2⁻¹) =
        _root_.Real.Gamma (μ + 1 / 2 + (m : ℝ)) / _root_.Real.Gamma (μ + 1 / 2) := by
      rw [show μ + (2⁻¹ : ℝ) = μ + 1 / 2 by ring]
      exact (_root_.Real.Gamma_add_nat_div_Gamma_eq (n := m) (μ + 1 / 2) fun j ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) j]).symm
    have hΓ12 : _root_.Real.Gamma (1 / 2) = _root_.Real.sqrt _root_.Real.pi :=
      _root_.Real.Gamma_one_half_eq
    have hΓμ : _root_.Real.Gamma μ ≠ 0 := (_root_.Real.Gamma_pos_of_pos hμ).ne'
    have hΓm : _root_.Real.Gamma (μ + 1 / 2 + (m : ℝ)) ≠ 0 :=
      (_root_.Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
    have hΓh : _root_.Real.Gamma (μ + 1 / 2) ≠ 0 := (_root_.Real.Gamma_pos_of_pos (by linarith)).ne'
    have hsqrt : _root_.Real.sqrt _root_.Real.pi ≠ 0 :=
      (_root_.Real.sqrt_pos.mpr _root_.Real.pi_pos).ne'
    rw [hpoch1, hpoch2, hΓ12]
    field_simp [hΓμ, hΓm, hΓh, hsqrt]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]; exact heval_even m
  · have hKneg : IntervalIntegrable (fun t : ℝ ↦ dunklIntertwinerKernel μ (-t)) volume (-1) 1 :=
      (IntervalIntegrable.iff_comp_neg).mpr
        (by simpa using (intervalIntegrable_dunklIntertwinerKernel hμ).symm)
    have hpow_int : ∀ r : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ t ^ r * dunklIntertwinerKernel μ t) volume (-1) 1 := fun r ↦
      intervalIntegrable_cont_mul_kernel hμ (continuous_pow r)
    have hpow_neg_int : ∀ r : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ t ^ r * dunklIntertwinerKernel μ (-t)) volume (-1) 1 := fun r ↦
      IntervalIntegrable.continuousOn_mul hKneg (continuous_pow r).continuousOn
    have hodd_neg :
        ∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) * dunklIntertwinerKernel μ (-t) =
          -∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) * dunklIntertwinerKernel μ t := by
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun t : ℝ ↦ t ^ (2 * m + 1) * dunklIntertwinerKernel μ (-t))
      simp only [neg_neg, Odd.neg_pow (odd_two_mul_add_one m), neg_mul] at hc
      rw [intervalIntegral.integral_neg] at hc
      linarith
    have heven_neg :
        ∫ t in (-1 : ℝ)..1, t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ (-t) =
          ∫ t in (-1 : ℝ)..1, t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ t := by
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun t : ℝ ↦ t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ (-t))
      simp only [neg_neg, (even_two_mul (m + 1)).neg_pow] at hc
      exact hc.symm
    have hsub_eq :
        ∫ t in (-1 : ℝ)..1,
            t ^ (2 * m + 1) * (dunklIntertwinerKernel μ t - dunklIntertwinerKernel μ (-t)) =
          ∫ t in (-1 : ℝ)..1,
            t ^ (2 * (m + 1)) * (dunklIntertwinerKernel μ t + dunklIntertwinerKernel μ (-t)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hnt : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [dunklIntertwinerKernel_eq_one_sub_sq ht, dunklIntertwinerKernel_eq_one_sub_sq hnt,
        neg_sq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      ring
    have hdiff_split :
        ∫ t in (-1 : ℝ)..1,
            t ^ (2 * m + 1) * (dunklIntertwinerKernel μ t - dunklIntertwinerKernel μ (-t)) =
          (∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) * dunklIntertwinerKernel μ t) -
            ∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) * dunklIntertwinerKernel μ (-t) := by
      rw [← intervalIntegral.integral_sub (hpow_int (2 * m + 1)) (hpow_neg_int (2 * m + 1))]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hadd_split :
        ∫ t in (-1 : ℝ)..1,
            t ^ (2 * (m + 1)) * (dunklIntertwinerKernel μ t + dunklIntertwinerKernel μ (-t)) =
          (∫ t in (-1 : ℝ)..1, t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ t) +
            ∫ t in (-1 : ℝ)..1, t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ (-t) := by
      rw [← intervalIntegral.integral_add (hpow_int (2 * (m + 1))) (hpow_neg_int (2 * (m + 1)))]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hdiff_split, hodd_neg, hadd_split, heven_neg] at hsub_eq
    have heq : ∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) * dunklIntertwinerKernel μ t =
        ∫ t in (-1 : ℝ)..1, t ^ (2 * (m + 1)) * dunklIntertwinerKernel μ t := by linarith
    rw [heq, heval_even (m + 1), PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul,
      PaperLib.Polynomial.dunklIntertwinerCoeff_two_mul_add_one]

/-! ### Section 2: Integral Intertwiner, `C^1` Intertwining, and Polynomial Agreement -/

/-- Beta-kernel integral representation of the one-dimensional Dunkl intertwining operator:
`(V_μ^{int} f)(x) = ∫ t in -1..1, f (x * t) * K_μ(t) dt`. -/
def dunklIntertwinerIntegral (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f (x * t) * dunklIntertwinerKernel μ t

/-- Definitional expansion of `PaperLib.Real.dunklIntertwinerIntegral`. -/
theorem dunklIntertwinerIntegral_def (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dunklIntertwinerIntegral μ f x =
      ∫ t in (-1 : ℝ)..1, f (x * t) * dunklIntertwinerKernel μ t := by rfl

/-- Value at `0`: for `0 < μ` and any `f : ℝ → ℝ`, `dunklIntertwinerIntegral μ f 0 = f 0`. -/
@[simp, grind =]
theorem dunklIntertwinerIntegral_zero_at {μ : ℝ} (hμ : 0 < μ) (f : ℝ → ℝ) :
    dunklIntertwinerIntegral μ f 0 = f 0 := by
  simp only [dunklIntertwinerIntegral_def, zero_mul, intervalIntegral.integral_const_mul,
    integral_dunklIntertwinerKernel hμ, mul_one]

/-- Reflection identity: `V_μ^{int} (fun y ↦ f (-y)) x = V_μ^{int} f (-x)`. -/
theorem dunklIntertwinerIntegral_neg (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dunklIntertwinerIntegral μ (fun y ↦ f (-y)) x = dunklIntertwinerIntegral μ f (-x) := by
  simp only [dunklIntertwinerIntegral_def, neg_mul]

/-- Monomial action of `PaperLib.Real.dunklIntertwinerIntegral` for `0 < μ`. -/
theorem dunklIntertwinerIntegral_pow {μ : ℝ} (hμ : 0 < μ) (k : ℕ) (x : ℝ) :
    dunklIntertwinerIntegral μ (fun y : ℝ ↦ y ^ k) x =
      PaperLib.Polynomial.dunklIntertwinerCoeff ℝ μ k * x ^ k := by
  rw [dunklIntertwinerIntegral_def,
    show (fun t : ℝ ↦ (x * t) ^ k * dunklIntertwinerKernel μ t) =
      fun t : ℝ ↦ x ^ k * (t ^ k * dunklIntertwinerKernel μ t) by ext t; rw [mul_pow]; ring,
    intervalIntegral.integral_const_mul, integral_pow_mul_dunklIntertwinerKernel hμ k, mul_comm]

/-- Agreement of `PaperLib.Real.dunklIntertwinerIntegral` with the algebraic
`PaperLib.Polynomial.dunklIntertwiner` on every real polynomial `p : ℝ[X]` when `0 < μ`. -/
theorem eval_dunklIntertwiner_eq_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ)
    (p : ℝ[X]) (x : ℝ) :
    (PaperLib.Polynomial.dunklIntertwiner ℝ μ p).eval x =
      dunklIntertwinerIntegral μ (fun y : ℝ ↦ p.eval y) x := by
  rw [dunklIntertwinerIntegral_def]
  have hsum : (fun t : ℝ ↦ p.eval (x * t) * dunklIntertwinerKernel μ t) =
      fun t : ℝ ↦ ∑ k ∈ range (p.natDegree + 1),
        (p.coeff k * x ^ k) * (t ^ k * dunklIntertwinerKernel μ t) := by
    ext t
    rw [eval_eq_sum_range, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]; ring
  rw [hsum, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_pow_mul_dunklIntertwinerKernel hμ]
    rw [eval_eq_sum_range' (n := p.natDegree + 1)
      (Nat.lt_succ_of_le (PaperLib.Polynomial.natDegree_dunklIntertwiner_le ℝ μ p))]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [PaperLib.Polynomial.coeff_dunklIntertwiner]; ring
  · intro k _
    exact (intervalIntegrable_cont_mul_kernel hμ
      ((continuous_const (y := p.coeff k * x ^ k)).mul (continuous_pow k))).congr
      fun t _ ↦ by simp only [Pi.mul_apply]; ring

private lemma continuous_parametric_dunklKernel {μ : ℝ} (hμ : 0 < μ) {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1, F x t * dunklIntertwinerKernel μ t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let Kset : Set (ℝ × ℝ) := Set.Icc (x₀ - 1) (x₀ + 1) ×ˢ Set.Icc (-1 : ℝ) 1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.continuousOn (s := Kset))
  have hK0 : IntegrableOn (dunklIntertwinerKernel μ) (Ioc (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      (intervalIntegrable_dunklIntertwinerKernel hμ)
  have hcont : ContinuousAt (fun x : ℝ ↦
      ∫ t in Ioc (-1 : ℝ) 1, F x t * dunklIntertwinerKernel μ t) x₀ := by
    refine continuousAt_of_dominated (bound := fun t ↦ M * dunklIntertwinerKernel μ t) ?_ ?_
      (hK0.const_mul M) ?_
    · filter_upwards with x
      exact ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mono_ac
        Measure.restrict_le_self.absolutelyContinuous).mul
        (measurable_dunklIntertwinerKernel μ).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      rw [Metric.mem_ball, _root_.Real.dist_eq] at hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hxt : (x, t) ∈ Kset :=
        ⟨⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, ⟨ht.1.le, ht.2⟩⟩
      have hK_nn : 0 ≤ dunklIntertwinerKernel μ t :=
        dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2⟩
      rw [_root_.Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_right (hM (x, t) hxt) hK_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact ((hF.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt
  exact hcont.congr (Filter.Eventually.of_forall fun _ ↦
    (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm)

/-- Continuity of `PaperLib.Real.dunklIntertwinerIntegral μ f` whenever `0 < μ` and `f` is
continuous. -/
theorem continuous_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ}
    (hf : Continuous f) : Continuous (dunklIntertwinerIntegral μ f) :=
  continuous_parametric_dunklKernel hμ (hf.comp (continuous_fst.mul continuous_snd))

/-- Differentiation under the Beta integral: for `0 < μ` and `f ∈ C^1(ℝ, ℝ)`,
`HasDerivAt (dunklIntertwinerIntegral μ f) (∫ t in -1..1, t * f' (x * t) * K_μ(t)) x`. -/
theorem hasDerivAt_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ) {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf' : Continuous f') (x₀ : ℝ) :
    HasDerivAt (dunklIntertwinerIntegral μ f)
      (∫ t in (-1 : ℝ)..1, t * f' (x₀ * t) * dunklIntertwinerKernel μ t) x₀ := by
  let R : ℝ := |x₀| + 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuousOn (s := Set.Icc (-R) R))
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  let F : ℝ → ℝ → ℝ := fun x t ↦ f (x * t) * dunklIntertwinerKernel μ t
  let F' : ℝ → ℝ → ℝ := fun x t ↦ t * f' (x * t) * dunklIntertwinerKernel μ t
  have hK0 : IntegrableOn (dunklIntertwinerKernel μ) (Ioc (-1 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      (intervalIntegrable_dunklIntertwinerKernel hμ)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    filter_upwards with x
    exact ((hf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mono_ac
      Measure.restrict_le_self.absolutelyContinuous).mul
      (measurable_dunklIntertwinerKernel μ).aestronglyMeasurable
  have hF_int : Integrable (F x₀) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      (intervalIntegrable_cont_mul_kernel hμ (hf_cont.comp (continuous_const.mul continuous_id)))
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    ((continuous_id.mul (hf'.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable.mono_ac
      Measure.restrict_le_self.absolutelyContinuous).mul
      (measurable_dunklIntertwinerKernel μ).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, ‖F' x t‖ ≤ M * dunklIntertwinerKernel μ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
    rw [Metric.mem_ball, _root_.Real.dist_eq] at hx
    have hxR : |x| ≤ R := by linarith [abs_sub_abs_le_abs_sub x x₀]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hxt : x * t ∈ Set.Icc (-R) R := abs_le.mp <| by
      rw [abs_mul]
      calc |x| * |t| ≤ R * 1 := mul_le_mul hxR ht1 (abs_nonneg t) (by positivity)
        _ = R := mul_one R
    have hK_nn : 0 ≤ dunklIntertwinerKernel μ t :=
      dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2⟩
    dsimp only [F']
    rw [_root_.Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK_nn]
    have htf : |t| * |f' (x * t)| ≤ 1 * M :=
      mul_le_mul ht1 (hM (x * t) hxt) (abs_nonneg _) zero_le_one
    rw [one_mul] at htf
    exact mul_le_mul_of_nonneg_right htf hK_nn
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)),
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ x _
    have hmul : HasDerivAt (fun y : ℝ ↦ y * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    refine (((hf (x * t)).comp x hmul).mul_const (dunklIntertwinerKernel μ t)).congr_deriv ?_
    dsimp only [F']; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (hK0.const_mul M) h_diff).2
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [dunklIntertwinerIntegral_def]
    exact intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
  · exact (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm

/-- `C^1` regularity of `PaperLib.Real.dunklIntertwinerIntegral μ f` when `0 < μ` and
`f ∈ C^1(ℝ, ℝ)`. -/
theorem contDiff_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ) {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf' : Continuous f') :
    ContDiff ℝ 1 (dunklIntertwinerIntegral μ f) := by
  rw [contDiff_one_iff_deriv]
  have hd := hasDerivAt_dunklIntertwinerIntegral hμ hf hf'
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (dunklIntertwinerIntegral μ f) =
      fun x ↦ ∫ t in (-1 : ℝ)..1, (t * f' (x * t)) * dunklIntertwinerKernel μ t :=
    funext fun x ↦ (hd x).deriv
  rw [hderiv_eq]
  exact continuous_parametric_dunklKernel hμ
    (continuous_snd.mul (hf'.comp (continuous_fst.mul continuous_snd)))

/-- **`C^1` intertwining identity** (`T_μ^{an} (V_μ^{int} f) = V_μ^{int} f'`): for `0 < μ` and
any `C^1` function `f : ℝ → ℝ` with continuous derivative `f'`,
`_root_.Polynomial.dunklAnalyticOp μ (PaperLib.Real.dunklIntertwinerIntegral μ f) x` equals
`PaperLib.Real.dunklIntertwinerIntegral μ f' x` at every point `x : ℝ` (including `x = 0`). -/
theorem dunklAnalyticOp_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ) {f f' : ℝ → ℝ}
    (hf : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf' : Continuous f') (x : ℝ) :
    _root_.Polynomial.dunklAnalyticOp μ (dunklIntertwinerIntegral μ f) x =
      dunklIntertwinerIntegral μ f' x := by
  have hd : ∀ y : ℝ, deriv (dunklIntertwinerIntegral μ f) y =
      ∫ t in (-1 : ℝ)..1, t * f' (y * t) * dunklIntertwinerKernel μ t := fun y ↦
    (hasDerivAt_dunklIntertwinerIntegral hμ hf hf' y).deriv
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf y).continuousAt
  by_cases hx : x = 0
  · subst hx
    rw [_root_.Polynomial.dunklAnalyticOp_zero_at, hd 0, dunklIntertwinerIntegral_zero_at hμ,
      ← intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ (1 + 2 * μ) * (t * f' (0 * t) * dunklIntertwinerKernel μ t)) =
          fun t : ℝ ↦ ((1 + 2 * μ) * f' 0) * (t ^ 1 * dunklIntertwinerKernel μ t) by
        ext t; simp only [zero_mul, pow_one]; ring,
      intervalIntegral.integral_const_mul, integral_pow_mul_dunklIntertwinerKernel hμ 1,
      PaperLib.Polynomial.dunklIntertwinerCoeff_one]
    have h12 : 1 + 2 * μ ≠ 0 := by linarith
    have h2 : μ + (2⁻¹ : ℝ) ≠ 0 := by linarith
    field_simp [h12, h2]
    ring
  · rw [_root_.Polynomial.dunklAnalyticOp_of_ne_zero μ _ hx, hd x]
    have hdiff_neg :
        dunklIntertwinerIntegral μ f x - dunklIntertwinerIntegral μ f (-x) =
          ∫ t in (-1 : ℝ)..1, f (x * t) *
            (dunklIntertwinerKernel μ t - dunklIntertwinerKernel μ (-t)) := by
      have hcomp : dunklIntertwinerIntegral μ f (-x) =
          ∫ t in (-1 : ℝ)..1, f (x * t) * dunklIntertwinerKernel μ (-t) := by
        rw [dunklIntertwinerIntegral_def]
        have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
          (fun t : ℝ ↦ f ((-x) * t) * dunklIntertwinerKernel μ t)
        simp only [neg_neg, mul_neg, neg_mul] at hc
        simpa [neg_mul] using hc.symm
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ f (x * t) * dunklIntertwinerKernel μ t)
          volume (-1) 1 :=
        intervalIntegrable_cont_mul_kernel hμ (hf_cont.comp (continuous_const.mul continuous_id))
      have hKneg : IntervalIntegrable (fun t : ℝ ↦ dunklIntertwinerKernel μ (-t))
          volume (-1) 1 :=
        (IntervalIntegrable.iff_comp_neg).mpr
          (by simpa using (intervalIntegrable_dunklIntertwinerKernel hμ).symm)
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (x * t) * dunklIntertwinerKernel μ (-t))
          volume (-1) 1 :=
        IntervalIntegrable.continuousOn_mul hKneg
          (hf_cont.comp (continuous_const.mul continuous_id)).continuousOn
      rw [dunklIntertwinerIntegral_def, hcomp, ← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    let G : ℝ → ℝ := fun t ↦ -(1 - t ^ 2) ^ μ * f (x * t)
    let G' : ℝ → ℝ := fun t ↦
      2 * μ * t * (1 - t ^ 2) ^ (μ - 1) * f (x * t) - x * (1 - t ^ 2) ^ μ * f' (x * t)
    have hG_diff : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (G' t) t := by
      intro t ht
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).congr_deriv (by norm_num)).const_sub 1
      have hpow : HasDerivAt (fun u : ℝ ↦ -(1 - u ^ 2) ^ μ)
          (2 * μ * t * (1 - t ^ 2) ^ (μ - 1)) t := by
        have hr := (_root_.Real.hasDerivAt_rpow_const (x := 1 - t ^ 2) (p :=
          μ) (Or.inl h1t2.ne')).comp t
          hbase
        exact hr.neg.congr_deriv (by ring)
      have hlin : HasDerivAt (fun u : ℝ ↦ x * u) x t := by
        simpa using (hasDerivAt_id t).const_mul x
      have hfcomp : HasDerivAt (fun u : ℝ ↦ f (x * u)) (x * f' (x * t)) t :=
        ((hf (x * t)).comp t hlin).congr_deriv (mul_comm _ _)
      refine (hpow.mul hfcomp).congr_deriv ?_
      dsimp only [G']; ring
    have hcont2 : ContinuousOn (fun t : ℝ ↦ x * (1 - t ^ 2) ^ μ * f' (x * t))
        (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop)
        fun _ _ ↦ Or.inr hμ.le)).mul (hf'.comp (continuous_const.mul continuous_id)).continuousOn
    have h1 : IntervalIntegrable (fun t : ℝ ↦ 2 * μ * t * (1 - t ^ 2) ^ (μ - 1) * f (x * t))
        volume (-1) 1 := by
      have hsing1 : IntervalIntegrable
          (fun t : ℝ ↦ |t - (-1 : ℝ)| ^ (μ - 1) * |t - 1| ^ (μ - 1)) volume (-1) 1 :=
        TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
      have hcont1 : ContinuousOn (fun t : ℝ ↦ 2 * μ * t * f (x * t)) (Set.uIcc (-1 : ℝ) 1) :=
        ((continuous_const.mul continuous_id).mul
          (hf_cont.comp (continuous_const.mul continuous_id))).continuousOn
      refine IntervalIntegrable.congr_uIoo (IntervalIntegrable.mul_continuousOn hsing1 hcont1)
        fun t ht ↦ ?_
      rw [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have hpt : 0 < 1 + t := by linarith [ht.1]
      rw [abs_of_pos (by linarith : 0 < t - (-1)), abs_of_neg (by linarith : t - 1 < 0), neg_sub,
        sub_neg_eq_add, add_comm t 1, ← _root_.Real.mul_rpow hpt.le h1t.le,
        show (1 + t) * (1 - t) = 1 - t ^ 2 by ring]
      ring
    have hG'_int : IntervalIntegrable G' volume (-1) 1 := h1.sub hcont2.intervalIntegrable
    have hG_cont : Continuous G :=
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hμ.le).neg).mul
        (hf_cont.comp (continuous_const.mul continuous_id))
    have hG_left : Tendsto G (𝓝[>] (-1 : ℝ)) (𝓝 0) := by
      have ht0 := hG_cont.continuousWithinAt (s := Ioi (-1 : ℝ)) (x := -1) |>.tendsto
      have hv : G (-1) = 0 := by simp [G, _root_.Real.zero_rpow hμ.ne']
      rwa [hv] at ht0
    have hG_right : Tendsto G (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have ht0 := hG_cont.continuousWithinAt (s := Iio (1 : ℝ)) (x := 1) |>.tendsto
      have hv : G 1 = 0 := by simp [G, _root_.Real.zero_rpow hμ.ne']
      rwa [hv] at ht0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (-1 : ℝ) < 1) hG_diff hG'_int hG_left hG_right
    rw [sub_zero] at hftc
    have hibp :
        ∫ t in (-1 : ℝ)..1, 2 * μ * t * (1 - t ^ 2) ^ (μ - 1) * f (x * t) =
          ∫ t in (-1 : ℝ)..1, x * (1 - t ^ 2) ^ μ * f' (x * t) := by
      have hsub := intervalIntegral.integral_sub h1 hcont2.intervalIntegrable
      change (∫ t in (-1 : ℝ)..1, G' t) = _ at hsub
      linarith
    have hK_diff :
        μ * ((dunklIntertwinerIntegral μ f x - dunklIntertwinerIntegral μ f (-x)) / x) =
          ∫ t in (-1 : ℝ)..1, (1 - t) * f' (x * t) * dunklIntertwinerKernel μ t := by
      rw [hdiff_neg]
      have hkern :
          ∫ t in (-1 : ℝ)..1, f (x * t) *
              (dunklIntertwinerKernel μ t - dunklIntertwinerKernel μ (-t)) =
            (dunklIntertwinerConst μ / μ) *
              ∫ t in (-1 : ℝ)..1, 2 * μ * t * (1 - t ^ 2) ^ (μ - 1) * f (x * t) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hnt : -t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [dunklIntertwinerKernel_eq_one_sub_sq ht, dunklIntertwinerKernel_eq_one_sub_sq hnt,
          neg_sq]
        field_simp [hμ.ne']
        ring
      have hrhs_eq :
          ∫ t in (-1 : ℝ)..1, x * (1 - t ^ 2) ^ μ * f' (x * t) =
            (x / dunklIntertwinerConst μ) *
              ∫ t in (-1 : ℝ)..1, (1 - t) * f' (x * t) * dunklIntertwinerKernel μ t := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hb_ne : dunklIntertwinerConst μ ≠ 0 := (dunklIntertwinerConst_pos hμ).ne'
        have hpt : 0 < 1 + t := by linarith [ht.1]
        have h1t : 0 < 1 - t := by linarith [ht.2]
        rw [dunklIntertwinerKernel_eq_one_sub_sq ht,
          show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, _root_.Real.mul_rpow h1t.le hpt.le,
          show (1 - t) ^ μ = (1 - t) ^ (μ - 1) * (1 - t) by
            rw [← _root_.Real.rpow_add_one h1t.ne', sub_add_cancel],
          show (1 + t) ^ μ = (1 + t) ^ (μ - 1) * (1 + t) by
            rw [← _root_.Real.rpow_add_one hpt.ne', sub_add_cancel],
          show (1 - t) ^ (μ - 1) * (1 - t) * ((1 + t) ^ (μ - 1) * (1 + t)) =
            ((1 - t) ^ (μ - 1) * (1 + t) ^ (μ - 1)) * ((1 - t) * (1 + t)) by ring,
          ← _root_.Real.mul_rpow h1t.le hpt.le, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
        field_simp [hb_ne]
        ring
      rw [hkern, hibp, hrhs_eq]
      have hb_ne : dunklIntertwinerConst μ ≠ 0 := (dunklIntertwinerConst_pos hμ).ne'
      field_simp [hμ.ne', hb_ne, hx]
    have hint_t : IntervalIntegrable
        (fun t : ℝ ↦ t * f' (x * t) * dunklIntertwinerKernel μ t) volume (-1) 1 :=
      intervalIntegrable_cont_mul_kernel hμ
        (continuous_id.mul (hf'.comp (continuous_const.mul continuous_id)))
    have hint_1mt : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * f' (x * t) * dunklIntertwinerKernel μ t) volume (-1) 1 :=
      intervalIntegrable_cont_mul_kernel hμ
        ((continuous_const.sub continuous_id).mul (hf'.comp (continuous_const.mul continuous_id)))
    rw [hK_diff, ← intervalIntegral.integral_add hint_t hint_1mt, dunklIntertwinerIntegral_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-! ### Section 3: Gaussian Measure `e^{-x^2} dx` and Physicists' Hermite Hilbert Basis -/

end PaperLib.Real

namespace PaperLib.MeasureTheory

/-- The Gaussian measure `γ_{phys} = exp (-x ^ 2) dx` on `ℝ`. -/
def gaussianExpSqMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (_root_.Real.exp (-x ^ 2))

/-- Definitional expansion of `PaperLib.MeasureTheory.gaussianExpSqMeasure`. -/
theorem gaussianExpSqMeasure_def :
    gaussianExpSqMeasure =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (_root_.Real.exp (-x ^ 2)) := by rfl

/-- Reflection invariance of the Gaussian measure `exp (-x ^ 2) dx` on `ℝ`. -/
instance instIsNegInvariant_gaussianExpSqMeasure : gaussianExpSqMeasure.IsNegInvariant := by
  refine ⟨?_⟩
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) (volume : Measure ℝ)
    (fun x : ℝ ↦ ENNReal.ofReal (_root_.Real.exp (-x ^ 2)))
  have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
    Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [hvol] at h
  simpa [gaussianExpSqMeasure_def, Measure.neg_def] using h

private lemma gaussianExpSqMeasure_exp_moment :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ _root_.Real.exp (a * |x|)) gaussianExpSqMeasure :=
  ⟨1, one_pos, by
    simpa [gaussianExpSqMeasure_def] using TauCeti.integrable_exp_mul_abs_gaussianWeight one_pos 1⟩

/-- Standard `L²(ℝ, e^{-x^2} dx)` squared norm `2^n * n! * √π` of the `n`-th physicists' Hermite
polynomial `H_n`. -/
def physicistsHermiteNormConst (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (n ! : ℝ) * _root_.Real.sqrt _root_.Real.pi

/-- Definitional expansion of `PaperLib.MeasureTheory.physicistsHermiteNormConst`. -/
theorem physicistsHermiteNormConst_def (n : ℕ) :
    physicistsHermiteNormConst n = (2 : ℝ) ^ n * (n ! : ℝ) * _root_.Real.sqrt _root_.Real.pi := by
      rfl

/-- Positivity of `PaperLib.MeasureTheory.physicistsHermiteNormConst n`. -/
theorem physicistsHermiteNormConst_pos (n : ℕ) : 0 < physicistsHermiteNormConst n := by
  rw [physicistsHermiteNormConst_def]
  positivity

/-- Orthogonality of the physicists' Hermite polynomials against `exp (-x^2) dx`. -/
theorem integral_physicistsHermite_mul_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, ((physicistsHermite m).map (Int.castRingHom ℝ)).eval x *
        ((physicistsHermite n).map (Int.castRingHom ℝ)).eval x * _root_.Real.exp (-x ^ 2) =
      if m = n then physicistsHermiteNormConst n else 0 := by
  have hs2 : 0 < _root_.Real.sqrt 2 := _root_.Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : (_root_.Real.sqrt 2) ^ 2 = 2 := _root_.Real.sq_sqrt zero_le_two
  have heval : ∀ (k : ℕ) (x : ℝ), ((physicistsHermite k).map (Int.castRingHom ℝ)).eval x =
      (_root_.Real.sqrt 2) ^ k * aeval (_root_.Real.sqrt 2 * x) (hermite k) := fun k x ↦ by
    rw [show ((physicistsHermite k).map (Int.castRingHom ℝ)).eval x =
        aeval x (physicistsHermite k) by rw [aeval_def, eval₂_eq_eval_map]; rfl,
      aeval_physicistsHermite_eq_hermite_real]
  have hpt :
      (fun x : ℝ ↦ ((physicistsHermite m).map (Int.castRingHom ℝ)).eval x *
          ((physicistsHermite n).map (Int.castRingHom ℝ)).eval x * _root_.Real.exp (-x ^ 2)) =
        fun x : ℝ ↦ (_root_.Real.sqrt 2) ^ (m + n) *
          (aeval (_root_.Real.sqrt 2 * x) (hermite m) * aeval (_root_.Real.sqrt 2 * x) (hermite n) *
            _root_.Real.exp (-((_root_.Real.sqrt 2 * x) ^ 2 / 2))) := by
    ext x
    rw [heval m x, heval n x, mul_pow, hsq2, show 2 * x ^ 2 / 2 = x ^ 2 by ring, pow_add]
    ring
  rw [hpt, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ aeval u (hermite m) * aeval u (hermite n) * _root_.Real.exp (-(u ^ 2 / 2)))
      (_root_.Real.sqrt 2),
    smul_eq_mul, abs_of_pos (inv_pos.mpr hs2),
    TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  split_ifs with hmn
  · subst hmn
    rw [physicistsHermiteNormConst_def, _root_.Real.sqrt_mul zero_le_two, ← two_mul, pow_mul, hsq2]
    field_simp [hs2.ne']
  · simp

private lemma memLp_physicistsHermite_normalized (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ 𝕜)
        (((physicistsHermite n).map (Int.castRingHom ℝ)).eval x /
          _root_.Real.sqrt (physicistsHermiteNormConst n))) 2
      (volume.withDensity fun x ↦ ENNReal.ofReal (_root_.Real.exp (-x ^ 2))) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := 𝕜)
    (by simpa [gaussianExpSqMeasure_def] using gaussianExpSqMeasure_exp_moment)
    (fun k ↦ (physicistsHermite k).map (Int.castRingHom ℝ)) physicistsHermiteNormConst n

private lemma degree_physicistsHermite_real (n : ℕ) :
    ((physicistsHermite n).map (Int.castRingHom ℝ)).degree = (n : WithBot ℕ) :=
  degree_map_physicistsHermite (R := ℝ) (by positivity)

/-- **Physicists' Hermite Hilbert basis** of `Lp 𝕜 2 gaussianExpSqMeasure` for any `[RCLike 𝕜]`:
the `n`-th basis vector is `H_n(x) / √(2^n * n! * √π)`. -/
noncomputable def physicistsHermiteHilbertBasis (𝕜 : Type*) [RCLike 𝕜] :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 gaussianExpSqMeasure) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := 𝕜)
    (fun n x ↦ ((physicistsHermite n).map (Int.castRingHom ℝ)).eval x)
    (fun x ↦ _root_.Real.exp (-x ^ 2)) physicistsHermiteNormConst
    (Filter.Eventually.of_forall fun _ ↦ (_root_.Real.exp_pos _).le) (by fun_prop)
    physicistsHermiteNormConst_pos integral_physicistsHermite_mul_exp_neg_sq
    (memLp_physicistsHermite_normalized 𝕜)
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := 𝕜)
      (fun k ↦ (physicistsHermite k).map (Int.castRingHom ℝ))
      (fun x ↦ _root_.Real.exp (-x ^ 2)) physicistsHermiteNormConst degree_physicistsHermite_real
      physicistsHermiteNormConst_pos
      (by simpa [gaussianExpSqMeasure_def] using gaussianExpSqMeasure_exp_moment)
      (memLp_physicistsHermite_normalized 𝕜))

/-- Almost-everywhere representative of the `n`-th vector of `physicistsHermiteHilbertBasis 𝕜`. -/
theorem coeFn_physicistsHermiteHilbertBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ⇑(physicistsHermiteHilbertBasis 𝕜 n) =ᵐ[gaussianExpSqMeasure]
      fun x : ℝ ↦ (algebraMap ℝ 𝕜)
        (((physicistsHermite n).map (Int.castRingHom ℝ)).eval x /
          _root_.Real.sqrt (physicistsHermiteNormConst n)) := by
  have hcoe : ⇑(physicistsHermiteHilbertBasis 𝕜) =
      TauCeti.bareNormalizedLp (𝕜 := 𝕜)
        (fun k x ↦ ((physicistsHermite k).map (Int.castRingHom ℝ)).eval x)
        (fun x ↦ _root_.Real.exp (-x ^ 2)) physicistsHermiteNormConst
        (memLp_physicistsHermite_normalized 𝕜) :=
    TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
  rw [hcoe]
  exact TauCeti.coeFn_bareNormalizedLp (𝕜 := 𝕜)
    (fun k x ↦ ((physicistsHermite k).map (Int.castRingHom ℝ)).eval x)
    (fun x ↦ _root_.Real.exp (-x ^ 2)) physicistsHermiteNormConst
    (memLp_physicistsHermite_normalized 𝕜) n

/-- Every real polynomial `p : ℝ[X]` belongs to `L²(ℝ, e^{-x^2} dx)`. -/
theorem memLp_poly_gaussianExpSqMeasure (p : ℝ[X]) :
    MemLp (fun x : ℝ ↦ p.eval x) 2 gaussianExpSqMeasure :=
  TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) gaussianExpSqMeasure_exp_moment p

/-- Canonical `ℝ`-linear embedding `ℝ[X] →ₗ[ℝ] Lp ℝ 2 gaussianExpSqMeasure`. -/
def polyToGaussianLp : ℝ[X] →ₗ[ℝ] Lp ℝ 2 gaussianExpSqMeasure where
  toFun p := (memLp_poly_gaussianExpSqMeasure p).toLp _
  map_add' p q := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- Definitional expansion of `PaperLib.MeasureTheory.polyToGaussianLp`. -/
theorem polyToGaussianLp_def (p : ℝ[X]) :
    polyToGaussianLp p = (memLp_poly_gaussianExpSqMeasure p).toLp fun x : ℝ ↦ p.eval x := by
  rfl

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.polyToGaussianLp p`. -/
theorem polyToGaussianLp_apply (p : ℝ[X]) :
    ⇑(polyToGaussianLp p) =ᵐ[gaussianExpSqMeasure] fun x : ℝ ↦ p.eval x :=
  (memLp_poly_gaussianExpSqMeasure p).coeFn_toLp

/-- Relationship between `physicistsHermiteHilbertBasis ℝ n` and `polyToGaussianLp H_n`:
`e_n = (√(2^n n! √π))⁻¹ • polyToGaussianLp H_n`. -/
theorem physicistsHermiteHilbertBasis_eq_smul_polyToGaussianLp (n : ℕ) :
    physicistsHermiteHilbertBasis ℝ n =
      (_root_.Real.sqrt (physicistsHermiteNormConst n))⁻¹ •
        polyToGaussianLp ((physicistsHermite n).map (Int.castRingHom ℝ)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_physicistsHermiteHilbertBasis ℝ n,
    Lp.coeFn_smul (_root_.Real.sqrt (physicistsHermiteNormConst n))⁻¹
      (polyToGaussianLp ((physicistsHermite n).map (Int.castRingHom ℝ))),
    polyToGaussianLp_apply ((physicistsHermite n).map (Int.castRingHom ℝ))] with x hx hsm hp
  rw [hx, hsm, Pi.smul_apply, smul_eq_mul, hp, Algebra.algebraMap_self, RingHom.id_apply,
    div_eq_inv_mul]

/-- The image of the physicists' Hermite polynomials (hence of `ℝ[X]`) is dense in
`Lp ℝ 2 gaussianExpSqMeasure`. -/
theorem dense_span_physicistsHermite :
    (Submodule.span ℝ (Set.range fun n : ℕ ↦
        polyToGaussianLp ((physicistsHermite n).map (Int.castRingHom ℝ)))).topologicalClosure =
      ⊤ := by
  rw [eq_top_iff, ← (physicistsHermiteHilbertBasis ℝ).dense_span]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  rw [physicistsHermiteHilbertBasis_eq_smul_polyToGaussianLp n]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end PaperLib.MeasureTheory

/-! ### Section 4: Boundedness of `V_μ^{int}` on `L²(ℝ, e^{-x^2} dx)` -/

namespace PaperLib.Real

open PaperLib.MeasureTheory

/-- Explicit `L²(ℝ, e^{-x^2} dx)` operator-norm bound `C_μ = b_μ * Β(1/4, μ)` for `0 < μ`. -/
def dunklIntertwinerBound (μ : ℝ) : ℝ :=
  dunklIntertwinerConst μ * ProbabilityTheory.beta (1 / 4) μ

/-- Definitional expansion of `PaperLib.Real.dunklIntertwinerBound`. -/
theorem dunklIntertwinerBound_def (μ : ℝ) :
    dunklIntertwinerBound μ = dunklIntertwinerConst μ * ProbabilityTheory.beta (1 / 4) μ := by rfl

/-- Positivity of `PaperLib.Real.dunklIntertwinerBound μ` for `0 < μ`. -/
theorem dunklIntertwinerBound_pos {μ : ℝ} (hμ : 0 < μ) : 0 < dunklIntertwinerBound μ :=
  mul_pos (dunklIntertwinerConst_pos hμ) (ProbabilityTheory.beta_pos (by norm_num) hμ)

/-- Integral formula `C_μ = ∫ t in -1..1, |t| ^ (-1 / 2) * K_μ(t)` for `0 < μ`. -/
theorem integral_abs_rpow_neg_half_mul_dunklIntertwinerKernel {μ : ℝ} (hμ : 0 < μ) :
    ∫ t in (-1 : ℝ)..1, |t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t =
      dunklIntertwinerBound μ := by
  have h := integral_abs_rpow_mul_dunklIntertwinerKernel hμ (α := -(1 / 2 : ℝ)) (by norm_num)
  rw [show (-(1 / 2 : ℝ) + 1) / 2 = 1 / 4 by norm_num] at h
  exact h

private lemma volume_absolutelyContinuous_gaussianExpSqMeasure :
    (volume : Measure ℝ) ≪ gaussianExpSqMeasure :=
  _root_.MeasureTheory.absolutelyContinuous_withDensity_ofReal (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ _root_.Real.exp_pos _)

private lemma gaussianExpSqMeasure_absolutelyContinuous_volume :
    gaussianExpSqMeasure ≪ (volume : Measure ℝ) :=
  withDensity_absolutelyContinuous _ _

private lemma ae_ne_zero_gaussianExpSqMeasure :
    ∀ᵐ x ∂gaussianExpSqMeasure, x ≠ 0 := by
  refine gaussianExpSqMeasure_absolutelyContinuous_volume.ae_le ?_
  rw [mem_ae_iff]
  exact measure_mono_null (fun x (hx : ¬x ≠ 0) ↦ by simpa using hx) (measure_singleton (0 : ℝ))

private lemma ae_mul_left_volume {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) {x : ℝ} (hx : x ≠ 0) :
    (fun t : ℝ ↦ f (x * t)) =ᵐ[volume] fun t : ℝ ↦ g (x * t) := by
  have hmap : Measure.map (x * ·) volume ≪ volume := by
    rw [_root_.Real.map_volume_mul_left hx]
    exact Measure.smul_absolutelyContinuous
  exact ae_of_ae_map (measurable_const.mul measurable_id).aemeasurable (hmap.ae_eq hfg)

private lemma lintegral_dunklIntertwiner_bound {μ : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg : Measurable g) (hg_lp : MemLp g 2 gaussianExpSqMeasure) :
    (∀ᵐ x ∂gaussianExpSqMeasure,
      IntegrableOn (fun t : ℝ ↦ g (x * t) * dunklIntertwinerKernel μ t) (Ioo (-1) 1)) ∧
    ∫⁻ x : ℝ, ‖∫ t in (-1 : ℝ)..1, g (x * t) * dunklIntertwinerKernel μ t‖ₑ ^ (2 : ℝ)
        ∂gaussianExpSqMeasure ≤
      ENNReal.ofReal ((dunklIntertwinerBound μ) ^ 2) *
        ∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
  let ν : Measure ℝ := (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
    fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t)
  have hν_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal
      (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t)) :=
    ((continuous_abs.measurable.pow_const _).mul
      (measurable_dunklIntertwinerKernel μ)).ennreal_ofReal
  have hint_bound :
      ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t) =
        ENNReal.ofReal (dunklIntertwinerBound μ) := by
    have hint := integrableOn_abs_rpow_mul_dunklIntertwinerKernel hμ (α := -(1 / 2 : ℝ))
      (by norm_num)
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
        0 ≤ |t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (_root_.Real.rpow_nonneg (abs_nonneg t) _)
        (dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_abs_rpow_neg_half_mul_dunklIntertwinerKernel hμ]
  have hν_univ : ν Set.univ = ENNReal.ofReal (dunklIntertwinerBound μ) := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint_bound]
  have hzero_singleton : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : ℝ))
  have hcs_x : ∀ x : ℝ,
      (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (dunklIntertwinerBound μ) *
          ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t) := by
    intro x
    let u : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * |g (x * t)|)
    have hrpow := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := ν) (u := u)
      (r := 2) (by norm_num)
    rw [hν_univ, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hrpow
    have hL : ∫⁻ t : ℝ, u t ∂ν =
        ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t) := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hν_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_singleton] with t ht ht0
      have ht_abs : 0 < |t| := abs_pos.mpr ht0
      have hK_nn : 0 ≤ dunklIntertwinerKernel μ t :=
        dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩
      dsimp only [u, Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (mul_nonneg (_root_.Real.rpow_nonneg (abs_nonneg t) _) hK_nn)]
      congr 1
      have hpow0 : |t| ^ (-(1 / 2 : ℝ)) * |t| ^ (1 / 2 : ℝ) = 1 := by
        rw [← _root_.Real.rpow_add ht_abs, neg_add_cancel, _root_.Real.rpow_zero]
      linear_combination (|g (x * t)| * dunklIntertwinerKernel μ t) * hpow0
    have hR : ∫⁻ t : ℝ, u t ^ (2 : ℝ) ∂ν =
        ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t) := by
      dsimp only [ν]
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hν_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_singleton] with t ht ht0
      have ht_abs : 0 < |t| := abs_pos.mpr ht0
      have hK_nn : 0 ≤ dunklIntertwinerKernel μ t :=
        dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩
      dsimp only [u, Pi.mul_apply]
      have hsq : (|t| ^ (1 / 2 : ℝ) * |g (x * t)|) ^ 2 = |t| * g (x * t) ^ 2 := by
        rw [mul_pow, show (|t| ^ (1 / 2 : ℝ)) ^ 2 = |t| from by
          rw [← _root_.Real.rpow_natCast, ← _root_.Real.rpow_mul (abs_nonneg t)]; norm_num, sq_abs]
      have hpow1 : |t| ^ (-(1 / 2 : ℝ)) * |t| = |t| ^ (1 / 2 : ℝ) := by
        calc |t| ^ (-(1 / 2 : ℝ)) * |t|
            = |t| ^ (-(1 / 2 : ℝ) + 1) := (_root_.Real.rpow_add_one ht_abs.ne' _).symm
          _ = |t| ^ (1 / 2 : ℝ) := by norm_num
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), hsq,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      linear_combination (g (x * t) ^ 2 * dunklIntertwinerKernel μ t) * hpow1
    rwa [hL, hR] at hrpow
  have hinner_x : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → t ≠ 0 →
      ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2) ∂gaussianExpSqMeasure ≤
        ENNReal.ofReal |t|⁻¹ * ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
    intro t ht ht0
    have hgu_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (g u ^ 2 * _root_.Real.exp (-u ^ 2))) :=
      ((hg.pow_const 2).mul
        (_root_.Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg)).ennreal_ofReal
    have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (_root_.Real.exp (-x ^ 2))) :=
      (_root_.Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg).ennreal_ofReal
    have hdens :
        ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2) ∂gaussianExpSqMeasure =
          ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2 * _root_.Real.exp (-x ^ 2)) := by
      rw [gaussianExpSqMeasure_def, lintegral_withDensity_eq_lintegral_mul volume hw_meas
        (g := fun x : ℝ ↦ ENNReal.ofReal (g (x * t) ^ 2))
        (((hg.comp (measurable_id.mul_const t)).pow_const 2).ennreal_ofReal)]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (_root_.Real.exp_pos _).le, mul_comm]
    have hmono :
        ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2 * _root_.Real.exp (-x ^ 2)) ≤
          ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2 * _root_.Real.exp (-(x * t) ^ 2)) := by
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (_root_.Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hx2 : x ^ 2 * t ^ 2 ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg x)
      linarith [show (x * t) ^ 2 = x ^ 2 * t ^ 2 by ring]
    have hcov :
        ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2 * _root_.Real.exp (-(x * t) ^ 2)) =
          ENNReal.ofReal |t|⁻¹ *
            ∫⁻ u : ℝ, ENNReal.ofReal (g u ^ 2 * _root_.Real.exp (-u ^ 2)) := by
      have hm_lin : Measurable (fun x : ℝ ↦ x * t) := measurable_id.mul_const t
      rw [← lintegral_map (f := fun u : ℝ ↦ ENNReal.ofReal (g u ^ 2 * _root_.Real.exp (-u ^ 2)))
          hgu_meas hm_lin, _root_.Real.map_volume_mul_right ht0,
        lintegral_smul_measure, smul_eq_mul, abs_inv]
    have hnorm :
        ∫⁻ u : ℝ, ENNReal.ofReal (g u ^ 2 * _root_.Real.exp (-u ^ 2)) =
          ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
      rw [gaussianExpSqMeasure_def, lintegral_withDensity_eq_lintegral_mul volume hw_meas
        (g := fun u : ℝ ↦ ‖g u‖ₑ ^ (2 : ℝ)) (hg.eNorm.pow_const 2)]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [_root_.Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs, ← ENNReal.ofReal_mul (_root_.Real.exp_pos _).le, mul_comm]
    exact hdens.trans_le (hmono.trans_eq (hcov.trans (by rw [hnorm])))
  have hfin_γ : IsFiniteMeasure gaussianExpSqMeasure := by
    rw [gaussianExpSqMeasure_def]
    refine _root_.MeasureTheory.isFiniteMeasure_withDensity_ofReal ?_
    have hint := (integrable_exp_neg_mul_sq (b := 1) one_pos).hasFiniteIntegral
    simpa only [one_mul, neg_mul] using hint
  have : SigmaFinite gaussianExpSqMeasure := inferInstance
  have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  have hprod_meas :
      Measurable (Function.uncurry fun (x t : ℝ) ↦
        ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)) :=
    ((((continuous_abs.measurable.comp measurable_snd).pow_const _).mul
      ((hg.comp (measurable_fst.mul measurable_snd)).pow_const 2)).mul
      ((measurable_dunklIntertwinerKernel μ).comp measurable_snd)).ennreal_ofReal
  have hswap :
      ∫⁻ x : ℝ, (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t))
          ∂gaussianExpSqMeasure =
        ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1, (∫⁻ x : ℝ,
          ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
          ∂gaussianExpSqMeasure) := by
    simpa [Function.uncurry] using lintegral_lintegral_swap hprod_meas.aemeasurable
  have htot_bound :
      ∫⁻ x : ℝ, (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ)
          ∂gaussianExpSqMeasure ≤
        ENNReal.ofReal ((dunklIntertwinerBound μ) ^ 2) *
          ∫⁻ x : ℝ, ‖g x‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
    have hstep1 :
        ∫⁻ x : ℝ, (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ)
            ∂gaussianExpSqMeasure ≤
          ENNReal.ofReal (dunklIntertwinerBound μ) *
            ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1, (∫⁻ x : ℝ,
              ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
              ∂gaussianExpSqMeasure) := by
      have hinner_m : Measurable (fun x : ℝ ↦ ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)) := by
        simpa [Function.uncurry] using
          hprod_meas.lintegral_prod_right' (ν := volume.restrict (Ioo (-1 : ℝ) 1))
      rw [← hswap, ← lintegral_const_mul _ hinner_m]
      exact lintegral_mono hcs_x
    have hstep2 :
        ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1, (∫⁻ x : ℝ,
            ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
            ∂gaussianExpSqMeasure) ≤
          ENNReal.ofReal (dunklIntertwinerBound μ) *
            ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
      have hpt :
          ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
            (∫⁻ x : ℝ, ENNReal.ofReal
                (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
                ∂gaussianExpSqMeasure) ≤
              ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t) *
                ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero_singleton] with t ht ht0
        have ht_abs : 0 < |t| := abs_pos.mpr ht0
        have hK_nn : 0 ≤ dunklIntertwinerKernel μ t :=
          dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩
        have hc_nn : 0 ≤ |t| ^ (1 / 2 : ℝ) * dunklIntertwinerKernel μ t := by positivity
        have hfact :
            ∫⁻ x : ℝ, ENNReal.ofReal
                (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
                ∂gaussianExpSqMeasure =
              ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * dunklIntertwinerKernel μ t) *
                ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2) ∂gaussianExpSqMeasure := by
          rw [← lintegral_const_mul _ (f := fun x : ℝ ↦ ENNReal.ofReal (g (x * t) ^ 2))
            (((hg.comp (measurable_id.mul_const t)).pow_const 2).ennreal_ofReal)]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_mul hc_nn]
          congr 1; ring
        rw [hfact]
        have hpow_eq : |t| ^ (1 / 2 : ℝ) * dunklIntertwinerKernel μ t * |t|⁻¹ =
            |t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t := by
          rw [← _root_.Real.rpow_neg_one |t|]
          have : |t| ^ (1 / 2 : ℝ) * |t| ^ (-1 : ℝ) = |t| ^ (-(1 / 2 : ℝ)) := by
            rw [← _root_.Real.rpow_add ht_abs]; congr 1; norm_num
          linear_combination dunklIntertwinerKernel μ t * this
        calc ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * dunklIntertwinerKernel μ t) *
                ∫⁻ x : ℝ, ENNReal.ofReal (g (x * t) ^ 2) ∂gaussianExpSqMeasure
            ≤ ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * dunklIntertwinerKernel μ t) *
                (ENNReal.ofReal |t|⁻¹ * ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure) := by
              gcongr; exact hinner_x ht ht0
          _ = ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t) *
                ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hc_nn, hpow_eq]
      calc ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1, (∫⁻ x : ℝ,
              ENNReal.ofReal (|t| ^ (1 / 2 : ℝ) * g (x * t) ^ 2 * dunklIntertwinerKernel μ t)
              ∂gaussianExpSqMeasure)
          ≤ ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t) *
                ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := lintegral_mono_ae hpt
        _ = (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)) * dunklIntertwinerKernel μ t)) *
              ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure :=
            lintegral_mul_const _ hν_meas
        _ = ENNReal.ofReal (dunklIntertwinerBound μ) *
              ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by rw [hint_bound]
    calc ∫⁻ x : ℝ, (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ)
            ∂gaussianExpSqMeasure
        ≤ ENNReal.ofReal (dunklIntertwinerBound μ) *
            (ENNReal.ofReal (dunklIntertwinerBound μ) *
              ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure) :=
          hstep1.trans (by gcongr)
      _ = ENNReal.ofReal ((dunklIntertwinerBound μ) ^ 2) *
            ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (dunklIntertwinerBound_pos hμ).le, sq]
  have hg_lt_top : ∫⁻ u : ℝ, ‖g u‖ₑ ^ (2 : ℝ) ∂gaussianExpSqMeasure < ∞ := by
    have he := hg_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable] at he
    simp only [ENNReal.toReal_ofNat] at he
    rwa [← ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsq_lt_top :
      ∫⁻ x : ℝ, (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ)
          ∂gaussianExpSqMeasure < ∞ :=
    lt_of_le_of_lt htot_bound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt_top)
  have hprod_abs_meas : Measurable (Function.uncurry fun (x t : ℝ) ↦
      ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) :=
    (((continuous_abs.measurable.comp (hg.comp (measurable_fst.mul measurable_snd))).mul
      ((measurable_dunklIntertwinerKernel μ).comp measurable_snd))).ennreal_ofReal
  have hae_fin : ∀ᵐ x ∂gaussianExpSqMeasure,
      ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t) < ∞ := by
    have hm_rpow : Measurable (fun x : ℝ ↦ (∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t)) ^ (2 : ℝ)) := by
      simpa [Function.uncurry] using
        (hprod_abs_meas.lintegral_prod_right'
          (ν := volume.restrict (Ioo (-1 : ℝ) 1))).pow_const (2 : ℝ)
    filter_upwards [ae_lt_top' hm_rpow.aemeasurable hsq_lt_top.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp hx
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_fin] with x hx
    refine ⟨((hg.comp (measurable_const.mul measurable_id)).mul
      (measurable_dunklIntertwinerKernel μ)).aestronglyMeasurable.mono_ac
      Measure.restrict_le_self.absolutelyContinuous, ?_⟩
    rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [_root_.Real.eNorm_eq_ofReal_abs, abs_mul,
      abs_of_nonneg (dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩)]
  · refine (lintegral_mono fun x ↦ ?_).trans htot_bound
    have hint_le : ‖∫ t in (-1 : ℝ)..1, g (x * t) * dunklIntertwinerKernel μ t‖ₑ ≤
        ∫⁻ t : ℝ in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|g (x * t)| * dunklIntertwinerKernel μ t) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [_root_.Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (dunklIntertwinerKernel_nonneg hμ ⟨ht.1.le, ht.2.le⟩)]
    exact ENNReal.rpow_le_rpow hint_le (by norm_num)

private lemma aestronglyMeasurable_dunklIntertwinerIntegral {μ : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) :
    AEStronglyMeasurable (dunklIntertwinerIntegral μ g) gaussianExpSqMeasure := by
  have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) := ⟨by simp⟩
  have hprod : StronglyMeasurable (Function.uncurry fun (x t : ℝ) ↦
      g (x * t) * dunklIntertwinerKernel μ t) :=
    (((hg.comp (measurable_fst.mul measurable_snd)).mul
      ((measurable_dunklIntertwinerKernel μ).comp measurable_snd)).stronglyMeasurable)
  have hsm := hprod.integral_prod_right' (ν := volume.restrict (Ioc (-1 : ℝ) 1))
  exact hsm.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun _ ↦
    (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm)

private lemma dunklIntertwinerIntegral_congr_vol {μ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) {x : ℝ} (hx : x ≠ 0) :
    dunklIntertwinerIntegral μ f₁ x = dunklIntertwinerIntegral μ f₂ x := by
  rw [dunklIntertwinerIntegral_def, dunklIntertwinerIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mul_left_volume hf hx] with t ht _
  rw [ht]

/-- **Boundedness of `V_μ^{int}` on `L²(ℝ, e^{-x^2} dx)`**: for `0 < μ` and
`f ∈ Lp ℝ 2 gaussianExpSqMeasure`, `(V_μ^{int} f)(x)` converges absolutely almost everywhere,
belongs to `Lp ℝ 2 gaussianExpSqMeasure`, and satisfies `‖V_μ^{int} f‖_{L²} ≤ C_μ * ‖f‖_{L²}`. -/
theorem memLp_dunklIntertwinerIntegral {μ : ℝ} (hμ : 0 < μ) (f : Lp ℝ 2 gaussianExpSqMeasure) :
    (∀ᵐ x ∂gaussianExpSqMeasure,
      IntegrableOn (fun t : ℝ ↦ f (x * t) * dunklIntertwinerKernel μ t) (Ioo (-1) 1)) ∧
    MemLp (dunklIntertwinerIntegral μ (⇑f)) 2 gaussianExpSqMeasure ∧
    eLpNorm (dunklIntertwinerIntegral μ (⇑f)) 2 gaussianExpSqMeasure ≤
      ENNReal.ofReal (dunklIntertwinerBound μ) * eLpNorm (⇑f) 2 gaussianExpSqMeasure := by
  have hmeas_vol := (Lp.aestronglyMeasurable f).mono_ac
    volume_absolutelyContinuous_gaussianExpSqMeasure
  let g : ℝ → ℝ := hmeas_vol.mk (⇑f)
  have hg_meas : Measurable g := hmeas_vol.stronglyMeasurable_mk.measurable
  have hfg_vol : (⇑f : ℝ → ℝ) =ᵐ[volume] g := hmeas_vol.ae_eq_mk
  have hfg_γ : (⇑f : ℝ → ℝ) =ᵐ[gaussianExpSqMeasure] g :=
    gaussianExpSqMeasure_absolutelyContinuous_volume.ae_eq hfg_vol
  obtain ⟨hint_g, hl_bound⟩ :=
    lintegral_dunklIntertwiner_bound hμ hg_meas ((Lp.memLp f).ae_eq hfg_γ)
  have hae_eq : dunklIntertwinerIntegral μ (⇑f) =ᵐ[gaussianExpSqMeasure]
      dunklIntertwinerIntegral μ g := by
    filter_upwards [ae_ne_zero_gaussianExpSqMeasure] with x hx
    exact dunklIntertwinerIntegral_congr_vol hfg_vol hx
  have hint_f : ∀ᵐ x ∂gaussianExpSqMeasure,
      IntegrableOn (fun t : ℝ ↦ f (x * t) * dunklIntertwinerKernel μ t) (Ioo (-1) 1) := by
    filter_upwards [hint_g, ae_ne_zero_gaussianExpSqMeasure] with x hx_int hx0
    have hmul : (fun t : ℝ ↦ g (x * t) * dunklIntertwinerKernel μ t) =ᵐ[volume]
        fun t : ℝ ↦ f (x * t) * dunklIntertwinerKernel μ t := by
      filter_upwards [ae_mul_left_volume hfg_vol.symm hx0] with t ht
      rw [ht]
    exact hx_int.congr_fun_ae (hmul.filter_mono ae_restrict_le)
  have hl_norm : eLpNorm (dunklIntertwinerIntegral μ g) 2 gaussianExpSqMeasure ≤
      ENNReal.ofReal (dunklIntertwinerBound μ) * eLpNorm g 2 gaussianExpSqMeasure := by
    have hb := TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le (μ := gaussianExpSqMeasure)
      (ν := gaussianExpSqMeasure) (v := dunklIntertwinerIntegral μ g) (w := g)
      (c := dunklIntertwinerBound μ) (dunklIntertwinerBound_pos hμ).le (p := 2)
      ENNReal.ofNat_ne_top (aestronglyMeasurable_dunklIntertwinerIntegral hg_meas)
    simp only [ENNReal.toReal_ofNat] at hb
    refine hb ?_
    simpa [dunklIntertwinerIntegral_def, _root_.Real.rpow_two] using hl_bound
  have hl_f : eLpNorm (dunklIntertwinerIntegral μ (⇑f)) 2 gaussianExpSqMeasure ≤
      ENNReal.ofReal (dunklIntertwinerBound μ) * eLpNorm (⇑f) 2 gaussianExpSqMeasure := by
    rw [eLpNorm_congr_ae hae_eq, eLpNorm_congr_ae hfg_γ]
    exact hl_norm
  have hmem_f : MemLp (dunklIntertwinerIntegral μ (⇑f)) 2 gaussianExpSqMeasure :=
    lt_of_le_of_lt hl_f (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
  exact ⟨hint_f, hmem_f, hl_f⟩

/-- **Continuous linear operator `V_μ` on `L²(ℝ, e^{-x^2} dx)`** for `0 < μ`. -/
def dunklIntertwinerCLM {μ : ℝ} (hμ : 0 < μ) :
    Lp ℝ 2 gaussianExpSqMeasure →L[ℝ] Lp ℝ 2 gaussianExpSqMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_dunklIntertwinerIntegral hμ f).2.1.toLp _
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext ?_
        have hfg : (⇑(f₁ + f₂) : ℝ → ℝ) =ᵐ[volume] fun y ↦ f₁ y + f₂ y :=
          volume_absolutelyContinuous_gaussianExpSqMeasure.ae_eq (Lp.coeFn_add f₁ f₂)
        filter_upwards [(memLp_dunklIntertwinerIntegral hμ (f₁ + f₂)).2.1.coeFn_toLp,
          Lp.coeFn_add ((memLp_dunklIntertwinerIntegral hμ f₁).2.1.toLp _)
            ((memLp_dunklIntertwinerIntegral hμ f₂).2.1.toLp _),
          (memLp_dunklIntertwinerIntegral hμ f₁).2.1.coeFn_toLp,
          (memLp_dunklIntertwinerIntegral hμ f₂).2.1.coeFn_toLp,
          (memLp_dunklIntertwinerIntegral hμ f₁).1,
          (memLp_dunklIntertwinerIntegral hμ f₂).1,
          ae_ne_zero_gaussianExpSqMeasure] with x hsum hadd h1 h2 hi1 hi2 hxne
        rw [hsum, hadd, Pi.add_apply, h1, h2, dunklIntertwinerIntegral_congr_vol hfg hxne,
          dunklIntertwinerIntegral_def, dunklIntertwinerIntegral_def,
          dunklIntertwinerIntegral_def]
        have hi1' : IntervalIntegrable (fun t : ℝ ↦ f₁ (x * t) * dunklIntertwinerKernel μ t)
            volume (-1) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hi1
        have hi2' : IntervalIntegrable (fun t : ℝ ↦ f₂ (x * t) * dunklIntertwinerKernel μ t)
            volume (-1) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hi2
        rw [← intervalIntegral.integral_add hi1' hi2']
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        rw [RingHom.id_apply]
        have hsm : (⇑(c • f) : ℝ → ℝ) =ᵐ[volume] fun y ↦ c * f y :=
          volume_absolutelyContinuous_gaussianExpSqMeasure.ae_eq (Lp.coeFn_smul c f)
        filter_upwards [(memLp_dunklIntertwinerIntegral hμ (c • f)).2.1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_dunklIntertwinerIntegral hμ f).2.1.toLp _),
          (memLp_dunklIntertwinerIntegral hμ f).2.1.coeFn_toLp,
          ae_ne_zero_gaussianExpSqMeasure] with x lhs rhs h1 hxne
        rw [lhs, rhs, Pi.smul_apply, smul_eq_mul, h1, dunklIntertwinerIntegral_congr_vol hsm hxne,
          dunklIntertwinerIntegral_def, dunklIntertwinerIntegral_def,
          ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring }
    (dunklIntertwinerBound μ)
    (fun f ↦ by
      have hb := (memLp_dunklIntertwinerIntegral hμ f).2.2
      have hne : eLpNorm ((memLp_dunklIntertwinerIntegral hμ f).2.1.toLp _) 2
            gaussianExpSqMeasure ≤
          ENNReal.ofReal (dunklIntertwinerBound μ) * eLpNorm (⇑f) 2 gaussianExpSqMeasure := by
        rw [eLpNorm_congr_ae (memLp_dunklIntertwinerIntegral hμ f).2.1.coeFn_toLp]
        exact hb
      change ‖(memLp_dunklIntertwinerIntegral hμ f).2.1.toLp _‖ ≤ dunklIntertwinerBound μ * ‖f‖
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dunklIntertwinerBound_pos hμ).le
        (norm_nonneg f))]
      simpa only [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        ENNReal.ofReal_mul (dunklIntertwinerBound_pos hμ).le] using hne)

/-- Operator norm bound
`‖PaperLib.Real.dunklIntertwinerCLM hμ‖ ≤ PaperLib.Real.dunklIntertwinerBound μ`. -/
theorem norm_dunklIntertwinerCLM_le {μ : ℝ} (hμ : 0 < μ) :
    ‖dunklIntertwinerCLM hμ‖ ≤ dunklIntertwinerBound μ :=
  LinearMap.mkContinuous_norm_le _ (dunklIntertwinerBound_pos hμ).le _

/-- Almost-everywhere integral action of `PaperLib.Real.dunklIntertwinerCLM hμ`. -/
theorem coeFn_dunklIntertwinerCLM {μ : ℝ} (hμ : 0 < μ) (f : Lp ℝ 2 gaussianExpSqMeasure) :
    ⇑(dunklIntertwinerCLM hμ f) =ᵐ[gaussianExpSqMeasure]
      dunklIntertwinerIntegral μ (⇑f) :=
  (memLp_dunklIntertwinerIntegral hμ f).2.1.coeFn_toLp

/-- Compatibility of `PaperLib.Real.dunklIntertwinerCLM hμ` with the algebraic polynomial
intertwiner on `PaperLib.MeasureTheory.polyToGaussianLp p`. -/
theorem dunklIntertwinerCLM_polyToGaussianLp {μ : ℝ} (hμ : 0 < μ) (p : ℝ[X]) :
    dunklIntertwinerCLM hμ (polyToGaussianLp p) =
      polyToGaussianLp (PaperLib.Polynomial.dunklIntertwiner ℝ μ p) := by
  refine Lp.ext ?_
  have hp_vol : (⇑(polyToGaussianLp p) : ℝ → ℝ) =ᵐ[volume] fun y : ℝ ↦ p.eval y :=
    volume_absolutelyContinuous_gaussianExpSqMeasure.ae_eq (polyToGaussianLp_apply p)
  filter_upwards [coeFn_dunklIntertwinerCLM hμ (polyToGaussianLp p),
    polyToGaussianLp_apply (PaperLib.Polynomial.dunklIntertwiner ℝ μ p),
    ae_ne_zero_gaussianExpSqMeasure] with x hlhs hrhs hxne
  rw [hlhs, hrhs, eval_dunklIntertwiner_eq_dunklIntertwinerIntegral hμ p x,
    dunklIntertwinerIntegral_congr_vol hp_vol hxne]

/-! ### Section 5: Non-Vacuity Witnesses -/

/-- Concrete real witness at `μ = 1` for `f(x) = x`: `(V_1^{int} id)(x) = x / 3`. -/
private theorem dunklIntertwinerIntegral_witness (x : ℝ) :
    dunklIntertwinerIntegral 1 (fun y : ℝ ↦ y) x = x / 3 := by
  have h := dunklIntertwinerIntegral_pow (μ := 1) zero_lt_one 1 x
  simp only [pow_one] at h
  rw [h, PaperLib.Polynomial.dunklIntertwinerCoeff_one]
  ring

/-- Non-vacuity witness on `L²(ℝ, e^{-x^2} dx)` at `μ = 1`: `V_1(X) = (1/3) X` in `L²`. -/
private theorem dunklIntertwinerCLM_witness :
    dunklIntertwinerCLM (μ := 1) zero_lt_one (polyToGaussianLp X) =
      (1 / 3 : ℝ) • polyToGaussianLp X := by
  rw [dunklIntertwinerCLM_polyToGaussianLp zero_lt_one X, PaperLib.Polynomial.dunklIntertwiner_X,
    ← smul_eq_C_mul, map_smul]
  norm_num

end PaperLib.Real

