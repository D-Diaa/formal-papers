module

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Micchelli's Multiquadric Nonsingularity Theorem

Gaussian scale-mixture subordination for ordinary and inverse multiquadrics, unconditional strict
positive definiteness of inverse multiquadric kernels, a codimension-one quadratic-form
nonsingularity criterion, and Micchelli's 1986 theorem that the pure unaugmented multiquadric
distance matrix $A_{k i} = \sqrt{c^2 + \|x_k - x_i\|^2}$ ($c \ne 0$) is invertible on any finite
family of pairwise distinct nodes in a real inner-product space despite failing positive
semidefiniteness.

## Main declarations

* `MeasureTheory.inv_sqrt_pos_eq_integral`, `MeasureTheory.inv_sqrt_add_sq_eq_integral`,
  `MeasureTheory.integrableOn_Ioi_exp_mul_one_sub_exp_div_sq`,
  `MeasureTheory.sqrt_add_sub_eq_integral`, `MeasureTheory.sqrt_add_sub_abs_eq_integral`
* `RadialBasis.isStrictlyPosDefKernel_inverseMultiquadric`,
  `RadialBasis.posDef_inverseMultiquadricMatrix`, `RadialBasis.isUnit_inverseMultiquadricMatrix`,
  `RadialBasis.isStrictlyPosDefKernel_scaledInvMultiquadric`,
  `RadialBasis.posDef_scaledInvMultiquadricMatrix`, `RadialBasis.isUnit_scaledInvMultiquadricMatrix`
* `Matrix.eq_zero_of_mulVec_eq_zero_of_neg_on_sum_zero_of_diag_pos`,
  `Matrix.mulVec_injective_of_neg_on_sum_zero_of_diag_pos`,
  `Matrix.mulVecLin_injective_of_neg_on_sum_zero_of_diag_pos`,
  `Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos`,
  `Matrix.det_ne_zero_of_neg_on_sum_zero_of_diag_pos`
* `RadialBasis.sum_mul_sqrt_add_norm_sq_neg`, `RadialBasis.isStrictlyCPD_neg_multiquadric`,
  `RadialBasis.not_posSemidef_multiquadric`, `RadialBasis.isUnit_multiquadricNodalMatrix`,
  `RadialBasis.isUnit_scaledMultiquadricNodalMatrix`, `RadialBasis.multiquadricNodalMatrix`,
  `RadialBasis.scaledMultiquadricNodalMatrix`, `RadialBasis.multiquadricInterpolant`,
  `RadialBasis.multiquadricInterpolant_apply_node`,
  `RadialBasis.existsUnique_multiquadricNodalCoeffs`,
  `RadialBasis.not_isUnit_multiquadricNodalMatrix_zero_fin_one`,
  `RadialBasis.not_isUnit_scaledMultiquadricNodalMatrix_zero_fin_two`
-/

public section

open MeasureTheory Set Filter Function Matrix
open scoped InnerProductSpace Topology Matrix

/-! ### 1. Gaussian Subordination for Inverse and Ordinary Multiquadrics -/

namespace MeasureTheory

/-- Half-line Gaussian subordination for positive inverse square roots: for every $a > 0$,
$a^{-1/2} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-a t^2}\,\mathrm{d}t$. -/
theorem inv_sqrt_pos_eq_integral {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a)⁻¹ =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t ^ 2) := by
  rw [integral_gaussian_Ioi a, Real.sqrt_div Real.pi_pos.le a]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha' : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp

/-- Gaussian scale-mixture representation of the inverse multiquadric profile: for every $c \ne 0$
and $r \in \mathbb{R}$,
$\frac{1}{\sqrt{c^2 + r^2}} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-(c^2 + r^2) t^2}\,\mathrm{d}t$.
-/
theorem inv_sqrt_add_sq_eq_integral {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    (Real.sqrt (c ^ 2 + r ^ 2))⁻¹ =
      (2 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c ^ 2 + r ^ 2) * t ^ 2) :=
  inv_sqrt_pos_eq_integral (by positivity)

/-- Integrability of the Gaussian subordination integrand $t \mapsto e^{-(c^2 + r^2) t^2}$ on
$(0, \infty)$ for $c \ne 0$. -/
theorem integrableOn_Ioi_exp_neg_add_sq_mul_sq {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(c ^ 2 + r ^ 2) * t ^ 2)) (Set.Ioi 0) :=
  (integrableOn_Ioi_exp_neg_mul_sq_iff (b := c ^ 2 + r ^ 2)).mpr (by positivity)

private lemma one_sub_exp_neg_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ 1 - Real.exp (-s) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

private lemma one_sub_exp_neg_le {s : ℝ} : 1 - Real.exp (-s) ≤ s := by
  linarith [Real.add_one_le_exp (-s)]

private lemma one_sub_exp_neg_mul_sq_div_sq_nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ (1 - Real.exp (-b * t ^ 2)) / t ^ 2 := by
  rw [show -b * t ^ 2 = -(b * t ^ 2) by ring]
  exact div_nonneg (one_sub_exp_neg_nonneg (by positivity)) (sq_nonneg t)

private lemma one_sub_exp_neg_mul_sq_div_sq_le {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    (1 - Real.exp (-b * t ^ 2)) / t ^ 2 ≤ b := by
  by_cases ht : t = 0
  · subst ht; simp [hb]
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    rw [div_le_iff₀ ht2, show -b * t ^ 2 = -(b * t ^ 2) by ring]
    exact one_sub_exp_neg_le

/-- Integrability on $(0, \infty)$ of the multiquadric increment integrand
$t \mapsto e^{-c^2 t^2} \frac{1 - e^{-b t^2}}{t^2}$ for $c \ne 0$ and $b \ge 0$. -/
theorem integrableOn_Ioi_exp_mul_one_sub_exp_div_sq {c b : ℝ} (hc : c ≠ 0) (hb : 0 ≤ b) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2))
      (Set.Ioi 0) := by
  have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2)) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff (b := c ^ 2)).mpr (sq_pos_of_ne_zero hc)
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2))
      (Set.Ioi 0) := fun t ht ↦
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c ^ 2 * s ^ 2)).continuousAt.mul
      (((by fun_prop : Continuous fun s : ℝ ↦ 1 - Real.exp (-b * s ^ 2)).continuousAt).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt ht)))).continuousWithinAt
  refine (hgauss.const_mul b).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have hnn : 0 ≤ Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (one_sub_exp_neg_mul_sq_div_sq_nonneg hb t)
  rw [Real.norm_of_nonneg hnn]
  calc Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2)
      ≤ Real.exp (-c ^ 2 * t ^ 2) * b :=
        mul_le_mul_of_nonneg_left (one_sub_exp_neg_mul_sq_div_sq_le hb t) (Real.exp_pos _).le
    _ = b * Real.exp (-c ^ 2 * t ^ 2) := mul_comm _ _

/-- **Multiquadric increment Gaussian subordination integral**: for $c > 0$ and $b \ge 0$,
$\sqrt{c^2 + b} - c = \frac{1}{\sqrt{\pi}} \int_0^\infty e^{-c^2 t^2}
\frac{1 - e^{-b t^2}}{t^2}\,\mathrm{d}t$. -/
theorem sqrt_add_sub_eq_integral {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    Real.sqrt (c ^ 2 + b) - c =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2) := by
  have hftc_sqrt : ∫ u in (0 : ℝ)..b, (2 * Real.sqrt (c ^ 2 + u))⁻¹ =
      Real.sqrt (c ^ 2 + b) - c := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun s : ℝ ↦ Real.sqrt (c ^ 2 + s)) ((2 * Real.sqrt (c ^ 2 + u))⁻¹) u := by
      intro u hu
      rw [Set.uIcc_of_le hb] at hu
      have hpos : 0 < c ^ 2 + u := by nlinarith [hu.1]
      simpa [one_div] using ((hasDerivAt_id u).const_add (c ^ 2)).sqrt hpos.ne'
    have hint : IntervalIntegrable (fun u : ℝ ↦ (2 * Real.sqrt (c ^ 2 + u))⁻¹) volume 0 b := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le hb] at hu
      have hpos : 0 < c ^ 2 + u := by nlinarith [hu.1]
      exact ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).sqrt)).inv₀
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, add_zero, Real.sqrt_sq hc.le]
  rw [← hftc_sqrt]
  let f : ℝ → ℝ → ℝ := fun u t ↦ Real.exp (-c ^ 2 * t ^ 2) * Real.exp (-(u * t ^ 2))
  have hsub : ∫ u in (0 : ℝ)..b, (2 * Real.sqrt (c ^ 2 + u))⁻¹ =
      (Real.sqrt Real.pi)⁻¹ * ∫ u in (0 : ℝ)..b, ∫ t in Set.Ioi (0 : ℝ), f u t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hb] at hu
    have hpos : 0 < c ^ 2 + u := by nlinarith [hu.1]
    have h1 := inv_sqrt_pos_eq_integral hpos
    have h2 : (2 * Real.sqrt (c ^ 2 + u))⁻¹ = (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c ^ 2 + u) * t ^ 2) := by
      calc (2 * Real.sqrt (c ^ 2 + u))⁻¹
          = (2 : ℝ)⁻¹ * (Real.sqrt (c ^ 2 + u))⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
        _ = (Real.sqrt Real.pi)⁻¹ *
              ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c ^ 2 + u) * t ^ 2) := by
            rw [h1]; ring
    rw [h2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [f, ← Real.exp_add]
    congr 1; ring
  rw [hsub]
  congr 1
  have hf_prod : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc 0 b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [Set.uIoc_of_le hb, Measure.prod_restrict]
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 b) := by simp
    have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2)) (Set.Ioi 0) :=
      (integrableOn_Ioi_exp_neg_mul_sq_iff (b := c ^ 2)).mpr (sq_pos_of_pos hc)
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-c ^ 2 * p.2 ^ 2))
        (Set.Ioc 0 b ×ˢ Set.Ioi 0) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hconst.mul_prod hgauss
    have hcont : Continuous (Function.uncurry f) := by
      change Continuous fun p : ℝ × ℝ ↦
        Real.exp (-c ^ 2 * p.2 ^ 2) * Real.exp (-(p.1 * p.2 ^ 2))
      fun_prop
    rw [← Measure.volume_eq_prod] at hdom
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have hp1 : 0 ≤ p.1 := hp.1.1.le
    have hnn : 0 ≤ f p.1 p.2 := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hnn, one_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.2]))
  rw [intervalIntegral_integral_swap hf_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have ht2 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
  have hinner : ∫ u in (0 : ℝ)..b, Real.exp (-(u * t ^ 2)) =
      (1 - Real.exp (-b * t ^ 2)) / t ^ 2 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s * t ^ 2)) / t ^ 2)
          (Real.exp (-(u * t ^ 2))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -(s * t ^ 2)) (-(t ^ 2)) u := by
        simpa using ((hasDerivAt_id u).mul_const (t ^ 2)).fun_neg
      exact (hd1.exp.fun_neg.div_const (t ^ 2)).congr_deriv (by field_simp [ht2])
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-(u * t ^ 2))) volume 0 b :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u * t ^ 2))).intervalIntegrable 0 b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [zero_mul, neg_zero, Real.exp_zero]
    rw [show -(b * t ^ 2) = -b * t ^ 2 by ring]
    ring
  simp only [f, intervalIntegral.integral_const_mul, hinner]

/-- Two-sided shape-parameter version of `sqrt_add_sub_eq_integral`: for $c \ne 0$ and $b \ge 0$,
$\sqrt{c^2 + b} - |c| = \frac{1}{\sqrt{\pi}} \int_0^\infty e^{-c^2 t^2}
\frac{1 - e^{-b t^2}}{t^2}\,\mathrm{d}t$. -/
theorem sqrt_add_sub_abs_eq_integral {c b : ℝ} (hc : c ≠ 0) (hb : 0 ≤ b) :
    Real.sqrt (c ^ 2 + b) - |c| =
      (Real.sqrt Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-c ^ 2 * t ^ 2) * ((1 - Real.exp (-b * t ^ 2)) / t ^ 2) := by
  simpa only [sq_abs] using sqrt_add_sub_eq_integral (abs_pos.mpr hc) hb

end MeasureTheory

/-! ### 2. Strict Positive Definiteness of Inverse Multiquadric Kernels -/

namespace RadialBasis

section InverseMultiquadricSPD

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Strict positive definiteness of the inverse multiquadric kernel**: for every real
inner-product space $V$ and every $c \ne 0$, $(x, y) \mapsto (c^2 + \|x - y\|^2)^{-1/2}$ is
strictly positive definite on $V$. -/
theorem isStrictlyPosDefKernel_inverseMultiquadric {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ inverseMultiquadric c ‖x - y‖) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun x y ↦ by rw [norm_sub_rev], fun N x hx v hv ↦ ?_⟩
  have hgauss_c : IntegrableOn (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2)) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff (b := c ^ 2)).mpr (sq_pos_of_ne_zero hc)
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun k i t ↦
    v k * v i * (Real.exp (-c ^ 2 * t ^ 2) * gaussianKernel (t ^ 2) (x k) (x i))
  have hg_int : ∀ k i, IntegrableOn (g k i) (Set.Ioi 0) := fun k i ↦ by
    have hcont : Continuous (g k i) := by
      change Continuous fun t : ℝ ↦
        v k * v i * (Real.exp (-c ^ 2 * t ^ 2) * Real.exp (-t ^ 2 * ‖x k - x i‖ ^ 2))
      fun_prop
    refine (hgauss_c.const_mul |v k * v i|).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hgk_nn : 0 ≤ gaussianKernel (t ^ 2) (x k) (x i) := by
      rw [gaussianKernel_def]; exact (Real.exp_pos _).le
    have hgk_le : gaussianKernel (t ^ 2) (x k) (x i) ≤ 1 := by
      rw [gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖x k - x i‖])
    rw [Real.norm_eq_abs, show |g k i t| =
        |v k * v i| * (Real.exp (-c ^ 2 * t ^ 2) * gaussianKernel (t ^ 2) (x k) (x i)) by
      simp only [g, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hgk_nn]]
    calc |v k * v i| * (Real.exp (-c ^ 2 * t ^ 2) * gaussianKernel (t ^ 2) (x k) (x i))
        ≤ |v k * v i| * (Real.exp (-c ^ 2 * t ^ 2) * 1) := by gcongr
      _ = |v k * v i| * Real.exp (-c ^ 2 * t ^ 2) := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ k, ∑ i, g k i t
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hg_int k i
  have hquad : (∑ k, ∑ i, v k * v i * inverseMultiquadric c ‖x k - x i‖) =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F t := by
    calc ∑ k, ∑ i, v k * v i * inverseMultiquadric c ‖x k - x i‖
        = ∑ k, ∑ i, (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g k i t :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [inverseMultiquadric_eq_inv_sqrt,
              MeasureTheory.inv_sqrt_add_sq_eq_integral hc ‖x k - x i‖]
            have heq : (fun t : ℝ ↦ (v k * v i) *
                Real.exp (-(c ^ 2 + ‖x k - x i‖ ^ 2) * t ^ 2)) = g k i := by
              ext t; simp only [g, gaussianKernel_def, ← Real.exp_add]; congr 2; ring
            rw [← heq, integral_const_mul]; ring
      _ = (2 / Real.sqrt Real.pi) * ∑ k, ∑ i, ∫ t in Set.Ioi (0 : ℝ), g k i t := by
          simp_rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt Real.pi) * ∑ k, ∫ t in Set.Ioi (0 : ℝ), ∑ i, g k i t :=
          congrArg _ (Finset.sum_congr rfl fun k _ ↦
            (integral_finsetSum _ fun i _ ↦ hg_int k i).symm)
      _ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun k _ ↦
            integrable_finsetSum _ fun i _ ↦ hg_int k i).symm
  rw [hquad]
  refine mul_pos (by positivity) ?_
  have hF_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (isStrictlyPosDefKernel_gaussianKernel (V := V) (sq_pos_of_pos ht))).2 N x hx v hv
    rw [show F t = Real.exp (-c ^ 2 * t ^ 2) *
        ∑ k, ∑ i, v k * v i * gaussianKernel (t ^ 2) (x k) (x i) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (Real.exp_pos _) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- Strict positive definiteness of `unnormalizedMultiquadricKernel (-1) c` for $c \ne 0$. -/
theorem isStrictlyPosDefKernel_unnormalizedMultiquadricKernel_neg_one {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (unnormalizedMultiquadricKernel (-1) c (E := V)) := by
  rw [show unnormalizedMultiquadricKernel (-1) c (E := V) =
      fun x y : V ↦ inverseMultiquadric c ‖x - y‖ by
    ext x y; rw [unnormalizedMultiquadricKernel_def, inverseMultiquadric_def]]
  exact isStrictlyPosDefKernel_inverseMultiquadric hc

/-- Strict positive definiteness of the $\Gamma$-normalized `multiquadricKernel (-1) c` for
$c \ne 0$. -/
theorem isStrictlyPosDefKernel_multiquadricKernel_neg_one {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (multiquadricKernel (-1) c (E := V)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff_isStrictlyCPD_bot, show multiquadricKernel (-1) c (E := V) =
      (Real.Gamma (-(-1 : ℝ) / 2) * (-1 : ℝ) ^ multiquadricCPDOrder (-1)) •
        unnormalizedMultiquadricKernel (-1) c (E := V) by
    ext x y; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, multiquadricKernel_eq_mul_unnormalized]]
  exact (Matrix.isStrictlyPosDefKernel_iff_isStrictlyCPD_bot.mp
    (isStrictlyPosDefKernel_unnormalizedMultiquadricKernel_neg_one hc)).smul_pos
    (gamma_neg_half_mul_neg_one_pow_pos isAdmissibleMultiquadricExponent_neg_one)

/-- Positive semidefiniteness of the inverse multiquadric kernel for $c \ne 0$. -/
theorem posSemidef_inverseMultiquadric {c : ℝ} (hc : c ≠ 0) :
    Matrix.PosSemidef (fun x y : V ↦ inverseMultiquadric c ‖x - y‖) :=
  (isStrictlyPosDefKernel_inverseMultiquadric hc).posSemidef

/-- For any injective node family $x : \iota \to V$ and $c \ne 0$, the inverse multiquadric nodal
matrix is symmetric strictly positive definite. -/
theorem posDef_inverseMultiquadricMatrix {ι : Type*} {c : ℝ} (hc : c ≠ 0) {x : ι → V}
    (hx : Function.Injective x) :
    (Matrix.of fun k i : ι ↦ inverseMultiquadric c ‖x k - x i‖).PosDef :=
  (isStrictlyPosDefKernel_inverseMultiquadric hc).posDef_of_injective hx

/-- For any finite index type $\iota$, any injective node family $x : \iota \to V$, and $c \ne 0$,
the inverse multiquadric nodal matrix is invertible (`IsUnit`). -/
theorem isUnit_inverseMultiquadricMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ}
    (hc : c ≠ 0) {x : ι → V} (hx : Function.Injective x) :
    IsUnit (Matrix.of fun k i : ι ↦ inverseMultiquadric c ‖x k - x i‖) :=
  (posDef_inverseMultiquadricMatrix hc hx).isUnit

/-- **Strict positive definiteness of the shape-scaled inverse multiquadric kernel**: for every
$\varepsilon \ne 0$, $(x, y) \mapsto (1 + (\varepsilon \|x - y\|)^2)^{-1/2}$ is strictly positive
definite on $V$. -/
theorem isStrictlyPosDefKernel_scaledInvMultiquadric {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel
      (fun x y : V ↦ (Real.sqrt (1 + (ε * ‖x - y‖) ^ 2))⁻¹) := by
  have hcomp := (isStrictlyPosDefKernel_inverseMultiquadric (V := V) one_ne_zero).comp_injective
    (smul_right_injective V hε)
  refine (show (fun x y : V ↦ inverseMultiquadric 1 ‖ε • x - ε • y‖) =
      fun x y : V ↦ (Real.sqrt (1 + (ε * ‖x - y‖) ^ 2))⁻¹ from ?_) ▸ hcomp
  ext x y
  rw [inverseMultiquadric_eq_inv_sqrt, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    one_pow, mul_pow]

/-- Positive semidefiniteness of the shape-scaled inverse multiquadric kernel for all
$\varepsilon \in \mathbb{R}$ (including $\varepsilon = 0$, where it reduces to the constant-one
kernel). -/
theorem posSemidef_scaledInvMultiquadric (ε : ℝ) :
    Matrix.PosSemidef (fun x y : V ↦ (Real.sqrt (1 + (ε * ‖x - y‖) ^ 2))⁻¹) := by
  by_cases hε : ε = 0
  · subst hε
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, inv_one]
    refine ⟨Matrix.IsHermitian.ext fun _ _ ↦ by simp, fun v ↦ ?_⟩
    rw [show (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * (1 : ℝ) * xj) =
        (v.sum fun i xi ↦ xi) ^ 2 by
      simp only [Finsupp.sum, star_trivial, mul_one, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact sq_nonneg _
  · exact (isStrictlyPosDefKernel_scaledInvMultiquadric hε).posSemidef

/-- For any injective node family $x : \iota \to V$ and $\varepsilon \ne 0$, the shape-scaled
inverse multiquadric nodal matrix is `Matrix.PosDef`. -/
theorem posDef_scaledInvMultiquadricMatrix {ι : Type*} {ε : ℝ} (hε : ε ≠ 0) {x : ι → V}
    (hx : Function.Injective x) :
    (Matrix.of fun k i : ι ↦ (Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2))⁻¹).PosDef :=
  (isStrictlyPosDefKernel_scaledInvMultiquadric hε).posDef_of_injective hx

/-- For any finite index type $\iota$, any injective node family $x : \iota \to V$, and
$\varepsilon \ne 0$, the shape-scaled inverse multiquadric nodal matrix is invertible (`IsUnit`). -/
theorem isUnit_scaledInvMultiquadricMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ℝ}
    (hε : ε ≠ 0) {x : ι → V} (hx : Function.Injective x) :
    IsUnit (Matrix.of fun k i : ι ↦ (Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2))⁻¹) :=
  (posDef_scaledInvMultiquadricMatrix hε hx).isUnit

end InverseMultiquadricSPD

/-- Parameter sharpness for `isStrictlyPosDefKernel_scaledInvMultiquadric`: on any nontrivial
seminormed space $V$, at $\varepsilon = 0$ the kernel collapses to the constant-one kernel and
fails strict positive definiteness. -/
theorem not_isStrictlyPosDefKernel_scaledInvMultiquadric_zero {V : Type*}
    [SeminormedAddCommGroup V] [Nontrivial V] :
    ¬ Matrix.IsStrictlyPosDefKernel
        (fun x y : V ↦ (Real.sqrt (1 + ((0 : ℝ) * ‖x - y‖) ^ 2))⁻¹) := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
  intro h
  have hinj : Function.Injective ![x₀, x₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hpos := (Matrix.isStrictlyPosDefKernel_iff.mp h).2 1 ![x₀, x₁] hinj ![1, -1]
    (fun h0 ↦ one_ne_zero (congrFun h0 0))
  simp [Fin.sum_univ_two] at hpos

end RadialBasis

/-! ### 3. Codimension-One Quadratic-Form Nonsingularity Criterion -/

namespace Matrix

/-- **Codimension-one quadratic-form kernel triviality**: if a finite symmetric real matrix $A$ is
strictly negative definite on the zero-sum hyperplane $\{w \ne 0 : \sum_i w_i = 0\}$ and has
strictly positive diagonal entries, then $A u = 0$ implies $u = 0$. -/
theorem eq_zero_of_mulVec_eq_zero_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) {u : ι → ℝ} (hu : A *ᵥ u = 0) : u = 0 := by
  classical
  by_contra hu_ne
  obtain ⟨k₀, _⟩ := Function.ne_iff.mp hu_ne
  let s : ℝ := ∑ i, u i
  have hs : s ≠ 0 := fun hs0 ↦ by
    have hlt := hNeg u hu_ne hs0
    simp [hu] at hlt
  let e : ι → ℝ := Pi.single k₀ 1
  let w : ι → ℝ := e - s⁻¹ • u
  have he_sum : ∑ i, e i = 1 := Finset.sum_eq_single k₀
    (fun i _ hik ↦ Pi.single_eq_of_ne hik 1)
    (fun hk ↦ (hk (Finset.mem_univ k₀)).elim) |>.trans (Pi.single_eq_same k₀ 1)
  have hw_sum : ∑ i, w i = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, he_sum]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hs).symm
  have hw_le : dotProduct w (A *ᵥ w) ≤ 0 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hNeg w hw0 hw_sum).le
  have hAw : A *ᵥ w = A *ᵥ e := by
    rw [show w = e - s⁻¹ • u from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, hu, smul_zero,
      sub_zero]
  have huAe : dotProduct u (A *ᵥ e) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, hu, zero_dotProduct]
  have heAe : dotProduct e (A *ᵥ e) = A k₀ k₀ := by simp [e]
  have hw_eq : dotProduct w (A *ᵥ w) = A k₀ k₀ := by
    rw [hAw, show w = e - s⁻¹ • u from rfl, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      heAe, huAe, mul_zero, sub_zero]
  linarith [hDiag k₀]

/-- Injectivity of `A.mulVec` under the codimension-one negativity and positive-diagonal hypotheses
of `eq_zero_of_mulVec_eq_zero_of_neg_on_sum_zero_of_diag_pos`. -/
theorem mulVec_injective_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) : Function.Injective A.mulVec := by
  intro u v huv
  have h0 : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_mulVec_eq_zero_of_neg_on_sum_zero_of_diag_pos hSymm hNeg hDiag h0)

/-- Injectivity of `A.mulVecLin` under the codimension-one negativity and positive-diagonal
hypotheses. -/
theorem mulVecLin_injective_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) : Function.Injective A.mulVecLin :=
  mulVec_injective_of_neg_on_sum_zero_of_diag_pos hSymm hNeg hDiag

/-- **Codimension-one quadratic-form nonsingularity criterion**: every finite symmetric real matrix
that is strictly negative definite on $\{w \ne 0 : \sum_i w_i = 0\}$ and has strictly positive
diagonal entries is invertible (`IsUnit`). -/
theorem isUnit_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp
    (mulVec_injective_of_neg_on_sum_zero_of_diag_pos hSymm hNeg hDiag)

/-- Nonvanishing determinant corollary of `Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos`. -/
theorem det_ne_zero_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) : A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_neg_on_sum_zero_of_diag_pos hSymm hNeg hDiag))

/-- Unique linear system solvability $A c = y$ under the hypotheses of
`Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos`. -/
theorem existsUnique_mulVec_of_neg_on_sum_zero_of_diag_pos {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hNeg : ∀ w : ι → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0)
    (hDiag : ∀ k : ι, 0 < A k k) (y : ι → ℝ) : ∃! c : ι → ℝ, A *ᵥ c = y := by
  have hinj : Function.Injective A.mulVecLin :=
    mulVecLin_injective_of_neg_on_sum_zero_of_diag_pos hSymm hNeg hDiag
  exact Function.Bijective.existsUnique ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ y

/-- Hypothesis sharpness for `Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos`: the symmetric
$2 \times 2$ matrix $\mathrm{diag}(0, -1)$ is strictly negative definite on
$\{w \ne 0 : w_0 + w_1 = 0\}$ yet singular because a single diagonal entry vanishes. -/
theorem not_isUnit_codimOneWitness_diag_zero :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -1]
    A.IsSymm ∧ (∀ w : Fin 2 → ℝ, w ≠ 0 → ∑ i, w i = 0 → dotProduct w (A *ᵥ w) < 0) ∧
      ¬ IsUnit A := by
  dsimp only
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun w hw hsum ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two] at hsum
    have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (funext fun i ↦ by fin_cases i <;> simp_all)
    have hq : dotProduct w (!![(0 : ℝ), 0; 0, -1] *ᵥ w) = -(w 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sq]
    rw [hq]; linarith [sq_pos_of_ne_zero hw1]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp

/-- Hypothesis sharpness for `Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos`: the symmetric all-ones
$2 \times 2$ matrix has strictly positive diagonal entries and satisfies $w^\top A w \le 0$ on
$\{w : w_0 + w_1 = 0\}$, yet is singular because strict negativity fails. -/
theorem not_isUnit_codimOneWitness_nonpos_zero_sum :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    A.IsSymm ∧ (∀ k : Fin 2, 0 < A k k) ∧
      (∀ w : Fin 2 → ℝ, ∑ i, w i = 0 → dotProduct w (A *ᵥ w) ≤ 0) ∧ ¬ IsUnit A := by
  dsimp only
  refine ⟨Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    fun k ↦ by fin_cases k <;> norm_num, fun w hsum ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two] at hsum
    have hq : dotProduct w (!![(1 : ℝ), 1; 1, 1] *ᵥ w) = (w 0 + w 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq, hsum]; norm_num
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp

end Matrix

/-! ### 4. Micchelli's Multiquadric Nonsingularity Theorem -/

namespace RadialBasis

section NodalMatrices
variable {V : Type*} [SeminormedAddCommGroup V]

/-- The pure nodal multiquadric collocation matrix
$A_{k i} = \sqrt{c^2 + \|x_k - x_i\|^2}$ associated to a node family $x : \iota \to V$. -/
noncomputable def multiquadricNodalMatrix {ι : Type*} (c : ℝ) (x : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun k i ↦ Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2)

/-- Definitional formula for `RadialBasis.multiquadricNodalMatrix`. -/
theorem multiquadricNodalMatrix_def {ι : Type*} (c : ℝ) (x : ι → V) :
    multiquadricNodalMatrix c x = Matrix.of fun k i ↦ Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) := by rfl

/-- Entrywise evaluation of `RadialBasis.multiquadricNodalMatrix`. -/
@[simp, grind =] theorem multiquadricNodalMatrix_apply {ι : Type*} (c : ℝ) (x : ι → V) (k i : ι) :
    multiquadricNodalMatrix c x k i = Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) := by rfl

/-- Symmetry of `multiquadricNodalMatrix c x`. -/
theorem isSymm_multiquadricNodalMatrix {ι : Type*} (c : ℝ) (x : ι → V) :
    (multiquadricNodalMatrix c x).IsSymm := Matrix.IsSymm.ext fun k i ↦ by simp [norm_sub_rev]

/-- Diagonal entries of `multiquadricNodalMatrix c x` equal $|c|$. -/
@[grind =] theorem multiquadricNodalMatrix_diag {ι : Type*} (c : ℝ) (x : ι → V) (k : ι) :
    multiquadricNodalMatrix c x k k = |c| := by simp [multiquadricNodalMatrix, Real.sqrt_sq_eq_abs]

/-- The shape-scaled nodal multiquadric collocation matrix
$\widetilde{A}_{k i} = \sqrt{1 + (\varepsilon \|x_k - x_i\|)^2}$. -/
noncomputable def scaledMultiquadricNodalMatrix {ι : Type*} (ε : ℝ) (x : ι → V) : Matrix ι ι ℝ :=
  Matrix.of fun k i ↦ Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2)

/-- Definitional formula for `RadialBasis.scaledMultiquadricNodalMatrix`. -/
theorem scaledMultiquadricNodalMatrix_def {ι : Type*} (ε : ℝ) (x : ι → V) :
    scaledMultiquadricNodalMatrix ε x =
      Matrix.of fun k i ↦ Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2) := by rfl

/-- Entrywise evaluation of `RadialBasis.scaledMultiquadricNodalMatrix`. -/
@[simp, grind =] theorem scaledMultiquadricNodalMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → V)
    (k i : ι) :
    scaledMultiquadricNodalMatrix ε x k i = Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2) := by rfl

/-- Symmetry of `scaledMultiquadricNodalMatrix ε x`. -/
theorem isSymm_scaledMultiquadricNodalMatrix {ι : Type*} (ε : ℝ) (x : ι → V) :
    (scaledMultiquadricNodalMatrix ε x).IsSymm := Matrix.IsSymm.ext fun k i ↦ by simp [norm_sub_rev]

/-- Diagonal entries of `scaledMultiquadricNodalMatrix ε x` equal $1$. -/
@[grind =] theorem scaledMultiquadricNodalMatrix_diag {ι : Type*} (ε : ℝ) (x : ι → V)
    (k : ι) : scaledMultiquadricNodalMatrix ε x k k = 1 := by simp [scaledMultiquadricNodalMatrix]

/-- The pure nodal multiquadric radial basis interpolant
$s(z) = \sum_{i \in \iota} (A^{-1} y)_i \sqrt{c^2 + \|z - x_i\|^2}$ without polynomial
augmentation. -/
noncomputable def multiquadricInterpolant {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (x : ι → V) (y : ι → ℝ) (z : V) : ℝ :=
  ∑ i : ι, ((multiquadricNodalMatrix c x)⁻¹ *ᵥ y) i * Real.sqrt (c ^ 2 + ‖z - x i‖ ^ 2)

/-- Definitional formula for `RadialBasis.multiquadricInterpolant`. -/
theorem multiquadricInterpolant_def {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (x : ι → V)
    (y : ι → ℝ) (z : V) : multiquadricInterpolant c x y z =
      ∑ i : ι, ((multiquadricNodalMatrix c x)⁻¹ *ᵥ y) i * Real.sqrt (c ^ 2 + ‖z - x i‖ ^ 2) := by
  rfl

/-- On any seminormed additive commutative group $V$, the negated multiquadric kernel
$(x, y) \mapsto -\sqrt{c^2 + \|x - y\|^2}$ ($c \ne 0$) is not unconditionally strictly positive
definite (`IsStrictlyCPD ⊥`). -/
theorem not_isStrictlyCPD_bot_neg_multiquadric {c : ℝ} (hc : c ≠ 0) :
    ¬ Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (V → ℝ))
        (fun x y : V ↦ -Real.sqrt (c ^ 2 + ‖x - y‖ ^ 2)) := by
  intro h
  have hinj : Function.Injective (fun _ : Fin 1 ↦ (0 : V)) := fun i j _ ↦ Subsingleton.elim i j
  have hpos := (Matrix.isStrictlyCPD_iff.mp h).2 0 (fun _ ↦ 0) hinj (fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp)
  have hval : (∑ j : Fin 1, ∑ k : Fin 1, (1 : ℝ) * 1 *
      -Real.sqrt (c ^ 2 + ‖(0 : V) - 0‖ ^ 2)) = -|c| := by simp [Real.sqrt_sq_eq_abs]
  rw [hval] at hpos; linarith [abs_pos.mpr hc]

end NodalMatrices

section MicchelliNonsingular
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Strict conditional negative definiteness of Hardy's multiquadric on the zero-sum hyperplane**:
for every real inner-product space $V$, every $c \ne 0$, every finite index type $\iota$, every
injective node family $x : \iota \to V$, and every nonzero vector $v : \iota \to \mathbb{R}$ with
$\sum_{k \in \iota} v_k = 0$,
$\sum_{k \in \iota} \sum_{i \in \iota} v_k v_i \sqrt{c^2 + \|x_k - x_i\|^2} < 0$. -/
theorem sum_mul_sqrt_add_norm_sq_neg {c : ℝ} (hc : c ≠ 0) {ι : Type*} [Fintype ι] {x : ι → V}
    (hx : Function.Injective x) {v : ι → ℝ} (hv : v ≠ 0) (hsum : ∑ k, v k = 0) :
    ∑ k, ∑ i, v k * v i * Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) < 0 := by
  have hsum_pair : ∑ k : ι, ∑ i : ι, v k * v i = 0 := by
    calc ∑ k : ι, ∑ i : ι, v k * v i
        = (∑ k : ι, v k) * (∑ i : ι, v i) := (Finset.sum_mul_sum Finset.univ Finset.univ v v).symm
      _ = 0 := by rw [hsum, zero_mul]
  have hshift : (∑ k, ∑ i, v k * v i * Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2)) =
      ∑ k, ∑ i, v k * v i * (Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) - |c|) := by
    have hconst : ∑ k : ι, ∑ i : ι, v k * v i * |c| = 0 := by
      simp_rw [← Finset.sum_mul]; rw [hsum_pair, zero_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hconst, sub_zero]
  rw [hshift]
  let h : ι → ι → ℝ → ℝ := fun k i t ↦
    (v k * v i) * (Real.exp (-c ^ 2 * t ^ 2) *
      ((1 - Real.exp (-‖x k - x i‖ ^ 2 * t ^ 2)) / t ^ 2))
  have hh_int : ∀ k i : ι, IntegrableOn (h k i) (Set.Ioi 0) := fun k i ↦
    (MeasureTheory.integrableOn_Ioi_exp_mul_one_sub_exp_div_sq hc
      (sq_nonneg ‖x k - x i‖)).const_mul (v k * v i)
  let G : ℝ → ℝ := fun t ↦ -∑ k : ι, ∑ i : ι, h k i t
  have hG_int : IntegrableOn G (Set.Ioi 0) :=
    (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hh_int k i).neg
  have hquad : (∑ k, ∑ i, v k * v i * (Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) - |c|)) =
      -((Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), G t) := by
    calc ∑ k, ∑ i, v k * v i * (Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) - |c|)
        = ∑ k, ∑ i, (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), h k i t :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [MeasureTheory.sqrt_add_sub_abs_eq_integral hc (sq_nonneg ‖x k - x i‖),
              show h k i = fun t ↦ (v k * v i) * (Real.exp (-c ^ 2 * t ^ 2) *
                ((1 - Real.exp (-‖x k - x i‖ ^ 2 * t ^ 2)) / t ^ 2)) from rfl,
              integral_const_mul]; ring
      _ = (Real.sqrt Real.pi)⁻¹ * ∑ k, ∑ i, ∫ t in Set.Ioi (0 : ℝ), h k i t := by
          simp_rw [← Finset.mul_sum]
      _ = (Real.sqrt Real.pi)⁻¹ * ∑ k, ∫ t in Set.Ioi (0 : ℝ), ∑ i, h k i t :=
          congrArg _ (Finset.sum_congr rfl fun k _ ↦
            (integral_finsetSum _ fun i _ ↦ hh_int k i).symm)
      _ = (Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ∑ k, ∑ i, h k i t :=
          congrArg _ (integral_finsetSum _ fun k _ ↦
            integrable_finsetSum _ fun i _ ↦ hh_int k i).symm
      _ = -((Real.sqrt Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), G t) := by
          simp only [G, integral_neg, mul_neg, neg_neg]
  rw [hquad, neg_lt_zero]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) ?_
  have hG_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < G t := fun t (ht : 0 < t) ↦ by
    have hpd :=
      (isStrictlyPosDefKernel_gaussianKernel (V := V) (sq_pos_of_pos ht)).posDef_of_injective hx
    have hgauss_pos : 0 < ∑ k : ι, ∑ i : ι, v k * v i * gaussianKernel (t ^ 2) (x k) (x i) := by
      have hdot := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
      rwa [show star v ⬝ᵥ ((Matrix.of fun k i : ι ↦ gaussianKernel (t ^ 2) (x k) (x i)) *ᵥ v) =
          ∑ k : ι, ∑ i : ι, v k * v i * gaussianKernel (t ^ 2) (x k) (x i) by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at hdot
    have hG_eq : G t = (Real.exp (-c ^ 2 * t ^ 2) / t ^ 2) *
        ∑ k : ι, ∑ i : ι, v k * v i * gaussianKernel (t ^ 2) (x k) (x i) := by
      have hsum_alg : (∑ k : ι, ∑ i : ι, h k i t) =
          (Real.exp (-c ^ 2 * t ^ 2) / t ^ 2) * ((∑ k : ι, ∑ i : ι, v k * v i) -
            ∑ k : ι, ∑ i : ι, v k * v i * gaussianKernel (t ^ 2) (x k) (x i)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [h, gaussianKernel_def]
        rw [show -‖x k - x i‖ ^ 2 * t ^ 2 = -t ^ 2 * ‖x k - x i‖ ^ 2 by ring]
        ring
      simp only [G, hsum_alg, hsum_pair, zero_sub, mul_neg, neg_neg]
    rw [hG_eq]
    exact mul_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos ht)) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hG_pos t ht).le) hG_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hG_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- **Strict conditional positive definiteness of order $1$**: for every $c \ne 0$, the negated
multiquadric kernel $(x, y) \mapsto -\sqrt{c^2 + \|x - y\|^2}$ is strictly conditionally positive
definite on $V$ relative to the one-dimensional subspace of constant functions. -/
theorem isStrictlyCPD_neg_multiquadric {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyCPD (Submodule.span ℝ {(1 : V → ℝ)})
      (fun x y : V ↦ -Real.sqrt (c ^ 2 + ‖x - y‖ ^ 2)) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by rw [norm_sub_rev], fun N x hx v hv hann ↦ ?_⟩
  have hsum : ∑ k, v k = 0 := by simpa using hann 1 (Submodule.subset_span rfl)
  have hneg := sum_mul_sqrt_add_norm_sq_neg hc hx hv hsum
  simp only [mul_neg, Finset.sum_neg_distrib, Left.neg_pos_iff]
  exact hneg

/-- Strict conditional positive definiteness of `-unnormalizedMultiquadricKernel 1 c` relative to
constant functions for $c \ne 0$. -/
theorem isStrictlyCPD_neg_unnormalizedMultiquadricKernel_one {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyCPD (Submodule.span ℝ {(1 : V → ℝ)})
      (fun x y : V ↦ -unnormalizedMultiquadricKernel 1 c x y) := by
  have h := isStrictlyCPD_neg_multiquadric (V := V) hc
  rwa [show (fun x y : V ↦ -unnormalizedMultiquadricKernel 1 c x y) =
      fun x y : V ↦ -Real.sqrt (c ^ 2 + ‖x - y‖ ^ 2) by
    ext x y; rw [unnormalizedMultiquadricKernel_def, unnormalizedMultiquadric_one]]

/-- On `EuclideanSpace ℝ (Fin d)`, the negated multiquadric kernel is strictly conditionally
positive definite with respect to `euclideanPolySubspace d deg` for every polynomial degree
`deg` and $c \ne 0$. -/
theorem isStrictlyCPD_neg_multiquadric_euclideanPolySubspace (d deg : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyCPD (euclideanPolySubspace d deg)
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ -Real.sqrt (c ^ 2 + ‖x - y‖ ^ 2)) := by
  refine (isStrictlyCPD_neg_multiquadric hc).mono ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact const_mem_euclideanPolySubspace d deg 1

/-- On any nontrivial real inner-product space $V$, Hardy's multiquadric kernel
$(x, y) \mapsto \sqrt{c^2 + \|x - y\|^2}$ ($c \ne 0$) fails to be positive semidefinite. -/
theorem not_posSemidef_multiquadric [Nontrivial V] {c : ℝ} (hc : c ≠ 0) :
    ¬ Matrix.PosSemidef (fun x y : V ↦ Real.sqrt (c ^ 2 + ‖x - y‖ ^ 2)) := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
  intro hpsd
  have hinj : Function.Injective ![x₀, x₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsub :
      (Matrix.of fun k i : Fin 2 ↦
        Real.sqrt (c ^ 2 + ‖![x₀, x₁] k - ![x₀, x₁] i‖ ^ 2)).PosSemidef :=
    hpsd.submatrix ![x₀, x₁]
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 ![1, -1]
  have hneg := sum_mul_sqrt_add_norm_sq_neg hc hinj (v := ![1, -1])
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp [Fin.sum_univ_two])
  have heq : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ
      ((Matrix.of fun k i : Fin 2 ↦
        Real.sqrt (c ^ 2 + ‖![x₀, x₁] k - ![x₀, x₁] i‖ ^ 2)) *ᵥ ![1, -1]) =
      ∑ k : Fin 2, ∑ i : Fin 2,
        (![1, -1] : Fin 2 → ℝ) k * (![1, -1] : Fin 2 → ℝ) i *
          Real.sqrt (c ^ 2 + ‖![x₀, x₁] k - ![x₀, x₁] i‖ ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- **Micchelli's Multiquadric Nonsingularity Theorem**: for every real inner-product space $V$,
every finite index type $\iota$, every injective node family $x : \iota \to V$, and every nonzero
shape parameter $c \ne 0$, the unaugmented multiquadric distance matrix
$\bigl(\sqrt{c^2 + \|x_k - x_i\|^2}\bigr)_{k, i \in \iota}$ is invertible (`IsUnit`). -/
theorem isUnit_multiquadricNodalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (Matrix.of fun k i : ι ↦ Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2)) := by
  refine Matrix.isUnit_of_neg_on_sum_zero_of_diag_pos ?_ ?_ ?_
  · exact Matrix.IsSymm.ext fun k i ↦ by simp [norm_sub_rev]
  · intro w hw hsum
    have hlt := sum_mul_sqrt_add_norm_sq_neg hc hx hw hsum
    rwa [show (∑ k : ι, ∑ i : ι, w k * w i * Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2)) =
        dotProduct w ((Matrix.of fun k i : ι ↦ Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2)) *ᵥ w) by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at hlt
  · intro k
    simp only [Matrix.of_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    exact abs_pos.mpr hc

/-- **Shape-scaled Micchelli multiquadric nonsingularity**: for every finite index type $\iota$,
every injective node family $x : \iota \to V$, and every nonzero inverse-scale parameter
$\varepsilon \ne 0$, the unaugmented matrix
$\bigl(\sqrt{1 + (\varepsilon \|x_k - x_i\|)^2}\bigr)_{k, i \in \iota}$ is invertible (`IsUnit`). -/
theorem isUnit_scaledMultiquadricNodalMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (Matrix.of fun k i : ι ↦ Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2)) := by
  have hx' : Function.Injective (fun k : ι ↦ ε • x k) := (smul_right_injective V hε).comp hx
  have hu := isUnit_multiquadricNodalMatrix hx' one_ne_zero
  refine (show (Matrix.of fun k i : ι ↦ Real.sqrt ((1 : ℝ) ^ 2 + ‖ε • x k - ε • x i‖ ^ 2)) =
      Matrix.of fun k i : ι ↦ Real.sqrt (1 + (ε * ‖x k - x i‖) ^ 2) from ?_) ▸ hu
  ext k i
  simp only [Matrix.of_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]

/-- Invertibility of `multiquadricNodalMatrix c x` for $c \ne 0$ and injective $x$. -/
theorem multiquadricNodalMatrix_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (multiquadricNodalMatrix c x) :=
  isUnit_multiquadricNodalMatrix hx hc

/-- Nonvanishing determinant of `multiquadricNodalMatrix c x` for $c \ne 0$ and injective $x$. -/
theorem det_multiquadricNodalMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) :
    (multiquadricNodalMatrix c x).det ≠ 0 :=
  isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (multiquadricNodalMatrix_isUnit hx hc))

/-- Invertibility of `scaledMultiquadricNodalMatrix ε x` for $\varepsilon \ne 0$ and injective
$x$. -/
theorem scaledMultiquadricNodalMatrix_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (scaledMultiquadricNodalMatrix ε x) :=
  isUnit_scaledMultiquadricNodalMatrix hx hε

/-- Unique solvability of the pure unaugmented multiquadric interpolation system
$\sum_{i \in \iota} \alpha_i \sqrt{c^2 + \|x_k - x_i\|^2} = y_k$ for $c \ne 0$ and pairwise
distinct nodes $x : \iota \to V$. -/
theorem existsUnique_multiquadricNodalCoeffs {ι : Type*} [Fintype ι] {x : ι → V}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) (y : ι → ℝ) :
    ∃! α : ι → ℝ, ∀ k : ι, ∑ i : ι, α i * Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) = y k := by
  classical
  have hu := multiquadricNodalMatrix_isUnit hx hc
  have hinj : Function.Injective (multiquadricNodalMatrix c x).mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr hu
  obtain ⟨α, hα, huniq⟩ := Function.Bijective.existsUnique
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩ y
  have hconv : ∀ β : ι → ℝ,
      (∀ k : ι, ∑ i : ι, β i * Real.sqrt (c ^ 2 + ‖x k - x i‖ ^ 2) = y k) ↔
        multiquadricNodalMatrix c x *ᵥ β = y := fun β ↦ by
    rw [funext_iff]
    refine forall_congr' fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, multiquadricNodalMatrix_apply, mul_comm]
  exact ⟨α, (hconv α).mpr hα, fun β hβ ↦ huniq β ((hconv β).mp hβ)⟩

/-- Exact nodal interpolation $s(x_k) = y_k$ for `multiquadricInterpolant c x y` whenever $c \ne 0$
and $x : \iota \to V$ is injective. -/
theorem multiquadricInterpolant_apply_node {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → V}
    (hx : Function.Injective x) {c : ℝ} (hc : c ≠ 0) (y : ι → ℝ) (k : ι) :
    multiquadricInterpolant c x y (x k) = y k := by
  have hdet : IsUnit (multiquadricNodalMatrix c x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (multiquadricNodalMatrix_isUnit hx hc)
  have hmul : multiquadricNodalMatrix c x *ᵥ ((multiquadricNodalMatrix c x)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  calc multiquadricInterpolant c x y (x k)
      = (multiquadricNodalMatrix c x *ᵥ ((multiquadricNodalMatrix c x)⁻¹ *ᵥ y)) k := by
          simp only [multiquadricInterpolant_def, Matrix.mulVec, dotProduct,
            multiquadricNodalMatrix_apply, mul_comm]
    _ = y k := congrFun hmul k

end MicchelliNonsingular

section ParameterSharpness

/-- Parameter sharpness for `isUnit_multiquadricNodalMatrix` at $c = 0$: on a single node
$x : \mathrm{Fin}\,1 \to V$ (which is automatically injective), the $1 \times 1$ Euclidean-distance
matrix $\bigl(\sqrt{0^2 + \|x_k - x_i\|^2}\bigr) = (0)$ is singular. -/
theorem not_isUnit_multiquadricNodalMatrix_zero_fin_one {V : Type*} [SeminormedAddCommGroup V]
    (x : Fin 1 → V) :
    Function.Injective x ∧
      ¬ IsUnit (Matrix.of fun k i : Fin 1 ↦ Real.sqrt ((0 : ℝ) ^ 2 + ‖x k - x i‖ ^ 2)) := by
  refine ⟨fun k i _ ↦ Subsingleton.elim k i, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
  simp

/-- Parameter sharpness for `isUnit_scaledMultiquadricNodalMatrix` at $\varepsilon = 0$: for any
two distinct nodes $x_0 \ne x_1$ in $V$, the node tuple $![x_0, x_1] : \mathrm{Fin}\,2 \to V$ is
injective, whereas the $2 \times 2$ matrix
$\bigl(\sqrt{1 + (0 \cdot \|x_k - x_i\|)^2}\bigr)_{k, i \in \mathrm{Fin}\,2}$ is the rank-$1$
all-ones matrix and is not invertible. -/
theorem not_isUnit_scaledMultiquadricNodalMatrix_zero_fin_two {V : Type*} [NormedAddCommGroup V]
    {x₀ x₁ : V} (hne : x₀ ≠ x₁) :
    Function.Injective ![x₀, x₁] ∧
      ¬ IsUnit (Matrix.of fun k i : Fin 2 ↦
          Real.sqrt (1 + ((0 : ℝ) * ‖![x₀, x₁] k - ![x₀, x₁] i‖) ^ 2)) := by
  refine ⟨fun k i hki ↦ by fin_cases k <;> fin_cases i <;> simp_all, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp

end ParameterSharpness

end RadialBasis
