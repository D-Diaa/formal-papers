module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceAreaCore1

/-!
# Gaussian Moments, Mollified Indicators, and Directional Derivatives

This module develops one-dimensional Gaussian moment and Hermite derivative bounds together
with the Gaussian-mollified indicator `gaussianSmooth A σ` on `EuclideanSpace ℝ (Fin d)` and
its first and second directional derivatives, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `gaussianSmooth`: Gaussian mollification (Weierstrass transform) of the indicator of `A`.
* `gaussianSmoothGrad`: formal gradient of `gaussianSmooth A σ` via first-order Gaussian
  integration by parts.
* `gaussianSmoothHess`: formal Hessian entries of `gaussianSmooth A σ` via second-order
  Gaussian integration by parts.

## Main results

* `integral_sq_gaussianReal`, `integral_pow_four_gaussianReal`,
  `integral_abs_hermite3_gaussianReal_le`: explicit second/fourth moments and third Hermite
  absolute moment bound for `gaussianReal 0 1`.
* `hasDerivAt_gaussianPDFReal_shift`, `abs_indicator_one_le`, `abs_hermite3_le`,
  `hermite3_gaussianPDFReal_bound`, `integrable_poly_mul_gaussianPDFReal`: shifted density
  derivatives and dominated-convergence bounds for Hermite kernels.
* `gaussianSmooth_mem_Icc`, `measurable_gaussianSmooth`, `inner_gaussianSmoothGrad_eq`,
  `sum_gaussianSmoothHess_eq`, `gaussianSmooth_slice_eq`, `hasDerivAt_gaussianSmooth_first`,
  `hasDerivAt_gaussianSmooth_second`: measurability, range bounds, orthogonal slicing, and
  first/second directional derivatives of `gaussianSmooth A σ`.

## References

* V. Bentkus (2003), *On the dependence of the Berry–Esseen bound on dimension*,
  J. Statist. Plann. Inference 113(2), 385–402, DOI `10.1016/s0378-3758(02)00094-0`.
* M. Raič (2019), *A multivariate Berry–Esseen theorem with explicit constants*,
  Bernoulli 25(4A), 2824–2853, DOI `10.3150/18-bej1072`.
* R. N. Bhattacharya and R. Ranga Rao (2010), *Normal Approximation and Asymptotic Expansions*,
  SIAM, DOI `10.1137/1.9780898719895`.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators InnerProductSpace
open PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

/-! ### Section 1: One-Dimensional Standard Gaussian Moments and Hermite Derivatives -/

/-- The second moment of the standard one-dimensional Gaussian distribution is `1`. -/
lemma integral_sq_gaussianReal :
    ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h : Var[id; gaussianReal 0 1] =
      ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) - (∫ t : ℝ, t ∂(gaussianReal 0 1)) ^ 2 :=
    variance_eq_sub (memLp_id_gaussianReal (2 : ℝ≥0))
  simp at h
  linarith

/-- The fourth moment of the standard one-dimensional Gaussian distribution is `3`. -/
lemma integral_pow_four_gaussianReal :
    ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
  set c : ℝ := (√(2 * π))⁻¹
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = c * exp (-t ^ 2 / 2) := by
    intro t
    simp [gaussianPDFReal_def, c]
  have h_eq : ∀ f : ℝ → ℝ, ∫ t : ℝ, f t ∂(gaussianReal 0 1) =
      ∫ t : ℝ, f t * (c * exp (-t ^ 2 / 2)) := by
    intro f
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [gaussianPDF_def]
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), hpdf t, smul_eq_mul, mul_comm]
  have h_int_exp : Integrable (fun t : ℝ => exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h_int4 : Integrable (fun t : ℝ => t ^ 4 * (c * exp (-t ^ 2 / 2))) := by
    refine (h_int_exp.const_mul (32 * |c|)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    have hpow : (t ^ 2 / 4) ^ 2 / (2 : ℕ).factorial ≤ exp (t ^ 2 / 4) :=
      Real.pow_div_factorial_le_exp (t ^ 2 / 4) (by positivity) 2
    have ht4 : t ^ 4 ≤ 32 * exp (t ^ 2 / 4) := by
      norm_num [Nat.factorial] at hpow
      linarith
    have hmul : t ^ 4 * exp (-t ^ 2 / 2) ≤ 32 * exp (-(1 / 4 : ℝ) * t ^ 2) := by
      calc t ^ 4 * exp (-t ^ 2 / 2)
          ≤ 32 * exp (t ^ 2 / 4) * exp (-t ^ 2 / 2) := by gcongr
        _ = 32 * exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4),
      abs_of_pos (exp_pos _)]
    calc t ^ 4 * (|c| * exp (-t ^ 2 / 2))
        = |c| * (t ^ 4 * exp (-t ^ 2 / 2)) := by ring
      _ ≤ |c| * (32 * exp (-(1 / 4 : ℝ) * t ^ 2)) := by gcongr
      _ = 32 * |c| * exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
  have h_int2 : Integrable (fun t : ℝ => t ^ 2 * (c * exp (-t ^ 2 / 2))) := by
    refine (h_int_exp.const_mul (4 * |c|)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    have hle : t ^ 2 / 4 + 1 ≤ exp (t ^ 2 / 4) := Real.add_one_le_exp (t ^ 2 / 4)
    have ht2 : t ^ 2 ≤ 4 * exp (t ^ 2 / 4) := by linarith
    have hmul : t ^ 2 * exp (-t ^ 2 / 2) ≤ 4 * exp (-(1 / 4 : ℝ) * t ^ 2) := by
      calc t ^ 2 * exp (-t ^ 2 / 2)
          ≤ 4 * exp (t ^ 2 / 4) * exp (-t ^ 2 / 2) := by gcongr
        _ = 4 * exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (exp_pos _)]
    calc t ^ 2 * (|c| * exp (-t ^ 2 / 2))
        = |c| * (t ^ 2 * exp (-t ^ 2 / 2)) := by ring
      _ ≤ |c| * (4 * exp (-(1 / 4 : ℝ) * t ^ 2)) := by gcongr
      _ = 4 * |c| * exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
  let F : ℝ → ℝ := fun t => -t ^ 3 * (c * exp (-t ^ 2 / 2))
  let F' : ℝ → ℝ := fun t =>
    t ^ 4 * (c * exp (-t ^ 2 / 2)) - 3 * (t ^ 2 * (c * exp (-t ^ 2 / 2)))
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 3) (-(3 * t ^ 2)) t := by
      convert (hasDerivAt_pow 3 t).neg using 1
    have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hsq.neg.div_const 2) using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => c * exp (-x ^ 2 / 2))
        (c * (exp (-t ^ 2 / 2) * (-t))) t :=
      (h2.exp).const_mul c
    convert h1.mul h3 using 1
    dsimp [F']
    ring
  have hF_bound : ∀ t : ℝ, t ≠ 0 → ‖F t‖ ≤ 8 * |c| / |t| := by
    intro t ht
    have hpow : (t ^ 2 / 2) ^ 2 / (2 : ℕ).factorial ≤ exp (t ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (t ^ 2 / 2) (by positivity) 2
    have ht4 : t ^ 4 ≤ 8 * exp (t ^ 2 / 2) := by
      norm_num [Nat.factorial] at hpow
      linarith
    have h_exp : exp (-t ^ 2 / 2) ≤ 8 / t ^ 4 := by
      rw [le_div_iff₀ (by positivity : 0 < t ^ 4)]
      calc exp (-t ^ 2 / 2) * t ^ 4
          ≤ exp (-t ^ 2 / 2) * (8 * exp (t ^ 2 / 2)) := by gcongr
        _ = 8 * (exp (-t ^ 2 / 2) * exp (t ^ 2 / 2)) := by ring
        _ = 8 := by
            rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
    have ht_pos : 0 < |t| := abs_pos.mpr ht
    have ht4_abs : t ^ 4 = |t| ^ 4 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (|t| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |t| ^ 4 := by ring
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_of_pos (exp_pos _)]
    calc |t| ^ 3 * (|c| * exp (-t ^ 2 / 2))
        ≤ |t| ^ 3 * (|c| * (8 / t ^ 4)) := by gcongr
      _ = |t| ^ 3 * (|c| * (8 / |t| ^ 4)) := by rw [ht4_abs]
      _ = 8 * |c| / |t| := by field_simp
  have h_tendsto : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop → Tendsto F l (𝓝 0) := by
    intro l hl
    have h0 : Tendsto (fun t : ℝ => 8 * |c| / |t|) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with t ht
    exact hF_bound t (abs_pos.mp ht)
  have hbot : Tendsto F atBot (𝓝 0) := h_tendsto atBot tendsto_abs_atBot_atTop
  have htop : Tendsto F atTop (𝓝 0) := h_tendsto atTop tendsto_abs_atTop_atTop
  have h_int_F' : ∫ t : ℝ, F' t = 0 := by
    have := integral_of_hasDerivAt_of_tendsto hderiv (h_int4.sub (h_int2.const_mul 3)) hbot htop
    simpa using this
  have h_sub : (∫ t : ℝ, t ^ 4 * (c * exp (-t ^ 2 / 2))) -
      3 * (∫ t : ℝ, t ^ 2 * (c * exp (-t ^ 2 / 2))) = 0 := by
    rw [← integral_const_mul, ← integral_sub h_int4 (h_int2.const_mul 3)]
    exact h_int_F'
  have h2 : ∫ t : ℝ, t ^ 2 * (c * exp (-t ^ 2 / 2)) = 1 := by
    rw [← h_eq (fun t => t ^ 2)]
    exact integral_sq_gaussianReal
  rw [h_eq (fun t => t ^ 4)]
  linarith

/-- The absolute first moment of the third probabilists' Hermite polynomial `t^3 - 3t`
under the standard one-dimensional Gaussian distribution is at most `5`. -/
lemma integral_abs_hermite3_gaussianReal_le :
    ∫ t : ℝ, |t ^ 3 - 3 * t| ∂(gaussianReal 0 1) ≤ 5 := by
  have hpt : ∀ t : ℝ, |t ^ 3 - 3 * t| ≤ (3 / 2 : ℝ) + 2 * t ^ 2 + (1 / 2 : ℝ) * t ^ 4 := by
    intro t
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (t ^ 2 - t), sq_nonneg (t + 1), sq_nonneg (t ^ 2 + t), sq_nonneg (t - 1)]
  have hsq_int : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
    by_contra h
    have h0 := integral_sq_gaussianReal
    rw [integral_undef h] at h0
    norm_num at h0
  have hfour_int : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 1) := by
    by_contra h
    have h0 := integral_pow_four_gaussianReal
    rw [integral_undef h] at h0
    norm_num at h0
  have hbound_int :
      Integrable (fun t : ℝ => (3 / 2 : ℝ) + 2 * t ^ 2 + (1 / 2 : ℝ) * t ^ 4) (gaussianReal 0 1) :=
    ((integrable_const _).add (hsq_int.const_mul 2)).add (hfour_int.const_mul (1 / 2))
  have habs_int : Integrable (fun t : ℝ => |t ^ 3 - 3 * t|) (gaussianReal 0 1) :=
    hbound_int.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_abs]; exact hpt t)
  calc
    ∫ t : ℝ, |t ^ 3 - 3 * t| ∂(gaussianReal 0 1)
      ≤ ∫ t : ℝ, ((3 / 2 : ℝ) + 2 * t ^ 2 + (1 / 2 : ℝ) * t ^ 4) ∂(gaussianReal 0 1) :=
        integral_mono habs_int hbound_int hpt
    _ = ∫ t : ℝ, ((3 / 2 : ℝ) + 2 * t ^ 2) ∂(gaussianReal 0 1) +
          ∫ t : ℝ, (1 / 2 : ℝ) * t ^ 4 ∂(gaussianReal 0 1) :=
        integral_add ((integrable_const _).add (hsq_int.const_mul 2)) (hfour_int.const_mul _)
    _ = (∫ _ : ℝ, (3 / 2 : ℝ) ∂(gaussianReal 0 1) +
          ∫ t : ℝ, 2 * t ^ 2 ∂(gaussianReal 0 1)) +
          ∫ t : ℝ, (1 / 2 : ℝ) * t ^ 4 ∂(gaussianReal 0 1) := by
        rw [integral_add (integrable_const _) (hsq_int.const_mul 2)]
    _ = ((3 / 2 : ℝ) + 2 * ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1)) +
          (1 / 2 : ℝ) * ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) := by
        rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ = 5 := by
        rw [integral_sq_gaussianReal, integral_pow_four_gaussianReal]
        norm_num

/-- First, second, and third derivatives of the shifted standard Gaussian density
`a ↦ gaussianPDFReal 0 1 (w - a)`. -/
lemma hasDerivAt_gaussianPDFReal_shift (w a : ℝ) :
    HasDerivAt (fun s => gaussianPDFReal 0 1 (w - s))
      ((w - a) * gaussianPDFReal 0 1 (w - a)) a ∧
    HasDerivAt (fun s => (w - s) * gaussianPDFReal 0 1 (w - s))
      (((w - a) ^ 2 - 1) * gaussianPDFReal 0 1 (w - a)) a ∧
    HasDerivAt (fun s => ((w - s) ^ 2 - 1) * gaussianPDFReal 0 1 (w - s))
      (((w - a) ^ 3 - 3 * (w - a)) * gaussianPDFReal 0 1 (w - a)) a := by
  have hsub : HasDerivAt (fun s : ℝ => w - s) (-1) a :=
    (hasDerivAt_id' a).const_sub w
  have h1 : HasDerivAt (fun s => gaussianPDFReal 0 1 (w - s))
      ((w - a) * gaussianPDFReal 0 1 (w - a)) a := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have harg : HasDerivAt (fun s => -(w - s) ^ 2 / 2) (w - a) a := by
      convert (hsub.pow 2).neg.div_const 2 using 1
      ring
    convert harg.exp.const_mul (√(2 * π))⁻¹ using 1
    ring
  have h2 : HasDerivAt (fun s => (w - s) * gaussianPDFReal 0 1 (w - s))
      (((w - a) ^ 2 - 1) * gaussianPDFReal 0 1 (w - a)) a := by
    convert hsub.mul h1 using 1
    ring
  have h3 : HasDerivAt (fun s => ((w - s) ^ 2 - 1) * gaussianPDFReal 0 1 (w - s))
      (((w - a) ^ 3 - 3 * (w - a)) * gaussianPDFReal 0 1 (w - a)) a := by
    convert ((hsub.pow 2).sub_const 1).mul h1 using 1
    simp only [Pi.pow_apply]
    ring
  exact ⟨h1, h2, h3⟩

/-! ### Section 2: Gaussian-Mollified Indicators and Cubic Taylor Remainder -/

/-- The Gaussian mollification (Weierstrass transform) of the indicator of `A ⊆ ℝ^d`
at smoothing scale `σ`. -/
@[expose] noncomputable def gaussianSmooth {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d),
    Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The gradient of `gaussianSmooth A σ` at `x`, obtained via Gaussian integration by parts. -/
@[expose] noncomputable def gaussianSmoothGrad {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ⁻¹ • ∫ z : EuclideanSpace ℝ (Fin d),
    Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) • z
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The `(j, k)` Hessian entry of `gaussianSmooth A σ` at `x`, obtained via second-order
Gaussian integration by parts. -/
@[expose] noncomputable def gaussianSmoothHess {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
    Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) * (z j * z k - if j = k then 1 else 0)
    ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- `gaussianSmooth A σ x` lies in `[0, 1]`. -/
lemma gaussianSmooth_mem_Icc {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianSmooth A σ x ∧ gaussianSmooth A σ x ≤ 1 := by
  refine ⟨integral_nonneg fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
  by_cases hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z)) (stdGaussian (EuclideanSpace ℝ (Fin d)))
  · calc
      gaussianSmooth A σ x
          ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            refine integral_mono hint (integrable_const (1 : ℝ)) fun z => ?_
            by_cases hz : x + σ • z ∈ A <;> simp [hz]
      _ = 1 := by simp
  · rw [gaussianSmooth, integral_undef hint]
    exact zero_le_one

/-- For a measurable set `A`, `gaussianSmooth A σ` is measurable. -/
@[fun_prop]
lemma measurable_gaussianSmooth {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (σ : ℝ) :
    Measurable (gaussianSmooth A σ) := by
  have hf : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Set.indicator A (fun _ => (1 : ℝ)) (p.1 + σ • p.2)) :=
    (measurable_const.indicator hA).comp (measurable_fst.add (measurable_snd.const_smul σ))
  exact hf.stronglyMeasurable.integral_prod_right.measurable

/-- Inner product representation of `gaussianSmoothGrad A σ x`. -/
lemma inner_gaussianSmoothGrad_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (σ : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    ⟪gaussianSmoothGrad A σ x, h⟫_ℝ =
      σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) * ⟪z, h⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hscale := integrable_stdGaussian_scaling (d := d) (r := 1 / 2) (by norm_num)
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) • z)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine (hscale.const_mul ((8 / 3 : ℝ) * (2 : ℝ) ^ d)).mono' ?_
      (Filter.Eventually.of_forall fun z => ?_)
    · exact ((((measurable_const (a := (1 : ℝ))).indicator hA).comp
        (measurable_const.add (measurable_id.const_smul σ))).smul
        measurable_id).aestronglyMeasurable
    · have hle : ‖Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) • z‖ ≤ ‖z‖ := by
        by_cases hz : x + σ • z ∈ A <;> simp [hz]
      have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hexp : 1 + (1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2 ≤
          Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by
        linarith [Real.add_one_le_exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2)]
      have h2 : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        ‖Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) • z‖
            ≤ ‖z‖ := hle
        _ ≤ 1 + ‖z‖ ^ 2 := h1
        _ ≤ (8 / 3 : ℝ) * (1 + (1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by nlinarith
        _ ≤ (8 / 3 : ℝ) * Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by nlinarith
        _ = (8 / 3 : ℝ) * (2 : ℝ) ^ d *
            ((1 / 2 : ℝ) ^ d * Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2)) := by
          have : (8 / 3 : ℝ) * (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ d *
              Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2)) =
              (8 / 3 : ℝ) * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
              Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by ring
          rw [this, h2, mul_one]
  rw [gaussianSmoothGrad, inner_smul_left]
  simp only [conj_trivial]
  congr 1
  rw [real_inner_comm]
  change (innerSL ℝ h) _ = _
  rw [← (innerSL ℝ h).integral_comp_comm hint]
  congr 1
  ext z
  rw [innerSL_apply_apply, inner_smul_right, real_inner_comm]


/-- Quadratic form representation of `gaussianSmoothHess A σ x`. -/
lemma sum_gaussianSmoothHess_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (σ : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, ∑ k : Fin d, gaussianSmoothHess A σ x j k * h j * h k =
      σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [gaussianSmoothHess, mul_assoc, ← Finset.mul_sum]
  congr 1
  have h_push : ∀ j k : Fin d,
      (∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + σ • z) * (z j * z k - if j = k then 1 else 0)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) * (h j * h k) =
      ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + σ • z) *
          ((z j * z k - if j = k then 1 else 0) * h j * h k)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro j k
    rw [← integral_mul_const]
    congr 1; ext z; ring
  simp_rw [h_push]
  have h_sq : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hsc := integrable_stdGaussian_scaling (d := d) (r := (1 / 2 : ℝ)) (by norm_num)
    refine (hsc.const_mul ((8 / 3 : ℝ) * (2 : ℝ) ^ d)).mono'
      (continuous_norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hexp : (3 / 8 : ℝ) * ‖z‖ ^ 2 ≤ Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by
      have h1 : (1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2 = (3 / 8 : ℝ) * ‖z‖ ^ 2 := by ring
      rw [h1]
      linarith [Real.add_one_le_exp ((3 / 8 : ℝ) * ‖z‖ ^ 2)]
    have hpow : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc ‖z‖ ^ 2
        = (8 / 3 : ℝ) * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) * ((3 / 8 : ℝ) * ‖z‖ ^ 2) := by
          rw [hpow]; ring
      _ ≤ (8 / 3 : ℝ) * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
            Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2) := by
          gcongr
      _ = (8 / 3 : ℝ) * (2 : ℝ) ^ d *
            ((1 / 2 : ℝ) ^ d * Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖z‖ ^ 2 / 2)) := by
          ring
  have h_ind_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
      A.indicator (fun _ => (1 : ℝ)) (x + σ • z)) :=
    (measurable_const.indicator hA).comp
      (continuous_const.add (continuous_const_smul σ)).measurable
  have h_int : ∀ j k : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
      A.indicator (fun _ => (1 : ℝ)) (x + σ • z) *
        ((z j * z k - if j = k then 1 else 0) * h j * h k))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    intro j k
    refine ((h_sq.add (integrable_const (1 : ℝ))).mul_const |h j * h k|).mono' ?_ ?_
    · exact h_ind_meas.aestronglyMeasurable.mul
        (((((PiLp.continuous_apply 2 _ j).mul (PiLp.continuous_apply 2 _ k)).sub
          continuous_const).mul continuous_const).mul continuous_const).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_assoc]
      have h1 : |A.indicator (fun _ => (1 : ℝ)) (x + σ • z)| ≤ 1 := by
        by_cases hz : x + σ • z ∈ A <;> simp [hz]
      have h2 : |z j * z k - if j = k then 1 else 0| ≤ ‖z‖ ^ 2 + 1 := by
        calc |z j * z k - if j = k then 1 else 0|
            ≤ |z j * z k| + |if j = k then (1 : ℝ) else 0| := abs_sub _ _
          _ ≤ ‖z‖ ^ 2 + 1 := by
            gcongr
            · rw [abs_mul, sq]
              exact mul_le_mul (PiLp.norm_apply_le z j) (PiLp.norm_apply_le z k)
                (abs_nonneg _) (norm_nonneg _)
            · split_ifs <;> norm_num
      rw [← abs_mul (h j) (h k)]
      calc |A.indicator (fun _ => (1 : ℝ)) (x + σ • z)| *
            (|z j * z k - if j = k then 1 else 0| * |h j * h k|)
          ≤ 1 * ((‖z‖ ^ 2 + 1) * |h j * h k|) := by gcongr
        _ = (‖z‖ ^ 2 + 1) * |h j * h k| := one_mul _
  simp_rw [← integral_finsetSum Finset.univ (fun k _ => h_int _ k)]
  rw [← integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ (fun k _ => h_int j k))]
  congr 1; ext z
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  · rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Real.norm_eq_abs, sq]

private lemma orthSplit_fst {d : ℕ} (u z : EuclideanSpace ℝ (Fin d)) :
    (orthSplit u z).1 = ⟪z, u⟫_ℝ := rfl

private lemma orthSplit_snd {d : ℕ} (u z : EuclideanSpace ℝ (Fin d)) :
    (orthSplit u z).2 = (ℝ ∙ u)ᗮ.orthogonalProjectionOnto z := rfl

/-- Orthogonal slice representation of `gaussianSmooth A σ (x + a • u)` along a unit vector `u`. -/
lemma gaussianSmooth_slice_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    gaussianSmooth A σ (x + a • u) =
      ∫ y : (ℝ ∙ u)ᗮ,
        (∫ w : ℝ, Set.indicator A (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : _))) *
          gaussianPDFReal 0 1 (w - a / σ))
        ∂(stdGaussian (ℝ ∙ u)ᗮ) := by
  rw [gaussianSmooth]
  have hmp := measurePreserving_orthSplit hu
  let g : ℝ × (ℝ ∙ u)ᗮ → ℝ := fun p =>
    Set.indicator A (fun _ => (1 : ℝ))
      (x + a • u + σ • (p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d))))
  have hg_comp : ∀ z : EuclideanSpace ℝ (Fin d),
      Set.indicator A (fun _ => (1 : ℝ)) (x + a • u + σ • z) = g (orthSplit u z) := by
    intro z
    dsimp only [g]
    rw [orthSplit_fst, orthSplit_snd, ← eq_inner_smul_add_orthProj hu z]
  simp_rw [hg_comp]
  have hg_meas : Measurable g := by
    refine (measurable_const.indicator hA).comp ?_
    exact measurable_const.add
      ((measurable_fst.smul_const u).add (continuous_subtype_val.measurable.comp measurable_snd)
        |>.const_smul σ)
  have h_eq : ∫ z : EuclideanSpace ℝ (Fin d), g (orthSplit u z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ p : ℝ × (ℝ ∙ u)ᗮ, g p ∂((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
  rw [h_eq]
  have hint : Integrable g ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    classical
    dsimp only [g]
    rw [Set.indicator_apply]
    split_ifs <;> simp
  rw [integral_prod_symm _ hint]
  congr 1
  ext y
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hpdf : ∀ t : ℝ, (gaussianPDF 0 1 t).toReal = gaussianPDFReal 0 1 t :=
    fun t => ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)
  simp_rw [hpdf, smul_eq_mul]
  rw [← integral_sub_right_eq_self _ (a / σ)]
  congr 1
  ext w
  rw [mul_comm]
  dsimp only [g]
  congr 2
  rw [smul_add, smul_add, smul_smul, smul_smul, mul_sub, mul_div_cancel₀ _ hσ.ne', sub_smul]
  abel


private lemma abs_mul_gaussianPDFReal_shift_le {w b : ℝ} (hb : |b| ≤ 1) :
    |w - b| * gaussianPDFReal 0 1 (w - b) ≤
      3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2) := by
  have hb2 : b ^ 2 ≤ 1 := by
    have := abs_le.mp hb
    nlinarith
  have hexp1 : Real.exp (-(w - b) ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * w ^ 2)
      := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (w - 2 * b)]
  have hpdf : gaussianPDFReal 0 1 (w - b) ≤
      (√(2 * π))⁻¹ * (Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    gcongr
  have habs : |w - b| ≤ 3 * Real.exp ((1 / 8 : ℝ) * w ^ 2) := by
    have h1 : |w - b| ≤ |w| + 1 := by
      have := abs_le.mp hb
      rw [abs_le]
      constructor <;> linarith [neg_abs_le w, le_abs_self w]
    have h2 : |w| + 1 ≤ 3 * (1 + (1 / 8 : ℝ) * w ^ 2) := by
      nlinarith [sq_nonneg (|w| - 4 / 3), sq_abs w]
    have h3 : 1 + (1 / 8 : ℝ) * w ^ 2 ≤ Real.exp ((1 / 8 : ℝ) * w ^ 2) := by
      linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * w ^ 2)]
    linarith
  calc |w - b| * gaussianPDFReal 0 1 (w - b)
      ≤ (3 * Real.exp ((1 / 8 : ℝ) * w ^ 2)) *
          ((√(2 * π))⁻¹ * (Real.exp (1 / 2) * Real.exp (-(1 / 4 : ℝ) * w ^ 2))) := by
        exact mul_le_mul habs hpdf (gaussianPDFReal_nonneg _ _ _) (by positivity)
    _ = 3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) *
          (Real.exp ((1 / 8 : ℝ) * w ^ 2) * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) := by
        ring
    _ = 3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma hasDerivAt_gaussianSmooth_unit_zero {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun a : ℝ => gaussianSmooth A σ (x + a • u))
      (σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + σ • z) * ⟪z, u⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) 0 := by
  let ind : (ℝ ∙ u)ᗮ → ℝ → ℝ := fun y w =>
    Set.indicator A (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))))
  let F : ℝ → (ℝ ∙ u)ᗮ → ℝ → ℝ := fun a y w => ind y w * gaussianPDFReal 0 1 (w - a / σ)
  let F' : ℝ → (ℝ ∙ u)ᗮ → ℝ → ℝ := fun a y w =>
    ind y w * (σ⁻¹ * ((w - a / σ) * gaussianPDFReal 0 1 (w - a / σ)))
  let B : ℝ → ℝ := fun w =>
    σ⁻¹ * (3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2))
  have hB_int : Integrable B volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _).const_mul _
  have hind_meas : Measurable (fun p : (ℝ ∙ u)ᗮ × ℝ => ind p.1 p.2) := by
    have hmap : Continuous (fun p : (ℝ ∙ u)ᗮ × ℝ =>
        x + σ • (p.2 • u + (p.1 : EuclideanSpace ℝ (Fin d)))) := by
      fun_prop
    exact measurable_const.indicator (hA.preimage hmap.measurable)
  have hind_abs : ∀ y w, |ind y w| ≤ 1 := by
    intro y w
    dsimp only [ind]
    by_cases hmem : x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))) ∈ A
    · rw [Set.indicator_of_mem hmem]; norm_num
    · rw [Set.indicator_of_notMem hmem]; norm_num
  have hF_meas_prod : ∀ a : ℝ, StronglyMeasurable (fun p : (ℝ ∙ u)ᗮ × ℝ => F a p.1 p.2) := by
    intro a
    refine (hind_meas.mul ?_).stronglyMeasurable
    exact (measurable_gaussianPDFReal 0 1).comp (measurable_snd.sub measurable_const)
  have hF'_meas_prod : ∀ a : ℝ, StronglyMeasurable (fun p : (ℝ ∙ u)ᗮ × ℝ => F' a p.1 p.2) := by
    intro a
    refine (hind_meas.mul ?_).stronglyMeasurable
    refine measurable_const.mul ((measurable_snd.sub measurable_const).mul ?_)
    exact (measurable_gaussianPDFReal 0 1).comp (measurable_snd.sub measurable_const)
  have hF_bound : ∀ a y w, ‖F a y w‖ ≤ gaussianPDFReal 0 1 (w - a / σ) := by
    intro a y w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    calc |ind y w| * gaussianPDFReal 0 1 (w - a / σ)
        ≤ 1 * gaussianPDFReal 0 1 (w - a / σ) :=
          mul_le_mul_of_nonneg_right (hind_abs y w) (gaussianPDFReal_nonneg _ _ _)
      _ = gaussianPDFReal 0 1 (w - a / σ) := one_mul _
  have hF_int : ∀ a y, Integrable (F a y) volume := by
    intro a y
    have hpdf_int : Integrable (fun w : ℝ => gaussianPDFReal 0 1 (w - a / σ)) volume :=
      (integrable_gaussianPDFReal 0 1).comp_sub_right (a / σ)
    refine hpdf_int.mono'
      ((hF_meas_prod a).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (hF_bound a y)
  have hF'_bound : ∀ y w, ∀ a ∈ Metric.ball (0 : ℝ) σ, ‖F' a y w‖ ≤ B w := by
    intro y w a ha
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
    have hab : |a / σ| ≤ 1 := by
      rw [abs_div, abs_of_pos hσ, div_le_one hσ]
      exact ha.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hσ),
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    calc |ind y w| * (σ⁻¹ * (|w - a / σ| * gaussianPDFReal 0 1 (w - a / σ)))
        ≤ 1 * (σ⁻¹ * (3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) * Real.exp (-(1 / 8 : ℝ) * w ^ 2))) := by
          apply mul_le_mul (hind_abs y w)
          · exact mul_le_mul_of_nonneg_left (abs_mul_gaussianPDFReal_shift_le hab) (by positivity)
          · exact mul_nonneg (by positivity)
              (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg _ _ _))
          · exact zero_le_one
      _ = B w := one_mul _
  have hF_deriv : ∀ y w a, HasDerivAt (fun t => F t y w) (F' a y w) a := by
    intro y w a
    have h1 := (hasDerivAt_gaussianPDFReal_shift w (a / σ)).1
    have h2 : HasDerivAt (fun t : ℝ => t / σ) (1 / σ) a := (hasDerivAt_id' a).div_const σ
    have h3 := HasDerivAt.comp a h1 h2
    have h4 := h3.const_mul (ind y w)
    refine h4.congr_deriv ?_
    dsimp only [F']
    rw [one_div]
    ring
  have hinner_deriv : ∀ y : (ℝ ∙ u)ᗮ, ∀ a ∈ Metric.ball (0 : ℝ) σ,
      HasDerivAt (fun t => ∫ w : ℝ, F t y w) (∫ w : ℝ, F' a y w) a := by
    intro y a ha
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds ha)
      (Filter.Eventually.of_forall fun t =>
        ((hF_meas_prod t).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (hF_int a y)
      ((hF'_meas_prod a).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w t ht => hF'_bound y w t ht)
      hB_int
      (Filter.Eventually.of_forall fun w t _ => hF_deriv y w t)
    exact h.2
  have houter_int : Integrable (fun y : (ℝ ∙ u)ᗮ => ∫ w : ℝ, F 0 y w) (stdGaussian (ℝ ∙ u)ᗮ) := by
    refine (integrable_const (∫ w : ℝ, gaussianPDFReal 0 1 w)).mono'
      (hF_meas_prod 0).integral_prod_right'.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    calc ‖∫ w : ℝ, F 0 y w‖
        ≤ ∫ w : ℝ, ‖F 0 y w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℝ, gaussianPDFReal 0 1 w := by
          refine integral_mono (hF_int 0 y).norm (integrable_gaussianPDFReal 0 1) fun w => ?_
          simpa using hF_bound 0 y w
  have houter_deriv : HasDerivAt
      (fun a : ℝ => ∫ y : (ℝ ∙ u)ᗮ, (∫ w : ℝ, F a y w) ∂(stdGaussian (ℝ ∙ u)ᗮ))
      (∫ y : (ℝ ∙ u)ᗮ, (∫ w : ℝ, F' 0 y w) ∂(stdGaussian (ℝ ∙ u)ᗮ)) 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) hσ)
      (Filter.Eventually.of_forall fun t =>
        (hF_meas_prod t).integral_prod_right'.aestronglyMeasurable)
      houter_int
      (hF'_meas_prod 0).integral_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y t ht => by
        have hF't_int : Integrable (F' t y) volume :=
          hB_int.mono'
            ((hF'_meas_prod t).comp_measurable
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun w => hF'_bound y w t ht)
        calc ‖∫ w : ℝ, F' t y w‖
            ≤ ∫ w : ℝ, ‖F' t y w‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ w : ℝ, B w := integral_mono hF't_int.norm hB_int (fun w => hF'_bound y w t ht))
      (integrable_const (∫ w : ℝ, B w))
      (Filter.Eventually.of_forall fun y t ht => hinner_deriv y t ht)
    exact h.2
  have hfun_eq : (fun a : ℝ => ∫ y : (ℝ ∙ u)ᗮ, (∫ w : ℝ, F a y w) ∂(stdGaussian (ℝ ∙ u)ᗮ)) =
      fun a : ℝ => gaussianSmooth A σ (x + a • u) := by
    ext a
    exact (gaussianSmooth_slice_eq hA hσ hu x a).symm
  rw [hfun_eq] at houter_deriv
  convert houter_deriv using 1
  have hderiv_rw : ∫ y : (ℝ ∙ u)ᗮ, (∫ w : ℝ, F' 0 y w) ∂(stdGaussian (ℝ ∙ u)ᗮ) =
      σ⁻¹ * ∫ y : (ℝ ∙ u)ᗮ, (∫ w : ℝ, ind y w * w ∂(gaussianReal 0 1)) ∂(stdGaussian (ℝ ∙ u)ᗮ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun w => gaussianPDF_lt_top)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [F', zero_div, sub_zero, toReal_gaussianPDF, smul_eq_mul]
    ring
  rw [hderiv_rw]
  congr 1
  have hmeas : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ => ind p.2 p.1 * p.1) :=
    (hind_meas.comp (measurable_snd.prodMk measurable_fst)).mul measurable_fst
  have hprod_int : Integrable (fun p : ℝ × (ℝ ∙ u)ᗮ => ind p.2 p.1 * p.1)
      ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    have habs_int_gauss : Integrable (fun w : ℝ => |w|) (gaussianReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
      rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun w => gaussianPDF_lt_top)]
      have hB0 : Integrable (fun w : ℝ => 3 * (√(2 * π))⁻¹ * Real.exp (1 / 2) *
          Real.exp (-(1 / 8 : ℝ) * w ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
      refine hB0.mono' (by
        simp only [toReal_gaussianPDF]
        exact (measurable_id.norm.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun w => ?_
      simp only [toReal_gaussianPDF, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), abs_abs]
      simpa using abs_mul_gaussianPDFReal_shift_le (w := w) (b := 0) (by simp)
    have hprod_abs : Integrable (fun p : ℝ × (ℝ ∙ u)ᗮ => |p.1|)
        ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) :=
      habs_int_gauss.comp_fst _
    refine hprod_abs.mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |ind p.2 p.1| * |p.1|
        ≤ 1 * |p.1| := mul_le_mul_of_nonneg_right (hind_abs p.2 p.1) (abs_nonneg _)
      _ = |p.1| := one_mul _
  rw [← integral_prod_symm _ hprod_int]
  have hmp := measurePreserving_orthSplit hu
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [ind]
  rw [orthSplit_fst, orthSplit_snd, ← eq_inner_smul_add_orthProj hu z]

/-- First directional derivative of `gaussianSmooth A σ` along `s ↦ x + s • h`. -/
lemma hasDerivAt_gaussianSmooth_first {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ)
    (x h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun t => gaussianSmooth A σ (x + t • h))
      (σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + s • h + σ • z) * ⟪z, h⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) s := by
  by_cases hh : h = 0
  · subst hh
    simp only [smul_zero, add_zero, inner_zero_right, mul_zero, integral_zero]
    exact hasDerivAt_const s (gaussianSmooth A σ x)
  · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    set u : EuclideanSpace ℝ (Fin d) := ‖h‖⁻¹ • h
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hhu : ‖h‖ • u = h := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    set x' : EuclideanSpace ℝ (Fin d) := x + s • h
    have hunit := hasDerivAt_gaussianSmooth_unit_zero hA hσ hu x'
    have hval : (s - s) * ‖h‖ = 0 := by simp
    rw [← hval] at hunit
    have hcomp := hunit.comp s (((hasDerivAt_id' s).sub_const s).mul_const ‖h‖)
    have hfun : (fun a : ℝ => gaussianSmooth A σ (x' + a • u)) ∘ (fun t : ℝ => (t - s) * ‖h‖) =
        fun t : ℝ => gaussianSmooth A σ (x + t • h) := by
      ext t
      simp only [Function.comp_apply, x']
      congr 1
      rw [mul_smul, hhu, sub_smul]
      abel
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    rw [one_mul, mul_comm (σ⁻¹ * _), ← mul_assoc, mul_comm ‖h‖ σ⁻¹, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hinner : ⟪z, h⟫_ℝ = ‖h‖ * ⟪z, u⟫_ℝ := by
      calc ⟪z, h⟫_ℝ = ⟪z, ‖h‖ • u⟫_ℝ := by rw [hhu]
        _ = ‖h‖ * ⟪z, u⟫_ℝ := real_inner_smul_right z u ‖h‖
    rw [hinner]
    ring


private lemma gaussian_poly_dom (a₀ : ℝ) :
    ∀ a ∈ Metric.ball a₀ 1, ∀ w : ℝ,
      ‖((w - a) ^ 2 - 1) * gaussianPDFReal 0 1 (w - a)‖ ≤
        (√(2 * Real.pi))⁻¹ * (4 * Real.exp (1 / 4)) * Real.exp (-(1 / 8) * (w - a₀) ^ 2) := by
  intro a ha w
  rw [Metric.mem_ball, Real.dist_eq] at ha
  have hpdf : gaussianPDFReal 0 1 (w - a) = (√(2 * Real.pi))⁻¹ * Real.exp (-(w - a) ^ 2 / 2) := by
    simp [gaussianPDFReal_def]
  rw [hpdf, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  set u := w - a
  have h1 : |u ^ 2 - 1| ≤ u ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : u ^ 2 + 1 ≤ 4 * Real.exp (u ^ 2 / 4) := by
    have hexp := Real.add_one_le_exp (u ^ 2 / 4)
    linarith
  have h3 : -(u ^ 2 / 4) ≤ -(1 / 8) * (w - a₀) ^ 2 + 1 / 4 := by
    have habs : (a - a₀) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp ha]
    have hwa : w - a₀ = u + (a - a₀) := by ring
    nlinarith [sq_nonneg (u - (a - a₀))]
  have h4 : Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2) = Real.exp (-(u ^ 2 / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : Real.exp (-(u ^ 2 / 4)) ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8) * (w - a₀) ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsqrt : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    |u ^ 2 - 1| * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        ≤ (4 * Real.exp (u ^ 2 / 4)) * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
          gcongr
          linarith
    _ = (√(2 * Real.pi))⁻¹ * (4 * (Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2))) := by ring
    _ = (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(u ^ 2 / 4))) := by rw [h4]
    _ ≤ (√(2 * Real.pi))⁻¹ * (4 * (Real.exp (1 / 4) * Real.exp (-(1 / 8) * (w - a₀) ^ 2))) := by
          gcongr
    _ = (√(2 * Real.pi))⁻¹ * (4 * Real.exp (1 / 4)) * Real.exp (-(1 / 8) * (w - a₀) ^ 2) := by
          ring

private lemma gaussian_linear_dom (a₀ w : ℝ) :
    ‖(w - a₀) * gaussianPDFReal 0 1 (w - a₀)‖ ≤
      (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * (w - a₀) ^ 2)) := by
  have hpdf : gaussianPDFReal 0 1 (w - a₀) = (√(2 * Real.pi))⁻¹ * Real.exp (-(w - a₀) ^ 2 / 2) := by
    simp [gaussianPDFReal_def]
  rw [hpdf, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_pos (Real.exp_pos _)]
  set u := w - a₀
  have h1 : |u| ≤ u ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]
  have h2 : u ^ 2 + 1 ≤ 4 * Real.exp (u ^ 2 / 4) := by
    have hexp := Real.add_one_le_exp (u ^ 2 / 4)
    linarith
  have h4 : Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 4) * u ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsqrt : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    |u| * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
        ≤ (4 * Real.exp (u ^ 2 / 4)) * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
          gcongr
          linarith
    _ = (√(2 * Real.pi))⁻¹ * (4 * (Real.exp (u ^ 2 / 4) * Real.exp (-u ^ 2 / 2))) := by ring
    _ = (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * u ^ 2)) := by rw [h4]

private lemma integral_orthSplit_shift_eq {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (σ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) (a : ℝ) (P : ℝ → ℝ)
    (hP_meas : Measurable P)
    (hP_int : Integrable P (gaussianReal 0 1)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * P ⟪z, u⟫_ℝ
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
    ∫ w : ℝ,
      (∫ y : (ℝ ∙ u)ᗮ,
        A.indicator (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))))
        ∂(stdGaussian (ℝ ∙ u)ᗮ)) *
      (P (w - a) * gaussianPDFReal 0 1 (w - a)) := by
  let g : ℝ × (ℝ ∙ u)ᗮ → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) (x + σ • ((p.1 + a) • u + (p.2 : EuclideanSpace ℝ (Fin d)))) *
      P p.1
  have hcont_map : Continuous (fun p : ℝ × (ℝ ∙ u)ᗮ =>
      x + σ • ((p.1 + a) • u + (p.2 : EuclideanSpace ℝ (Fin d)))) := by
    fun_prop
  have hg_meas : Measurable g :=
    ((measurable_const.indicator hA).comp hcont_map.measurable).mul (hP_meas.comp measurable_fst)
  have hcomp : ∀ z : EuclideanSpace ℝ (Fin d),
      A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * P ⟪z, u⟫_ℝ =
        g (orthSplit u z) := by
    intro z
    have hz := eq_inner_smul_add_orthProj hu z
    have hvec : x + (a * σ) • u + σ • z =
        x + σ • (((orthSplit u z).1 + a) • u + ((orthSplit u z).2 : EuclideanSpace ℝ (Fin d))) := by
      rw [orthSplit_fst, orthSplit_snd]
      conv_lhs => rw [hz]
      rw [smul_add, smul_add, add_smul, smul_add, smul_smul, smul_smul, mul_comm a σ]
      abel
    simp only [g, hvec, orthSplit_fst]
  have hmp := measurePreserving_orthSplit hu
  have hg_int : Integrable g ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    refine (hP_int.norm.comp_fst (stdGaussian (ℝ ∙ u)ᗮ)).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    simp only [g, Real.norm_eq_abs, abs_mul]
    have hind : |A.indicator (fun _ => (1 : ℝ))
        (x + σ • ((p.1 + a) • u + (p.2 : EuclideanSpace ℝ (Fin d))))| ≤ 1 := by
      by_cases hp : x + σ • ((p.1 + a) • u + (p.2 : EuclideanSpace ℝ (Fin d))) ∈ A
      · rw [Set.indicator_of_mem hp]
        norm_num
      · rw [Set.indicator_of_notMem hp]
        norm_num
    calc
      |A.indicator (fun _ => (1 : ℝ))
          (x + σ • ((p.1 + a) • u + (p.2 : EuclideanSpace ℝ (Fin d))))| * |P p.1|
          ≤ 1 * |P p.1| := by gcongr
      _ = |P p.1| := one_mul _
  calc
    ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + (a * σ) • u + σ • z) * P ⟪z, u⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
        = ∫ z : EuclideanSpace ℝ (Fin d), g (orthSplit u z)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          simp_rw [hcomp]
    _ = ∫ p : ℝ × (ℝ ∙ u)ᗮ, g p
          ∂(Measure.map (orthSplit u) (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
          rw [integral_map hmp.measurable.aemeasurable]
          rw [hmp.map_eq]
          exact hg_meas.aestronglyMeasurable
    _ = ∫ p : ℝ × (ℝ ∙ u)ᗮ, g p ∂((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
          rw [hmp.map_eq]
    _ = ∫ w : ℝ, (∫ y : (ℝ ∙ u)ᗮ, g (w, y) ∂(stdGaussian (ℝ ∙ u)ᗮ)) ∂(gaussianReal 0 1) := by
          rw [integral_prod g hg_int]
    _ = ∫ w : ℝ,
          (∫ y : (ℝ ∙ u)ᗮ,
            A.indicator (fun _ => (1 : ℝ)) (x + σ • ((w + a) • u + (y : EuclideanSpace ℝ (Fin d))))
            ∂(stdGaussian (ℝ ∙ u)ᗮ)) * P w
          ∂(gaussianReal 0 1) := by
          congr 1
          ext w
          dsimp only [g]
          exact integral_mul_const _ _
    _ = ∫ w : ℝ,
          gaussianPDFReal 0 1 w *
            ((∫ y : (ℝ ∙ u)ᗮ,
              A.indicator (fun _ => (1 : ℝ)) (x + σ • ((w + a) • u
                  + (y : EuclideanSpace ℝ (Fin d))))
              ∂(stdGaussian (ℝ ∙ u)ᗮ)) * P w) := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
              (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
          congr 1
          ext w
          rw [toReal_gaussianPDF, smul_eq_mul]
    _ = ∫ w : ℝ,
          (∫ y : (ℝ ∙ u)ᗮ,
            A.indicator (fun _ => (1 : ℝ)) (x + σ • ((w + a) • u + (y : EuclideanSpace ℝ (Fin d))))
            ∂(stdGaussian (ℝ ∙ u)ᗮ)) * (P w * gaussianPDFReal 0 1 w) := by
          congr 1
          ext w
          ring
    _ = ∫ w : ℝ,
          (∫ y : (ℝ ∙ u)ᗮ,
            A.indicator (fun _ => (1 : ℝ))
              (x + σ • (((w - a) + a) • u + (y : EuclideanSpace ℝ (Fin d))))
            ∂(stdGaussian (ℝ ∙ u)ᗮ)) * (P (w - a) * gaussianPDFReal 0 1 (w - a)) := by
          rw [integral_sub_right_eq_self
            (fun w => (∫ y : (ℝ ∙ u)ᗮ,
              A.indicator (fun _ => (1 : ℝ)) (x + σ • ((w + a) • u
                  + (y : EuclideanSpace ℝ (Fin d))))
              ∂(stdGaussian (ℝ ∙ u)ᗮ)) * (P w * gaussianPDFReal 0 1 w)) a]
    _ = ∫ w : ℝ,
          (∫ y : (ℝ ∙ u)ᗮ,
            A.indicator (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))))
            ∂(stdGaussian (ℝ ∙ u)ᗮ)) * (P (w - a) * gaussianPDFReal 0 1 (w - a)) := by
          congr 1
          ext w
          rw [sub_add_cancel]

/-- Second directional derivative of `gaussianSmooth A σ` along `s ↦ x + s • h`. -/
lemma hasDerivAt_gaussianSmooth_second {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {σ : ℝ} (hσ : 0 < σ)
    (x h : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt
      (fun t => σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, h⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))))
      (σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
        Set.indicator A (fun _ => (1 : ℝ)) (x + s • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) s := by
  by_cases hh : h = 0
  · subst hh
    simp [hasDerivAt_const]
  set r : ℝ := ‖h‖
  have hr : 0 < r := norm_pos_iff.mpr hh
  set u : EuclideanSpace ℝ (Fin d) := r⁻¹ • h
  have hu : ‖u‖ = 1 := by
    simp [u, r, norm_smul, inv_mul_cancel₀ hr.ne']
  have hru : h = r • u := by
    simp [u, r, smul_smul, mul_inv_cancel₀ hr.ne']
  let φ : ℝ → ℝ := fun w =>
    ∫ y : (ℝ ∙ u)ᗮ,
      A.indicator (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))))
      ∂(stdGaussian (ℝ ∙ u)ᗮ)
  have hφ_meas : StronglyMeasurable φ := by
    have hcont : Continuous (fun p : ℝ × (ℝ ∙ u)ᗮ =>
        x + σ • (p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d)))) := by
      fun_prop
    exact ((measurable_const.indicator hA).comp
      hcont.measurable).stronglyMeasurable.integral_prod_right'
  have hφ_abs_le : ∀ w : ℝ, |φ w| ≤ 1 := by
    intro w
    have hnn : 0 ≤ φ w :=
      integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hle : φ w ≤ 1 := by
      by_cases hint : Integrable (fun y : (ℝ ∙ u)ᗮ =>
          A.indicator (fun _ => (1 : ℝ)) (x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d)))))
          (stdGaussian (ℝ ∙ u)ᗮ)
      · calc
          φ w ≤ ∫ _ : (ℝ ∙ u)ᗮ, (1 : ℝ) ∂(stdGaussian (ℝ ∙ u)ᗮ) := by
            refine integral_mono hint (integrable_const (1 : ℝ)) fun y => ?_
            by_cases hy : x + σ • (w • u + (y : EuclideanSpace ℝ (Fin d))) ∈ A
            · rw [Set.indicator_of_mem hy]
            · rw [Set.indicator_of_notMem hy]
              exact zero_le_one
          _ = 1 := by simp
      · rw [show φ w = 0 from integral_undef hint]
        exact zero_le_one
    rw [abs_of_nonneg hnn]
    exact hle
  have hint_P1 : Integrable (fun v : ℝ => v) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hdom : Integrable
        (fun w : ℝ => (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * (w - 0) ^ 2))) :=
      (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right 0).const_mul
        4).const_mul _
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    rw [toReal_gaussianPDF]
    simpa [sub_zero] using gaussian_linear_dom 0 w
  have hint_P2 : Integrable (fun v : ℝ => v ^ 2 - 1) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    have hdom : Integrable
        (fun w : ℝ =>
          (√(2 * Real.pi))⁻¹ * (4 * Real.exp (1 / 4)) * Real.exp (-(1 / 8) * (w - 0) ^ 2)) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right 0).const_mul _
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    rw [toReal_gaussianPDF]
    simpa [sub_zero] using gaussian_poly_dom 0 0 (Metric.mem_ball_self zero_lt_one) w
  set a₀ : ℝ := s * r / σ
  let F : ℝ → ℝ → ℝ := fun a w => φ w * ((w - a) * gaussianPDFReal 0 1 (w - a))
  let F' : ℝ → ℝ → ℝ := fun a w => φ w * (((w - a) ^ 2 - 1) * gaussianPDFReal 0 1 (w - a))
  let bound : ℝ → ℝ := fun w =>
    (√(2 * Real.pi))⁻¹ * (4 * Real.exp (1 / 4)) * Real.exp (-(1 / 8) * (w - a₀) ^ 2)
  have hF_meas : ∀ a : ℝ, AEStronglyMeasurable (F a) volume := fun a =>
    (hφ_meas.mul (by fun_prop)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a₀) volume :=
    (hφ_meas.mul (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F a₀) volume := by
    have hdom : Integrable
        (fun w : ℝ => (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * (w - a₀) ^ 2))) :=
      (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right a₀).const_mul
        4).const_mul _
    refine hdom.mono' (hF_meas a₀) (Filter.Eventually.of_forall fun w => ?_)
    calc
      ‖F a₀ w‖ = |φ w| * ‖(w - a₀) * gaussianPDFReal 0 1 (w - a₀)‖ := by
        simp [F, Real.norm_eq_abs]
      _ ≤ 1 * ((√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * (w - a₀) ^ 2))) := by
        gcongr
        · exact hφ_abs_le w
        · exact gaussian_linear_dom a₀ w
      _ = (√(2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4) * (w - a₀) ^ 2)) := one_mul _
  have hbound_int : Integrable bound volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right a₀).const_mul _
  have hderiv_a : HasDerivAt (fun a => ∫ w : ℝ, F a w) (∫ w : ℝ, F' a₀ w) a₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds a₀ zero_lt_one)
      (Filter.Eventually.of_forall hF_meas)
      hF_int
      hF'_meas
      (Filter.Eventually.of_forall fun w a ha => ?_)
      hbound_int
      (Filter.Eventually.of_forall fun w a _ =>
        (hasDerivAt_gaussianPDFReal_shift w a).2.1.const_mul (φ w))).2
    calc
      ‖F' a w‖ = |φ w| * ‖((w - a) ^ 2 - 1) * gaussianPDFReal 0 1 (w - a)‖ := by
        simp [F', Real.norm_eq_abs]
      _ ≤ 1 * bound w := by
        gcongr
        · exact hφ_abs_le w
        · exact gaussian_poly_dom a₀ a ha w
      _ = bound w := one_mul _
  have hlin : HasDerivAt (fun t : ℝ => t * r / σ) (r / σ) s := by
    simpa [one_mul] using ((hasDerivAt_id s).mul_const r).div_const σ
  have hcomp : HasDerivAt
      (fun t : ℝ => (σ⁻¹ * r) * ∫ w : ℝ, F (t * r / σ) w)
      ((σ⁻¹ * r) * ((∫ w : ℝ, F' a₀ w) * (r / σ))) s :=
    (hderiv_a.comp s hlin).const_mul (σ⁻¹ * r)
  have hfun_eq : (fun t : ℝ => (σ⁻¹ * r) * ∫ w : ℝ, F (t * r / σ) w) =
      (fun t : ℝ => σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, h⟫_ℝ
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
    ext t
    have hshift := integral_orthSplit_shift_eq hA σ hu x (t * r / σ) (fun v => v)
      measurable_id hint_P1
    have hvec : (t * r / σ * σ) • u = t • h := by
      rw [div_mul_cancel₀ _ hσ.ne', hru, mul_smul]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin d), ⟪z, h⟫_ℝ = r * ⟪z, u⟫_ℝ := by
      intro z
      rw [hru, inner_smul_right]
    calc
      (σ⁻¹ * r) * ∫ w : ℝ, F (t * r / σ) w
          = (σ⁻¹ * r) * ∫ z : EuclideanSpace ℝ (Fin d),
              A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, u⟫_ℝ
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            rw [← hshift, hvec]
      _ = σ⁻¹ * (r * ∫ z : EuclideanSpace ℝ (Fin d),
              A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, u⟫_ℝ
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by ring
      _ = σ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d),
              A.indicator (fun _ => (1 : ℝ)) (x + t • h + σ • z) * ⟪z, h⟫_ℝ
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            rw [← integral_const_mul]
            congr 2
            ext z
            rw [hinner z]
            ring
  have hderiv_eq : (σ⁻¹ * r) * ((∫ w : ℝ, F' a₀ w) * (r / σ)) =
      σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
        A.indicator (fun _ => (1 : ℝ)) (x + s • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hshift := integral_orthSplit_shift_eq hA σ hu x a₀ (fun v => v ^ 2 - 1)
      (by fun_prop) hint_P2
    have hvec : (a₀ * σ) • u = s • h := by
      rw [show a₀ * σ = s * r from div_mul_cancel₀ _ hσ.ne', hru, mul_smul]
    have hinner : ∀ z : EuclideanSpace ℝ (Fin d),
        ⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2 = r ^ 2 * (⟪z, u⟫_ℝ ^ 2 - 1) := by
      intro z
      rw [show ⟪z, h⟫_ℝ = r * ⟪z, u⟫_ℝ by rw [hru, inner_smul_right]]
      change (r * ⟪z, u⟫_ℝ) ^ 2 - r ^ 2 = r ^ 2 * (⟪z, u⟫_ℝ ^ 2 - 1)
      ring
    calc
      (σ⁻¹ * r) * ((∫ w : ℝ, F' a₀ w) * (r / σ))
          = σ⁻¹ ^ 2 * (r ^ 2 * ∫ w : ℝ, F' a₀ w) := by
            rw [div_eq_mul_inv]
            ring
      _ = σ⁻¹ ^ 2 * (r ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
              A.indicator (fun _ => (1 : ℝ)) (x + s • h + σ • z) * (⟪z, u⟫_ℝ ^ 2 - 1)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
            rw [← hshift, hvec]
      _ = σ⁻¹ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d),
              A.indicator (fun _ => (1 : ℝ)) (x + s • h + σ • z) * (⟪z, h⟫_ℝ ^ 2 - ‖h‖ ^ 2)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            rw [← integral_const_mul]
            congr 2
            ext z
            rw [hinner z]
            ring
  rw [hfun_eq, hderiv_eq] at hcomp
  exact hcomp


/-- The real-valued indicator function of any set has absolute value at most `1`. -/
lemma abs_indicator_one_le {α : Type*} (S : Set α) (y : α) :
    |S.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy]; norm_num
  · rw [Set.indicator_of_notMem hy]; norm_num

/-- Quartic polynomial domination of the third probabilists' Hermite polynomial `v^3 - 3v`. -/
lemma abs_hermite3_le (v : ℝ) : |v ^ 3 - 3 * v| ≤ 4 * (1 + v ^ 4) := by
  have hv4 : |v| ^ 4 = v ^ 4 := by
    calc |v| ^ 4 = (|v| ^ 2) ^ 2 := by ring
      _ = (v ^ 2) ^ 2 := by rw [sq_abs]
      _ = v ^ 4 := by ring
  have hv1 : |v| ≤ 1 + v ^ 4 := by
    by_cases h : |v| ≤ 1
    · nlinarith [sq_nonneg (v ^ 2)]
    · push Not at h
      have h12 : |v| ≤ |v| ^ 2 := by nlinarith
      have h24 : |v| ^ 2 ≤ |v| ^ 4 := by nlinarith [sq_nonneg |v|]
      linarith
  have hv3 : |v| ^ 3 ≤ 1 + v ^ 4 := by
    by_cases h : |v| ≤ 1
    · have : |v| ^ 3 ≤ 1 := by nlinarith [abs_nonneg v, sq_nonneg |v|]
      nlinarith [sq_nonneg (v ^ 2)]
    · push Not at h
      have h34 : |v| ^ 3 ≤ |v| ^ 4 := by
        calc |v| ^ 3 = |v| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |v| ^ 3 * |v| := by gcongr
          _ = |v| ^ 4 := by ring
      linarith
  calc |v ^ 3 - 3 * v|
      ≤ |v ^ 3| + |3 * v| := abs_sub _ _
    _ = |v| ^ 3 + 3 * |v| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (1 + v ^ 4) + 3 * (1 + v ^ 4) := by linarith
    _ = 4 * (1 + v ^ 4) := by ring

/-- Locally uniform Gaussian-envelope bound on the third Hermite kernel
`((w - a)^3 - 3(w - a)) * gaussianPDFReal 0 1 (w - a)` for `a ∈ Metric.ball a₀ 1`. -/
lemma hermite3_gaussianPDFReal_bound (a₀ w a : ℝ) (ha : a ∈ Metric.ball a₀ 1) :
    ‖((w - a) ^ 3 - 3 * (w - a)) * gaussianPDFReal 0 1 (w - a)‖ ≤
      (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4) * Real.exp (-(1 / 8) * (w - a₀) ^ 2) := by
  set v := w - a
  have hpoly : |v ^ 3 - 3 * v| ≤ 4 * (1 + v ^ 4) := abs_hermite3_le v
  have hexp1 : 1 + v ^ 4 ≤ 64 * Real.exp (v ^ 2 / 4) := by
    have hle : 1 + v ^ 2 / 8 ≤ Real.exp (v ^ 2 / 8) := by linarith [Real.add_one_le_exp (v ^ 2 / 8)]
    have hsq : (1 + v ^ 2 / 8) ^ 2 ≤ Real.exp (v ^ 2 / 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have heq : Real.exp (v ^ 2 / 8) ^ 2 = Real.exp (v ^ 2 / 4) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [heq] at hsq
    nlinarith [sq_nonneg v]
  have hdist : (a - a₀) ^ 2 ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at ha
    have : |a - a₀| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha.le 2
    simpa [sq_abs] using this
  have hquad : -(v ^ 2 / 4) ≤ 1 / 4 - (1 / 8) * (w - a₀) ^ 2 := by
    have : (w - a₀) ^ 2 ≤ 2 * v ^ 2 + 2 * (a - a₀) ^ 2 := by
      have hv' : w - a₀ = v + (a - a₀) := by simp [v]
      rw [hv']
      nlinarith [sq_nonneg (v - (a - a₀))]
    linarith
  have hpdf : gaussianPDFReal 0 1 v = (√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    congr 1; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 v), hpdf]
  calc |v ^ 3 - 3 * v| * ((√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2)))
      ≤ (4 * (64 * Real.exp (v ^ 2 / 4))) * ((√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2))) := by
        gcongr; linarith
    _ = (√(2 * π))⁻¹ * 256 * (Real.exp (v ^ 2 / 4) * Real.exp (-(v ^ 2 / 2))) := by ring
    _ = (√(2 * π))⁻¹ * 256 * Real.exp (-(v ^ 2 / 4)) := by
        rw [← Real.exp_add]; congr 1; ring_nf
    _ ≤ (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4 - (1 / 8) * (w - a₀) ^ 2) := by
        gcongr
    _ = (√(2 * π))⁻¹ * 256 * Real.exp (1 / 4) * Real.exp (-(1 / 8) * (w - a₀) ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring_nf

/-- Any measurable function dominated by `C * (1 + v^4)` is integrable against the standard
one-dimensional Gaussian density `gaussianPDFReal 0 1`. -/
lemma integrable_poly_mul_gaussianPDFReal (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ v, |g v| ≤ C * (1 + v ^ 4)) :
    Integrable (fun v : ℝ => g v * gaussianPDFReal 0 1 v) volume := by
  have hint : Integrable (fun v : ℝ => (√(2 * π))⁻¹ * (max C 0 * 64) *
      Real.exp (-(1 / 4) * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hint.mono' (hg.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have hexp1 : 1 + v ^ 4 ≤ 64 * Real.exp (v ^ 2 / 4) := by
    have hle : 1 + v ^ 2 / 8 ≤ Real.exp (v ^ 2 / 8) := by linarith [Real.add_one_le_exp (v ^ 2 / 8)]
    have hsq : (1 + v ^ 2 / 8) ^ 2 ≤ Real.exp (v ^ 2 / 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    have heq : Real.exp (v ^ 2 / 8) ^ 2 = Real.exp (v ^ 2 / 4) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [heq] at hsq
    nlinarith [sq_nonneg v]
  have hpdf : gaussianPDFReal 0 1 v = (√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    congr 1; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 v), hpdf]
  have h1 : |g v| ≤ max C 0 * (64 * Real.exp (v ^ 2 / 4)) := by
    have hnn : 0 ≤ 1 + v ^ 4 := by positivity
    calc |g v| ≤ C * (1 + v ^ 4) := hC v
      _ ≤ max C 0 * (1 + v ^ 4) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (64 * Real.exp (v ^ 2 / 4)) := by gcongr
  calc |g v| * ((√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2)))
      ≤ (max C 0 * (64 * Real.exp (v ^ 2 / 4))) * ((√(2 * π))⁻¹ * Real.exp (-(v ^ 2 / 2))) := by
        gcongr
    _ = (√(2 * π))⁻¹ * (max C 0 * 64) * (Real.exp (v ^ 2 / 4) * Real.exp (-(v ^ 2 / 2))) := by
        ring
    _ = (√(2 * π))⁻¹ * (max C 0 * 64) * Real.exp (-(1 / 4) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring_nf

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.LindebergSmoothing
