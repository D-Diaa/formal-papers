module

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearPyramid.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Four-Quadrant Bilinear Pyramid Adjoint Nullspace Uniqueness and Witnesses

This module characterizes the four-quadrant adjoint nullspace `FiniteElement.IsPyramidAdjointNull2D`
associated with homogeneous nonlocal midpoint boundary conditions on square elements
$E = [x_0 - h, x_0 + h] \times [y_0 - h, y_0 + h]$, proves that `elemPyramid2D x₀ y₀ h` spans the
one-dimensional nullspace via four-quadrant parity decomposition and Fourier sine/cosine mode
projection, and provides positive and negative witnesses for the Green identities, midpoint boundary
conditions, pyramid-weighted Poincaré inequality, and adjoint nullspace characterization.

## Main declarations

* `FiniteElement.IsPyramidAdjointNull2D`, `FiniteElement.isPyramidAdjointNull2D_elemPyramid2D`,
  `FiniteElement.isPyramidAdjointNull2D_linear_comb`,
  `FiniteElement.eq_smul_elemPyramid2D_of_isPyramidAdjointNull2D`,
  `FiniteElement.eq_elemPyramid2D_of_isPyramidAdjointNull2D`,
  `FiniteElement.integral_mul_laplacian_eq_zero_of_isPyramidAdjointNull2D`.
* `FiniteElement.integral_pyramidWeight2D_mul_laplacian_sq_add_sq`,
  `FiniteElement.not_hasNonlocalMidpointBC2D_sq_add_sq`,
  `FiniteElement.hasNonlocalMidpointBC2D_cos_pi_add_half`,
  `FiniteElement.integral_pyramidWeight2D_mul_laplacian_cos_pi_add_half`,
  `FiniteElement.integral_pyramidWeight2D_cos_pi_add_half_sq_le`,
  `FiniteElement.not_isPyramidAdjointNull2D_biquadratic`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Four-Quadrant Adjoint Nullspace Definition and Closure -/

section AdjointNullspace

/-- The four-quadrant adjoint nullspace condition on `E = [x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`:
`w` is continuous on `E`, vanishes on `∂E`, admits continuous first and second partial derivatives
on each closed half-strip, is harmonic on each open quadrant, and satisfies the normal-derivative
jump balances across `x = x₀` and `y = y₀`. -/
@[expose] def IsPyramidAdjointNull2D (x₀ y₀ h : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) ∧
  (∀ y ∈ Icc (y₀ - h) (y₀ + h), w (x₀ - h, y) = 0 ∧ w (x₀ + h, y) = 0) ∧
  (∀ x ∈ Icc (x₀ - h) (x₀ + h), w (x, y₀ - h) = 0 ∧ w (x, y₀ + h) = 0) ∧
  ∃ wxL wxR wxxL wxxR wyB wyT wyyB wyyT : ℝ × ℝ → ℝ,
    ContinuousOn wxL (Icc (x₀ - h) x₀ ×ˢ Icc (y₀ - h) (y₀ + h)) ∧
    ContinuousOn wxR (Icc x₀ (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) ∧
    ContinuousOn wxxL (Icc (x₀ - h) x₀ ×ˢ Icc (y₀ - h) (y₀ + h)) ∧
    ContinuousOn wxxR (Icc x₀ (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) ∧
    ContinuousOn wyB (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) y₀) ∧
    ContinuousOn wyT (Icc (x₀ - h) (x₀ + h) ×ˢ Icc y₀ (y₀ + h)) ∧
    ContinuousOn wyyB (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) y₀) ∧
    ContinuousOn wyyT (Icc (x₀ - h) (x₀ + h) ×ˢ Icc y₀ (y₀ + h)) ∧
    (∀ y ∈ Icc (y₀ - h) (y₀ + h), ∀ x ∈ Ioo (x₀ - h) x₀,
      HasDerivAt (fun s ↦ w (s, y)) (wxL (x, y)) x ∧
        HasDerivAt (fun s ↦ wxL (s, y)) (wxxL (x, y)) x) ∧
    (∀ y ∈ Icc (y₀ - h) (y₀ + h), ∀ x ∈ Ioo x₀ (x₀ + h),
      HasDerivAt (fun s ↦ w (s, y)) (wxR (x, y)) x ∧
        HasDerivAt (fun s ↦ wxR (s, y)) (wxxR (x, y)) x) ∧
    (∀ x ∈ Icc (x₀ - h) (x₀ + h), ∀ y ∈ Ioo (y₀ - h) y₀,
      HasDerivAt (fun t ↦ w (x, t)) (wyB (x, y)) y ∧
        HasDerivAt (fun t ↦ wyB (x, t)) (wyyB (x, y)) y) ∧
    (∀ x ∈ Icc (x₀ - h) (x₀ + h), ∀ y ∈ Ioo y₀ (y₀ + h),
      HasDerivAt (fun t ↦ w (x, t)) (wyT (x, y)) y ∧
        HasDerivAt (fun t ↦ wyT (x, t)) (wyyT (x, y)) y) ∧
    (∀ x ∈ Ioo (x₀ - h) x₀, ∀ y ∈ Ioo (y₀ - h) y₀, wxxL (x, y) + wyyB (x, y) = 0) ∧
    (∀ x ∈ Ioo (x₀ - h) x₀, ∀ y ∈ Ioo y₀ (y₀ + h), wxxL (x, y) + wyyT (x, y) = 0) ∧
    (∀ x ∈ Ioo x₀ (x₀ + h), ∀ y ∈ Ioo (y₀ - h) y₀, wxxR (x, y) + wyyB (x, y) = 0) ∧
    (∀ x ∈ Ioo x₀ (x₀ + h), ∀ y ∈ Ioo y₀ (y₀ + h), wxxR (x, y) + wyyT (x, y) = 0) ∧
    (∀ y ∈ Icc (y₀ - h) (y₀ + h),
      wxL (x₀ - h, y) - wxL (x₀, y) + wxR (x₀, y) - wxR (x₀ + h, y) = 0) ∧
    (∀ x ∈ Icc (x₀ - h) (x₀ + h),
      wyB (x, y₀ - h) - wyB (x, y₀) + wyT (x, y₀) - wyT (x, y₀ + h) = 0)

/-- Positive witness: for `h > 0`, `elemPyramid2D x₀ y₀ h` belongs to `IsPyramidAdjointNull2D`. -/
theorem isPyramidAdjointNull2D_elemPyramid2D {x₀ y₀ h : ℝ} (hh : 0 < h) :
    IsPyramidAdjointNull2D x₀ y₀ h (elemPyramid2D x₀ y₀ h) := by
  have htx : Continuous fun p : ℝ × ℝ ↦ elemTent1D x₀ h p.1 :=
    (continuous_elemTent1D x₀ h).comp continuous_fst
  have hty : Continuous fun p : ℝ × ℝ ↦ elemTent1D y₀ h p.2 :=
    (continuous_elemTent1D y₀ h).comp continuous_snd
  refine ⟨(continuous_elemPyramid2D x₀ y₀ h).continuousOn,
    fun y _ ↦ ⟨elemPyramid2D_fst_sub hh y, elemPyramid2D_fst_add hh y⟩,
    fun x _ ↦ ⟨elemPyramid2D_snd_sub hh x, elemPyramid2D_snd_add hh x⟩,
    fun p ↦ (1 / h) * elemTent1D y₀ h p.2, fun p ↦ -(1 / h) * elemTent1D y₀ h p.2,
    fun _ ↦ 0, fun _ ↦ 0,
    fun p ↦ elemTent1D x₀ h p.1 * (1 / h), fun p ↦ elemTent1D x₀ h p.1 * -(1 / h),
    fun _ ↦ 0, fun _ ↦ 0,
    (continuous_const.mul hty).continuousOn, (continuous_const.mul hty).continuousOn,
    continuousOn_const, continuousOn_const,
    (htx.mul continuous_const).continuousOn, (htx.mul continuous_const).continuousOn,
    continuousOn_const, continuousOn_const,
    fun y _ x hx ↦ ⟨(hasDerivAt_elemTent1D_left hh hx.2).mul_const (elemTent1D y₀ h y),
      hasDerivAt_const x ((1 / h) * elemTent1D y₀ h y)⟩,
    fun y _ x hx ↦ ⟨(hasDerivAt_elemTent1D_right hh hx.1).mul_const (elemTent1D y₀ h y),
      hasDerivAt_const x (-(1 / h) * elemTent1D y₀ h y)⟩,
    fun x _ y hy ↦ ⟨(hasDerivAt_elemTent1D_left hh hy.2).const_mul (elemTent1D x₀ h x),
      hasDerivAt_const y (elemTent1D x₀ h x * (1 / h))⟩,
    fun x _ y hy ↦ ⟨(hasDerivAt_elemTent1D_right hh hy.1).const_mul (elemTent1D x₀ h x),
      hasDerivAt_const y (elemTent1D x₀ h x * -(1 / h))⟩,
    fun _ _ _ _ ↦ by ring, fun _ _ _ _ ↦ by ring, fun _ _ _ _ ↦ by ring, fun _ _ _ _ ↦ by ring,
    fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩

/-- The adjoint nullspace `IsPyramidAdjointNull2D x₀ y₀ h` is closed under linear combinations. -/
theorem isPyramidAdjointNull2D_linear_comb {x₀ y₀ h : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsPyramidAdjointNull2D x₀ y₀ h u) (hv : IsPyramidAdjointNull2D x₀ y₀ h v) (a b : ℝ) :
    IsPyramidAdjointNull2D x₀ y₀ h (fun p ↦ a * u p + b * v p) := by
  obtain ⟨hu_c, hu_LR, hu_BT, uxL, uxR, uxxL, uxxR, uyB, uyT, uyyB, uyyT,
    huxL, huxR, huxxL, huxxR, huyB, huyT, huyyB, huyyT,
    hduxL, hduxR, hduyB, hduyT, hqLL, hqLT, hqRL, hqRT, hxJ, hyJ⟩ := hu
  obtain ⟨hv_c, hv_LR, hv_BT, vxL, vxR, vxxL, vxxR, vyB, vyT, vyyB, vyyT,
    hvxL, hvxR, hvxxL, hvxxR, hvyB, hvyT, hvyyB, hvyyT,
    hdvxL, hdvxR, hdvyB, hdvyT, hqLL', hqLT', hqRL', hqRT', hxJ', hyJ'⟩ := hv
  have linC {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
      ContinuousOn (fun p ↦ a * f p + b * g p) s :=
    ((continuousOn_const (c := a)).fun_mul hf).fun_add ((continuousOn_const (c := b)).fun_mul hg)
  have linD {f f' f'' g g' g'' : ℝ → ℝ} {t : ℝ}
      (hf : HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
      (hg : HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t) :
      HasDerivAt (fun r ↦ a * f r + b * g r) (a * f' t + b * g' t) t ∧
      HasDerivAt (fun r ↦ a * f' r + b * g' r) (a * f'' t + b * g'' t) t :=
    ⟨(hf.1.const_mul a).fun_add (hg.1.const_mul b), (hf.2.const_mul a).fun_add (hg.2.const_mul b)⟩
  refine ⟨linC hu_c hv_c,
    fun y hy ↦ ⟨by simp [(hu_LR y hy).1, (hv_LR y hy).1], by simp [(hu_LR y hy).2, (hv_LR y hy).2]⟩,
    fun x hx ↦ ⟨by simp [(hu_BT x hx).1, (hv_BT x hx).1], by simp [(hu_BT x hx).2, (hv_BT x hx).2]⟩,
    fun p ↦ a * uxL p + b * vxL p, fun p ↦ a * uxR p + b * vxR p,
    fun p ↦ a * uxxL p + b * vxxL p, fun p ↦ a * uxxR p + b * vxxR p,
    fun p ↦ a * uyB p + b * vyB p, fun p ↦ a * uyT p + b * vyT p,
    fun p ↦ a * uyyB p + b * vyyB p, fun p ↦ a * uyyT p + b * vyyT p,
    linC huxL hvxL, linC huxR hvxR, linC huxxL hvxxL, linC huxxR hvxxR,
    linC huyB hvyB, linC huyT hvyT, linC huyyB hvyyB, linC huyyT hvyyT,
    fun y hy x hx ↦ linD (f := fun s ↦ u (s, y)) (f' := fun s ↦ uxL (s, y))
      (f'' := fun s ↦ uxxL (s, y)) (g := fun s ↦ v (s, y)) (g' := fun s ↦ vxL (s, y))
      (g'' := fun s ↦ vxxL (s, y)) (hduxL y hy x hx) (hdvxL y hy x hx),
    fun y hy x hx ↦ linD (f := fun s ↦ u (s, y)) (f' := fun s ↦ uxR (s, y))
      (f'' := fun s ↦ uxxR (s, y)) (g := fun s ↦ v (s, y)) (g' := fun s ↦ vxR (s, y))
      (g'' := fun s ↦ vxxR (s, y)) (hduxR y hy x hx) (hdvxR y hy x hx),
    fun x hx y hy ↦ linD (f := fun t ↦ u (x, t)) (f' := fun t ↦ uyB (x, t))
      (f'' := fun t ↦ uyyB (x, t)) (g := fun t ↦ v (x, t)) (g' := fun t ↦ vyB (x, t))
      (g'' := fun t ↦ vyyB (x, t)) (hduyB x hx y hy) (hdvyB x hx y hy),
    fun x hx y hy ↦ linD (f := fun t ↦ u (x, t)) (f' := fun t ↦ uyT (x, t))
      (f'' := fun t ↦ uyyT (x, t)) (g := fun t ↦ v (x, t)) (g' := fun t ↦ vyT (x, t))
      (g'' := fun t ↦ vyyT (x, t)) (hduyT x hx y hy) (hdvyT x hx y hy),
    fun x hx y hy ↦ by linear_combination a * hqLL x hx y hy + b * hqLL' x hx y hy,
    fun x hx y hy ↦ by linear_combination a * hqLT x hx y hy + b * hqLT' x hx y hy,
    fun x hx y hy ↦ by linear_combination a * hqRL x hx y hy + b * hqRL' x hx y hy,
    fun x hx y hy ↦ by linear_combination a * hqRT x hx y hy + b * hqRT' x hx y hy,
    fun y hy ↦ by linear_combination a * hxJ y hy + b * hxJ' y hy,
    fun x hx ↦ by linear_combination a * hyJ x hx + b * hyJ' x hx⟩

/-! ### 2. Fourier Mode Projection and Four-Quadrant Parity Uniqueness -/

private lemma iint_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab

private lemma ftc_Icc {a b : ℝ} (hab : a ≤ b) (F f : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) : ∫ t in a..b, f t = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd (iint_Icc hab hf)

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with x hxne hx
  rw [uIoc_of_le hab] at hx; exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩

private lemma slice_left {a b c d y : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hy : y ∈ Icc c d) :
    ContinuousOn (fun x ↦ F (x, y)) (Icc a b) :=
  hF.comp (Continuous.prodMk_left y).continuousOn fun _ hx ↦ ⟨hx, hy⟩

private lemma slice_right {a b c d x : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hx : x ∈ Icc a b) :
    ContinuousOn (fun y ↦ F (x, y)) (Icc c d) :=
  hF.comp (Continuous.prodMk_right x).continuousOn fun _ hy ↦ ⟨hx, hy⟩

private lemma continuousOn_paramIntegral01 {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun y ↦ ∫ x in (0 : ℝ)..1, F (x, y)) (Icc 0 1) := fun y hy ↦ by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  simpa [intervalIntegral.integral_of_le (zero_le_one' ℝ)] using
    continuousWithinAt_of_dominated (bound := fun _ ↦ M)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦
        (slice_left hF hz).aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM (x, z) ⟨Ioc_subset_Icc_self hx, hz⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact slice_right hF (Ioc_subset_Icc_self hx) y hy)

private lemma hasDerivAt_paramIntegral01 {F Fy : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1)) (hFy : ContinuousOn Fy (Icc 0 1 ×ˢ Icc 0 1))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ F (x, t)) (Fy (x, y)) y)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F (x, t)) (∫ x in (0 : ℝ)..1, Fy (x, y)) y := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFy
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Ioo 0 1) (F := fun t x ↦ F (x, t)) (F' := fun t x ↦ Fy (x, t)) (bound := fun _ ↦ M)
    (Ioo_mem_nhds hy.1 hy.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
      rw [uIoc_of_le (zero_le_one' ℝ)]
      exact (slice_left hF (Ioo_subset_Icc_self ht)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (iint_Icc (zero_le_one' ℝ) (slice_left hF (Ioo_subset_Icc_self hy)))
    (by rw [uIoc_of_le (zero_le_one' ℝ)]
        exact (slice_left hFy (Ioo_subset_Icc_self hy)).aestronglyMeasurable
          measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (Filter.Eventually.of_forall fun x hx t ht ↦ by
      rw [uIoc_of_le (zero_le_one' ℝ)] at hx
      exact hM (x, t) ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (by filter_upwards [hne] with x hxne hx t ht
        rw [uIoc_of_le (zero_le_one' ℝ)] at hx
        exact hd x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩ t ht)).2

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (ω * Real.cos (ω * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  simpa [Function.comp_def, mul_comm] using HasDerivAt.comp x (Real.hasDerivAt_sin (ω * x)) h1

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * x))) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω x := by simpa using (hasDerivAt_id x).const_mul ω
  simpa [Function.comp_def, mul_comm] using HasDerivAt.comp x (Real.hasDerivAt_cos (ω * x)) h1

private lemma eq_zero_on_Icc01_of_eqOn_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hoo : EqOn f 0 (Ioo 0 1)) : EqOn f 0 (Icc 0 1) :=
  hoo.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (zero_ne_one (α := ℝ))])

private lemma eq_zero_on_Icc01_of_ae_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hae : f =ᵐ[volume.restrict (Ioc 0 1)] 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = 0 := by
  have hae' : f =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  exact eq_zero_on_Icc01_of_eqOn_Ioo hf
    (Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo (hf.mono Ioo_subset_Icc_self) continuousOn_const) hx

private lemma eq_zero_of_forall_integral_mul_sin_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hsin : ∀ k : ℕ, 0 < k → ∫ x in (0 : ℝ)..1, f x * Real.sin (k * Real.pi * x) = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = 0 := by
  have hint : IntegrableOn f (Ioc (0 : ℝ) 1) volume :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact eq_zero_on_Icc01_of_ae_zero hf
    (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hint fun k hk ↦ by
      simpa [sub_zero, div_one] using hsin k hk) hx

private lemma eq_zero_of_even_integral_cos_eq_zero {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1)) (hGe : ∀ x : ℝ, G (1 - x) = G x)
    (h0 : ∫ x in (0 : ℝ)..1, G x = 0)
    (hcos : ∀ k : ℕ, 1 ≤ k → ∫ x in (0 : ℝ)..1, G x * Real.cos (2 * Real.pi * k * x) = 0) :
    G 0 = 0 := by
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, G t
  have hH_c : ContinuousOn H (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval' (iint_Icc (zero_le_one' ℝ) hG)
        (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  have hH_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt H (G x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (iint_Icc hx.1.le (hG.mono (Icc_subset_Icc_right hx.2.le)))
      ((hG.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hG.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hH_sin : ∀ k : ℕ, 0 < k → ∫ x in (0 : ℝ)..1, H x * Real.sin (k * Real.pi * x) = 0 := by
    intro k hk; set ω : ℝ := (k : ℝ) * Real.pi
    have hω : 0 < ω := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
    have hcos_k : ∫ x in (0 : ℝ)..1, G x * Real.cos (ω * x) = 0 := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simpa [show ∀ x : ℝ, ω * x = 2 * Real.pi * (m : ℝ) * x from fun x ↦ by
          dsimp [ω]; push_cast; ring] using hcos m (by omega)
      · have hs := intervalIntegral.integral_comp_sub_left (fun x ↦ G x * Real.cos (ω * x))
          (a := 0) (b := 1) 1
        simp only [sub_zero, sub_self] at hs
        have hneg : ∫ x in (0 : ℝ)..1, G x * Real.cos (ω * x) =
            -(∫ x in (0 : ℝ)..1, G x * Real.cos (ω * x)) := by
          conv_lhs => rw [← hs]
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          have harg : ω * (1 - x) = (-(ω * x) + Real.pi) + (m : ℤ) * (2 * Real.pi) := by
            dsimp [ω]; push_cast; ring
          rw [hGe x, harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]; ring
        linarith
    have hi1 := iint_Icc (zero_le_one' ℝ) ((continuousOn_const (c := ω)).fun_mul
      (hH_c.fun_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (ω * x)).continuousOn))
    have hi2 := iint_Icc (zero_le_one' ℝ)
      (hG.fun_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x ↦ -(H x * Real.cos (ω * x))) (zero_le_one' ℝ)
      ((hH_c.fun_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.cos (ω * x)).continuousOn).neg)
      (fun x hx ↦ (((hH_d x hx).fun_mul (hasDerivAt_cos_mul ω x)).neg).congr_deriv (by ring))
      (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hcos_k,
      show H 0 = 0 from intervalIntegral.integral_same, show H 1 = 0 from h0] at hftc
    simp at hftc; exact hftc.resolve_left hω.ne'
  have hG_oo : EqOn G 0 (Ioo 0 1) := fun x hx ↦ by
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] H :=
      Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦
        (eq_zero_of_forall_integral_mul_sin_eq_zero hH_c hH_sin (Ioo_subset_Icc_self hs)).symm
    simpa [deriv_const] using ((hH_d x hx).congr_of_eventuallyEq hev).deriv.symm
  exact eq_zero_on_Icc01_of_eqOn_Ioo hG hG_oo ⟨le_rfl, zero_le_one⟩

private lemma ode_eq_zero_of_secondDeriv_eq_sq_mul {ω : ℝ} (hω : 0 < ω) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hf' : ContinuousOn f' (Icc 0 1))
    (hd1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' y) y)
    (hd2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (ω ^ 2 * f y) y)
    (h1 : f 1 = 0) (h0 : f 0 = 0 ∨ f' 0 = f' 1) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : f y = 0 := by
  have hf0 : f 0 = 0 := h0.elim id fun hper ↦ by
    have hftc := ftc_Icc (zero_le_one' ℝ) (fun s ↦ (f' s) ^ 2 - ω ^ 2 * (f s) ^ 2) (fun _ ↦ 0)
      ((hf'.fun_pow 2).fun_sub ((continuousOn_const (c := ω ^ 2)).fun_mul (hf.fun_pow 2)))
      continuousOn_const fun t ht ↦
        (((hd2 t ht).fun_pow 2).fun_sub
          (((hd1 t ht).fun_pow 2).const_mul (ω ^ 2))).congr_deriv (by ring)
    rw [intervalIntegral.integral_zero, h1, hper] at hftc
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : ω ^ 2 * (f 0) ^ 2 = 0)).resolve_left
      (pow_pos hω 2).ne')
  have hGc := (hf'.fun_pow 2).fun_add ((continuousOn_const (c := ω ^ 2)).fun_mul (hf.fun_pow 2))
  have hGi := iint_Icc (zero_le_one' ℝ) hGc
  have hftc := ftc_Icc (zero_le_one' ℝ) (fun s ↦ f s * f' s)
    (fun t ↦ (f' t) ^ 2 + ω ^ 2 * (f t) ^ 2) (hf.fun_mul hf') hGc
    fun t ht ↦ ((hd1 t ht).fun_mul (hd2 t ht)).congr_deriv (by ring)
  rw [h1, hf0, zero_mul, zero_mul, sub_self] at hftc
  have hae : (fun t ↦ (f' t) ^ 2 + ω ^ 2 * (f t) ^ 2) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hGi)).mp
      (by rwa [← intervalIntegral.integral_of_le (zero_le_one' ℝ)])
  have hz := eq_zero_on_Icc01_of_ae_zero hGc hae hy
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by nlinarith [sq_nonneg (f' y), sq_nonneg (f y)] : ω ^ 2 * (f y) ^ 2 = 0)).resolve_left
    (pow_pos hω 2).ne')

private structure HarmSquare (u ux uxx uy uyy : ℝ × ℝ → ℝ) : Prop where
  hu : ContinuousOn u (Icc 0 1 ×ˢ Icc 0 1)
  hux : ContinuousOn ux (Icc 0 1 ×ˢ Icc 0 1)
  huxx : ContinuousOn uxx (Icc 0 1 ×ˢ Icc 0 1)
  huy : ContinuousOn uy (Icc 0 1 ×ˢ Icc 0 1)
  huyy : ContinuousOn uyy (Icc 0 1 ×ˢ Icc 0 1)
  hdx : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun s ↦ u (s, y)) (ux (x, y)) x ∧ HasDerivAt (fun s ↦ ux (s, y)) (uxx (x, y)) x
  hdy : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun t ↦ u (x, t)) (uy (x, y)) y ∧ HasDerivAt (fun t ↦ uy (x, t)) (uyy (x, y)) y
  hlap : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, uxx (x, y) + uyy (x, y) = 0

private lemma HarmSquare.swap {u ux uxx uy uyy : ℝ × ℝ → ℝ}
    (H : HarmSquare u ux uxx uy uyy) :
    HarmSquare (fun p ↦ u (p.2, p.1)) (fun p ↦ uy (p.2, p.1)) (fun p ↦ uyy (p.2, p.1))
      (fun p ↦ ux (p.2, p.1)) (fun p ↦ uxx (p.2, p.1)) := by
  have sc {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1)) :
      ContinuousOn (fun p ↦ g (p.2, p.1)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hg.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩
  exact ⟨sc H.hu, sc H.huy, sc H.huyy, sc H.hux, sc H.huxx,
    fun x hx y hy ↦ H.hdy x hx y hy, fun y hy x hx ↦ H.hdx y hy x hx,
    fun y hy x hx ↦ by linarith [H.hlap x hx y hy]⟩

private lemma HarmSquare.mode_proj_eq_zero {u ux uxx uy uyy : ℝ × ℝ → ℝ}
    (H : HarmSquare u ux uxx uy uyy) (hT : ∀ x ∈ Icc (0 : ℝ) 1, u (x, 1) = 0)
    (hB : (∀ x ∈ Icc (0 : ℝ) 1, u (x, 0) = 0) ∨ (∀ x ∈ Icc (0 : ℝ) 1, uy (x, 0) = uy (x, 1)))
    {φ φ' : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω) (hφ : Continuous φ) (hφ' : Continuous φ')
    (hdφ : ∀ x : ℝ, HasDerivAt φ (φ' x) x ∧ HasDerivAt φ' (-(ω ^ 2 * φ x)) x)
    (hbdry : ∀ y ∈ Icc (0 : ℝ) 1,
      (φ 1 * ux (1, y) - φ 0 * ux (0, y)) - (φ' 1 * u (1, y) - φ' 0 * u (0, y)) = 0)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ∫ x in (0 : ℝ)..1, u (x, y) * φ x = 0 := by
  have hφ_c : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hφ.comp continuous_fst).continuousOn
  have hF1 := H.hu.fun_mul hφ_c; have hF2 := H.huy.fun_mul hφ_c; have hF3 := H.huyy.fun_mul hφ_c
  refine ode_eq_zero_of_secondDeriv_eq_sq_mul hω
    (continuousOn_paramIntegral01 hF1) (continuousOn_paramIntegral01 hF2)
    (fun t ht ↦ hasDerivAt_paramIntegral01 hF1 hF2
      (fun x hx s hs ↦ (H.hdy x (Ioo_subset_Icc_self hx) s hs).1.mul_const (φ x)) ht)
    (fun t ht ↦ by
      refine (hasDerivAt_paramIntegral01 hF2 hF3
        (fun x hx s hs ↦ (H.hdy x (Ioo_subset_Icc_self hx) s hs).2.mul_const (φ x))
        ht).congr_deriv ?_
      have hswap : ∫ x in (0 : ℝ)..1, uyy (x, t) * φ x = -∫ x in (0 : ℝ)..1, uxx (x, t) * φ x := by
        rw [← intervalIntegral.integral_neg]
        exact integral_congr_Ioo (zero_le_one' ℝ) fun x hx ↦ by
          linear_combination φ x * H.hlap x hx t ht
      have htcc := Ioo_subset_Icc_self ht
      have hi1 := iint_Icc (zero_le_one' ℝ) ((slice_left H.huxx htcc).fun_mul hφ.continuousOn)
      have hi2 := iint_Icc (zero_le_one' ℝ) ((continuousOn_const (c := ω ^ 2)).fun_mul
        ((slice_left H.hu htcc).fun_mul hφ.continuousOn))
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s ↦ φ s * ux (s, t) - φ' s * u (s, t)) (zero_le_one' ℝ)
        ((hφ.continuousOn.fun_mul (slice_left H.hux htcc)).fun_sub
          (hφ'.continuousOn.fun_mul (slice_left H.hu htcc)))
        (fun x hx ↦ (((hdφ x).1.fun_mul (H.hdx t htcc x hx).2).fun_sub
          ((hdφ x).2.fun_mul (H.hdx t htcc x hx).1)).congr_deriv (by ring)) (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hibp
      linarith [hswap, hibp, hbdry t htcc])
    ((intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at hx; rw [hT x hx, zero_mul]).trans
      intervalIntegral.integral_zero)
    (hB.imp (fun hB0 ↦ (intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at hx; rw [hB0 x hx, zero_mul]).trans
        intervalIntegral.integral_zero)
      fun hBper ↦ intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at hx; rw [hBper x hx]) hy

private lemma HarmSquare.dirichlet_x_eq_zero {u ux uxx uy uyy : ℝ × ℝ → ℝ}
    (H : HarmSquare u ux uxx uy uyy)
    (hL : ∀ y ∈ Icc (0 : ℝ) 1, u (0, y) = 0) (hR : ∀ y ∈ Icc (0 : ℝ) 1, u (1, y) = 0)
    (hT : ∀ x ∈ Icc (0 : ℝ) 1, u (x, 1) = 0)
    (hB : (∀ x ∈ Icc (0 : ℝ) 1, u (x, 0) = 0) ∨ (∀ x ∈ Icc (0 : ℝ) 1, uy (x, 0) = uy (x, 1)))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : u z = 0 := by
  refine eq_zero_of_forall_integral_mul_sin_eq_zero (slice_left H.hu hz.2) (fun k hk ↦ ?_) hz.1
  set ω : ℝ := (k : ℝ) * Real.pi
  exact H.mode_proj_eq_zero hT hB (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos)
    (by fun_prop) (by fun_prop)
    (fun x ↦ ⟨hasDerivAt_sin_mul ω x, ((hasDerivAt_cos_mul ω x).const_mul ω).congr_deriv (by ring)⟩)
    (fun y hy ↦ by simp [hL y hy, hR y hy, show Real.sin ω = 0 from Real.sin_nat_mul_pi k]) hz.2

private lemma HarmSquare.periodic_deriv_eq_zero {u ux uxx uy uyy : ℝ × ℝ → ℝ}
    (H : HarmSquare u ux uxx uy uyy)
    (hR : ∀ y ∈ Icc (0 : ℝ) 1, u (1, y) = 0) (hT : ∀ x ∈ Icc (0 : ℝ) 1, u (x, 1) = 0)
    (hu00 : u (0, 0) = 0) (hux_per : ∀ y ∈ Icc (0 : ℝ) 1, ux (0, y) = ux (1, y))
    (huy_per : ∀ x ∈ Icc (0 : ℝ) 1, uy (x, 0) = uy (x, 1))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : u z = 0 := by
  let c0 : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..1, u (x, y)
  let c0' : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..1, uy (x, y)
  have hck : ∀ k : ℕ, 1 ≤ k → ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, u (x, y) * Real.cos (2 * Real.pi * k * x) = 0 := fun k hk y hy ↦ by
    set ω : ℝ := 2 * Real.pi * k
    have hω : 0 < ω := by positivity
    have ha : ω = 0 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
    exact H.mode_proj_eq_zero hT (Or.inr huy_per) hω (by fun_prop) (by fun_prop)
      (fun x ↦ ⟨hasDerivAt_cos_mul ω x,
        (((hasDerivAt_sin_mul ω x).const_mul ω).neg).congr_deriv (by ring)⟩)
      (fun t ht ↦ by
        simp [show Real.cos ω = 1 by rw [ha, Real.cos_add_int_mul_two_pi, Real.cos_zero],
          show Real.sin ω = 0 by rw [ha, Real.sin_add_int_mul_two_pi, Real.sin_zero],
          hux_per t ht]) hy
  have hu0y : ∀ y ∈ Icc (0 : ℝ) 1, u (0, y) = 2 * c0 y := fun y hy ↦ by
    let G : ℝ → ℝ := fun x ↦ u (x, y) + u (1 - x, y) - 2 * c0 y
    have hux_c := slice_left H.hu hy
    have hu1x_c : ContinuousOn (fun x ↦ u (1 - x, y)) (Icc 0 1) :=
      H.hu.comp (by fun_prop : Continuous fun x : ℝ ↦ (1 - x, y)).continuousOn
        fun _ hx ↦ ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩
    have hrefl : ∀ φ : ℝ → ℝ, (∀ x, φ (1 - x) = φ x) →
        ∫ x in (0 : ℝ)..1, u (1 - x, y) * φ x = ∫ x in (0 : ℝ)..1, u (x, y) * φ x := fun φ hφ ↦ by
      have hs := intervalIntegral.integral_comp_sub_left (fun x ↦ u (x, y) * φ x)
        (a := 0) (b := 1) 1
      simp only [sub_zero, sub_self] at hs; rw [← hs]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hφ x]
    have hG0 : ∫ x in (0 : ℝ)..1, G x = 0 := by
      have hi_u := iint_Icc (zero_le_one' ℝ) hux_c; have hi_u1 := iint_Icc (zero_le_one' ℝ) hu1x_c
      rw [show G = fun x ↦ (u (x, y) + u (1 - x, y)) - 2 * c0 y from rfl,
        intervalIntegral.integral_sub (hi_u.add hi_u1) intervalIntegrable_const,
        intervalIntegral.integral_add hi_u hi_u1, intervalIntegral.integral_const,
        show ∫ x in (0 : ℝ)..1, u (1 - x, y) = c0 y by
          simpa [c0] using hrefl (fun _ ↦ 1) (fun _ ↦ rfl)]; simp [c0]; ring
    have hGcos : ∀ k : ℕ, 1 ≤ k →
        ∫ x in (0 : ℝ)..1, G x * Real.cos (2 * Real.pi * k * x) = 0 := fun k hk ↦ by
      set ω : ℝ := 2 * Real.pi * k
      have hω : 0 < ω := by positivity
      have ha : ω = 0 + (k : ℤ) * (2 * Real.pi) := by push_cast; ring
      have hcc : Continuous (fun x : ℝ ↦ Real.cos (ω * x)) := by fun_prop
      have hi1 := iint_Icc (zero_le_one' ℝ) (hux_c.fun_mul hcc.continuousOn)
      have hi2 := iint_Icc (zero_le_one' ℝ) (hu1x_c.fun_mul hcc.continuousOn)
      have hi3 : IntervalIntegrable (fun x ↦ 2 * c0 y * Real.cos (ω * x)) volume 0 1 :=
        (continuous_const.mul hcc).intervalIntegrable 0 1
      have hci : ∫ x in (0 : ℝ)..1, Real.cos (ω * x) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ Real.sin (ω * s) / ω)
          (fun x _ ↦ ((hasDerivAt_sin_mul ω x).div_const ω).congr_deriv
            (by field_simp [hω.ne'])) (hcc.intervalIntegrable _ _),
          mul_one, mul_zero, Real.sin_zero, ha, Real.sin_add_int_mul_two_pi, Real.sin_zero]; ring
      rw [show (fun x ↦ G x * Real.cos (ω * x)) =
          fun x ↦ (u (x, y) * Real.cos (ω * x) + u (1 - x, y) * Real.cos (ω * x)) -
            2 * c0 y * Real.cos (ω * x) from funext fun x ↦ by dsimp [G]; ring,
        intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul,
        hrefl _ (fun x ↦ by
          rw [show ω * (1 - x) = -(ω * x) + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_neg]), hck k hk y hy, hci]; ring
    have h0val := eq_zero_of_even_integral_cos_eq_zero
      ((hux_c.fun_add hu1x_c).fun_sub (continuousOn_const (c := 2 * c0 y)))
      (fun x ↦ by rw [sub_sub_cancel]; ring) hG0 hGcos
    change u (0, y) + u (1 - 0, y) - 2 * c0 y = 0 at h0val
    rw [sub_zero, hR y hy] at h0val; linarith
  have hc0_zero : ∀ y ∈ Icc (0 : ℝ) 1, c0 y = 0 := by
    have hd1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt c0 (c0' y) y := fun y hy ↦
      hasDerivAt_paramIntegral01 H.hu H.huy
        (fun x hx t ht ↦ (H.hdy x (Ioo_subset_Icc_self hx) t ht).1) hy
    have hd2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt c0' 0 y := fun y hy ↦ by
      refine (hasDerivAt_paramIntegral01 H.huy H.huyy
        (fun x hx t ht ↦ (H.hdy x (Ioo_subset_Icc_self hx) t ht).2) hy).congr_deriv ?_
      have hswap : ∫ x in (0 : ℝ)..1, uyy (x, y) = -∫ x in (0 : ℝ)..1, uxx (x, y) := by
        rw [← intervalIntegral.integral_neg]
        exact integral_congr_Ioo (zero_le_one' ℝ) fun x hx ↦ by linarith [H.hlap x hx y hy]
      have hycc := Ioo_subset_Icc_self hy
      have hftc := ftc_Icc (zero_le_one' ℝ) (fun s ↦ ux (s, y)) (fun s ↦ uxx (s, y))
        (slice_left H.hux hycc) (slice_left H.huxx hycc) fun x hx ↦ (H.hdx y hycc x hx).2
      linarith [hswap, hftc, hux_per y hycc]
    have hc0'_const : ∀ y ∈ Icc (0 : ℝ) 1, c0' y = c0' 0 := fun y hy ↦ by
      have hftc := ftc_Icc hy.1 c0' (fun _ ↦ 0)
        ((continuousOn_paramIntegral01 H.huy).mono (Icc_subset_Icc_right hy.2))
        continuousOn_const fun t ht ↦ hd2 t ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      rw [intervalIntegral.integral_zero] at hftc; linarith
    have hc0_aff : ∀ y ∈ Icc (0 : ℝ) 1, c0 y = c0 0 + c0' 0 * y := fun y hy ↦ by
      have hftc := ftc_Icc hy.1 c0 (fun _ ↦ c0' 0)
        ((continuousOn_paramIntegral01 H.hu).mono (Icc_subset_Icc_right hy.2))
        continuousOn_const fun t ht ↦ (hd1 t ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩).congr_deriv
          (hc0'_const t ⟨ht.1.le, ht.2.le.trans hy.2⟩)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc; linarith
    have hc0_0 : c0 0 = 0 := by linarith [hu0y 0 ⟨le_rfl, zero_le_one⟩, hu00]
    have hc0_1 : c0 1 = 0 := (intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at hx; exact hT x hx).trans intervalIntegral.integral_zero
    have hc0'_0 : c0' 0 = 0 := by linarith [hc0_aff 1 ⟨zero_le_one, le_rfl⟩]
    intro y hy; rw [hc0_aff y hy, hc0_0, hc0'_0]; ring
  exact H.dirichlet_x_eq_zero (fun y hy ↦ by rw [hu0y y hy, hc0_zero y hy, mul_zero])
    hR hT (Or.inr huy_per) hz

private def quadComb (sx sy : ℝ) (fPP fNP fPN fNN : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (fPP p + sx * fNP (-p.1, p.2)) + sy * (fPN (p.1, -p.2) + sx * fNN (-p.1, -p.2))

private lemma continuousOn_quadComb (sx sy : ℝ) {fPP fNP fPN fNN : ℝ × ℝ → ℝ}
    (h1 : ContinuousOn fPP (Icc 0 1 ×ˢ Icc 0 1)) (h2 : ContinuousOn fNP (Icc (-1) 0 ×ˢ Icc 0 1))
    (h3 : ContinuousOn fPN (Icc 0 1 ×ˢ Icc (-1) 0))
    (h4 : ContinuousOn fNN (Icc (-1) 0 ×ˢ Icc (-1) 0)) :
    ContinuousOn (quadComb sx sy fPP fNP fPN fNN) (Icc 0 1 ×ˢ Icc 0 1) := by
  unfold quadComb
  have hNP := h2.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (-p.1, p.2)).continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    fun _ hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have hPN := h3.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1, -p.2)).continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    fun _ hp ↦ ⟨hp.1, ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  have hNN := h4.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (-p.1, -p.2)).continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    fun _ hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
  exact (h1.fun_add ((continuousOn_const (c := sx)).fun_mul hNP)).fun_add
    ((continuousOn_const (c := sy)).fun_mul (hPN.fun_add
      ((continuousOn_const (c := sx)).fun_mul hNN)))

private lemma unit_isPyramidAdjointNull2D_eq_zero {d : ℝ × ℝ → ℝ}
    (hd : IsPyramidAdjointNull2D 0 0 1 d) (hd00 : d (0, 0) = 0)
    {z : ℝ × ℝ} (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : d z = 0 := by
  obtain ⟨hd_c, hLR, hBT, dxL, dxR, dxxL, dxxR, dyB, dyT, dyyB, dyyT,
    hdxL, hdxR, hdxxL, hdxxR, hdyB, hdyT, hdyyB, hdyyT,
    hddxL, hddxR, hddyB, hddyT, hqLL, hqLT, hqRL, hqRT, hxJ, hyJ⟩ := hd
  simp only [zero_sub, zero_add] at *
  have hc_lr (sx sy : ℝ) {fL fR : ℝ × ℝ → ℝ}
      (hfL : ContinuousOn fL (Icc (-1) 0 ×ˢ Icc (-1) 1))
      (hfR : ContinuousOn fR (Icc 0 1 ×ˢ Icc (-1) 1)) :
      ContinuousOn (quadComb sx sy fR fL fR fL) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_quadComb sx sy
      (hfR.mono (prod_mono_right (Icc_subset_Icc_left (by norm_num))))
      (hfL.mono (prod_mono_right (Icc_subset_Icc_left (by norm_num))))
      (hfR.mono (prod_mono_right (Icc_subset_Icc_right (zero_le_one' ℝ))))
      (hfL.mono (prod_mono_right (Icc_subset_Icc_right (zero_le_one' ℝ))))
  have hc_bt (sx sy : ℝ) {fB fT : ℝ × ℝ → ℝ}
      (hfB : ContinuousOn fB (Icc (-1) 1 ×ˢ Icc (-1) 0))
      (hfT : ContinuousOn fT (Icc (-1) 1 ×ˢ Icc 0 1)) :
      ContinuousOn (quadComb sx sy fT fT fB fB) (Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_quadComb sx sy
      (hfT.mono (prod_mono_left (Icc_subset_Icc_left (by norm_num))))
      (hfT.mono (prod_mono_left (Icc_subset_Icc_right (zero_le_one' ℝ))))
      (hfB.mono (prod_mono_left (Icc_subset_Icc_left (by norm_num))))
      (hfB.mono (prod_mono_left (Icc_subset_Icc_right (zero_le_one' ℝ))))
  have hHs (sx sy : ℝ) :
      HarmSquare (quadComb sx sy d d d d) (quadComb (-sx) sy dxR dxL dxR dxL)
        (quadComb sx sy dxxR dxxL dxxR dxxL) (quadComb sx (-sy) dyT dyT dyB dyB)
        (quadComb sx sy dyyT dyyT dyyB dyyB) :=
    { hu := hc_lr sx sy (hd_c.mono (prod_mono_left (Icc_subset_Icc_right (zero_le_one' ℝ))))
        (hd_c.mono (prod_mono_left (Icc_subset_Icc_left (by norm_num))))
      hux := hc_lr (-sx) sy hdxL hdxR
      huxx := hc_lr sx sy hdxxL hdxxR
      huy := hc_bt sx (-sy) hdyB hdyT
      huyy := hc_bt sx sy hdyyB hdyyT
      hdx := fun y hy x hx ↦ by
        have hxn : -x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hy1 : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
        have hyn1 : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have negComp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (-x)) :
            HasDerivAt (fun s ↦ g (-s)) (-g') x := by
          have hc : HasDerivAt (g ∘ Neg.neg) (g' * -1) x := hg.comp x (hasDerivAt_id x).neg
          simpa [Function.comp_def] using hc.congr_deriv (show g' * -1 = -g' by ring)
        refine ⟨(((hddxR y hy1 x hx).1.fun_add
            ((negComp (hddxL y hy1 (-x) hxn).1).const_mul sx)).fun_add
          (((hddxR (-y) hyn1 x hx).1.fun_add
            ((negComp (hddxL (-y) hyn1 (-x) hxn).1).const_mul sx)).const_mul sy)).congr_deriv
          (by dsimp [quadComb]; ring),
          (((hddxR y hy1 x hx).2.fun_add
            ((negComp (hddxL y hy1 (-x) hxn).2).const_mul (-sx))).fun_add
          (((hddxR (-y) hyn1 x hx).2.fun_add
            ((negComp (hddxL (-y) hyn1 (-x) hxn).2).const_mul (-sx))).const_mul sy)).congr_deriv
          (by dsimp [quadComb]; ring)⟩
      hdy := fun x hx y hy ↦ by
        have hyn : -y ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
        have hxn1 : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have negComp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' (-y)) :
            HasDerivAt (fun t ↦ g (-t)) (-g') y := by
          have hc : HasDerivAt (g ∘ Neg.neg) (g' * -1) y := hg.comp y (hasDerivAt_id y).neg
          simpa [Function.comp_def] using hc.congr_deriv (show g' * -1 = -g' by ring)
        refine ⟨(((hddyT x hx1 y hy).1.fun_add ((hddyT (-x) hxn1 y hy).1.const_mul sx)).fun_add
          (((negComp (hddyB x hx1 (-y) hyn).1).fun_add
            ((negComp (hddyB (-x) hxn1 (-y) hyn).1).const_mul sx)).const_mul sy)).congr_deriv
          (by dsimp [quadComb]; ring),
          (((hddyT x hx1 y hy).2.fun_add ((hddyT (-x) hxn1 y hy).2.const_mul sx)).fun_add
          (((negComp (hddyB x hx1 (-y) hyn).2).fun_add
            ((negComp (hddyB (-x) hxn1 (-y) hyn).2).const_mul sx)).const_mul (-sy))).congr_deriv
          (by dsimp [quadComb]; ring)⟩
      hlap := fun x hx y hy ↦ by
        have hxn : -x ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hyn : -y ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        dsimp [quadComb]; linear_combination hqRT x hx y hy + sx * hqLT (-x) hxn y hy +
          sy * hqRL x hx (-y) hyn + (sy * sx) * hqLL (-x) hxn (-y) hyn }
  have hR_q (sx sy : ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      quadComb sx sy d d d d (1, y) = 0 := by
    have hy1 : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    have hyn1 : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    dsimp [quadComb]; rw [(hLR y hy1).2, (hLR y hy1).1, (hLR (-y) hyn1).2, (hLR (-y) hyn1).1]; ring
  have hT_q (sx sy : ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      quadComb sx sy d d d d (x, 1) = 0 := by
    have hx1 : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hxn1 : -x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp [quadComb]; rw [(hBT x hx1).2, (hBT (-x) hxn1).2, (hBT x hx1).1, (hBT (-x) hxn1).1]; ring
  have hxper (sy : ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      quadComb (-1) sy dxR dxL dxR dxL (0, y) = quadComb (-1) sy dxR dxL dxR dxL (1, y) := by
    dsimp [quadComb]; simp only [neg_zero]
    linear_combination
      hxJ y ⟨by linarith [hy.1], hy.2⟩ + sy * hxJ (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hyper (sx : ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      quadComb sx (-1) dyT dyT dyB dyB (x, 0) = quadComb sx (-1) dyT dyT dyB dyB (x, 1) := by
    dsimp [quadComb]; simp only [neg_zero]
    linear_combination
      hyJ x ⟨by linarith [hx.1], hx.2⟩ + sx * hyJ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let q : ℝ × ℝ := (|z.1|, |z.2|)
  have hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨abs_nonneg _, abs_le.mpr hz.1⟩, ⟨abs_nonneg _, abs_le.mpr hz.2⟩⟩
  have h_mm := (hHs (-1) (-1)).dirichlet_x_eq_zero
    (fun _ _ ↦ by dsimp [quadComb]; simp) (hR_q (-1) (-1)) (hT_q (-1) (-1))
    (Or.inl fun _ _ ↦ by dsimp [quadComb]; simp) hq
  have h_mp := (hHs (-1) 1).dirichlet_x_eq_zero
    (fun _ _ ↦ by dsimp [quadComb]; simp) (hR_q (-1) 1) (hT_q (-1) 1) (Or.inr (hyper (-1))) hq
  have h_pm : quadComb 1 (-1) d d d d q = 0 :=
    (hHs 1 (-1)).swap.dirichlet_x_eq_zero (z := (q.2, q.1))
      (fun _ _ ↦ by dsimp [quadComb]; simp) (hT_q 1 (-1)) (hR_q 1 (-1))
      (Or.inr fun y hy ↦ by simpa using hxper (-1) y hy) ⟨hq.2, hq.1⟩
  have h_pp := (hHs 1 1).periodic_deriv_eq_zero
    (hR_q 1 1) (hT_q 1 1) (by dsimp [quadComb]; simp [hd00]) (hxper 1) (hyper 1) hq
  dsimp only [quadComb, q] at h_mm h_mp h_pm h_pp
  rcases le_or_gt 0 z.1 with hzx | hzx <;> rcases le_or_gt 0 z.2 with hzy | hzy <;>
    simp only [abs_of_nonneg, abs_of_neg, neg_neg, *] at h_mm h_mp h_pm h_pp <;>
    rw [← Prod.eta z] <;> linarith

private lemma hasDerivAt_affine_pair {g g' g'' : ℝ → ℝ} {c h s : ℝ}
    (h1 : HasDerivAt g (g' (c + h * s)) (c + h * s))
    (h2 : HasDerivAt g' (g'' (c + h * s)) (c + h * s)) :
    HasDerivAt (fun r ↦ g (c + h * r)) (h * g' (c + h * s)) s ∧
    HasDerivAt (fun r ↦ h * g' (c + h * r)) (h ^ 2 * g'' (c + h * s)) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ c + h * r) h s :=
    ((hasDerivAt_const s c).fun_add ((hasDerivAt_id s).const_mul h)).congr_deriv (by ring)
  have hd1 : HasDerivAt (g ∘ fun r ↦ c + h * r) (g' (c + h * s) * h) s := h1.comp s hlin
  have hd2 : HasDerivAt (fun r ↦ h * (g' ∘ fun r ↦ c + h * r) r) (h ^ 2 * g'' (c + h * s)) s :=
    ((h2.comp s hlin).const_mul h).congr_deriv (by ring)
  exact ⟨by simpa [Function.comp_def, mul_comm] using hd1, by simpa [Function.comp_def] using hd2⟩

private lemma isPyramidAdjointNull2D_rescale_unit {x₀ y₀ h : ℝ} (hh : 0 < h) {u : ℝ × ℝ → ℝ}
    (hu : IsPyramidAdjointNull2D x₀ y₀ h u) :
    IsPyramidAdjointNull2D 0 0 1 (fun p ↦ u (x₀ + h * p.1, y₀ + h * p.2)) := by
  obtain ⟨hu_c, hLR, hBT, uxL, uxR, uxxL, uxxR, uyB, uyT, uyyB, uyyT,
    huxL, huxR, huxxL, huxxR, huyB, huyT, huyyB, huyyT,
    hduxL, hduxR, hduyB, hduyT, hqLL, hqLT, hqRL, hqRT, hxJ, hyJ⟩ := hu
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x₀ + h * p.1, y₀ + h * p.2)
  have hΦ : Continuous Φ := by fun_prop
  have mapX : MapsTo (fun s : ℝ ↦ x₀ + h * s) (Icc (-1) 1) (Icc (x₀ - h) (x₀ + h)) :=
    fun _ hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have mapY : MapsTo (fun t : ℝ ↦ y₀ + h * t) (Icc (-1) 1) (Icc (y₀ - h) (y₀ + h)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have sc {s t : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ) (hf : ContinuousOn f t) (hm : MapsTo Φ s t) :
      ContinuousOn (fun p ↦ c * f (Φ p)) s :=
    (continuousOn_const (c := c)).fun_mul (hf.comp hΦ.continuousOn hm)
  simp only [IsPyramidAdjointNull2D, zero_sub, zero_add]
  refine ⟨hu_c.comp hΦ.continuousOn fun _ hp ↦ ⟨mapX hp.1, mapY hp.2⟩,
    fun y hy ↦ by rw [show x₀ + h * (-1) = x₀ - h by ring, mul_one]; exact hLR _ (mapY hy),
    fun x hx ↦ by rw [show y₀ + h * (-1) = y₀ - h by ring, mul_one]; exact hBT _ (mapX hx),
    fun p ↦ h * uxL (Φ p), fun p ↦ h * uxR (Φ p), fun p ↦ h ^ 2 * uxxL (Φ p),
    fun p ↦ h ^ 2 * uxxR (Φ p), fun p ↦ h * uyB (Φ p), fun p ↦ h * uyT (Φ p),
    fun p ↦ h ^ 2 * uyyB (Φ p), fun p ↦ h ^ 2 * uyyT (Φ p),
    sc h huxL fun _ hp ↦ ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, mapY hp.2⟩,
    sc h huxR fun _ hp ↦ ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, mapY hp.2⟩,
    sc (h ^ 2) huxxL fun _ hp ↦ ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, mapY hp.2⟩,
    sc (h ^ 2) huxxR fun _ hp ↦ ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, mapY hp.2⟩,
    sc h huyB fun _ hp ↦ ⟨mapX hp.1, ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩,
    sc h huyT fun _ hp ↦ ⟨mapX hp.1, ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩,
    sc (h ^ 2) huyyB fun _ hp ↦ ⟨mapX hp.1, ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩,
    sc (h ^ 2) huyyT fun _ hp ↦ ⟨mapX hp.1, ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩,
    fun y hy x hx ↦
      have hd := hduxL _ (mapY hy) (x₀ + h * x) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      hasDerivAt_affine_pair (g := fun s ↦ u (s, y₀ + h * y)) (g' := fun s ↦ uxL (s, y₀ + h * y))
        (g'' := fun s ↦ uxxL (s, y₀ + h * y)) hd.1 hd.2,
    fun y hy x hx ↦
      have hd := hduxR _ (mapY hy) (x₀ + h * x) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      hasDerivAt_affine_pair (g := fun s ↦ u (s, y₀ + h * y)) (g' := fun s ↦ uxR (s, y₀ + h * y))
        (g'' := fun s ↦ uxxR (s, y₀ + h * y)) hd.1 hd.2,
    fun x hx y hy ↦
      have hd := hduyB _ (mapX hx) (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      hasDerivAt_affine_pair (g := fun t ↦ u (x₀ + h * x, t)) (g' := fun t ↦ uyB (x₀ + h * x, t))
        (g'' := fun t ↦ uyyB (x₀ + h * x, t)) hd.1 hd.2,
    fun x hx y hy ↦
      have hd := hduyT _ (mapX hx) (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      hasDerivAt_affine_pair (g := fun t ↦ u (x₀ + h * x, t)) (g' := fun t ↦ uyT (x₀ + h * x, t))
        (g'' := fun t ↦ uyyT (x₀ + h * x, t)) hd.1 hd.2,
    fun x hx y hy ↦ by linear_combination h ^ 2 * hqLL (x₀ + h * x) ⟨by nlinarith [hx.1],
      by nlinarith [hx.2]⟩ (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
    fun x hx y hy ↦ by linear_combination h ^ 2 * hqLT (x₀ + h * x) ⟨by nlinarith [hx.1],
      by nlinarith [hx.2]⟩ (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
    fun x hx y hy ↦ by linear_combination h ^ 2 * hqRL (x₀ + h * x) ⟨by nlinarith [hx.1],
      by nlinarith [hx.2]⟩ (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
    fun x hx y hy ↦ by linear_combination h ^ 2 * hqRT (x₀ + h * x) ⟨by nlinarith [hx.1],
      by nlinarith [hx.2]⟩ (y₀ + h * y) ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
    fun y hy ↦ by dsimp [Φ]; rw [show x₀ + h * (-1) = x₀ - h by ring, mul_zero, add_zero, mul_one]
                  linear_combination h * hxJ _ (mapY hy),
    fun x hx ↦ by dsimp [Φ]; rw [show y₀ + h * (-1) = y₀ - h by ring, mul_zero, add_zero, mul_one]
                  linear_combination h * hyJ _ (mapX hx)⟩

/-! ### 3. Adjoint Nullspace Uniqueness and General Adjoint Orthogonality -/

/-- **One-Dimensional Adjoint Nullspace Uniqueness**: for `h > 0`, every function `w` in
`IsPyramidAdjointNull2D x₀ y₀ h` is a scalar multiple of `elemPyramid2D x₀ y₀ h` on `E`. -/
theorem eq_smul_elemPyramid2D_of_isPyramidAdjointNull2D {x₀ y₀ h : ℝ} (hh : 0 < h)
    {w : ℝ × ℝ → ℝ} (hw : IsPyramidAdjointNull2D x₀ y₀ h w)
    {q : ℝ × ℝ} (hq : q ∈ Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) :
    w q = w (x₀, y₀) * elemPyramid2D x₀ y₀ h q := by
  have hd := isPyramidAdjointNull2D_rescale_unit hh
    (isPyramidAdjointNull2D_linear_comb hw (isPyramidAdjointNull2D_elemPyramid2D hh) 1
      (-w (x₀, y₀)))
  let ξ : ℝ × ℝ := ((q.1 - x₀) / h, (q.2 - y₀) / h)
  have h0 := unit_isPyramidAdjointNull2D_eq_zero hd (by simp)
    (z := ξ) ⟨⟨(le_div_iff₀ hh).mpr (by linarith [hq.1.1]),
      (div_le_iff₀ hh).mpr (by linarith [hq.1.2])⟩,
      ⟨(le_div_iff₀ hh).mpr (by linarith [hq.2.1]), (div_le_iff₀ hh).mpr (by linarith [hq.2.2])⟩⟩
  have hpt : (x₀ + h * ξ.1, y₀ + h * ξ.2) = q := by
    ext <;> dsimp [ξ] <;> field_simp [hh.ne'] <;> ring
  rw [hpt] at h0; linarith

/-- **Normalized Adjoint Nullspace Uniqueness**: if `w` belongs to `IsPyramidAdjointNull2D x₀ y₀ h`
with `h > 0` and `w (x₀, y₀) = 1`, then `w = elemPyramid2D x₀ y₀ h` throughout `E`. -/
theorem eq_elemPyramid2D_of_isPyramidAdjointNull2D {x₀ y₀ h : ℝ} (hh : 0 < h)
    {w : ℝ × ℝ → ℝ} (hw : IsPyramidAdjointNull2D x₀ y₀ h w) (h0 : w (x₀, y₀) = 1)
    {q : ℝ × ℝ} (hq : q ∈ Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) :
    w q = elemPyramid2D x₀ y₀ h q := by
  rw [eq_smul_elemPyramid2D_of_isPyramidAdjointNull2D hh hw hq, h0, one_mul]

/-- **General Adjoint Orthogonality**: any `w` in `IsPyramidAdjointNull2D x₀ y₀ h` is orthogonal on
`E` to `Δv` for every `C²` function `v` satisfying `HasNonlocalMidpointBC2D`. -/
theorem integral_mul_laplacian_eq_zero_of_isPyramidAdjointNull2D {x₀ y₀ h : ℝ} (hh : 0 < h)
    {w v : ℝ × ℝ → ℝ} (hw : IsPyramidAdjointNull2D x₀ y₀ h w)
    (hv : ContDiffOn ℝ 2 v (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)))
    (hbc : HasNonlocalMidpointBC2D x₀ y₀ h v) :
    ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
        w (x, y) * (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) = 0 := by
  have hrew : ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
      w (x, y) * (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) =
      w (x₀, y₀) * ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
        elemPyramid2D x₀ y₀ h (x, y) *
          (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy
      rw [eq_smul_elemPyramid2D_of_isPyramidAdjointNull2D hh hw ⟨hx, hy⟩, mul_assoc]
  rw [hrew, integral_elemPyramid2D_mul_laplacian_eq_zero hh hv hbc, mul_zero]

end AdjointNullspace

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Non-vanishing Green identity witness: for `v(x, y) = x^2 + y^2`, pairing `pyramidWeight2D`
against `Δv = 4` yields `4 ≠ 0`. -/
theorem integral_pyramidWeight2D_mul_laplacian_sq_add_sq :
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      pyramidWeight2D (x, y) *
        (deriv (deriv fun s ↦ s ^ 2 + y ^ 2) x + deriv (deriv fun t ↦ x ^ 2 + t ^ 2) y) = 4 := by
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have h := integral_elemPyramid2D_mul_laplacian (x₀ := 0) (y₀ := 0) (h := 1) zero_lt_one
    hv.contDiffOn
  simp only [zero_sub, zero_add, elemPyramid2D_zero_zero_one, elemTent1D_zero_one, div_one,
    one_mul] at h
  have h2 : ∫ t in (-1 : ℝ)..1, tentWeight1D t * 2 = 2 := by
    rw [intervalIntegral.integral_mul_const, integral_tentWeight1D, one_mul]
  rw [h, intervalIntegral.integral_congr fun y _ ↦ (by ring :
      tentWeight1D y * (1 ^ 2 + y ^ 2 + ((-1) ^ 2 + y ^ 2) - 2 * (0 ^ 2 + y ^ 2)) =
        tentWeight1D y * 2),
    intervalIntegral.integral_congr fun x _ ↦ (by ring :
      tentWeight1D x * (x ^ 2 + 1 ^ 2 + (x ^ 2 + (-1) ^ 2) - 2 * (x ^ 2 + 0 ^ 2)) =
        tentWeight1D x * 2), h2]; norm_num

/-- Negative witness for `HasNonlocalMidpointBC2D`: `v(x, y) = x^2 + y^2` violates the nonlocal
midpoint boundary condition at `(1, 0)`. -/
theorem not_hasNonlocalMidpointBC2D_sq_add_sq :
    ¬ HasNonlocalMidpointBC2D 0 0 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by
  intro h; have h0 := (h.1 0 ⟨by norm_num, by norm_num⟩).2; norm_num at h0

/-- Positive witness for `HasNonlocalMidpointBC2D`: `v(x, y) = cos(π (x + 1/2))` satisfies the
homogeneous midpoint boundary conditions on `[-1, 1]²`. -/
theorem hasNonlocalMidpointBC2D_cos_pi_add_half :
    HasNonlocalMidpointBC2D 0 0 1 (fun p : ℝ × ℝ ↦ Real.cos (Real.pi * (p.1 + 1 / 2))) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have hm1 : Real.cos (Real.pi * (0 - 1 + 1 / 2)) = 0 := by
    rw [show Real.pi * (0 - 1 + 1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have h0 : Real.cos (Real.pi * (0 + 1 / 2)) = 0 := by
    rw [show Real.pi * (0 + 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h1 : Real.cos (Real.pi * (0 + 1 + 1 / 2)) = 0 := by
    rw [show Real.pi * (0 + 1 + 1 / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  exact ⟨by dsimp only; rw [hm1, h0], by dsimp only; rw [h1, h0]⟩

/-- Positive adjoint-orthogonality witness: `v(x, y) = cos(π (x + 1/2))` is orthogonal in `Δv` to
`pyramidWeight2D` on `[-1, 1]²`. -/
theorem integral_pyramidWeight2D_mul_laplacian_cos_pi_add_half :
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      pyramidWeight2D (x, y) *
        (deriv (deriv fun s ↦ Real.cos (Real.pi * (s + 1 / 2))) x +
          deriv (deriv fun _ : ℝ ↦ Real.cos (Real.pi * (x + 1 / 2))) y) = 0 := by
  have hv : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos (Real.pi * (p.1 + 1 / 2))) := by fun_prop
  simpa using integral_elemPyramid2D_mul_laplacian_eq_zero (x₀ := 0) (y₀ := 0) (h := 1)
    zero_lt_one hv.contDiffOn hasNonlocalMidpointBC2D_cos_pi_add_half

/-- Active 2D Poincaré witness: the zero-mean non-constant mode `v(x, y) = cos(π (x + 1/2))`
satisfies the pyramid-weighted Poincaré inequality on `[-1, 1]²`. -/
theorem integral_pyramidWeight2D_cos_pi_add_half_sq_le :
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      pyramidWeight2D (x, y) * (Real.cos (Real.pi * (x + 1 / 2))) ^ 2 ≤
    (1 / 2) * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
      pyramidWeight2D (x, y) *
        ((deriv (fun s ↦ Real.cos (Real.pi * (s + 1 / 2))) x) ^ 2 +
          (deriv (fun _ : ℝ ↦ Real.cos (Real.pi * (x + 1 / 2))) y) ^ 2) := by
  have hv : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos (Real.pi * (p.1 + 1 / 2))) := by fun_prop
  refine integral_pyramidWeight2D_sq_le_grad_sq hv.contDiffOn ?_
  have hinner (x : ℝ) : ∫ y in (-1 : ℝ)..1,
      pyramidWeight2D (x, y) * Real.cos (Real.pi * (x + 1 / 2)) =
      tentWeight1D x * Real.cos (Real.pi * (x + 1 / 2)) := by
    rw [show (fun y ↦ pyramidWeight2D (x, y) * Real.cos (Real.pi * (x + 1 / 2))) =
        fun y ↦ (tentWeight1D x * Real.cos (Real.pi * (x + 1 / 2))) * tentWeight1D y from
          funext fun y ↦ by rw [pyramidWeight2D_def]; ring,
      intervalIntegral.integral_const_mul, integral_tentWeight1D, mul_one]
  simp_rw [hinner]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun x ↦ tentWeight1D x * Real.cos (Real.pi * (x + 1 / 2))) (a := -1) (b := 1)
  rw [neg_neg] at hneg
  have heq : ∫ x in (-1 : ℝ)..1, tentWeight1D x * Real.cos (Real.pi * (x + 1 / 2)) =
      -(∫ x in (-1 : ℝ)..1, tentWeight1D x * Real.cos (Real.pi * (x + 1 / 2))) := by
    conv_lhs => rw [← hneg]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have ha1 : Real.pi * (-x + 1 / 2) = Real.pi / 2 - Real.pi * x := by ring
    have ha2 : Real.pi * (x + 1 / 2) = Real.pi * x + Real.pi / 2 := by ring
    rw [tentWeight1D_neg, ha1, ha2, Real.cos_pi_div_two_sub, Real.cos_add_pi_div_two]; ring
  linarith

/-- Negative witness for `IsPyramidAdjointNull2D`: the biquadratic bubble
`w(x, y) = (1 - x^2)(1 - y^2)` does not lie in the four-quadrant adjoint nullspace. -/
theorem not_isPyramidAdjointNull2D_biquadratic :
    ¬ IsPyramidAdjointNull2D 0 0 1 (fun p : ℝ × ℝ ↦ (1 - p.1 ^ 2) * (1 - p.2 ^ 2)) := by
  intro hw
  have hval := eq_smul_elemPyramid2D_of_isPyramidAdjointNull2D (x₀ := 0) (y₀ := 0) (h := 1)
    zero_lt_one hw (q := (1 / 2, 0)) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  simp [elemPyramid2D_zero_zero_one, pyramidWeight2D_def, tentWeight1D_def] at hval
  norm_num at hval

end Witnesses

end FiniteElement
