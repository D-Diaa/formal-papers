module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bilinear Pyramid Weights, Green Identities, Midpoint Energy, and Weighted Poincaré Inequalities

This module develops the 1D tent weight and 2D bilinear pyramid weight on reference and rescaled
square elements $[x_0 - h, x_0 + h] \times [y_0 - h, y_0 + h]$, proving normalization, 1D and 2D
Green integration-by-parts identities, nonlocal midpoint-BC energy identities, and explicit
constant-$1/2$ tent- and pyramid-weighted Poincaré inequalities.

## Main declarations

* `FiniteElement.tentWeight1D`, `FiniteElement.elemTent1D`, `FiniteElement.pyramidWeight2D`,
  `FiniteElement.elemPyramid2D`, `FiniteElement.integral_tentWeight1D`,
  `FiniteElement.integral_elemTent1D`, `FiniteElement.integral_pyramidWeight2D`,
  `FiniteElement.integral_elemPyramid2D`.
* `FiniteElement.integral_tentWeight1D_mul_secondDeriv`,
  `FiniteElement.integral_elemTent1D_mul_secondDeriv`,
  `FiniteElement.integral_tentWeight1D_neg_mul_secondDeriv_eq_sq`,
  `FiniteElement.integral_tentWeight1D_sq_le_deriv_sq`.
* `FiniteElement.HasNonlocalMidpointBC2D`, `FiniteElement.integral_elemPyramid2D_mul_laplacian`,
  `FiniteElement.integral_elemPyramid2D_mul_laplacian_eq_zero`.
* `FiniteElement.integral_pyramidWeight2D_neg_mul_laplacian_eq_grad_sq`,
  `FiniteElement.integral_pyramidWeight2D_sq_le_grad_sq`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open scoped Topology Interval

/-! ### 1. 1D Tent Weight and 2D Bilinear Pyramid Weight -/

section Weights

/-- The canonical 1D reference tent weight `w(t) = 1 - |t|` on `[-1, 1]`. -/
@[expose] def tentWeight1D (t : ℝ) : ℝ := 1 - |t|

lemma tentWeight1D_def (t : ℝ) : tentWeight1D t = 1 - |t| := rfl

@[simp, grind =] lemma tentWeight1D_zero : tentWeight1D 0 = 1 := by simp [tentWeight1D_def]

@[simp, grind =] lemma tentWeight1D_one : tentWeight1D 1 = 0 := by simp [tentWeight1D_def]

@[grind =] lemma tentWeight1D_neg_one : tentWeight1D (-1) = 0 := by simp [tentWeight1D_def]

@[simp, grind =] lemma tentWeight1D_neg (t : ℝ) : tentWeight1D (-t) = tentWeight1D t := by
  simp [tentWeight1D_def]

lemma tentWeight1D_of_nonneg {t : ℝ} (ht : 0 ≤ t) : tentWeight1D t = 1 - t := by
  rw [tentWeight1D_def, abs_of_nonneg ht]

lemma tentWeight1D_of_nonpos {t : ℝ} (ht : t ≤ 0) : tentWeight1D t = 1 + t := by
  rw [tentWeight1D_def, abs_of_nonpos ht]; ring

lemma continuous_tentWeight1D : Continuous tentWeight1D := by unfold tentWeight1D; fun_prop

/-- Nonnegativity of `tentWeight1D` on `[-1, 1]`. -/
lemma tentWeight1D_nonneg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ tentWeight1D t := by
  rw [tentWeight1D_def]; linarith [abs_le.mpr ht]

/-- Strict positivity of `tentWeight1D` on `(-1, 1)`. -/
lemma tentWeight1D_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < tentWeight1D t := by
  rw [tentWeight1D_def]; linarith [abs_lt.mpr ht]

lemma hasDerivAt_tentWeight1D_neg {t : ℝ} (ht : t < 0) : HasDerivAt tentWeight1D 1 t :=
  (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).congr_deriv
    (by ring)).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds ht] with s hs; exact tentWeight1D_of_nonpos hs.le

lemma hasDerivAt_tentWeight1D_pos {t : ℝ} (ht : 0 < t) : HasDerivAt tentWeight1D (-1) t :=
  (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv
    (by ring)).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact tentWeight1D_of_nonneg hs.le

/-- Rescaled 1D tent weight `w_{x₀, h}(x) = 1 - |x - x₀| / h` centered at `x₀` of half-width `h`. -/
@[expose] noncomputable def elemTent1D (x₀ h x : ℝ) : ℝ := 1 - |x - x₀| / h

lemma elemTent1D_def (x₀ h x : ℝ) : elemTent1D x₀ h x = 1 - |x - x₀| / h := rfl

lemma elemTent1D_eq_tentWeight1D {x₀ h : ℝ} (hh : 0 < h) (x : ℝ) :
    elemTent1D x₀ h x = tentWeight1D ((x - x₀) / h) := by
  rw [elemTent1D_def, tentWeight1D_def, abs_div, abs_of_pos hh]

@[simp, grind =] lemma elemTent1D_center (x₀ h : ℝ) : elemTent1D x₀ h x₀ = 1 := by
  simp [elemTent1D_def]

@[simp, grind =] lemma elemTent1D_zero_one (x : ℝ) : elemTent1D 0 1 x = tentWeight1D x := by
  simp [elemTent1D_def, tentWeight1D_def]

lemma elemTent1D_add {x₀ h : ℝ} (hh : 0 < h) : elemTent1D x₀ h (x₀ + h) = 0 := by
  rw [elemTent1D_eq_tentWeight1D hh, add_sub_cancel_left, div_self hh.ne', tentWeight1D_one]

lemma elemTent1D_sub {x₀ h : ℝ} (hh : 0 < h) : elemTent1D x₀ h (x₀ - h) = 0 := by
  rw [elemTent1D_eq_tentWeight1D hh, sub_sub_cancel_left, neg_div, div_self hh.ne',
    tentWeight1D_neg_one]

lemma elemTent1D_symm (x₀ h x : ℝ) : elemTent1D x₀ h (2 * x₀ - x) = elemTent1D x₀ h x := by
  rw [elemTent1D_def, elemTent1D_def, show 2 * x₀ - x - x₀ = -(x - x₀) by ring, abs_neg]

lemma continuous_elemTent1D (x₀ h : ℝ) : Continuous (elemTent1D x₀ h) := by
  unfold elemTent1D; fun_prop

/-- Nonnegativity of `elemTent1D x₀ h` on `[x₀ - h, x₀ + h]` for `h > 0`. -/
lemma elemTent1D_nonneg {x₀ h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc (x₀ - h) (x₀ + h)) :
    0 ≤ elemTent1D x₀ h x := by
  rw [elemTent1D_eq_tentWeight1D hh]
  exact tentWeight1D_nonneg
    ⟨(le_div_iff₀ hh).mpr (by linarith [hx.1]), (div_le_iff₀ hh).mpr (by linarith [hx.2])⟩

/-- Strict positivity of `elemTent1D x₀ h` on `(x₀ - h, x₀ + h)` for `h > 0`. -/
lemma elemTent1D_pos {x₀ h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioo (x₀ - h) (x₀ + h)) :
    0 < elemTent1D x₀ h x := by
  rw [elemTent1D_eq_tentWeight1D hh]
  exact tentWeight1D_pos
    ⟨(lt_div_iff₀ hh).mpr (by linarith [hx.1]), (div_lt_iff₀ hh).mpr (by linarith [hx.2])⟩

lemma hasDerivAt_elemTent1D_left {x₀ h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x < x₀) :
    HasDerivAt (elemTent1D x₀ h) (1 / h) x := by
  rw [show elemTent1D x₀ h = fun s ↦ tentWeight1D ((s - x₀) / h) from
    funext (elemTent1D_eq_tentWeight1D hh)]
  simpa [Function.comp_def] using
    ((hasDerivAt_tentWeight1D_neg (div_neg_of_neg_of_pos (sub_neg.mpr hx) hh)).comp x
      (((hasDerivAt_id x).sub_const x₀).div_const h)).congr_deriv (by ring)

lemma hasDerivAt_elemTent1D_right {x₀ h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x₀ < x) :
    HasDerivAt (elemTent1D x₀ h) (-(1 / h)) x := by
  rw [show elemTent1D x₀ h = fun s ↦ tentWeight1D ((s - x₀) / h) from
    funext (elemTent1D_eq_tentWeight1D hh)]
  simpa [Function.comp_def] using
    ((hasDerivAt_tentWeight1D_pos (div_pos (sub_pos.mpr hx) hh)).comp x
      (((hasDerivAt_id x).sub_const x₀).div_const h)).congr_deriv (by ring)

/-- The canonical 2D bilinear pyramid weight `w(x, y) = (1 - |x|)(1 - |y|)` on `[-1, 1]²`. -/
@[expose] def pyramidWeight2D (p : ℝ × ℝ) : ℝ := tentWeight1D p.1 * tentWeight1D p.2

lemma pyramidWeight2D_def (p : ℝ × ℝ) :
    pyramidWeight2D p = tentWeight1D p.1 * tentWeight1D p.2 := rfl

@[simp, grind =] lemma pyramidWeight2D_zero : pyramidWeight2D (0, 0) = 1 := by
  simp [pyramidWeight2D_def]

@[simp, grind =] lemma pyramidWeight2D_neg_fst (x y : ℝ) :
    pyramidWeight2D (-x, y) = pyramidWeight2D (x, y) := by simp [pyramidWeight2D_def]

@[simp, grind =] lemma pyramidWeight2D_neg_snd (x y : ℝ) :
    pyramidWeight2D (x, -y) = pyramidWeight2D (x, y) := by simp [pyramidWeight2D_def]

lemma pyramidWeight2D_swap (x y : ℝ) :
    pyramidWeight2D (y, x) = pyramidWeight2D (x, y) := by simp [pyramidWeight2D_def, mul_comm]

lemma continuous_pyramidWeight2D : Continuous pyramidWeight2D :=
  (continuous_tentWeight1D.comp continuous_fst).mul (continuous_tentWeight1D.comp continuous_snd)

/-- Nonnegativity of `pyramidWeight2D` on `[-1, 1] × [-1, 1]`. -/
lemma pyramidWeight2D_nonneg {p : ℝ × ℝ} (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 ≤ pyramidWeight2D p := mul_nonneg (tentWeight1D_nonneg hp.1) (tentWeight1D_nonneg hp.2)

/-- Strict positivity of `pyramidWeight2D` on `(-1, 1) × (-1, 1)`. -/
lemma pyramidWeight2D_pos {p : ℝ × ℝ} (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    0 < pyramidWeight2D p := mul_pos (tentWeight1D_pos hp.1) (tentWeight1D_pos hp.2)

/-- Rescaled 2D bilinear pyramid weight on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`. -/
@[expose] noncomputable def elemPyramid2D (x₀ y₀ h : ℝ) (p : ℝ × ℝ) : ℝ :=
  elemTent1D x₀ h p.1 * elemTent1D y₀ h p.2

lemma elemPyramid2D_def (x₀ y₀ h : ℝ) (p : ℝ × ℝ) :
    elemPyramid2D x₀ y₀ h p = elemTent1D x₀ h p.1 * elemTent1D y₀ h p.2 := rfl

lemma elemPyramid2D_eq_pyramidWeight2D {x₀ y₀ h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    elemPyramid2D x₀ y₀ h p = pyramidWeight2D ((p.1 - x₀) / h, (p.2 - y₀) / h) := by
  rw [elemPyramid2D_def, pyramidWeight2D_def, elemTent1D_eq_tentWeight1D hh,
    elemTent1D_eq_tentWeight1D hh]

@[simp, grind =] lemma elemPyramid2D_center (x₀ y₀ h : ℝ) :
    elemPyramid2D x₀ y₀ h (x₀, y₀) = 1 := by simp [elemPyramid2D_def]

@[simp, grind =] lemma elemPyramid2D_zero_zero_one (p : ℝ × ℝ) :
    elemPyramid2D 0 0 1 p = pyramidWeight2D p := by simp [elemPyramid2D_def, pyramidWeight2D_def]

lemma elemPyramid2D_fst_sub {x₀ y₀ h : ℝ} (hh : 0 < h) (y : ℝ) :
    elemPyramid2D x₀ y₀ h (x₀ - h, y) = 0 := by rw [elemPyramid2D_def, elemTent1D_sub hh, zero_mul]

lemma elemPyramid2D_fst_add {x₀ y₀ h : ℝ} (hh : 0 < h) (y : ℝ) :
    elemPyramid2D x₀ y₀ h (x₀ + h, y) = 0 := by rw [elemPyramid2D_def, elemTent1D_add hh, zero_mul]

lemma elemPyramid2D_snd_sub {x₀ y₀ h : ℝ} (hh : 0 < h) (x : ℝ) :
    elemPyramid2D x₀ y₀ h (x, y₀ - h) = 0 := by rw [elemPyramid2D_def, elemTent1D_sub hh, mul_zero]

lemma elemPyramid2D_snd_add {x₀ y₀ h : ℝ} (hh : 0 < h) (x : ℝ) :
    elemPyramid2D x₀ y₀ h (x, y₀ + h) = 0 := by rw [elemPyramid2D_def, elemTent1D_add hh, mul_zero]

lemma continuous_elemPyramid2D (x₀ y₀ h : ℝ) : Continuous (elemPyramid2D x₀ y₀ h) :=
  ((continuous_elemTent1D x₀ h).comp continuous_fst).mul
    ((continuous_elemTent1D y₀ h).comp continuous_snd)

/-- Nonnegativity of `elemPyramid2D x₀ y₀ h` on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`. -/
lemma elemPyramid2D_nonneg {x₀ y₀ h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)) :
    0 ≤ elemPyramid2D x₀ y₀ h p :=
  mul_nonneg (elemTent1D_nonneg hh hp.1) (elemTent1D_nonneg hh hp.2)

/-- Strict positivity of `elemPyramid2D x₀ y₀ h` on `(x₀ - h, x₀ + h) × (y₀ - h, y₀ + h)`. -/
lemma elemPyramid2D_pos {x₀ y₀ h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (x₀ - h) (x₀ + h) ×ˢ Ioo (y₀ - h) (y₀ + h)) :
    0 < elemPyramid2D x₀ y₀ h p :=
  mul_pos (elemTent1D_pos hh hp.1) (elemTent1D_pos hh hp.2)

/-- The reference 1D tent weight has unit mass: `∫_{-1}^1 (1 - |t|) dt = 1`. -/
theorem integral_tentWeight1D : ∫ t in (-1 : ℝ)..1, tentWeight1D t = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_tentWeight1D.intervalIntegrable (-1) 0)
    (continuous_tentWeight1D.intervalIntegrable 0 1)]
  have hR : ∫ t in (0 : ℝ)..1, tentWeight1D t = 1 / 2 := by
    have hc : ∫ t in (0 : ℝ)..1, tentWeight1D t = ∫ t in (0 : ℝ)..1, (1 - t) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at ht; exact tentWeight1D_of_nonneg ht.1
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s : ℝ ↦ s - s ^ 2 / 2) (f' := fun t : ℝ ↦ 1 - t)
      (fun t _ ↦ ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by ring)) ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).intervalIntegrable _ _)]; norm_num
  have hs := intervalIntegral.integral_comp_neg (f := tentWeight1D) (a := 0) (b := 1)
  rw [neg_zero] at hs
  rw [← hs, intervalIntegral.integral_congr fun t _ ↦ tentWeight1D_neg t, hR]; norm_num

/-- The rescaled 1D tent weight has mass `h` on `[x₀ - h, x₀ + h]` for `h > 0`. -/
theorem integral_elemTent1D {x₀ h : ℝ} (hh : 0 < h) :
    ∫ x in (x₀ - h)..(x₀ + h), elemTent1D x₀ h x = h := by
  have hsub := intervalIntegral.integral_comp_mul_add (f := elemTent1D x₀ h) (a := -1) (b := 1)
    hh.ne' x₀
  simp only [mul_neg, mul_one, show -h + x₀ = x₀ - h by ring, show h + x₀ = x₀ + h by ring,
    smul_eq_mul] at hsub
  rw [intervalIntegral.integral_congr (fun t _ ↦ by
      rw [elemTent1D_eq_tentWeight1D hh, add_sub_cancel_right, mul_div_cancel_left₀ _ hh.ne']),
    integral_tentWeight1D] at hsub
  simpa [mul_inv_cancel_left₀ hh.ne'] using (congrArg (h * ·) hsub).symm

/-- The reference 2D bilinear pyramid weight has unit mass on `[-1, 1]²`. -/
theorem integral_pyramidWeight2D :
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) = 1 := by
  simp_rw [pyramidWeight2D_def, intervalIntegral.integral_const_mul, integral_tentWeight1D, mul_one]
  exact integral_tentWeight1D

/-- The rescaled 2D bilinear pyramid weight has mass `h^2` on `[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`
for `h > 0`. -/
theorem integral_elemPyramid2D {x₀ y₀ h : ℝ} (hh : 0 < h) :
    ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h), elemPyramid2D x₀ y₀ h (x, y) = h ^ 2 := by
  simp_rw [elemPyramid2D_def, intervalIntegral.integral_const_mul, integral_elemTent1D hh,
    intervalIntegral.integral_mul_const, integral_elemTent1D hh]; ring

end Weights

/-! ### 2. 1D Tent Green Identity, Midpoint-BC Energy Identity, and 1D Poincaré Inequality -/

section TentGreenPoincare1D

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

private lemma integral_integral_congr_Ioo {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f g : ℝ → ℝ → ℝ} (h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, f x y = g x y) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ x in a..b, ∫ y in c..d, g x y :=
  integral_congr_Ioo hab fun x hx ↦ integral_congr_Ioo hcd fun y hy ↦ h x hx y hy

/-- **1D Tent-Weighted Green Integration by Parts**: pairing `tentWeight1D` against `f''` on
`[-1, 1]` yields `f 1 + f (-1) - 2 * f 0`. -/
theorem integral_tentWeight1D_mul_secondDeriv {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hf' : ContinuousOn f' (Icc (-1) 1))
    (hf'' : ContinuousOn f'' (Icc (-1) 1))
    (hd1 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t) :
    ∫ t in (-1 : ℝ)..1, tentWeight1D t * f'' t = f 1 + f (-1) - 2 * f 0 := by
  have hhalf {g g' g'' : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
      (hg'' : ContinuousOn g'' (Icc 0 1)) (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t)
      (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t) :
      ∫ t in (0 : ℝ)..1, tentWeight1D t * g'' t = g 1 - g' 0 - g 0 := by
    have hcR : ∫ t in (0 : ℝ)..1, tentWeight1D t * g'' t = ∫ t in (0 : ℝ)..1, (1 - t) * g'' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (zero_le_one' ℝ)] at ht; rw [tentWeight1D_of_nonneg ht.1]
    rw [hcR, ftc_Icc (zero_le_one' ℝ) (fun s ↦ (1 - s) * g' s + g s) (fun s ↦ (1 - s) * g'' s)
      (((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).continuousOn.fun_mul hg').fun_add hg)
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).continuousOn.fun_mul hg'') fun t ht ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact ((hlin.fun_mul (h2 t ht)).fun_add (h1 t ht)).congr_deriv (by ring)]; ring
  have hR := hhalf (hf.mono (Icc_subset_Icc_left (by norm_num)))
    (hf'.mono (Icc_subset_Icc_left (by norm_num))) (hf''.mono (Icc_subset_Icc_left (by norm_num)))
    (fun t ht ↦ hd1 t ⟨lt_trans (by norm_num) ht.1, ht.2⟩)
    (fun t ht ↦ hd2 t ⟨lt_trans (by norm_num) ht.1, ht.2⟩)
  have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc 0 1) (Icc (-1) 1) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hL0 := hhalf (g := fun t ↦ f (-t)) (g' := fun t ↦ -f' (-t)) (g'' := fun t ↦ f'' (-t))
    (hf.comp continuous_neg.continuousOn hmap) ((hf'.comp continuous_neg.continuousOn hmap).neg)
    (hf''.comp continuous_neg.continuousOn hmap)
    (fun t ht ↦ by
      have hd : HasDerivAt (f ∘ Neg.neg) (f' (-t) * -1) t :=
        (hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hd.congr_deriv (show f' (-t) * -1 = -f' (-t) by ring))
    (fun t ht ↦ by
      have hd : HasDerivAt ((-f') ∘ Neg.neg) (-f'' (-t) * -1) t :=
        ((hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).neg).comp t (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hd.congr_deriv (show -f'' (-t) * -1 = f'' (-t) by ring))
  have hs := intervalIntegral.integral_comp_neg (f := fun s ↦ tentWeight1D s * f'' s)
    (a := 0) (b := 1)
  rw [neg_zero] at hs; simp only [neg_zero, sub_neg_eq_add] at hL0
  have hL : ∫ t in (-1 : ℝ)..0, tentWeight1D t * f'' t = f (-1) + f' 0 - f 0 := by
    rw [← hs, intervalIntegral.integral_congr fun t _ ↦ by rw [tentWeight1D_neg], hL0]
  have hc := continuous_tentWeight1D.continuousOn.fun_mul hf''
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (iint_Icc (by norm_num) (hc.mono (Icc_subset_Icc_right (zero_le_one' ℝ))))
    (iint_Icc (zero_le_one' ℝ) (hc.mono (Icc_subset_Icc_left (by norm_num))))]; linarith

/-- **Rescaled 1D Tent-Weighted Green Identity**: for `h > 0`, pairing `elemTent1D x₀ h` against
`f''` on `[x₀ - h, x₀ + h]` equals `(f (x₀ + h) + f (x₀ - h) - 2 * f x₀) / h`. -/
theorem integral_elemTent1D_mul_secondDeriv {x₀ h : ℝ} (hh : 0 < h) {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (x₀ - h) (x₀ + h))) (hf' : ContinuousOn f' (Icc (x₀ - h) (x₀ + h)))
    (hf'' : ContinuousOn f'' (Icc (x₀ - h) (x₀ + h)))
    (hd1 : ∀ x ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt f (f' x) x)
    (hd2 : ∀ x ∈ Ioo (x₀ - h) (x₀ + h), HasDerivAt f' (f'' x) x) :
    ∫ x in (x₀ - h)..(x₀ + h), elemTent1D x₀ h x * f'' x =
      (f (x₀ + h) + f (x₀ - h) - 2 * f x₀) / h := by
  have hmap : MapsTo (fun t : ℝ ↦ h * t + x₀) (Icc (-1) 1) (Icc (x₀ - h) (x₀ + h)) :=
    fun _ ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have haff : Continuous (fun t : ℝ ↦ h * t + x₀) := by fun_prop
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ h * s + x₀) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul h).add_const x₀
  have h1D := integral_tentWeight1D_mul_secondDeriv
    (f := fun t ↦ f (h * t + x₀)) (f' := fun t ↦ h * f' (h * t + x₀))
    (f'' := fun t ↦ h ^ 2 * f'' (h * t + x₀))
    (hf.comp haff.continuousOn hmap)
    ((continuousOn_const (c := h)).fun_mul (hf'.comp haff.continuousOn hmap))
    ((continuousOn_const (c := h ^ 2)).fun_mul (hf''.comp haff.continuousOn hmap))
    (fun t ht ↦ by
      simpa [Function.comp_def, mul_comm] using
        (hd1 _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp t (hlin t))
    (fun t ht ↦ by
      have hd := ((hd2 _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).comp t (hlin t)).const_mul h
      simpa [Function.comp_def] using hd.congr_deriv (by ring))
  have hsub := intervalIntegral.integral_comp_mul_add (f := fun x ↦ elemTent1D x₀ h x * f'' x)
    (a := -1) (b := 1) hh.ne' x₀
  simp only [mul_neg, mul_one, show -h + x₀ = x₀ - h by ring, show h + x₀ = x₀ + h by ring,
    smul_eq_mul] at hsub
  have hrew : ∫ t in (-1 : ℝ)..1, tentWeight1D t * (h ^ 2 * f'' (h * t + x₀)) =
      h ^ 2 * ∫ t in (-1 : ℝ)..1, elemTent1D x₀ h (h * t + x₀) * f'' (h * t + x₀) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [elemTent1D_eq_tentWeight1D hh, add_sub_cancel_right, mul_div_cancel_left₀ _ hh.ne']; ring
  rw [hrew, hsub] at h1D
  have hsimp : h ^ 2 * (h⁻¹ * ∫ x in (x₀ - h)..(x₀ + h), elemTent1D x₀ h x * f'' x) =
      h * ∫ x in (x₀ - h)..(x₀ + h), elemTent1D x₀ h x * f'' x := by field_simp [hh.ne']
  rw [eq_div_iff hh.ne', mul_comm]
  have hrhs : f (h * 1 + x₀) + f (h * (-1) + x₀) - 2 * f (h * 0 + x₀) =
      f (x₀ + h) + f (x₀ - h) - 2 * f x₀ := by
    rw [mul_one, mul_neg, mul_one, mul_zero, zero_add, add_comm h x₀,
      show -h + x₀ = x₀ - h by ring]
  linarith

/-- **1D Tent-Weighted Midpoint-BC Energy Identity**: if `f 1 = f 0` and `f (-1) = f 0`, then
`-(∫_{-1}^1 w(t) f(t) f''(t) dt) = ∫_{-1}^1 w(t) (f'(t))^2 dt`. -/
theorem integral_tentWeight1D_neg_mul_secondDeriv_eq_sq {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hf' : ContinuousOn f' (Icc (-1) 1))
    (hf'' : ContinuousOn f'' (Icc (-1) 1))
    (hd1 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (h1 : f 1 = f 0) (hm1 : f (-1) = f 0) :
    -(∫ t in (-1 : ℝ)..1, tentWeight1D t * (f t * f'' t)) =
      ∫ t in (-1 : ℝ)..1, tentWeight1D t * (f' t) ^ 2 := by
  have hsq := integral_tentWeight1D_mul_secondDeriv (hf.fun_pow 2)
    (((continuousOn_const (c := (2 : ℝ))).fun_mul hf).fun_mul hf')
    ((continuousOn_const (c := (2 : ℝ))).fun_mul ((hf'.fun_pow 2).fun_add (hf.fun_mul hf'')))
    (fun t ht ↦ ((hd1 t ht).fun_pow 2).congr_deriv (by ring))
    (fun t ht ↦ (((hd1 t ht).const_mul 2).fun_mul (hd2 t ht)).congr_deriv (by ring))
  have hi1 := iint_Icc (by norm_num) (continuous_tentWeight1D.continuousOn.fun_mul (hf'.fun_pow 2))
  have hi2 := iint_Icc (by norm_num)
    (continuous_tentWeight1D.continuousOn.fun_mul (hf.fun_mul hf''))
  have hrew : ∫ t in (-1 : ℝ)..1, tentWeight1D t * (2 * ((f' t) ^ 2 + f t * f'' t)) =
      2 * ((∫ t in (-1 : ℝ)..1, tentWeight1D t * (f' t) ^ 2) +
        (∫ t in (-1 : ℝ)..1, tentWeight1D t * (f t * f'' t))) := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hrew, h1, hm1] at hsq; linarith

private lemma integral_tentWeight1D_mul_sub_sq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (c : ℝ) :
    ∫ t in (-1 : ℝ)..1, tentWeight1D t * (g t - c) ^ 2 =
      (∫ t in (-1 : ℝ)..1, tentWeight1D t * (g t) ^ 2) -
        2 * c * (∫ t in (-1 : ℝ)..1, tentWeight1D t * g t) + c ^ 2 := by
  have hi1 := iint_Icc (by norm_num) (continuous_tentWeight1D.continuousOn.fun_mul (hg.fun_pow 2))
  have hi2 := iint_Icc (by norm_num)
    ((continuousOn_const (c := 2 * c)).fun_mul (continuous_tentWeight1D.continuousOn.fun_mul hg))
  have hi3 : IntervalIntegrable (fun t ↦ c ^ 2 * tentWeight1D t) volume (-1) 1 :=
    (continuous_const.mul continuous_tentWeight1D).intervalIntegrable _ _
  rw [show (fun t ↦ tentWeight1D t * (g t - c) ^ 2) =
      fun t ↦ (tentWeight1D t * (g t) ^ 2 - 2 * c * (tentWeight1D t * g t)) +
        c ^ 2 * tentWeight1D t from funext fun t ↦ by ring,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_tentWeight1D, mul_one]

private lemma sq_integral_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    (∫ u in a..b, g u) ^ 2 ≤ (b - a) * ∫ u in a..b, (g u) ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpos : 0 < b - a := sub_pos.mpr hlt
  set c : ℝ := (∫ u in a..b, g u) / (b - a)
  have hnn : 0 ≤ ∫ u in a..b, (g u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun u _ ↦ sq_nonneg (g u - c)
  have hi1 := iint_Icc hab (hg.fun_pow 2)
  have hi2 := iint_Icc hab ((continuousOn_const (c := 2 * c)).fun_mul hg)
  rw [show (fun u ↦ (g u - c) ^ 2) = fun u ↦ ((g u) ^ 2 - 2 * c * g u) + c ^ 2 from
      funext fun u ↦ by ring,
    intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hmul : (b - a) * ((∫ u in a..b, (g u) ^ 2) - 2 * c * (∫ u in a..b, g u) +
      (b - a) * c ^ 2) = (b - a) * (∫ u in a..b, (g u) ^ 2) - (∫ u in a..b, g u) ^ 2 := by
    dsimp only [c]; field_simp [hpos.ne']; ring
  nlinarith

private lemma integral_one_sub_mul_sq_le_half {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hg' : ContinuousOn g' (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) (hg0 : g 0 = 0) :
    ∫ t in (0 : ℝ)..1, (1 - t) * (g t) ^ 2 ≤
      (1 / 2) * ∫ t in (0 : ℝ)..1, (1 - t) * (g' t) ^ 2 := by
  set A : ℝ := ∫ u in (0 : ℝ)..1, (1 - u) * (g' u) ^ 2
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * (g t) ^ 2 ≤ t * A := fun t ht ↦ by
    have hgt : g t = ∫ u in (0 : ℝ)..t, g' u := by
      have hftc := ftc_Icc ht.1 g g' (hg.mono (Icc_subset_Icc_right ht.2))
        (hg'.mono (Icc_subset_Icc_right ht.2)) fun u hu ↦ hd u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
      linarith [hftc, hg0]
    have hsqrt_c : ContinuousOn (fun u ↦ Real.sqrt (1 - u) * |g' u|) (Icc 0 t) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn).fun_mul
        (hg'.abs.mono (Icc_subset_Icc_right ht.2))
    have hbound : Real.sqrt (1 - t) * |g t| ≤ ∫ u in (0 : ℝ)..t, Real.sqrt (1 - u) * |g' u| := by
      rw [hgt]
      refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs ht.1)
        (Real.sqrt_nonneg _)).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1
        (iint_Icc ht.1 ((continuousOn_const (c := Real.sqrt (1 - t))).fun_mul
          (hg'.abs.mono (Icc_subset_Icc_right ht.2)))) (iint_Icc ht.1 hsqrt_c) fun u hu ↦
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.2])) (abs_nonneg _)
    have hsq1 : (1 - t) * (g t) ^ 2 ≤ (∫ u in (0 : ℝ)..t, Real.sqrt (1 - u) * |g' u|) ^ 2 := by
      rw [← sq_abs (g t), ← Real.sq_sqrt (by linarith [ht.2] : 0 ≤ 1 - t), ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hbound 2
    have hcs := sq_integral_le_mul_integral_sq ht.1 hsqrt_c
    have hsq_eq : ∫ u in (0 : ℝ)..t, (Real.sqrt (1 - u) * |g' u|) ^ 2 =
        ∫ u in (0 : ℝ)..t, (1 - u) * (g' u) ^ 2 :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le ht.1] at hu
        rw [mul_pow, Real.sq_sqrt (by linarith [hu.2, ht.2]), sq_abs]
    rw [sub_zero, hsq_eq] at hcs
    have hc01 := (by fun_prop : Continuous fun u : ℝ ↦ 1 - u).continuousOn.fun_mul (hg'.fun_pow 2)
    have hnn : 0 ≤ ∫ u in t..1, (1 - u) * (g' u) ^ 2 :=
      intervalIntegral.integral_nonneg ht.2 fun u hu ↦ mul_nonneg (by linarith [hu.2]) (sq_nonneg _)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (iint_Icc ht.1 (hc01.mono (Icc_subset_Icc_right ht.2)))
      (iint_Icc ht.2 (hc01.mono (Icc_subset_Icc_left ht.1)))
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) ht.1))
  have hint := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (iint_Icc (zero_le_one' ℝ)
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn.fun_mul (hg.fun_pow 2)))
    ((by fun_prop : Continuous fun t : ℝ ↦ t * A).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (f := fun s : ℝ ↦ s ^ 2 / 2) (f' := fun t : ℝ ↦ t)
    (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _)] at hint; linarith

/-- **1D Tent-Weighted Poincaré Inequality**: every `C¹` function `f` on `[-1, 1]` with zero
tent-weighted mean satisfies `∫_{-1}^1 w(t) f(t)^2 dt ≤ (1 / 2) ∫_{-1}^1 w(t) (f'(t))^2 dt`. -/
theorem integral_tentWeight1D_sq_le_deriv_sq {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hf' : ContinuousOn f' (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hmean : ∫ t in (-1 : ℝ)..1, tentWeight1D t * f t = 0) :
    ∫ t in (-1 : ℝ)..1, tentWeight1D t * (f t) ^ 2 ≤
      (1 / 2) * ∫ t in (-1 : ℝ)..1, tentWeight1D t * (f' t) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ f t - f 0
  have hg : ContinuousOn g (Icc (-1) 1) := hf.fun_sub (continuousOn_const (c := f 0))
  have hvar : ∫ t in (-1 : ℝ)..1, tentWeight1D t * (f t) ^ 2 ≤
      ∫ t in (-1 : ℝ)..1, tentWeight1D t * (g t) ^ 2 := by
    have hsub := integral_tentWeight1D_mul_sub_sq hf (f 0)
    rw [hmean] at hsub; nlinarith [sq_nonneg (f 0)]
  have hhalf : ∀ {u u' : ℝ → ℝ}, ContinuousOn u (Icc 0 1) → ContinuousOn u' (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' t) t) → u 0 = 0 →
      ∫ t in (0 : ℝ)..1, tentWeight1D t * (u t) ^ 2 ≤
        (1 / 2) * ∫ t in (0 : ℝ)..1, tentWeight1D t * (u' t) ^ 2 := by
    intro u u' hu hu' hdu hu0
    have hrw : ∀ q : ℝ → ℝ, ∫ t in (0 : ℝ)..1, tentWeight1D t * (q t) ^ 2 =
        ∫ t in (0 : ℝ)..1, (1 - t) * (q t) ^ 2 := fun q ↦ intervalIntegral.integral_congr fun t ht ↦
      by rw [uIcc_of_le (zero_le_one' ℝ)] at ht; rw [tentWeight1D_of_nonneg ht.1]
    rw [hrw u, hrw u']; exact integral_one_sub_mul_sq_le_half hu hu' hdu hu0
  have hR := hhalf (hg.mono (Icc_subset_Icc_left (by norm_num)))
    (hf'.mono (Icc_subset_Icc_left (by norm_num)))
    (fun t ht ↦ (hd t ⟨lt_trans (by norm_num) ht.1, ht.2⟩).sub_const (f 0)) (sub_self _)
  have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc 0 1) (Icc (-1) 1) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hL0 := hhalf (u := fun t ↦ g (-t)) (u' := fun t ↦ -f' (-t))
    (hg.comp continuous_neg.continuousOn hmap)
    ((hf'.comp continuous_neg.continuousOn hmap).neg)
    (fun t ht ↦ by
      have hd_neg : HasDerivAt (g ∘ Neg.neg) (f' (-t) * -1) t :=
        ((hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).sub_const (f 0)).comp t
          (hasDerivAt_id t).neg
      simpa [Function.comp_def] using hd_neg.congr_deriv (show f' (-t) * -1 = -f' (-t) by ring))
    (by simp [g])
  have hneg_sq : ∀ q : ℝ → ℝ, ∫ t in (-1 : ℝ)..0, tentWeight1D t * (q t) ^ 2 =
      ∫ t in (0 : ℝ)..1, tentWeight1D t * (q (-t)) ^ 2 := fun q ↦ by
    have hs := intervalIntegral.integral_comp_neg (f := fun s ↦ tentWeight1D s * (q s) ^ 2)
      (a := 0) (b := 1)
    rw [neg_zero] at hs; rw [← hs]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [tentWeight1D_neg]
  simp_rw [neg_sq] at hL0; rw [← hneg_sq g, ← hneg_sq f'] at hL0
  have hc_g := continuous_tentWeight1D.continuousOn.fun_mul (hg.fun_pow 2)
  have hc_f' := continuous_tentWeight1D.continuousOn.fun_mul (hf'.fun_pow 2)
  have hsg := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (iint_Icc (by norm_num) (hc_g.mono (Icc_subset_Icc_right (zero_le_one' ℝ))))
    (iint_Icc (zero_le_one' ℝ) (hc_g.mono (Icc_subset_Icc_left (by norm_num))))
  have hsf := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (iint_Icc (by norm_num) (hc_f'.mono (Icc_subset_Icc_right (zero_le_one' ℝ))))
    (iint_Icc (zero_le_one' ℝ) (hc_f'.mono (Icc_subset_Icc_left (by norm_num))))
  linarith

end TentGreenPoincare1D

/-! ### 3. 2D Nonlocal Midpoint Boundary Conditions and Four-Quadrant Green Identity -/

section MidpointBCGreen2D

/-- Homogeneous 2D nonlocal midpoint boundary conditions on
`[x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`. -/
@[expose] def HasNonlocalMidpointBC2D (x₀ y₀ h : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc (y₀ - h) (y₀ + h), v (x₀ - h, y) = v (x₀, y) ∧ v (x₀ + h, y) = v (x₀, y)) ∧
  (∀ x ∈ Icc (x₀ - h) (x₀ + h), v (x, y₀ - h) = v (x, y₀) ∧ v (x, y₀ + h) = v (x, y₀))

lemma hasNonlocalMidpointBC2D_iff (x₀ y₀ h : ℝ) (v : ℝ × ℝ → ℝ) :
    HasNonlocalMidpointBC2D x₀ y₀ h v ↔
      (∀ y ∈ Icc (y₀ - h) (y₀ + h), v (x₀ - h, y) = v (x₀, y) ∧ v (x₀ + h, y) = v (x₀, y)) ∧
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), v (x, y₀ - h) = v (x, y₀) ∧ v (x, y₀ + h) = v (x, y₀)) :=
  Iff.rfl

lemma hasNonlocalMidpointBC2D_const (x₀ y₀ h c : ℝ) :
    HasNonlocalMidpointBC2D x₀ y₀ h (fun _ ↦ c) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

private lemma continuousOn_slice_left {a b c d y : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hy : y ∈ Icc c d) :
    ContinuousOn (fun x ↦ F (x, y)) (Icc a b) :=
  hF.comp (Continuous.prodMk_left y).continuousOn fun _ hx ↦ ⟨hx, hy⟩

private lemma continuousOn_slice_right {a b c d x : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hx : x ∈ Icc a b) :
    ContinuousOn (fun y ↦ F (x, y)) (Icc c d) :=
  hF.comp (Continuous.prodMk_right x).continuousOn fun _ hy ↦ ⟨hx, hy⟩

private lemma continuousOn_paramIntegral {a b c d : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun y ↦ ∫ x in a..b, F (x, y)) (Icc c d) := fun y hy ↦ by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  simpa [intervalIntegral.integral_of_le hab] using
    continuousWithinAt_of_dominated (bound := fun _ ↦ M)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦
        (continuousOn_slice_left hF hz).aestronglyMeasurable measurableSet_Icc |>.mono_measure
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM (x, z) ⟨Ioc_subset_Icc_self hx, hz⟩)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact continuousOn_slice_right hF (Ioc_subset_Icc_self hx) y hy)

private lemma continuousOn_paramIntegral_right {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, F (x, y)) (Icc a b) :=
  continuousOn_paramIntegral hcd (hF.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)

private lemma hasDerivAt_paramIntegral_Ioo {a b c d : ℝ} (hab : a ≤ b)
    {F Fy : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d))
    (hFy : ContinuousOn Fy (Icc a b ×ˢ Icc c d))
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (fun t ↦ F (x, t)) (Fy (x, y)) y)
    {y : ℝ} (hy : y ∈ Ioo c d) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F (x, t)) (∫ x in a..b, Fy (x, y)) y := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFy
  have hne : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Ioo c d) (F := fun t x ↦ F (x, t)) (F' := fun t x ↦ Fy (x, t)) (bound := fun _ ↦ M)
    (Ioo_mem_nhds hy.1 hy.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
      rw [uIoc_of_le hab]
      exact (continuousOn_slice_left hF (Ioo_subset_Icc_self ht)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (iint_Icc hab (continuousOn_slice_left hF (Ioo_subset_Icc_self hy)))
    (by rw [uIoc_of_le hab]
        exact (continuousOn_slice_left hFy (Ioo_subset_Icc_self hy)).aestronglyMeasurable
          measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (Filter.Eventually.of_forall fun x hx t ht ↦ by
      rw [uIoc_of_le hab] at hx; exact hM (x, t) ⟨Ioc_subset_Icc_self hx, Ioo_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (by filter_upwards [hne] with x hxne hx t ht
        rw [uIoc_of_le hab] at hx; exact hd x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩ t ht)).2

private lemma intervalIntegral_swap_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F (x, y) = ∫ y in c..d, ∫ x in a..b, F (x, y) := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hmeas : IntegrableOn F (Ioc a b ×ˢ Ioc c d) (volume.prod volume) :=
    (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hmeas
  exact MeasureTheory.integral_integral_swap hmeas

private lemma partials_of_contDiffOn_one {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b ×ˢ Icc c d)) :
    let E := Icc a b ×ˢ Icc c d
    let vx : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ v E p (1, 0)
    let vy : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ v E p (0, 1)
    ContinuousOn vx E ∧ ContinuousOn vy E ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
        HasDerivAt (fun s ↦ v (s, y)) (vx (x, y)) x ∧
        HasDerivAt (fun t ↦ v (x, t)) (vy (x, y)) y ∧
        deriv (fun s ↦ v (s, y)) x = vx (x, y) ∧ deriv (fun t ↦ v (x, t)) y = vy (x, y) := by
  let E : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hU : UniqueDiffOn ℝ E := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)
  refine ⟨(hv.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const,
    (hv.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const, fun x hx y hy ↦ ?_⟩
  have hE : E ∈ 𝓝 (x, y) := Filter.mem_of_superset
    (prod_mem_nhds (Ioo_mem_nhds hx.1 hx.2) (Ioo_mem_nhds hy.1 hy.2))
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfd : HasFDerivAt v (fderivWithin ℝ v E (x, y)) (x, y) := by
    rw [fderivWithin_of_mem_nhds hE]
    exact ((hv.contDiffAt hE).differentiableAt one_ne_zero).hasFDerivAt
  have hdx : HasDerivAt (fun s ↦ v (s, y)) (fderivWithin ℝ v E (x, y) (1, 0)) x := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp x hfd ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).hasDerivAt
  have hdy : HasDerivAt (fun t ↦ v (x, t)) (fderivWithin ℝ v E (x, y) (0, 1)) y := by
    simpa [Function.comp_def] using
      (HasFDerivAt.comp y hfd ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).hasDerivAt
  exact ⟨hdx, hdy, hdx.deriv, hdy.deriv⟩

private lemma exists_partials_of_contDiffOn_one {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Icc a b ×ˢ Icc c d)) :
    ∃ vx vy : ℝ × ℝ → ℝ,
      ContinuousOn vx (Icc a b ×ˢ Icc c d) ∧ ContinuousOn vy (Icc a b ×ˢ Icc c d) ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
        HasDerivAt (fun s ↦ v (s, y)) (vx (x, y)) x ∧
        HasDerivAt (fun t ↦ v (x, t)) (vy (x, y)) y ∧
        deriv (fun s ↦ v (s, y)) x = vx (x, y) ∧ deriv (fun t ↦ v (x, t)) y = vy (x, y) :=
  ⟨_, _, partials_of_contDiffOn_one hab hcd hv⟩

private lemma exists_partials_of_contDiffOn_two {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Icc a b ×ˢ Icc c d)) :
    ∃ vx vxx vy vyy : ℝ × ℝ → ℝ,
      ContinuousOn vx (Icc a b ×ˢ Icc c d) ∧ ContinuousOn vxx (Icc a b ×ˢ Icc c d) ∧
      ContinuousOn vy (Icc a b ×ˢ Icc c d) ∧ ContinuousOn vyy (Icc a b ×ˢ Icc c d) ∧
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
        HasDerivAt (fun s ↦ v (s, y)) (vx (x, y)) x ∧
        HasDerivAt (fun s ↦ vx (s, y)) (vxx (x, y)) x ∧
        HasDerivAt (fun t ↦ v (x, t)) (vy (x, y)) y ∧
        HasDerivAt (fun t ↦ vy (x, t)) (vyy (x, y)) y ∧
        deriv (fun s ↦ v (s, y)) x = vx (x, y) ∧
        deriv (deriv fun s ↦ v (s, y)) x = vxx (x, y) ∧
        deriv (fun t ↦ v (x, t)) y = vy (x, y) ∧
        deriv (deriv fun t ↦ v (x, t)) y = vyy (x, y) := by
  let E : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d
  have hfd1 : ContDiffOn ℝ 1 (fderivWithin ℝ v E) E :=
    hv.fderivWithin ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)) (m := 1) (by norm_num)
  obtain ⟨hvx, hvy, hdv⟩ := partials_of_contDiffOn_one hab hcd (hv.of_le (by norm_num))
  obtain ⟨vxx, _, hvxx, _, hdxx⟩ := exists_partials_of_contDiffOn_one hab hcd
    (hfd1.clm_apply contDiffOn_const : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ v E p (1, 0)) E)
  obtain ⟨_, vyy, _, hvyy, hdyy⟩ := exists_partials_of_contDiffOn_one hab hcd
    (hfd1.clm_apply contDiffOn_const : ContDiffOn ℝ 1 (fun p ↦ fderivWithin ℝ v E p (0, 1)) E)
  refine ⟨_, vxx, _, vyy, hvx, hvxx, hvy, hvyy, fun x hx y hy ↦ ?_⟩
  have hev_x : (deriv fun r ↦ v (r, y)) =ᶠ[𝓝 x] fun s ↦ fderivWithin ℝ v E (s, y) (1, 0) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun s hs ↦ (hdv s hs y hy).2.2.1
  have hev_y : (deriv fun r ↦ v (x, r)) =ᶠ[𝓝 y] fun t ↦ fderivWithin ℝ v E (x, t) (0, 1) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ (hdv x hx t ht).2.2.2
  exact ⟨(hdv x hx y hy).1, (hdxx x hx y hy).1, (hdv x hx y hy).2.1, (hdyy x hx y hy).2.1,
    (hdv x hx y hy).2.2.1, ((hdxx x hx y hy).1.congr_of_eventuallyEq hev_x).deriv,
    (hdv x hx y hy).2.2.2, ((hdyy x hx y hy).2.1.congr_of_eventuallyEq hev_y).deriv⟩

private lemma integral_weight2D_add {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (w f g : ℝ × ℝ → ℝ) (hw : ContinuousOn w (Icc a b ×ˢ Icc c d))
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, w (x, y) * (f (x, y) + g (x, y)) =
      (∫ x in a..b, ∫ y in c..d, w (x, y) * f (x, y)) +
      (∫ x in a..b, ∫ y in c..d, w (x, y) * g (x, y)) := by
  have hwf := hw.fun_mul hf; have hwg := hw.fun_mul hg
  rw [← intervalIntegral.integral_add (iint_Icc hab (continuousOn_paramIntegral_right hcd hwf))
    (iint_Icc hab (continuousOn_paramIntegral_right hcd hwg))]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  rw [← intervalIntegral.integral_add (iint_Icc hcd (continuousOn_slice_right hwf hx))
    (iint_Icc hcd (continuousOn_slice_right hwg hx))]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- **2D Four-Quadrant Bilinear Pyramid Green Identity**: for `h > 0` and `v` of class `C²` on
`E = [x₀ - h, x₀ + h] × [y₀ - h, y₀ + h]`, pairing `elemPyramid2D x₀ y₀ h` against `Δv` reduces to
tent-weighted three-point midpoint-boundary difference integrals along both cross-sections. -/
theorem integral_elemPyramid2D_mul_laplacian {x₀ y₀ h : ℝ} (hh : 0 < h) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h))) :
    ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
        elemPyramid2D x₀ y₀ h (x, y) *
          (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) =
      (1 / h) * (∫ y in (y₀ - h)..(y₀ + h),
          elemTent1D y₀ h y * (v (x₀ + h, y) + v (x₀ - h, y) - 2 * v (x₀, y))) +
        (1 / h) * (∫ x in (x₀ - h)..(x₀ + h),
          elemTent1D x₀ h x * (v (x, y₀ + h) + v (x, y₀ - h) - 2 * v (x, y₀))) := by
  have hxlt : x₀ - h < x₀ + h := by linarith
  have hylt : y₀ - h < y₀ + h := by linarith
  obtain ⟨vx, vxx, vy, vyy, hvx, hvxx, hvy, hvyy, hder⟩ :=
    exists_partials_of_contDiffOn_two hxlt hylt hv
  rw [show ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h), elemPyramid2D x₀ y₀ h (x, y) *
          (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) =
        ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
          elemPyramid2D x₀ y₀ h (x, y) * (vxx (x, y) + vyy (x, y)) from
      integral_integral_congr_Ioo hxlt.le hylt.le fun x hx y hy ↦ by
        rw [(hder x hx y hy).2.2.2.2.2.1, (hder x hx y hy).2.2.2.2.2.2.2],
    integral_weight2D_add hxlt.le hylt.le (elemPyramid2D x₀ y₀ h) vxx vyy
      (continuous_elemPyramid2D x₀ y₀ h).continuousOn hvxx hvyy,
    intervalIntegral_swap_continuousOn hxlt.le hylt.le
      ((continuous_elemPyramid2D x₀ y₀ h).continuousOn.fun_mul hvxx)]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo hylt.le fun y hy ↦ ?_
    have hycc := Ioo_subset_Icc_self hy
    have hfact : ∫ x in (x₀ - h)..(x₀ + h), elemPyramid2D x₀ y₀ h (x, y) * vxx (x, y) =
        elemTent1D y₀ h y * ∫ x in (x₀ - h)..(x₀ + h), elemTent1D x₀ h x * vxx (x, y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [elemPyramid2D_def]; ring
    rw [hfact, integral_elemTent1D_mul_secondDeriv hh (continuousOn_slice_left hv.continuousOn hycc)
      (continuousOn_slice_left hvx hycc) (continuousOn_slice_left hvxx hycc)
      (fun x hx ↦ (hder x hx y hy).1) (fun x hx ↦ (hder x hx y hy).2.1)]; ring
  · rw [← intervalIntegral.integral_const_mul]
    refine integral_congr_Ioo hxlt.le fun x hx ↦ ?_
    have hxcc := Ioo_subset_Icc_self hx
    have hfact : ∫ y in (y₀ - h)..(y₀ + h), elemPyramid2D x₀ y₀ h (x, y) * vyy (x, y) =
        elemTent1D x₀ h x * ∫ y in (y₀ - h)..(y₀ + h), elemTent1D y₀ h y * vyy (x, y) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [elemPyramid2D_def]; ring
    rw [hfact, integral_elemTent1D_mul_secondDeriv hh
      (continuousOn_slice_right hv.continuousOn hxcc) (continuousOn_slice_right hvy hxcc)
      (continuousOn_slice_right hvyy hxcc) (fun y hy ↦ (hder x hx y hy).2.2.1)
      (fun y hy ↦ (hder x hx y hy).2.2.2.1)]; ring

/-- **Bilinear Pyramid Adjoint Orthogonality**: if `v` is `C²` on `E` and satisfies
`HasNonlocalMidpointBC2D x₀ y₀ h v`, then `elemPyramid2D` is orthogonal to `Δv` on `E`. -/
theorem integral_elemPyramid2D_mul_laplacian_eq_zero {x₀ y₀ h : ℝ} (hh : 0 < h) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - h) (y₀ + h)))
    (hbc : HasNonlocalMidpointBC2D x₀ y₀ h v) :
    ∫ x in (x₀ - h)..(x₀ + h), ∫ y in (y₀ - h)..(y₀ + h),
        elemPyramid2D x₀ y₀ h (x, y) *
          (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y) = 0 := by
  rw [integral_elemPyramid2D_mul_laplacian hh hv,
    (intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy; rw [(hbc.1 y hy).1, (hbc.1 y hy).2]; ring).trans
      intervalIntegral.integral_zero,
    (intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; rw [(hbc.2 x hx).1, (hbc.2 x hx).2]; ring).trans
      intervalIntegral.integral_zero]; ring

/-- **2D Pyramid-Weighted Midpoint-BC Energy Identity**: if `v` is `C²` on `[-1, 1]²` and satisfies
`HasNonlocalMidpointBC2D 0 0 1 v`, then `-(∫∫ w v Δv) = ∫∫ w |∇v|^2`. -/
theorem integral_pyramidWeight2D_neg_mul_laplacian_eq_grad_sq {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hbc : HasNonlocalMidpointBC2D 0 0 1 v) :
    -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        pyramidWeight2D (x, y) * (v (x, y) *
          (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y))) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        pyramidWeight2D (x, y) *
          ((deriv (fun s ↦ v (s, y)) x) ^ 2 + (deriv (fun t ↦ v (x, t)) y) ^ 2) := by
  obtain ⟨vx, vxx, vy, vyy, hvx, hvxx, hvy, hvyy, hder⟩ :=
    exists_partials_of_contDiffOn_two (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1) hv
  rw [show ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) *
          (v (x, y) * (deriv (deriv fun s ↦ v (s, y)) x + deriv (deriv fun t ↦ v (x, t)) y)) =
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          pyramidWeight2D (x, y) * (v (x, y) * vxx (x, y) + v (x, y) * vyy (x, y)) from
      integral_integral_congr_Ioo (by norm_num) (by norm_num) fun x hx y hy ↦ by
        rw [(hder x hx y hy).2.2.2.2.2.1, (hder x hx y hy).2.2.2.2.2.2.2]; ring,
    show ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) *
          ((deriv (fun s ↦ v (s, y)) x) ^ 2 + (deriv (fun t ↦ v (x, t)) y) ^ 2) =
        ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          pyramidWeight2D (x, y) * ((vx (x, y)) ^ 2 + (vy (x, y)) ^ 2) from
      integral_integral_congr_Ioo (by norm_num) (by norm_num) fun x hx y hy ↦ by
        rw [(hder x hx y hy).2.2.2.2.1, (hder x hx y hy).2.2.2.2.2.2.1],
    integral_weight2D_add (by norm_num) (by norm_num) pyramidWeight2D
      (fun p ↦ v p * vxx p) (fun p ↦ v p * vyy p) continuous_pyramidWeight2D.continuousOn
      (hv.continuousOn.fun_mul hvxx) (hv.continuousOn.fun_mul hvyy),
    integral_weight2D_add (by norm_num) (by norm_num) pyramidWeight2D
      (fun p ↦ (vx p) ^ 2) (fun p ↦ (vy p) ^ 2) continuous_pyramidWeight2D.continuousOn
      (hvx.fun_pow 2) (hvy.fun_pow 2)]
  have hfx (g : ℝ × ℝ → ℝ) (y : ℝ) : ∫ x in (-1 : ℝ)..1, pyramidWeight2D (x, y) * g (x, y) =
      tentWeight1D y * ∫ x in (-1 : ℝ)..1, tentWeight1D x * g (x, y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [pyramidWeight2D_def]; ring
  have hfy (g : ℝ × ℝ → ℝ) (x : ℝ) : ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * g (x, y) =
      tentWeight1D x * ∫ y in (-1 : ℝ)..1, tentWeight1D y * g (x, y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [pyramidWeight2D_def]; ring
  have hx_eq : -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        pyramidWeight2D (x, y) * (v (x, y) * vxx (x, y))) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * (vx (x, y)) ^ 2 := by
    rw [intervalIntegral_swap_continuousOn (by norm_num) (by norm_num)
        (continuous_pyramidWeight2D.continuousOn.fun_mul (hv.continuousOn.fun_mul hvxx)),
      intervalIntegral_swap_continuousOn (by norm_num) (by norm_num)
        (continuous_pyramidWeight2D.continuousOn.fun_mul (hvx.fun_pow 2)),
      ← intervalIntegral.integral_neg]
    refine integral_congr_Ioo (by norm_num) fun y hy ↦ ?_
    have hycc := Ioo_subset_Icc_self hy; have hbc_y := hbc.1 y (by simpa using hycc)
    rw [hfx (fun p ↦ v p * vxx p) y, hfx (fun p ↦ (vx p) ^ 2) y, ← mul_neg,
      integral_tentWeight1D_neg_mul_secondDeriv_eq_sq (continuousOn_slice_left hv.continuousOn hycc)
        (continuousOn_slice_left hvx hycc) (continuousOn_slice_left hvxx hycc)
        (fun x hx ↦ (hder x hx y hy).1) (fun x hx ↦ (hder x hx y hy).2.1)
        (by simpa using hbc_y.2) (by simpa using hbc_y.1)]
  have hy_eq : -(∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        pyramidWeight2D (x, y) * (v (x, y) * vyy (x, y))) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * (vy (x, y)) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr_Ioo (by norm_num) fun x hx ↦ ?_
    have hxcc := Ioo_subset_Icc_self hx; have hbc_x := hbc.2 x (by simpa using hxcc)
    rw [hfy (fun p ↦ v p * vyy p) x, hfy (fun p ↦ (vy p) ^ 2) x, ← mul_neg,
      integral_tentWeight1D_neg_mul_secondDeriv_eq_sq
        (continuousOn_slice_right hv.continuousOn hxcc) (continuousOn_slice_right hvy hxcc)
        (continuousOn_slice_right hvyy hxcc) (fun y hy ↦ (hder x hx y hy).2.2.1)
        (fun y hy ↦ (hder x hx y hy).2.2.2.1) (by simpa using hbc_x.2) (by simpa using hbc_x.1)]
  linarith

/-- **2D Pyramid-Weighted Poincaré Inequality**: every `C¹` function `v` on `[-1, 1]²` with zero
pyramid-weighted mean satisfies `∫∫ w v^2 ≤ (1 / 2) ∫∫ w |∇v|^2`. -/
theorem integral_pyramidWeight2D_sq_le_grad_sq {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hmean : ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * v (x, y) = 0) :
    ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * (v (x, y)) ^ 2 ≤
      (1 / 2) * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) *
        ((deriv (fun s ↦ v (s, y)) x) ^ 2 + (deriv (fun t ↦ v (x, t)) y) ^ 2) := by
  obtain ⟨vx, vy, hvx, hvy, hder⟩ :=
    exists_partials_of_contDiffOn_one (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1) hv
  have hgrad_eq : ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) *
      ((deriv (fun s ↦ v (s, y)) x) ^ 2 + (deriv (fun t ↦ v (x, t)) y) ^ 2) =
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
        pyramidWeight2D (x, y) * ((vx (x, y)) ^ 2 + (vy (x, y)) ^ 2) :=
    integral_integral_congr_Ioo (by norm_num) (by norm_num) fun x hx y hy ↦ by
      rw [(hder x hx y hy).2.2.1, (hder x hx y hy).2.2.2]
  rw [hgrad_eq, integral_weight2D_add (by norm_num) (by norm_num) pyramidWeight2D
      (fun p ↦ (vx p) ^ 2) (fun p ↦ (vy p) ^ 2) continuous_pyramidWeight2D.continuousOn
      (hvx.fun_pow 2) (hvy.fun_pow 2)]
  let vbar : ℝ → ℝ := fun x ↦ ∫ y in (-1 : ℝ)..1, tentWeight1D y * v (x, y)
  let vbar' : ℝ → ℝ := fun x ↦ ∫ y in (-1 : ℝ)..1, tentWeight1D y * vx (x, y)
  have hF_c := (continuous_tentWeight1D.comp continuous_fst).continuousOn.fun_mul
    (hv.continuousOn.comp continuous_swap.continuousOn
      (s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hFx_c := (continuous_tentWeight1D.comp continuous_fst).continuousOn.fun_mul
    (hvx.comp continuous_swap.continuousOn
      (s := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hvbar_c : ContinuousOn vbar (Icc (-1) 1) := continuousOn_paramIntegral (by norm_num) hF_c
  have hvbar'_c : ContinuousOn vbar' (Icc (-1) 1) := continuousOn_paramIntegral (by norm_num) hFx_c
  have hfact (g : ℝ × ℝ → ℝ) (x : ℝ) : ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * g (x, y) =
      tentWeight1D x * ∫ y in (-1 : ℝ)..1, tentWeight1D y * g (x, y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [pyramidWeight2D_def]; ring
  have h1D_x := integral_tentWeight1D_sq_le_deriv_sq hvbar_c hvbar'_c
    (fun x hx ↦ hasDerivAt_paramIntegral_Ioo (by norm_num) hF_c hFx_c
      (fun y hy s hs ↦ ((hder s hs y hy).1).const_mul (tentWeight1D y)) hx)
    (by simpa [vbar, hfact v] using hmean)
  have hfiber : ∀ x ∈ Ioo (-1 : ℝ) 1, ∫ y in (-1 : ℝ)..1, tentWeight1D y * (v (x, y)) ^ 2 ≤
      (vbar x) ^ 2 + (1 / 2) * ∫ y in (-1 : ℝ)..1, tentWeight1D y * (vy (x, y)) ^ 2 := fun x hx ↦ by
    have hvc := continuousOn_slice_right hv.continuousOn (Ioo_subset_Icc_self hx)
    have hpyth := integral_tentWeight1D_mul_sub_sq hvc (vbar x)
    have hzm : ∫ y in (-1 : ℝ)..1, tentWeight1D y * (v (x, y) - vbar x) = 0 := by
      rw [show (fun y ↦ tentWeight1D y * (v (x, y) - vbar x)) =
          fun y ↦ tentWeight1D y * v (x, y) - vbar x * tentWeight1D y from funext fun y ↦ by ring,
        intervalIntegral.integral_sub
          (iint_Icc (by norm_num) (continuous_tentWeight1D.continuousOn.fun_mul hvc))
          (iint_Icc (by norm_num)
            ((continuousOn_const (c := vbar x)).fun_mul continuous_tentWeight1D.continuousOn)),
        intervalIntegral.integral_const_mul, integral_tentWeight1D]; dsimp only [vbar]; ring
    have h1D_y := integral_tentWeight1D_sq_le_deriv_sq (f := fun y ↦ v (x, y) - vbar x)
      (hvc.fun_sub (continuousOn_const (c := vbar x)))
      (continuousOn_slice_right hvy (Ioo_subset_Icc_self hx))
      (fun y hy ↦ (hder x hx y hy).2.1.sub_const (vbar x)) hzm
    dsimp only [vbar] at hpyth h1D_y ⊢; linarith
  have hc2 {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1 ×ˢ Icc (-1) 1)) :=
    continuousOn_paramIntegral_right (by norm_num)
      (continuous_pyramidWeight2D.continuousOn.fun_mul (hf.fun_pow 2))
  have hstep1 : ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * (v (x, y)) ^ 2 ≤
      (∫ x in (-1 : ℝ)..1, tentWeight1D x * (vbar x) ^ 2) +
        (1 / 2) * ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1,
          pyramidWeight2D (x, y) * (vy (x, y)) ^ 2 := by
    have hi1 := iint_Icc (by norm_num)
      (continuous_tentWeight1D.continuousOn.fun_mul (hvbar_c.fun_pow 2))
    have hi2 := iint_Icc (by norm_num) ((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul (hc2 hvy))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (iint_Icc (by norm_num) (hc2 hv.continuousOn)) (hi1.add hi2) fun x hx ↦ ?_
    rw [hfact (fun p ↦ (v p) ^ 2) x, hfact (fun p ↦ (vy p) ^ 2) x]
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · simp
    rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · simp
    linarith [mul_le_mul_of_nonneg_left (hfiber x ⟨hx1, hx2⟩) (tentWeight1D_nonneg hx)]
  have hstep2 : ∫ x in (-1 : ℝ)..1, tentWeight1D x * (vbar' x) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, ∫ y in (-1 : ℝ)..1, pyramidWeight2D (x, y) * (vx (x, y)) ^ 2 :=
    intervalIntegral.integral_mono_on (by norm_num)
      (iint_Icc (by norm_num) (continuous_tentWeight1D.continuousOn.fun_mul (hvbar'_c.fun_pow 2)))
      (iint_Icc (by norm_num) (hc2 hvx)) fun x hx ↦ by
        rw [hfact (fun p ↦ (vx p) ^ 2) x]
        have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, tentWeight1D y * (vx (x, y) - vbar' x) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun y hy ↦
            mul_nonneg (tentWeight1D_nonneg hy) (sq_nonneg (vx (x, y) - vbar' x))
        have hexp := integral_tentWeight1D_mul_sub_sq (continuousOn_slice_right hvx hx) (vbar' x)
        dsimp only [vbar'] at hexp hnn
        exact mul_le_mul_of_nonneg_left (by linarith) (tentWeight1D_nonneg hx)
  linarith

end MidpointBCGreen2D

end FiniteElement
