module

public import PaperLib.Geometry.Riemannian.ComparisonFunction
public import PaperLib.Geometry.Riemannian.IndexForm

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Split Curvature Comparison Functions and Geodesic Index Form Bounds

Scalar comparison functions, 1D variational identities, concavity inequalities, and split
geodesic index form comparisons for Kähler and quaternionic Kähler manifolds:

* **Laplacian comparison function `F(k, r) = TauCeti.curvatureCotangent k r`**: scaling identity
  `2 * F(k, 2 r) = F(4 k, r)`, strict lower bound `√|k| < F(k, r)`, and upper bound
  `F(k, r) ≤ 1 / r + √|k|` for `k < 0, r > 0`.
* **Index comparison function `G(k, r) = TauCeti.indexComparison k r`**: unified definition
  `-2 k s_k(r / 2) / c_k(r / 2)`, piecewise forms, scaling identity `2 * G(k, 2 r) = G(4 k, r)`,
  uniform bound `0 ≤ G(k, r) < 2 √|k|`, 1D symmetric (`1`-to-`1`) and radial (`0`-to-`1`)
  variational identities, strict concavity of `k ↦ G(k, r)` on `(-∞, 0]`, and Kähler /
  quaternionic Kähler concavity improvements over pure Ricci comparison.
* **Geodesic index form split comparisons**: exact reduction of `geodesicIndexForm` on `f • V` for
  a unit parallel field `V`, and split variational comparison bounds for symmetric (`1`-to-`1`)
  and radial (`0`-to-`1`) test fields in Kähler (`1 + (2m - 2)`) and quaternionic Kähler
  (`3 + (4m - 4)`) frames.

## Main declarations

* `TauCeti.curvatureSine_four_mul`, `TauCeti.curvatureCosine_four_mul`,
  `TauCeti.two_mul_curvatureCotangent_two_mul`, `TauCeti.sqrt_abs_lt_curvatureCotangent`,
  `TauCeti.curvatureCotangent_le_inv_add_sqrt_abs`: scaling and negative-curvature bounds for `F`.
* `TauCeti.indexComparison`, `TauCeti.indexComparison_of_pos`, `TauCeti.indexComparison_zero_left`,
  `TauCeti.indexComparison_of_neg_abs`, `TauCeti.two_mul_indexComparison_two_mul`,
  `TauCeti.indexComparison_nonneg`, `TauCeti.indexComparison_lt_two_mul_sqrt_abs`:
  the index comparison function `G(k, r)` and its core identities and bounds.
* `TauCeti.indexModelFun`, `TauCeti.integral_indexModelFun_eq_indexComparison`,
  `TauCeti.radialModelFun`, `TauCeti.integral_radialModelFun_eq_curvatureCotangent`:
  1D symmetric and radial variational identities.
* `TauCeti.strictConcaveOn_indexComparison_Iic_zero`,
  `TauCeti.concaveOn_indexComparison_Iic_zero`,
  `TauCeti.kahler_indexComparison_le_ricci`, `TauCeti.quaternionic_indexComparison_le_ricci`:
  concavity of `k ↦ G(k, r)` on `(-∞, 0]` and Kähler / quaternionic Kähler improvements over pure
  Ricci comparison.
* `TauCeti.Manifold.geodesicIndexForm_smul_parallel_eq`,
  `TauCeti.Manifold.sum_geodesicIndexForm_smul_parallel_le`,
  `TauCeti.Manifold.kahler_split_geodesicIndexForm_le`,
  `TauCeti.Manifold.kahler_split_radial_geodesicIndexForm_le`,
  `TauCeti.Manifold.quaternionic_split_geodesicIndexForm_le`,
  `TauCeti.Manifold.quaternionic_split_radial_geodesicIndexForm_le`:
  split geodesic index form variational comparison theorems.
* `TauCeti.indexComparison_neg_one_two`, `TauCeti.indexComparison_one_pi_div_two`,
  `TauCeti.kahler_indexComparison_strict_lt_witness`: concrete evaluations and strict concavity
  witness.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Real Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

/-! ### 1. Scaling and negative-curvature bounds for `curvatureCotangent` (`F`) -/

section CotangentProperties

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Scaling identity for `curvatureSine`: `2 * s_{4k}(r) = s_k(2 r)` for all `k, r : ℝ`. -/
theorem curvatureSine_four_mul (k r : ℝ) :
    2 * curvatureSine (4 * k) r = curvatureSine k (2 * r) := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · have hsq : √(4 * k) = 2 * √k := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    rw [curvatureSine_of_pos (by linarith), curvatureSine_of_pos hk, hsq,
      show 2 * √k * r = √k * (2 * r) by ring]
    field_simp [(Real.sqrt_pos.mpr hk).ne']
  · simp
  · have hsq : √(-(4 * k)) = 2 * √(-k) := by
      rw [show -(4 * k) = 4 * (-k) by ring, Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    rw [curvatureSine_of_neg (by linarith), curvatureSine_of_neg hk, hsq,
      show 2 * √(-k) * r = √(-k) * (2 * r) by ring]
    field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne']

/-- Scaling identity for `curvatureCosine`: `c_{4k}(r) = c_k(2 r)` for all `k, r : ℝ`. -/
theorem curvatureCosine_four_mul (k r : ℝ) :
    curvatureCosine (4 * k) r = curvatureCosine k (2 * r) := by
  rcases lt_trichotomy 0 k with hk | rfl | hk
  · have hsq : √(4 * k) = 2 * √k := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    rw [curvatureCosine_of_pos (by linarith), curvatureCosine_of_pos hk, hsq]
    congr 1; ring
  · simp
  · have hsq : √(-(4 * k)) = 2 * √(-k) := by
      rw [show -(4 * k) = 4 * (-k) by ring, Real.sqrt_mul (by norm_num), sqrt_four_eq_two]
    rw [curvatureCosine_of_neg (by linarith), curvatureCosine_of_neg hk, hsq]
    congr 1; ring

/-- **Laplacian comparison scaling identity**: `2 * F(k, 2 r) = F(4 k, r)` for all `k, r : ℝ`. -/
theorem two_mul_curvatureCotangent_two_mul (k r : ℝ) :
    2 * curvatureCotangent k (2 * r) = curvatureCotangent (4 * k) r := by
  rw [curvatureCotangent_def, curvatureCotangent_def, ← curvatureCosine_four_mul,
    ← curvatureSine_four_mul]
  by_cases hs : curvatureSine (4 * k) r = 0
  · simp [hs]
  · field_simp [hs]

/-- Negative-curvature formula for `curvatureCotangent` written with `|k|`. -/
theorem curvatureCotangent_of_neg_abs {k : ℝ} (hk : k < 0) (r : ℝ) :
    curvatureCotangent k r = √|k| * (Real.cosh (√|k| * r) / Real.sinh (√|k| * r)) := by
  rw [curvatureCotangent_of_neg hk, abs_of_neg hk]

/-- Strict lower bound `√|k| < F(k, r)` for negative curvature `k < 0` and positive radius `r > 0`.
-/
theorem sqrt_abs_lt_curvatureCotangent {k r : ℝ} (hk : k < 0) (hr : 0 < r) :
    √|k| < curvatureCotangent k r := by
  rw [curvatureCotangent_of_neg_abs hk]
  have hs : 0 < √|k| := Real.sqrt_pos.mpr (abs_pos.mpr hk.ne)
  have hsinh_pos : 0 < Real.sinh (√|k| * r) := Real.sinh_pos_iff.mpr (mul_pos hs hr)
  have hlt : Real.sinh (√|k| * r) < Real.cosh (√|k| * r) := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(√|k| * r))]
  linarith [mul_lt_mul_of_pos_left ((one_lt_div hsinh_pos).mpr hlt) hs]

/-- Upper bound `F(k, r) ≤ 1 / r + √|k|` for negative curvature `k < 0` and positive radius `r > 0`.
-/
theorem curvatureCotangent_le_inv_add_sqrt_abs {k r : ℝ} (hk : k < 0) (hr : 0 < r) :
    curvatureCotangent k r ≤ 1 / r + √|k| := by
  rw [curvatureCotangent_of_neg_abs hk]
  set u := √|k|
  have hu : 0 < u := Real.sqrt_pos.mpr (abs_pos.mpr hk.ne)
  set x := u * r
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (mul_pos hu hr)
  have hexp : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp (2 * x)
  have hstep : x * (Real.cosh x - Real.sinh x) ≤ Real.sinh x := by
    have hdiff : Real.cosh x - Real.sinh x = Real.exp (-x) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hsinh_exp : Real.sinh x = Real.exp (-x) * (Real.exp (2 * x) - 1) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show -x + 2 * x = x by ring]
    rw [hdiff, hsinh_exp]
    nlinarith [Real.exp_pos (-x)]
  rw [div_add' _ _ _ hr.ne', mul_div_assoc', div_le_div_iff₀ hsinh_pos hr]
  nlinarith

end CotangentProperties

/-! ### 2. The index comparison function `indexComparison` (`G(k, r)`) -/

section IndexComparison

/-- The **index comparison function** `G(k, r) = -2 k s_k(r / 2) / c_k(r / 2)`:
equals `-2 √k tan(√k r / 2)` for `k > 0`, `0` for `k = 0`, and `2 √|k| tanh(√|k| r / 2)` for
`k < 0`. -/
@[expose] def indexComparison (k r : ℝ) : ℝ :=
  -2 * k * curvatureSine k (r / 2) / curvatureCosine k (r / 2)

/-- Defining formula for `indexComparison`. -/
theorem indexComparison_def (k r : ℝ) :
    indexComparison k r = -2 * k * curvatureSine k (r / 2) / curvatureCosine k (r / 2) := rfl

@[simp, grind =] theorem indexComparison_zero_left (r : ℝ) : indexComparison 0 r = 0 := by
  simp [indexComparison_def]

@[simp, grind =] theorem indexComparison_zero_right (k : ℝ) : indexComparison k 0 = 0 := by
  simp [indexComparison_def]

@[simp] theorem indexComparison_neg_right (k r : ℝ) :
    indexComparison k (-r) = -indexComparison k r := by
  rw [indexComparison_def, indexComparison_def, neg_div, curvatureSine_neg, curvatureCosine_neg]
  ring

/-- Positive-curvature closed form: `G(k, r) = -2 √k tan(√k r / 2)` for `k > 0`. -/
theorem indexComparison_of_pos {k : ℝ} (hk : 0 < k) (r : ℝ) :
    indexComparison k r = -2 * √k * Real.tan (√k * r / 2) := by
  rw [indexComparison_def, curvatureSine_of_pos hk, curvatureCosine_of_pos hk,
    Real.tan_eq_sin_div_cos, show √k * (r / 2) = √k * r / 2 by ring]
  have hne : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsq : √k ^ 2 = k := Real.sq_sqrt hk.le
  by_cases hcos : Real.cos (√k * r / 2) = 0
  · simp [hcos]
  · field_simp [hne, hcos]
    rw [hsq]

/-- Negative-curvature closed form: `G(k, r) = 2 √(-k) tanh(√(-k) r / 2)` for `k < 0`. -/
theorem indexComparison_of_neg {k : ℝ} (hk : k < 0) (r : ℝ) :
    indexComparison k r = 2 * √(-k) * Real.tanh (√(-k) * r / 2) := by
  rw [indexComparison_def, curvatureSine_of_neg hk, curvatureCosine_of_neg hk,
    Real.tanh_eq_sinh_div_cosh, show √(-k) * (r / 2) = √(-k) * r / 2 by ring]
  have hne : √(-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
  have hsq : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.mpr hk.le)
  have hcosh : Real.cosh (√(-k) * r / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hne, hcosh]
  linear_combination -Real.sinh (√(-k) * r / 2) * hsq

/-- Negative-curvature closed form written with `|k|`:
`G(k, r) = 2 √|k| tanh(√|k| r / 2)` for `k < 0`. -/
theorem indexComparison_of_neg_abs {k : ℝ} (hk : k < 0) (r : ℝ) :
    indexComparison k r = 2 * √|k| * Real.tanh (√|k| * r / 2) := by
  rw [indexComparison_of_neg hk, abs_of_neg hk]

/-- **Index comparison scaling identity**: `2 * G(k, 2 r) = G(4 k, r)` for all `k, r : ℝ`. -/
theorem two_mul_indexComparison_two_mul (k r : ℝ) :
    2 * indexComparison k (2 * r) = indexComparison (4 * k) r := by
  have hc : curvatureCosine (4 * k) (r / 2) = curvatureCosine k r := by
    simpa [show 2 * (r / 2) = r by ring] using curvatureCosine_four_mul k (r / 2)
  have hs : 2 * curvatureSine (4 * k) (r / 2) = curvatureSine k r := by
    simpa [show 2 * (r / 2) = r by ring] using curvatureSine_four_mul k (r / 2)
  rw [indexComparison_def, indexComparison_def, mul_div_cancel_left₀ r (by norm_num : (2 : ℝ) ≠ 0),
    hc, ← hs]
  ring

/-- Nonnegativity of `indexComparison k r` for `k ≤ 0` and `r ≥ 0`. -/
theorem indexComparison_nonneg {k r : ℝ} (hk : k ≤ 0) (hr : 0 ≤ r) :
    0 ≤ indexComparison k r := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · simp
  · rw [indexComparison_of_neg hk_lt, Real.tanh_eq_sinh_div_cosh]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le)

/-- Strict positivity of `indexComparison k r` for `k < 0` and `r > 0`. -/
theorem indexComparison_pos {k r : ℝ} (hk : k < 0) (hr : 0 < r) :
    0 < indexComparison k r := by
  rw [indexComparison_of_neg hk, Real.tanh_eq_sinh_div_cosh]
  have hs : 0 < √(-k) := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  exact mul_pos (mul_pos (by norm_num) hs)
    (div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _))

/-- Strict uniform upper bound `G(k, r) < 2 √|k|` for `k < 0` and every `r : ℝ`. -/
theorem indexComparison_lt_two_mul_sqrt_abs {k : ℝ} (hk : k < 0) (r : ℝ) :
    indexComparison k r < 2 * √|k| := by
  rw [indexComparison_of_neg_abs hk, Real.tanh_eq_sinh_div_cosh]
  have hs : 0 < √|k| := Real.sqrt_pos.mpr (abs_pos.mpr hk.ne)
  have hlt : Real.sinh (√|k| * r / 2) < Real.cosh (√|k| * r / 2) := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(√|k| * r / 2))]
  linarith [mul_lt_mul_of_pos_left ((div_lt_one (Real.cosh_pos _)).mpr hlt)
    (mul_pos (by norm_num : (0 : ℝ) < 2) hs)]

/-- Uniform upper bound `G(k, r) ≤ 2 √|k|` for `k ≤ 0` and every `r : ℝ`. -/
theorem indexComparison_le_two_mul_sqrt_abs {k : ℝ} (hk : k ≤ 0) (r : ℝ) :
    indexComparison k r ≤ 2 * √|k| := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · simp
  · exact (indexComparison_lt_two_mul_sqrt_abs hk_lt r).le

end IndexComparison

/-! ### 3. 1D variational identities for symmetric and radial model functions -/

section VariationalIdentities

/-- Symmetric (`1`-to-`1`) 1D model test function `f(t) = c_k(t - r / 2) / c_k(r / 2)`. -/
@[expose] def indexModelFun (k r t : ℝ) : ℝ :=
  curvatureCosine k (t - r / 2) / curvatureCosine k (r / 2)

/-- Defining formula for `indexModelFun`. -/
theorem indexModelFun_def (k r t : ℝ) :
    indexModelFun k r t = curvatureCosine k (t - r / 2) / curvatureCosine k (r / 2) := rfl

/-- Initial value `indexModelFun k r 0 = 1` whenever `c_k(r / 2) ≠ 0`. -/
theorem indexModelFun_zero {k r : ℝ} (hc : curvatureCosine k (r / 2) ≠ 0) :
    indexModelFun k r 0 = 1 := by
  rw [indexModelFun_def, zero_sub, curvatureCosine_neg, div_self hc]

/-- Terminal value `indexModelFun k r r = 1` whenever `c_k(r / 2) ≠ 0`. -/
theorem indexModelFun_right {k r : ℝ} (hc : curvatureCosine k (r / 2) ≠ 0) :
    indexModelFun k r r = 1 := by
  rw [indexModelFun_def, show r - r / 2 = r / 2 by ring, div_self hc]

/-- `indexModelFun k r` is smooth (`C^∞`) in `t`. -/
theorem contDiff_indexModelFun (k r : ℝ) : ContDiff ℝ ∞ (indexModelFun k r) :=
  ((contDiff_curvatureCosine k).comp (contDiff_id.sub contDiff_const)).div_const _

/-- Derivative of `indexModelFun k r`: `f'(t) = -k s_k(t - r / 2) / c_k(r / 2)`. -/
theorem hasDerivAt_indexModelFun (k r t : ℝ) :
    HasDerivAt (indexModelFun k r)
      (-k * curvatureSine k (t - r / 2) / curvatureCosine k (r / 2)) t := by
  have h1 := ((hasDerivAt_curvatureCosine k (t - r / 2)).comp t
    ((hasDerivAt_id' t).sub_const (r / 2))).div_const (curvatureCosine k (r / 2))
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- **1D symmetric variational identity**: whenever `c_k(r / 2) ≠ 0`,
`∫ t in 0..r, (deriv (indexModelFun k r) t ^ 2 - k * indexModelFun k r t ^ 2) = G(k, r)`. -/
theorem integral_indexModelFun_eq_indexComparison {k r : ℝ} (hc : curvatureCosine k (r / 2) ≠ 0) :
    ∫ t in (0 : ℝ)..r, (deriv (indexModelFun k r) t ^ 2 - k * indexModelFun k r t ^ 2) =
      indexComparison k r := by
  let f := indexModelFun k r
  let f' : ℝ → ℝ := fun t ↦ -k * curvatureSine k (t - r / 2) / curvatureCosine k (r / 2)
  have hf'_eq : ∀ t, deriv (indexModelFun k r) t = f' t :=
    fun t ↦ (hasDerivAt_indexModelFun k r t).deriv
  have hprim : ∀ t : ℝ, HasDerivAt (fun s ↦ f s * f' s) (f' t ^ 2 - k * f t ^ 2) t := by
    intro t
    have hdf : HasDerivAt f (f' t) t := hasDerivAt_indexModelFun k r t
    have hdf' : HasDerivAt f' (-k * f t) t := by
      have hdiv := (((hasDerivAt_curvatureSine k (t - r / 2)).comp t
        ((hasDerivAt_id' t).sub_const (r / 2))).const_mul (-k)).div_const
        (curvatureCosine k (r / 2))
      refine hdiv.congr_deriv ?_
      dsimp only [f]; rw [indexModelFun_def]; ring
    exact (hdf.mul hdf').congr_deriv (by ring)
  have hcont : Continuous (fun t ↦ f' t ^ 2 - k * f t ^ 2) :=
    (((continuous_const.mul ((contDiff_curvatureSine k).continuous.comp
      (continuous_id.sub continuous_const))).div_const _).pow 2).sub
      (continuous_const.mul ((contDiff_indexModelFun k r).continuous.pow 2))
  simp_rw [hf'_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (hcont.intervalIntegrable 0 r)]
  dsimp only [f, f']
  rw [indexModelFun_right hc, indexModelFun_zero hc, one_mul, one_mul,
    show r - r / 2 = r / 2 by ring, zero_sub, curvatureSine_neg, indexComparison_def]
  ring

/-- Radial (`0`-to-`1`) 1D model test function `g(t) = s_k(t) / s_k(r)`. -/
@[expose] def radialModelFun (k r t : ℝ) : ℝ :=
  curvatureSine k t / curvatureSine k r

/-- Defining formula for `radialModelFun`. -/
theorem radialModelFun_def (k r t : ℝ) :
    radialModelFun k r t = curvatureSine k t / curvatureSine k r := rfl

@[simp] theorem radialModelFun_zero (k r : ℝ) : radialModelFun k r 0 = 0 := by
  simp [radialModelFun_def]

/-- Terminal value `radialModelFun k r r = 1` whenever `s_k(r) ≠ 0`. -/
theorem radialModelFun_right {k r : ℝ} (hs : curvatureSine k r ≠ 0) :
    radialModelFun k r r = 1 := by
  rw [radialModelFun_def, div_self hs]

/-- `radialModelFun k r` is smooth (`C^∞`) in `t`. -/
theorem contDiff_radialModelFun (k r : ℝ) : ContDiff ℝ ∞ (radialModelFun k r) :=
  (contDiff_curvatureSine k).div_const _

/-- Derivative of `radialModelFun k r`: `g'(t) = c_k(t) / s_k(r)`. -/
theorem hasDerivAt_radialModelFun (k r t : ℝ) :
    HasDerivAt (radialModelFun k r) (curvatureCosine k t / curvatureSine k r) t :=
  (hasDerivAt_curvatureSine k t).div_const (curvatureSine k r)

/-- **1D radial variational identity**: whenever `s_k(r) ≠ 0`,
`∫ t in 0..r, (deriv (radialModelFun k r) t ^ 2 - k * radialModelFun k r t ^ 2) = F(k, r)`. -/
theorem integral_radialModelFun_eq_curvatureCotangent {k r : ℝ} (hs : curvatureSine k r ≠ 0) :
    ∫ t in (0 : ℝ)..r, (deriv (radialModelFun k r) t ^ 2 - k * radialModelFun k r t ^ 2) =
      curvatureCotangent k r := by
  let g := radialModelFun k r
  let g' : ℝ → ℝ := fun t ↦ curvatureCosine k t / curvatureSine k r
  have hg'_eq : ∀ t, deriv (radialModelFun k r) t = g' t :=
    fun t ↦ (hasDerivAt_radialModelFun k r t).deriv
  have hprim : ∀ t : ℝ, HasDerivAt (fun s ↦ g s * g' s) (g' t ^ 2 - k * g t ^ 2) t := by
    intro t
    have hdg' : HasDerivAt g' (-k * g t) t :=
      ((hasDerivAt_curvatureCosine k t).div_const (curvatureSine k r)).congr_deriv
        (by dsimp only [g]; rw [radialModelFun_def]; ring)
    exact ((hasDerivAt_radialModelFun k r t).mul hdg').congr_deriv (by ring)
  have hcont : Continuous (fun t ↦ g' t ^ 2 - k * g t ^ 2) :=
    (((contDiff_curvatureCosine k).continuous.div_const _).pow 2).sub
      (continuous_const.mul ((contDiff_radialModelFun k r).continuous.pow 2))
  simp_rw [hg'_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (hcont.intervalIntegrable 0 r)]
  dsimp only [g, g']
  rw [radialModelFun_right hs, radialModelFun_zero, one_mul, zero_mul, sub_zero,
    curvatureCotangent_def]

end VariationalIdentities

/-! ### 4. Concavity of `k ↦ G(k, r)` on `(-∞, 0]` and Ricci comparison improvements -/

section Concavity

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  have he : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hpos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.cosh_eq, Real.exp_neg]
  have hmul : 2 * Real.exp x < Real.exp x * Real.exp x + 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr he)]
  have hdiv : 2 < Real.exp x + (Real.exp x)⁻¹ := by
    have := (lt_div_iff₀ hpos).mpr hmul
    rw [add_div, mul_div_cancel_right₀ _ hpos.ne', one_div] at this
    exact this
  linarith

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have h : StrictMonoOn (fun t : ℝ ↦ Real.sinh t - t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [one_lt_cosh_of_pos ht]
  have hlt := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [Real.sinh_zero, sub_self] at hlt
  linarith

/-- Continuity of `k ↦ indexComparison k r` on `Set.Iic 0` for every `r : ℝ`. -/
theorem continuousOn_indexComparison_Iic_zero (r : ℝ) :
    ContinuousOn (fun k ↦ indexComparison k r) (Set.Iic 0) := by
  let g : ℝ → ℝ := fun k ↦ 2 * √(-k) * (Real.sinh (√(-k) * r / 2) / Real.cosh (√(-k) * r / 2))
  have hg_cont : Continuous g := by
    have hsq : Continuous (fun k : ℝ ↦ √(-k)) := Real.continuous_sqrt.comp continuous_neg
    exact (continuous_const.mul hsq).mul
      ((Real.continuous_sinh.comp ((hsq.mul continuous_const).div_const 2)).div
        (Real.continuous_cosh.comp ((hsq.mul continuous_const).div_const 2))
        fun k ↦ (Real.cosh_pos _).ne')
  refine hg_cont.continuousOn.congr fun k hk ↦ ?_
  rcases hk.eq_or_lt with rfl | hk_lt
  · simp [g]
  · rw [indexComparison_of_neg hk_lt, Real.tanh_eq_sinh_div_cosh]

private lemma hasDerivAt_indexComparison_neg {k : ℝ} (hk : k < 0) (r : ℝ) :
    HasDerivAt (fun s ↦ indexComparison s r)
      (-(Real.sinh (√(-k) * (r / 2)) / (√(-k) * Real.cosh (√(-k) * (r / 2))) +
        (r / 2) / Real.cosh (√(-k) * (r / 2)) ^ 2)) k := by
  have hneg : -k ≠ 0 := (neg_pos.mpr hk).ne'
  have hu_ne : √(-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
  have hc_ne : Real.cosh (√(-k) * (r / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(-s)) (-(2 * √(-k))⁻¹) k :=
    ((Real.hasDerivAt_sqrt hneg).comp k (hasDerivAt_neg k)).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ √(-s) * (r / 2)) (-(2 * √(-k))⁻¹ * (r / 2)) k :=
    hsqrt.mul_const (r / 2)
  have hsinh := (Real.hasDerivAt_sinh _).comp k harg
  have hcosh := (Real.hasDerivAt_cosh _).comp k harg
  have hq := ((hsqrt.const_mul 2).mul hsinh).div hcosh hc_ne
  have hev : (fun s ↦ indexComparison s r) =ᶠ[𝓝 k]
      (fun s ↦ 2 * √(-s) * Real.sinh (√(-s) * (r / 2)) / Real.cosh (√(-s) * (r / 2))) := by
    filter_upwards [Iio_mem_nhds hk] with s hs
    rw [indexComparison_of_neg hs, Real.tanh_eq_sinh_div_cosh, mul_div_assoc]
    ring
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply]
  have hcs := Real.cosh_sq_sub_sinh_sq (√(-k) * r / 2)
  field_simp [hu_ne, hc_ne]
  linear_combination -(√(-k) * r) * hcs

private lemma hasDerivAt_deriv_indexComparison_neg {k : ℝ} (hk : k < 0) (r : ℝ) :
    HasDerivAt (deriv fun s ↦ indexComparison s r)
      ((√(-k) * (r / 2) * Real.cosh (√(-k) * (r / 2)) -
          Real.sinh (√(-k) * (r / 2)) * Real.cosh (√(-k) * (r / 2)) ^ 2 -
          2 * (√(-k) * (r / 2)) ^ 2 * Real.sinh (√(-k) * (r / 2))) /
        (2 * √(-k) ^ 3 * Real.cosh (√(-k) * (r / 2)) ^ 3)) k := by
  have hneg : -k ≠ 0 := (neg_pos.mpr hk).ne'
  have hu_ne : √(-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hk)).ne'
  have hc_ne : Real.cosh (√(-k) * (r / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(-s)) (-(2 * √(-k))⁻¹) k :=
    ((Real.hasDerivAt_sqrt hneg).comp k (hasDerivAt_neg k)).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ √(-s) * (r / 2)) (-(2 * √(-k))⁻¹ * (r / 2)) k :=
    hsqrt.mul_const (r / 2)
  have hsinh := (Real.hasDerivAt_sinh _).comp k harg
  have hcosh := (Real.hasDerivAt_cosh _).comp k harg
  have ht1 := hsinh.div (hsqrt.mul hcosh) (mul_ne_zero hu_ne hc_ne)
  have ht2 := (hasDerivAt_const k (r / 2)).div (hcosh.pow 2) (pow_ne_zero 2 hc_ne)
  have hev : (deriv fun s ↦ indexComparison s r) =ᶠ[𝓝 k]
      (fun s ↦ -(Real.sinh (√(-s) * (r / 2)) / (√(-s) * Real.cosh (√(-s) * (r / 2))) +
        (r / 2) / Real.cosh (√(-s) * (r / 2)) ^ 2)) := by
    filter_upwards [Iio_mem_nhds hk] with s hs
    exact (hasDerivAt_indexComparison_neg hs r).deriv
  refine ((ht1.add ht2).neg.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
  have hcs := Real.cosh_sq_sub_sinh_sq (√(-k) * r / 2)
  field_simp [hu_ne, hc_ne]
  linear_combination (√(-k) * r * Real.cosh (√(-k) * r / 2) ^ 2) * hcs

/-- **Strict concavity of `k ↦ G(k, r)` on `(-∞, 0]`** for every positive distance `r > 0`. -/
theorem strictConcaveOn_indexComparison_Iic_zero {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Set.Iic 0) (fun k ↦ indexComparison k r) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Iic 0)
    (continuousOn_indexComparison_Iic_zero r) fun k hk ↦ ?_
  rw [interior_Iic] at hk
  change deriv (deriv fun s ↦ indexComparison s r) k < 0
  rw [(hasDerivAt_deriv_indexComparison_neg hk r).deriv]
  set u := √(-k)
  have hu : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  set x := u * (r / 2)
  have hx : 0 < x := mul_pos hu (half_pos hr)
  have hdenom : 0 < 2 * u ^ 3 * Real.cosh x ^ 3 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hu 3)) (pow_pos (Real.cosh_pos x) 3)
  rw [div_neg_iff]
  right
  refine ⟨?_, hdenom⟩
  have h1 : x < Real.sinh x := lt_sinh_of_pos hx
  have h2 : 1 < Real.cosh x := one_lt_cosh_of_pos hx
  have h3 : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have h4 : 0 < Real.cosh x := Real.cosh_pos x
  have hxc : x * Real.cosh x < Real.sinh x * Real.cosh x := mul_lt_mul_of_pos_right h1 h4
  have hsc : Real.sinh x * Real.cosh x < Real.sinh x * Real.cosh x ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left h2 (mul_pos h3 h4)]
  have hsq : 0 < 2 * x ^ 2 * Real.sinh x := by positivity
  linarith

/-- Strict concavity of `k ↦ G(k, r)` on `(-∞, 0)` for `r > 0`. -/
theorem strictConcaveOn_indexComparison_Iio_zero {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Set.Iio 0) (fun k ↦ indexComparison k r) :=
  (strictConcaveOn_indexComparison_Iic_zero hr).subset Set.Iio_subset_Iic_self (convex_Iio 0)

/-- **Concavity of `k ↦ G(k, r)` on `(-∞, 0]`** for every `r ≥ 0`. -/
theorem concaveOn_indexComparison_Iic_zero {r : ℝ} (hr : 0 ≤ r) :
    ConcaveOn ℝ (Set.Iic 0) (fun k ↦ indexComparison k r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [indexComparison_zero_right]; exact concaveOn_const 0 (convex_Iic 0)
  · exact (strictConcaveOn_indexComparison_Iic_zero hr_pos).concaveOn

/-- **Kähler concavity improvement over pure Ricci comparison**:
for `n ≥ 1`, `k₁ ≤ 0`, `k₂ ≤ 0`, and `r ≥ 0`,
`(2n - 2) G(k₂, r) + 2 G(k₁, 2 r) ≤ (2n - 1) G((4 k₁ + (2n - 2) k₂) / (2n - 1), r)`. -/
theorem kahler_indexComparison_le_ricci {n : ℕ} (hn : 1 ≤ n) {k₁ k₂ r : ℝ}
    (hk₁ : k₁ ≤ 0) (hk₂ : k₂ ≤ 0) (hr : 0 ≤ r) :
    (2 * (n : ℝ) - 2) * indexComparison k₂ r + 2 * indexComparison k₁ (2 * r) ≤
      (2 * (n : ℝ) - 1) *
        indexComparison ((4 * k₁ + (2 * (n : ℝ) - 2) * k₂) / (2 * (n : ℝ) - 1)) r := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hnum_nn : 0 ≤ 2 * (n : ℝ) - 2 := by linarith
  have ha : 0 ≤ 1 / (2 * (n : ℝ) - 1) := by positivity
  have hb : 0 ≤ (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) := div_nonneg hnum_nn hden_pos.le
  have hab : 1 / (2 * (n : ℝ) - 1) + (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) = 1 := by
    field_simp [hden_pos.ne']; ring
  have hconc := (concaveOn_indexComparison_Iic_zero hr).2
    (Set.mem_Iic.mpr (by linarith : 4 * k₁ ≤ 0)) hk₂ ha hb hab
  have harg : (1 / (2 * (n : ℝ) - 1)) • (4 * k₁) +
      ((2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1)) • k₂ =
      (4 * k₁ + (2 * (n : ℝ) - 2) * k₂) / (2 * (n : ℝ) - 1) := by
    simp only [smul_eq_mul]; field_simp [hden_pos.ne']
  rw [harg] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hden_pos.le
  rw [two_mul_indexComparison_two_mul]
  simp only [smul_eq_mul] at hmul
  have hsimp : (2 * (n : ℝ) - 1) *
      (1 / (2 * (n : ℝ) - 1) * indexComparison (4 * k₁) r +
        (2 * (n : ℝ) - 2) / (2 * (n : ℝ) - 1) * indexComparison k₂ r) =
      (2 * (n : ℝ) - 2) * indexComparison k₂ r + indexComparison (4 * k₁) r := by
    field_simp [hden_pos.ne']; ring
  linarith

/-- **Quaternionic Kähler concavity improvement over pure Ricci comparison**:
for `n ≥ 1`, `k₁ ≤ 0`, `k₂ ≤ 0`, and `r ≥ 0`,
`(4n - 4) G(k₂, r) + 6 G(k₁, 2 r) ≤ (4n - 1) G((12 k₁ + (4n - 4) k₂) / (4n - 1), r)`. -/
theorem quaternionic_indexComparison_le_ricci {n : ℕ} (hn : 1 ≤ n) {k₁ k₂ r : ℝ}
    (hk₁ : k₁ ≤ 0) (hk₂ : k₂ ≤ 0) (hr : 0 ≤ r) :
    (4 * (n : ℝ) - 4) * indexComparison k₂ r + 6 * indexComparison k₁ (2 * r) ≤
      (4 * (n : ℝ) - 1) *
        indexComparison ((12 * k₁ + (4 * (n : ℝ) - 4) * k₂) / (4 * (n : ℝ) - 1)) r := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 4 * (n : ℝ) - 1 := by linarith
  have hnum_nn : 0 ≤ 4 * (n : ℝ) - 4 := by linarith
  have ha : 0 ≤ 3 / (4 * (n : ℝ) - 1) := by positivity
  have hb : 0 ≤ (4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1) := div_nonneg hnum_nn hden_pos.le
  have hab : 3 / (4 * (n : ℝ) - 1) + (4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1) = 1 := by
    field_simp [hden_pos.ne']; ring
  have hconc := (concaveOn_indexComparison_Iic_zero hr).2
    (Set.mem_Iic.mpr (by linarith : 4 * k₁ ≤ 0)) hk₂ ha hb hab
  have harg : (3 / (4 * (n : ℝ) - 1)) • (4 * k₁) +
      ((4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1)) • k₂ =
      (12 * k₁ + (4 * (n : ℝ) - 4) * k₂) / (4 * (n : ℝ) - 1) := by
    simp only [smul_eq_mul]; field_simp [hden_pos.ne']; ring
  rw [harg] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hden_pos.le
  have hscale : 6 * indexComparison k₁ (2 * r) = 3 * indexComparison (4 * k₁) r := by
    rw [← two_mul_indexComparison_two_mul]; ring
  rw [hscale]
  simp only [smul_eq_mul] at hmul
  have hsimp : (4 * (n : ℝ) - 1) *
      (3 / (4 * (n : ℝ) - 1) * indexComparison (4 * k₁) r +
        (4 * (n : ℝ) - 4) / (4 * (n : ℝ) - 1) * indexComparison k₂ r) =
      (4 * (n : ℝ) - 4) * indexComparison k₂ r + 3 * indexComparison (4 * k₁) r := by
    field_simp [hden_pos.ne']; ring
  linarith

end Concavity

/-! ### 5. Geodesic index form variational comparison for split curvature bounds -/

namespace Manifold

section GeodesicIndexComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Index form along a unit parallel field**: for a unit parallel `C¹` tangent field `V` along
`γ` on `[0, r]` (`0 ≤ r`) and a differentiable scalar function `f : ℝ → ℝ`,
`I_{0, r}^γ(f • V, f • V) = ∫ t in 0..r, (deriv f t ^ 2 - f t ^ 2 * ⟪R(V t, γ' t)(γ' t), V t⟫)`.
-/
theorem geodesicIndexForm_smul_parallel_eq {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {r : ℝ} (hr : 0 ≤ r)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc 0 r))
    (hV_par : ∀ t ∈ Icc 0 r, alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 r) t = 0)
    (hV_unit : ∀ t ∈ Icc 0 r, ‖V t‖ = 1) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    geodesicIndexForm I γ (fun t ↦ f t • V t) (fun t ↦ f t • V t) 0 r =
      ∫ t in (0 : ℝ)..r,
        (deriv f t ^ 2 -
          f t ^ 2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
            (curveVelocityWithin I γ (Icc 0 r) t)
            (curveVelocityWithin I γ (Icc 0 r) t)) (V t)) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have hu : UniqueDiffOn ℝ (Icc 0 r) := uniqueDiffOn_Icc hr_pos
    rw [geodesicIndexForm_def, uIcc_of_le hr]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hr] at ht
    have hcoord : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc 0 r) t :=
      differentiableWithinAt_sectionCoord γ V ((hV t ht).mdifferentiableWithinAt one_ne_zero)
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hderiv_eq : derivWithin f (Icc 0 r) t = deriv f t :=
      (hf t).hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht)
    rw [alongCurveWithin_smul (leviCivitaConnection I M) γ V f (Icc 0 r)
        (hf t).differentiableWithinAt hcoord,
      hderiv_eq, hV_par t ht, smul_zero, add_zero, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hV_unit t ht, one_pow, mul_one, ← sq,
      map_smul, LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring

/-- **Summed index form comparison over parallel unit fields**: if `V_0, ..., V_{d-1}` are unit
parallel `C¹` fields along `γ` on `[0, r]` (`0 ≤ r`) whose curvature trace satisfies
`d * κ ≤ ∑ j, ⟪R(V_j t, γ' t)(γ' t), V_j t⟫`, then for any `C¹` scalar test function `f`,
`∑ j, I_{0, r}^γ(f • V_j, f • V_j) ≤ d * ∫ t in 0..r, (deriv f t ^ 2 - κ * f t ^ 2)`. -/
theorem sum_geodesicIndexForm_smul_parallel_le {d : ℕ} {γ : ℝ → M}
    {V : Fin d → ∀ t, TangentSpace I (γ t)} {r κ : ℝ} (hr : 0 ≤ r)
    (hV : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V j t)) (Icc 0 r))
    (hV_par : ∀ j, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (V j) (Icc 0 r) t = 0)
    (hV_unit : ∀ j, ∀ t ∈ Icc 0 r, ‖V j t‖ = 1)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r))
    (hcurv : ∀ t ∈ Icc 0 r, (d : ℝ) * κ ≤ ∑ j : Fin d,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (V j t))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∑ j : Fin d, geodesicIndexForm I γ (fun t ↦ f t • V j t) (fun t ↦ f t • V j t) 0 r ≤
      (d : ℝ) * ∫ t in (0 : ℝ)..r, (deriv f t ^ 2 - κ * f t ^ 2) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · have hu : UniqueDiffOn ℝ (Icc 0 r) := uniqueDiffOn_Icc hr_pos
    have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
    have hf_cont : Continuous f := hf.continuous
    have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
    have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 r) t)) (Icc 0 r) :=
      (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by norm_num) hu.uniqueMDiffOn).congr
        fun t _ ↦ (curveVelocityLiftWithin_apply γ (Icc 0 r) t).symm
    have hint_j : ∀ j : Fin d, IntervalIntegrable
        (fun t ↦ deriv f t ^ 2 - f t ^ 2 *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
            (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (V j t))
        volume 0 r := fun j ↦ by
      have hR := contMDiffOn_curvatureTensor_sectionAlong (leviCivitaConnection I M) (n := 0)
        ((hV j).of_le (by norm_num)) hvel hvel
      have hinner := continuousOn_inner_sectionAlong hR.continuousOn (hV j).continuousOn
      exact ((hdf_cont.pow 2).continuousOn.sub
        ((hf_cont.pow 2).continuousOn.mul hinner)).intervalIntegrable_of_Icc hr
    have hint_sum : IntervalIntegrable (fun t ↦ ∑ j : Fin d, (deriv f t ^ 2 - f t ^ 2 *
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
          (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (V j t)))
        volume 0 r := by
      have hfn : (fun t ↦ ∑ j : Fin d, (deriv f t ^ 2 - f t ^ 2 *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
            (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
            (V j t))) =
          ∑ j : Fin d, fun t ↦ deriv f t ^ 2 - f t ^ 2 *
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
              (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
              (V j t) := by
        ext t; simp only [Finset.sum_apply]
      rw [hfn]
      exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_j j
    have hint_rhs : IntervalIntegrable (fun t ↦ (d : ℝ) * (deriv f t ^ 2 - κ * f t ^ 2))
        volume 0 r :=
      (continuous_const.mul ((hdf_cont.pow 2).sub
        (continuous_const.mul (hf_cont.pow 2)))).intervalIntegrable 0 r
    have hsum_eq : ∑ j : Fin d,
        geodesicIndexForm I γ (fun t ↦ f t • V j t) (fun t ↦ f t • V j t) 0 r =
        ∫ t in (0 : ℝ)..r, ∑ j : Fin d, (deriv f t ^ 2 - f t ^ 2 *
          inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V j t)
            (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
            (V j t)) := by
      rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint_j j)]
      exact Finset.sum_congr rfl fun j _ ↦
        geodesicIndexForm_smul_parallel_eq hr (hV j) (hV_par j) (hV_unit j) hf_diff
    rw [hsum_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr hint_sum hint_rhs fun t ht ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (hcurv t ht) (sq_nonneg (f t))]

/-- **Kähler split geodesic index form comparison (symmetric `1`-to-`1` test fields)**:
along a `C¹` curve `γ` on `[0, r]` (`r ≥ 0`) with a unit parallel field `E₀` satisfying
`4 k₁ ≤ ⟪R(E₀, γ')γ', E₀⟫` and `2m - 2` unit parallel fields `E_perp` (`m ≥ 1`) satisfying
`(2m - 2) k₂ ≤ ∑ j, ⟪R(E_perp j, γ')γ', E_perp j⟫`, the sum of index forms of the symmetric
model test fields `f_{4k₁} • E₀` and `f_{k₂} • E_perp j` is bounded by
`(2m - 2) G(k₂, r) + 2 G(k₁, 2 r)`. -/
theorem kahler_split_geodesicIndexForm_le {m : ℕ} (hm : 1 ≤ m) {γ : ℝ → M}
    {E₀ : ∀ t, TangentSpace I (γ t)} {E_perp : Fin (2 * m - 2) → ∀ t, TangentSpace I (γ t)}
    {r k₁ k₂ : ℝ} (hr : 0 ≤ r)
    (hc₁ : curvatureCosine (4 * k₁) (r / 2) ≠ 0) (hc₂ : curvatureCosine k₂ (r / 2) ≠ 0)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r))
    (hE₀ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (E₀ t)) (Icc 0 r))
    (hE₀_par : ∀ t ∈ Icc 0 r, alongCurveWithin (leviCivitaConnection I M) γ E₀ (Icc 0 r) t = 0)
    (hE₀_unit : ∀ t ∈ Icc 0 r, ‖E₀ t‖ = 1)
    (hE_perp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_perp j t)) (Icc 0 r))
    (hE_perp_par : ∀ j, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_perp j) (Icc 0 r) t = 0)
    (hE_perp_unit : ∀ j, ∀ t ∈ Icc 0 r, ‖E_perp j t‖ = 1)
    (hH : ∀ t ∈ Icc 0 r, 4 * k₁ ≤ inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E₀ t)
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (E₀ t))
    (hRicPerp : ∀ t ∈ Icc 0 r, (2 * (m : ℝ) - 2) * k₂ ≤ ∑ j : Fin (2 * m - 2),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_perp j t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
        (E_perp j t)) :
    geodesicIndexForm I γ (fun t ↦ indexModelFun (4 * k₁) r t • E₀ t)
        (fun t ↦ indexModelFun (4 * k₁) r t • E₀ t) 0 r +
      ∑ j : Fin (2 * m - 2),
        geodesicIndexForm I γ (fun t ↦ indexModelFun k₂ r t • E_perp j t)
          (fun t ↦ indexModelFun k₂ r t • E_perp j t) 0 r ≤
      (2 * (m : ℝ) - 2) * indexComparison k₂ r + 2 * indexComparison k₁ (2 * r) := by
  have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
  have h1 := sum_geodesicIndexForm_smul_parallel_le (d := 1) (V := fun _ ↦ E₀) (κ := 4 * k₁) hr
    (fun _ ↦ hE₀) (fun _ ↦ hE₀_par) (fun _ ↦ hE₀_unit) hγ
    (fun t ht ↦ by simpa using hH t ht) ((contDiff_indexModelFun (4 * k₁) r).of_le (by simp))
  simp only [Fin.sum_univ_one, Nat.cast_one, one_mul,
    integral_indexModelFun_eq_indexComparison hc₁, ← two_mul_indexComparison_two_mul] at h1
  have h2 := sum_geodesicIndexForm_smul_parallel_le (d := 2 * m - 2) (V := E_perp) (κ := k₂) hr
    hE_perp hE_perp_par hE_perp_unit hγ (fun t ht ↦ by rw [hcast]; exact hRicPerp t ht)
    ((contDiff_indexModelFun k₂ r).of_le (by simp))
  rw [hcast, integral_indexModelFun_eq_indexComparison hc₂] at h2
  linarith

/-- **Kähler split radial index form comparison (`0`-to-`1` test fields)**:
under the same Kähler split curvature bounds along `γ` on `[0, r]` (`r ≥ 0`), the sum of index
forms of the `0`-to-`1` radial model test fields `g_{4k₁} • E₀` and `g_{k₂} • E_perp j` is bounded
by `(2m - 2) F(k₂, r) + 2 F(k₁, 2 r)`. -/
theorem kahler_split_radial_geodesicIndexForm_le {m : ℕ} (hm : 1 ≤ m) {γ : ℝ → M}
    {E₀ : ∀ t, TangentSpace I (γ t)} {E_perp : Fin (2 * m - 2) → ∀ t, TangentSpace I (γ t)}
    {r k₁ k₂ : ℝ} (hr : 0 ≤ r)
    (hs₁ : curvatureSine (4 * k₁) r ≠ 0) (hs₂ : curvatureSine k₂ r ≠ 0)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r))
    (hE₀ : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (E₀ t)) (Icc 0 r))
    (hE₀_par : ∀ t ∈ Icc 0 r, alongCurveWithin (leviCivitaConnection I M) γ E₀ (Icc 0 r) t = 0)
    (hE₀_unit : ∀ t ∈ Icc 0 r, ‖E₀ t‖ = 1)
    (hE_perp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_perp j t)) (Icc 0 r))
    (hE_perp_par : ∀ j, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_perp j) (Icc 0 r) t = 0)
    (hE_perp_unit : ∀ j, ∀ t ∈ Icc 0 r, ‖E_perp j t‖ = 1)
    (hH : ∀ t ∈ Icc 0 r, 4 * k₁ ≤ inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E₀ t)
      (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (E₀ t))
    (hRicPerp : ∀ t ∈ Icc 0 r, (2 * (m : ℝ) - 2) * k₂ ≤ ∑ j : Fin (2 * m - 2),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_perp j t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
        (E_perp j t)) :
    geodesicIndexForm I γ (fun t ↦ radialModelFun (4 * k₁) r t • E₀ t)
        (fun t ↦ radialModelFun (4 * k₁) r t • E₀ t) 0 r +
      ∑ j : Fin (2 * m - 2),
        geodesicIndexForm I γ (fun t ↦ radialModelFun k₂ r t • E_perp j t)
          (fun t ↦ radialModelFun k₂ r t • E_perp j t) 0 r ≤
      (2 * (m : ℝ) - 2) * curvatureCotangent k₂ r + 2 * curvatureCotangent k₁ (2 * r) := by
  have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
  have h1 := sum_geodesicIndexForm_smul_parallel_le (d := 1) (V := fun _ ↦ E₀) (κ := 4 * k₁) hr
    (fun _ ↦ hE₀) (fun _ ↦ hE₀_par) (fun _ ↦ hE₀_unit) hγ
    (fun t ht ↦ by simpa using hH t ht) ((contDiff_radialModelFun (4 * k₁) r).of_le (by simp))
  simp only [Fin.sum_univ_one, Nat.cast_one, one_mul,
    integral_radialModelFun_eq_curvatureCotangent hs₁, ← two_mul_curvatureCotangent_two_mul] at h1
  have h2 := sum_geodesicIndexForm_smul_parallel_le (d := 2 * m - 2) (V := E_perp) (κ := k₂) hr
    hE_perp hE_perp_par hE_perp_unit hγ (fun t ht ↦ by rw [hcast]; exact hRicPerp t ht)
    ((contDiff_radialModelFun k₂ r).of_le (by simp))
  rw [hcast, integral_radialModelFun_eq_curvatureCotangent hs₂] at h2
  linarith

/-- **Quaternionic Kähler split geodesic index form comparison (symmetric `1`-to-`1` test fields)**:
along a `C¹` curve `γ` on `[0, r]` (`r ≥ 0`) with a `3`-frame `E_Q` of unit parallel fields
satisfying `12 k₁ ≤ ∑ a, ⟪R(E_Q a, γ')γ', E_Q a⟫` and `4m - 4` unit parallel fields `E_perp`
(`m ≥ 1`) satisfying `(4m - 4) k₂ ≤ ∑ j, ⟪R(E_perp j, γ')γ', E_perp j⟫`, the sum of index forms
of `f_{4k₁} • E_Q a` and `f_{k₂} • E_perp j` is bounded by
`(4m - 4) G(k₂, r) + 6 G(k₁, 2 r)`. -/
theorem quaternionic_split_geodesicIndexForm_le {m : ℕ} (hm : 1 ≤ m) {γ : ℝ → M}
    {E_Q : Fin 3 → ∀ t, TangentSpace I (γ t)} {E_perp : Fin (4 * m - 4) → ∀ t, TangentSpace I (γ t)}
    {r k₁ k₂ : ℝ} (hr : 0 ≤ r)
    (hc₁ : curvatureCosine (4 * k₁) (r / 2) ≠ 0) (hc₂ : curvatureCosine k₂ (r / 2) ≠ 0)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r))
    (hE_Q : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_Q a t)) (Icc 0 r))
    (hE_Q_par : ∀ a, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_Q a) (Icc 0 r) t = 0)
    (hE_Q_unit : ∀ a, ∀ t ∈ Icc 0 r, ‖E_Q a t‖ = 1)
    (hE_perp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_perp j t)) (Icc 0 r))
    (hE_perp_par : ∀ j, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_perp j) (Icc 0 r) t = 0)
    (hE_perp_unit : ∀ j, ∀ t ∈ Icc 0 r, ‖E_perp j t‖ = 1)
    (hQ : ∀ t ∈ Icc 0 r, 12 * k₁ ≤ ∑ a : Fin 3,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_Q a t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (E_Q a t))
    (hRicPerp : ∀ t ∈ Icc 0 r, (4 * (m : ℝ) - 4) * k₂ ≤ ∑ j : Fin (4 * m - 4),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_perp j t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
        (E_perp j t)) :
    (∑ a : Fin 3,
        geodesicIndexForm I γ (fun t ↦ indexModelFun (4 * k₁) r t • E_Q a t)
          (fun t ↦ indexModelFun (4 * k₁) r t • E_Q a t) 0 r) +
      (∑ j : Fin (4 * m - 4),
        geodesicIndexForm I γ (fun t ↦ indexModelFun k₂ r t • E_perp j t)
          (fun t ↦ indexModelFun k₂ r t • E_perp j t) 0 r) ≤
      (4 * (m : ℝ) - 4) * indexComparison k₂ r + 6 * indexComparison k₁ (2 * r) := by
  have hcast : ((4 * m - 4 : ℕ) : ℝ) = 4 * (m : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 4 * m)]; push_cast; ring
  have h1 := sum_geodesicIndexForm_smul_parallel_le (d := 3) (V := E_Q) (κ := 4 * k₁) hr
    hE_Q hE_Q_par hE_Q_unit hγ (fun t ht ↦ by have := hQ t ht; push_cast; linarith)
    ((contDiff_indexModelFun (4 * k₁) r).of_le (by simp))
  rw [integral_indexModelFun_eq_indexComparison hc₁, ← two_mul_indexComparison_two_mul] at h1
  have h2 := sum_geodesicIndexForm_smul_parallel_le (d := 4 * m - 4) (V := E_perp) (κ := k₂) hr
    hE_perp hE_perp_par hE_perp_unit hγ (fun t ht ↦ by rw [hcast]; exact hRicPerp t ht)
    ((contDiff_indexModelFun k₂ r).of_le (by simp))
  rw [hcast, integral_indexModelFun_eq_indexComparison hc₂] at h2
  push_cast at h1; linarith

/-- **Quaternionic Kähler split radial index form comparison (`0`-to-`1` test fields)**:
under the same quaternionic Kähler split curvature bounds along `γ` on `[0, r]` (`r ≥ 0`), the sum
of index forms of `g_{4k₁} • E_Q a` and `g_{k₂} • E_perp j` is bounded by
`(4m - 4) F(k₂, r) + 6 F(k₁, 2 r)`. -/
theorem quaternionic_split_radial_geodesicIndexForm_le {m : ℕ} (hm : 1 ≤ m) {γ : ℝ → M}
    {E_Q : Fin 3 → ∀ t, TangentSpace I (γ t)} {E_perp : Fin (4 * m - 4) → ∀ t, TangentSpace I (γ t)}
    {r k₁ k₂ : ℝ} (hr : 0 ≤ r)
    (hs₁ : curvatureSine (4 * k₁) r ≠ 0) (hs₂ : curvatureSine k₂ r ≠ 0)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 r))
    (hE_Q : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_Q a t)) (Icc 0 r))
    (hE_Q_par : ∀ a, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_Q a) (Icc 0 r) t = 0)
    (hE_Q_unit : ∀ a, ∀ t ∈ Icc 0 r, ‖E_Q a t‖ = 1)
    (hE_perp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun t ↦ TotalSpace.mk' E (γ t) (E_perp j t)) (Icc 0 r))
    (hE_perp_par : ∀ j, ∀ t ∈ Icc 0 r,
      alongCurveWithin (leviCivitaConnection I M) γ (E_perp j) (Icc 0 r) t = 0)
    (hE_perp_unit : ∀ j, ∀ t ∈ Icc 0 r, ‖E_perp j t‖ = 1)
    (hQ : ∀ t ∈ Icc 0 r, 12 * k₁ ≤ ∑ a : Fin 3,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_Q a t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t)) (E_Q a t))
    (hRicPerp : ∀ t ∈ Icc 0 r, (4 * (m : ℝ) - 4) * k₂ ≤ ∑ j : Fin (4 * m - 4),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (E_perp j t)
        (curveVelocityWithin I γ (Icc 0 r) t) (curveVelocityWithin I γ (Icc 0 r) t))
        (E_perp j t)) :
    (∑ a : Fin 3,
        geodesicIndexForm I γ (fun t ↦ radialModelFun (4 * k₁) r t • E_Q a t)
          (fun t ↦ radialModelFun (4 * k₁) r t • E_Q a t) 0 r) +
      (∑ j : Fin (4 * m - 4),
        geodesicIndexForm I γ (fun t ↦ radialModelFun k₂ r t • E_perp j t)
          (fun t ↦ radialModelFun k₂ r t • E_perp j t) 0 r) ≤
      (4 * (m : ℝ) - 4) * curvatureCotangent k₂ r + 6 * curvatureCotangent k₁ (2 * r) := by
  have hcast : ((4 * m - 4 : ℕ) : ℝ) = 4 * (m : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ 4 * m)]; push_cast; ring
  have h1 := sum_geodesicIndexForm_smul_parallel_le (d := 3) (V := E_Q) (κ := 4 * k₁) hr
    hE_Q hE_Q_par hE_Q_unit hγ (fun t ht ↦ by have := hQ t ht; push_cast; linarith)
    ((contDiff_radialModelFun (4 * k₁) r).of_le (by simp))
  rw [integral_radialModelFun_eq_curvatureCotangent hs₁, ← two_mul_curvatureCotangent_two_mul] at h1
  have h2 := sum_geodesicIndexForm_smul_parallel_le (d := 4 * m - 4) (V := E_perp) (κ := k₂) hr
    hE_perp hE_perp_par hE_perp_unit hγ (fun t ht ↦ by rw [hcast]; exact hRicPerp t ht)
    ((contDiff_radialModelFun k₂ r).of_le (by simp))
  rw [hcast, integral_radialModelFun_eq_curvatureCotangent hs₂] at h2
  push_cast at h1; linarith

end GeodesicIndexComparison

end Manifold

/-! ### 6. Concrete evaluations and strict concavity witnesses -/

section Witnesses

/-- Explicit negative-curvature evaluation: `G(-1, 2) = 2 tanh(1)`. -/
theorem indexComparison_neg_one_two : indexComparison (-1) 2 = 2 * Real.tanh 1 := by
  rw [indexComparison_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num

/-- Explicit positive-curvature evaluation: `G(1, π / 2) = -2`. -/
theorem indexComparison_one_pi_div_two : indexComparison 1 (Real.pi / 2) = -2 := by
  rw [indexComparison_of_pos zero_lt_one]
  norm_num [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]

/-- **Strict concavity witness for Kähler split comparison** at `n = 2, k₁ = -1, k₂ = -1, r = 2`:
`2 G(-1, 2) + 2 G(-1, 4) < 3 G(-2, 2)`, showing that the Kähler split index comparison is
strictly sharper than the pure Ricci index comparison. -/
theorem kahler_indexComparison_strict_lt_witness :
    2 * indexComparison (-1) 2 + 2 * indexComparison (-1) 4 < 3 * indexComparison (-2) 2 := by
  have hsc := (strictConcaveOn_indexComparison_Iic_zero (by norm_num : (0 : ℝ) < 2)).2
    (Set.mem_Iic.mpr (by norm_num : (-4 : ℝ) ≤ 0))
    (Set.mem_Iic.mpr (by norm_num : (-1 : ℝ) ≤ 0))
    (by norm_num : (-4 : ℝ) ≠ -1)
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
  have harg : (1 / 3 : ℝ) • (-4 : ℝ) + (2 / 3 : ℝ) • (-1 : ℝ) = -2 := by norm_num
  rw [harg] at hsc
  simp only [smul_eq_mul] at hsc
  have hscale : 2 * indexComparison (-1) 4 = indexComparison (-4) 2 := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num, show (4 : ℝ) * (-1) = -4 by norm_num] using
      two_mul_indexComparison_two_mul (-1) 2
  linarith

end Witnesses

end TauCeti
end
