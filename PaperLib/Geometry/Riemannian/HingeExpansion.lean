/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Small-Radius Right-Angle Geodesic Hinge Distance Expansion

This module under standard Lean axioms proves the small-radius asymptotic expansion of the
Riemannian distance
between the endpoints of a right-angle geodesic hinge `exp_p (t • u)` and `exp_p (t • v)` on a
finite-dimensional boundaryless smooth Riemannian manifold `(M, g)` with induced Riemannian metric:

`dist (exp_p (t • u)) (exp_p (t • v)) = √2 * t * (1 - K(u, v) / 12 * t ^ 2) + O(t ^ 4)`
and `dist (exp_p (t • u)) (exp_p (t • v)) ^ 2 = 2 * t ^ 2 - K(u, v) / 3 * t ^ 4 + O(t ^ 5)`
as `t → 0⁺`, for every orthonormal pair `u, v ∈ T_p M`.

The upper bound evaluates `exists_abs_inner_mfderiv_riemannianExp_sub_le` along the straight chord
`(1 - s) • (t • u) + s • (t • v)`, where the curvature form is independent of `s`. The lower bound
lifts competitors inside `exp_p '' ball 0 (4 * t)` via `riemannianLog`, decomposes velocities in
the rotated orthonormal frame `e₁ = (√2)⁻¹ • (v - u)`, `e₂ = (√2)⁻¹ • (v + u)`, and absorbs
transverse curvature perturbations into the longitudinal excess length; escaping curves have length
at least `3 * t`.

## Main declarations

* `nonneg_of_isBigO_hinge_sq_sub_of_eventually_le`,
  `nonpos_of_isBigO_hinge_sq_sub_of_eventually_le`, `isBigO_hinge_sq_sub_of_isBigO_hinge_sub`,
  `isBigO_hinge_sub_of_isBigO_hinge_sq_sub`, `nonneg_of_isBigO_hinge_sub_of_eventually_sq_le`,
  `nonpos_of_isBigO_hinge_sub_of_eventually_le_sq`: asymptotic sign criteria and squaring bridges.
* `orthonormal_rotOrthonormal`, `inner_curvatureTensor_hingeChord`,
  `inner_curvatureTensor_rotOrthonormal`: chord and rotated-frame curvature identities.
* `exists_dist_riemannianExp_hinge_le`, `exists_le_dist_riemannianExp_hinge`,
  `isBigO_dist_riemannianExp_hinge_sub`, `isBigO_dist_sq_riemannianExp_hinge_sub`:
  explicit bounds and `O(t⁴)` / squared `O(t⁵)` right-angle hinge expansions.
* `sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le`,
  `sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le_add`,
  `sectionalCurvature_nonpos_of_eventually_le_dist_sq_hinge`,
  `sectionalCurvature_nonpos_of_eventually_add_le_dist_sq_hinge`:
  sectional curvature sign criteria from small-radius right-angle hinge comparisons.
* `euclideanSpace_fin_two_hinge_witness`, `hinge_asymptotic_sharpness_witness`:
  flat `EuclideanSpace ℝ (Fin 2)` and asymptotic sharpness witnesses.
-/

public noncomputable section

open Asymptotics Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

/-! ### Real-analysis asymptotic hinge comparison helpers -/

section AsymptoticHelpers

private theorem nonneg_of_isBigO_add_quartic_of_eventually_nonpos {g : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ g t + κ / 3 * t ^ 4) =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5))
    (hle : ∀ᶠ t in nhdsWithin 0 (Ioi 0), g t ≤ 0) : 0 ≤ κ := by
  by_contra hκ; push Not at hκ
  have hκ' : 0 < -κ := neg_pos.mpr hκ
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp hO
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ‖g t + κ / 3 * t ^ 4‖ ≤ C * ‖t ^ 5‖ ∧ g t ≤ 0 ∧ 0 < t ∧ t < (-κ) / (3 * C) := by
    filter_upwards [hbound, hle, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < (-κ) / (3 * C)))]
      with t h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  obtain ⟨t, ht_err, ht_le, ht_pos, ht_lt⟩ := hev.exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos 5), abs_le] at ht_err
  have hCt : C * t < (-κ) / 3 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * C)).mp ht_lt]
  linarith [mul_lt_mul_of_pos_right hCt (pow_pos ht_pos 4), ht_err.1]

/-- If `φ(t)² = 2 t² - (κ / 3) t⁴ + O(t⁵)` as `t → 0⁺` and `φ(t)² ≤ 2 t²` eventually for small
`t > 0`, then `0 ≤ κ`. -/
theorem nonneg_of_isBigO_hinge_sq_sub_of_eventually_le {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5))
    (hle : ∀ᶠ t in nhdsWithin 0 (Ioi 0), φ t ^ 2 ≤ 2 * t ^ 2) : 0 ≤ κ :=
  nonneg_of_isBigO_add_quartic_of_eventually_nonpos (g := fun t ↦ φ t ^ 2 - 2 * t ^ 2)
    (by convert hO using 1; funext t; ring) (hle.mono fun _ h ↦ sub_nonpos.mpr h)

/-- Dual of `nonneg_of_isBigO_hinge_sq_sub_of_eventually_le`: if
`φ(t)² = 2 t² - (κ / 3) t⁴ + O(t⁵)` as `t → 0⁺` and `2 t² ≤ φ(t)²` eventually for small `t > 0`,
then `κ ≤ 0`. -/
theorem nonpos_of_isBigO_hinge_sq_sub_of_eventually_le {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5))
    (hle : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 2 * t ^ 2 ≤ φ t ^ 2) : κ ≤ 0 := by
  have hneg : 0 ≤ -κ := nonneg_of_isBigO_add_quartic_of_eventually_nonpos
    (g := fun t ↦ 2 * t ^ 2 - φ t ^ 2)
    (by convert hO.neg_left using 1; funext t; ring) (hle.mono fun _ h ↦ sub_nonpos.mpr h)
  linarith

/-- Squaring bridge for the right-angle hinge expansion: an `O(t⁴)` expansion for `φ(t)` yields an
`O(t⁵)` expansion for `φ(t)²` as `t → 0⁺`. -/
theorem isBigO_hinge_sq_sub_of_isBigO_hinge_sub {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4)) :
    (fun t ↦ φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5) := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp hO
  refine isBigO_iff.mpr ⟨κ ^ 2 / 72 + 2 * Real.sqrt 2 * (1 + |κ| / 12) * C + C ^ 2, ?_⟩
  filter_upwards [hbound, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with t ht_err (ht_pos : 0 < t) (ht_lt : t < 1)
  set A : ℝ := Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2); set r : ℝ := φ t - A
  have hr : |r| ≤ C * t ^ 4 := by
    simpa [r, A, Real.norm_eq_abs, abs_of_pos ht_pos] using ht_err
  have hA2 : A ^ 2 = 2 * t ^ 2 - κ / 3 * t ^ 4 + κ ^ 2 / 72 * t ^ 6 := by
    simp only [A, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hid : φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4) = κ ^ 2 / 72 * t ^ 6 + 2 * A * r + r ^ 2 := by
    rw [show φ t = A + r by ring]; nlinarith [hA2]
  have hA_bound : |A| ≤ Real.sqrt 2 * (1 + |κ| / 12) * t := by
    have h1 : |1 - κ / 12 * t ^ 2| ≤ 1 + |κ| / 12 := by
      have h := abs_sub (1 : ℝ) (κ / 12 * t ^ 2)
      rw [abs_one, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_of_nonneg (sq_nonneg t)] at h
      nlinarith [abs_nonneg κ, show t ^ 2 ≤ 1 by nlinarith]
    rw [show |A| = Real.sqrt 2 * t * |1 - κ / 12 * t ^ 2| by
      simp only [A, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_pos ht_pos]]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt 2 * t)]
  have ht6 : t ^ 6 ≤ t ^ 5 := by nlinarith [pow_pos ht_pos 5]
  have ht8 : t ^ 8 ≤ t ^ 5 := by
    nlinarith [pow_pos ht_pos 5, show t ^ 3 ≤ 1 by nlinarith [sq_nonneg t],
      show t ^ 8 = t ^ 5 * t ^ 3 by ring]
  have hr2 : |r ^ 2| ≤ C ^ 2 * t ^ 5 := by
    rw [abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg r) hr 2, sq_nonneg C, ht8]
  have hAr : |2 * A * r| ≤ 2 * Real.sqrt 2 * (1 + |κ| / 12) * C * t ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    linarith [mul_le_mul hA_bound hr (abs_nonneg r) (by positivity)]
  have hk6 : |κ ^ 2 / 72 * t ^ 6| ≤ κ ^ 2 / 72 * t ^ 5 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg κ, ht6]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos 5), hid]
  linarith [abs_add_le (κ ^ 2 / 72 * t ^ 6 + 2 * A * r) (r ^ 2),
    abs_add_le (κ ^ 2 / 72 * t ^ 6) (2 * A * r)]

/-- Square-root bridge for the right-angle hinge expansion: for an eventually nonnegative function
`φ`, an `O(t⁵)` expansion for `φ(t)²` yields an `O(t⁴)` expansion for `φ(t)` as `t → 0⁺`. -/
theorem isBigO_hinge_sub_of_isBigO_hinge_sq_sub {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5))
    (hnn : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 ≤ φ t) :
    (fun t ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp hO
  set δ : ℝ := min 1 (1 / (|κ| + 1))
  refine isBigO_iff.mpr ⟨(C + κ ^ 2 / 72) * Real.sqrt 2, ?_⟩
  filter_upwards [hbound, hnn, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (by positivity) : 0 < δ))]
    with t ht_err ht_nn (ht_pos : 0 < t) (ht_lt : t < δ)
  set A : ℝ := Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2)
  have ht1 : t < 1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have hkt : |κ| * t < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < |κ| + 1)).mp
      (lt_of_lt_of_le ht_lt (min_le_right _ _))]
  have hA_ge : Real.sqrt 2 / 2 * t ≤ A := by
    have hkt2 : |κ| * t ^ 2 ≤ |κ| * t := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg κ)
    have h2 : Real.sqrt 2 * t * (1 / 2) ≤ A := mul_le_mul_of_nonneg_left
      (by nlinarith [le_abs_self κ, sq_nonneg t] : 1 / 2 ≤ 1 - κ / 12 * t ^ 2) (by positivity)
    linarith
  have hA2 : A ^ 2 = 2 * t ^ 2 - κ / 3 * t ^ 4 + κ ^ 2 / 72 * t ^ 6 := by
    simp only [A, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hdiff_sq : |φ t ^ 2 - A ^ 2| ≤ (C + κ ^ 2 / 72) * t ^ 5 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos 5)] at ht_err
    rw [show φ t ^ 2 - A ^ 2 =
      (φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4)) - κ ^ 2 / 72 * t ^ 6 by linarith]
    have h2 := abs_sub (φ t ^ 2 - (2 * t ^ 2 - κ / 3 * t ^ 4)) (κ ^ 2 / 72 * t ^ 6)
    rw [abs_of_nonneg (by positivity : 0 ≤ κ ^ 2 / 72 * t ^ 6)] at h2
    nlinarith [sq_nonneg κ, show t ^ 6 ≤ t ^ 5 by nlinarith [pow_pos ht_pos 5]]
  have hprod : |φ t - A| * (Real.sqrt 2 / 2 * t) ≤ (C + κ ^ 2 / 72) * t ^ 5 := by
    have hsum : 0 < φ t + A := by linarith [show 0 < Real.sqrt 2 / 2 * t by positivity]
    calc |φ t - A| * (Real.sqrt 2 / 2 * t)
        ≤ |φ t - A| * (φ t + A) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |φ t ^ 2 - A ^ 2| := by
          rw [show φ t ^ 2 - A ^ 2 = (φ t - A) * (φ t + A) by ring, abs_mul, abs_of_pos hsum]
      _ ≤ (C + κ ^ 2 / 72) * t ^ 5 := hdiff_sq
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht_pos 4)]
  have hcoeff : (C + κ ^ 2 / 72) * Real.sqrt 2 * t ^ 4 * (Real.sqrt 2 / 2 * t) =
      (C + κ ^ 2 / 72) * t ^ 5 := by
    calc _ = (C + κ ^ 2 / 72) * (Real.sqrt 2 * Real.sqrt 2) / 2 * t ^ 5 := by ring
      _ = _ := by rw [Real.mul_self_sqrt zero_le_two]; ring
  exact le_of_mul_le_mul_right (by linarith) (by positivity : 0 < Real.sqrt 2 / 2 * t)

/-- If `φ(t) = √2 t (1 - (κ / 12) t²) + O(t⁴)` as `t → 0⁺` and `φ(t)² ≤ 2 t²` eventually for small
`t > 0`, then `0 ≤ κ`. -/
theorem nonneg_of_isBigO_hinge_sub_of_eventually_sq_le {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4))
    (hle : ∀ᶠ t in nhdsWithin 0 (Ioi 0), φ t ^ 2 ≤ 2 * t ^ 2) : 0 ≤ κ :=
  nonneg_of_isBigO_hinge_sq_sub_of_eventually_le (isBigO_hinge_sq_sub_of_isBigO_hinge_sub hO) hle

/-- Dual of `nonneg_of_isBigO_hinge_sub_of_eventually_sq_le`: if `2 t² ≤ φ(t)²` eventually as
`t → 0⁺`, then `κ ≤ 0`. -/
theorem nonpos_of_isBigO_hinge_sub_of_eventually_le_sq {φ : ℝ → ℝ} {κ : ℝ}
    (hO : (fun t ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4))
    (hle : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 2 * t ^ 2 ≤ φ t ^ 2) : κ ≤ 0 :=
  nonpos_of_isBigO_hinge_sq_sub_of_eventually_le (isBigO_hinge_sq_sub_of_isBigO_hinge_sub hO) hle

private theorem sub_le_of_sq_sub_mul_le_sq {y A E_err : ℝ} (hy : 0 ≤ y) (hE : 0 ≤ E_err)
    (hsq : A ^ 2 - A * E_err ≤ y ^ 2) : A - E_err ≤ y := by
  by_cases h : A - E_err ≤ 0
  · linarith
  · push Not at h
    have : (A - E_err) ^ 2 ≤ y ^ 2 := by
      nlinarith [show (A - E_err) ^ 2 = A ^ 2 - A * E_err - E_err * (A - E_err) by ring]
    nlinarith [sq_nonneg (A - E_err - y)]

private theorem one_sub_half_sub_half_sq_le_sqrt_one_sub {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 - x / 2 - x ^ 2 / 2 ≤ Real.sqrt (1 - x) := by
  apply Real.le_sqrt_of_sq_le; have hx1 := abs_le.mp hx
  nlinarith [sq_nonneg x, show 0 ≤ 3 / 4 - x / 2 - x ^ 2 / 4 by nlinarith,
    show (1 - x) - (1 - x / 2 - x ^ 2 / 2) ^ 2 = x ^ 2 * (3 / 4 - x / 2 - x ^ 2 / 4) by ring]

private theorem mul_le_half_sub_add_sq_mul {α n a b : ℝ} (hn : 0 ≤ n)
    (hpyth : n ^ 2 = a ^ 2 + b ^ 2) : α * b ≤ (1 / 2 : ℝ) * (n - |a|) + α ^ 2 * n := by
  set A : ℝ := n - |a|; set B : ℝ := n + |a|
  have hAB : b ^ 2 = A * B := by simp only [A, B]; nlinarith [sq_abs a]
  have hA_nn : 0 ≤ A := by nlinarith [sq_abs a, sq_nonneg b]
  have hlin : 2 * α * b ≤ A + α ^ 2 * B := by
    nlinarith [sq_nonneg (A - α ^ 2 * B), hAB, show 0 ≤ A + α ^ 2 * B by positivity]
  nlinarith [sq_nonneg α, show B ≤ 2 * n by linarith]

private theorem hinge_combine_lower_bound {K C₁ C₂ C₃ t σ L L_E E_ex D : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (ht_pos : 0 < t) (ht1 : t < 1) (hD_nn : 0 ≤ D)
    (hE_nn : 0 ≤ E_ex) (hL_E_le : L_E ≤ 6 * t) (hLE_ge : Real.sqrt 2 * t + E_ex ≤ L_E)
    (hσ_ge_half : (1 / 2 : ℝ) ≤ σ) (hσ_lb : 1 - K / 12 * t ^ 2 - K ^ 2 / 72 * t ^ 4 ≤ σ)
    (hint : σ * L_E - 2 * C₁ * t ^ 2 * D - 2 * C₂ * t * L_E * D - 2 * C₃ * t ^ 3 * L_E ≤ L)
    (hamgm : (2 * C₁ + 12 * C₂) * t ^ 2 * D ≤
      (1 / 2 : ℝ) * E_ex + (2 * C₁ + 12 * C₂) ^ 2 * t ^ 4 * L_E) :
    Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) -
      (12 * C₃ + 6 * (2 * C₁ + 12 * C₂) ^ 2 + Real.sqrt 2 * K ^ 2 / 72 + 1) * t ^ 4 ≤ L := by
  set M_c : ℝ := 2 * C₁ + 12 * C₂; have ht5 : t ^ 5 ≤ t ^ 4 := by nlinarith [pow_pos ht_pos 4]
  linarith [mul_le_mul_of_nonneg_left hLE_ge (by linarith : 0 ≤ σ),
    mul_le_mul_of_nonneg_right hσ_ge_half hE_nn,
    mul_le_mul_of_nonneg_left hσ_lb (by positivity : 0 ≤ Real.sqrt 2 * t),
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL_E_le (by positivity : 0 ≤ 2 * C₂ * t)) hD_nn,
    mul_le_mul_of_nonneg_left hL_E_le (by positivity : 0 ≤ 2 * C₃ * t ^ 3),
    mul_le_mul_of_nonneg_left hL_E_le (by positivity : 0 ≤ M_c ^ 2 * t ^ 4),
    mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ 6 * M_c ^ 2),
    mul_le_mul_of_nonneg_left ht5 (by positivity : 0 ≤ Real.sqrt 2 * K ^ 2 / 72),
    pow_pos ht_pos 4,
    show 2 * C₁ * t ^ 2 * D + 12 * C₂ * t ^ 2 * D = M_c * t ^ 2 * D by simp only [M_c]; ring]

private theorem smul_mem_ball_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : V} {t r : ℝ} (hw : ‖w‖ = 1) (ht : 0 < t) (htr : t < r) :
    t • w ∈ Metric.ball (0 : V) r := by
  rwa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hw, mul_one]

private theorem norm_sq_eq_inner_sq_add_norm_sub_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {e₁ w : V} (he₁ : ‖e₁‖ = 1) :
    ‖w‖ ^ 2 = inner ℝ w e₁ ^ 2 + ‖w - inner ℝ w e₁ • e₁‖ ^ 2 := by
  set α : ℝ := inner ℝ w e₁; set ξ : V := w - α • e₁
  have h2 : inner ℝ (α • e₁) ξ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁]; ring
  have h2' : inner ℝ ξ (α • e₁) = 0 := by rw [real_inner_comm, h2]
  have h1 : inner ℝ (α • e₁) (α • e₁) = α ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs]
  rw [show w = α • e₁ + ξ by simp only [ξ]; abel, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, h1, h2, h2',
    real_inner_self_eq_norm_sq]; ring

private theorem orthonormal_rotOrthonormal_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {u v : V} (huv : Orthonormal ℝ ![u, v]) :
    Orthonormal ℝ ![(Real.sqrt 2)⁻¹ • (v - u), (Real.sqrt 2)⁻¹ • (v + u)] := by
  have hu : ‖u‖ = 1 := huv.norm_eq_one 0; have hv : ‖v‖ = 1 := huv.norm_eq_one 1
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv2 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have huv0 : inner ℝ u v = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu0 : inner ℝ v u = 0 := by rw [real_inner_comm, huv0]
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt zero_le_two]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      hu2, hv2, huv0, hvu0, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] <;>
    nlinarith [hinv2]

/-- Coordinate FTC and AM--GM bounds for a `C¹` curve `c` joining `t • u` to `t • v`. -/
private theorem hinge_coord_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {u v : V} (huv : Orthonormal ℝ ![u, v]) {t M_c : ℝ} {c : ℝ → V}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hc0 : c 0 = t • u) (hc1 : c 1 = t • v) :
    let e₁ : V := (Real.sqrt 2)⁻¹ • (v - u); let e₂ : V := (Real.sqrt 2)⁻¹ • (v + u)
    let c' := derivWithin c (Icc 0 1); let x' := fun s ↦ inner ℝ (c' s) e₁
    let ξ := fun s ↦ c s - inner ℝ (c s) e₁ • e₁ - (t / Real.sqrt 2) • e₂
    let ξ' := fun s ↦ c' s - x' s • e₁
    let L_E := ∫ s in (0 : ℝ)..1, ‖c' s‖; let E_ex := ∫ s in (0 : ℝ)..1, (‖c' s‖ - |x' s|)
    let D := ∫ s in (0 : ℝ)..1, ‖ξ' s‖
    0 ≤ D ∧ 0 ≤ E_ex ∧ Real.sqrt 2 * t + E_ex ≤ L_E ∧ (∀ s ∈ Icc (0 : ℝ) 1, ‖ξ s‖ ≤ D) ∧
      M_c * t ^ 2 * D ≤ (1 / 2 : ℝ) * E_ex + M_c ^ 2 * t ^ 4 * L_E := by
  intro e₁ e₂ c' x' ξ ξ' L_E E_ex D
  have he₁ : ‖e₁‖ = 1 := (orthonormal_rotOrthonormal_inner huv).norm_eq_one 0
  have hc'_cont : ContinuousOn c' (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hx'_cont : ContinuousOn x' (Icc 0 1) := hc'_cont.inner continuousOn_const
  have hξ'_cont : ContinuousOn ξ' (Icc 0 1) := hc'_cont.sub (hx'_cont.smul continuousOn_const)
  have hpyth : ∀ s, ‖c' s‖ ^ 2 = x' s ^ 2 + ‖ξ' s‖ ^ 2 := fun _ ↦
    norm_sq_eq_inner_sq_add_norm_sub_sq he₁
  have hu : ‖u‖ = 1 := huv.norm_eq_one 0; have hv : ‖v‖ = 1 := huv.norm_eq_one 1
  have huv0 : inner ℝ u v = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu0 : inner ℝ v u = 0 := by rw [real_inner_comm, huv0]
  have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt c (c' s) s := fun s hs ↦
    ((hc.differentiableOn one_ne_zero) s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _,
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ by
      have := hpyth s; nlinarith [sq_abs (x' s), sq_nonneg ‖ξ' s‖, norm_nonneg (c' s)], ?_, ?_, ?_⟩
  · have hx01 : inner ℝ (c 1) e₁ - inner ℝ (c 0) e₁ = Real.sqrt 2 * t := by
      simp only [hc0, hc1, e₁, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, hu, hv, huv0, hvu0]
      field_simp [hpos2.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hftc_x : ∫ s in (0 : ℝ)..1, x' s = Real.sqrt 2 * t := by
      rw [← hx01]; exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (hc.continuousOn.inner continuousOn_const)
        (fun s hs ↦ by
          simpa [x', inner_zero_right] using (hc_hd s hs).inner ℝ (hasDerivAt_const s e₁))
        (hx'_cont.intervalIntegrable_of_Icc zero_le_one)
    have h1 : Real.sqrt 2 * t ≤ ∫ s in (0 : ℝ)..1, |x' s| := by
      rw [← hftc_x]; exact intervalIntegral.integral_mono_on zero_le_one
        (hx'_cont.intervalIntegrable_of_Icc zero_le_one)
        (hx'_cont.abs.intervalIntegrable_of_Icc zero_le_one) fun _ _ ↦ le_abs_self _
    linarith [intervalIntegral.integral_sub
      (hc'_cont.norm.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hx'_cont.abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  · intro s hs
    have hξ0 : ξ 0 = 0 := by
      have hx0 : inner ℝ (c 0) e₁ = -(t / Real.sqrt 2) := by
        simp only [hc0, e₁, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
          real_inner_self_eq_norm_sq, hu, huv0]; field_simp [hpos2.ne']; ring
      have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        field_simp [hpos2.ne']; linarith [Real.sq_sqrt zero_le_two]
      change c 0 - inner ℝ (c 0) e₁ • e₁ - (t / Real.sqrt 2) • e₂ = 0
      rw [hx0, hc0]; simp only [e₁, e₂, smul_smul, sub_eq_zero]
      rw [show -(t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ = -(t / 2) by
            rw [neg_mul, div_eq_mul_inv, mul_assoc, hinv2]; ring,
          show (t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ = t / 2 by
            rw [div_eq_mul_inv, mul_assoc, hinv2]; ring]; module
    have hftc_ξ : ∫ τ in (0 : ℝ)..s, ξ' τ = ξ s := by
      rw [← sub_zero (ξ s), ← hξ0]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (((hc.continuousOn.sub ((hc.continuousOn.inner continuousOn_const).smul
          continuousOn_const)).sub continuousOn_const).mono (Icc_subset_Icc le_rfl hs.2))
        (fun τ hτ ↦ by
          have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩
          have hxτ : HasDerivAt (fun r ↦ inner ℝ (c r) e₁) (x' τ) τ := by
            simpa [x', inner_zero_right] using (hc_hd τ hτ').inner ℝ (hasDerivAt_const τ e₁)
          exact ((hc_hd τ hτ').sub (hxτ.smul_const e₁)).sub_const ((t / Real.sqrt 2) • e₂))
        ((hξ'_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    calc ‖ξ s‖ = ‖∫ τ in (0 : ℝ)..s, ξ' τ‖ := by rw [hftc_ξ]
      _ ≤ ∫ τ in (0 : ℝ)..s, ‖ξ' τ‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ D := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            ((hξ'_cont.norm.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc
              (μ := volume) hs.1)
            ((hξ'_cont.norm.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc
              (μ := volume) hs.2)
          have htail : 0 ≤ ∫ τ in s..1, ‖ξ' τ‖ :=
            intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _
          change _ ≤ ∫ τ in (0 : ℝ)..1, ‖ξ' τ‖; linarith
  · have hj1 := ((hc'_cont.norm.sub hx'_cont.abs).const_mul (1 / 2 : ℝ)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hj2 := (hc'_cont.norm.const_mul (M_c ^ 2 * t ^ 4)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hint := intervalIntegral.integral_mono_on zero_le_one
      ((hξ'_cont.norm.const_mul (M_c * t ^ 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hj1.add hj2) fun s _ ↦ by
        have h := mul_le_half_sub_add_sq_mul (α := M_c * t ^ 2) (norm_nonneg (c' s)) (hpyth s)
        rwa [show (M_c * t ^ 2) ^ 2 = M_c ^ 2 * t ^ 4 by ring] at h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hj1 hj2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    exact hint

end AsymptoticHelpers

/-! ### Curvature algebra on a right-angle chord -/

section RotatedFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Rotating an orthonormal pair `(u, v)` by `π / 4` yields the orthonormal pair
`((√2)⁻¹ • (v - u), (√2)⁻¹ • (v + u))`. -/
theorem orthonormal_rotOrthonormal {p : M} {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    Orthonormal ℝ ![(Real.sqrt 2)⁻¹ • (v - u), (Real.sqrt 2)⁻¹ • (v + u)] :=
  orthonormal_rotOrthonormal_inner huv

end RotatedFrame

section CurvatureAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem inner_curvatureTensor_self_right (p : M) (a b c : TangentSpace I p) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) c = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  simpa [real_inner_comm] using
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg p a b c c

/-- Along the chord `(1 - s) • u + s • v` joining two orthonormal tangent vectors `u, v`, the
curvature quadratic form `⟪R(v - u, z) z, v - u⟫` is identically equal to the sectional curvature
`K(u, v)`, independently of `s ∈ ℝ`. -/
theorem inner_curvatureTensor_hingeChord (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) (s : ℝ) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p (v - u)
        ((1 - s) • u + s • v) ((1 - s) • u + s • v)) (v - u) =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p u v := by
  have hz : (1 - s) • u + s • v = u + s • (v - u) := by module
  rw [hz]
  have hR1 : (leviCivitaConnection I M).curvatureTensor p (v - u) (u + s • (v - u)) =
      (leviCivitaConnection I M).curvatureTensor p v u := by
    rw [map_add, map_smul, (leviCivitaConnection I M).curvatureTensor_self, smul_zero, add_zero,
      map_sub, LinearMap.sub_apply, (leviCivitaConnection I M).curvatureTensor_self, sub_zero]
  rw [hR1, map_add, map_smul, inner_add_left, real_inner_smul_left,
    inner_curvatureTensor_self_right p v u (v - u), mul_zero, add_zero, inner_sub_right,
    inner_curvatureTensor_self_right p v u u, sub_zero,
    (leviCivitaConnection I M).curvatureTensor_antisymm p v u, LinearMap.neg_apply,
    inner_neg_left,
    (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg p u v u v,
    real_inner_comm, neg_neg, sectionalCurvature_eq_of_orthonormal _ _ p u v huv]

/-- Evaluating the Levi--Civita curvature quadratic form on the rotated orthonormal pair
`e₁ = (√2)⁻¹ • (v - u)` and `e₂ = (√2)⁻¹ • (v + u)` recovers the sectional curvature `K(u, v)`. -/
theorem inner_curvatureTensor_rotOrthonormal (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p
        ((Real.sqrt 2)⁻¹ • (v - u)) ((Real.sqrt 2)⁻¹ • (v + u)) ((Real.sqrt 2)⁻¹ • (v + u)))
        ((Real.sqrt 2)⁻¹ • (v - u)) =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) p u v := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have he2 : (Real.sqrt 2)⁻¹ • (v + u) =
      Real.sqrt 2 • ((1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v) := by
    have hcoeff : (Real.sqrt 2)⁻¹ = Real.sqrt 2 * (1 / 2 : ℝ) := by
      field_simp [hpos.ne']; linarith [Real.sq_sqrt zero_le_two]
    rw [hcoeff, mul_smul]; congr 1; module
  rw [he2]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [inner_curvatureTensor_hingeChord p huv (1 / 2 : ℝ)]
  field_simp [hpos.ne']

private theorem exists_abs_inner_curvatureTensor_le (p : M) :
    ∃ M_R > 0, ∀ a b c d : TangentSpace I p,
      |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d| ≤
        M_R * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  let T₁ (a b : TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I p :=
    ((leviCivitaConnection I M).curvatureTensor p a b).toContinuousLinearMap
  let T₂ (a : TangentSpace I p) :
      TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p :=
    LinearMap.toContinuousLinearMap
      { toFun := T₁ a, map_add' := fun _ _ ↦ by ext c; simp [T₁],
        map_smul' := fun _ _ ↦ by ext c; simp [T₁] }
  let T₃ : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ]
      TangentSpace I p →L[ℝ] TangentSpace I p :=
    LinearMap.toContinuousLinearMap
      { toFun := T₂, map_add' := fun _ _ ↦ by ext b c; simp [T₂, T₁],
        map_smul' := fun _ _ ↦ by ext b c; simp [T₂, T₁] }
  refine ⟨‖T₃‖ + 1, by positivity, fun a b c d ↦ ?_⟩
  have hnorm : ‖(leviCivitaConnection I M).curvatureTensor p a b c‖ ≤ ‖T₃‖ * ‖a‖ * ‖b‖ * ‖c‖ :=
    calc ‖T₃ a b c‖ ≤ ‖T₃ a b‖ * ‖c‖ := (T₃ a b).le_opNorm c
      _ ≤ ‖T₃ a‖ * ‖b‖ * ‖c‖ := by gcongr; exact (T₃ a).le_opNorm b
      _ ≤ ‖T₃‖ * ‖a‖ * ‖b‖ * ‖c‖ := by gcongr; exact T₃.le_opNorm a
  calc |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d|
      ≤ ‖(leviCivitaConnection I M).curvatureTensor p a b c‖ * ‖d‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T₃‖ * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by gcongr
    _ ≤ (‖T₃‖ + 1) * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
        nlinarith [show 0 ≤ ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ by positivity]

private theorem abs_curvatureTensor_hinge_sub_le (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) {M_R t : ℝ} (hMR_nn : 0 ≤ M_R) (ht_pos : 0 < t)
    (hMR : ∀ a b c d : TangentSpace I p,
      |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d| ≤
        M_R * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    {c c' : TangentSpace I p} (hc : ‖c‖ ≤ 4 * t) :
    let e₁ : TangentSpace I p := (Real.sqrt 2)⁻¹ • (v - u)
    let e₂ : TangentSpace I p := (Real.sqrt 2)⁻¹ • (v + u)
    let x : ℝ := inner ℝ c e₁; let x' : ℝ := inner ℝ c' e₁
    let ξ : TangentSpace I p := c - x • e₁ - (t / Real.sqrt 2) • e₂
    let ξ' : TangentSpace I p := c' - x' • e₁
    let K : ℝ := (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v
    |inner ℝ ((leviCivitaConnection I M).curvatureTensor p c' c c) c' -
        (t ^ 2 / 2) * K * ‖c'‖ ^ 2| ≤
      (32 * M_R + |K| / 2) * t ^ 2 * ‖c'‖ * ‖ξ'‖ + 9 * M_R * t * ‖c'‖ ^ 2 * ‖ξ‖ := by
  intro e₁ e₂ x x' ξ ξ' K
  have he := orthonormal_rotOrthonormal huv
  have he₁ : ‖e₁‖ = 1 := he.norm_eq_one 0; have he₂ : ‖e₂‖ = 1 := he.norm_eq_one 1
  set v₀ : TangentSpace I p := x • e₁ + (t / Real.sqrt 2) • e₂
  set w₀ : TangentSpace I p := x' • e₁
  have hc_eq : c = v₀ + ξ := by simp only [v₀, ξ]; abel
  have hc'_eq : c' = w₀ + ξ' := by simp only [w₀, ξ']; abel
  have hpyth : ‖c'‖ ^ 2 = x' ^ 2 + ‖ξ'‖ ^ 2 := norm_sq_eq_inner_sq_add_norm_sub_sq he₁
  have hw₀_norm : ‖w₀‖ ≤ ‖c'‖ := by
    rw [show ‖w₀‖ = |x'| by rw [norm_smul x' e₁, Real.norm_eq_abs, he₁, mul_one]]
    nlinarith [sq_abs x', sq_nonneg ‖ξ'‖, norm_nonneg c']
  have hξ'_norm : ‖ξ'‖ ≤ ‖c'‖ := by nlinarith [sq_nonneg x', norm_nonneg ξ', norm_nonneg c']
  have hv₀_norm : ‖v₀‖ ≤ 5 * t := by
    have hx_le : |x| ≤ 4 * t :=
      (abs_real_inner_le_norm c e₁).trans (by rw [he₁, mul_one]; exact hc)
    have ht_sq : t / Real.sqrt 2 ≤ t := div_le_self ht_pos.le
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have hadd := norm_add_le (x • e₁) ((t / Real.sqrt 2) • e₂)
    rw [norm_smul x e₁, norm_smul (t / Real.sqrt 2) e₂, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁, he₂, mul_one, mul_one, abs_of_pos (by positivity : 0 < t / Real.sqrt 2)] at hadd
    linarith
  have hmain : inner ℝ ((leviCivitaConnection I M).curvatureTensor p w₀ v₀ v₀) w₀ =
      x' ^ 2 * (t ^ 2 / 2) * K := by
    have hK : inner ℝ ((leviCivitaConnection I M).curvatureTensor p e₁ e₂ e₂) e₁ = K :=
      inner_curvatureTensor_rotOrthonormal p huv
    have hR : (leviCivitaConnection I M).curvatureTensor p w₀ v₀ =
        (x' * (t / Real.sqrt 2)) • (leviCivitaConnection I M).curvatureTensor p e₁ e₂ := by
      simp only [w₀, v₀, map_add, map_smul, LinearMap.smul_apply,
        (leviCivitaConnection I M).curvatureTensor_self, smul_zero, zero_add, smul_smul, mul_comm]
    rw [hR]
    simp only [LinearMap.smul_apply, w₀, v₀, map_add, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, inner_curvatureTensor_self_right p e₁ e₂ e₁,
      mul_zero, zero_add, hK]
    have hdiv : (t / Real.sqrt 2) * (t / Real.sqrt 2) = t ^ 2 / 2 := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt zero_le_two]
    calc x' * (t / Real.sqrt 2 * (x' * (t / Real.sqrt 2) * K))
        = x' ^ 2 * ((t / Real.sqrt 2) * (t / Real.sqrt 2)) * K := by ring
      _ = x' ^ 2 * (t ^ 2 / 2) * K := by rw [hdiv]
  set Q : TangentSpace I p → TangentSpace I p → TangentSpace I p → TangentSpace I p → ℝ :=
    fun a b c₁ d ↦ inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c₁) d
  have htel : Q c' c c c' - (t ^ 2 / 2) * K * ‖c'‖ ^ 2 =
      Q ξ' c c c' + Q w₀ c c ξ' + Q w₀ ξ c w₀ + Q w₀ v₀ ξ w₀ - (t ^ 2 / 2) * K * ‖ξ'‖ ^ 2 := by
    have hd1 : Q c' c c c' - Q w₀ c c c' = Q ξ' c c c' := by
      simp only [Q, hc'_eq, map_add, LinearMap.add_apply, inner_add_left]; ring
    have hd2 : Q w₀ c c c' - Q w₀ c c w₀ = Q w₀ c c ξ' := by
      simp only [Q, hc'_eq, inner_add_right]; ring
    have hd3 : Q w₀ c c w₀ - Q w₀ v₀ c w₀ = Q w₀ ξ c w₀ := by
      simp only [Q, hc_eq, map_add, LinearMap.add_apply, inner_add_left]; ring
    have hd4 : Q w₀ v₀ c w₀ - Q w₀ v₀ v₀ w₀ = Q w₀ v₀ ξ w₀ := by
      simp only [Q, hc_eq, map_add, inner_add_left]; ring
    have h5 : Q w₀ v₀ v₀ w₀ - (t ^ 2 / 2) * K * ‖c'‖ ^ 2 = -(t ^ 2 / 2) * K * ‖ξ'‖ ^ 2 := by
      change inner ℝ ((leviCivitaConnection I M).curvatureTensor p w₀ v₀ v₀) w₀ - _ = _
      rw [hmain, hpyth]; ring
    linarith
  have hb1 : |Q ξ' c c c'| ≤ 16 * M_R * t ^ 2 * ‖c'‖ * ‖ξ'‖ :=
    (hMR _ _ _ _).trans <| by
      linarith [show M_R * ‖ξ'‖ * ‖c‖ * ‖c‖ * ‖c'‖ ≤ M_R * ‖ξ'‖ * (4 * t) * (4 * t) * ‖c'‖ by
        gcongr]
  have hb2 : |Q w₀ c c ξ'| ≤ 16 * M_R * t ^ 2 * ‖c'‖ * ‖ξ'‖ :=
    (hMR _ _ _ _).trans <| by
      linarith [show M_R * ‖w₀‖ * ‖c‖ * ‖c‖ * ‖ξ'‖ ≤ M_R * ‖c'‖ * (4 * t) * (4 * t) * ‖ξ'‖ by
        gcongr]
  have hb3 : |Q w₀ ξ c w₀| ≤ 4 * M_R * t * ‖c'‖ ^ 2 * ‖ξ‖ :=
    (hMR _ _ _ _).trans <| by
      linarith [show M_R * ‖w₀‖ * ‖ξ‖ * ‖c‖ * ‖w₀‖ ≤ M_R * ‖c'‖ * ‖ξ‖ * (4 * t) * ‖c'‖ by gcongr]
  have hb4 : |Q w₀ v₀ ξ w₀| ≤ 5 * M_R * t * ‖c'‖ ^ 2 * ‖ξ‖ :=
    (hMR _ _ _ _).trans <| by
      linarith [show M_R * ‖w₀‖ * ‖v₀‖ * ‖ξ‖ * ‖w₀‖ ≤ M_R * ‖c'‖ * (5 * t) * ‖ξ‖ * ‖c'‖ by
        gcongr]
  have hb5 : |(t ^ 2 / 2) * K * ‖ξ'‖ ^ 2| ≤ (|K| / 2) * t ^ 2 * ‖c'‖ * ‖ξ'‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2),
      abs_of_nonneg (sq_nonneg ‖ξ'‖)]
    have hsq : ‖ξ'‖ ^ 2 ≤ ‖c'‖ * ‖ξ'‖ := by nlinarith [norm_nonneg ξ']
    linarith [show t ^ 2 / 2 * |K| * ‖ξ'‖ ^ 2 ≤ t ^ 2 / 2 * |K| * (‖c'‖ * ‖ξ'‖) by gcongr]
  change |Q c' c c c' - (t ^ 2 / 2) * K * ‖c'‖ ^ 2| ≤ _
  rw [htel]
  linarith [abs_sub (Q ξ' c c c' + Q w₀ c c ξ' + Q w₀ ξ c w₀ + Q w₀ v₀ ξ w₀)
      ((t ^ 2 / 2) * K * ‖ξ'‖ ^ 2),
    abs_add_le (Q ξ' c c c' + Q w₀ c c ξ' + Q w₀ ξ c w₀) (Q w₀ v₀ ξ w₀),
    abs_add_le (Q ξ' c c c' + Q w₀ c c ξ') (Q w₀ ξ c w₀),
    abs_add_le (Q ξ' c c c') (Q w₀ c c ξ')]

/-- Pointwise speed lower bound in normal coordinates along the rotated hinge frame. -/
private theorem hinge_pointwise_speed_lower_bound {p : M} {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) {C₀ M_R t D : ℝ} (hC₀ : 0 < C₀) (hMR_pos : 0 < M_R)
    (ht_pos : 0 < t) (hD_nn : 0 ≤ D)
    (hK6 : |(leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v| / 6 * t ^ 2 ≤ 1 / 2)
    (hMR : ∀ a b c d : TangentSpace I p,
      |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d| ≤
        M_R * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    {w' w : TangentSpace I p} (hw'_norm : ‖w'‖ ≤ 4 * t)
    (hξ_le : ‖w' - inner ℝ w' ((Real.sqrt 2)⁻¹ • (v - u)) • ((Real.sqrt 2)⁻¹ • (v - u)) -
        (t / Real.sqrt 2) • ((Real.sqrt 2)⁻¹ • (v + u))‖ ≤ D)
    (hquad : |inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w) - inner ℝ w w +
      (1 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor p w w' w') w| ≤
        C₀ * ‖w'‖ ^ 3 * ‖w‖ * ‖w‖) :
    let K := (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v
    let e₁ : TangentSpace I p := (Real.sqrt 2)⁻¹ • (v - u)
    let C₁ := (32 * M_R + |K| / 2) / 3; let C₂ := 3 * M_R; let C₃ := 64 * C₀
    Real.sqrt (1 - K / 6 * t ^ 2) * ‖w‖ -
        2 * C₁ * t ^ 2 * ‖w - inner ℝ w e₁ • e₁‖ -
        2 * C₂ * t * ‖w‖ * D - 2 * C₃ * t ^ 3 * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w‖ := by
  intro K e₁ C₁ C₂ C₃
  set σ : ℝ := Real.sqrt (1 - K / 6 * t ^ 2)
  set y : ℝ := ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w‖
  set ξ' : TangentSpace I p := w - inner ℝ w e₁ • e₁
  have hσ_sq : σ ^ 2 = 1 - K / 6 * t ^ 2 :=
    Real.sq_sqrt (by nlinarith [le_abs_self K, sq_nonneg t])
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ :=
    Real.le_sqrt_of_sq_le (by nlinarith [le_abs_self K, sq_nonneg t])
  have hσ_pos : 0 < σ := by linarith
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hquad
  have hcurv := abs_curvatureTensor_hinge_sub_le p huv hMR_pos.le ht_pos hMR hw'_norm (c' := w)
  set B_s : ℝ := C₁ * t ^ 2 * ‖ξ'‖ + C₂ * t * ‖w‖ * D + C₃ * t ^ 3 * ‖w‖
  have hsq_ge : (σ * ‖w‖) ^ 2 - (σ * ‖w‖) * (B_s / σ) ≤ y ^ 2 := by
    rw [show (σ * ‖w‖) ^ 2 - (σ * ‖w‖) * (B_s / σ) =
      (1 - K / 6 * t ^ 2) * ‖w‖ ^ 2 - ‖w‖ * B_s by rw [mul_pow, hσ_sq]; field_simp [hσ_pos.ne']]
    have h1 := (abs_le.mp hquad).1; have h2 := (abs_le.mp hcurv).2
    have h3 : 9 * M_R * t * ‖w‖ ^ 2 *
        ‖w' - inner ℝ w' e₁ • e₁ - (t / Real.sqrt 2) • ((Real.sqrt 2)⁻¹ • (v + u))‖ ≤
        9 * M_R * t * ‖w‖ ^ 2 * D := by gcongr
    have h4 : C₀ * ‖w'‖ ^ 3 * ‖w‖ * ‖w‖ ≤ C₃ * t ^ 3 * ‖w‖ ^ 2 := by
      have hw3 : ‖w'‖ ^ 3 ≤ 64 * t ^ 3 := by
        linarith [pow_le_pow_left₀ (norm_nonneg w') hw'_norm 3]
      linarith [show C₀ * ‖w'‖ ^ 3 * ‖w‖ ^ 2 ≤ C₀ * (64 * t ^ 3) * ‖w‖ ^ 2 by gcongr,
        show C₀ * ‖w'‖ ^ 3 * ‖w‖ * ‖w‖ = C₀ * ‖w'‖ ^ 3 * ‖w‖ ^ 2 by ring,
        show C₀ * (64 * t ^ 3) * ‖w‖ ^ 2 = C₃ * t ^ 3 * ‖w‖ ^ 2 by simp only [C₃]; ring]
    linarith [show ‖w‖ * B_s = (32 * M_R + |K| / 2) / 3 * t ^ 2 * ‖w‖ * ‖ξ'‖ +
      3 * M_R * t * ‖w‖ ^ 2 * D + C₃ * t ^ 3 * ‖w‖ ^ 2 by simp only [B_s, C₁, C₂]; ring]
  have hsub := sub_le_of_sq_sub_mul_le_sq (norm_nonneg _) (by positivity : 0 ≤ B_s / σ) hsq_ge
  have hdiv2 : B_s / σ ≤ 2 * B_s :=
    (div_le_iff₀ hσ_pos).mpr (by nlinarith [show 0 ≤ B_s by positivity])
  simp only [B_s] at hdiv2; linarith

end CurvatureAlgebra

/-! ### Lifted path length and integral speed lower bound -/

section LiftedCurveHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem continuousOn_norm_mfderiv_riemannianExp_comp {p : M} {c : ℝ → TangentSpace I p}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hdom : MapsTo c (Icc 0 1) (expDomain I M p)) :
    ContinuousOn (fun s ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
      (derivWithin c (Icc 0 1) s)‖) (Icc 0 1) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact ((contMDiffOn_riemannianExp (I := I) (M := M) p).continuousOn_norm_mfderiv_apply
    (by simp) (isOpen_expDomain p)).comp
    (hc.continuousOn.prodMk (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
    fun s hs ↦ ⟨hdom hs, mem_univ _⟩

private theorem pathELength_riemannianExp_comp_eq {p : M} {c : ℝ → TangentSpace I p}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (hdom : MapsTo c (Icc 0 1) (expDomain I M p)) :
    pathELength I (riemannianExp I M p ∘ c) 0 1 =
      ENNReal.ofReal (∫ s in (0 : ℝ)..1,
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
          (derivWithin c (Icc 0 1) s)‖) := by
  calc pathELength I (riemannianExp I M p ∘ c) 0 1
      = ∫⁻ s in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I (riemannianExp I M p ∘ c) s (1 : ℝ)‖ₑ :=
        pathELength_eq_lintegral_mfderiv_Ioo
    _ = ∫⁻ s in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
            (derivWithin c (Icc 0 1) s)‖ :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          have hsIcc := Ioo_subset_Icc_self hs
          have hcs := ((hc.differentiableOn one_ne_zero) s hsIcc).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hs.1 hs.2)
          rw [← curveVelocity_apply, curveVelocity_riemannianExp_comp hcs (hdom hsIcc), ofReal_norm]
          rfl
    _ = ∫⁻ s in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
            (derivWithin c (Icc 0 1) s)‖ := setLIntegral_congr Ioo_ae_eq_Ioc
    _ = ENNReal.ofReal (∫ s in (0 : ℝ)..1,
          ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
            (derivWithin c (Icc 0 1) s)‖) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal
            ((continuousOn_norm_mfderiv_riemannianExp_comp hc hdom).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ norm_nonneg _)]

/-- Integral lower bound for a lifted `C¹` tangent curve `c` joining `t • u` to `t • v` inside
`Metric.ball 0 (4 * t)` whose Riemannian length is less than `3 * t`. -/
private theorem integral_hinge_lower_bound {p : M} {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) {R C₀ M_R t : ℝ} (hC₀ : 0 < C₀) (hMR_pos : 0 < M_R)
    (ht_pos : 0 < t) (ht1 : t < 1) (h4tR : 4 * t < R)
    (hK6 : |(leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v| / 6 * t ^ 2 ≤ 1 / 2)
    (hexp : ∀ w' ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w z : TangentSpace I p,
      |inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' z) - inner ℝ w z +
        (1 / 3 : ℝ) * inner ℝ ((leviCivitaConnection I M).curvatureTensor p w w' w') z| ≤
          C₀ * ‖w'‖ ^ 3 * ‖w‖ * ‖z‖)
    (hdistort : ∀ w' ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      (2 : ℝ)⁻¹ * ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) w' w‖)
    (hMR : ∀ a b c d : TangentSpace I p,
      |inner ℝ ((leviCivitaConnection I M).curvatureTensor p a b c) d| ≤
        M_R * ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖)
    {c : ℝ → TangentSpace I p} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    (hc0 : c 0 = t • u) (hc1 : c 1 = t • v)
    (hc_ball : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Metric.ball (0 : TangentSpace I p) (4 * t))
    (hdom : MapsTo c (Icc 0 1) (expDomain I M p))
    (hL_lt : ∫ s in (0 : ℝ)..1,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
        (derivWithin c (Icc 0 1) s)‖ < 3 * t) :
    let K := (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v
    let C₁ := (32 * M_R + |K| / 2) / 3; let C₂ := 3 * M_R; let C₃ := 64 * C₀
    let M_c := 2 * C₁ + 12 * C₂
    Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) -
        (12 * C₃ + 6 * M_c ^ 2 + Real.sqrt 2 * K ^ 2 / 72 + 1) * t ^ 4 ≤
      ∫ s in (0 : ℝ)..1,
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s)
          (derivWithin c (Icc 0 1) s)‖ := by
  intro K C₁ C₂ C₃ M_c
  set e₁ : TangentSpace I p := (Real.sqrt 2)⁻¹ • (v - u)
  set c' : ℝ → TangentSpace I p := derivWithin c (Icc 0 1)
  set ξ' : ℝ → TangentSpace I p := fun s ↦ c' s - inner ℝ (c' s) e₁ • e₁
  set g : ℝ → ℝ := fun s ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c s) (c' s)‖
  set L : ℝ := ∫ s in (0 : ℝ)..1, g s
  set L_E : ℝ := ∫ s in (0 : ℝ)..1, ‖c' s‖
  set D : ℝ := ∫ s in (0 : ℝ)..1, ‖ξ' s‖
  obtain ⟨hD_nn, hE_nn, hLE_ge, hξ_le_D, hamgm⟩ := hinge_coord_bounds huv (M_c := M_c) hc hc0 hc1
  have hc'_cont : ContinuousOn c' (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hnc'_cont : ContinuousOn (fun s ↦ ‖c' s‖) (Icc 0 1) := hc'_cont.norm
  have hnξ'_cont : ContinuousOn (fun s ↦ ‖ξ' s‖) (Icc 0 1) :=
    (hc'_cont.sub ((hc'_cont.inner continuousOn_const).smul continuousOn_const)).norm
  have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_norm_mfderiv_riemannianExp_comp hc hdom
  have hc_ballR : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Metric.ball (0 : TangentSpace I p) R := fun s hs ↦
    Metric.ball_subset_ball h4tR.le (hc_ball s hs)
  have hL_E_le : L_E ≤ 6 * t := by
    have hL_lt' : L < 3 * t := hL_lt
    have hhalf : (2 : ℝ)⁻¹ * L_E ≤ L := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on zero_le_one
        ((hnc'_cont.const_mul _).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hg_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        fun s hs ↦ hdistort (c s) (hc_ballR s hs) (c' s)
    linarith
  set σ : ℝ := Real.sqrt (1 - K / 6 * t ^ 2)
  have hint_pt :
      σ * L_E - 2 * C₁ * t ^ 2 * D - 2 * C₂ * t * L_E * D - 2 * C₃ * t ^ 3 * L_E ≤ L := by
    have hi1 := (hnc'_cont.const_mul σ).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi2 := (hnξ'_cont.const_mul (2 * C₁ * t ^ 2)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hi3 : IntervalIntegrable (fun s ↦ 2 * C₂ * t * ‖c' s‖ * D) volume 0 1 :=
      ((hnc'_cont.const_mul (2 * C₂ * t)).mul continuousOn_const).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hi4 := (hnc'_cont.const_mul (2 * C₃ * t ^ 3)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have hmono := intervalIntegral.integral_mono_on zero_le_one (((hi1.sub hi2).sub hi3).sub hi4)
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s hs ↦
        hinge_pointwise_speed_lower_bound huv hC₀ hMR_pos ht_pos hD_nn hK6 hMR
          (mem_ball_zero_iff.mp (hc_ball s hs)).le (hξ_le_D s hs)
          (hexp (c s) (hc_ballR s hs) (c' s) (c' s))
    rw [intervalIntegral.integral_sub ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hσ_lb : 1 - K / 12 * t ^ 2 - K ^ 2 / 72 * t ^ 4 ≤ σ := by
    have hx_abs : |K / 6 * t ^ 2| ≤ 1 / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg t)]
      exact hK6
    linarith [one_sub_half_sub_half_sq_le_sqrt_one_sub hx_abs,
      show (K / 6 * t ^ 2) / 2 = K / 12 * t ^ 2 by ring,
      show (K / 6 * t ^ 2) ^ 2 / 2 = K ^ 2 / 72 * t ^ 4 by ring]
  exact hinge_combine_lower_bound (by positivity) (by positivity) ht_pos ht1 hD_nn hE_nn hL_E_le
    hLE_ge (Real.le_sqrt_of_sq_le (by nlinarith [le_abs_self K, sq_nonneg t])) hσ_lb hint_pt hamgm

end LiftedCurveHelpers

/-! ### Small-radius hinge distance expansion and sectional curvature sign criteria -/

section HingeExpansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Upper bound on the right-angle geodesic hinge distance.** Along the straight tangent chord
between `t • u` and `t • v`, the exponential pullback metric has constant curvature term and yields
`dist (exp_p (t • u)) (exp_p (t • v)) ≤ √2 t (1 - K(u, v) / 12 · t²) + C t⁴` for small `t > 0`. -/
theorem exists_dist_riemannianExp_hinge_le (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    ∃ r > 0, ∃ C > 0, ∀ t ∈ Ioo (0 : ℝ) r,
      dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ≤
        Real.sqrt 2 * t *
            (1 - (leviCivitaConnection I M).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection I) p u v / 12 * t ^ 2) +
          C * t ^ 4 := by
  obtain ⟨r₀, hr₀, C₀, hC₀, hdom, hexp⟩ :=
    exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) (M := M) p
  set K : ℝ := (leviCivitaConnection I M).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) p u v
  set r : ℝ := min (min r₀ 1) (1 / (|K| + 1))
  have hu : ‖u‖ = 1 := huv.norm_eq_one 0; have hv : ‖v‖ = 1 := huv.norm_eq_one 1
  have huv0 : inner ℝ u v = 0 := huv.2 (by decide : (0 : Fin 2) ≠ 1)
  have hvu0 : inner ℝ v u = 0 := by rw [real_inner_comm, huv0]
  have hvu_norm : ‖v - u‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu, hv, huv0, hvu0]; norm_num
  have hchord_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - s) • u + s • v‖ ≤ 1 := fun s hs ↦ by
    have hsq : ‖(1 - s) • u + s • v‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, huv0, hvu0]
      nlinarith [hs.1, hs.2]
    nlinarith [norm_nonneg ((1 - s) • u + s • v)]
  refine ⟨r, lt_min (lt_min hr₀ zero_lt_one) (by positivity), Real.sqrt 2 * C₀ / 2,
    by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_r₀ : t < r₀ := lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_left _ _))
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hkt : |K| * t < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < |K| + 1)).mp
      (lt_of_lt_of_le ht.2 (min_le_right _ _))]
  have hseg_ball : ∀ z ∈ segment ℝ (t • u) (t • v), z ∈ Metric.ball (0 : TangentSpace I p) r₀ := by
    rintro z hz; rw [segment_eq_image] at hz; obtain ⟨s, hs, rfl⟩ := hz; dsimp only
    rw [mem_ball_zero_iff, show (1 - s) • (t • u) + s • (t • v) = t • ((1 - s) • u + s • v) by
      module, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    nlinarith [hchord_le s hs]
  set B : ℝ := Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) + Real.sqrt 2 * C₀ / 2 * t ^ 4
  have hB_nn : 0 ≤ B := by
    have hkt2 : |K| * t ^ 2 ≤ |K| * t := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg K)
    have h1 : 0 ≤ 1 - K / 12 * t ^ 2 := by nlinarith [le_abs_self K, sq_nonneg t]
    exact add_nonneg (by positivity) (by positivity)
  have hed : edist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ≤
      ENNReal.ofReal B := by
    refine IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (fun z hz ↦ (contMDiffAt_riemannianExp (hdom (hseg_ball z hz))).of_le (by simp))
      (fun z hz ↦ ?_)
    have hzball := hseg_ball z hz
    rw [segment_eq_image] at hz; obtain ⟨s, hs, rfl⟩ := hz; dsimp only at hzball ⊢
    set w : TangentSpace I p := t • v - t • u
    have hw_eq : w = t • (v - u) := by simp only [w, smul_sub]
    have hz_eq : (1 - s) • (t • u) + s • (t • v) = t • ((1 - s) • u + s • v) := by module
    have hquad := hexp _ hzball w w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hquad
    have hcurv : inner ℝ ((leviCivitaConnection I M).curvatureTensor p w
        ((1 - s) • (t • u) + s • (t • v)) ((1 - s) • (t • u) + s • (t • v))) w = K * t ^ 4 := by
      rw [hw_eq, hz_eq]
      simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
      rw [inner_curvatureTensor_hingeChord p huv s]; ring
    have hw_sq : ‖w‖ ^ 2 = 2 * t ^ 2 := by
      rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hvu_norm, mul_pow,
        Real.sq_sqrt zero_le_two]; ring
    have hz_norm : ‖(1 - s) • (t • u) + s • (t • v)‖ ≤ t := by
      rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; nlinarith [hchord_le s hs]
    have herr_le : C₀ * ‖(1 - s) • (t • u) + s • (t • v)‖ ^ 3 * ‖w‖ * ‖w‖ ≤ 2 * C₀ * t ^ 5 := by
      have hz3 : ‖(1 - s) • (t • u) + s • (t • v)‖ ^ 3 ≤ t ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) hz_norm 3
      linarith [show C₀ * ‖(1 - s) • (t • u) + s • (t • v)‖ ^ 3 * ‖w‖ ^ 2 ≤
        C₀ * t ^ 3 * (2 * t ^ 2) by rw [hw_sq]; gcongr]
    set y : ℝ := ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      ((1 - s) • (t • u) + s • (t • v)) w‖
    have hnorm_sq : y ^ 2 ≤ 2 * t ^ 2 - K / 3 * t ^ 4 + 2 * C₀ * t ^ 5 := by
      have h1 := (abs_le.mp hquad).2; rw [hw_sq, hcurv] at h1; linarith
    have hB_sq : 2 * t ^ 2 - K / 3 * t ^ 4 + 2 * C₀ * t ^ 5 ≤ B ^ 2 := by
      have hid : B ^ 2 - (2 * t ^ 2 - K / 3 * t ^ 4 + 2 * C₀ * t ^ 5) =
          2 * t ^ 2 * (-(K / 6) * t ^ 2 + C₀ * t ^ 3) ^ 2 / 4 := by
        calc B ^ 2 - (2 * t ^ 2 - K / 3 * t ^ 4 + 2 * C₀ * t ^ 5)
            = Real.sqrt 2 ^ 2 * t ^ 2 * (1 - K / 12 * t ^ 2 + C₀ / 2 * t ^ 3) ^ 2 -
              (2 * t ^ 2 - K / 3 * t ^ 4 + 2 * C₀ * t ^ 5) := by simp only [B]; ring
          _ = 2 * t ^ 2 * (-(K / 6) * t ^ 2 + C₀ * t ^ 3) ^ 2 / 4 := by
              rw [Real.sq_sqrt zero_le_two]; ring
      linarith [show 0 ≤ 2 * t ^ 2 * (-(K / 6) * t ^ 2 + C₀ * t ^ 3) ^ 2 / 4 by positivity]
    nlinarith [sq_nonneg (y - B), norm_nonneg (mfderiv 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p) ((1 - s) • (t • u) + s • (t • v)) w)]
  rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp hed

/-- **Lower bound on the right-angle geodesic hinge distance.** Every `C¹` curve joining
`exp_p (t • u)` and `exp_p (t • v)` either escapes the normal ball of radius `4 * t` (having length
at least `3 * t`) or lifts to the tangent space with length bounded below by
`√2 t (1 - K(u, v) / 12 · t²) - C t⁴`. -/
theorem exists_le_dist_riemannianExp_hinge (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    ∃ r > 0, ∃ C > 0, ∀ t ∈ Ioo (0 : ℝ) r,
      Real.sqrt 2 * t *
          (1 - (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) p u v / 12 * t ^ 2) -
        C * t ^ 4 ≤
      dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) := by
  obtain ⟨r₁, hr₁, C₀, hC₀, _, hexp⟩ :=
    exists_abs_inner_mfderiv_riemannianExp_sub_le (I := I) (M := M) p
  obtain ⟨r₂, hr₂, hU₂, hdist₂, -⟩ :=
    exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p (c := 2) one_lt_two
  obtain ⟨M_R, hMR_pos, hMR⟩ := exists_abs_inner_curvatureTensor_le (I := I) (M := M) p
  set R : ℝ := min r₁ r₂
  have hR : IsNormalDomain I M p (Metric.ball 0 R) :=
    hU₂.ball (Metric.ball_subset_ball (min_le_right _ _)) (lt_min hr₁ hr₂)
  set K : ℝ := (leviCivitaConnection I M).sectionalCurvature
    (isMetricCompatible_leviCivitaConnection I) p u v
  set C₁ : ℝ := (32 * M_R + |K| / 2) / 3; set C₂ : ℝ := 3 * M_R; set C₃ : ℝ := 64 * C₀
  set M_c : ℝ := 2 * C₁ + 12 * C₂
  set C_tot : ℝ := 12 * C₃ + 6 * M_c ^ 2 + Real.sqrt 2 * K ^ 2 / 72 + 1
  set r : ℝ := min (min (R / 5) 1) (1 / (|K| + 1))
  have hu : ‖u‖ = 1 := huv.norm_eq_one 0; have hv : ‖v‖ = 1 := huv.norm_eq_one 1
  refine ⟨r, lt_min (lt_min (by positivity) zero_lt_one) (by positivity), C_tot,
    by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have h4tR : 4 * t < R := by
    linarith [lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_left _ _))]
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hkt : |K| * t < 1 := by
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < |K| + 1)).mp
      (lt_of_lt_of_le ht.2 (min_le_right _ _))]
  have hK6 : |K| / 6 * t ^ 2 ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left (show t ^ 2 ≤ t by nlinarith) (abs_nonneg K)]
  have hbound3t : Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) - C_tot * t ^ 4 ≤ 3 * t := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hmul : Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) ≤ 2 * t * (3 / 2) :=
      mul_le_mul (by nlinarith) (by nlinarith [neg_abs_le K, sq_nonneg t])
        (by nlinarith [le_abs_self K, sq_nonneg t]) (by positivity)
    nlinarith [pow_pos ht_pos 4, show 0 < C_tot by positivity]
  have htu : t • u ∈ Metric.ball (0 : TangentSpace I p) R :=
    smul_mem_ball_zero hu ht_pos (by linarith)
  have htv : t • v ∈ Metric.ball (0 : TangentSpace I p) R :=
    smul_mem_ball_zero hv ht_pos (by linarith)
  have hed : ENNReal.ofReal (Real.sqrt 2 * t * (1 - K / 12 * t ^ 2) - C_tot * t ^ 4) ≤
      edist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) := by
    rw [IsRiemannianManifold.out (I := I)]
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    by_cases hmaps : MapsTo γ (Icc 0 1) (riemannianExp I M p '' Metric.ball 0 (4 * t))
    · by_cases hlong : ENNReal.ofReal (3 * t) ≤ pathELength I γ 0 1
      · exact (ENNReal.ofReal_le_ofReal hbound3t).trans hlong
      push Not at hlong
      have hsubU : Metric.ball (0 : TangentSpace I p) (4 * t) ⊆ Metric.ball 0 R :=
        Metric.ball_subset_ball h4tR.le
      have hmapsU := hmaps.mono_right (image_mono hsubU)
      set c : ℝ → TangentSpace I p := riemannianLog I M p (Metric.ball 0 R) ∘ γ
      have hc : ContDiffOn ℝ 1 c (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp <|
        (hR.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hmapsU
      have hc_ball : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Metric.ball (0 : TangentSpace I p) (4 * t) := by
        intro s hs; obtain ⟨w, hw, hws⟩ := hmaps hs
        simpa [c, ← hws, hR.riemannianLog_riemannianExp (hsubU hw)] using hw
      have hdom_c : MapsTo c (Icc 0 1) (expDomain I M p) := fun s hs ↦
        hR.subset_expDomain (hsubU (hc_ball s hs))
      have hcongr : pathELength I γ 0 1 = pathELength I (riemannianExp I M p ∘ c) 0 1 :=
        pathELength_congr fun s hs ↦ (riemannianExp_riemannianLog (hmapsU hs)).symm
      rw [hcongr, pathELength_riemannianExp_comp_eq hc hdom_c] at hlong ⊢
      refine ENNReal.ofReal_le_ofReal <| integral_hinge_lower_bound huv hC₀ hMR_pos ht_pos ht1
        h4tR hK6 (fun w' hw' ↦ hexp w' (Metric.ball_subset_ball (min_le_left _ _) hw'))
        (fun w' hw' w ↦ (hdist₂ w' (Metric.ball_subset_ball (min_le_right _ _) hw') w).1)
        hMR hc (by simp [c, hγ0, hR.riemannianLog_riemannianExp htu])
        (by simp [c, hγ1, hR.riemannianLog_riemannianExp htv]) hc_ball hdom_c ?_
      by_contra hge; push Not at hge
      exact (not_le_of_gt hlong) (ENNReal.ofReal_le_ofReal hge)
    · simp only [MapsTo, not_forall] at hmaps; obtain ⟨s₀, hs₀, hγs₀⟩ := hmaps
      rw [hR.image_riemannianExp_ball (Metric.ball_subset_ball h4tR.le), Metric.mem_eball',
        not_lt] at hγs₀
      have hed0 : edist p (γ 0) = ENNReal.ofReal t := by
        rw [hγ0, hR.edist_riemannianExp_eq_of_mem_ball subset_rfl htu, ← ofReal_norm,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu, mul_one]
      have hed_seg : ENNReal.ofReal (3 * t) ≤ edist (γ 0) (γ s₀) := by
        have htri : ENNReal.ofReal t + ENNReal.ofReal (3 * t) ≤
            ENNReal.ofReal t + edist (γ 0) (γ s₀) := by
          rw [← ENNReal.ofReal_add ht_pos.le (by positivity), show t + 3 * t = 4 * t by ring,
            ← hed0]
          exact hγs₀.trans (edist_triangle p (γ 0) (γ s₀))
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri
      exact (ENNReal.ofReal_le_ofReal hbound3t).trans <| hed_seg.trans <|
        (IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hs₀.2))
          hs₀.1).trans (pathELength_mono le_rfl hs₀.2)
  rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

/-- **Small-radius right-angle geodesic hinge distance expansion.** For any orthonormal pair
`u, v ∈ T_p M`,
`dist (exp_p (t • u)) (exp_p (t • v)) = √2 t (1 - K(u, v) / 12 · t²) + O(t⁴)` as `t → 0⁺`. -/
theorem isBigO_dist_riemannianExp_hinge_sub (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    (fun t : ℝ ↦ dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) -
        Real.sqrt 2 * t *
          (1 - (leviCivitaConnection I M).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection I) p u v / 12 * t ^ 2))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4) := by
  obtain ⟨r₁, hr₁, C₁, _, hup⟩ := exists_dist_riemannianExp_hinge_le (I := I) (M := M) p huv
  obtain ⟨r₂, hr₂, C₂, _, hlo⟩ := exists_le_dist_riemannianExp_hinge (I := I) (M := M) p huv
  refine isBigO_iff.mpr ⟨max C₁ C₂, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₁ hr₂)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht.1 4), abs_le]
  have h1 := hup t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have h2 := hlo t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  exact ⟨by nlinarith [le_max_right C₁ C₂, pow_pos ht.1 4],
    by nlinarith [le_max_left C₁ C₂, pow_pos ht.1 4]⟩

/-- **Squared small-radius right-angle geodesic hinge expansion.** For any orthonormal pair
`u, v ∈ T_p M`,
`dist (exp_p (t • u)) (exp_p (t • v))² = 2 t² - K(u, v) / 3 · t⁴ + O(t⁵)` as `t → 0⁺`. -/
theorem isBigO_dist_sq_riemannianExp_hinge_sub (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    (fun t : ℝ ↦ dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ^ 2 -
        (2 * t ^ 2 - (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v / 3 * t ^ 4))
      =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 5) :=
  isBigO_hinge_sq_sub_of_isBigO_hinge_sub (isBigO_dist_riemannianExp_hinge_sub p huv)

private theorem eventually_dist_sq_add_dist_sq_eq (p : M) {u v : TangentSpace I p}
    (huv : Orthonormal ℝ ![u, v]) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      dist p (riemannianExp I M p (t • u)) ^ 2 + dist p (riemannianExp I M p (t • v)) ^ 2 =
        2 * t ^ 2 := by
  obtain ⟨r, hr, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hu : ‖u‖ = 1 := huv.norm_eq_one 0; have hv : ‖v‖ = 1 := huv.norm_eq_one 1
  filter_upwards [Ioo_mem_nhdsGT hr] with t htr
  rw [hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (smul_mem_ball_zero hu htr.1 htr.2),
    hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (smul_mem_ball_zero hv htr.1 htr.2),
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos htr.1, hu, hv]; ring

/-- If `dist (exp_p (t • u)) (exp_p (t • v))² ≤ 2 t²` eventually as `t → 0⁺`, then `0 ≤ K(u, v)`. -/
theorem sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le (p : M)
    {u v : TangentSpace I p} (huv : Orthonormal ℝ ![u, v])
    (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ^ 2 ≤ 2 * t ^ 2) :
    0 ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v :=
  nonneg_of_isBigO_hinge_sq_sub_of_eventually_le
    (isBigO_dist_sq_riemannianExp_hinge_sub p huv) hle

/-- Intrinsic Pythagorean formulation of `sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le`:
if `dist (exp_p (t • u)) (exp_p (t • v))² ≤ dist p (exp_p (t • u))² + dist p (exp_p (t • v))²`
eventually as `t → 0⁺`, then `0 ≤ K(u, v)`. -/
theorem sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le_add (p : M)
    {u v : TangentSpace I p} (huv : Orthonormal ℝ ![u, v])
    (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ^ 2 ≤
        dist p (riemannianExp I M p (t • u)) ^ 2 + dist p (riemannianExp I M p (t • v)) ^ 2) :
    0 ≤ (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v :=
  sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le p huv <| by
    filter_upwards [hle, eventually_dist_sq_add_dist_sq_eq p huv] with t ht heq; linarith

/-- Dual of `sectionalCurvature_nonneg_of_eventually_dist_sq_hinge_le`: if
`2 t² ≤ dist (exp_p (t • u)) (exp_p (t • v))²` eventually as `t → 0⁺`, then `K(u, v) ≤ 0`. -/
theorem sectionalCurvature_nonpos_of_eventually_le_dist_sq_hinge (p : M)
    {u v : TangentSpace I p} (huv : Orthonormal ℝ ![u, v])
    (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      2 * t ^ 2 ≤ dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ^ 2) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 :=
  nonpos_of_isBigO_hinge_sq_sub_of_eventually_le
    (isBigO_dist_sq_riemannianExp_hinge_sub p huv) hle

/-- Intrinsic Pythagorean formulation of `sectionalCurvature_nonpos_of_eventually_le_dist_sq_hinge`:
if `dist p (exp_p (t • u))² + dist p (exp_p (t • v))² ≤ dist (exp_p (t • u)) (exp_p (t • v))²`
eventually as `t → 0⁺`, then `K(u, v) ≤ 0`. -/
theorem sectionalCurvature_nonpos_of_eventually_add_le_dist_sq_hinge (p : M)
    {u v : TangentSpace I p} (huv : Orthonormal ℝ ![u, v])
    (hle : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      dist p (riemannianExp I M p (t • u)) ^ 2 + dist p (riemannianExp I M p (t • v)) ^ 2 ≤
        dist (riemannianExp I M p (t • u)) (riemannianExp I M p (t • v)) ^ 2) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 :=
  sectionalCurvature_nonpos_of_eventually_le_dist_sq_hinge p huv <| by
    filter_upwards [hle, eventually_dist_sq_add_dist_sq_eq p huv] with t ht heq; linarith

end HingeExpansion

/-! ### Concrete flat Euclidean and asymptotic sharpness witnesses -/

section Witnesses

/-- Concrete flat witness in `EuclideanSpace ℝ (Fin 2)`: the standard orthonormal basis at `0`
realizes exact equality `dist (exp_0 (t • e₀)) (exp_0 (t • e₁))² = 2 t²` and `K = 0`. -/
theorem euclideanSpace_fin_two_hinge_witness :
    let p : EuclideanSpace ℝ (Fin 2) := 0
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p := EuclideanSpace.single 0 (1 : ℝ)
    let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p := EuclideanSpace.single 1 (1 : ℝ)
    Orthonormal ℝ ![u, v] ∧
      (∀ t : ℝ,
        dist (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p (t • u))
          (riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) p (t • v)) ^ 2 =
        2 * t ^ 2) ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p u v = 0 := by
  intro p u v
  have hs (i j : Fin 2) :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  have hs' (i j : Fin 2) :
      @inner ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) _
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        if i = j then (1 : ℝ) else 0 := hs i j
  have huv : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [u, v, hs']
  refine ⟨huv, fun t ↦ ?_, ?_⟩
  · simp only [riemannianExp_model_space, p, zero_add]
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
    have htu : NormedSpace.fromTangentSpace p (t • u) = t • EuclideanSpace.single 0 (1 : ℝ) := rfl
    have htv : NormedSpace.fromTangentSpace p (t • v) = t • EuclideanSpace.single 1 (1 : ℝ) := rfl
    rw [htu, htv, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hs 0 0, hs 0 1, hs 1 0, hs 1 1]; norm_num; ring
  · rw [sectionalCurvature_eq_of_orthonormal _ _ p u v huv,
      curvatureTensor_leviCivitaConnection_model_space p]; simp

/-- Sharpness witness for `nonneg_of_isBigO_hinge_sub_of_eventually_sq_le`:
`φ(t) = √2 t (1 + t²)` obeys the hinge expansion with `κ = -12 < 0` and satisfies both
`φ(t)² ≤ 2 t` and `2 t² ≤ φ(t)²` eventually as `t → 0⁺`. -/
theorem hinge_asymptotic_sharpness_witness :
    let φ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * t * (1 + t ^ 2)
    let κ : ℝ := -12
    (fun t ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2))
        =O[nhdsWithin 0 (Ioi 0)] (fun t ↦ t ^ 4) ∧
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), φ t ^ 2 ≤ 2 * t) ∧
      (∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 2 * t ^ 2 ≤ φ t ^ 2) ∧
      κ < 0 := by
  intro φ κ
  have hφ2 (t : ℝ) : φ t ^ 2 = 2 * t ^ 2 * (1 + t ^ 2) ^ 2 := by
    simp only [φ, mul_pow, Real.sq_sqrt zero_le_two]
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [show (fun t : ℝ ↦ φ t - Real.sqrt 2 * t * (1 - κ / 12 * t ^ 2)) = 0 by
      funext t; simp only [φ, κ, Pi.zero_apply]; ring]; exact isBigO_zero _ _
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [hφ2]; have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    nlinarith [ht.1, show t * (1 + t ^ 2) ^ 2 ≤ 1 by nlinarith [ht.1, ht.2, ht2]]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hφ2]; nlinarith [sq_nonneg t, show 1 ≤ (1 + t ^ 2) ^ 2 by nlinarith [sq_nonneg t]]

end Witnesses

end TauCeti.Manifold
