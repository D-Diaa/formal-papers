module

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.Geometry.SpaceForm.RadialArea.Hyperbolic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geodesic Interpolation and Ball Intersections in Hyperbolic Space

Intrinsic geodesic interpolation, sharp concentric-ball sandwich inclusions for intersections of
two geodesic balls, and a universal upper volume bound on the intersection of two geodesic balls
in the constant curvature `-1` hyperbolic space `SpaceForm.HyperbolicSpace n (-1)`.

## Main declarations

* **Geodesic interpolation**: `SpaceForm.HyperbolicSpace.geodesicPoint`,
  `SpaceForm.HyperbolicSpace.coe_toHyperboloid_geodesicPoint`,
  `SpaceForm.HyperbolicSpace.geodesicPoint_of_not_mem`,
  `SpaceForm.HyperbolicSpace.geodesicPoint_self`,
  `SpaceForm.HyperbolicSpace.geodesicPoint_zero`,
  `SpaceForm.HyperbolicSpace.geodesicPoint_dist`,
  `SpaceForm.HyperbolicSpace.cosh_dist_geodesicPoint`,
  `SpaceForm.HyperbolicSpace.dist_left_geodesicPoint`,
  `SpaceForm.HyperbolicSpace.dist_geodesicPoint_right`,
  `SpaceForm.HyperbolicSpace.hyperboloidToPoincare_geodesicPoint_origin`.
* **Sharp ball-intersection inclusions**: `SpaceForm.HyperbolicSpace.ball_subset_inter_ball`,
  `SpaceForm.HyperbolicSpace.inter_ball_subset_ball_add_log_two`,
  `SpaceForm.HyperbolicSpace.inter_ball_subset_ball_add_one`, and their `origin` specializations
  `SpaceForm.HyperbolicSpace.ball_subset_inter_ball_origin`,
  `SpaceForm.HyperbolicSpace.inter_ball_subset_ball_add_log_two_origin`,
  `SpaceForm.HyperbolicSpace.inter_ball_subset_ball_add_one_origin`,
  `SpaceForm.HyperbolicSpace.hyperboloidToPoincare_inter_center_origin`.
* **Ball volume and intersection volume bounds**:
  `SpaceForm.HyperbolicSpace.measure_closedBall_eq_origin`,
  `SpaceForm.HyperbolicSpace.measure_closedBall_eq_integral`,
  `SpaceForm.HyperbolicSpace.measure_closedBall_le_exp`,
  `SpaceForm.HyperbolicSpace.ballInterConst` (`_def`, `_pos`),
  `SpaceForm.HyperbolicSpace.measure_inter_ball_le`.
* **Non-vacuity witness**: `SpaceForm.HyperbolicSpace.exists_ball_inter_ball_witness`.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace SpaceForm.HyperbolicSpace

section GeodesicInterpolation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "M" => ℝ × EuclideanSpace ℝ (Fin n)

private lemma cosh_dist_unit (x y : HyperbolicSpace n (-1)) :
    Real.cosh (dist x y) = -TauCeti.lorentzForm (x.toHyperboloid : M) y.toHyperboloid := by
  simpa [neg_neg, Real.sqrt_one, one_mul] using
    cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) x y

private lemma dist_eq_of_cosh_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  have h1 := Real.cosh_le_cosh.mp h.le
  have h2 := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
  exact le_antisymm h1 h2

private lemma sinh_div_one_add_cosh (x : ℝ) :
    Real.sinh x / (1 + Real.cosh x) = Real.tanh (x / 2) := by
  have h2s := Real.sinh_two_mul (x / 2)
  have h2c := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2s h2c
  have h1c : 1 + Real.cosh x = 2 * Real.cosh (x / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  rw [h2s, h1c, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (x / 2)).ne']

private lemma geodesicPoint_mem_hyperboloid {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (hxy : x ≠ y) (ht0 : 0 ≤ t) (htd : t ≤ dist x y) :
    (Real.sinh (dist x y - t) / Real.sinh (dist x y)) • (x.toHyperboloid : M) +
        (Real.sinh t / Real.sinh (dist x y)) • (y.toHyperboloid : M) ∈
      TauCeti.hyperboloid E := by
  set d := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hst : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
  have hsdt : 0 ≤ Real.sinh (d - t) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr htd)
  have hx1 : 0 < (x.toHyperboloid : M).1 := by rw [toHyperboloid_def]; exact x.val.time_pos
  have hy1 : 0 < (y.toHyperboloid : M).1 := by rw [toHyperboloid_def]; exact y.val.time_pos
  have hfst : 0 < ((Real.sinh (d - t) / Real.sinh d) • (x.toHyperboloid : M) +
      (Real.sinh t / Real.sinh d) • (y.toHyperboloid : M)).1 := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have h1 : 0 < Real.sinh (d - 0) / Real.sinh d * (x.toHyperboloid : M).1 := by
        rw [sub_zero, div_self hsd.ne', one_mul]; exact hx1
      have h2 : 0 ≤ Real.sinh 0 / Real.sinh d * (y.toHyperboloid : M).1 := by positivity
      linarith
    · have h1 : 0 ≤ Real.sinh (d - t) / Real.sinh d * (x.toHyperboloid : M).1 := by positivity
      have h2 : 0 < Real.sinh t / Real.sinh d * (y.toHyperboloid : M).1 :=
        mul_pos (div_pos (Real.sinh_pos_iff.mpr ht_pos) hsd) hy1
      linarith
  have hmink : TauCeti.minkowskiNormSq
      ((Real.sinh (d - t) / Real.sinh d) • (x.toHyperboloid : M) +
        (Real.sinh t / Real.sinh d) • (y.toHyperboloid : M)) = 1 := by
    have hself := TauCeti.lorentzForm_self
      ((Real.sinh (d - t) / Real.sinh d) • (x.toHyperboloid : M) +
        (Real.sinh t / Real.sinh d) • (y.toHyperboloid : M))
    have hxx : TauCeti.lorentzForm (x.toHyperboloid : M) x.toHyperboloid = -1 := by
      rw [toHyperboloid_def]; exact x.val.lorentzForm_self_eq_neg_one
    have hyy : TauCeti.lorentzForm (y.toHyperboloid : M) y.toHyperboloid = -1 := by
      rw [toHyperboloid_def]; exact y.val.lorentzForm_self_eq_neg_one
    have hxy_f : TauCeti.lorentzForm (x.toHyperboloid : M) y.toHyperboloid = -Real.cosh d := by
      linarith [cosh_dist_unit x y]
    have hyx_f : TauCeti.lorentzForm (y.toHyperboloid : M) x.toHyperboloid = -Real.cosh d := by
      rw [TauCeti.lorentzForm_comm]; exact hxy_f
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxx, hyy, hxy_f, hyx_f]
      at hself
    have hid : Real.sinh (d - t) ^ 2 + Real.sinh t ^ 2 +
        2 * Real.sinh (d - t) * Real.sinh t * Real.cosh d = Real.sinh d ^ 2 := by
      have hcd : Real.cosh d =
          Real.cosh (d - t) * Real.cosh t + Real.sinh (d - t) * Real.sinh t := by
        simpa only [sub_add_cancel] using Real.cosh_add (d - t) t
      have hsd_eq : Real.sinh d =
          Real.sinh (d - t) * Real.cosh t + Real.cosh (d - t) * Real.sinh t := by
        simpa only [sub_add_cancel] using Real.sinh_add (d - t) t
      rw [hcd, hsd_eq]
      linear_combination -Real.sinh (d - t) ^ 2 * Real.cosh_sq_sub_sinh_sq t -
        Real.sinh t ^ 2 * Real.cosh_sq_sub_sinh_sq (d - t)
    have hquad : (Real.sinh (d - t) / Real.sinh d) ^ 2 + (Real.sinh t / Real.sinh d) ^ 2 +
        2 * (Real.sinh (d - t) / Real.sinh d) * (Real.sinh t / Real.sinh d) * Real.cosh d = 1 := by
      field_simp [hsd.ne']; linarith
    linarith
  exact TauCeti.mem_hyperboloid.mpr ⟨hfst, hmink⟩

/-- The point at hyperbolic distance `t` along the unit-speed geodesic segment from `x` to `y` in
`HyperbolicSpace n (-1)` for `x ≠ y` and `0 ≤ t ≤ dist x y`, totalized to `x` outside that
domain. -/
def geodesicPoint (x y : HyperbolicSpace n (-1)) (t : ℝ) : HyperbolicSpace n (-1) := by
  classical
  exact if h : x ≠ y ∧ 0 ≤ t ∧ t ≤ dist x y then
    ⟨HyperboloidSpace.ofHyperboloid
      ⟨(Real.sinh (dist x y - t) / Real.sinh (dist x y)) • (x.toHyperboloid : M) +
          (Real.sinh t / Real.sinh (dist x y)) • (y.toHyperboloid : M),
        geodesicPoint_mem_hyperboloid h.1 h.2.1 h.2.2⟩⟩
  else x

/-- Ambient Minkowski coordinates of `geodesicPoint x y t` for `x ≠ y` and `0 ≤ t ≤ dist x y`. -/
theorem coe_toHyperboloid_geodesicPoint {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (hxy : x ≠ y) (ht0 : 0 ≤ t) (htd : t ≤ dist x y) :
    ((geodesicPoint x y t).toHyperboloid : M) =
      (Real.sinh (dist x y - t) / Real.sinh (dist x y)) • (x.toHyperboloid : M) +
        (Real.sinh t / Real.sinh (dist x y)) • (y.toHyperboloid : M) := by
  dsimp only [geodesicPoint]
  rw [dite_eq_left ⟨hxy, ht0, htd⟩, toHyperboloid_def,
    HyperboloidSpace.val_toHyperboloid_ofHyperboloid]

/-- Outside the geodesic-segment domain `x ≠ y ∧ 0 ≤ t ∧ t ≤ dist x y`, `geodesicPoint x y t`
defaults to `x`. -/
theorem geodesicPoint_of_not_mem {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (h : ¬ (x ≠ y ∧ 0 ≤ t ∧ t ≤ dist x y)) : geodesicPoint x y t = x := by
  dsimp only [geodesicPoint]
  exact dite_eq_right h

/-- Geodesic interpolation from a point to itself returns that point. -/
@[simp, grind =] theorem geodesicPoint_self (x : HyperbolicSpace n (-1)) (t : ℝ) :
    geodesicPoint x x t = x :=
  geodesicPoint_of_not_mem (fun h ↦ h.1 rfl)

/-- Geodesic interpolation at parameter `t = 0` recovers the starting point `x`. -/
@[simp, grind =] theorem geodesicPoint_zero (x y : HyperbolicSpace n (-1)) :
    geodesicPoint x y 0 = x := by
  by_cases hxy : x = y
  · subst hxy; exact geodesicPoint_self x 0
  · apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [← toHyperboloid_def, ← toHyperboloid_def,
      coe_toHyperboloid_geodesicPoint hxy le_rfl dist_nonneg]
    have hsd : Real.sinh (dist x y) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
    simp [div_self hsd]

/-- Geodesic interpolation at parameter `t = dist x y` reaches the endpoint `y`. -/
@[simp, grind =] theorem geodesicPoint_dist (x y : HyperbolicSpace n (-1)) :
    geodesicPoint x y (dist x y) = y := by
  by_cases hxy : x = y
  · subst hxy; exact geodesicPoint_self x _
  · apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [← toHyperboloid_def, ← toHyperboloid_def,
      coe_toHyperboloid_geodesicPoint hxy dist_nonneg le_rfl]
    have hsd : Real.sinh (dist x y) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
    simp [div_self hsd]

/-- **Hyperbolic cosine law along a geodesic segment**: for `x ≠ y`, `0 ≤ t ≤ dist x y`, and any
`z : HyperbolicSpace n (-1)`, `cosh (dist (geodesicPoint x y t) z)` is a linear combination of
`cosh (dist x z)` and `cosh (dist y z)` with coefficients `sinh (d - t) / sinh d` and
`sinh t / sinh d`. -/
theorem cosh_dist_geodesicPoint {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (hxy : x ≠ y) (ht0 : 0 ≤ t) (htd : t ≤ dist x y) (z : HyperbolicSpace n (-1)) :
    Real.cosh (dist (geodesicPoint x y t) z) =
      (Real.sinh (dist x y - t) / Real.sinh (dist x y)) * Real.cosh (dist x z) +
        (Real.sinh t / Real.sinh (dist x y)) * Real.cosh (dist y z) := by
  rw [cosh_dist_unit, coe_toHyperboloid_geodesicPoint hxy ht0 htd, cosh_dist_unit x z,
    cosh_dist_unit y z]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Distance from the start point `x` to `geodesicPoint x y t` equals `t` for `0 ≤ t ≤ dist x y`. -/
theorem dist_left_geodesicPoint {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (ht0 : 0 ≤ t) (htd : t ≤ dist x y) : dist x (geodesicPoint x y t) = t := by
  by_cases hxy : x = y
  · subst hxy; rw [dist_self] at htd; obtain rfl : t = 0 := le_antisymm htd ht0; simp
  · have hsd : Real.sinh (dist x y) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
    refine dist_eq_of_cosh_eq dist_nonneg ht0 ?_
    rw [dist_comm, cosh_dist_geodesicPoint hxy ht0 htd x, dist_self, Real.cosh_zero, mul_one,
      dist_comm y x, Real.sinh_sub]
    field_simp [hsd]; ring

/-- Distance from `geodesicPoint x y t` to the endpoint `y` equals `dist x y - t` for
`0 ≤ t ≤ dist x y`. -/
theorem dist_geodesicPoint_right {x y : HyperbolicSpace n (-1)} {t : ℝ}
    (ht0 : 0 ≤ t) (htd : t ≤ dist x y) : dist (geodesicPoint x y t) y = dist x y - t := by
  by_cases hxy : x = y
  · subst hxy; rw [dist_self] at htd ⊢; obtain rfl : t = 0 := le_antisymm htd ht0; simp
  · have hsd : Real.sinh (dist x y) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hxy)).ne'
    refine dist_eq_of_cosh_eq dist_nonneg (sub_nonneg.mpr htd) ?_
    rw [cosh_dist_geodesicPoint hxy ht0 htd y, dist_self, Real.cosh_zero, mul_one]
    have hst : Real.sinh t =
        Real.sinh (dist x y) * Real.cosh (dist x y - t) -
          Real.cosh (dist x y) * Real.sinh (dist x y - t) := by
      conv_lhs => rw [show t = dist x y - (dist x y - t) by ring, Real.sinh_sub]
    rw [hst]; field_simp [hsd]; ring

/-- **Poincaré ball formula along a geodesic segment from `origin`**: for `y ≠ origin` and
`0 ≤ t ≤ dist origin y`, the stereographic Poincaré image of `geodesicPoint origin y t` is the
radial vector `(tanh (t / 2) / ‖p_y‖) • p_y`, where `p_y` is the Poincaré image of `y`. -/
theorem hyperboloidToPoincare_geodesicPoint_origin {y : HyperbolicSpace n (-1)} {t : ℝ}
    (hy : y ≠ origin) (ht0 : 0 ≤ t) (htd : t ≤ dist (origin : HyperbolicSpace n (-1)) y) :
    (hyperboloidToPoincare (geodesicPoint origin y t).val).toBall.1 =
      (Real.tanh (t / 2) / ‖(hyperboloidToPoincare y.val).toBall.1‖) •
        (hyperboloidToPoincare y.val).toBall.1 := by
  set d := dist (origin : HyperbolicSpace n (-1)) y
  have hd : 0 < d := dist_pos.mpr hy.symm
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd
  have hy1 : (y.toHyperboloid : M).1 = Real.cosh d := by
    have h := cosh_dist_unit (origin : HyperbolicSpace n (-1)) y
    rw [coe_toHyperboloid_origin, TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, neg_neg,
      one_mul] at h
    exact h.symm
  have hynorm : ‖(y.toHyperboloid : M).2‖ = Real.sinh d := by
    refine (sq_eq_sq₀ (norm_nonneg _) hsd.le).mp ?_
    have hsq := y.val.time_sq
    rw [← toHyperboloid_def, hy1] at hsq
    linarith [Real.cosh_sq_sub_sinh_sq d]
  have hm_coe := coe_toHyperboloid_geodesicPoint hy.symm ht0 htd
  have hm1 : ((geodesicPoint origin y t).toHyperboloid : M).1 = Real.cosh t := by
    have h := cosh_dist_unit (origin : HyperbolicSpace n (-1)) (geodesicPoint origin y t)
    rw [dist_left_geodesicPoint ht0 htd, coe_toHyperboloid_origin, TauCeti.lorentzForm_apply,
      inner_zero_left, zero_sub, neg_neg, one_mul] at h
    exact h.symm
  have hm2 : ((geodesicPoint origin y t).toHyperboloid : M).2 =
      (Real.sinh t / Real.sinh d) • (y.toHyperboloid : M).2 := by
    have h := congrArg Prod.snd hm_coe
    simp only [Prod.snd_add, Prod.smul_snd, coe_toHyperboloid_origin, smul_zero, zero_add] at h
    exact h
  have h1c_d : 0 < 1 + Real.cosh d := by linarith [Real.cosh_pos d]
  have h1c_t : 0 < 1 + Real.cosh t := by linarith [Real.cosh_pos t]
  have hpy : (hyperboloidToPoincare y.val).toBall.1 =
      (1 + Real.cosh d)⁻¹ • (y.toHyperboloid : M).2 := by
    rw [Metric.PoincareBall.val_toBall, val_hyperboloidToPoincare, ← toHyperboloid_def, hy1]
  have hpy_norm : ‖(hyperboloidToPoincare y.val).toBall.1‖ =
      Real.sinh d / (1 + Real.cosh d) := by
    rw [hpy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1c_d.le), hynorm, div_eq_inv_mul]
  rw [Metric.PoincareBall.val_toBall, val_hyperboloidToPoincare, ← toHyperboloid_def,
    hm1, hm2, hpy_norm, hpy, smul_smul, smul_smul]
  congr 1
  rw [← sinh_div_one_add_cosh t]
  field_simp [h1c_t.ne', h1c_d.ne', hsd.ne']

end GeodesicInterpolation

/-! ### Sharp Concentric-Ball Inclusions for Hyperbolic Ball Intersections -/

section BallIntersectionInclusions

variable {n : ℕ}

private lemma two_mul_sinh_mul_sinh_le_sinh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sinh a * Real.sinh b ≤ Real.sinh (a + b) := by
  have hsa : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha
  have hsb : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hea : 0 < Real.cosh a - Real.sinh a := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (-a)]
  have heb : 0 < Real.cosh b - Real.sinh b := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (-b)]
  rw [Real.sinh_add]
  nlinarith

private lemma exp_lt_cosh_add_log_two (ρ : ℝ) : Real.exp ρ < Real.cosh (ρ + Real.log 2) := by
  rw [Real.cosh_eq, Real.exp_add, Real.exp_log zero_lt_two]
  linarith [Real.exp_pos (-(ρ + Real.log 2))]

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

/-- **Inner ball inclusion for the intersection of two hyperbolic balls**: whenever
`|r - s| ≤ dist y x`, the geodesic ball of radius `ρ₀ = (r + s - dist y x) / 2` centered at
`m = geodesicPoint y x ((s + dist y x - r) / 2)` is contained in
`Metric.ball y s ∩ Metric.ball x r`. -/
theorem ball_subset_inter_ball {y x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist y x) :
    Metric.ball (geodesicPoint y x ((s + dist y x - r) / 2)) ((r + s - dist y x) / 2) ⊆
      Metric.ball y s ∩ Metric.ball x r := by
  set d := dist y x
  set a := (s + d - r) / 2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [(abs_le.mp hrs).2]
  have had : a ≤ d := by dsimp only [a]; linarith [(abs_le.mp hrs).1]
  intro z hz
  rw [mem_ball] at hz
  have hdy : dist y (geodesicPoint y x a) = a := dist_left_geodesicPoint ha0 had
  have hdx : dist (geodesicPoint y x a) x = d - a := dist_geodesicPoint_right ha0 had
  refine ⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩
  · have htri := dist_triangle z (geodesicPoint y x a) y
    rw [dist_comm (geodesicPoint y x a) y, hdy] at htri
    dsimp only [a] at htri; linarith
  · have htri := dist_triangle z (geodesicPoint y x a) x
    rw [hdx] at htri
    dsimp only [a] at htri; linarith

/-- **Sharp outer ball inclusion for the intersection of two hyperbolic balls**: whenever
`|r - s| ≤ dist y x`, the intersection `Metric.ball y s ∩ Metric.ball x r` is contained in the
geodesic ball of radius `(r + s - dist y x) / 2 + log 2` centered at
`geodesicPoint y x ((s + dist y x - r) / 2)`. -/
theorem inter_ball_subset_ball_add_log_two {y x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist y x) :
    Metric.ball y s ∩ Metric.ball x r ⊆
      Metric.ball (geodesicPoint y x ((s + dist y x - r) / 2))
        ((r + s - dist y x) / 2 + Real.log 2) := by
  set d := dist y x
  set a := (s + d - r) / 2
  set b := (r + d - s) / 2
  set ρ₀ := (r + s - d) / 2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [(abs_le.mp hrs).2]
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith [(abs_le.mp hrs).1]
  have hab : a + b = d := by dsimp only [a, b]; ring
  have had : a ≤ d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro z ⟨hzy, hzx⟩
  rw [mem_ball] at hzy hzx ⊢
  have hd_lt : d < r + s := by
    have htri := dist_triangle y z x
    rw [dist_comm y z] at htri
    linarith
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · rw [← ha_eq, geodesicPoint_zero]
    have hs_eq : s = ρ₀ := by dsimp only [a, ρ₀] at ha_eq ⊢; linarith
    linarith
  rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
  · have had_eq : a = d := by linarith
    rw [had_eq, geodesicPoint_dist]
    have hr_eq : r = ρ₀ := by dsimp only [b, ρ₀] at hb_eq ⊢; linarith
    linarith
  have hd_pos : 0 < d := by linarith
  have hyx : y ≠ x := dist_pos.mp hd_pos
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha_pos
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb_pos
  have hsd : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  have hsρ : 0 < Real.sinh ρ₀ := Real.sinh_pos_iff.mpr hρ₀
  have hcy : Real.cosh (dist y z) < Real.cosh (a + ρ₀) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith), dist_comm]
    dsimp only [a, ρ₀]; linarith
  have hcx : Real.cosh (dist x z) < Real.cosh (b + ρ₀) := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith), dist_comm]
    dsimp only [b, ρ₀]; linarith
  have hcosh_m : Real.cosh (dist z (geodesicPoint y x a)) =
      (Real.sinh b / Real.sinh d) * Real.cosh (dist y z) +
        (Real.sinh a / Real.sinh d) * Real.cosh (dist x z) := by
    rw [dist_comm, cosh_dist_geodesicPoint hyx ha0 had z, show d - a = b by linarith]
  have hstep1 : Real.cosh (dist z (geodesicPoint y x a)) <
      (Real.sinh b * Real.cosh (a + ρ₀) + Real.sinh a * Real.cosh (b + ρ₀)) / Real.sinh d := by
    rw [hcosh_m, add_div, mul_div_right_comm, mul_div_right_comm]
    exact add_lt_add (mul_lt_mul_of_pos_left hcy (div_pos hsb hsd))
      (mul_lt_mul_of_pos_left hcx (div_pos hsa hsd))
  have hstep2 : (Real.sinh b * Real.cosh (a + ρ₀) + Real.sinh a * Real.cosh (b + ρ₀)) /
      Real.sinh d =
      Real.cosh ρ₀ + (2 * Real.sinh a * Real.sinh b / Real.sinh (a + b)) * Real.sinh ρ₀ := by
    rw [Real.cosh_add, Real.cosh_add, ← hab, Real.sinh_add]
    have hsab : Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b ≠ 0 := by
      rw [← Real.sinh_add, hab]; exact hsd.ne'
    field_simp [hsab]; ring
  have hstep3 : Real.cosh ρ₀ + (2 * Real.sinh a * Real.sinh b / Real.sinh (a + b)) * Real.sinh ρ₀ ≤
      Real.exp ρ₀ := by
    have hratio : 2 * Real.sinh a * Real.sinh b / Real.sinh (a + b) ≤ 1 :=
      (div_le_one (hab ▸ hsd)).mpr (two_mul_sinh_mul_sinh_le_sinh_add ha0 hb0)
    have hexp : Real.cosh ρ₀ + Real.sinh ρ₀ = Real.exp ρ₀ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith
  have hlt : Real.cosh (dist z (geodesicPoint y x a)) < Real.cosh (ρ₀ + Real.log 2) :=
    hstep1.trans_le ((hstep2.le.trans hstep3).trans (exp_lt_cosh_add_log_two ρ₀).le)
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith)] at hlt
  exact hlt

/-- **Unit-slack outer ball inclusion for the intersection of two hyperbolic balls**: whenever
`|r - s| ≤ dist y x`, `Metric.ball y s ∩ Metric.ball x r` is contained in the geodesic ball of
radius `(r + s - dist y x) / 2 + 1` centered at `geodesicPoint y x ((s + dist y x - r) / 2)`. -/
theorem inter_ball_subset_ball_add_one {y x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist y x) :
    Metric.ball y s ∩ Metric.ball x r ⊆
      Metric.ball (geodesicPoint y x ((s + dist y x - r) / 2))
        ((r + s - dist y x) / 2 + 1) :=
  (inter_ball_subset_ball_add_log_two hrs).trans (ball_subset_ball (by linarith [log_two_lt_one]))

/-- Origin specialization of `ball_subset_inter_ball` with `y = origin`. -/
theorem ball_subset_inter_ball_origin {x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist (origin : HyperbolicSpace n (-1)) x) :
    Metric.ball (geodesicPoint origin x ((s + dist origin x - r) / 2))
        ((r + s - dist origin x) / 2) ⊆
      Metric.ball origin s ∩ Metric.ball x r :=
  ball_subset_inter_ball hrs

/-- Origin specialization of `inter_ball_subset_ball_add_log_two` with `y = origin`. -/
theorem inter_ball_subset_ball_add_log_two_origin {x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist (origin : HyperbolicSpace n (-1)) x) :
    Metric.ball origin s ∩ Metric.ball x r ⊆
      Metric.ball (geodesicPoint origin x ((s + dist origin x - r) / 2))
        ((r + s - dist origin x) / 2 + Real.log 2) :=
  inter_ball_subset_ball_add_log_two hrs

/-- Origin specialization of `inter_ball_subset_ball_add_one` with `y = origin`. -/
theorem inter_ball_subset_ball_add_one_origin {x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hrs : |r - s| ≤ dist (origin : HyperbolicSpace n (-1)) x) :
    Metric.ball origin s ∩ Metric.ball x r ⊆
      Metric.ball (geodesicPoint origin x ((s + dist origin x - r) / 2))
        ((r + s - dist origin x) / 2 + 1) :=
  inter_ball_subset_ball_add_one hrs

/-- Poincaré ball coordinates of the sandwich center `geodesicPoint origin x ((s + d - r) / 2)`
for an intersection `Metric.ball origin s ∩ Metric.ball x r` with `x ≠ origin` and
`|r - s| ≤ dist origin x`. -/
theorem hyperboloidToPoincare_inter_center_origin {x : HyperbolicSpace n (-1)} {s r : ℝ}
    (hx : x ≠ origin) (hrs : |r - s| ≤ dist (origin : HyperbolicSpace n (-1)) x) :
    (hyperboloidToPoincare
        (geodesicPoint origin x ((s + dist origin x - r) / 2)).val).toBall.1 =
      (Real.tanh ((s + dist origin x - r) / 4) /
          ‖(hyperboloidToPoincare x.val).toBall.1‖) •
        (hyperboloidToPoincare x.val).toBall.1 := by
  have ht0 : 0 ≤ (s + dist (origin : HyperbolicSpace n (-1)) x - r) / 2 := by
    linarith [(abs_le.mp hrs).2]
  have htd : (s + dist (origin : HyperbolicSpace n (-1)) x - r) / 2 ≤
      dist (origin : HyperbolicSpace n (-1)) x := by
    linarith [(abs_le.mp hrs).1]
  have h4 : (s + dist (origin : HyperbolicSpace n (-1)) x - r) / 2 / 2 =
      (s + dist (origin : HyperbolicSpace n (-1)) x - r) / 4 := by ring
  simpa only [h4] using hyperboloidToPoincare_geodesicPoint_origin hx ht0 htd

end BallIntersectionInclusions

/-! ### Hyperbolic Ball Volume and Universal Intersection Volume Bound -/

section VolumeBounds

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Homogeneity of Euclidean Hausdorff measure on `HyperbolicSpace n (-1)`: every closed geodesic
ball has the same `μHE[n]`-measure as the ball of the same radius centered at `origin`. -/
theorem measure_closedBall_eq_origin (z : HyperbolicSpace n (-1)) (r : ℝ) :
    μHE[n] (Metric.closedBall z r) =
      μHE[n] (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) := by
  obtain ⟨L, hq, hL, horigin⟩ := exists_isometry_to_origin z
  set Φ := ofLorentz L hq hL
  have himg : Φ '' Metric.closedBall z r =
      Metric.closedBall (origin : HyperbolicSpace n (-1)) r := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩⟩
    · rintro ⟨q, hq, rfl⟩
      rw [mem_closedBall] at hq ⊢
      rwa [← horigin, Φ.isometry.dist_eq]
    · rw [mem_closedBall] at hp ⊢
      rw [← Φ.isometry.dist_eq, Φ.apply_symm_apply, horigin]
      exact hp
  rw [← himg, Φ.isometry.euclideanHausdorffMeasure_image]

private lemma toSphere_volume_apply_univ_eq_roundSphereVolume (hn : 2 ≤ n) :
    (volume : Measure E).toSphere univ = ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) := by
  rw [TauCeti.toSphere_volume_apply_univ, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    finrank_euclideanSpace_fin]
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [hcast]

private lemma hyperbolicRadialFun_closedBall_origin {r : ℝ} (hr : 0 < r) (u : S₁) :
    hyperbolicRadialFun (-1 : ℝ)
      (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) u = r := by
  have hc : (-1 : ℝ) < 0 := by norm_num
  have hK := isHyperbolicConvexBody_closedBall hc hr (origin : HyperbolicSpace n (-1))
  have h0 : (origin : HyperbolicSpace n (-1)) ∈
      interior (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
  have hiff : ∀ {t : ℝ}, 0 ≤ t →
      (t ≤ hyperbolicRadialFun (-1 : ℝ)
          (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) u ↔ t ≤ r) := fun ht ↦ by
    rw [← hyperbolicOriginExp_mem_iff_le_hyperbolicRadialFun hc hK h0 u ht, mem_closedBall,
      dist_comm, dist_origin_hyperbolicOriginExp hc ht u]
  exact le_antisymm ((hiff (hyperbolicRadialFun_pos hc hK h0 u).1.le).mp le_rfl)
    ((hiff hr.le).mpr le_rfl)

/-- **Exact volume of a closed geodesic ball in `HyperbolicSpace n (-1)`**: for `2 ≤ n`, any
center `z`, and `0 ≤ r`, `μHE[n] (Metric.closedBall z r)` equals
`|S^{n-1}| * ∫ t in 0..r, sinh(t)^(n-1)`. -/
theorem measure_closedBall_eq_integral (hn : 2 ≤ n) (z : HyperbolicSpace n (-1))
    {r : ℝ} (hr : 0 ≤ r) :
    μHE[n] (Metric.closedBall z r) =
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) *
        ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) := by
  rw [measure_closedBall_eq_origin z r]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Metric.closedBall_zero, intervalIntegral.integral_same, mul_zero, ENNReal.ofReal_zero,
      Measure.euclideanHausdorffMeasure_eq_zero_iff]
    have := Measure.nullSingletonClass_hausdorff (HyperbolicSpace n (-1))
      (by positivity : (0 : ℝ) < (n : ℝ))
    exact measure_singleton _
  · have hc : (-1 : ℝ) < 0 := by norm_num
    have hK := isHyperbolicConvexBody_closedBall hc hr_pos (origin : HyperbolicSpace n (-1))
    have h0 : (origin : HyperbolicSpace n (-1)) ∈
        interior (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) :=
      Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr_pos)
    rw [euclideanHausdorffMeasure_hyperbolic_eq_lintegral_radial hn hc hK h0]
    have hcongr : (fun u : S₁ ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..hyperbolicRadialFun (-1 : ℝ)
          (Metric.closedBall (origin : HyperbolicSpace n (-1)) r) u,
          TauCeti.curvatureSine (-1 : ℝ) t ^ (n - 1))) =
        fun _ ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)) := by
      ext u
      rw [hyperbolicRadialFun_closedBall_origin hr_pos u]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [TauCeti.curvatureSine_of_neg hc, neg_neg, Real.sqrt_one, one_mul, div_one]
    rw [hcongr, lintegral_const, toSphere_volume_apply_univ_eq_roundSphereVolume hn,
      ← ENNReal.ofReal_mul (intervalIntegral.integral_nonneg hr_pos.le fun t ht ↦
        pow_nonneg (Real.sinh_nonneg_iff.mpr ht.1) _), mul_comm]

/-- **Exponential upper volume bound for hyperbolic balls**: for `2 ≤ n`, any `z`, and `0 ≤ r`,
`μHE[n] (Metric.closedBall z r) ≤ ENNReal.ofReal (|S^{n-1}| / (n - 1) * exp ((n - 1) * r))`. -/
theorem measure_closedBall_le_exp (hn : 2 ≤ n) (z : HyperbolicSpace n (-1))
    {r : ℝ} (hr : 0 ≤ r) :
    μHE[n] (Metric.closedBall z r) ≤
      ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) *
        Real.exp (((n : ℝ) - 1) * r)) := by
  rw [measure_closedBall_eq_integral hn z hr]
  have hk_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hint_sinh : IntervalIntegrable (fun t : ℝ ↦ Real.sinh t ^ (n - 1)) volume 0 r :=
    (Real.continuous_sinh.pow (n - 1)).intervalIntegrable 0 r
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (((n : ℝ) - 1) * t)) volume 0 r :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r
  have hmono : ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) ≤
      ∫ t in (0 : ℝ)..r, Real.exp (((n : ℝ) - 1) * t) := by
    refine intervalIntegral.integral_mono_on hr hint_sinh hint_exp fun t ht ↦ ?_
    have hle : Real.sinh t ≤ Real.exp t := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos t, Real.exp_pos (-t)]
    calc Real.sinh t ^ (n - 1)
        ≤ Real.exp t ^ (n - 1) := pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht.1) hle _
      _ = Real.exp (((n - 1 : ℕ) : ℝ) * t) := (Real.exp_nat_mul t (n - 1)).symm
      _ = Real.exp (((n : ℝ) - 1) * t) := by rw [hk_eq]
  have hexp_int : ∫ t in (0 : ℝ)..r, Real.exp (((n : ℝ) - 1) * t) =
      (Real.exp (((n : ℝ) - 1) * r) - 1) / ((n : ℝ) - 1) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ ↦ Real.exp (((n : ℝ) - 1) * s) / ((n : ℝ) - 1))
          (Real.exp (((n : ℝ) - 1) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) * s) ((n : ℝ) - 1) t := by
        simpa using (hasDerivAt_id t).const_mul ((n : ℝ) - 1)
      have h2 := (Real.hasDerivAt_exp (((n : ℝ) - 1) * t)).comp t h1
      exact (h2.div_const ((n : ℝ) - 1)).congr_deriv (by field_simp [hk_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp [sub_div]
  have hint_le : ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1) ≤
      Real.exp (((n : ℝ) - 1) * r) / ((n : ℝ) - 1) := by
    calc ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)
        ≤ (Real.exp (((n : ℝ) - 1) * r) - 1) / ((n : ℝ) - 1) := hexp_int ▸ hmono
      _ ≤ Real.exp (((n : ℝ) - 1) * r) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
  refine ENNReal.ofReal_le_ofReal ?_
  calc TauCeti.roundSphereVolume (n - 1) * ∫ t in (0 : ℝ)..r, Real.sinh t ^ (n - 1)
      ≤ TauCeti.roundSphereVolume (n - 1) *
          (Real.exp (((n : ℝ) - 1) * r) / ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (TauCeti.roundSphereVolume_pos (n - 1)).le
    _ = TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) * Real.exp (((n : ℝ) - 1) * r) := by
        ring

/-- Universal dimension-dependent constant `|S^{n-1}| / (n - 1) * 2^(n - 1)` governing the upper
volume bound for the intersection of two geodesic balls in `HyperbolicSpace n (-1)`. -/
def ballInterConst (n : ℕ) : ℝ :=
  TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1)

/-- Definitional unfolding of `SpaceForm.HyperbolicSpace.ballInterConst`. -/
theorem ballInterConst_def (n : ℕ) :
    ballInterConst n = TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 1) := by
  rfl

/-- For `2 ≤ n`, the ball-intersection volume constant `ballInterConst n` is strictly positive. -/
theorem ballInterConst_pos (hn : 2 ≤ n) : 0 < ballInterConst n := by
  rw [ballInterConst_def]
  have hk_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hvol := TauCeti.roundSphereVolume_pos (n - 1)
  positivity

/-- **Universal volume bound for the intersection of two hyperbolic balls**: for `2 ≤ n`, any
centers `x, y : HyperbolicSpace n (-1)`, and any non-negative radii `r, s ≥ 0`,
`μHE[n] (Metric.ball y s ∩ Metric.ball x r)` is bounded above by
`ENNReal.ofReal (ballInterConst n * exp (((n - 1) / 2) * (r + s - dist x y)))`. -/
theorem measure_inter_ball_le (hn : 2 ≤ n) (x y : HyperbolicSpace n (-1))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    μHE[n] (Metric.ball y s ∩ Metric.ball x r) ≤
      ENNReal.ofReal (ballInterConst n *
        Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y))) := by
  have hk_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hvol_nn : 0 ≤ TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) :=
    div_nonneg (TauCeti.roundSphereVolume_pos (n - 1)).le hk_pos.le
  have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  by_cases hdisj : r + s ≤ dist x y
  · have hempty : Metric.ball y s ∩ Metric.ball x r = ∅ := by
      ext z; simp only [mem_inter_iff, mem_ball, mem_empty_iff_false, iff_false, not_and]
      intro hzy hzx
      have htri := dist_triangle x z y
      rw [dist_comm x z] at htri
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  push Not at hdisj
  by_cases hcont : dist y x < |r - s|
  · rw [lt_abs] at hcont
    rcases hcont with hlt | hlt
    · refine (measure_mono (inter_subset_left.trans Metric.ball_subset_closedBall)).trans ?_
      refine (measure_closedBall_le_exp hn y hs).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ballInterConst_def, mul_right_comm]
      have hexp : Real.exp (((n : ℝ) - 1) * s) ≤
          Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) := by
        apply Real.exp_le_exp.mpr
        rw [dist_comm] at hlt
        nlinarith
      calc TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) * Real.exp (((n : ℝ) - 1) * s)
          ≤ TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) *
              Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp hvol_nn
        _ ≤ TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) *
              Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) * (2 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left h2pow_ge (by positivity)
    · refine (measure_mono (inter_subset_right.trans Metric.ball_subset_closedBall)).trans ?_
      refine (measure_closedBall_le_exp hn x hr).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [ballInterConst_def, mul_right_comm]
      have hexp : Real.exp (((n : ℝ) - 1) * r) ≤
          Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) := by
        apply Real.exp_le_exp.mpr
        rw [dist_comm] at hlt
        nlinarith
      calc TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) * Real.exp (((n : ℝ) - 1) * r)
          ≤ TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) *
              Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp hvol_nn
        _ ≤ TauCeti.roundSphereVolume (n - 1) / ((n : ℝ) - 1) *
              Real.exp (((n : ℝ) - 1) / 2 * (r + s - dist x y)) * (2 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left h2pow_ge (by positivity)
  · push Not at hcont
    set m := geodesicPoint y x ((s + dist y x - r) / 2)
    set ρ₀ := (r + s - dist y x) / 2
    have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; rw [dist_comm]; linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp_log : Real.exp (((n : ℝ) - 1) * Real.log 2) = (2 : ℝ) ^ (n - 1) := by
      rw [← hk_eq, Real.exp_nat_mul, Real.exp_log zero_lt_two]
    refine (measure_mono ((inter_ball_subset_ball_add_log_two hcont).trans
      Metric.ball_subset_closedBall)).trans ?_
    refine (measure_closedBall_le_exp hn m (add_nonneg hρ₀.le hlog2.le)).trans (le_of_eq ?_)
    congr 1
    rw [ballInterConst_def, mul_add, Real.exp_add, hexp_log]
    dsimp only [ρ₀]
    rw [dist_comm y x, show ((n : ℝ) - 1) * ((r + s - dist x y) / 2) =
      ((n : ℝ) - 1) / 2 * (r + s - dist x y) by ring]
    ring

end VolumeBounds

/-! ### Non-Vacuity Witness on `HyperbolicSpace 2 (-1)` -/

/-- Non-vacuity witness: in `HyperbolicSpace 2 (-1)`, there exist two points `y, x` at distance `3`
whose geodesic balls of radii `3` and `2` have nonempty intersection sandwiched between
`Metric.ball m 1` and `Metric.ball m (1 + log 2)` around `m = geodesicPoint y x 2`. -/
theorem exists_ball_inter_ball_witness :
    ∃ y x : HyperbolicSpace 2 (-1), dist y x = 3 ∧
      let m := geodesicPoint y x 2
      m ∈ Metric.ball y 3 ∩ Metric.ball x 2 ∧
      Metric.ball m 1 ⊆ Metric.ball y 3 ∩ Metric.ball x 2 ∧
      Metric.ball y 3 ∩ Metric.ball x 2 ⊆ Metric.ball m (1 + Real.log 2) := by
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let y : HyperbolicSpace 2 (-1) := origin
  let x : HyperbolicSpace 2 (-1) := hyperbolicOriginExp (-1 : ℝ) 3 u
  have hdist : dist y x = 3 :=
    dist_origin_hyperbolicOriginExp (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) ≤ 3) u
  have hrs : |(2 : ℝ) - 3| ≤ dist y x := by rw [hdist]; norm_num
  have h2 : ((3 : ℝ) + 3 - 2) / 2 = 2 := by norm_num
  have h1 : ((2 : ℝ) + 3 - 3) / 2 = 1 := by norm_num
  have hinner : Metric.ball (geodesicPoint y x 2) 1 ⊆ Metric.ball y 3 ∩ Metric.ball x 2 := by
    simpa only [hdist, h2, h1] using ball_subset_inter_ball hrs
  have houter : Metric.ball y 3 ∩ Metric.ball x 2 ⊆
      Metric.ball (geodesicPoint y x 2) (1 + Real.log 2) := by
    simpa only [hdist, h2, h1] using inter_ball_subset_ball_add_log_two hrs
  exact ⟨y, x, hdist, hinner (Metric.mem_ball_self zero_lt_one), hinner, houter⟩

end SpaceForm.HyperbolicSpace
