module

public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.SpaceOfDirections

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Spaces of Directions and Alexandrov Angles in $\mathrm{CAT}(\kappa)$ Spaces

This module establishes the existence and basic properties of Alexandrov angles between unit-speed
geodesic germs in $\mathrm{CAT}(\kappa)$ spaces for arbitrary $\kappa \in \mathbb{R}$,
together with the metric space of directions $\Sigma_p X$ and small-scale midpoint convexity:

1. **Analytic comparison bounds**: `Metric.comparisonCos_sub_comparisonCosK_bound` comparing the
   Euclidean and constant-curvature-$\kappa$ comparison cosines at small scale.
2. **Alexandrov angles and geodesic uniqueness**:
   `Metric.UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace`, bounds in $[0, \pi]$, triangle
   inequality, hinge comparison upper bounds, `Metric.IsCATKappaSpace.eqOn_of_isGeodesicSegment`,
   and the small-scale approximate Bruhat–Tits midpoint inequality
   `Metric.IsCATKappaSpace.dist_apply_half_sq_le`.
3. **Space of directions**: `Metric.catKappaGermSetoid` and `Metric.CATKappaSpaceOfDirections`,
   equipped with its `MetricSpace` instance and diameter bound $\pi$.

## Main declarations

- `Metric.comparisonCos_sub_comparisonCosK_bound`,
  `Metric.UnitGeodesicGerm.hasAlexandrovAngle_of_isCATKappaSpace`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_mem_Icc_of_isCATKappaSpace`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_nonneg_of_isCATKappaSpace`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_le_pi_of_isCATKappaSpace`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_triangle_of_isCATKappaSpace`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_le_comparisonAngleK_of_isCATKappaSpace`,
  `Metric.IsCATKappaSpace.eqOn_of_isGeodesicSegment`,
  `Metric.IsCATKappaSpace.dist_apply_half_sq_le`.
- `Metric.catKappaGermSetoid`, `Metric.CATKappaSpaceOfDirections`,
  `Metric.CATKappaSpaceOfDirections.mk`, `Metric.CATKappaSpaceOfDirections.instMetricSpace`,
  `Metric.CATKappaSpaceOfDirections.dist_mk`, `Metric.CATKappaSpaceOfDirections.dist_le_pi`,
  `Metric.CATKappaSpaceOfDirections.mk_eq_mk_iff`.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter I.1 and Chapter II.1–II.3.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Analytic Asymptotic Estimates Comparing `comparisonCos` and `comparisonCosK` -/

section ComparisonCosAsymptotics

private lemma nonneg_of_hasDerivAt_nonneg_Icc (f f' : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf0 : f 0 = 0) (hd : ∀ u ∈ Ioo 0 b, HasDerivAt f (f' u) u)
    (hcont : ContinuousOn f (Icc 0 b)) (hnn : ∀ u ∈ Ioo 0 b, 0 ≤ f' u) : 0 ≤ f b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont
    (fun u hu ↦ (hd u (by rwa [interior_Icc] at hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hd u hu).deriv]
      exact hnn u hu
  simpa [hf0] using hm ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

private lemma sinh_sub_self_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.sinh t - t ∧ Real.sinh t - t ≤ (Real.cosh 1 / 2) * t ^ 2 := by
  have h0 : 0 ≤ Real.sinh t - t := by
    simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone ht0
  have h1 : 0 ≤ (Real.cosh 1 / 2) * t ^ 2 - (Real.sinh t - t) := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun u ↦ (Real.cosh 1 / 2) * u ^ 2 - (Real.sinh u - u))
      (fun u ↦ Real.cosh 1 * u - (Real.cosh u - 1)) ht0 (by simp)
      (fun u _ ↦ (((hasDerivAt_pow 2 u).const_mul (Real.cosh 1 / 2)).fun_sub
        ((Real.hasDerivAt_sinh u).fun_sub (hasDerivAt_id u))).congr_deriv (by ring))
      (by fun_prop) fun u hu ↦ ?_
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun v ↦ Real.cosh 1 * v - (Real.cosh v - 1))
      (fun v ↦ Real.cosh 1 - Real.sinh v) hu.1.le (by simp)
      (fun v _ ↦ (((hasDerivAt_id v).const_mul (Real.cosh 1)).fun_sub
        ((Real.hasDerivAt_cosh v).fun_sub (hasDerivAt_const v 1))).congr_deriv (by ring))
      (by fun_prop) fun v hv ↦ ?_
    have hv1 : v ≤ 1 := hv.2.le.trans (hu.2.le.trans ht1)
    have hsh : Real.sinh v ≤ Real.cosh v := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-v)]
    have hch : Real.cosh v ≤ Real.cosh 1 :=
      Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hv.1.le, abs_of_nonneg zero_le_one]; exact hv1)
    linarith
  exact ⟨h0, by linarith⟩

private lemma cosh_sub_one_sub_sq_div_two_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.cosh t - 1 - t ^ 2 / 2 ∧
      Real.cosh t - 1 - t ^ 2 / 2 ≤ (Real.cosh 1 / 6) * t ^ 3 := by
  have h0 : 0 ≤ Real.cosh t - 1 - t ^ 2 / 2 := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2) (fun u ↦ Real.sinh u - u) ht0 (by simp)
      (fun u _ ↦ (((Real.hasDerivAt_cosh u).fun_sub (hasDerivAt_const u 1)).fun_sub
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring))
      (by fun_prop) fun u hu ↦ by
        simpa [Real.sinh_zero] using Real.sinh_sub_id_strictMono.monotone hu.1.le
  have h1 : 0 ≤ (Real.cosh 1 / 6) * t ^ 3 - (Real.cosh t - 1 - t ^ 2 / 2) := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun u ↦ (Real.cosh 1 / 6) * u ^ 3 - (Real.cosh u - 1 - u ^ 2 / 2))
      (fun u ↦ (Real.cosh 1 / 2) * u ^ 2 - (Real.sinh u - u)) ht0 (by simp)
      (fun u _ ↦ (((hasDerivAt_pow 3 u).const_mul (Real.cosh 1 / 6)).fun_sub
        (((Real.hasDerivAt_cosh u).fun_sub (hasDerivAt_const u 1)).fun_sub
          ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by ring))
      (by fun_prop) fun u hu ↦ by
        linarith [(sinh_sub_self_bounds hu.1.le (hu.2.le.trans ht1)).2]
  exact ⟨h0, by linarith⟩

private lemma cosh_sub_one_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.cosh t - 1 ∧ Real.cosh t - 1 ≤ Real.cosh 1 * t ^ 2 := by
  have hb := cosh_sub_one_sub_sq_div_two_bounds ht0 ht1
  have h1 : (1 : ℝ) ≤ Real.cosh 1 := Real.one_le_cosh 1
  have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  refine ⟨by linarith [sq_nonneg t], ?_⟩
  calc Real.cosh t - 1 ≤ t ^ 2 / 2 + (Real.cosh 1 / 6) * t ^ 3 := by linarith
    _ ≤ t ^ 2 / 2 + (Real.cosh 1 / 6) * t ^ 2 := by gcongr
    _ ≤ Real.cosh 1 * t ^ 2 := by nlinarith [sq_nonneg t]

private lemma sq_div_two_sub_one_sub_cos_bounds {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ t ^ 2 / 2 - (1 - Real.cos t) ∧ t ^ 2 / 2 - (1 - Real.cos t) ≤ t ^ 4 / 24 := by
  refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)], ?_⟩
  have h1 : 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t)) := by
    refine nonneg_of_hasDerivAt_nonneg_Icc
      (fun u ↦ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)))
      (fun u ↦ u ^ 3 / 6 - (u - Real.sin u)) ht0 (by simp)
      (fun u _ ↦ (((hasDerivAt_pow 4 u).div_const 24).fun_sub
        (((hasDerivAt_pow 2 u).div_const 2).fun_sub
          ((hasDerivAt_const u 1).fun_sub (Real.hasDerivAt_cos u)))).congr_deriv (by ring))
      (by fun_prop) fun u hu ↦ by linarith [Real.sin_ge_sub_cube hu.1.le]
  linarith

private lemma abs_sub_le_of_deriv_le (f f' : ℝ → ℝ) {a b B : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hbd : ∀ t ∈ Icc (min a b) (max a b), |f' t| ≤ B) :
    |f a - f b| ≤ B * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (f a) (f b), abs_sub_comm a b, min_comm, max_comm] at *
    exact this hbd (le_of_not_ge hab)
  rw [min_eq_left hab, max_eq_right hab] at hbd
  rw [abs_sub_comm (f a) (f b), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab), abs_le]
  have hf_diff : ∀ t, DifferentiableAt ℝ f t := fun t ↦ (hd t).differentiableAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_diff t).continuousAt
  have hup := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f := fun x ↦ B * x - f x) (by fun_prop)
    (fun t _ ↦ ((differentiableAt_id.const_mul B).sub (hf_diff t)).differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      have hdt : HasDerivAt (fun x ↦ B * x - f x) (B - f' t) t :=
        ((hasDerivAt_id t).const_mul B).fun_sub (hd t) |>.congr_deriv (by ring)
      rw [hdt.deriv]
      linarith [(abs_le.1 (hbd t (Ioo_subset_Icc_self ht))).2]
  have hlo := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (f := fun x ↦ f x + B * x) (by fun_prop)
    (fun t _ ↦ ((hf_diff t).add (differentiableAt_id.const_mul B)).differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      have hdt : HasDerivAt (fun x ↦ f x + B * x) (f' t + B) t :=
        (hd t).fun_add ((hasDerivAt_id t).const_mul B) |>.congr_deriv (by ring)
      rw [hdt.deriv]
      linarith [(abs_le.1 (hbd t (Ioo_subset_Icc_self ht))).1]
  have h1 := hup ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hlo ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  exact ⟨by linarith, by linarith⟩

private lemma real_cosK_neg_diff {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hu_half : u ≤ 1 / 2) (hw0 : 0 ≤ w) (hwu : w ≤ u + v) (hw_abs : |u - w| ≤ v) :
    |(u ^ 2 + v ^ 2 - w ^ 2) / (2 * u * v) -
        (Real.cosh u * Real.cosh v - Real.cosh w) / (Real.sinh u * Real.sinh v)| ≤
      (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * u := by
  have hu1 : u ≤ 1 := hu_half.trans (by norm_num)
  have hv1 : v ≤ 1 := (hvu.trans hu_half).trans (by norm_num)
  have hw1 : w ≤ 1 := hwu.trans (by linarith)
  have hshu : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
  have hshv : 0 < Real.sinh v := Real.sinh_pos_iff.2 hv
  have qu_bd : ∀ t ∈ Ioo 0 1, t / Real.sinh t ∈ Icc (1 - Real.cosh 1 / 2 * t) 1 := by
    intro t ht
    have hsh : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht.1
    have hb := sinh_sub_self_bounds ht.1.le ht.2.le
    refine ⟨(le_div_iff₀ hsh).2 ?_, (div_le_one hsh).2 (by linarith)⟩
    have h0 : 0 ≤ Real.cosh 1 / 2 * t :=
      mul_nonneg (div_nonneg (Real.cosh_pos 1).le zero_le_two) ht.1.le
    have hmul : (Real.cosh 1 / 2 * t) * t ≤ (Real.cosh 1 / 2 * t) * Real.sinh t :=
      mul_le_mul_of_nonneg_left (by linarith [hb.1]) h0
    have hsq : Real.sinh t - t ≤ (Real.cosh 1 / 2 * t) * t := by nlinarith [hb.2]
    linarith
  have hqu := qu_bd u ⟨hu, hu1.lt_of_ne (by linarith)⟩
  have hqv := qu_bd v ⟨hv, hv1.lt_of_ne (by linarith)⟩
  set qu : ℝ := u / Real.sinh u
  set qv : ℝ := v / Real.sinh v
  have hqu0 : 0 ≤ qu := div_nonneg hu.le hshu.le
  have hqv0 : 0 ≤ qv := div_nonneg hv.le hshv.le
  have hq_le_one : qu * qv ≤ 1 := (mul_le_mul hqu.2 hqv.2 hqv0 zero_le_one).trans (by norm_num)
  have hq_sub : 1 - qu * qv ≤ Real.cosh 1 * u := by
    have h1 : 1 - qu ≤ Real.cosh 1 / 2 * u := by linarith [hqu.1]
    have h2 : 1 - qv ≤ Real.cosh 1 / 2 * v := by linarith [hqv.1]
    have hmul : 1 - qu * qv = (1 - qu) * qv + (1 - qv) := by ring
    have h3 : (1 - qu) * qv ≤ (Real.cosh 1 / 2 * u) * 1 :=
      mul_le_mul h1 hqv.2 hqv0 (by positivity)
    have h4 : Real.cosh 1 / 2 * v ≤ Real.cosh 1 / 2 * u := by gcongr
    linarith
  let φ : ℝ → ℝ := fun t ↦ Real.cosh t - 1 - t ^ 2 / 2
  let E : ℝ := (Real.cosh u - 1) * (Real.cosh v - 1) + (φ u - φ w) + φ v
  have hE_cosh : Real.cosh u * Real.cosh v - Real.cosh w = (u ^ 2 + v ^ 2 - w ^ 2) / 2 + E := by
    simp only [E, φ]; ring
  have hE1 : |(Real.cosh u - 1) * (Real.cosh v - 1)| ≤ Real.cosh 1 ^ 2 * u ^ 2 * v ^ 2 := by
    have hcu := cosh_sub_one_bounds hu.le hu1
    have hcv := cosh_sub_one_bounds hv.le hv1
    rw [abs_of_nonneg (mul_nonneg hcu.1 hcv.1)]
    calc (Real.cosh u - 1) * (Real.cosh v - 1)
        ≤ (Real.cosh 1 * u ^ 2) * (Real.cosh 1 * v ^ 2) :=
          mul_le_mul hcu.2 hcv.2 hcv.1 (by positivity)
      _ = Real.cosh 1 ^ 2 * u ^ 2 * v ^ 2 := by ring
  have hE2 : |φ v| ≤ (Real.cosh 1 / 6) * v ^ 3 := by
    have hbv := cosh_sub_one_sub_sq_div_two_bounds hv.le hv1
    rw [abs_of_nonneg hbv.1]; exact hbv.2
  have hE3 : |φ u - φ w| ≤ 2 * Real.cosh 1 * u ^ 2 * v := by
    have hbd : ∀ t ∈ Icc (min u w) (max u w), |Real.sinh t - t| ≤ 2 * Real.cosh 1 * u ^ 2 := by
      intro t ht
      have ht0 : 0 ≤ t := (le_min hu.le hw0).trans ht.1
      have ht1 : t ≤ 1 := ht.2.trans (max_le hu1 hw1)
      have hbt := sinh_sub_self_bounds ht0 ht1
      rw [abs_of_nonneg hbt.1]
      have ht2u : t ≤ 2 * u := ht.2.trans (max_le (by linarith) (by linarith))
      calc Real.sinh t - t ≤ (Real.cosh 1 / 2) * t ^ 2 := hbt.2
        _ ≤ (Real.cosh 1 / 2) * (2 * u) ^ 2 := by gcongr
        _ = 2 * Real.cosh 1 * u ^ 2 := by ring
    have hmvt := abs_sub_le_of_deriv_le φ (fun t ↦ Real.sinh t - t) (fun t ↦
      (((Real.hasDerivAt_cosh t).fun_sub (hasDerivAt_const t 1)).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)) hbd
    exact hmvt.trans (mul_le_mul_of_nonneg_left hw_abs (by positivity))
  have huv_pos : 0 < u * v := mul_pos hu hv
  have hE_div : |E / (u * v)| ≤ (Real.cosh 1 ^ 2 + 3 * Real.cosh 1) * u := by
    rw [abs_div, abs_of_pos huv_pos, div_le_iff₀ huv_pos]
    have htri : |E| ≤ |(Real.cosh u - 1) * (Real.cosh v - 1)| + |φ u - φ w| + |φ v| := by
      calc |E| ≤ |(Real.cosh u - 1) * (Real.cosh v - 1) + (φ u - φ w)| + |φ v| := abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    have h1' : Real.cosh 1 ^ 2 * u ^ 2 * v ^ 2 ≤ Real.cosh 1 ^ 2 * u * (u * v) := by
      calc Real.cosh 1 ^ 2 * u ^ 2 * v ^ 2 = Real.cosh 1 ^ 2 * u * (u * v) * v := by ring
        _ ≤ Real.cosh 1 ^ 2 * u * (u * v) * 1 := by gcongr
        _ = _ := mul_one _
    have h2' : (Real.cosh 1 / 6) * v ^ 3 ≤ Real.cosh 1 * u * (u * v) := by
      have hch16 : Real.cosh 1 / 6 ≤ Real.cosh 1 := by linarith [Real.cosh_pos 1]
      have hvv' : v * v ≤ u * v := mul_le_mul_of_nonneg_right hvu hv.le
      have hv_le : v * (v * v) ≤ u * (u * v) := mul_le_mul hvu hvv' (by positivity) hu.le
      calc (Real.cosh 1 / 6) * v ^ 3 = (Real.cosh 1 / 6) * (v * (v * v)) := by ring
        _ ≤ Real.cosh 1 * (u * (u * v)) :=
          mul_le_mul hch16 hv_le (by positivity) (Real.cosh_pos 1).le
        _ = Real.cosh 1 * u * (u * v) := by ring
    have h3' : 2 * Real.cosh 1 * u ^ 2 * v = 2 * Real.cosh 1 * u * (u * v) := by ring
    linarith
  set c0 : ℝ := (u ^ 2 + v ^ 2 - w ^ 2) / (2 * u * v)
  have hc0_abs : |c0| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have : w ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ hw0 hwu 2
      linarith
    · have : (u - v) ^ 2 ≤ w ^ 2 := by
        have h1 : u - v ≤ w := by linarith [(abs_le.1 hw_abs).2]
        nlinarith [hvu, hw0]
      linarith
  have hcos_eq : (Real.cosh u * Real.cosh v - Real.cosh w) / (Real.sinh u * Real.sinh v) =
      qu * qv * (c0 + E / (u * v)) := by
    rw [hE_cosh]
    simp only [c0, qu, qv]
    field_simp [hshu.ne', hshv.ne', hu.ne', hv.ne']
  rw [hcos_eq]
  have hdiff : |c0 - qu * qv * (c0 + E / (u * v))| ≤ (Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * u := by
    calc |c0 - qu * qv * (c0 + E / (u * v))|
        = |(1 - qu * qv) * c0 - qu * qv * (E / (u * v))| := by ring_nf
      _ ≤ |(1 - qu * qv) * c0| + |qu * qv * (E / (u * v))| := abs_sub _ _
      _ = (1 - qu * qv) * |c0| + (qu * qv) * |E / (u * v)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hq_le_one),
          abs_of_nonneg (mul_nonneg hqu0 hqv0)]
      _ ≤ (Real.cosh 1 * u) * 1 + 1 * ((Real.cosh 1 ^ 2 + 3 * Real.cosh 1) * u) := by
        gcongr
      _ = (Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * u := by ring
  exact hdiff.trans (by nlinarith [hu.le])

private lemma real_cosK_pos_diff {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hu_half : u ≤ 1 / 2) (hw0 : 0 ≤ w) (hwu : w ≤ u + v) (hw_abs : |u - w| ≤ v) :
    |(u ^ 2 + v ^ 2 - w ^ 2) / (2 * u * v) -
        (Real.cos w - Real.cos u * Real.cos v) / (Real.sin u * Real.sin v)| ≤ 3 * u := by
  have sin_lb : ∀ t, 0 < t → t ≤ 1 / 2 →
      0 < Real.sin t ∧ t / Real.sin t ∈ Icc 1 (1 + t / 6) := by
    intro t ht0 ht1
    have hge := Real.sin_ge_sub_cube ht0.le
    have hhalf : t / 2 ≤ t - t ^ 3 / 6 := by nlinarith [sq_nonneg t]
    have hspos : 0 < Real.sin t := lt_of_lt_of_le (half_pos ht0) (hhalf.trans hge)
    refine ⟨hspos, (one_le_div hspos).2 (Real.sin_le ht0.le), (div_le_iff₀ hspos).2 ?_⟩
    have h1 : t - Real.sin t ≤ (t / 6) * (t / 2) := by nlinarith [sq_nonneg t]
    have h2 : (t / 6) * (t / 2) ≤ (t / 6) * Real.sin t := by
      gcongr; exact hhalf.trans hge
    linarith
  obtain ⟨hsu_pos, hqu⟩ := sin_lb u hu hu_half
  obtain ⟨hsv_pos, hqv⟩ := sin_lb v hv (hvu.trans hu_half)
  set qu : ℝ := u / Real.sin u
  set qv : ℝ := v / Real.sin v
  have hqu0 : 0 ≤ qu := by linarith [hqu.1]
  have hqv0 : 0 ≤ qv := by linarith [hqv.1]
  have hq_ge_one : 1 ≤ qu * qv := by nlinarith [hqu.1, hqv.1]
  have hq_le_two : qu * qv ≤ 2 := by
    have h1 : qu ≤ 13 / 12 := by linarith [hqu.2]
    have h2 : qv ≤ 13 / 12 := by linarith [hqv.2]
    nlinarith
  have hq_sub : qu * qv - 1 ≤ u := by
    have h1 : qu - 1 ≤ u / 6 := by linarith [hqu.2]
    have h2 : qv - 1 ≤ v / 6 := by linarith [hqv.2]
    have h3 : (qu - 1) * qv ≤ (u / 6) * (13 / 12) :=
      mul_le_mul h1 (by linarith [hqv.2]) hqv0 (by positivity)
    have hmul : qu * qv - 1 = (qu - 1) * qv + (qv - 1) := by ring
    linarith
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 - Real.cos t)
  let E : ℝ := (ψ w - ψ u) - ψ v - (1 - Real.cos u) * (1 - Real.cos v)
  have hE_cos : Real.cos w - Real.cos u * Real.cos v = (u ^ 2 + v ^ 2 - w ^ 2) / 2 + E := by
    simp only [E, ψ]; ring
  have h1cu : 0 ≤ 1 - Real.cos u ∧ 1 - Real.cos u ≤ u ^ 2 / 2 :=
    ⟨sub_nonneg.2 (Real.cos_le_one u), by linarith [Real.one_sub_sq_div_two_le_cos (x := u)]⟩
  have h1cv : 0 ≤ 1 - Real.cos v ∧ 1 - Real.cos v ≤ v ^ 2 / 2 :=
    ⟨sub_nonneg.2 (Real.cos_le_one v), by linarith [Real.one_sub_sq_div_two_le_cos (x := v)]⟩
  have hE1 : |(1 - Real.cos u) * (1 - Real.cos v)| ≤ u ^ 2 * v ^ 2 / 4 := by
    rw [abs_of_nonneg (mul_nonneg h1cu.1 h1cv.1)]
    calc (1 - Real.cos u) * (1 - Real.cos v) ≤ (u ^ 2 / 2) * (v ^ 2 / 2) :=
          mul_le_mul h1cu.2 h1cv.2 h1cv.1 (by positivity)
      _ = u ^ 2 * v ^ 2 / 4 := by ring
  have hE2 : |ψ v| ≤ v ^ 4 / 24 := by
    have hbv := sq_div_two_sub_one_sub_cos_bounds hv.le
    rw [abs_of_nonneg hbv.1]; exact hbv.2
  have hE3 : |ψ w - ψ u| ≤ (4 / 3) * u ^ 3 * v := by
    have hbd : ∀ t ∈ Icc (min w u) (max w u), |t - Real.sin t| ≤ (4 / 3) * u ^ 3 := by
      intro t ht
      have ht0 : 0 ≤ t := (le_min hw0 hu.le).trans ht.1
      rw [abs_of_nonneg (sub_nonneg.2 (Real.sin_le ht0))]
      have ht2u : t ≤ 2 * u := ht.2.trans (max_le (by linarith) (by linarith))
      calc t - Real.sin t ≤ t ^ 3 / 6 := by linarith [Real.sin_ge_sub_cube ht0]
        _ ≤ (2 * u) ^ 3 / 6 := by gcongr
        _ = (4 / 3) * u ^ 3 := by ring
    have hmvt := abs_sub_le_of_deriv_le ψ (fun t ↦ t - Real.sin t) (fun t ↦
      (((hasDerivAt_pow 2 t).div_const 2).fun_sub
        ((hasDerivAt_const t 1).fun_sub (Real.hasDerivAt_cos t))).congr_deriv (by ring)) hbd
    rw [abs_sub_comm w u] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hw_abs (by positivity))
  have huv_pos : 0 < u * v := mul_pos hu hv
  have hE_div : |E / (u * v)| ≤ u := by
    rw [abs_div, abs_of_pos huv_pos, div_le_iff₀ huv_pos]
    have htri : |E| ≤ |ψ w - ψ u| + |ψ v| + |(1 - Real.cos u) * (1 - Real.cos v)| := by
      calc |E| ≤ |ψ w - ψ u - ψ v| + |(1 - Real.cos u) * (1 - Real.cos v)| := abs_sub _ _
        _ ≤ _ := by gcongr; exact abs_sub _ _
    have h1' : u ^ 2 * v ^ 2 / 4 ≤ (1 / 8) * u * (u * v) := by
      have hv_half : v ≤ 1 / 2 := hvu.trans hu_half
      calc u ^ 2 * v ^ 2 / 4 = (1 / 4) * v * u * (u * v) := by ring
        _ ≤ (1 / 4) * (1 / 2) * u * (u * v) := by gcongr
        _ = (1 / 8) * u * (u * v) := by ring
    have h2' : v ^ 4 / 24 ≤ (1 / 24) * u * (u * v) := by
      have hv1 : v ≤ 1 := (hvu.trans hu_half).trans (by norm_num)
      have hv2 : v ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hv.le hvu 2
      calc v ^ 4 / 24 = (1 / 24) * v ^ 2 * v * v := by ring
        _ ≤ (1 / 24) * u ^ 2 * v * 1 := by gcongr
        _ = (1 / 24) * u * (u * v) := by ring
    have h3' : (4 / 3) * u ^ 3 * v ≤ (2 / 3) * u * (u * v) := by
      calc (4 / 3) * u ^ 3 * v = (4 / 3) * u * u * (u * v) := by ring
        _ ≤ (4 / 3) * (1 / 2) * u * (u * v) := by gcongr
        _ = (2 / 3) * u * (u * v) := by ring
    have hsum_le : (1 / 8 + 1 / 24 + 2 / 3 : ℝ) * u * (u * v) ≤ u * (u * v) := by
      nlinarith [mul_pos hu huv_pos]
    linarith
  set c0 : ℝ := (u ^ 2 + v ^ 2 - w ^ 2) / (2 * u * v)
  have hc0_abs : |c0| ≤ 1 := by
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor
    · have : w ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ hw0 hwu 2
      linarith
    · have : (u - v) ^ 2 ≤ w ^ 2 := by
        have h1 : u - v ≤ w := by linarith [(abs_le.1 hw_abs).2]
        nlinarith [hvu, hw0]
      linarith
  have hcos_eq : (Real.cos w - Real.cos u * Real.cos v) / (Real.sin u * Real.sin v) =
      qu * qv * (c0 + E / (u * v)) := by
    rw [hE_cos]
    simp only [c0, qu, qv]
    field_simp [hsu_pos.ne', hsv_pos.ne', hu.ne', hv.ne']
  rw [hcos_eq]
  calc |c0 - qu * qv * (c0 + E / (u * v))|
      = |(1 - qu * qv) * c0 - qu * qv * (E / (u * v))| := by ring_nf
    _ ≤ |(1 - qu * qv) * c0| + |qu * qv * (E / (u * v))| := abs_sub _ _
    _ = (qu * qv - 1) * |c0| + (qu * qv) * |E / (u * v)| := by
      rw [abs_mul, abs_mul, abs_sub_comm 1 (qu * qv),
        abs_of_nonneg (sub_nonneg.2 hq_ge_one), abs_of_nonneg (mul_nonneg hqu0 hqv0)]
    _ ≤ u * 1 + 2 * u := by gcongr
    _ = 3 * u := by ring

/-- Small-scale quadratic/linear comparison bound between the Euclidean comparison cosine
`Metric.comparisonCos` and the constant-curvature-$\kappa$ comparison cosine `Metric.comparisonCosK`
when $\sqrt{|\kappa|} \, d(p, x) \le 1/2$ and $\sqrt{|\kappa|} \, d(p, y) \le 1/2$. -/
theorem comparisonCos_sub_comparisonCosK_bound {X : Type*} [PseudoMetricSpace X]
    (κ : ℝ) {p x y : X} (hx : 0 < dist p x) (hy : 0 < dist p y)
    (hbx : Real.sqrt |κ| * dist p x ≤ 1 / 2) (hby : Real.sqrt |κ| * dist p y ≤ 1 / 2) :
    |comparisonCos p x y - comparisonCosK κ p x y| ≤
      (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| * max (dist p x) (dist p y) := by
  wlog hle : dist p y ≤ dist p x generalizing x y
  · rw [comparisonCos_comm, comparisonCosK_comm, max_comm]
    exact this hy hx hby hbx (le_of_not_ge hle)
  rw [max_eq_left hle]
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · set r : ℝ := Real.sqrt (-κ)
    have hr_eq : Real.sqrt |κ| = r := by rw [abs_of_neg hκ]
    have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
    rw [hr_eq] at hbx ⊢
    have htri : dist x y ≤ dist p x + dist p y := by
      simpa only [dist_comm x p] using dist_triangle x p y
    have habs : |dist p x - dist x y| ≤ dist p y := by
      have h1 : dist p x - dist x y ≤ dist p y := by
        have := dist_triangle p y x; rw [dist_comm y x] at this; linarith
      have h2 : dist x y - dist p x ≤ dist p y := by
        have := dist_triangle x p y; rw [dist_comm x p] at this; linarith
      exact abs_le.2 ⟨by linarith, h1⟩
    have hw_abs : |r * dist p x - r * dist x y| ≤ r * dist p y := by
      rw [← mul_sub, abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left habs hr.le
    have hmain := real_cosK_neg_diff (mul_pos hr hx) (mul_pos hr hy)
      (mul_le_mul_of_nonneg_left hle hr.le) hbx (mul_nonneg hr.le dist_nonneg)
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hr.le) hw_abs
    rw [comparisonCosK_of_neg hκ]
    have hcos0 : comparisonCos p x y = ((r * dist p x) ^ 2 + (r * dist p y) ^ 2 -
        (r * dist x y) ^ 2) / (2 * (r * dist p x) * (r * dist p y)) := by
      rw [comparisonCos_def]; field_simp [hr.ne', hx.ne', hy.ne']
    rw [hcos0]
    exact hmain.trans (le_of_eq (by ring))
  · simp only [comparisonCosK_zero, sub_self, abs_zero, Real.sqrt_zero, mul_zero, zero_mul,
      le_refl]
  · set r : ℝ := Real.sqrt κ
    have hr_eq : Real.sqrt |κ| = r := by rw [abs_of_pos hκ]
    have hr : 0 < r := Real.sqrt_pos.2 hκ
    rw [hr_eq] at hbx ⊢
    have htri : dist x y ≤ dist p x + dist p y := by
      simpa only [dist_comm x p] using dist_triangle x p y
    have habs : |dist p x - dist x y| ≤ dist p y := by
      have h1 : dist p x - dist x y ≤ dist p y := by
        have := dist_triangle p y x; rw [dist_comm y x] at this; linarith
      have h2 : dist x y - dist p x ≤ dist p y := by
        have := dist_triangle x p y; rw [dist_comm x p] at this; linarith
      exact abs_le.2 ⟨by linarith, h1⟩
    have hw_abs : |r * dist p x - r * dist x y| ≤ r * dist p y := by
      rw [← mul_sub, abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left habs hr.le
    have hmain := real_cosK_pos_diff (mul_pos hr hx) (mul_pos hr hy)
      (mul_le_mul_of_nonneg_left hle hr.le) hbx (mul_nonneg hr.le dist_nonneg)
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hr.le) hw_abs
    rw [comparisonCosK_def]; simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte]
    have hcos0 : comparisonCos p x y = ((r * dist p x) ^ 2 + (r * dist p y) ^ 2 -
        (r * dist x y) ^ 2) / (2 * (r * dist p x) * (r * dist p y)) := by
      rw [comparisonCos_def]; field_simp [hr.ne', hx.ne', hy.ne']
    rw [hcos0]
    have hbd3 : 3 * (r * dist p x) ≤ (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * r * dist p x := by
      have h1 : (1 : ℝ) ≤ Real.cosh 1 := Real.one_le_cosh 1
      have : (3 : ℝ) ≤ 4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1 := by nlinarith
      nlinarith [mul_pos hr hx]
    exact hmain.trans hbd3

end ComparisonCosAsymptotics

/-! ### 2. Alexandrov Angles in $\mathrm{CAT}(\kappa)$ Spaces and Geodesic Uniqueness -/

section CATKappaAngles

section Helpers

private lemma dist_lt_pi_div_sqrt_of_perim_lt {X : Type*} [PseudoMetricSpace X] {κ : ℝ}
    (hκ : 0 < κ) {p x y : X}
    (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ) :
    dist p x < Real.pi / Real.sqrt κ ∧ dist p y < Real.pi / Real.sqrt κ ∧
      dist p x + dist p y + dist x y < 2 * Real.pi / Real.sqrt κ := by
  rw [catKappaDiameter_of_pos hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at hperim
  have hreal := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hperim
  have htri1 : dist p x ≤ dist p y + dist x y := by
    simpa only [dist_comm y x] using dist_triangle p y x
  have htri2 : dist p y ≤ dist p x + dist x y := dist_triangle p x y
  refine ⟨by linarith, by linarith, by rw [mul_div_assoc]; exact hreal⟩

/-- For a triangle of perimeter strictly less than $2 \cdot \mathrm{catKappaDiameter}\,\kappa$,
$\cos \tilde{\angle}_\kappa(x\, p\, y) = \mathrm{comparisonCosK}\,\kappa\, p\, x\, y$. -/
lemma cos_comparisonAngleK_of_perim_lt {X : Type*} [PseudoMetricSpace X] {κ : ℝ}
    {p x y : X} (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ) :
    Real.cos (comparisonAngleK κ p x y) = comparisonCosK κ p x y := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact cos_comparisonAngleK_of_nonpos hκ p x y
  · obtain ⟨hx, hy, hsum⟩ := dist_lt_pi_div_sqrt_of_perim_lt hκ hperim
    exact cos_comparisonAngleK_of_pos hx hy hsum.le

private lemma tendsto_nhdsGT_prod_sInf_of_mono_Ioc {L : ℝ} (hL : 0 < L) {g : ℝ × ℝ → ℝ}
    (hbdd : ∀ q ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L, 0 ≤ g q)
    (hmono : ∀ q₁ ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L,
      ∀ q₂ ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L,
        q₁.1 ≤ q₂.1 → q₁.2 ≤ q₂.2 → g q₁ ≤ g q₂) :
    Tendsto g (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sInf (g '' (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L)))) := by
  set S : Set (ℝ × ℝ) := Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L
  have hS_ne : (g '' S).Nonempty := ⟨g (L, L), (L, L), ⟨⟨hL, le_rfl⟩, ⟨hL, le_rfl⟩⟩, rfl⟩
  have hS_bdd : BddBelow (g '' S) := ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact hbdd q hq⟩
  have hIoc : ∀ {r : ℝ}, 0 < r → Ioc (0 : ℝ) r ∈ 𝓝[>] (0 : ℝ) := fun hr ↦
    mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Ioc_self
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.prod_mem_prod (hIoc hL) (hIoc hL)] with q hq
    exact ha.trans_le (csInf_le hS_bdd ⟨q, hq, rfl⟩)
  · obtain ⟨_, ⟨q₀, hq₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne hb
    filter_upwards [Filter.prod_mem_prod (hIoc hq₀.1.1) (hIoc hq₀.2.1)] with q hq
    have hqS : q ∈ S := ⟨⟨hq.1.1, hq.1.2.trans hq₀.1.2⟩, ⟨hq.2.1, hq.2.2.trans hq₀.2.2⟩⟩
    exact (hmono q hqS q₀ hq₀ hq.1.2 hq.2.2).trans_lt hlt

end Helpers

/-- When $x \ne p$ (and $d(p, x) < \pi / \sqrt{\kappa}$ if $\kappa > 0$), the curvature-$\kappa$
comparison cosine of $(p, x, x)$ equals $1$. -/
lemma comparisonCosK_self {X : Type*} [MetricSpace X] (κ : ℝ) {p x : X} (hx : x ≠ p)
    (hdom : 0 < κ → dist p x < Real.pi / Real.sqrt κ) :
    comparisonCosK κ p x x = 1 := by
  have hd : 0 < dist p x := dist_pos.2 hx.symm
  rw [comparisonCosK_def]
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · simp only [hκ, ↓reduceIte, dist_self, mul_zero, Real.cosh_zero]
    have hr := Real.sqrt_pos.2 (neg_pos.2 hκ)
    have hsh : Real.sinh (Real.sqrt (-κ) * dist p x) ≠ 0 :=
      (Real.sinh_pos_iff.2 (mul_pos hr hd)).ne'
    field_simp [hsh]
    have hid := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ) * dist p x)
    linarith
  · simp only [lt_self_iff_false, ↓reduceIte, comparisonCos_self hx]
  · simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte, dist_self, mul_zero, Real.cos_zero]
    have hr := Real.sqrt_pos.2 hκ
    have hlt := hdom hκ
    have hsin : Real.sin (Real.sqrt κ * dist p x) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hd)
        (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hlt)).ne'
    field_simp [hsin]
    linarith [Real.sin_sq_add_cos_sq (Real.sqrt κ * dist p x)]

/-- When $x \ne p$ (and $d(p, x) < \pi / \sqrt{\kappa}$ if $\kappa > 0$), the curvature-$\kappa$
comparison angle of $(p, x, x)$ equals $0$. -/
lemma comparisonAngleK_self {X : Type*} [MetricSpace X] (κ : ℝ) {p x : X} (hx : x ≠ p)
    (hdom : 0 < κ → dist p x < Real.pi / Real.sqrt κ) :
    comparisonAngleK κ p x x = 0 := by
  rw [comparisonAngleK_def, comparisonCosK_self κ hx hdom, Real.arccos_one]

private lemma unitGeodesicGerm_comparisonAngleK_mono {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) {s s' t t' : ℝ}
    (hs : 0 < s) (hs' : s' ≤ γ₁.len) (hss' : s ≤ s')
    (ht : 0 < t) (ht' : t' ≤ γ₂.len) (htt' : t ≤ t')
    (hperim : edist p (γ₁ s') + edist p (γ₂ t') + edist (γ₁ s') (γ₂ t') <
      2 * catKappaDiameter κ) :
    comparisonAngleK κ p (γ₁ s) (γ₂ t) ≤ comparisonAngleK κ p (γ₁ s') (γ₂ t') := by
  have hs'_pos : 0 < s' := hs.trans_le hss'
  have ht'_pos : 0 < t' := ht.trans_le htt'
  have hs'_mem : s' ∈ Icc 0 γ₁.len := ⟨hs'_pos.le, hs'⟩
  have ht'_mem : t' ∈ Icc 0 γ₂.len := ⟨ht'_pos.le, ht'⟩
  have hne1 : γ₁ s' ≠ p := fun heq ↦ by
    have hd := γ₁.dist_zero_apply hs'_mem
    rw [heq, dist_self] at hd
    exact hs'_pos.ne hd
  have hne2 : γ₂ t' ≠ p := fun heq ↦ by
    have hd := γ₂.dist_zero_apply ht'_mem
    rw [heq, dist_self] at hd
    exact ht'_pos.ne hd
  let σ₁ : ℝ → X := fun u ↦ γ₁ (u * s')
  let σ₂ : ℝ → X := fun v ↦ γ₂ (v * t')
  have hσ₁ : TauCeti.IsGeodesicSegment σ₁ p (γ₁ s') :=
    { source := by simp only [σ₁, zero_mul, γ₁.apply_zero]
      target := by simp only [σ₁, one_mul]
      dist_eq := fun u hu v hv ↦ by
        have hu' : u * s' ∈ Icc 0 γ₁.len :=
          ⟨mul_nonneg hu.1 hs'_pos.le, (mul_le_of_le_one_left hs'_pos.le hu.2).trans hs'⟩
        have hv' : v * s' ∈ Icc 0 γ₁.len :=
          ⟨mul_nonneg hv.1 hs'_pos.le, (mul_le_of_le_one_left hs'_pos.le hv.2).trans hs'⟩
        rw [γ₁.dist_apply hu' hv', γ₁.dist_zero_apply hs'_mem, ← sub_mul, abs_mul,
          abs_of_pos hs'_pos] }
  have hσ₂ : TauCeti.IsGeodesicSegment σ₂ p (γ₂ t') :=
    { source := by simp only [σ₂, zero_mul, γ₂.apply_zero]
      target := by simp only [σ₂, one_mul]
      dist_eq := fun u hu v hv ↦ by
        have hu' : u * t' ∈ Icc 0 γ₂.len :=
          ⟨mul_nonneg hu.1 ht'_pos.le, (mul_le_of_le_one_left ht'_pos.le hu.2).trans ht'⟩
        have hv' : v * t' ∈ Icc 0 γ₂.len :=
          ⟨mul_nonneg hv.1 ht'_pos.le, (mul_le_of_le_one_left ht'_pos.le hv.2).trans ht'⟩
        rw [γ₂.dist_apply hu' hv', γ₂.dist_zero_apply ht'_mem, ← sub_mul, abs_mul,
          abs_of_pos ht'_pos] }
  have hu : s / s' ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs hs'_pos, (div_le_one hs'_pos).2 hss'⟩
  have hv : t / t' ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht ht'_pos, (div_le_one ht'_pos).2 htt'⟩
  have hcmp := h.2.2 p (γ₁ s') (γ₂ t') σ₁ σ₂ hne1 hne2 hσ₁ hσ₂ hperim (s / s') hu (t / t') hv
  simpa only [σ₁, σ₂, div_mul_cancel₀ _ hs'_pos.ne', div_mul_cancel₀ _ ht'_pos.ne'] using hcmp

private lemma unitGeodesicGerm_small_perim {X : Type*} [PseudoMetricSpace X] (κ : ℝ) {p : X}
    (γ₁ γ₂ : UnitGeodesicGerm X p) :
    ∃ L : ℝ, 0 < L ∧ L ≤ γ₁.len ∧ L ≤ γ₂.len ∧
      (∀ s ∈ Ioc (0 : ℝ) L, ∀ t ∈ Ioc (0 : ℝ) L,
        edist p (γ₁ s) + edist p (γ₂ t) + edist (γ₁ s) (γ₂ t) < 2 * catKappaDiameter κ) ∧
      (∀ s ∈ Ioc (0 : ℝ) L, ∀ t ∈ Ioc (0 : ℝ) L,
        Real.sqrt |κ| * dist p (γ₁ s) ≤ 1 / 2 ∧ Real.sqrt |κ| * dist p (γ₂ t) ≤ 1 / 2) := by
  let L0 : ℝ := min γ₁.len (min γ₂.len (1 / (2 * (Real.sqrt |κ| + 1))))
  have hL0 : 0 < L0 := lt_min γ₁.len_pos (lt_min γ₂.len_pos (by positivity))
  have hbound : ∀ s ∈ Ioc (0 : ℝ) L0, ∀ t ∈ Ioc (0 : ℝ) L0,
      Real.sqrt |κ| * dist p (γ₁ s) ≤ 1 / 2 ∧ Real.sqrt |κ| * dist p (γ₂ t) ≤ 1 / 2 := by
    intro s hs t ht
    have hs1 : s ≤ γ₁.len := hs.2.trans (min_le_left _ _)
    have ht1 : t ≤ γ₂.len := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hs_L : s ≤ 1 / (2 * (Real.sqrt |κ| + 1)) :=
      hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht_L : t ≤ 1 / (2 * (Real.sqrt |κ| + 1)) :=
      ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [γ₁.dist_zero_apply ⟨hs.1.le, hs1⟩, γ₂.dist_zero_apply ⟨ht.1.le, ht1⟩]
    have hden : Real.sqrt |κ| + 1 ≠ 0 := by positivity
    constructor
    · calc Real.sqrt |κ| * s ≤ (Real.sqrt |κ| + 1) * s := by nlinarith [hs.1]
        _ ≤ (Real.sqrt |κ| + 1) * (1 / (2 * (Real.sqrt |κ| + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
    · calc Real.sqrt |κ| * t ≤ (Real.sqrt |κ| + 1) * t := by nlinarith [ht.1]
        _ ≤ (Real.sqrt |κ| + 1) * (1 / (2 * (Real.sqrt |κ| + 1))) := by gcongr
        _ = 1 / 2 := by field_simp
  refine ⟨L0, hL0, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, hbound⟩
  intro s hs t ht
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [catKappaDiameter_of_nonpos hκ, ENNReal.mul_top two_ne_zero]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, edist_lt_top _ _⟩, edist_lt_top _ _⟩
  · rw [catKappaDiameter_of_pos hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have htri : dist (γ₁ s) (γ₂ t) ≤ dist p (γ₁ s) + dist p (γ₂ t) := by
      simpa only [dist_comm (γ₁ s) p] using dist_triangle (γ₁ s) p (γ₂ t)
    have hr_pos : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
    have hb := hbound s hs t ht
    rw [abs_of_pos hκ] at hb
    have hmul_tri := mul_le_mul_of_nonneg_left htri hr_pos.le
    rw [mul_add] at hmul_tri
    have hsum_mul : Real.sqrt κ * (dist p (γ₁ s) + dist p (γ₂ t) + dist (γ₁ s) (γ₂ t)) ≤ 2 := by
      rw [mul_add, mul_add]
      linarith
    have hlt_2pi : Real.sqrt κ * (dist p (γ₁ s) + dist p (γ₂ t) + dist (γ₁ s) (γ₂ t)) <
        2 * Real.pi := hsum_mul.trans_lt (by linarith [Real.two_le_pi])
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hr_pos).2 (by rw [mul_comm]; exact hlt_2pi)

private lemma tendsto_comparisonCos_sub_comparisonCosK {X : Type*} [PseudoMetricSpace X] (κ : ℝ)
    {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    Tendsto (fun q : ℝ × ℝ ↦
        comparisonCos p (γ₁ q.1) (γ₂ q.2) - comparisonCosK κ p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL, hL1, hL2, _, hhalf⟩ := unitGeodesicGerm_small_perim κ γ₁ γ₂
  let C : ℝ := (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ|
  have hC0 : 0 ≤ C := by positivity
  have hbound : Tendsto (fun q : ℝ × ℝ ↦ C * max q.1 q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
      tendsto_fst.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    have h2 : Tendsto (fun q : ℝ × ℝ ↦ q.2) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
      tendsto_snd.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
    simpa using (h1.max h2).const_mul C
  have hIoc : Ioc (0 : ℝ) L ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hL) Ioo_subset_Ioc_self
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      |comparisonCos p (γ₁ q.1) (γ₂ q.2) - comparisonCosK κ p (γ₁ q.1) (γ₂ q.2)| ≤
        C * max q.1 q.2 := by
    filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
    have h1 : q.1 ∈ Icc 0 γ₁.len := ⟨hq.1.1.le, hq.1.2.trans hL1⟩
    have h2 : q.2 ∈ Icc 0 γ₂.len := ⟨hq.2.1.le, hq.2.2.trans hL2⟩
    have hdx : 0 < dist p (γ₁ q.1) := by rw [γ₁.dist_zero_apply h1]; exact hq.1.1
    have hdy : 0 < dist p (γ₂ q.2) := by rw [γ₂.dist_zero_apply h2]; exact hq.2.1
    have hbd := comparisonCos_sub_comparisonCosK_bound κ hdx hdy
      (hhalf q.1 hq.1 q.2 hq.2).1 (hhalf q.1 hq.1 q.2 hq.2).2
    rwa [γ₁.dist_zero_apply h1, γ₂.dist_zero_apply h2] at hbd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound.neg) hbound
    (hev.mono fun q hq ↦ (abs_le.1 hq).1) (hev.mono fun q hq ↦ (abs_le.1 hq).2)

namespace UnitGeodesicGerm

/-- In any $\mathrm{CAT}(\kappa)$ space ($\kappa \in \mathbb{R}$), every pair of unit-speed geodesic
germs based at $p$ admits an Alexandrov angle. -/
theorem hasAlexandrovAngle_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    HasAlexandrovAngle γ₁ γ₂ := by
  obtain ⟨L, hL, hL1, hL2, hperim, _⟩ := unitGeodesicGerm_small_perim κ γ₁ γ₂
  let gK : ℝ × ℝ → ℝ := fun q ↦ comparisonAngleK κ p (γ₁ q.1) (γ₂ q.2)
  have hgK : Tendsto gK (𝓝[>] 0 ×ˢ 𝓝[>] 0)
      (𝓝 (sInf (gK '' (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L)))) :=
    tendsto_nhdsGT_prod_sInf_of_mono_Ioc hL
      (fun q _ ↦ comparisonAngleK_nonneg κ p (γ₁ q.1) (γ₂ q.2))
      (fun q₁ hq₁ q₂ hq₂ h1 h2 ↦
        unitGeodesicGerm_comparisonAngleK_mono h γ₁ γ₂ hq₁.1.1 (hq₂.1.2.trans hL1) h1
          hq₁.2.1 (hq₂.2.2.trans hL2) h2 (hperim q₂.1 hq₂.1 q₂.2 hq₂.2))
  set θ : ℝ := sInf (gK '' (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L))
  have hnb : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Filter.prod_neBot.2 ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
  have hθ_mem : θ ∈ Icc 0 Real.pi := isClosed_Icc.mem_of_tendsto hgK
    (Eventually.of_forall fun q ↦ ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩)
  have hcosK : Tendsto (fun q : ℝ × ℝ ↦ comparisonCosK κ p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
    have hcos := (Real.continuous_cos.tendsto θ).comp hgK
    refine hcos.congr' ?_
    have hIoc : Ioc (0 : ℝ) L ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT hL) Ioo_subset_Ioc_self
    filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
    exact cos_comparisonAngleK_of_perim_lt (hperim q.1 hq.1 q.2 hq.2)
  have hcos : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
    simpa only [add_zero, add_sub_cancel] using
      hcosK.add (tendsto_comparisonCos_sub_comparisonCosK κ γ₁ γ₂)
  have hang : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ₁ 0) (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 θ) := by
    have hlim := (Real.continuous_arccos.tendsto (Real.cos θ)).comp hcos
    rw [Real.arccos_cos hθ_mem.1 hθ_mem.2] at hlim
    simpa only [Function.comp_def, γ₁.apply_zero, ← comparisonAngle_def] using hlim
  exact hasAlexandrovAngle_iff.2 ⟨θ, hang⟩

/-- In a $\mathrm{CAT}(\kappa)$ space, the Alexandrov angle between unit-speed geodesic germs at
$p$ lies in $[0, \pi]$. -/
theorem alexandrovAngle_mem_Icc_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ ∈ Icc 0 Real.pi :=
  (hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₂).alexandrovAngle_mem_Icc

/-- Nonnegativity of the Alexandrov angle between unit-speed geodesic germs in a
$\mathrm{CAT}(\kappa)$ space. -/
theorem alexandrovAngle_nonneg_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    0 ≤ alexandrovAngle γ₁ γ₂ :=
  (alexandrovAngle_mem_Icc_of_isCATKappaSpace h γ₁ γ₂).1

/-- Upper bound $\pi$ for the Alexandrov angle between unit-speed geodesic germs in a
$\mathrm{CAT}(\kappa)$ space. -/
theorem alexandrovAngle_le_pi_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ ≤ Real.pi :=
  (alexandrovAngle_mem_Icc_of_isCATKappaSpace h γ₁ γ₂).2

/-- Triangle inequality for Alexandrov angles of unit-speed geodesic germs in a
$\mathrm{CAT}(\kappa)$ space. -/
theorem alexandrovAngle_triangle_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ γ₃ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₃ ≤ alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₃ := by
  have h12 : HasAlexandrovAngle (fun t ↦ γ₁ (t * γ₁.len)) (fun t ↦ γ₂ (t * γ₂.len)) := by
    simpa only [mul_comm _ γ₁.len, mul_comm _ γ₂.len] using
      (hasAlexandrovAngle_comp_mul_iff γ₁.len_pos γ₂.len_pos (γ₁ : ℝ → X) γ₂).2
        (hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₂)
  have h23 : HasAlexandrovAngle (fun t ↦ γ₂ (t * γ₂.len)) (fun t ↦ γ₃ (t * γ₃.len)) := by
    simpa only [mul_comm _ γ₂.len, mul_comm _ γ₃.len] using
      (hasAlexandrovAngle_comp_mul_iff γ₂.len_pos γ₃.len_pos (γ₂ : ℝ → X) γ₃).2
        (hasAlexandrovAngle_of_isCATKappaSpace h γ₂ γ₃)
  have h13 : HasAlexandrovAngle (fun t ↦ γ₁ (t * γ₁.len)) (fun t ↦ γ₃ (t * γ₃.len)) := by
    simpa only [mul_comm _ γ₁.len, mul_comm _ γ₃.len] using
      (hasAlexandrovAngle_comp_mul_iff γ₁.len_pos γ₃.len_pos (γ₁ : ℝ → X) γ₃).2
        (hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₃)
  have htri := Metric.alexandrovAngle_triangle γ₁.endpoint_ne γ₂.endpoint_ne γ₃.endpoint_ne
    γ₁.toIsGeodesicSegment γ₂.toIsGeodesicSegment γ₃.toIsGeodesicSegment h12 h23 h13
  simpa only [mul_comm _ γ₁.len, mul_comm _ γ₂.len, mul_comm _ γ₃.len,
    alexandrovAngle_comp_mul γ₁.len_pos γ₂.len_pos,
    alexandrovAngle_comp_mul γ₂.len_pos γ₃.len_pos,
    alexandrovAngle_comp_mul γ₁.len_pos γ₃.len_pos] using htri

/-- In a $\mathrm{CAT}(\kappa)$ space, the Alexandrov angle between two unit-speed geodesic germs
is at most any curvature-$\kappa$ comparison angle along a sub-hinge of perimeter strictly less
than $2 \cdot \mathrm{catKappaDiameter}\,\kappa$. -/
theorem alexandrovAngle_le_comparisonAngleK_of_isCATKappaSpace {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) {s t : ℝ}
    (hs : s ∈ Ioc 0 γ₁.len) (ht : t ∈ Ioc 0 γ₂.len)
    (hperim : edist p (γ₁ s) + edist p (γ₂ t) + edist (γ₁ s) (γ₂ t) < 2 * catKappaDiameter κ) :
    alexandrovAngle γ₁ γ₂ ≤ comparisonAngleK κ p (γ₁ s) (γ₂ t) := by
  obtain ⟨L, hL, _, _, _, _⟩ := unitGeodesicGerm_small_perim κ γ₁ γ₂
  let M : ℝ := min L (min s t)
  have hM : 0 < M := lt_min hL (lt_min hs.1 ht.1)
  have hMs : M ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hMt : M ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hθ_tendsto := (hasAlexandrovAngle_of_isCATKappaSpace h γ₁ γ₂).tendsto_alexandrovAngle
  have hcos_lim : Tendsto (fun q : ℝ × ℝ ↦ comparisonCos p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ₁ γ₂))) := by
    have hcos := (Real.continuous_cos.tendsto (alexandrovAngle γ₁ γ₂)).comp hθ_tendsto
    exact hcos.congr fun q ↦ by rw [Function.comp_apply, γ₁.apply_zero, cos_comparisonAngle]
  have hcosK_lim : Tendsto (fun q : ℝ × ℝ ↦ comparisonCosK κ p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos (alexandrovAngle γ₁ γ₂))) := by
    simpa only [sub_zero, sub_sub_cancel] using
      hcos_lim.sub (tendsto_comparisonCos_sub_comparisonCosK κ γ₁ γ₂)
  have hangK_lim : Tendsto (fun q : ℝ × ℝ ↦ comparisonAngleK κ p (γ₁ q.1) (γ₂ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (alexandrovAngle γ₁ γ₂)) := by
    have hlim := (Real.continuous_arccos.tendsto (Real.cos (alexandrovAngle γ₁ γ₂))).comp hcosK_lim
    have hmem := alexandrovAngle_mem_Icc_of_isCATKappaSpace h γ₁ γ₂
    rw [Real.arccos_cos hmem.1 hmem.2] at hlim
    simpa only [Function.comp_def, ← comparisonAngleK_def] using hlim
  have hnb : Filter.NeBot (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
    Filter.prod_neBot.2 ⟨nhdsWithin_Ioi_neBot le_rfl, nhdsWithin_Ioi_neBot le_rfl⟩
  refine le_of_tendsto hangK_lim ?_
  have hIocM : Ioc (0 : ℝ) M ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hM) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIocM hIocM] with q hq
  exact unitGeodesicGerm_comparisonAngleK_mono h γ₁ γ₂ hq.1.1 hs.2 (hq.1.2.trans hMs)
    hq.2.1 ht.2 (hq.2.2.trans hMt) hperim

end UnitGeodesicGerm

/-- In a $\mathrm{CAT}(\kappa)$ space, minimizing geodesic segments joining points at extended
distance strictly less than `Metric.catKappaDiameter κ` coincide on $[0, 1]$. -/
theorem IsCATKappaSpace.eqOn_of_isGeodesicSegment {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {x y : X} {γ₁ γ₂ : ℝ → X}
    (hd : edist x y < catKappaDiameter κ)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x y) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ x y) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  intro s hs
  by_cases hxy : y = x
  · have h1 : dist x (γ₁ s) = 0 := by rw [hγ₁.dist_source_apply hs, hxy, dist_self, mul_zero]
    have h2 : dist x (γ₂ s) = 0 := by rw [hγ₂.dist_source_apply hs, hxy, dist_self, mul_zero]
    exact (dist_eq_zero.1 h1).symm.trans (dist_eq_zero.1 h2)
  · rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hγ₁.source.trans hγ₂.source.symm
    · have hsI : s ∈ Ioc (0 : ℝ) 1 := ⟨hs0, hs.2⟩
      have hperim : edist x y + edist x y + edist y y < 2 * catKappaDiameter κ := by
        rw [edist_self, add_zero, two_mul]
        exact ENNReal.add_lt_add hd hd
      have hcmp := h.2.2 x y y γ₁ γ₂ hxy hxy hγ₁ hγ₂ hperim s hsI s hsI
      have hself0 : comparisonAngleK κ x y y = 0 := comparisonAngleK_self κ hxy fun hκ ↦ by
        rw [catKappaDiameter_of_pos hκ, edist_dist] at hd
        exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).mp hd
      have h0 : comparisonAngleK κ x (γ₁ s) (γ₂ s) = 0 :=
        le_antisymm (hcmp.trans_eq hself0) (comparisonAngleK_nonneg κ x (γ₁ s) (γ₂ s))
      have hds1 : dist x (γ₁ s) = s * dist x y := hγ₁.dist_source_apply hs
      have hds2 : dist x (γ₂ s) = s * dist x y := hγ₂.dist_source_apply hs
      have hdy1 : dist (γ₁ s) y = (1 - s) * dist x y := hγ₁.dist_apply_target hs
      have hdy2 : dist (γ₂ s) y = (1 - s) * dist x y := hγ₂.dist_apply_target hs
      have hd12_le_s : dist (γ₁ s) (γ₂ s) ≤ 2 * s * dist x y := by
        calc dist (γ₁ s) (γ₂ s) ≤ dist (γ₁ s) x + dist x (γ₂ s) := dist_triangle _ _ _
          _ = 2 * s * dist x y := by rw [dist_comm (γ₁ s) x, hds1, hds2]; ring
      have hd12_le_1s : dist (γ₁ s) (γ₂ s) ≤ 2 * (1 - s) * dist x y := by
        calc dist (γ₁ s) (γ₂ s) ≤ dist (γ₁ s) y + dist y (γ₂ s) := dist_triangle _ _ _
          _ = 2 * (1 - s) * dist x y := by rw [dist_comm y (γ₂ s), hdy1, hdy2]; ring
      have hd12_le_xy : dist (γ₁ s) (γ₂ s) ≤ dist x y := by
        rcases le_total s (1 / 2) with hs_half | hs_half
        · exact hd12_le_s.trans (by nlinarith [dist_nonneg (x := x) (y := y)])
        · exact hd12_le_1s.trans (by nlinarith [dist_nonneg (x := x) (y := y)])
      have hperi_s : edist x (γ₁ s) + edist x (γ₂ s) + edist (γ₁ s) (γ₂ s) <
          2 * catKappaDiameter κ := by
        have hsum_real : dist x (γ₁ s) + dist x (γ₂ s) + dist (γ₁ s) (γ₂ s) ≤ 2 * dist x y := by
          linarith
        have hsum_edist : edist x (γ₁ s) + edist x (γ₂ s) + edist (γ₁ s) (γ₂ s) ≤
            2 * edist x y := by
          rw [edist_dist, edist_dist, edist_dist, edist_dist,
            ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
            ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal hsum_real
        calc edist x (γ₁ s) + edist x (γ₂ s) + edist (γ₁ s) (γ₂ s) ≤ 2 * edist x y := hsum_edist
          _ = edist x y + edist x y := two_mul _
          _ < catKappaDiameter κ + catKappaDiameter κ := ENNReal.add_lt_add hd hd
          _ = 2 * catKappaDiameter κ := (two_mul _).symm
      have hcos1 : comparisonCosK κ x (γ₁ s) (γ₂ s) = 1 := by
        rw [← cos_comparisonAngleK_of_perim_lt hperi_s, h0, Real.cos_zero]
      have hds_pos : 0 < s * dist x y := mul_pos hs0 (dist_pos.2 (Ne.symm hxy))
      have hd_zero : dist (γ₁ s) (γ₂ s) = 0 := by
        rw [comparisonCosK_def] at hcos1
        rcases lt_trichotomy κ 0 with hκ | rfl | hκ
        · simp only [hκ, ↓reduceIte, hds1, hds2] at hcos1
          have hr := Real.sqrt_pos.2 (neg_pos.2 hκ)
          have hsh : Real.sinh (Real.sqrt (-κ) * (s * dist x y)) ≠ 0 :=
            (Real.sinh_pos_iff.2 (mul_pos hr hds_pos)).ne'
          rw [div_eq_one_iff_eq (mul_ne_zero hsh hsh)] at hcos1
          have hcosh1 : Real.cosh (Real.sqrt (-κ) * dist (γ₁ s) (γ₂ s)) = 1 := by
            have hid := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-κ) * (s * dist x y))
            linarith
          have hmul0 : Real.sqrt (-κ) * dist (γ₁ s) (γ₂ s) = 0 := by
            have harc := congrArg Real.arcosh hcosh1
            simpa [Real.arcosh_cosh (mul_nonneg hr.le dist_nonneg)] using harc
          exact (mul_eq_zero.1 hmul0).resolve_left hr.ne'
        · simp only [lt_self_iff_false, ↓reduceIte, comparisonCos_def, hds1, hds2] at hcos1
          rw [div_eq_one_iff_eq (by positivity)] at hcos1
          exact sq_eq_zero_iff.1 (by linarith)
        · simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte, hds1, hds2] at hcos1
          have hr := Real.sqrt_pos.2 hκ
          rw [catKappaDiameter_of_pos hκ, edist_dist] at hd
          have hxy_lt : dist x y < Real.pi / Real.sqrt κ :=
            (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hr)).mp hd
          have hs_lt : Real.sqrt κ * (s * dist x y) < Real.pi := by
            have hle_xy : s * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg hs.2
            rw [mul_comm]
            exact (lt_div_iff₀ hr).mp (hle_xy.trans_lt hxy_lt)
          have hsin : Real.sin (Real.sqrt κ * (s * dist x y)) ≠ 0 :=
            (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hds_pos) hs_lt).ne'
          rw [div_eq_one_iff_eq (mul_ne_zero hsin hsin)] at hcos1
          have hcos_eq : Real.cos (Real.sqrt κ * dist (γ₁ s) (γ₂ s)) = 1 := by
            have hid := Real.sin_sq_add_cos_sq (Real.sqrt κ * (s * dist x y))
            linarith
          have hd_lt_pi : Real.sqrt κ * dist (γ₁ s) (γ₂ s) < Real.pi := by
            rw [mul_comm]
            exact (lt_div_iff₀ hr).mp (hd12_le_xy.trans_lt hxy_lt)
          have hmul0 : Real.sqrt κ * dist (γ₁ s) (γ₂ s) = 0 :=
            Real.injOn_cos ⟨mul_nonneg hr.le dist_nonneg, hd_lt_pi.le⟩
              ⟨le_rfl, Real.pi_nonneg⟩ (by simpa [Real.cos_zero] using hcos_eq)
          exact (mul_eq_zero.1 hmul0).resolve_left hr.ne'
      exact dist_eq_zero.1 hd_zero

/-- Triangle-perimeter bound `edist a b + edist a c + edist b c < 2 * catKappaDiameter κ`
from the corresponding real distance bound when $\kappa > 0$. -/
lemma edist_sum_lt_two_catKappaDiameter {X : Type*} [PseudoMetricSpace X] (κ : ℝ) {a b c : X}
    (h : 0 < κ → dist a b + dist a c + dist b c < 2 * (Real.pi / Real.sqrt κ)) :
    edist a b + edist a c + edist b c < 2 * catKappaDiameter κ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [catKappaDiameter_of_nonpos hκ, ENNReal.mul_top two_ne_zero]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, edist_lt_top _ _⟩, edist_lt_top _ _⟩
  · rw [catKappaDiameter_of_pos hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos zero_lt_two
      (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ)))).2 ?_
    simpa only [mul_div_assoc] using h hκ

/-- Small-scale Bruhat–Tits midpoint inequality in a $\mathrm{CAT}(\kappa)$ space along the midpoint
$\gamma(1/2)$ of a minimizing geodesic segment from $x$ to $y$. -/
theorem IsCATKappaSpace.dist_apply_half_sq_le {X : Type*} [MetricSpace X] {κ : ℝ}
    (h : IsCATKappaSpace κ X) {x y : X} {γ : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X)
    (hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter κ)
    (hbx : Real.sqrt |κ| * dist x y ≤ 1 / 2) (hbz : Real.sqrt |κ| * dist x z ≤ 1 / 2) :
    dist z (γ (1 / 2)) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 +
      2 * (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ| *
        dist x y * dist x z * max (dist x y) (dist x z) := by
  let C : ℝ := (4 + Real.cosh 1 ^ 2 + 4 * Real.cosh 1) * Real.sqrt |κ|
  have hC0 : 0 ≤ C := by positivity
  have hxy_nn : 0 ≤ dist x y := dist_nonneg
  have hxz_nn : 0 ≤ dist x z := dist_nonneg
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hxm : dist x (γ (1 / 2)) = dist x y / 2 := by
    rw [hγ.dist_source_apply hhalf_mem]; ring
  have hmy : dist (γ (1 / 2)) y = dist x y / 2 := by
    rw [hγ.dist_apply_target hhalf_mem]; ring
  by_cases hxy : y = x
  · have hxm0 : dist x (γ (1 / 2)) = 0 := by rw [hxm, hxy, dist_self, zero_div]
    have hmeq : γ (1 / 2) = x := (dist_eq_zero.1 hxm0).symm
    rw [hmeq, hxy, dist_self]
    ring_nf
    exact le_rfl
  by_cases hxz : z = x
  · subst hxz
    rw [hxm, dist_self]
    ring_nf
    exact le_rfl
  have hd_xy : 0 < dist x y := dist_pos.2 (Ne.symm hxy)
  have hd_xz : 0 < dist x z := dist_pos.2 (Ne.symm hxz)
  have hd_xm : 0 < dist x (γ (1 / 2)) := by rw [hxm]; positivity
  have hbm : Real.sqrt |κ| * dist x (γ (1 / 2)) ≤ 1 / 2 := by
    rw [hxm]; linarith [mul_nonneg (Real.sqrt_nonneg |κ|) hd_xy.le]
  have h_edist_xz : edist x z < catKappaDiameter κ := by
    have htri : edist x z ≤ edist x y + edist y z := edist_triangle x y z
    have h2 : 2 * edist x z ≤ edist x y + edist x z + edist y z := by
      rw [two_mul]
      calc edist x z + edist x z ≤ edist x z + (edist x y + edist y z) := add_le_add le_rfl htri
        _ = edist x y + edist x z + edist y z := by abel
    have hlt2 : 2 * edist x z < 2 * catKappaDiameter κ := h2.trans_lt hperim
    rcases le_or_gt κ 0 with hκ | hκ
    · rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top x z
    · rw [catKappaDiameter_of_pos hκ, edist_dist] at hlt2 ⊢
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two] at hlt2
      have hreal := (ENNReal.ofReal_lt_ofReal_iff
        (mul_pos zero_lt_two (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ)))).mp hlt2
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2
        (by linarith)
  obtain ⟨σ, hσ⟩ := h.2.1 x z h_edist_xz
  have hang := h.2.2 x y z γ σ hxy hxz hγ hσ hperim
    (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_lt_one, le_rfl⟩
  rw [hσ.target] at hang
  have hperim_m : edist x (γ (1 / 2)) + edist x z + edist (γ (1 / 2)) z <
      2 * catKappaDiameter κ := by
    have htri_real : dist x (γ (1 / 2)) + dist x z + dist (γ (1 / 2)) z ≤
        dist x y + dist x z + dist y z := by
      have h1 : dist (γ (1 / 2)) z ≤ dist (γ (1 / 2)) y + dist y z := dist_triangle _ _ _
      linarith
    have hle : edist x (γ (1 / 2)) + edist x z + edist (γ (1 / 2)) z ≤
        edist x y + edist x z + edist y z := by
      simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
      exact ENNReal.ofReal_le_ofReal htri_real
    exact hle.trans_lt hperim
  have hcosK : comparisonCosK κ x y z ≤ comparisonCosK κ x (γ (1 / 2)) z := by
    rw [← cos_comparisonAngleK_of_perim_lt hperim, ← cos_comparisonAngleK_of_perim_lt hperim_m]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
      ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
  have hbd1 := (abs_le.1 (comparisonCos_sub_comparisonCosK_bound κ hd_xy hd_xz hbx hbz)).2
  have hbd2 := (abs_le.1 (comparisonCos_sub_comparisonCosK_bound κ hd_xm hd_xz hbm hbz)).1
  have hmax_le : max (dist x (γ (1 / 2))) (dist x z) ≤ max (dist x y) (dist x z) :=
    max_le_max (by rw [hxm]; linarith) le_rfl
  have hcos_ineq : comparisonCos x y z ≤
      comparisonCos x (γ (1 / 2)) z + 2 * C * max (dist x y) (dist x z) := by
    have : C * max (dist x (γ (1 / 2))) (dist x z) ≤ C * max (dist x y) (dist x z) :=
      mul_le_mul_of_nonneg_left hmax_le hC0
    linarith
  rw [comparisonCos_def, comparisonCos_def] at hcos_ineq
  have hmul := mul_le_mul_of_nonneg_right hcos_ineq (mul_pos hd_xy hd_xz).le
  have h_lhs : (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) / (2 * dist x y * dist x z) *
      (dist x y * dist x z) = (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) / 2 := by
    field_simp [hd_xy.ne', hd_xz.ne']
  have h_rhs1 : (dist x (γ (1 / 2)) ^ 2 + dist x z ^ 2 - dist (γ (1 / 2)) z ^ 2) /
      (2 * dist x (γ (1 / 2)) * dist x z) * (dist x y * dist x z) =
      dist x y ^ 2 / 4 + dist x z ^ 2 - dist (γ (1 / 2)) z ^ 2 := by
    rw [hxm]
    field_simp [hd_xy.ne', hd_xz.ne']
    ring
  rw [h_lhs, add_mul, h_rhs1] at hmul
  rw [dist_comm z (γ (1 / 2)), dist_comm z x, dist_comm z y]
  linarith

end CATKappaAngles

/-! ### 3. Space of Directions in a $\mathrm{CAT}(\kappa)$ Space -/

section CATKappaSpaceOfDirections

/-- Equivalence relation on unit-speed geodesic germs at $p$ in a $\mathrm{CAT}(\kappa)$ space
identifying germs with zero Alexandrov angle. -/
def catKappaGermSetoid {X : Type*} [MetricSpace X] {κ : ℝ} (h : IsCATKappaSpace κ X) (p : X) :
    Setoid (UnitGeodesicGerm X p) where
  r γ₁ γ₂ := alexandrovAngle γ₁ γ₂ = 0
  iseqv :=
    { refl := fun γ ↦ γ.alexandrovAngle_self
      symm := fun {γ₁ γ₂} h0 ↦ by rw [UnitGeodesicGerm.alexandrovAngle_comm, h0]
      trans := fun {γ₁ γ₂ γ₃} h₁₂ h₂₃ ↦ le_antisymm
        (by linarith [γ₁.alexandrovAngle_triangle_of_isCATKappaSpace h γ₂ γ₃])
        (γ₁.alexandrovAngle_nonneg_of_isCATKappaSpace h γ₃) }

/-- The space of directions $\Sigma_p X$ at a point $p$ of a $\mathrm{CAT}(\kappa)$ metric space,
defined as the quotient of unit-speed geodesic germs based at $p$ by zero Alexandrov angle. -/
def CATKappaSpaceOfDirections (κ : ℝ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (p : X) : Type _ :=
  Quotient (catKappaGermSetoid h p)

@[simp]
lemma catKappaGermSetoid_iff {X : Type*} [MetricSpace X] {κ : ℝ} (h : IsCATKappaSpace κ X)
    {p : X} {γ₁ γ₂ : UnitGeodesicGerm X p} :
    (catKappaGermSetoid h p).r γ₁ γ₂ ↔ alexandrovAngle γ₁ γ₂ = 0 :=
  Iff.rfl

namespace CATKappaSpaceOfDirections

variable {κ : ℝ} {X : Type*} [MetricSpace X] {h : IsCATKappaSpace κ X} {p : X}

/-- Canonical quotient map from unit-speed geodesic germs at $p$ to
`Metric.CATKappaSpaceOfDirections`. -/
def mk (h : IsCATKappaSpace κ X) (γ : UnitGeodesicGerm X p) :
    CATKappaSpaceOfDirections κ h p :=
  Quotient.mk (catKappaGermSetoid h p) γ

lemma mk_def (γ : UnitGeodesicGerm X p) :
    mk h γ = Quotient.mk (catKappaGermSetoid h p) γ :=
  rfl

/-- Surjectivity of `Metric.CATKappaSpaceOfDirections.mk`. -/
lemma mk_surjective : Function.Surjective (mk (X := X) (p := p) h) :=
  Quotient.mk_surjective

/-- Induction principle for `Metric.CATKappaSpaceOfDirections`. -/
@[elab_as_elim]
lemma inductionOn {motive : CATKappaSpaceOfDirections κ h p → Prop}
    (u : CATKappaSpaceOfDirections κ h p) (ih : ∀ γ : UnitGeodesicGerm X p, motive (mk h γ)) :
    motive u :=
  Quotient.inductionOn u ih

/-- Binary induction principle for `Metric.CATKappaSpaceOfDirections`. -/
@[elab_as_elim]
lemma inductionOn₂ {motive : CATKappaSpaceOfDirections κ h p → CATKappaSpaceOfDirections κ h p →
    Prop} (u v : CATKappaSpaceOfDirections κ h p)
    (ih : ∀ γ₁ γ₂ : UnitGeodesicGerm X p, motive (mk h γ₁) (mk h γ₂)) :
    motive u v :=
  Quotient.inductionOn₂ u v ih

/-- Two unit-speed geodesic germs at $p$ represent the same direction in
`Metric.CATKappaSpaceOfDirections` iff their Alexandrov angle is $0$. -/
@[simp, grind =]
theorem mk_eq_mk_iff {γ₁ γ₂ : UnitGeodesicGerm X p} :
    mk h γ₁ = mk h γ₂ ↔ alexandrovAngle γ₁ γ₂ = 0 :=
  Quotient.eq (r := catKappaGermSetoid h p)

lemma alexandrovAngle_eq_of_rel (h : IsCATKappaSpace κ X)
    {γ₁ γ₁' γ₂ γ₂' : UnitGeodesicGerm X p}
    (h₁ : (catKappaGermSetoid h p).r γ₁ γ₁') (h₂ : (catKappaGermSetoid h p).r γ₂ γ₂') :
    alexandrovAngle γ₁ γ₂ = alexandrovAngle γ₁' γ₂' := by
  have h10 : alexandrovAngle γ₁ γ₁' = 0 := h₁
  have h20 : alexandrovAngle γ₂ γ₂' = 0 := h₂
  have h10' : alexandrovAngle γ₁' γ₁ = 0 := by rw [UnitGeodesicGerm.alexandrovAngle_comm, h10]
  have h20' : alexandrovAngle γ₂' γ₂ = 0 := by rw [UnitGeodesicGerm.alexandrovAngle_comm, h20]
  refine le_antisymm ?_ ?_
  · calc alexandrovAngle γ₁ γ₂
        ≤ alexandrovAngle γ₁ γ₁' + alexandrovAngle γ₁' γ₂ :=
          γ₁.alexandrovAngle_triangle_of_isCATKappaSpace h γ₁' γ₂
      _ ≤ alexandrovAngle γ₁ γ₁' + (alexandrovAngle γ₁' γ₂' + alexandrovAngle γ₂' γ₂) := by
        linarith [γ₁'.alexandrovAngle_triangle_of_isCATKappaSpace h γ₂' γ₂]
      _ = alexandrovAngle γ₁' γ₂' := by rw [h10, h20', zero_add, add_zero]
  · calc alexandrovAngle γ₁' γ₂'
        ≤ alexandrovAngle γ₁' γ₁ + alexandrovAngle γ₁ γ₂' :=
          γ₁'.alexandrovAngle_triangle_of_isCATKappaSpace h γ₁ γ₂'
      _ ≤ alexandrovAngle γ₁' γ₁ + (alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₂') := by
        linarith [γ₁.alexandrovAngle_triangle_of_isCATKappaSpace h γ₂ γ₂']
      _ = alexandrovAngle γ₁ γ₂ := by rw [h10', h20, zero_add, add_zero]

/-- The Alexandrov angle metric on `Metric.CATKappaSpaceOfDirections κ h p`. -/
noncomputable instance instMetricSpace : MetricSpace (CATKappaSpaceOfDirections κ h p) where
  dist := Quotient.lift₂ (fun γ₁ γ₂ : UnitGeodesicGerm X p ↦ alexandrovAngle γ₁ γ₂)
    (fun _ _ _ _ h₁ h₂ ↦ alexandrovAngle_eq_of_rel h h₁ h₂)
  dist_self u := Quotient.inductionOn u fun γ ↦ γ.alexandrovAngle_self
  dist_comm u v := Quotient.inductionOn₂ u v fun γ₁ γ₂ ↦ γ₁.alexandrovAngle_comm γ₂
  dist_triangle u v w := Quotient.inductionOn₃ u v w fun γ₁ γ₂ γ₃ ↦
    γ₁.alexandrovAngle_triangle_of_isCATKappaSpace h γ₂ γ₃
  eq_of_dist_eq_zero {u v} h0 := Quotient.inductionOn₂ u v (fun _ _ h0 ↦ Quotient.sound h0) h0

/-- Distance between two directions in `Metric.CATKappaSpaceOfDirections` equals the Alexandrov
angle between any representing unit-speed geodesic germs. -/
@[simp, grind =]
theorem dist_mk (γ₁ γ₂ : UnitGeodesicGerm X p) :
    dist (mk h γ₁) (mk h γ₂) = alexandrovAngle γ₁ γ₂ :=
  rfl

/-- Diameter bound: any two directions in `Metric.CATKappaSpaceOfDirections` have distance at most
$\pi$. -/
@[simp]
theorem dist_le_pi (u v : CATKappaSpaceOfDirections κ h p) : dist u v ≤ Real.pi :=
  inductionOn₂ u v fun γ₁ γ₂ ↦ by
    rw [dist_mk]; exact γ₁.alexandrovAngle_le_pi_of_isCATKappaSpace h γ₂

end CATKappaSpaceOfDirections

end CATKappaSpaceOfDirections

end Metric
