/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Blumenthal Metric Transforms, Transformed Metric Spaces, and the Dini Transform

This module develops continuous concave strictly increasing metric transforms (in the sense of
Blumenthal and Schoenberg), local metric transforms with their canonical global concave-affine
extension, transformed pseudometric and metric spaces, $\omega$-Lipschitz function spaces via
`Metric.lipschitzSeminorm`, Dini transforms $D\omega(t) = \int_0^t (\omega(s) / s)\,\mathrm{d}s$,
and Lipschitz restriction estimates for order-interval-monotone metrics on $\mathbb{R}$.

## Main declarations

* `Metric.MetricTransform`: continuous, concave, strictly increasing functions
  $\omega : [0, \infty) \to \mathbb{R}$ vanishing at $0$, with `scale`, `id`, `rpow`,
  subadditivity (`Metric.MetricTransform.map_add_le`), slope antitonicity
  (`Metric.MetricTransform.div_antitoneOn`), and self-Lipschitz constant $1$
  (`Metric.MetricTransform.lipschitzWith_one`,
  `Metric.MetricTransform.lipschitzSeminorm_Ici_eq_one`).
* `Metric.LocalMetricTransform`, `Metric.LocalMetricTransform.extend`: metric transforms on a
  compact interval $[0, R]$ ($R > 0$) together with their canonical concave-affine extension
  agreeing on $[0, R / 2]$.
* `Metric.MetricTransformSpace`, `Metric.toTransform`, `Metric.transformEquiv`,
  `Metric.transformHomeomorph`: type synonym equipping $X$ with the transformed pseudometric or
  metric $\rho_\omega(x, y) = \omega(\rho(x, y))$, generating the same topology as $X$.
* `Metric.IsTransformLipschitz`, `Metric.transformLipschitzSeminorm`,
  `Metric.isTransformLipschitz_congr_nhds_zero`: $\omega$-Lipschitz functions via
  `Metric.lipschitzSeminorm` and germ invariance at $0$ on compact spaces.
* `Metric.IsDiniTransform`, `Metric.diniTransformFun`, `Metric.diniTransform`: Dini integrability
  criterion $\int_0^1 (\omega(s) / s)\,\mathrm{d}s < \infty$ and the resulting concave Dini
  transform $D\omega \in \mathrm{MetricTransform}$.
* `Metric.IsOrderIntervalMonotone`, `Metric.transformRealMetric`,
  `Metric.IsMetricLipschitzOn`, `Metric.metricLipschitzSeminormOn`,
  `Metric.lip_sum_restrictions_le`, `Metric.lip_max_restrictions_eq`, `Metric.lip_affine_eq`:
  Lipschitz bounds for sums of restrictions, unimodal restrictions, and affine maps under
  order-interval-monotone metrics on $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Metric

/-! ### 1. Global Metric Transforms -/

/-- A *metric transform* is a function $\omega : \mathbb{R} \to \mathbb{R}$ vanishing at $0$ that
is continuous, concave, and strictly increasing on $[0, \infty)$. -/
@[ext]
structure MetricTransform where
  /-- Underlying real function of the metric transform. -/
  toFun : ℝ → ℝ
  /-- Normalization $\omega(0) = 0$. -/
  map_zero' : toFun 0 = 0
  /-- Strict monotonicity on $[0, \infty)$. -/
  strictMonoOn' : StrictMonoOn toFun (Set.Ici 0)
  /-- Continuity on $[0, \infty)$. -/
  continuousOn' : ContinuousOn toFun (Set.Ici 0)
  /-- Concavity on $[0, \infty)$. -/
  concaveOn' : ConcaveOn ℝ (Set.Ici 0) toFun

namespace MetricTransform

instance instFunLike : FunLike MetricTransform ℝ ℝ where
  coe ω := ω.toFun
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    simp only [mk.injEq]
    exact h

@[simp]
lemma coe_mk (f : ℝ → ℝ) (h0 : f 0 = 0) (hm : StrictMonoOn f (Set.Ici 0))
    (hc : ContinuousOn f (Set.Ici 0)) (hv : ConcaveOn ℝ (Set.Ici 0) f) :
    (⟨f, h0, hm, hc, hv⟩ : MetricTransform) = f := rfl

@[simp, grind =]
theorem map_zero (ω : MetricTransform) : ω 0 = 0 := ω.map_zero'

theorem strictMonoOn (ω : MetricTransform) : StrictMonoOn ω (Set.Ici 0) := ω.strictMonoOn'

theorem monotoneOn (ω : MetricTransform) : MonotoneOn ω (Set.Ici 0) :=
  ω.strictMonoOn.monotoneOn

theorem continuousOn (ω : MetricTransform) : ContinuousOn ω (Set.Ici 0) := ω.continuousOn'

theorem concaveOn (ω : MetricTransform) : ConcaveOn ℝ (Set.Ici 0) ω := ω.concaveOn'

@[simp]
theorem nonneg (ω : MetricTransform) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t := by
  simpa only [map_zero] using ω.monotoneOn (le_refl 0) ht ht

theorem pos (ω : MetricTransform) {t : ℝ} (ht : 0 < t) : 0 < ω t := by
  simpa only [map_zero] using ω.strictMonoOn (le_refl 0) ht.le ht

@[simp]
theorem map_eq_zero_iff (ω : MetricTransform) {t : ℝ} (ht : 0 ≤ t) : ω t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact ω.map_zero⟩
  by_contra hne
  exact (ω.pos (lt_of_le_of_ne ht (Ne.symm hne))).ne' h

theorem continuousAt_of_pos (ω : MetricTransform) {t : ℝ} (ht : 0 < t) : ContinuousAt ω t :=
  ω.continuousOn.continuousAt (Ici_mem_nhds ht)

/-- Positive scalar multiple of a metric transform. -/
def scale (c : ℝ) (hc : 0 < c) (ω : MetricTransform) : MetricTransform where
  toFun t := c * ω t
  map_zero' := by simp [ω.map_zero]
  strictMonoOn' _ hx _ hy hxy := mul_lt_mul_of_pos_left (ω.strictMonoOn hx hy hxy) hc
  continuousOn' := continuousOn_const.mul ω.continuousOn
  concaveOn' := ω.concaveOn.smul hc.le

@[simp, grind =]
theorem scale_apply (c : ℝ) (hc : 0 < c) (ω : MetricTransform) (t : ℝ) :
    ω.scale c hc t = c * ω t := rfl

/-- The identity metric transform $\omega(t) = t$. -/
def id : MetricTransform where
  toFun t := t
  map_zero' := rfl
  strictMonoOn' _ _ _ _ h := h
  continuousOn' := continuousOn_id
  concaveOn' := concaveOn_id (convex_Ici 0)

@[simp, grind =]
theorem id_apply (t : ℝ) : MetricTransform.id t = t := rfl

/-- The power metric transform $\omega_\alpha(t) = t^\alpha$ on $[0, \infty)$ for
$0 < \alpha \le 1$. -/
noncomputable def rpow (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) : MetricTransform where
  toFun t := t ^ α
  map_zero' := Real.zero_rpow hα0.ne'
  strictMonoOn' _ hx _ _ hxy := Real.rpow_lt_rpow hx hxy hα0
  continuousOn' := (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousOn
  concaveOn' := by exact Real.concaveOn_rpow hα0.le hα1

@[simp, grind =]
theorem rpow_apply (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    MetricTransform.rpow α hα0 hα1 t = t ^ α := rfl

/-- For any metric transform $\omega$, the secant slope $t \mapsto \omega(t) / t$ is antitone on
$(0, \infty)$. -/
theorem div_antitoneOn (ω : MetricTransform) : AntitoneOn (fun t ↦ ω t / t) (Set.Ioi 0) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hs0 : (0 : ℝ) < s := hs
    have ht0 : (0 : ℝ) < t := ht
    have hslope := ω.concaveOn.slope_anti_adjacent (mem_Ici.mpr (le_refl 0))
      (mem_Ici.mpr ht0.le) hs0 hlt
    simp only [sub_zero, ω.map_zero] at hslope
    have hmul : (ω t - ω s) * s ≤ ω s * (t - s) := by
      rw [← div_le_div_iff₀ (sub_pos.mpr hlt) hs0]
      exact hslope
    rw [div_le_div_iff₀ ht0 hs0]
    linarith

/-- Every metric transform is subadditive on $[0, \infty)$:
$\omega(x + y) \le \omega(x) + \omega(y)$. -/
theorem map_add_le (ω : MetricTransform) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ω (x + y) ≤ ω x + ω y := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [ω.map_zero]
  rcases eq_or_lt_of_le hy with rfl | hy0
  · simp [ω.map_zero]
  have hxy : 0 < x + y := add_pos hx0 hy0
  have hxle : ω (x + y) / (x + y) ≤ ω x / x := ω.div_antitoneOn hx0 hxy (by linarith)
  have hyle : ω (x + y) / (x + y) ≤ ω y / y := ω.div_antitoneOn hy0 hxy (by linarith)
  have h1 : x * (ω (x + y) / (x + y)) ≤ ω x := by
    calc x * (ω (x + y) / (x + y)) ≤ x * (ω x / x) := mul_le_mul_of_nonneg_left hxle hx
      _ = ω x := by field_simp [hx0.ne']
  have h2 : y * (ω (x + y) / (x + y)) ≤ ω y := by
    calc y * (ω (x + y) / (x + y)) ≤ y * (ω y / y) := mul_le_mul_of_nonneg_left hyle hy
      _ = ω y := by field_simp [hy0.ne']
  calc ω (x + y) = (x + y) * (ω (x + y) / (x + y)) := by field_simp [hxy.ne']
    _ = x * (ω (x + y) / (x + y)) + y * (ω (x + y) / (x + y)) := add_mul _ _ _
    _ ≤ ω x + ω y := add_le_add h1 h2

/-- Difference bound on $[0, \infty)$: $|\omega(x) - \omega(y)| \le \omega(|x - y|)$. -/
theorem abs_sub_le (ω : MetricTransform) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |ω x - ω y| ≤ ω |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (a := x) (b := y), abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_sub_comm (a := ω x) (b := ω y),
      abs_of_nonneg (sub_nonneg.mpr (ω.monotoneOn hx hy hxy))]
    have hsub := ω.map_add_le hx (sub_nonneg.mpr hxy)
    rw [add_sub_cancel] at hsub
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (ω.monotoneOn hy hx hyx))]
    have hsub := ω.map_add_le hy (sub_nonneg.mpr hyx)
    rw [add_sub_cancel] at hsub
    linarith

end MetricTransform

/-! ### 2. Local Metric Transforms and Canonical Concave-Affine Extension -/

/-- A *local metric transform* on $[0, R]$ is a continuous, concave, strictly increasing function
$\omega : [0, R] \to \mathbb{R}$ vanishing at $0$. -/
@[ext]
structure LocalMetricTransform (R : ℝ) where
  /-- Underlying real function on $[0, R]$. -/
  toFun : ℝ → ℝ
  /-- Normalization $\omega(0) = 0$. -/
  map_zero' : toFun 0 = 0
  /-- Strict monotonicity on $[0, R]$. -/
  strictMonoOn' : StrictMonoOn toFun (Set.Icc 0 R)
  /-- Continuity on $[0, R]$. -/
  continuousOn' : ContinuousOn toFun (Set.Icc 0 R)
  /-- Concavity on $[0, R]$. -/
  concaveOn' : ConcaveOn ℝ (Set.Icc 0 R) toFun

namespace LocalMetricTransform

instance instFunLike {R : ℝ} : FunLike (LocalMetricTransform R) ℝ ℝ where
  coe ω := ω.toFun
  coe_injective ω₁ ω₂ h := by
    cases ω₁
    cases ω₂
    simp only [mk.injEq]
    exact h

@[simp, grind =]
theorem map_zero {R : ℝ} (ω : LocalMetricTransform R) : ω 0 = 0 := ω.map_zero'

theorem strictMonoOn {R : ℝ} (ω : LocalMetricTransform R) : StrictMonoOn ω (Set.Icc 0 R) :=
  ω.strictMonoOn'

theorem continuousOn {R : ℝ} (ω : LocalMetricTransform R) : ContinuousOn ω (Set.Icc 0 R) :=
  ω.continuousOn'

theorem concaveOn {R : ℝ} (ω : LocalMetricTransform R) : ConcaveOn ℝ (Set.Icc 0 R) ω :=
  ω.concaveOn'

/-- Canonical concave-affine extension of a local metric transform $\omega$ on $[0, R]$ ($R > 0$)
to a global `MetricTransform`, matching $\omega$ on $[0, R/2]$ and affine with slope
$(\omega(R) - \omega(R/2)) / (R/2)$ on $[R/2, \infty)$. -/
noncomputable def extend {R : ℝ} (ω : LocalMetricTransform R) (hR : 0 < R) : MetricTransform :=
  let c : ℝ := R / 2
  let m : ℝ := (ω R - ω c) / (R - c)
  let f : ℝ → ℝ := fun t ↦ ω (min t c) + m * max 0 (t - c)
  have hc0 : 0 < c := half_pos hR
  have hcR : c < R := half_lt_self hR
  have hm_pos : 0 < m :=
    div_pos (sub_pos.mpr (ω.strictMonoOn ⟨hc0.le, hcR.le⟩ ⟨hR.le, le_rfl⟩ hcR))
      (sub_pos.mpr hcR)
  have hf_le : ∀ t, t ≤ c → f t = ω t := fun t ht ↦ by
    simp [f, min_eq_left ht, max_eq_left (sub_nonpos.mpr ht)]
  have hf_ge : ∀ t, c ≤ t → f t = ω c + m * (t - c) := fun t ht ↦ by
    simp [f, min_eq_right ht, max_eq_right (sub_nonneg.mpr ht)]
  have hslope_ge : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x < y → y ≤ c → m ≤ (ω y - ω x) / (y - x) := by
    intro x y hx hxy hyc
    have hxR : x ≤ R := hxy.le.trans (hyc.trans hcR.le)
    have h1 := ω.concaveOn.slope_anti_adjacent ⟨hx, hxR⟩ ⟨hR.le, le_rfl⟩ hxy
      (lt_of_le_of_lt hyc hcR)
    have h2 : m ≤ (ω R - ω y) / (R - y) := by
      rcases eq_or_lt_of_le hyc with rfl | hy_lt
      · exact le_rfl
      · have hcy : m ≤ (ω c - ω y) / (c - y) := ω.concaveOn.slope_anti_adjacent
          ⟨hx.trans hxy.le, hyc.trans hcR.le⟩ ⟨hR.le, le_rfl⟩ hy_lt hcR
        have hm1 : m * (c - y) ≤ ω c - ω y := (le_div_iff₀ (sub_pos.mpr hy_lt)).mp hcy
        have hm2 : m * (R - c) = ω R - ω c := by
          dsimp only [m]
          field_simp [(sub_pos.mpr hcR).ne']
        rw [le_div_iff₀ (sub_pos.mpr (hy_lt.trans hcR))]
        linarith [show m * (R - y) = m * (c - y) + m * (R - c) by ring]
    exact h2.trans h1
  { toFun := f
    map_zero' := by rw [hf_le 0 hc0.le, ω.map_zero]
    strictMonoOn' := fun x hx y hy hxy ↦ by
      rcases le_total y c with hyc | hcy
      · rw [hf_le x (hxy.le.trans hyc), hf_le y hyc]
        exact ω.strictMonoOn ⟨hx, (hxy.le.trans hyc).trans hcR.le⟩ ⟨hy, hyc.trans hcR.le⟩ hxy
      · rcases le_total c x with hcx | hxc
        · rw [hf_ge x hcx, hf_ge y hcy]
          linarith [mul_lt_mul_of_pos_left hxy hm_pos]
        · rw [hf_le x hxc, hf_ge y hcy]
          have hxc_le : ω x ≤ ω c :=
            ω.strictMonoOn.monotoneOn ⟨hx, hxc.trans hcR.le⟩ ⟨hc0.le, hcR.le⟩ hxc
          have hyc_nonneg : 0 ≤ m * (y - c) := mul_nonneg hm_pos.le (sub_nonneg.mpr hcy)
          rcases eq_or_lt_of_le hxc with rfl | hxc_lt
          · have hcy_lt : c < y := hxy
            linarith [mul_pos hm_pos (sub_pos.mpr hcy_lt)]
          · have hxc_lt' : ω x < ω c :=
              ω.strictMonoOn ⟨hx, hxc.trans hcR.le⟩ ⟨hc0.le, hcR.le⟩ hxc_lt
            linarith
    continuousOn' := by
      have hmin : ContinuousOn (fun t ↦ ω (min t c)) (Set.Ici 0) :=
        ω.continuousOn.comp (continuous_id.min continuous_const).continuousOn
          fun t ht ↦ ⟨le_min (mem_Ici.mp ht) hc0.le, (min_le_right _ _).trans hcR.le⟩
      have hlin : ContinuousOn (fun t ↦ m * max 0 (t - c)) (Set.Ici 0) :=
        (continuous_const.mul
          (continuous_const.max (continuous_id.sub continuous_const))).continuousOn
      exact hmin.add hlin
    concaveOn' := by
      refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {x y z} hx hz hxy hyz ↦ ?_
      have hx0 : 0 ≤ x := mem_Ici.mp hx
      have hy0 : 0 ≤ y := hx0.trans hxy.le
      rcases le_total z c with hzc | hcz
      · rw [hf_le x ((hxy.trans hyz).le.trans hzc), hf_le y (hyz.le.trans hzc), hf_le z hzc]
        exact ω.concaveOn.slope_anti_adjacent ⟨hx0, ((hxy.trans hyz).le.trans hzc).trans hcR.le⟩
          ⟨hx0.trans (hxy.trans hyz).le, hzc.trans hcR.le⟩ hxy hyz
      · rcases le_total c x with hcx | hxc
        · rw [hf_ge x hcx, hf_ge y (hcx.trans hxy.le), hf_ge z (hcx.trans (hxy.trans hyz).le)]
          have h1 : (ω c + m * (z - c) - (ω c + m * (y - c))) / (z - y) = m := by
            rw [show ω c + m * (z - c) - (ω c + m * (y - c)) = m * (z - y) by ring]
            exact mul_div_cancel_right₀ m (sub_ne_zero.mpr hyz.ne')
          have h2 : (ω c + m * (y - c) - (ω c + m * (x - c))) / (y - x) = m := by
            rw [show ω c + m * (y - c) - (ω c + m * (x - c)) = m * (y - x) by ring]
            exact mul_div_cancel_right₀ m (sub_ne_zero.mpr hxy.ne')
          rw [h1, h2]
        · rcases le_total y c with hyc | hcy
          · rw [hf_le x (hxy.le.trans hyc), hf_le y hyc, hf_ge z hcz]
            have hmy : m ≤ (ω y - ω x) / (y - x) := hslope_ge hx0 hxy hyc
            have hcy_slope : (ω c - ω y) / (c - y) ≤ (ω y - ω x) / (y - x) := by
              rcases eq_or_lt_of_le hyc with rfl | hyc_lt
              · simp only [sub_self, zero_div]
                exact div_nonneg (sub_nonneg.mpr (ω.strictMonoOn.monotoneOn
                  ⟨hx0, (hxy.le.trans hcR.le)⟩ ⟨hy0, hcR.le⟩ hxy.le)) (sub_nonneg.mpr hxy.le)
              · exact ω.concaveOn.slope_anti_adjacent ⟨hx0, (hxy.trans hyc_lt).le.trans hcR.le⟩
                  ⟨hc0.le, hcR.le⟩ hxy hyc_lt
            have hnum : ω c + m * (z - c) - ω y ≤ (ω y - ω x) / (y - x) * (z - y) := by
              have hcy_le : ω c - ω y ≤ (ω y - ω x) / (y - x) * (c - y) := by
                rcases eq_or_lt_of_le hyc with rfl | hyc_lt
                · simp
                · exact (div_le_iff₀ (sub_pos.mpr hyc_lt)).mp hcy_slope
              have hmz_le : m * (z - c) ≤ (ω y - ω x) / (y - x) * (z - c) :=
                mul_le_mul_of_nonneg_right hmy (sub_nonneg.mpr hcz)
              linarith [show (ω y - ω x) / (y - x) * (z - y) =
                (ω y - ω x) / (y - x) * (c - y) + (ω y - ω x) / (y - x) * (z - c) by ring]
            exact (div_le_iff₀ (sub_pos.mpr hyz)).mpr hnum
          · rcases eq_or_lt_of_le hxc with rfl | hxc_lt
            · rw [hf_ge c le_rfl, hf_ge y hcy, hf_ge z (hcy.trans hyz.le)]
              have h1 : (ω c + m * (z - c) - (ω c + m * (y - c))) / (z - y) = m := by
                rw [show ω c + m * (z - c) - (ω c + m * (y - c)) = m * (z - y) by ring]
                exact mul_div_cancel_right₀ m (sub_ne_zero.mpr hyz.ne')
              have h2 : (ω c + m * (y - c) - (ω c + m * (c - c))) / (y - c) = m := by
                rw [show ω c + m * (y - c) - (ω c + m * (c - c)) = m * (y - c) by ring]
                exact mul_div_cancel_right₀ m (sub_ne_zero.mpr hxy.ne')
              rw [h1, h2]
            · rw [hf_le x hxc, hf_ge y hcy, hf_ge z (hcy.trans hyz.le)]
              have h1 : (ω c + m * (z - c) - (ω c + m * (y - c))) / (z - y) = m := by
                rw [show ω c + m * (z - c) - (ω c + m * (y - c)) = m * (z - y) by ring]
                exact mul_div_cancel_right₀ m (sub_ne_zero.mpr hyz.ne')
              rw [h1, le_div_iff₀ (sub_pos.mpr hxy)]
              have h2 := (le_div_iff₀ (sub_pos.mpr hxc_lt)).mp (hslope_ge hx0 hxc_lt le_rfl)
              linarith [show m * (y - x) = m * (c - x) + m * (y - c) by ring] }

theorem extend_eq_of_le {R : ℝ} (ω : LocalMetricTransform R) (hR : 0 < R) {t : ℝ}
    (ht : t ≤ R / 2) : ω.extend hR t = ω t := by
  change ω (min t (R / 2)) + ((ω R - ω (R / 2)) / (R - R / 2)) * max 0 (t - R / 2) = ω t
  rw [min_eq_left ht, max_eq_left (sub_nonpos.mpr ht), mul_zero, add_zero]

end LocalMetricTransform

/-! ### 3. Metric Transform Spaces and $\omega$-Lipschitz Functions -/

/-- Type synonym equipping a metric or pseudometric space $X$ with the transformed metric
$\rho_\omega(x, y) = \omega(\rho(x, y))$. -/
@[ext]
structure MetricTransformSpace (ω : MetricTransform) (X : Type*) where
  /-- Unwrap a point of `MetricTransformSpace ω X` to the underlying point of $X$. -/
  ofTransform : X

/-- Wrap a point $x \in X$ into `MetricTransformSpace ω X`. -/
def toTransform (ω : MetricTransform) {X : Type*} (x : X) : MetricTransformSpace ω X := ⟨x⟩

lemma toTransform_def (ω : MetricTransform) {X : Type*} (x : X) :
    toTransform ω x = ⟨x⟩ := rfl

@[simp, grind =]
lemma ofTransform_toTransform (ω : MetricTransform) {X : Type*} (x : X) :
    (toTransform ω x).ofTransform = x := rfl

@[simp, grind =]
lemma toTransform_ofTransform {ω : MetricTransform} {X : Type*}
    (x : MetricTransformSpace ω X) : toTransform ω x.ofTransform = x := rfl

/-- Canonical bijection `MetricTransformSpace ω X ≃ X`. -/
def transformEquiv (ω : MetricTransform) (X : Type*) : MetricTransformSpace ω X ≃ X :=
  ⟨MetricTransformSpace.ofTransform, toTransform ω, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
lemma transformEquiv_apply (ω : MetricTransform) {X : Type*} (x : MetricTransformSpace ω X) :
    transformEquiv ω X x = x.ofTransform := rfl

@[simp]
lemma transformEquiv_symm_apply (ω : MetricTransform) {X : Type*} (x : X) :
    (transformEquiv ω X).symm x = toTransform ω x := rfl

/-- `Nonempty` instance inherited by `MetricTransformSpace ω X`. -/
instance instNonemptyMetricTransformSpace {ω : MetricTransform} {X : Type*} [Nonempty X] :
    Nonempty (MetricTransformSpace ω X) :=
  ⟨toTransform ω (Classical.arbitrary X)⟩

/-- Construct `PseudoMetricSpace (MetricTransformSpace ω X)` with distance
$\omega(\mathrm{dist}(x, y))$. -/
@[instance_reducible]
noncomputable def metricTransformSpacePseudoMetricSpace (ω : MetricTransform) {X : Type*}
    [PseudoMetricSpace X] : PseudoMetricSpace (MetricTransformSpace ω X) where
  dist x y := ω (dist x.ofTransform y.ofTransform)
  dist_self x := by simp [dist_self, ω.map_zero]
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z :=
    (ω.monotoneOn dist_nonneg (add_nonneg dist_nonneg dist_nonneg)
      (dist_triangle x.ofTransform y.ofTransform z.ofTransform)).trans
      (ω.map_add_le dist_nonneg dist_nonneg)

/-- Canonical `PseudoMetricSpace` instance on `MetricTransformSpace ω X`. -/
noncomputable instance instPseudoMetricSpaceMetricTransformSpace {ω : MetricTransform}
    {X : Type*} [PseudoMetricSpace X] : PseudoMetricSpace (MetricTransformSpace ω X) :=
  metricTransformSpacePseudoMetricSpace ω

/-- Canonical `MetricSpace` instance on `MetricTransformSpace ω X` when $X$ is a metric space. -/
noncomputable instance instMetricSpaceMetricTransformSpace {ω : MetricTransform} {X : Type*}
    [MetricSpace X] : MetricSpace (MetricTransformSpace ω X) :=
  { instPseudoMetricSpaceMetricTransformSpace (ω := ω) (X := X) with
    eq_of_dist_eq_zero := fun h ↦ by
      have h0 : dist _ _ = (0 : ℝ) := (ω.map_eq_zero_iff dist_nonneg).mp h
      exact MetricTransformSpace.ext (dist_eq_zero.mp h0) }

section MetricTransformSpaceAPI

variable {ω : MetricTransform} {X : Type*} [PseudoMetricSpace X]

@[simp, grind =]
theorem dist_metricTransformSpace (x y : MetricTransformSpace ω X) :
    dist x y = ω (dist x.ofTransform y.ofTransform) := rfl

/-- Canonical homeomorphism `MetricTransformSpace ω X ≃ₜ X` showing that $\omega \circ \rho$
generates the same topology as $\rho$. -/
noncomputable def transformHomeomorph : MetricTransformSpace ω X ≃ₜ X where
  toEquiv := transformEquiv ω X
  continuous_toFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    refine ⟨ω ε, ω.pos hε, fun y hy ↦ ?_⟩
    rw [dist_metricTransformSpace] at hy
    by_contra! hle
    exact (ω.monotoneOn hε.le dist_nonneg hle).not_gt hy
  continuous_invFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hc : ContinuousWithinAt ω (Set.Ici 0) 0 := ω.continuousOn 0 (le_refl 0)
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hball⟩ := hc ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hmem : dist y x ∈ Set.Ici (0 : ℝ) := dist_nonneg
    have hlt := hball hmem (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hy)
    simpa [Real.dist_eq, ω.map_zero, abs_of_nonneg (ω.nonneg dist_nonneg)] using hlt

@[simp]
lemma transformHomeomorph_apply (x : MetricTransformSpace ω X) :
    transformHomeomorph (ω := ω) x = x.ofTransform := rfl

@[simp]
lemma transformHomeomorph_symm_apply (x : X) :
    (transformHomeomorph (ω := ω) (X := X)).symm x = toTransform ω x := rfl

/-- `CompactSpace` instance inherited by `MetricTransformSpace ω X`. -/
instance instCompactSpaceMetricTransformSpace [CompactSpace X] :
    CompactSpace (MetricTransformSpace ω X) :=
  (transformHomeomorph (ω := ω) (X := X)).symm.compactSpace

/-- Borel `MeasurableSpace` instance on `MetricTransformSpace ω X`. -/
noncomputable instance instMeasurableSpaceMetricTransformSpace :
    MeasurableSpace (MetricTransformSpace ω X) := borel _

/-- `BorelSpace` instance on `MetricTransformSpace ω X`. -/
instance instBorelSpaceMetricTransformSpace :
    BorelSpace (MetricTransformSpace ω X) := ⟨rfl⟩

/-- A function $f : X \to \mathbb{R}$ belongs to $\mathrm{Lip}_\omega(X)$ if it is Lipschitz with
respect to the transformed metric $\rho_\omega = \omega \circ \rho$. -/
def IsTransformLipschitz (ω : MetricTransform) (f : X → ℝ) : Prop :=
  Metric.IsLipschitz (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X))

lemma isTransformLipschitz_def (ω : MetricTransform) (f : X → ℝ) :
    IsTransformLipschitz ω f =
      Metric.IsLipschitz (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X)) :=
  rfl

@[simp, grind =]
lemma isTransformLipschitz_iff {ω : MetricTransform} {f : X → ℝ} :
    IsTransformLipschitz ω f ↔
      Metric.IsLipschitz (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X)) :=
  Iff.rfl

/-- Real-constant characterization of `IsTransformLipschitz`: there exists $L \ge 0$ such that
$|f(x) - f(y)| \le L\,\omega(\mathrm{dist}(x, y))$ for all $x, y \in X$. -/
theorem isTransformLipschitz_iff_exists_real {ω : MetricTransform} {f : X → ℝ} :
    IsTransformLipschitz ω f ↔
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : X, |f x - f y| ≤ L * ω (dist x y) := by
  rw [isTransformLipschitz_iff, Metric.isLipschitz_iff_exists_real]
  refine ⟨fun ⟨L, hL, h⟩ ↦ ⟨L, hL, fun x y ↦ ?_⟩, fun ⟨L, hL, h⟩ ↦ ⟨L, hL, fun x y ↦ ?_⟩⟩
  · simpa [Real.dist_eq] using h (toTransform ω x) (toTransform ω y)
  · simpa [Real.dist_eq] using h x.ofTransform y.ofTransform

/-- Every $\omega$-Lipschitz function $f : X \to \mathbb{R}$ is continuous. -/
theorem IsTransformLipschitz.continuous {ω : MetricTransform} {f : X → ℝ}
    (hf : IsTransformLipschitz ω f) : Continuous f := by
  have hcomp :
      Continuous (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X)) :=
    Metric.IsLipschitz.continuous hf
  exact hcomp.comp (transformHomeomorph (ω := ω) (X := X)).symm.continuous

theorem isTransformLipschitz_const (ω : MetricTransform) (c : ℝ) :
    IsTransformLipschitz ω (fun _ : X ↦ c) :=
  Metric.isLipschitz_const c

theorem IsTransformLipschitz.neg {ω : MetricTransform} {f : X → ℝ}
    (hf : IsTransformLipschitz ω f) : IsTransformLipschitz ω (fun x ↦ -f x) :=
  Metric.IsLipschitz.neg hf

theorem IsTransformLipschitz.add {ω : MetricTransform} {f g : X → ℝ}
    (hf : IsTransformLipschitz ω f) (hg : IsTransformLipschitz ω g) :
    IsTransformLipschitz ω (fun x ↦ f x + g x) :=
  Metric.IsLipschitz.add hf hg

theorem IsTransformLipschitz.sub {ω : MetricTransform} {f g : X → ℝ}
    (hf : IsTransformLipschitz ω f) (hg : IsTransformLipschitz ω g) :
    IsTransformLipschitz ω (fun x ↦ f x - g x) :=
  Metric.IsLipschitz.sub hf hg

theorem IsTransformLipschitz.smul {ω : MetricTransform} {f : X → ℝ} (c : ℝ)
    (hf : IsTransformLipschitz ω f) : IsTransformLipschitz ω (fun x ↦ c * f x) :=
  Metric.IsLipschitz.smul c hf

/-- The $\omega$-Lipschitz seminorm $|f|_\omega$ of $f : X \to \mathbb{R}$, defined via
`Metric.lipschitzSeminorm` on `MetricTransformSpace ω X`. -/
noncomputable def transformLipschitzSeminorm (ω : MetricTransform) (f : X → ℝ) : ℝ :=
  Metric.lipschitzSeminorm
    (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X))

lemma transformLipschitzSeminorm_def (ω : MetricTransform) (f : X → ℝ) :
    transformLipschitzSeminorm ω f =
      Metric.lipschitzSeminorm
        (f ∘ (MetricTransformSpace.ofTransform : MetricTransformSpace ω X → X)) := rfl

theorem transformLipschitzSeminorm_nonneg (ω : MetricTransform) (f : X → ℝ) :
    0 ≤ transformLipschitzSeminorm ω f :=
  Metric.lipschitzSeminorm_nonneg _

theorem transformLipschitzSeminorm_le_of_forall {ω : MetricTransform} {f : X → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y : X, |f x - f y| ≤ L * ω (dist x y)) :
    transformLipschitzSeminorm ω f ≤ L :=
  Metric.lipschitzSeminorm_le_of_forall hL fun x y ↦ by
    simpa [Real.dist_eq] using hf x.ofTransform y.ofTransform

theorem IsTransformLipschitz.abs_sub_le {ω : MetricTransform} {f : X → ℝ}
    (hf : IsTransformLipschitz ω f) (x y : X) :
    |f x - f y| ≤ transformLipschitzSeminorm ω f * ω (dist x y) := by
  rw [transformLipschitzSeminorm_def]
  simpa [Real.dist_eq] using
    Metric.dist_le_lipschitzSeminorm_mul_dist hf (toTransform ω x) (toTransform ω y)

theorem transformLipschitzSeminorm_add_le {ω : MetricTransform} {f g : X → ℝ}
    (hf : IsTransformLipschitz ω f) (hg : IsTransformLipschitz ω g) :
    transformLipschitzSeminorm ω (fun x ↦ f x + g x) ≤
      transformLipschitzSeminorm ω f + transformLipschitzSeminorm ω g :=
  Metric.lipschitzSeminorm_add_le hf hg

theorem transformLipschitzSeminorm_sub_le {ω : MetricTransform} {f g : X → ℝ}
    (hf : IsTransformLipschitz ω f) (hg : IsTransformLipschitz ω g) :
    transformLipschitzSeminorm ω (fun x ↦ f x - g x) ≤
      transformLipschitzSeminorm ω f + transformLipschitzSeminorm ω g :=
  Metric.lipschitzSeminorm_sub_le hf hg

theorem transformLipschitzSeminorm_smul {ω : MetricTransform} (c : ℝ) (f : X → ℝ) :
    transformLipschitzSeminorm ω (fun x ↦ c * f x) = |c| * transformLipschitzSeminorm ω f :=
  Metric.lipschitzSeminorm_smul c _

theorem transformLipschitzSeminorm_neg {ω : MetricTransform} (f : X → ℝ) :
    transformLipschitzSeminorm ω (fun x ↦ -f x) = transformLipschitzSeminorm ω f :=
  Metric.lipschitzSeminorm_neg _

/-- On a compact space, $\mathrm{Lip}_\omega(X)$ depends only on the germ of $\omega$ at $0$. -/
theorem isTransformLipschitz_congr_nhds_zero [CompactSpace X] {ω₁ ω₂ : MetricTransform}
    {ε : ℝ} (hε : 0 < ε) (hcongr : ∀ t, 0 ≤ t → t ≤ ε → ω₁ t = ω₂ t) {f : X → ℝ} :
    IsTransformLipschitz ω₁ f ↔ IsTransformLipschitz ω₂ f := by
  suffices h : ∀ (α β : MetricTransform), (∀ t, 0 ≤ t → t ≤ ε → α t = β t) →
      IsTransformLipschitz α f → IsTransformLipschitz β f from
    ⟨h ω₁ ω₂ hcongr, h ω₂ ω₁ fun t ht hte ↦ (hcongr t ht hte).symm⟩
  intro α β hab hfa
  rcases isEmpty_or_nonempty X with hE | _
  · rw [isTransformLipschitz_iff_exists_real]
    exact ⟨0, le_rfl, fun x ↦ IsEmpty.elim hE x⟩
  have hf_cont : Continuous f := hfa.continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨L, hL, hLf⟩ := isTransformLipschitz_iff_exists_real.mp hfa
  have hβ_pos : 0 < β ε := β.pos hε
  rw [isTransformLipschitz_iff_exists_real]
  refine ⟨max L (2 * B / β ε), le_max_of_le_left hL, fun x y ↦ ?_⟩
  rcases le_or_gt (dist x y) ε with hle | hgt
  · rw [← hab (dist x y) dist_nonneg hle]
    exact (hLf x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (α.nonneg dist_nonneg))
  · have hbound : |f x - f y| ≤ 2 * B := by
      have hx : |f x| ≤ B := by simpa [Real.norm_eq_abs] using hB x (mem_univ x)
      have hy : |f y| ≤ B := by simpa [Real.norm_eq_abs] using hB y (mem_univ y)
      calc |f x - f y| ≤ |f x| + |f y| := abs_sub (f x) (f y)
        _ ≤ B + B := add_le_add hx hy
        _ = 2 * B := by ring
    have hB_nonneg : 0 ≤ B :=
      (abs_nonneg (f x)).trans (by simpa [Real.norm_eq_abs] using hB x (mem_univ x))
    have hdiv : 2 * B ≤ (2 * B / β ε) * β (dist x y) := by
      calc 2 * B = (2 * B / β ε) * β ε := by field_simp [hβ_pos.ne']
        _ ≤ (2 * B / β ε) * β (dist x y) :=
            mul_le_mul_of_nonneg_left (β.monotoneOn hε.le dist_nonneg hgt.le)
              (div_nonneg (mul_nonneg (by norm_num) hB_nonneg) hβ_pos.le)
    exact hbound.trans (hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (β.nonneg dist_nonneg)))

end MetricTransformSpaceAPI

namespace MetricTransform

/-- Every metric transform $\omega$ is $1$-Lipschitz with respect to its transformed metric on
$[0, \infty)$: $|\omega(x) - \omega(y)| \le \omega(|x - y|)$. -/
theorem lipschitzWith_one (ω : MetricTransform) :
    LipschitzWith 1 (fun x : MetricTransformSpace ω (Set.Ici (0 : ℝ)) ↦ ω x.ofTransform.1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_metricTransformSpace,
    Subtype.dist_eq] using ω.abs_sub_le x.ofTransform.2 y.ofTransform.2

/-- The $\omega$-Lipschitz seminorm of $\omega$ itself on $[0, \infty)$ equals $1$. -/
theorem lipschitzSeminorm_Ici_eq_one (ω : MetricTransform) :
    Metric.lipschitzSeminorm
      (fun x : MetricTransformSpace ω (Set.Ici (0 : ℝ)) ↦ ω x.ofTransform.1) = 1 := by
  refine le_antisymm (Metric.lipschitzSeminorm_le_coe ω.lipschitzWith_one) ?_
  have h01_pos : 0 < dist (toTransform ω (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)))
      (toTransform ω (⟨1, zero_le_one⟩ : Set.Ici (0 : ℝ))) := by
    rw [dist_metricTransformSpace, ofTransform_toTransform, ofTransform_toTransform,
      Subtype.dist_eq, Real.dist_eq]
    simp only [zero_sub, abs_neg, abs_one]
    exact ω.pos zero_lt_one
  refine Metric.le_lipschitzSeminorm_of_mul_dist_le ω.lipschitzWith_one.isLipschitz h01_pos ?_
  rw [dist_metricTransformSpace, ofTransform_toTransform, ofTransform_toTransform, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq]
  simp only [zero_sub, abs_neg, abs_one, ω.map_zero, abs_of_nonneg (ω.nonneg zero_le_one),
    one_mul, le_refl]

/-- Intermediate value equation for a metric transform: for every $r' > 0$, there exists
$r \in (0, r')$ such that $\omega(r) = 2\,\omega(r' - r)$. -/
theorem exists_eq_two_mul_sub (ω : MetricTransform) {r' : ℝ} (hr' : 0 < r') :
    ∃ r ∈ Set.Ioo 0 r', ω r = 2 * ω (r' - r) := by
  let g : ℝ → ℝ := fun t ↦ ω t - 2 * ω (r' - t)
  have hg_cont : ContinuousOn g (Set.Icc 0 r') :=
    (ω.continuousOn.mono (Icc_subset_Ici_self)).sub
      (continuousOn_const.mul (ω.continuousOn.comp (continuousOn_const.sub continuousOn_id)
        fun _ ht ↦ mem_Ici.mpr (sub_nonneg.mpr ht.2)))
  have hg0 : g 0 < 0 := by
    dsimp [g]
    rw [ω.map_zero, sub_zero, zero_sub, neg_lt_zero]
    exact mul_pos two_pos (ω.pos hr')
  have hgr : 0 < g r' := by
    dsimp [g]
    rw [sub_self, ω.map_zero, mul_zero, sub_zero]
    exact ω.pos hr'
  have h0_mem : (0 : ℝ) ∈ g '' Set.Icc 0 r' :=
    intermediate_value_Icc hr'.le hg_cont ⟨hg0.le, hgr.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := h0_mem
  refine ⟨r, ⟨?_, ?_⟩, sub_eq_zero.mp hr_eq⟩
  · refine lt_of_le_of_ne hr_mem.1 ?_
    rintro rfl
    linarith [hg0]
  · refine lt_of_le_of_ne hr_mem.2 ?_
    rintro hrr'
    rw [hrr'] at hr_eq
    linarith [hgr]

/-- Intermediate value threshold for a metric transform: for every $r' > 0$, there exists
$s \in (0, r')$ such that $\omega(r') = 2\,\omega(r' - s)$ and $\omega(r') \le 2\,\omega(r' - t)$
for all $t \in [0, s]$. -/
theorem exists_eq_two_mul_sub_of_le (ω : MetricTransform) {r' : ℝ} (hr' : 0 < r') :
    ∃ s ∈ Set.Ioo 0 r', ω r' = 2 * ω (r' - s) ∧ ∀ t ∈ Set.Icc 0 s, ω r' ≤ 2 * ω (r' - t) := by
  let h : ℝ → ℝ := fun t ↦ ω (r' - t)
  have hh_cont : ContinuousOn h (Set.Icc 0 r') :=
    ω.continuousOn.comp (continuousOn_const.sub continuousOn_id)
      fun _ ht ↦ mem_Ici.mpr (sub_nonneg.mpr ht.2)
  have hh0 : h 0 = ω r' := by simp [h]
  have hhr : h r' = 0 := by simp [h, ω.map_zero]
  have hmid : ω r' / 2 ∈ Set.Icc (h r') (h 0) := by
    rw [hh0, hhr]
    exact ⟨(half_pos (ω.pos hr')).le, half_le_self (ω.nonneg hr'.le)⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hr'.le hh_cont hmid
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs_mem.1 ?_
    rintro rfl
    have hlt : ω r' / 2 < ω r' := half_lt_self (ω.pos hr')
    linarith [hh0, hs_eq]
  have hsr : s < r' := by
    refine lt_of_le_of_ne hs_mem.2 ?_
    intro hsr_eq
    rw [hsr_eq] at hs_eq
    have hpos : 0 < ω r' / 2 := half_pos (ω.pos hr')
    linarith [hhr, hs_eq]
  have heq : ω r' = 2 * ω (r' - s) := by
    change ω (r' - s) = ω r' / 2 at hs_eq
    linarith
  refine ⟨s, ⟨hs0, hsr⟩, heq, fun t ht ↦ ?_⟩
  have hle : ω (r' - s) ≤ ω (r' - t) :=
    ω.monotoneOn (sub_nonneg.mpr hsr.le) (sub_nonneg.mpr (ht.2.trans hsr.le))
      (sub_le_sub_left ht.2 r')
  linarith

end MetricTransform

/-! ### 4. Dini Integrability and the Dini Transform -/

/-- A metric transform $\omega$ satisfies *Dini's criterion* if $s \mapsto \omega(s) / s$ is
Lebesgue integrable on $(0, 1]$. -/
def IsDiniTransform (ω : MetricTransform) : Prop :=
  IntegrableOn (fun s : ℝ ↦ ω s / s) (Set.Ioc 0 1) volume

lemma isDiniTransform_def (ω : MetricTransform) :
    IsDiniTransform ω = IntegrableOn (fun s : ℝ ↦ ω s / s) (Set.Ioc 0 1) volume := rfl

@[simp, grind =]
lemma isDiniTransform_iff {ω : MetricTransform} :
    IsDiniTransform ω ↔ IntegrableOn (fun s : ℝ ↦ ω s / s) (Set.Ioc 0 1) volume := Iff.rfl

private lemma continuousOn_div_id (ω : MetricTransform) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ ω s / s) (Set.Icc a b) := fun s hs ↦ by
  have hs0 : 0 < s := ha.trans_le hs.1
  exact ((ω.continuousOn s (mem_Ici.mpr hs0.le)).mono (s := Set.Icc a b)
    (fun _ h ↦ mem_Ici.mpr (ha.trans_le h.1).le)).div continuousWithinAt_id hs0.ne'

/-- Dini's criterion is independent of the positive upper endpoint $r > 0$. -/
theorem isDiniTransform_iff_integrableOn_Ioc {ω : MetricTransform} {r : ℝ} (hr : 0 < r) :
    IsDiniTransform ω ↔ IntegrableOn (fun s : ℝ ↦ ω s / s) (Set.Ioc 0 r) volume := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases le_total r 1 with hr1 | hr1
    · exact h.mono_set (Ioc_subset_Ioc_right hr1)
    · have hunion : Set.Ioc 0 r = Set.Ioc 0 1 ∪ Set.Ioc 1 r :=
        (Set.Ioc_union_Ioc_eq_Ioc zero_le_one hr1).symm
      rw [hunion]
      exact h.union ((continuousOn_div_id ω zero_lt_one).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  · rcases le_total 1 r with h1r | h1r
    · exact h.mono_set (Ioc_subset_Ioc_right h1r)
    · have hunion : Set.Ioc 0 1 = Set.Ioc 0 r ∪ Set.Ioc r 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hr.le h1r).symm
      rw [isDiniTransform_def, hunion]
      exact h.union ((continuousOn_div_id ω hr).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem IsDiniTransform.intervalIntegrable {ω : MetricTransform} (h : IsDiniTransform ω)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume a b := by
  suffices h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume 0 c from
    (h0 a ha).symm.trans (h0 b hb)
  intro c hc
  rcases eq_or_lt_of_le hc with rfl | hc0
  · exact IntervalIntegrable.refl
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc0.le).mpr
      ((isDiniTransform_iff_integrableOn_Ioc hc0).mp h)

/-- Raw integral function defining the Dini transform $D\omega(t) = \int_0^t (\omega(s)/s)\,ds$. -/
noncomputable def diniTransformFun (ω : MetricTransform) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ω s / s

lemma diniTransformFun_def (ω : MetricTransform) (t : ℝ) :
    diniTransformFun ω t = ∫ s in (0 : ℝ)..t, ω s / s := rfl

/-- When $\omega$ satisfies Dini's criterion, $D\omega$ is itself a `MetricTransform`. -/
noncomputable def diniTransform (ω : MetricTransform) (h : IsDiniTransform ω) :
    MetricTransform where
  toFun := diniTransformFun ω
  map_zero' := intervalIntegral.integral_same
  strictMonoOn' := fun a ha b _ hab ↦ by
    have hdiff : diniTransformFun ω b - diniTransformFun ω a = ∫ s in a..b, ω s / s :=
      intervalIntegral.integral_interval_sub_left
        (h.intervalIntegrable (le_refl 0) (ha.trans hab.le))
        (h.intervalIntegrable (le_refl 0) ha)
    have hpos : 0 < ∫ s in a..b, ω s / s := by
      let c := (a + b) / 2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hc0 : 0 < c := lt_of_le_of_lt (mem_Ici.mp ha) hac
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume a c :=
        h.intervalIntegrable (mem_Ici.mp ha) hc0.le
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume c b :=
        h.intervalIntegrable hc0.le (hc0.le.trans hcb.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : 0 ≤ ∫ s in a..c, ω s / s :=
        intervalIntegral.integral_nonneg hac.le fun s hs ↦
          div_nonneg (ω.nonneg ((mem_Ici.mp ha).trans hs.1)) ((mem_Ici.mp ha).trans hs.1)
      have hm_pos : 0 < ω c / b := div_pos (ω.pos hc0) (hc0.trans hcb)
      have h2_le : (b - c) * (ω c / b) ≤ ∫ s in c..b, ω s / s := by
        calc (b - c) * (ω c / b) = ∫ _ in c..b, (ω c / b) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ s in c..b, ω s / s := intervalIntegral.integral_mono_on hcb.le
              intervalIntegrable_const hint2 fun s hs ↦
              div_le_div₀ (ω.nonneg (hc0.le.trans hs.1))
                (ω.monotoneOn hc0.le (hc0.le.trans hs.1) hs.1) (hc0.trans_le hs.1) hs.2
      have h2_pos : 0 < (b - c) * (ω c / b) := mul_pos (sub_pos.mpr hcb) hm_pos
      linarith
    linarith
  continuousOn' := fun t ht ↦ by
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hT : 0 ≤ t + 1 := by linarith
    have hcont : ContinuousOn (diniTransformFun ω) (Set.Icc 0 (t + 1)) := by
      have hi := h.intervalIntegrable (le_refl 0) hT
      have hc := intervalIntegral.continuousOn_primitive_interval' hi
        (show (0 : ℝ) ∈ Set.uIcc 0 (t + 1) from Set.left_mem_uIcc)
      rw [Set.uIcc_of_le hT] at hc
      exact hc
    have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
      refine Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds (by linarith : t < t + 1))) ?_
      intro s hs
      exact ⟨hs.1, hs.2.le⟩
    exact (hcont t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin hmem
  concaveOn' := by
    refine concaveOn_of_slope_anti_adjacent (convex_Ici 0) fun {x y z} hx _ hxy hyz ↦ ?_
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
    have hz0 : 0 < z := hy0.trans hyz
    have hint_x : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume 0 x :=
      h.intervalIntegrable le_rfl hx0
    have hint_y : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume 0 y :=
      h.intervalIntegrable le_rfl hy0.le
    have hint_z : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume 0 z :=
      h.intervalIntegrable le_rfl hz0.le
    have hint_xy : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume x y :=
      h.intervalIntegrable hx0 hy0.le
    have hint_yz : IntervalIntegrable (fun s : ℝ ↦ ω s / s) volume y z :=
      h.intervalIntegrable hy0.le hz0.le
    have hdyx : diniTransformFun ω y - diniTransformFun ω x = ∫ s in x..y, ω s / s :=
      intervalIntegral.integral_interval_sub_left hint_y hint_x
    have hdzy : diniTransformFun ω z - diniTransformFun ω y = ∫ s in y..z, ω s / s :=
      intervalIntegral.integral_interval_sub_left hint_z hint_y
    have hxy_low : (y - x) * (ω y / y) ≤ diniTransformFun ω y - diniTransformFun ω x := by
      rw [hdyx, ← smul_eq_mul, ← intervalIntegral.integral_const (a := x) (b := y)]
      refine intervalIntegral.integral_mono_ae_restrict hxy.le intervalIntegrable_const hint_xy ?_
      change ∀ᵐ s ∂volume.restrict (Set.Icc x y), ω y / y ≤ ω s / s
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
        simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
      filter_upwards [hne] with s hs_ne hs
      rcases eq_or_lt_of_le (hx0.trans hs.1) with h0 | hs0
      · exact False.elim (hs_ne h0.symm)
      · exact ω.div_antitoneOn hs0 hy0 hs.2
    have hyz_high : diniTransformFun ω z - diniTransformFun ω y ≤ (z - y) * (ω y / y) := by
      rw [hdzy, ← smul_eq_mul, ← intervalIntegral.integral_const (a := y) (b := z)]
      refine intervalIntegral.integral_mono_on hyz.le hint_yz intervalIntegrable_const fun s hs ↦ ?_
      exact ω.div_antitoneOn hy0 (hy0.trans_le hs.1) hs.1
    have hleft : ω y / y ≤ (diniTransformFun ω y - diniTransformFun ω x) / (y - x) :=
      (le_div_iff₀ (sub_pos.mpr hxy)).mpr (by linarith [hxy_low])
    have hright : (diniTransformFun ω z - diniTransformFun ω y) / (z - y) ≤ ω y / y :=
      (div_le_iff₀ (sub_pos.mpr hyz)).mpr (by linarith [hyz_high])
    exact hright.trans hleft

@[simp, grind =]
theorem diniTransform_apply (ω : MetricTransform) (h : IsDiniTransform ω) (t : ℝ) :
    diniTransform ω h t = ∫ s in (0 : ℝ)..t, ω s / s := rfl

/-! ### 5. Order-Interval-Monotone Metrics and Real-Line Lipschitz Restriction Estimates -/

/-- A distance function $d : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is *order-interval
monotone* if whenever $x < c < y$, both $d(x, c) \le d(x, y)$ and $d(c, y) \le d(x, y)$. -/
def IsOrderIntervalMonotone (d : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x c y : ℝ⦄, x < c → c < y → d x c ≤ d x y ∧ d c y ≤ d x y

lemma isOrderIntervalMonotone_def (d : ℝ → ℝ → ℝ) :
    IsOrderIntervalMonotone d =
      (∀ ⦃x c y : ℝ⦄, x < c → c < y → d x c ≤ d x y ∧ d c y ≤ d x y) := rfl

@[simp, grind =]
lemma isOrderIntervalMonotone_iff {d : ℝ → ℝ → ℝ} :
    IsOrderIntervalMonotone d ↔
      ∀ ⦃x c y : ℝ⦄, x < c → c < y → d x c ≤ d x y ∧ d c y ≤ d x y := Iff.rfl

/-- The Euclidean distance on $\mathbb{R}$ is order-interval monotone. -/
theorem isOrderIntervalMonotone_euclidean :
    IsOrderIntervalMonotone (fun x y : ℝ ↦ |x - y|) := fun x c y hxc hcy ↦ by
  dsimp only
  rw [abs_of_neg (sub_neg.mpr hxc), abs_of_neg (sub_neg.mpr hcy),
    abs_of_neg (sub_neg.mpr (hxc.trans hcy))]
  exact ⟨by linarith, by linarith⟩

/-- Distance function $d_\omega(x, y) = \omega(|x - y|)$ induced by a metric transform $\omega$ on
$\mathbb{R}$. -/
def transformRealMetric (ω : MetricTransform) (x y : ℝ) : ℝ := ω |x - y|

lemma transformRealMetric_def (ω : MetricTransform) (x y : ℝ) :
    transformRealMetric ω x y = ω |x - y| := rfl

@[simp, grind =]
lemma transformRealMetric_apply (ω : MetricTransform) (x y : ℝ) :
    transformRealMetric ω x y = ω |x - y| := rfl

lemma transformRealMetric_nonneg (ω : MetricTransform) (x y : ℝ) :
    0 ≤ transformRealMetric ω x y :=
  ω.nonneg (abs_nonneg _)

lemma transformRealMetric_comm (ω : MetricTransform) (x y : ℝ) :
    transformRealMetric ω x y = transformRealMetric ω y x := by
  simp only [transformRealMetric_apply, abs_sub_comm]

theorem transformRealMetric_eq_dist (ω : MetricTransform) (x y : ℝ) :
    transformRealMetric ω x y = dist (toTransform ω x) (toTransform ω y) := rfl

/-- Every transformed metric $d_\omega(x, y) = \omega(|x - y|)$ on $\mathbb{R}$ is order-interval
monotone. -/
theorem isOrderIntervalMonotone_transformRealMetric (ω : MetricTransform) :
    IsOrderIntervalMonotone (transformRealMetric ω) := fun x c y hxc hcy ↦ by
  have hle := isOrderIntervalMonotone_euclidean hxc hcy
  exact ⟨ω.monotoneOn (abs_nonneg _) (abs_nonneg _) hle.1,
    ω.monotoneOn (abs_nonneg _) (abs_nonneg _) hle.2⟩

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is *Lipschitz on $s$ with respect to $d$* if there
exists $K \ge 0$ such that $|f(x) - f(y)| \le K\,d(x, y)$ for all $x, y \in s$. -/
def IsMetricLipschitzOn (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y

lemma isMetricLipschitzOn_def (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    IsMetricLipschitzOn d f s =
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y) := rfl

@[simp, grind =]
lemma isMetricLipschitzOn_iff {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} :
    IsMetricLipschitzOn d f s ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y := Iff.rfl

theorem IsMetricLipschitzOn.mono {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsMetricLipschitzOn d f t) (hst : s ⊆ t) : IsMetricLipschitzOn d f s :=
  let ⟨K, hK0, hK⟩ := hf
  ⟨K, hK0, fun x hx y hy ↦ hK x (hst hx) y (hst hy)⟩

/-- Optimal real Lipschitz constant $L_d(f|_s)$ on $s \subseteq \mathbb{R}$ with respect to
$d : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def metricLipschitzSeminormOn (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y}

lemma metricLipschitzSeminormOn_def (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    metricLipschitzSeminormOn d f s =
      sInf {K : ℝ | 0 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y} := rfl

theorem metricLipschitzSeminormOn_nonneg (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    0 ≤ metricLipschitzSeminormOn d f s :=
  Real.sInf_nonneg fun _ hK ↦ hK.1

theorem metricLipschitzSeminormOn_le_of_forall {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * d x y) :
    metricLipschitzSeminormOn d f s ≤ K :=
  csInf_le ⟨0, fun _ hk ↦ hk.1⟩ ⟨hK0, hK⟩

theorem IsMetricLipschitzOn.abs_sub_le {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsMetricLipschitzOn d f s) (hd_nonneg : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ d x y)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ metricLipschitzSeminormOn d f s * d x y := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := hf
  rcases eq_or_lt_of_le (hd_nonneg x hx y hy) with hd0 | hdpos
  · have hle : |f x - f y| ≤ 0 := by
      have hk := hK₀ x hx y hy
      rwa [← hd0, mul_zero] at hk
    have heq : |f x - f y| = 0 := le_antisymm hle (abs_nonneg _)
    rw [heq, ← hd0, mul_zero]
  · rw [← div_le_iff₀ hdpos]
    refine le_csInf ⟨K₀, hK₀0, hK₀⟩ fun K hK ↦ ?_
    exact (div_le_iff₀ hdpos).mpr (hK.2 x hx y hy)

theorem metricLipschitzSeminormOn_mono {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s t : Set ℝ}
    (ht : IsMetricLipschitzOn d f t) (hst : s ⊆ t) :
    metricLipschitzSeminormOn d f s ≤ metricLipschitzSeminormOn d f t := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := ht
  refine le_csInf ⟨K₀, hK₀0, hK₀⟩ fun K hK ↦ ?_
  exact metricLipschitzSeminormOn_le_of_forall hK.1 fun x hx y hy ↦ hK.2 x (hst hx) y (hst hy)

@[simp]
theorem metricLipschitzSeminormOn_neg (d : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (s : Set ℝ) :
    metricLipschitzSeminormOn d (fun x ↦ -f x) s = metricLipschitzSeminormOn d f s := by
  simp only [metricLipschitzSeminormOn_def]
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, neg_sub_neg, abs_sub_comm]

theorem isMetricLipschitzOn_neg_iff {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ} :
    IsMetricLipschitzOn d (fun x ↦ -f x) s ↔ IsMetricLipschitzOn d f s := by
  simp only [isMetricLipschitzOn_iff]
  simp_rw [show ∀ x y : ℝ, |-f x - -f y| = |f x - f y| from
    fun x y ↦ by rw [neg_sub_neg, abs_sub_comm]]

/-- Subadditivity of Lipschitz constants over an interval split under any order-interval-monotone
distance function on $[a, b]$. -/
theorem lip_sum_restrictions_le {d : ℝ → ℝ → ℝ} (hmon : IsOrderIntervalMonotone d)
    {a c b : ℝ} (hd_nonneg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 0 ≤ d x y)
    (hd_symm : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, d x y = d y x)
    {f : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf₁ : IsMetricLipschitzOn d f (Set.Icc a c))
    (hf₂ : IsMetricLipschitzOn d f (Set.Icc c b)) :
    IsMetricLipschitzOn d f (Set.Icc a b) ∧
      metricLipschitzSeminormOn d f (Set.Icc a b) ≤
        metricLipschitzSeminormOn d f (Set.Icc a c) +
          metricLipschitzSeminormOn d f (Set.Icc c b) := by
  let K₁ := metricLipschitzSeminormOn d f (Set.Icc a c)
  let K₂ := metricLipschitzSeminormOn d f (Set.Icc c b)
  have hK₁ : 0 ≤ K₁ := metricLipschitzSeminormOn_nonneg d f (Set.Icc a c)
  have hK₂ : 0 ≤ K₂ := metricLipschitzSeminormOn_nonneg d f (Set.Icc c b)
  have hc_ab : c ∈ Set.Icc a b := ⟨hac, hcb⟩
  have hbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ (K₁ + K₂) * d x y := by
    suffices hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
        |f x - f y| ≤ (K₁ + K₂) * d x y by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · exact hle x hx y hy hxy
      · rw [abs_sub_comm, hd_symm x hx y hy]
        exact hle y hy x hx hyx
    intro x hx y hy hxy
    rcases le_total y c with hyc | hcy
    · have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
          v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩
      have hadd : K₁ * d x y ≤ (K₁ + K₂) * d x y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) (hd_nonneg x hx y hy)
      exact h1.trans hadd
    · rcases le_total c x with hcx | hxc
      · have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
            v (Icc_subset_Icc_left hac hv)) ⟨hcx, hx.2⟩ ⟨hcx.trans hxy, hy.2⟩
        have hadd : K₂ * d x y ≤ (K₁ + K₂) * d x y :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) (hd_nonneg x hx y hy)
        exact h2.trans hadd
      · by_cases hxc_eq : x = c
        · rw [hxc_eq]
          have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
                v (Icc_subset_Icc_left hac hv)) ⟨le_rfl, hcb⟩ ⟨hcy, hy.2⟩
          exact h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁)
            (hd_nonneg c hc_ab y hy))
        · by_cases hcy_eq : c = y
          · rw [← hcy_eq]
            have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
                  v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩
            exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂)
              (hd_nonneg x hx c hc_ab))
          · have hxc_lt : x < c := lt_of_le_of_ne hxc hxc_eq
            have hcy_lt : c < y := lt_of_le_of_ne hcy hcy_eq
            have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
                  v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩
            have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
                  v (Icc_subset_Icc_left hac hv)) ⟨le_rfl, hcb⟩ ⟨hcy, hy.2⟩
            have hmono := hmon hxc_lt hcy_lt
            have htri : |f x - f y| ≤ |f x - f c| + |f c - f y| := abs_sub_le (f x) (f c) (f y)
            have hk1 : K₁ * d x c ≤ K₁ * d x y := mul_le_mul_of_nonneg_left hmono.1 hK₁
            have hk2 : K₂ * d c y ≤ K₂ * d x y := mul_le_mul_of_nonneg_left hmono.2 hK₂
            linarith
  exact ⟨⟨K₁ + K₂, add_nonneg hK₁ hK₂, hbound⟩,
    metricLipschitzSeminormOn_le_of_forall (add_nonneg hK₁ hK₂) hbound⟩

/-- Exact maximum formula for the Lipschitz constant of a unimodal (monotone then antitone)
function under any order-interval-monotone distance function on $[a, b]$. -/
theorem lip_max_restrictions_eq {d : ℝ → ℝ → ℝ} (hmon : IsOrderIntervalMonotone d)
    {a c b : ℝ} (hd_nonneg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 0 ≤ d x y)
    (hd_symm : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, d x y = d y x)
    {f : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hinc : MonotoneOn f (Set.Icc a c)) (hdec : AntitoneOn f (Set.Icc c b))
    (hf₁ : IsMetricLipschitzOn d f (Set.Icc a c))
    (hf₂ : IsMetricLipschitzOn d f (Set.Icc c b)) :
    IsMetricLipschitzOn d f (Set.Icc a b) ∧
      metricLipschitzSeminormOn d f (Set.Icc a b) =
        max (metricLipschitzSeminormOn d f (Set.Icc a c))
          (metricLipschitzSeminormOn d f (Set.Icc c b)) := by
  let K₁ := metricLipschitzSeminormOn d f (Set.Icc a c)
  let K₂ := metricLipschitzSeminormOn d f (Set.Icc c b)
  let K := max K₁ K₂
  have hK₁ : 0 ≤ K₁ := metricLipschitzSeminormOn_nonneg d f (Set.Icc a c)
  have hK₂ : 0 ≤ K₂ := metricLipschitzSeminormOn_nonneg d f (Set.Icc c b)
  have hK0 : 0 ≤ K := le_max_of_le_left hK₁
  have hc_ab : c ∈ Set.Icc a b := ⟨hac, hcb⟩
  have hbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * d x y := by
    suffices hle : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → |f x - f y| ≤ K * d x y by
      intro x hx y hy
      rcases le_total x y with hxy | hyx
      · exact hle x hx y hy hxy
      · rw [abs_sub_comm, hd_symm x hx y hy]
        exact hle y hy x hx hyx
    intro x hx y hy hxy
    rcases le_total y c with hyc | hcy
    · have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
          v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxy.trans hyc⟩ ⟨hy.1, hyc⟩
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd_nonneg x hx y hy))
    · rcases le_total c x with hcx | hxc
      · have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
            v (Icc_subset_Icc_left hac hv)) ⟨hcx, hx.2⟩ ⟨hcx.trans hxy, hy.2⟩
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd_nonneg x hx y hy))
      · by_cases hxc_eq : x = c
        · rw [hxc_eq]
          have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
                v (Icc_subset_Icc_left hac hv)) ⟨le_rfl, hcb⟩ ⟨hcy, hy.2⟩
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (hd_nonneg c hc_ab y hy))
        · by_cases hcy_eq : c = y
          · rw [← hcy_eq]
            have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
                  v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (hd_nonneg x hx c hc_ab))
          · have hxc_lt : x < c := lt_of_le_of_ne hxc hxc_eq
            have hcy_lt : c < y := lt_of_le_of_ne hcy hcy_eq
            have h1 := hf₁.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_right hcb hu)
                  v (Icc_subset_Icc_right hcb hv)) ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩
            have h2 := hf₂.abs_sub_le (fun u hu v hv ↦ hd_nonneg u (Icc_subset_Icc_left hac hu)
                  v (Icc_subset_Icc_left hac hv)) ⟨le_rfl, hcb⟩ ⟨hcy, hy.2⟩
            have hmono := hmon hxc_lt hcy_lt
            have hfx_le : f x ≤ f c := hinc ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩ hxc
            have hfy_le : f y ≤ f c := hdec ⟨le_rfl, hcb⟩ ⟨hcy, hy.2⟩ hcy
            have hle1 : f c - f y ≤ K * d x y := by
              calc f c - f y ≤ |f c - f y| := le_abs_self _
                _ ≤ K₂ * d c y := h2
                _ ≤ K * d x y :=
                    mul_le_mul (le_max_right _ _) hmono.2 (hd_nonneg c hc_ab y hy) hK0
            have hle2 : f c - f x ≤ K * d x y := by
              calc f c - f x ≤ |f x - f c| := by rw [abs_sub_comm]; exact le_abs_self _
                _ ≤ K₁ * d x c := h1
                _ ≤ K * d x y :=
                    mul_le_mul (le_max_left _ _) hmono.1 (hd_nonneg x hx c hc_ab) hK0
            exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip : IsMetricLipschitzOn d f (Set.Icc a b) := ⟨K, hK0, hbound⟩
  refine ⟨hlip, le_antisymm (metricLipschitzSeminormOn_le_of_forall hK0 hbound) ?_⟩
  exact max_le (metricLipschitzSeminormOn_mono hlip (Icc_subset_Icc_right hcb))
    (metricLipschitzSeminormOn_mono hlip (Icc_subset_Icc_left hac))

/-- Valley counterpart of `lip_max_restrictions_eq` when $f$ is antitone on $[a, c]$ and monotone
on $[c, b]$. -/
theorem lip_max_restrictions_eq_of_antitone_monotone {d : ℝ → ℝ → ℝ}
    (hmon : IsOrderIntervalMonotone d)
    {a c b : ℝ} (hd_nonneg : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 0 ≤ d x y)
    (hd_symm : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, d x y = d y x)
    {f : ℝ → ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hdec : AntitoneOn f (Set.Icc a c)) (hinc : MonotoneOn f (Set.Icc c b))
    (hf₁ : IsMetricLipschitzOn d f (Set.Icc a c))
    (hf₂ : IsMetricLipschitzOn d f (Set.Icc c b)) :
    IsMetricLipschitzOn d f (Set.Icc a b) ∧
      metricLipschitzSeminormOn d f (Set.Icc a b) =
        max (metricLipschitzSeminormOn d f (Set.Icc a c))
          (metricLipschitzSeminormOn d f (Set.Icc c b)) := by
  have hneg := lip_max_restrictions_eq hmon hd_nonneg hd_symm hac hcb hdec.neg hinc.neg
    (isMetricLipschitzOn_neg_iff.mpr hf₁) (isMetricLipschitzOn_neg_iff.mpr hf₂)
  simpa only [isMetricLipschitzOn_neg_iff, metricLipschitzSeminormOn_neg] using hneg

/-- Exact $d_\omega$-Lipschitz constant of an affine function on a compact interval $[a, b]$
($a < b$). -/
theorem lip_affine_eq (ω : MetricTransform) {f : ℝ → ℝ} {a b m c₀ : ℝ} (hab : a < b)
    (haff : ∀ x ∈ Set.Icc a b, f x = m * x + c₀) :
    IsMetricLipschitzOn (transformRealMetric ω) f (Set.Icc a b) ∧
      metricLipschitzSeminormOn (transformRealMetric ω) f (Set.Icc a b) =
        |f a - f b| / transformRealMetric ω a b := by
  let K := |f a - f b| / transformRealMetric ω a b
  have hd_pos : 0 < transformRealMetric ω a b := ω.pos (abs_pos.mpr (sub_ne_zero.mpr hab.ne))
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hd_pos.le
  have hslope_eq : |m| = |f a - f b| / |a - b| := by
    rw [haff a ⟨le_rfl, hab.le⟩, haff b ⟨hab.le, le_rfl⟩]
    have hsub : m * a + c₀ - (m * b + c₀) = m * (a - b) := by ring
    rw [hsub, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hab.ne))]
  have hbound : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |f x - f y| ≤ K * transformRealMetric ω x y := by
    intro x hx y hy
    rw [haff x hx, haff y hy, show m * x + c₀ - (m * y + c₀) = m * (x - y) by ring, abs_mul,
      hslope_eq]
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with hxy0 | hxy_pos
    · have hxy' : |x - y| = 0 := hxy0.symm
      rw [hxy', mul_zero]
      exact mul_nonneg hK0 (transformRealMetric_nonneg ω x y)
    · have hle_ab : |x - y| ≤ |a - b| := by
        rw [abs_sub_le_iff, abs_of_neg (sub_neg.mpr hab)]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hsec := ω.div_antitoneOn hxy_pos (abs_pos.mpr (sub_ne_zero.mpr hab.ne)) hle_ab
      dsimp only at hsec
      have hfrac : |x - y| / |a - b| ≤
          transformRealMetric ω x y / transformRealMetric ω a b := by
        rw [div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne)) hd_pos]
        rw [div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.ne)) hxy_pos] at hsec
        dsimp [transformRealMetric]
        linarith [show ω |x - y| * |a - b| = |a - b| * ω |x - y| by ring,
          show ω |a - b| * |x - y| = |x - y| * ω |a - b| by ring]
      calc |f a - f b| / |a - b| * |x - y|
          = |f a - f b| * (|x - y| / |a - b|) := by ring
        _ ≤ |f a - f b| * (transformRealMetric ω x y / transformRealMetric ω a b) :=
            mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
        _ = K * transformRealMetric ω x y := by dsimp [K]; ring
  have hlip : IsMetricLipschitzOn (transformRealMetric ω) f (Set.Icc a b) := ⟨K, hK0, hbound⟩
  refine ⟨hlip, le_antisymm (metricLipschitzSeminormOn_le_of_forall hK0 hbound) ?_⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have hattain := hlip.abs_sub_le (fun u _ v _ ↦ transformRealMetric_nonneg ω u v) ha_mem hb_mem
  exact (div_le_iff₀ hd_pos).mpr hattain

end Metric
