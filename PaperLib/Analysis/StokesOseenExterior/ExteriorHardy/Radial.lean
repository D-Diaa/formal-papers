module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial Exterior Hardy Dichotomy and Planar Logarithmic Capacity

This module establishes the dimensional dichotomy for radial exterior Hardy inequalities

1. **Algebraic radial exterior Hardy inequalities ($d \ge 3$)**: sharp constant $(d - 2)^2 / 4$ on
   $[R_1, R_2]$ for $w \in C^1([R_1, R_2]; \mathbb{R})$ with $w(R_1) = 0$ in `derivWithin`, global
   $C^1$, and two-sided vanishing forms.
2. **Critical logarithmic radial exterior Hardy inequalities ($d = 2$)**: sharp factor $1 / 4$ with
   logarithmic weight $r^{-1} (\log(r / R_0))^{-2}$ on $[R_1, R_2]$ for $0 < R_0 < R_1 < R_2$ and
   $w(R_2) = 0$.
3. **Planar logarithmic capacity and failure of uniform unweighted Hardy control**: the radial
   harmonic profile `planarLogCutoff`, its exact Dirichlet integral $(\log(R_2 / R_1))^{-1} \to 0$
   as $R_2 \to +\infty$, and the impossibility of any uniform unweighted $r^{-1}$ Hardy constant
   for two-sided vanishing $C^1$ profiles on $[R_1, R_2]$.

## Main declarations

* `TauCeti.PDE.exterior_hardy_ge_three_derivWithin`, `TauCeti.PDE.exterior_hardy_ge_three`,
  `TauCeti.PDE.exterior_hardy_ge_three_zero_boundary`: algebraic radial exterior Hardy inequalities
  in dimensions $d \ge 3$.
* `TauCeti.PDE.exterior_hardy_log_planar_derivWithin`, `TauCeti.PDE.exterior_hardy_log_planar`,
  `TauCeti.PDE.exterior_hardy_log_planar_zero_boundary`: critical logarithmic exterior Hardy
  inequalities in dimension $d = 2$.
* `TauCeti.PDE.planarLogCutoff`, `TauCeti.PDE.planarLogCutoff_def`,
  `TauCeti.PDE.planarLogCutoff_left`, `TauCeti.PDE.planarLogCutoff_right`,
  `TauCeti.PDE.integral_deriv_sq_planarLogCutoff`,
  `TauCeti.PDE.tendsto_integral_deriv_sq_planarLogCutoff_atTop`,
  `TauCeti.PDE.not_forall_unweighted_planar_hardy`: planar logarithmic harmonic capacity profile,
  vanishing Dirichlet capacity as $R_2 \to +\infty$, and failure of uniform unweighted planar Hardy
  control.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set
open scoped Topology

/-! ### Dimensional dichotomy for exterior Hardy inequalities and planar capacity -/

/-- **Algebraic radial exterior Hardy inequality on $[R_1, R_2]$ ($d \ge 3$, `derivWithin` form).**
For every integer $d \ge 3$, radii $0 < R_1 < R_2$, and $w \in C^1([R_1, R_2]; \mathbb{R})$
satisfying $w(R_1) = 0$,
$\frac{(d - 2)^2}{4} \int_{R_1}^{R_2} w(r)^2 r^{d - 3}\,dr \le
\int_{R_1}^{R_2} w'(r)^2 r^{d - 1}\,dr + \frac{d - 2}{2} w(R_2)^2 R_2^{d - 2}$. -/
theorem exterior_hardy_ge_three_derivWithin {d : ℕ} (hd : 3 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc R₁ R₂)) (hw₁ : w R₁ = 0) :
    (((d : ℝ) - 2) ^ 2 / 4) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3) ≤
      (∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1)) +
        ((d : ℝ) - 2) / 2 * (w R₂ ^ 2 * R₂ ^ (d - 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hw_cont : ContinuousOn w (Icc R₁ R₂) := hw.continuousOn
  have hdw_cont : ContinuousOn (derivWithin w (Icc R₁ R₂)) (Icc R₁ R₂) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hR₁₂) le_rfl
  let F : ℝ → ℝ := fun r ↦ w r ^ 2 * r ^ (d - 2)
  let F' : ℝ → ℝ := fun r ↦
    2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2) +
      ((d : ℝ) - 2) * (w r ^ 2 * r ^ (d - 3))
  have hF_cont : ContinuousOn F (Icc R₁ R₂) := (hw_cont.pow 2).mul (continuousOn_id.pow _)
  have hF_deriv : ∀ r ∈ Ioo R₁ R₂, HasDerivAt F (F' r) r := by
    intro r hr
    have hr_icc : r ∈ Icc R₁ R₂ := Ioo_subset_Icc_self hr
    have hwd : HasDerivAt w (derivWithin w (Icc R₁ R₂) r) r :=
      (hw.differentiableOn one_ne_zero r hr_icc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    have hsub : d - 2 - 1 = d - 3 := by omega
    have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hd_prod := (hwd.fun_mul hwd).fun_mul (hasDerivAt_pow (d - 2) r)
    convert hd_prod using 1
    · funext s
      simp only [F, sq]
    · simp only [F', hsub, hcast]
      ring
  have hint1 : ContinuousOn (fun r ↦ 2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2))
      (Icc R₁ R₂) :=
    ((continuousOn_const.mul hw_cont).mul hdw_cont).mul (continuousOn_id.pow _)
  have hint2 : ContinuousOn (fun r ↦ w r ^ 2 * r ^ (d - 3)) (Icc R₁ R₂) :=
    (hw_cont.pow 2).mul (continuousOn_id.pow _)
  have hint_dw : ContinuousOn (fun r ↦ derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1))
      (Icc R₁ R₂) :=
    (hdw_cont.pow 2).mul (continuousOn_id.pow _)
  have hF'_cont : ContinuousOn F' (Icc R₁ R₂) := hint1.add (continuousOn_const.mul hint2)
  have hftc : ∫ r in R₁..R₂, F' r = F R₂ - F R₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂.le hF_cont hF_deriv
      (hF'_cont.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)
  have hF₁ : F R₁ = 0 := by simp [F, hw₁]
  have hi1 := hint1.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hi2 := hint2.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hidw := hint_dw.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hsplit : ∫ r in R₁..R₂, F' r =
      (∫ r in R₁..R₂, 2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) +
        ((d : ℝ) - 2) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3) := by
    rw [show F' = fun r ↦ (2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) +
      ((d : ℝ) - 2) * (w r ^ 2 * r ^ (d - 3)) from rfl,
      intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul]
  have hyoung : ∫ r in R₁..R₂, -(2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) ≤
      ∫ r in R₁..R₂, (((d : ℝ) - 2) / 2 * (w r ^ 2 * r ^ (d - 3)) +
        2 / ((d : ℝ) - 2) * (derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1))) := by
    refine intervalIntegral.integral_mono_on hR₁₂.le hi1.neg
      ((hi2.const_mul _).add (hidw.const_mul _)) fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le hR₁ hr.1
    have hsq : 0 ≤ (((d : ℝ) - 2) * w r * r ^ (d - 3) +
        2 * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) ^ 2 := sq_nonneg _
    have hr_p3 : 0 < r ^ (d - 3) := pow_pos hr_pos _
    have hp1 : r ^ (d - 2) * r ^ (d - 2) = r ^ (d - 3) * r ^ (d - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hexp : (((d : ℝ) - 2) * w r * r ^ (d - 3) +
        2 * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) ^ 2 =
        r ^ (d - 3) * (((d : ℝ) - 2) ^ 2 * (w r ^ 2 * r ^ (d - 3)) +
          4 * ((d : ℝ) - 2) * (w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) +
          4 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1))) := by
      calc (((d : ℝ) - 2) * w r * r ^ (d - 3) + 2 * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) ^ 2
          = ((d : ℝ) - 2) ^ 2 * w r ^ 2 * (r ^ (d - 3) * r ^ (d - 3)) +
              4 * ((d : ℝ) - 2) * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 3) * r ^ (d - 2) +
              4 * derivWithin w (Icc R₁ R₂) r ^ 2 * (r ^ (d - 2) * r ^ (d - 2)) := by ring
        _ = r ^ (d - 3) * (((d : ℝ) - 2) ^ 2 * (w r ^ 2 * r ^ (d - 3)) +
              4 * ((d : ℝ) - 2) * (w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) +
              4 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1))) := by
            rw [hp1]
            ring
    rw [hexp] at hsq
    have hinner : 0 ≤ ((d : ℝ) - 2) ^ 2 * (w r ^ 2 * r ^ (d - 3)) +
        4 * ((d : ℝ) - 2) * (w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) +
        4 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1)) :=
      nonneg_of_mul_nonneg_right hsq hr_p3
    have hdiv : -(2 * w r * derivWithin w (Icc R₁ R₂) r * r ^ (d - 2)) ≤
        (((d : ℝ) - 2) ^ 2 * (w r ^ 2 * r ^ (d - 3)) +
          4 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1))) / (2 * ((d : ℝ) - 2)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine hdiv.trans_eq ?_
    field_simp [hd_pos.ne']
    ring
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hi2.const_mul _) (hidw.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hyoung
  rw [hsplit, hF₁, sub_zero] at hftc
  have hstep : (((d : ℝ) - 2) / 2) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3) ≤
      F R₂ + 2 / ((d : ℝ) - 2) *
        ∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ ((d : ℝ) - 2) / 2 by positivity)
  calc (((d : ℝ) - 2) ^ 2 / 4) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3)
      = (((d : ℝ) - 2) / 2) *
          ((((d : ℝ) - 2) / 2) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3)) := by ring
    _ ≤ (((d : ℝ) - 2) / 2) * (F R₂ +
          2 / ((d : ℝ) - 2) *
            ∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1)) := hmul
    _ = (∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1)) +
          ((d : ℝ) - 2) / 2 * (w R₂ ^ 2 * R₂ ^ (d - 2)) := by
        simp only [F]
        field_simp [hd_pos.ne']
        ring

/-- **Algebraic radial exterior Hardy inequality ($d \ge 3$, global $C^1$ specialization).** -/
theorem exterior_hardy_ge_three {d : ℕ} (hd : 3 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hw₁ : w R₁ = 0) :
    (((d : ℝ) - 2) ^ 2 / 4) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3) ≤
      (∫ r in R₁..R₂, deriv w r ^ 2 * r ^ (d - 1)) +
        ((d : ℝ) - 2) / 2 * (w R₂ ^ 2 * R₂ ^ (d - 2)) := by
  have hmain := exterior_hardy_ge_three_derivWithin hd hR₁ hR₁₂ hw.contDiffOn hw₁
  have heq : (∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1)) =
      ∫ r in R₁..R₂, deriv w r ^ 2 * r ^ (d - 1) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂.le] at hr
    rw [(hw.differentiable one_ne_zero r).derivWithin (uniqueDiffOn_Icc hR₁₂ r hr)]
  rwa [heq] at hmain

/-- **Two-sided vanishing algebraic exterior Hardy inequality ($d \ge 3$).** If
$w \in C^1([R_1, R_2]; \mathbb{R})$ satisfies $w(R_1) = w(R_2) = 0$, then
$\int_{R_1}^{R_2} \frac{w(r)^2}{r^2} r^{d - 1}\,dr \le (\frac{2}{d - 2})^2
\int_{R_1}^{R_2} w'(r)^2 r^{d - 1}\,dr$. -/
theorem exterior_hardy_ge_three_zero_boundary {d : ℕ} (hd : 3 ≤ d) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc R₁ R₂)) (hw₁ : w R₁ = 0) (hw₂ : w R₂ = 0) :
    ∫ r in R₁..R₂, w r ^ 2 / r ^ 2 * r ^ (d - 1) ≤
      (2 / ((d : ℝ) - 2)) ^ 2 *
        ∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hmain := exterior_hardy_ge_three_derivWithin hd hR₁ hR₁₂ hw hw₁
  simp only [hw₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, add_zero] at hmain
  have hcongr : ∫ r in R₁..R₂, w r ^ 2 / r ^ 2 * r ^ (d - 1) =
      ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂.le] at hr
    have hr_pos : 0 < r := hR₁.trans_le hr.1
    have hp : r ^ (d - 1) = r ^ (d - 3) * r ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp]
    field_simp [hr_pos.ne']
  rw [hcongr]
  have hmul := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (2 / ((d : ℝ) - 2)) ^ 2 by positivity)
  calc ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3)
      = (2 / ((d : ℝ) - 2)) ^ 2 *
          ((((d : ℝ) - 2) ^ 2 / 4) * ∫ r in R₁..R₂, w r ^ 2 * r ^ (d - 3)) := by
        field_simp [hd_pos.ne']
        ring
    _ ≤ (2 / ((d : ℝ) - 2)) ^ 2 *
          ∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r ^ (d - 1) := hmul

private lemma hasDerivAt_log_div_const {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / a)) r⁻¹ r := by
  convert ((hasDerivAt_id' r).div_const a).log (div_pos hr ha).ne' using 1
  field_simp [ha.ne', hr.ne']

/-- **Critical logarithmic exterior Hardy inequality on $[R_1, R_2]$ ($d = 2$, `derivWithin`
form).** For $0 < R_0 < R_1 < R_2$ and $w \in C^1([R_1, R_2]; \mathbb{R})$ with $w(R_2) = 0$,
$\frac{1}{4} \int_{R_1}^{R_2} \frac{w(r)^2}{r (\log(r / R_0))^2}\,dr \le
\int_{R_1}^{R_2} w'(r)^2 r\,dr + \frac{w(R_1)^2}{2 \log(R_1 / R_0)}$. -/
theorem exterior_hardy_log_planar_derivWithin {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc R₁ R₂)) (hw₂ : w R₂ = 0) :
    (1 / 4 : ℝ) * ∫ r in R₁..R₂, w r ^ 2 / (r * Real.log (r / R₀) ^ 2) ≤
      (∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r) +
        w R₁ ^ 2 / (2 * Real.log (R₁ / R₀)) := by
  have hw_cont : ContinuousOn w (Icc R₁ R₂) := hw.continuousOn
  have hdw_cont : ContinuousOn (derivWithin w (Icc R₁ R₂)) (Icc R₁ R₂) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Icc hR₁₂) le_rfl
  have hR₁_pos : 0 < R₁ := hR₀.trans hR₀₁
  have hlog_pos : ∀ r ∈ Icc R₁ R₂, 0 < Real.log (r / R₀) := fun r hr ↦
    Real.log_pos ((one_lt_div hR₀).mpr (hR₀₁.trans_le hr.1))
  have hr_pos : ∀ r ∈ Icc R₁ R₂, 0 < r := fun r hr ↦ hR₁_pos.trans_le hr.1
  have hlog_cont : ContinuousOn (fun r ↦ Real.log (r / R₀)) (Icc R₁ R₂) :=
    (continuousOn_id.div_const R₀).log fun r hr ↦ (div_pos (hr_pos r hr) hR₀).ne'
  let G : ℝ → ℝ := fun r ↦ -(w r ^ 2 / Real.log (r / R₀))
  let G' : ℝ → ℝ := fun r ↦
    -(2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)) +
      w r ^ 2 / (r * Real.log (r / R₀) ^ 2)
  have hG_cont : ContinuousOn G (Icc R₁ R₂) :=
    ((hw_cont.pow 2).div hlog_cont fun r hr ↦ (hlog_pos r hr).ne').neg
  have hG_deriv : ∀ r ∈ Ioo R₁ R₂, HasDerivAt G (G' r) r := by
    intro r hr
    have hr_icc : r ∈ Icc R₁ R₂ := Ioo_subset_Icc_self hr
    have hrp : 0 < r := hr_pos r hr_icc
    have hlp : 0 < Real.log (r / R₀) := hlog_pos r hr_icc
    have hwd : HasDerivAt w (derivWithin w (Icc R₁ R₂) r) r :=
      (hw.differentiableOn one_ne_zero r hr_icc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    have hd_log : HasDerivAt (fun s ↦ Real.log (s / R₀)) r⁻¹ r :=
      hasDerivAt_log_div_const hR₀ hrp
    have hd_quot := ((hwd.fun_mul hwd).div hd_log hlp.ne').neg
    convert hd_quot using 1
    · funext s
      simp only [G, sq, Pi.neg_apply, Pi.div_apply]
    · simp only [G']
      field_simp [hlp.ne', hrp.ne']
      ring
  have hc1 : ContinuousOn (fun r ↦ -(2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)))
      (Icc R₁ R₂) :=
    (((continuousOn_const.mul hw_cont).mul hdw_cont).div hlog_cont
      fun r hr ↦ (hlog_pos r hr).ne').neg
  have hc2 : ContinuousOn (fun r ↦ w r ^ 2 / (r * Real.log (r / R₀) ^ 2)) (Icc R₁ R₂) :=
    (hw_cont.pow 2).div (continuousOn_id.mul (hlog_cont.pow 2))
      fun r hr ↦ mul_ne_zero (hr_pos r hr).ne' (pow_ne_zero 2 (hlog_pos r hr).ne')
  have hcdw : ContinuousOn (fun r ↦ derivWithin w (Icc R₁ R₂) r ^ 2 * r) (Icc R₁ R₂) :=
    (hdw_cont.pow 2).mul continuousOn_id
  have hG'_cont : ContinuousOn G' (Icc R₁ R₂) := hc1.add hc2
  have hftc : ∫ r in R₁..R₂, G' r = G R₂ - G R₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂.le hG_cont hG_deriv
      (hG'_cont.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)
  have hG₂ : G R₂ = 0 := by simp [G, hw₂]
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hidw := hcdw.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hsplit : ∫ r in R₁..R₂, G' r =
      (∫ r in R₁..R₂, -(2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀))) +
        ∫ r in R₁..R₂, w r ^ 2 / (r * Real.log (r / R₀) ^ 2) :=
    intervalIntegral.integral_add hi1 hi2
  have hi1_pos : IntervalIntegrable
      (fun r ↦ 2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)) volume R₁ R₂ :=
    (((continuousOn_const.mul hw_cont).mul hdw_cont).div hlog_cont
      fun r hr ↦ (hlog_pos r hr).ne').intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hyoung : ∫ r in R₁..R₂, (2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)) ≤
      ∫ r in R₁..R₂, ((1 / 2 : ℝ) * (w r ^ 2 / (r * Real.log (r / R₀) ^ 2)) +
        2 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r)) := by
    refine intervalIntegral.integral_mono_on hR₁₂.le hi1_pos
      ((hi2.const_mul _).add (hidw.const_mul _)) fun r hr ↦ ?_
    have hrp : 0 < r := hr_pos r hr
    have hlp : 0 < Real.log (r / R₀) := hlog_pos r hr
    have hsq : 0 ≤ (w r - 2 * r * Real.log (r / R₀) * derivWithin w (Icc R₁ R₂) r) ^ 2 :=
      sq_nonneg _
    rw [show 2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀) =
          (4 * r * Real.log (r / R₀) * w r * derivWithin w (Icc R₁ R₂) r) /
            (2 * (r * Real.log (r / R₀) ^ 2)) by field_simp [hrp.ne', hlp.ne']; ring,
        show (1 / 2 : ℝ) * (w r ^ 2 / (r * Real.log (r / R₀) ^ 2)) +
          2 * (derivWithin w (Icc R₁ R₂) r ^ 2 * r) =
          (w r ^ 2 + 4 * r ^ 2 * Real.log (r / R₀) ^ 2 * derivWithin w (Icc R₁ R₂) r ^ 2) /
            (2 * (r * Real.log (r / R₀) ^ 2)) by field_simp [hrp.ne', hlp.ne']; ring]
    gcongr
    nlinarith
  have hi1_unneg : ∫ r in R₁..R₂, -(2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)) =
      -∫ r in R₁..R₂, (2 * w r * derivWithin w (Icc R₁ R₂) r / Real.log (r / R₀)) :=
    intervalIntegral.integral_neg
  rw [intervalIntegral.integral_add (hi2.const_mul _) (hidw.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hyoung
  rw [hsplit, hi1_unneg, hG₂, zero_sub] at hftc
  have hG₁ : -G R₁ = w R₁ ^ 2 / Real.log (R₁ / R₀) := by simp [G]
  rw [hG₁] at hftc
  have hhalf : w R₁ ^ 2 / Real.log (R₁ / R₀) / 2 = w R₁ ^ 2 / (2 * Real.log (R₁ / R₀)) := by ring
  linarith

/-- **Critical logarithmic exterior Hardy inequality ($d = 2$, global $C^1$ specialization).** -/
theorem exterior_hardy_log_planar {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hw₂ : w R₂ = 0) :
    (1 / 4 : ℝ) * ∫ r in R₁..R₂, w r ^ 2 / (r * Real.log (r / R₀) ^ 2) ≤
      (∫ r in R₁..R₂, deriv w r ^ 2 * r) + w R₁ ^ 2 / (2 * Real.log (R₁ / R₀)) := by
  have hmain := exterior_hardy_log_planar_derivWithin hR₀ hR₀₁ hR₁₂ hw.contDiffOn hw₂
  have heq : (∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r) =
      ∫ r in R₁..R₂, deriv w r ^ 2 * r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂.le] at hr
    rw [(hw.differentiable one_ne_zero r).derivWithin (uniqueDiffOn_Icc hR₁₂ r hr)]
  rwa [heq] at hmain

/-- **Two-sided vanishing logarithmic exterior Hardy inequality ($d = 2$).** If
$w \in C^1([R_1, R_2]; \mathbb{R})$ satisfies $w(R_1) = w(R_2) = 0$ and $0 < R_0 < R_1 < R_2$,
then $\int_{R_1}^{R_2} \frac{w(r)^2}{r^2 (\log(r / R_0))^2} r\,dr \le
4 \int_{R_1}^{R_2} w'(r)^2 r\,dr$. -/
theorem exterior_hardy_log_planar_zero_boundary {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) (hR₁₂ : R₁ < R₂) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc R₁ R₂)) (hw₁ : w R₁ = 0) (hw₂ : w R₂ = 0) :
    ∫ r in R₁..R₂, w r ^ 2 / (r ^ 2 * Real.log (r / R₀) ^ 2) * r ≤
      4 * ∫ r in R₁..R₂, derivWithin w (Icc R₁ R₂) r ^ 2 * r := by
  have hmain := exterior_hardy_log_planar_derivWithin hR₀ hR₀₁ hR₁₂ hw hw₂
  rw [hw₁, sq, zero_mul, zero_div, add_zero] at hmain
  have hcongr : ∫ r in R₁..R₂, w r ^ 2 / (r ^ 2 * Real.log (r / R₀) ^ 2) * r =
      ∫ r in R₁..R₂, w r ^ 2 / (r * Real.log (r / R₀) ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂.le] at hr
    have hrp : 0 < r := (hR₀.trans hR₀₁).trans_le hr.1
    field_simp [hrp.ne']
  rw [hcongr]
  linarith

/-- Radial logarithmic harmonic capacity profile $\eta_{R_1, R_2}(r) =
\frac{\log(r / R_1)}{\log(R_2 / R_1)}$. -/
def planarLogCutoff (R₁ R₂ r : ℝ) : ℝ :=
  Real.log (r / R₁) / Real.log (R₂ / R₁)

/-- Definitional unfolding of the radial logarithmic capacity profile `planarLogCutoff`. -/
theorem planarLogCutoff_def (R₁ R₂ r : ℝ) :
    planarLogCutoff R₁ R₂ r = Real.log (r / R₁) / Real.log (R₂ / R₁) := by rfl

/-- The logarithmic capacity cutoff vanishes at the inner radius $r = R_1$ for $R_1 > 0$. -/
@[simp, grind =]
theorem planarLogCutoff_left {R₁ : ℝ} (hR₁ : 0 < R₁) (R₂ : ℝ) :
    planarLogCutoff R₁ R₂ R₁ = 0 := by
  simp [planarLogCutoff_def, div_self hR₁.ne']

/-- The logarithmic capacity cutoff evaluates to $1$ at the outer radius $r = R_2$ whenever
$R_1, R_2 > 0$ and $R_1 \ne R_2$. -/
@[simp, grind =]
theorem planarLogCutoff_right {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hne : R₁ ≠ R₂) :
    planarLogCutoff R₁ R₂ R₂ = 1 := by
  have hdiv_pos : 0 < R₂ / R₁ := div_pos hR₂ hR₁
  have hdiv_ne : R₂ / R₁ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hR₁.ne').mp h).symm
  have hlog_ne : Real.log (R₂ / R₁) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne
  simp [planarLogCutoff_def, div_self hlog_ne]

/-- **Exact radial Dirichlet integral of the planar logarithmic harmonic profile.** For
$0 < R_1 < R_2$, $\int_{R_1}^{R_2} \eta'_{R_1, R_2}(r)^2 r\,dr = (\log(R_2 / R_1))^{-1}$. -/
theorem integral_deriv_sq_planarLogCutoff {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∫ r in R₁..R₂, deriv (planarLogCutoff R₁ R₂) r ^ 2 * r = (Real.log (R₂ / R₁))⁻¹ := by
  have hlog : 0 < Real.log (R₂ / R₁) := Real.log_pos ((one_lt_div hR₁).mpr hR₁₂)
  have hderiv : ∀ r > 0, deriv (planarLogCutoff R₁ R₂) r = (r * Real.log (R₂ / R₁))⁻¹ := by
    intro r hr
    have hd : HasDerivAt (planarLogCutoff R₁ R₂) (r⁻¹ / Real.log (R₂ / R₁)) r :=
      (hasDerivAt_log_div_const hR₁ hr).div_const (Real.log (R₂ / R₁))
    rw [hd.deriv, div_eq_mul_inv, mul_inv]
  have hcongr : ∫ r in R₁..R₂, deriv (planarLogCutoff R₁ R₂) r ^ 2 * r =
      ∫ r in R₁..R₂, (Real.log (R₂ / R₁))⁻¹ ^ 2 * r⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hR₁₂.le] at hr
    have hr_pos : 0 < r := hR₁.trans_le hr.1
    rw [hderiv r hr_pos]
    field_simp [hr_pos.ne', hlog.ne']
  rw [hcongr, intervalIntegral.integral_const_mul]
  let H : ℝ → ℝ := fun r ↦ Real.log (r / R₁)
  have hH_cont : ContinuousOn H (Icc R₁ R₂) :=
    (continuousOn_id.div_const R₁).log fun r hr ↦ (div_pos (hR₁.trans_le hr.1) hR₁).ne'
  have hH_deriv : ∀ r ∈ Ioo R₁ R₂, HasDerivAt H r⁻¹ r :=
    fun r hr ↦ hasDerivAt_log_div_const hR₁ (hR₁.trans hr.1)
  have hinv_int : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume R₁ R₂ :=
    (continuousOn_id.inv₀ fun r (hr : r ∈ Icc R₁ R₂) ↦
      (hR₁.trans_le hr.1).ne').intervalIntegrable_of_Icc (μ := volume) hR₁₂.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂.le hH_cont hH_deriv
    hinv_int
  have hH₁ : H R₁ = 0 := by simp [H]
  rw [hftc, hH₁, sub_zero]
  simp only [H]
  field_simp [hlog.ne']

/-- **Vanishing planar logarithmic capacity.** For fixed $R_1 > 0$, the radial Dirichlet integral
$\int_{R_1}^{R_2} \eta'_{R_1, R_2}(r)^2 r\,dr$ tends to $0$ as $R_2 \to +\infty$. -/
theorem tendsto_integral_deriv_sq_planarLogCutoff_atTop {R₁ : ℝ} (hR₁ : 0 < R₁) :
    Tendsto (fun R₂ ↦ ∫ r in R₁..R₂, deriv (planarLogCutoff R₁ R₂) r ^ 2 * r)
      atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun R₂ : ℝ ↦ Real.log (R₂ / R₁)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_mul_const (inv_pos.mpr hR₁))
  refine (tendsto_inv_atTop_zero.comp hlog_top).congr' ?_
  filter_upwards [eventually_gt_atTop R₁] with R₂ hR₁₂
  exact (integral_deriv_sq_planarLogCutoff hR₁ hR₁₂).symm

/-- **Failure of uniform unweighted $r^{-1}$ Hardy inequality in two dimensions.** For every inner
radius $R_1 > 0$ and constant $C \in \mathbb{R}$, there is no uniform bound
$\int_{R_1}^{R_2} \varphi(r)^2 r^{-1}\,dr \le C \int_{R_1}^{R_2} \varphi'(r)^2 r\,dr$ holding for
all $R_2 > R_1$ and all smooth $\varphi \in C^1(\mathbb{R}; \mathbb{R})$ with
$\varphi(R_1) = \varphi(R_2) = 0$. -/
theorem not_forall_unweighted_planar_hardy {R₁ : ℝ} (hR₁ : 0 < R₁) (C : ℝ) :
    ¬ ∀ R₂ > R₁, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ R₁ = 0 → φ R₂ = 0 →
        ∫ r in R₁..R₂, φ r ^ 2 / r ≤ C * ∫ r in R₁..R₂, deriv φ r ^ 2 * r := by
  intro hall
  let T : ℝ := max 1 (Real.sqrt (max 0 (5 * C)) + 1)
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  let R₂ : ℝ := R₁ * Real.exp (2 * T)
  have hR₁₂ : R₁ < R₂ := lt_mul_of_one_lt_right hR₁ (Real.one_lt_exp_iff.mpr (by positivity))
  let τ : ℝ → ℝ := fun r ↦ Real.log (r / R₁) / T
  let g : ℝ → ℝ := fun r ↦ τ r * (2 - τ r)
  let φ : ℝ → ℝ := TauCeti.positiveCutoff R₁ g
  have hφ_cd : ContDiff ℝ 1 φ :=
    TauCeti.contDiff_positiveCutoff hR₁ fun x hx ↦ by
      have hτ_at : ContDiffAt ℝ 1 τ x :=
        ((Real.contDiffAt_log.mpr (div_pos hx hR₁).ne').comp x
          ((contDiff_id.div_const R₁).contDiffAt)).div_const T
      exact hτ_at.mul (contDiffAt_const.sub hτ_at)
  have hφ_eq : ∀ r, R₁ / 2 < r → φ r = τ r * (2 - τ r) := fun r hr ↦
    TauCeti.positiveCutoff_of_ge hR₁ g hr.le
  have hφ₁ : φ R₁ = 0 := by
    rw [hφ_eq R₁ (by linarith)]
    simp [τ, div_self hR₁.ne']
  have hτ₂ : τ R₂ = 2 := by
    simp only [τ, R₂, mul_div_cancel_left₀ _ hR₁.ne', Real.log_exp]
    field_simp [hT_pos.ne']
  have hφ₂ : φ R₂ = 0 := by
    rw [hφ_eq R₂ (by linarith), hτ₂, sub_self, mul_zero]
  have hd_τ : ∀ {r : ℝ}, 0 < r → HasDerivAt τ (1 / (T * r)) r := fun {r} hr ↦ by
    convert (hasDerivAt_log_div_const hR₁ hr).div_const T using 1
    field_simp [hT_pos.ne', hr.ne']
  have hderiv_φ : ∀ r, R₁ / 2 < r →
      HasDerivAt φ ((2 - 2 * τ r) / (T * r)) r := by
    intro r hr
    have hτr := hd_τ (by linarith : 0 < r)
    have hd_quad : HasDerivAt g ((2 - 2 * τ r) / (T * r)) r := by
      refine (hτr.fun_mul ((hasDerivAt_const r (2 : ℝ)).sub hτr)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    exact hd_quad.congr_of_eventuallyEq (TauCeti.positiveCutoff_eventuallyEq hR₁ g hr)
  -- Evaluate `∫_{R₁}^{R₂} φ(r)^2 / r dr = 16 / 15 * T` via antiderivative
  -- `A(r) = T * (4 / 3 * τ(r)^3 - τ(r)^4 + 1 / 5 * τ(r)^5)`.
  let A : ℝ → ℝ := fun r ↦ T * (4 / 3 * τ r ^ 3 - τ r ^ 4 + 1 / 5 * τ r ^ 5)
  have hA_deriv : ∀ r ∈ Icc R₁ R₂, HasDerivAt A (φ r ^ 2 / r) r := by
    intro r hr
    have hr_pos : 0 < r := hR₁.trans_le hr.1
    have hr_half : R₁ / 2 < r := by linarith [hr.1]
    have hd_poly : HasDerivAt (fun s : ℝ ↦ 4 / 3 * s ^ 3 - s ^ 4 + 1 / 5 * s ^ 5)
        ((τ r * (2 - τ r)) ^ 2) (τ r) := by
      have hp3 := (hasDerivAt_pow 3 (τ r)).const_mul (4 / 3 : ℝ)
      have hp4 := hasDerivAt_pow 4 (τ r)
      have hp5 := (hasDerivAt_pow 5 (τ r)).const_mul (1 / 5 : ℝ)
      exact ((hp3.fun_sub hp4).fun_add hp5).congr_deriv (by ring)
    have hdA := (hd_poly.comp r (hd_τ hr_pos)).const_mul T
    refine hdA.congr_deriv ?_
    rw [hφ_eq r hr_half]
    field_simp [hT_pos.ne', hr_pos.ne']
  have hA_cont : ContinuousOn A (Icc R₁ R₂) :=
    fun r hr ↦ (hA_deriv r hr).continuousAt.continuousWithinAt
  have hφ_int_cont : ContinuousOn (fun r ↦ φ r ^ 2 / r) (Icc R₁ R₂) :=
    ((hφ_cd.continuous.pow 2).continuousOn).div continuousOn_id
      fun r hr ↦ (hR₁.trans_le hr.1).ne'
  have hint_lhs : ∫ r in R₁..R₂, φ r ^ 2 / r = 16 / 15 * T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂.le hA_cont
      (fun r hr ↦ hA_deriv r (Ioo_subset_Icc_self hr))
      (hφ_int_cont.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)]
    have hτ₁ : τ R₁ = 0 := by simp [τ, div_self hR₁.ne']
    simp only [A, hτ₁, hτ₂]
    ring
  -- Evaluate `∫_{R₁}^{R₂} φ'(r)^2 * r dr = 8 / 3 / T` via antiderivative
  -- `B(r) = (4 * τ(r) - 4 * τ(r)^2 + 4 / 3 * τ(r)^3) / T`.
  let B : ℝ → ℝ := fun r ↦ (4 * τ r - 4 * τ r ^ 2 + 4 / 3 * τ r ^ 3) / T
  have hB_deriv : ∀ r ∈ Icc R₁ R₂, HasDerivAt B (deriv φ r ^ 2 * r) r := by
    intro r hr
    have hr_pos : 0 < r := hR₁.trans_le hr.1
    have hr_half : R₁ / 2 < r := by linarith [hr.1]
    have hd_poly : HasDerivAt (fun s : ℝ ↦ 4 * s - 4 * s ^ 2 + 4 / 3 * s ^ 3)
        ((2 - 2 * τ r) ^ 2) (τ r) := by
      have hp1 := (hasDerivAt_id' (τ r)).const_mul (4 : ℝ)
      have hp2 := (hasDerivAt_pow 2 (τ r)).const_mul (4 : ℝ)
      have hp3 := (hasDerivAt_pow 3 (τ r)).const_mul (4 / 3 : ℝ)
      exact ((hp1.fun_sub hp2).fun_add hp3).congr_deriv (by ring)
    have hdB := (hd_poly.comp r (hd_τ hr_pos)).div_const T
    refine hdB.congr_deriv ?_
    rw [(hderiv_φ r hr_half).deriv]
    field_simp [hT_pos.ne', hr_pos.ne']
  have hB_cont : ContinuousOn B (Icc R₁ R₂) :=
    fun r hr ↦ (hB_deriv r hr).continuousAt.continuousWithinAt
  have hdφ_int_cont : ContinuousOn (fun r ↦ deriv φ r ^ 2 * r) (Icc R₁ R₂) :=
    (((hφ_cd.continuous_deriv le_rfl).pow 2).mul continuous_id).continuousOn
  have hint_rhs : ∫ r in R₁..R₂, deriv φ r ^ 2 * r = 8 / (3 * T) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁₂.le hB_cont
      (fun r hr ↦ hB_deriv r (Ioo_subset_Icc_self hr))
      (hdφ_int_cont.intervalIntegrable_of_Icc (μ := volume) hR₁₂.le)]
    have hτ₁ : τ R₁ = 0 := by simp [τ, div_self hR₁.ne']
    simp only [B, hτ₁, hτ₂]
    ring
  have hineq := hall R₂ hR₁₂ φ hφ_cd hφ₁ hφ₂
  rw [hint_lhs, hint_rhs] at hineq
  have hmul : 16 / 15 * T ^ 2 ≤ 8 / 3 * C := by
    have h1 := mul_le_mul_of_nonneg_right hineq hT_pos.le
    have h2 : C * (8 / (3 * T)) * T = 8 / 3 * C := by
      field_simp [hT_pos.ne']
    nlinarith
  have hT_gt : Real.sqrt (max 0 (5 * C)) < T := by
    have : Real.sqrt (max 0 (5 * C)) + 1 ≤ T := le_max_right _ _
    linarith
  have hsq_gt : max 0 (5 * C) < T ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (max 0 (5 * C)) := Real.sqrt_nonneg _
    have hsq_eq : Real.sqrt (max 0 (5 * C)) ^ 2 = max 0 (5 * C) :=
      Real.sq_sqrt (le_max_left _ _)
    nlinarith
  have h5C : 5 * C < T ^ 2 := lt_of_le_of_lt (le_max_right _ _) hsq_gt
  have h0_lt : 0 < T ^ 2 := sq_pos_of_pos hT_pos
  linarith

end TauCeti.PDE
