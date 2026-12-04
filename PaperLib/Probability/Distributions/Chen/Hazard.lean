/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.Chen.Basic
public import PaperLib.Statistics.Survival.MonotoneHazard

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Hazard Rate and Failure-Rate Shape Classification of the Chen Distribution

This module develops the hazard rate `ProbabilityTheory.chenHazardRate` of the two-parameter Chen
lifetime distribution `chenMeasure η lam` (`0 < η`, `0 < lam`) and proves Chen's (2000) complete
shape classification:

* For `1 ≤ lam`, `chenHazardRate η lam` is strictly increasing on `(0, ∞)` and `chenMeasure η lam`
  belongs to the increasing failure rate class `IsIFR`.
* For `0 < lam < 1`, `chenHazardRate η lam` has a bathtub shape with unique global minimum at
  `chenBathtubMinPoint lam = ((1 - lam) / lam) ^ lam⁻¹`, strictly decreasing on
  `(0, chenBathtubMinPoint lam]` and strictly increasing on `[chenBathtubMinPoint lam, ∞)`, so
  `chenMeasure η lam` is not `IsIFR`.
* For all positive parameters `0 < η` and `0 < lam`, `chenHazardRate η lam` is strictly increasing
  on `(0, ∞)` (if `1 ≤ lam`) or `[chenBathtubMinPoint lam, ∞)` (if `0 < lam < 1`), so
  `chenMeasure η lam` is never globally decreasing failure rate (`IsDFR`).

## Main declarations

* `ProbabilityTheory.chenHazardRate`: hazard rate
  `η * lam * x ^ (lam - 1) * exp (x ^ lam)` on `(0, ∞)` (zero otherwise), with
  `chenHazardRate_def`, `chenHazardRate_of_pos`, `chenHazardRate_of_nonpos`,
  `chenHazardRate_of_shape_nonpos`, `chenHazardRate_of_rate_nonpos`, `chenHazardRate_pos`,
  `chenHazardRate_nonneg`, and `chenHazardRate_eq_mul_exp`.
* `ProbabilityTheory.chenPDFReal_div_one_sub_cdf`,
  `ProbabilityTheory.survivalFun_chenMeasure_of_nonneg`,
  `ProbabilityTheory.survivalFun_chenMeasure_pos`,
  `ProbabilityTheory.cumHazardFun_chenMeasure_of_nonneg`: survival quotient and cumulative hazard
  identifications.
* `ProbabilityTheory.hasDerivAt_chenHazardRate`: exact hazard-rate derivative formula on `(0, ∞)`.
* `ProbabilityTheory.strictMonoOn_chenHazardRate_of_one_le`,
  `ProbabilityTheory.isIFR_chenMeasure_of_one_le`: strict monotonicity and `IsIFR` for `1 ≤ lam`.
* `ProbabilityTheory.chenBathtubMinPoint`, `ProbabilityTheory.chenBathtubMinPoint_def`,
  `ProbabilityTheory.chenBathtubMinPoint_pos`, `ProbabilityTheory.chenBathtubMinPoint_rpow`,
  `ProbabilityTheory.strictAntiOn_chenHazardRate_of_lt_one`,
  `ProbabilityTheory.strictMonoOn_chenHazardRate_of_lt_one`,
  `ProbabilityTheory.chenHazardRate_bathtub_min`,
  `ProbabilityTheory.not_isIFR_chenMeasure_of_lt_one`: bathtub regime (`0 < lam < 1`), unique
  global minimum, and failure of `IsIFR`.
* `ProbabilityTheory.isIFR_chenMeasure_iff_one_le`, `ProbabilityTheory.not_isDFR_chenMeasure`,
  `ProbabilityTheory.exists_isIFR_chenMeasure`,
  `ProbabilityTheory.exists_not_isIFR_chenMeasure_bathtub`,
  `ProbabilityTheory.chenHazardRate_one_half_min_lt`: complete IFR/non-DFR characterization and
  separation witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

variable {η lam x : ℝ}

/-! ### Chen hazard rate, survival quotient, and derivative -/

/-- The hazard rate (failure rate) function of the Chen distribution with rate `η` and shape
`lam`, equal to `η * lam * x ^ (lam - 1) * Real.exp (x ^ lam)` on `(0, ∞)` at positive
parameters, and `0` elsewhere. -/
def chenHazardRate (η lam x : ℝ) : ℝ :=
  if 0 < η ∧ 0 < lam ∧ 0 < x then η * lam * x ^ (lam - 1) * Real.exp (x ^ lam) else 0

/-- Definitional unfolding of `chenHazardRate`. -/
theorem chenHazardRate_def (η lam x : ℝ) :
    chenHazardRate η lam x =
      if 0 < η ∧ 0 < lam ∧ 0 < x then η * lam * x ^ (lam - 1) * Real.exp (x ^ lam) else 0 := by
  rfl

/-- On `(0, ∞)` at positive parameters, `chenHazardRate` takes its explicit formula. -/
@[simp, grind =]
theorem chenHazardRate_of_pos (hη : 0 < η) (hlam : 0 < lam) (hx : 0 < x) :
    chenHazardRate η lam x = η * lam * x ^ (lam - 1) * Real.exp (x ^ lam) := by
  rw [chenHazardRate_def, ite_eq_left ⟨hη, hlam, hx⟩]

/-- The Chen hazard rate vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem chenHazardRate_of_nonpos (hx : x ≤ 0) (η lam : ℝ) : chenHazardRate η lam x = 0 := by
  rw [chenHazardRate_def, ite_eq_right fun h ↦ hx.not_gt h.2.2]

/-- The Chen hazard rate vanishes when the shape parameter `lam` is nonpositive. -/
@[simp, grind =]
theorem chenHazardRate_of_shape_nonpos (hlam : lam ≤ 0) (η x : ℝ) :
    chenHazardRate η lam x = 0 := by
  rw [chenHazardRate_def, ite_eq_right fun h ↦ hlam.not_gt h.2.1]

/-- The Chen hazard rate vanishes when the rate parameter `η` is nonpositive. -/
@[simp, grind =]
theorem chenHazardRate_of_rate_nonpos (hη : η ≤ 0) (lam x : ℝ) :
    chenHazardRate η lam x = 0 := by
  rw [chenHazardRate_def, ite_eq_right fun h ↦ hη.not_gt h.1]

/-- At positive parameters and a positive point, `chenHazardRate` is strictly positive. -/
theorem chenHazardRate_pos (hη : 0 < η) (hlam : 0 < lam) (hx : 0 < x) :
    0 < chenHazardRate η lam x := by
  rw [chenHazardRate_of_pos hη hlam hx]
  positivity

/-- The Chen hazard rate is everywhere nonnegative. -/
theorem chenHazardRate_nonneg (η lam x : ℝ) : 0 ≤ chenHazardRate η lam x := by
  rw [chenHazardRate_def]
  split_ifs with h
  · have hη : 0 < η := h.1
    have hlam : 0 < lam := h.2.1
    have hx : 0 < x := h.2.2
    positivity
  · exact le_rfl

/-- The Chen hazard rate equals the density multiplied by the reciprocal survival exponential
factor `Real.exp (η * (Real.exp (x ^ lam) - 1))` at all parameters and points. -/
theorem chenHazardRate_eq_mul_exp (η lam x : ℝ) :
    chenHazardRate η lam x = chenPDFReal η lam x * Real.exp (η * (Real.exp (x ^ lam) - 1)) := by
  by_cases h : 0 < η ∧ 0 < lam ∧ 0 < x
  · obtain ⟨hη, hlam, hx⟩ := h
    rw [chenHazardRate_of_pos hη hlam hx, chenPDFReal_of_pos hη hlam hx,
      mul_assoc (η * lam * x ^ (lam - 1)), ← Real.exp_add]
    congr 2
    ring
  · have hhz : chenHazardRate η lam x = 0 := by rw [chenHazardRate_def, ite_eq_right h]
    have hpz : chenPDFReal η lam x = 0 := by rw [chenPDFReal_def, ite_eq_right h]
    rw [hhz, hpz, zero_mul]

/-- On `(0, ∞)` at positive parameters, the density-to-survival quotient equals `chenHazardRate`. -/
theorem chenPDFReal_div_one_sub_cdf (hη : 0 < η) (hlam : 0 < lam) (hx : 0 < x) :
    chenPDFReal η lam x / (1 - cdf (chenMeasure η lam) x) = chenHazardRate η lam x := by
  rw [one_sub_cdf_chenMeasure hη hlam hx.le, chenHazardRate_eq_mul_exp, div_eq_mul_inv,
    ← Real.exp_neg]
  congr 2
  ring

/-- On `[0, ∞)` at positive parameters, `survivalFun (chenMeasure η lam) x` equals
`Real.exp (η * (1 - Real.exp (x ^ lam)))`. -/
theorem survivalFun_chenMeasure_of_nonneg (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    survivalFun (chenMeasure η lam) x = Real.exp (η * (1 - Real.exp (x ^ lam))) := by
  rw [survivalFun_def, one_sub_cdf_chenMeasure hη hlam hx]

/-- At positive parameters, `chenMeasure η lam` has strictly positive survival everywhere on `ℝ`. -/
theorem survivalFun_chenMeasure_pos (hη : 0 < η) (hlam : 0 < lam) (x : ℝ) :
    0 < survivalFun (chenMeasure η lam) x := by
  rw [survivalFun_def, sub_pos]
  exact cdf_chenMeasure_lt_one hη hlam x

/-- On `[0, ∞)` at positive parameters, `cumHazardFun (chenMeasure η lam) x` equals
`η * (Real.exp (x ^ lam) - 1)`. -/
theorem cumHazardFun_chenMeasure_of_nonneg (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    cumHazardFun (chenMeasure η lam) x = η * (Real.exp (x ^ lam) - 1) := by
  rw [cumHazardFun_def, survivalFun_chenMeasure_of_nonneg hη hlam hx, Real.log_exp]
  ring

/-- **Hazard-rate derivative.** On `(0, ∞)` at positive parameters, `chenHazardRate η lam` has
derivative `η * lam * x ^ (lam - 2) * Real.exp (x ^ lam) * (lam - 1 + lam * x ^ lam)`. -/
theorem hasDerivAt_chenHazardRate (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (chenHazardRate η lam)
      (η * lam * x ^ (lam - 2) * Real.exp (x ^ lam) * (lam - 1 + lam * x ^ lam)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (lam - 1)) ((lam - 1) * x ^ (lam - 1 - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := lam - 1) (Or.inl hx.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ lam))
      (Real.exp (x ^ lam) * (lam * x ^ (lam - 1))) x := by
    simpa using ((hasDerivAt_id x).rpow_const (p := lam) (Or.inl hx.ne')).exp
  have hpow : x ^ (lam - 1) * x ^ (lam - 1) = x ^ (lam - 2) * x ^ lam := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hprod := (h1.mul h2).const_mul (η * lam)
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ η * lam * (t ^ (lam - 1) * Real.exp (t ^ lam)))
        (η * lam * x ^ (lam - 2) * Real.exp (x ^ lam) * (lam - 1 + lam * x ^ lam)) x := by
    refine hprod.congr_deriv ?_
    rw [show lam - 1 - 1 = lam - 2 by ring]
    calc
      η * lam * ((lam - 1) * x ^ (lam - 2) * Real.exp (x ^ lam) +
          x ^ (lam - 1) * (Real.exp (x ^ lam) * (lam * x ^ (lam - 1))))
          = η * lam * ((lam - 1) * x ^ (lam - 2) * Real.exp (x ^ lam) +
              lam * (x ^ (lam - 1) * x ^ (lam - 1)) * Real.exp (x ^ lam)) := by ring
      _ = η * lam * ((lam - 1) * x ^ (lam - 2) * Real.exp (x ^ lam) +
              lam * (x ^ (lam - 2) * x ^ lam) * Real.exp (x ^ lam)) := by rw [hpow]
      _ = η * lam * x ^ (lam - 2) * Real.exp (x ^ lam) * (lam - 1 + lam * x ^ lam) := by ring
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [chenHazardRate_of_pos hη hlam ht]
  ring

/-! ### Increasing failure rate regime (`1 ≤ lam`) -/

/-- When `0 < η` and `1 ≤ lam`, `chenHazardRate η lam` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_chenHazardRate_of_one_le (hη : 0 < η) (hlam : 1 ≤ lam) :
    StrictMonoOn (chenHazardRate η lam) (Ioi 0) := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_chenHazardRate hη hlam0 hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hx_pos : 0 < x := hx
    rw [(hasDerivAt_chenHazardRate hη hlam0 hx_pos).deriv]
    have hpos : 0 < lam - 1 + lam * x ^ lam := by
      have : 0 < lam * x ^ lam := mul_pos hlam0 (Real.rpow_pos_of_pos hx_pos lam)
      linarith
    positivity

/-- When `0 < η` and `1 ≤ lam`, `chenMeasure η lam` belongs to the increasing failure rate class
`IsIFR`. -/
theorem isIFR_chenMeasure_of_one_le (hη : 0 < η) (hlam : 1 ≤ lam) :
    IsIFR (chenMeasure η lam) := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hcont : ContinuousOn (survivalFun (chenMeasure η lam))
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (chenMeasure η lam) t} := by
    have heq : survivalFun (chenMeasure η lam) = fun t ↦ 1 - cdf (chenMeasure η lam) t :=
      funext (survivalFun_def (chenMeasure η lam))
    rw [heq]
    exact (continuous_const.sub (continuous_cdf_chenMeasure hη hlam0)).continuousOn
  have hderiv : ∀ t, 0 < t → 0 < survivalFun (chenMeasure η lam) t →
      HasDerivAt (cdf (chenMeasure η lam)) (chenPDFReal η lam t) t :=
    fun t ht _ ↦ hasDerivAt_cdf_chenMeasure_of_pos hη hlam0 ht
  rw [isIFR_iff_monotoneOn_hazard hcont hderiv]
  have hmono := (strictMonoOn_chenHazardRate_of_one_le hη hlam).monotoneOn
  intro x hx y hy hxy
  dsimp only
  rw [survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam0 hx.1,
    survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam0 hy.1]
  exact hmono hx.1 hy.1 hxy

/-! ### Bathtub hazard regime (`0 < lam < 1`) and full classification -/

/-- Unique interior critical point `((1 - lam) / lam) ^ lam⁻¹` of the Chen hazard rate in the
bathtub regime `0 < lam < 1`. -/
def chenBathtubMinPoint (lam : ℝ) : ℝ :=
  ((1 - lam) / lam) ^ lam⁻¹

/-- Definitional unfolding of `chenBathtubMinPoint`. -/
theorem chenBathtubMinPoint_def (lam : ℝ) :
    chenBathtubMinPoint lam = ((1 - lam) / lam) ^ lam⁻¹ := by rfl

/-- When `0 < lam < 1`, `chenBathtubMinPoint lam` is strictly positive. -/
theorem chenBathtubMinPoint_pos (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < chenBathtubMinPoint lam := by
  rw [chenBathtubMinPoint_def]
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hlam1) hlam0) _

/-- At `x = chenBathtubMinPoint lam` (`0 < lam < 1`), `x ^ lam = (1 - lam) / lam`. -/
theorem chenBathtubMinPoint_rpow (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (chenBathtubMinPoint lam) ^ lam = (1 - lam) / lam := by
  rw [chenBathtubMinPoint_def,
    ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hlam1.le) hlam0.le),
    inv_mul_cancel₀ hlam0.ne', Real.rpow_one]

/-- When `0 < η` and `0 < lam < 1`, `chenHazardRate η lam` is strictly decreasing on
`(0, chenBathtubMinPoint lam]`. -/
theorem strictAntiOn_chenHazardRate_of_lt_one (hη : 0 < η) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictAntiOn (chenHazardRate η lam) (Ioc 0 (chenBathtubMinPoint lam)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (chenBathtubMinPoint lam)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_chenHazardRate hη hlam0 hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro x hx
    rw [(hasDerivAt_chenHazardRate hη hlam0 hx.1).deriv]
    have hpow_lt : x ^ lam < (1 - lam) / lam := by
      rw [← chenBathtubMinPoint_rpow hlam0 hlam1]
      exact Real.rpow_lt_rpow hx.1.le hx.2 hlam0
    have hmul_lt : lam * x ^ lam < 1 - lam := (lt_div_iff₀' hlam0).mp hpow_lt
    have hneg : lam - 1 + lam * x ^ lam < 0 := by linarith
    have hx_pos : 0 < x := hx.1
    exact mul_neg_of_pos_of_neg (by positivity) hneg

/-- When `0 < η` and `0 < lam < 1`, `chenHazardRate η lam` is strictly increasing on
`[chenBathtubMinPoint lam, ∞)`. -/
theorem strictMonoOn_chenHazardRate_of_lt_one (hη : 0 < η) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    StrictMonoOn (chenHazardRate η lam) (Ici (chenBathtubMinPoint lam)) := by
  have hmin_pos : 0 < chenBathtubMinPoint lam := chenBathtubMinPoint_pos hlam0 hlam1
  refine strictMonoOn_of_deriv_pos (convex_Ici (chenBathtubMinPoint lam)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_chenHazardRate hη hlam0
      (hmin_pos.trans_le hx)).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx_pos : 0 < x := hmin_pos.trans hx
    rw [(hasDerivAt_chenHazardRate hη hlam0 hx_pos).deriv]
    have hpow_lt : (1 - lam) / lam < x ^ lam := by
      rw [← chenBathtubMinPoint_rpow hlam0 hlam1]
      exact Real.rpow_lt_rpow hmin_pos.le hx hlam0
    have hmul_gt : 1 - lam < lam * x ^ lam := (div_lt_iff₀' hlam0).mp hpow_lt
    have hpos : 0 < lam - 1 + lam * x ^ lam := by linarith
    positivity

/-- When `0 < η` and `0 < lam < 1`, `chenBathtubMinPoint lam` is the strict global minimum of
`chenHazardRate η lam` on `(0, ∞)`. -/
theorem chenHazardRate_bathtub_min (hη : 0 < η) (hlam0 : 0 < lam) (hlam1 : lam < 1) {x : ℝ}
    (hx : 0 < x) (hne : x ≠ chenBathtubMinPoint lam) :
    chenHazardRate η lam (chenBathtubMinPoint lam) < chenHazardRate η lam x := by
  have hmin_pos : 0 < chenBathtubMinPoint lam := chenBathtubMinPoint_pos hlam0 hlam1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_chenHazardRate_of_lt_one hη hlam0 hlam1 ⟨hx, hlt.le⟩
      ⟨hmin_pos, le_rfl⟩ hlt
  · exact strictMonoOn_chenHazardRate_of_lt_one hη hlam0 hlam1 le_rfl hgt.le hgt

/-- When `0 < η` and `0 < lam < 1`, `chenMeasure η lam` is not `IsIFR`. -/
theorem not_isIFR_chenMeasure_of_lt_one (hη : 0 < η) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ¬ IsIFR (chenMeasure η lam) := by
  intro hIFR
  have hcont : ContinuousOn (survivalFun (chenMeasure η lam))
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun (chenMeasure η lam) t} := by
    have heq : survivalFun (chenMeasure η lam) = fun t ↦ 1 - cdf (chenMeasure η lam) t :=
      funext (survivalFun_def (chenMeasure η lam))
    rw [heq]
    exact (continuous_const.sub (continuous_cdf_chenMeasure hη hlam0)).continuousOn
  have hderiv : ∀ t, 0 < t → 0 < survivalFun (chenMeasure η lam) t →
      HasDerivAt (cdf (chenMeasure η lam)) (chenPDFReal η lam t) t :=
    fun t ht _ ↦ hasDerivAt_cdf_chenMeasure_of_pos hη hlam0 ht
  have hmono : MonotoneOn (fun t ↦ chenPDFReal η lam t / survivalFun (chenMeasure η lam) t)
      {t : ℝ | 0 < t ∧ 0 < survivalFun (chenMeasure η lam) t} :=
    (isIFR_iff_monotoneOn_hazard hcont hderiv).mp hIFR
  set x₁ : ℝ := chenBathtubMinPoint lam / 2
  set x₂ : ℝ := chenBathtubMinPoint lam
  have hx₂ : 0 < x₂ := chenBathtubMinPoint_pos hlam0 hlam1
  have hx₁ : 0 < x₁ := half_pos hx₂
  have hx₁₂ : x₁ < x₂ := half_lt_self hx₂
  have hle := hmono ⟨hx₁, survivalFun_chenMeasure_pos hη hlam0 x₁⟩
    ⟨hx₂, survivalFun_chenMeasure_pos hη hlam0 x₂⟩ hx₁₂.le
  dsimp only at hle
  rw [survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam0 hx₁,
    survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam0 hx₂] at hle
  exact hle.not_gt (chenHazardRate_bathtub_min hη hlam0 hlam1 hx₁ hx₁₂.ne)

/-- **Chen (2000) IFR classification.** For positive parameters `0 < η` and `0 < lam`,
`chenMeasure η lam` is `IsIFR` if and only if `1 ≤ lam`. -/
theorem isIFR_chenMeasure_iff_one_le (hη : 0 < η) (hlam : 0 < lam) :
    IsIFR (chenMeasure η lam) ↔ 1 ≤ lam := by
  refine ⟨fun hIFR ↦ ?_, fun hle ↦ isIFR_chenMeasure_of_one_le hη hle⟩
  by_contra hlt
  exact not_isIFR_chenMeasure_of_lt_one hη hlam (not_le.mp hlt) hIFR

/-- For all positive parameters `0 < η` and `0 < lam`, `chenMeasure η lam` is never globally
`IsDFR`, since its hazard rate is strictly increasing for all sufficiently large times. -/
theorem not_isDFR_chenMeasure (hη : 0 < η) (hlam : 0 < lam) :
    ¬ IsDFR (chenMeasure η lam) := by
  intro hDFR
  have hpos : ∀ t ≥ 0, 0 < survivalFun (chenMeasure η lam) t :=
    fun t _ ↦ survivalFun_chenMeasure_pos hη hlam t
  have hcont : ContinuousOn (survivalFun (chenMeasure η lam)) (Ici 0) := by
    have heq : survivalFun (chenMeasure η lam) = fun t ↦ 1 - cdf (chenMeasure η lam) t :=
      funext (survivalFun_def (chenMeasure η lam))
    rw [heq]
    exact (continuous_const.sub (continuous_cdf_chenMeasure hη hlam)).continuousOn
  have hderiv : ∀ t > 0, HasDerivAt (cdf (chenMeasure η lam)) (chenPDFReal η lam t) t :=
    fun t ht ↦ hasDerivAt_cdf_chenMeasure_of_pos hη hlam ht
  have hanti : AntitoneOn (fun t ↦ chenPDFReal η lam t / survivalFun (chenMeasure η lam) t)
      (Ioi 0) := (isDFR_iff_antitoneOn_hazard hpos hcont hderiv).mp hDFR
  rcases le_or_gt 1 lam with hge | hlt
  · have hlt_h : chenHazardRate η lam 1 < chenHazardRate η lam 2 :=
      strictMonoOn_chenHazardRate_of_one_le hη hge (by norm_num) (by norm_num) (by norm_num)
    have hle := hanti (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)
    dsimp only at hle
    rw [survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam two_pos,
      survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam one_pos] at hle
    exact hle.not_gt hlt_h
  · set m : ℝ := chenBathtubMinPoint lam
    have hm_pos : 0 < m := chenBathtubMinPoint_pos hlam hlt
    have hm1_pos : 0 < m + 1 := by linarith
    have hm_le : chenBathtubMinPoint lam ≤ m + 1 := le_add_of_nonneg_right zero_le_one
    have hlt_h : chenHazardRate η lam m < chenHazardRate η lam (m + 1) :=
      strictMonoOn_chenHazardRate_of_lt_one hη hlam hlt le_rfl hm_le (lt_add_one m)
    have hle := hanti hm_pos hm1_pos (le_add_of_nonneg_right zero_le_one)
    dsimp only at hle
    rw [survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam hm1_pos,
      survivalFun_def, chenPDFReal_div_one_sub_cdf hη hlam hm_pos] at hle
    exact hle.not_gt hlt_h

/-! ### Non-vacuity and hazard-shape separation witnesses -/

/-- Non-vacuity witness: `chenMeasure 1 1` is an `IsIFR` Chen probability measure. -/
theorem exists_isIFR_chenMeasure :
    ∃ η lam : ℝ, 0 < η ∧ 0 < lam ∧ IsIFR (chenMeasure η lam) :=
  ⟨1, 1, one_pos, one_pos, isIFR_chenMeasure_of_one_le one_pos le_rfl⟩

/-- Separation witness: `chenMeasure 1 (1 / 2)` is a bathtub Chen probability measure (`¬ IsIFR`).
-/
theorem exists_not_isIFR_chenMeasure_bathtub :
    ∃ η lam : ℝ, 0 < η ∧ 0 < lam ∧ ¬ IsIFR (chenMeasure η lam) :=
  ⟨1, 1 / 2, one_pos, by norm_num, not_isIFR_chenMeasure_of_lt_one one_pos (by norm_num)
    (by norm_num)⟩

/-- Concrete bathtub benchmark at `η = 1, lam = 1 / 2` (minimum at
`chenBathtubMinPoint (1 / 2) = 1`): the hazard rate at `x = 1` is strictly below its values at
`x = 1 / 4` and `x = 4`. -/
theorem chenHazardRate_one_half_min_lt :
    chenHazardRate 1 (1 / 2) 1 < chenHazardRate 1 (1 / 2) (1 / 4) ∧
      chenHazardRate 1 (1 / 2) 1 < chenHazardRate 1 (1 / 2) 4 := by
  have hmin : chenBathtubMinPoint (1 / 2) = 1 := by
    rw [chenBathtubMinPoint_def]
    norm_num
  have hmin_lt {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
      chenHazardRate 1 (1 / 2) 1 < chenHazardRate 1 (1 / 2) x := by
    have h := chenHazardRate_bathtub_min (η := 1) (lam := 1 / 2) one_pos (by norm_num)
      (by norm_num) hx (by rwa [hmin])
    rwa [hmin] at h
  exact ⟨hmin_lt (by norm_num) (by norm_num), hmin_lt (by norm_num) (by norm_num)⟩

end ProbabilityTheory
