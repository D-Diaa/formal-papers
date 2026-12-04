module

public import PaperLib.Geometry.FractionalPerimeter.GraphBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fractional Graph Mean Curvature and Strong Maximum Principle

This module defines the fractional graph slope function
`fractionalGraphSlope s p = ∫ t in 0..p, (1 + t ^ 2) ^ (-(2 + s) / 2)` and the folded
principal-value nonlocal graph mean curvature operator `fractionalGraphMeanCurvature s u x`,
proves continuity of `fractionalGraphMeanCurvature s u` on `C^{1,η}` regions with `η > s`, and
establishes the strong maximum principle
`fractionalGraphMeanCurvature s u₂ a < fractionalGraphMeanCurvature s u₁ a` when `u₁ ≤ u₂` touch
at `a` with `u₁ < u₂` on a nonempty open interval.

## Main declarations

* `MeasureTheory.fractionalGraphSlope` and `MeasureTheory.fractionalGraphMeanCurvature`: the
  fractional graph slope function and folded nonlocal graph mean curvature operator.
* `MeasureTheory.fractionalGraphSlope_zero`, `MeasureTheory.fractionalGraphSlope_neg`,
  `MeasureTheory.hasDerivAt_fractionalGraphSlope`, `MeasureTheory.strictMono_fractionalGraphSlope`,
  `MeasureTheory.abs_fractionalGraphSlope_sub_le`, `MeasureTheory.abs_fractionalGraphSlope_le`:
  analytic and monotonicity properties of `fractionalGraphSlope`.
* `MeasureTheory.integrableOn_fractionalGraphMeanCurvature_integrand` and
  `MeasureTheory.fractionalGraphMeanCurvature_continuousOn`: integrability and continuity of
  nonlocal graph mean curvature on `C^{1,η}` intervals (`s < η ≤ 1`).
* `MeasureTheory.fractionalGraphMeanCurvature_lt_of_le_of_lt`: strong maximum principle at an
  interior or boundary touching point.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### Fractional graph slope function -/

section FractionalGraphSlope

/-- The fractional graph slope function `Φ_s(p) = ∫ t in 0..p, (1 + t ^ 2) ^ (-(2 + s) / 2)`. -/
def fractionalGraphSlope (s p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..p, (1 + t ^ 2) ^ (-(2 + s) / 2)

theorem fractionalGraphSlope_def (s p : ℝ) :
    fractionalGraphSlope s p = ∫ t in (0 : ℝ)..p, (1 + t ^ 2) ^ (-(2 + s) / 2) := by
  rfl

private lemma continuous_slopeKernel (s : ℝ) :
    Continuous fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2) :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun t ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'

private lemma slopeKernel_pos (s t : ℝ) : 0 < (1 + t ^ 2) ^ (-(2 + s) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma slopeKernel_le_one {s : ℝ} (hs : -2 ≤ s) (t : ℝ) :
    (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg t]) (by linarith)

@[simp]
theorem fractionalGraphSlope_zero (s : ℝ) : fractionalGraphSlope s 0 = 0 := by
  exact intervalIntegral.integral_same

@[simp]
theorem fractionalGraphSlope_neg (s p : ℝ) :
    fractionalGraphSlope s (-p) = -fractionalGraphSlope s p := by
  unfold fractionalGraphSlope
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(2 + s) / 2)) (a := -p) (b := (0 : ℝ))
  simp only [neg_sq, neg_neg, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm, hcomp]

theorem hasDerivAt_fractionalGraphSlope (s p : ℝ) :
    HasDerivAt (fractionalGraphSlope s) ((1 + p ^ 2) ^ (-(2 + s) / 2)) p := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_slopeKernel s).intervalIntegrable 0 p)
    ((continuous_slopeKernel s).stronglyMeasurableAtFilter _ _)
    (continuous_slopeKernel s).continuousAt

theorem continuous_fractionalGraphSlope (s : ℝ) :
    Continuous (fractionalGraphSlope s) := by
  exact continuous_iff_continuousAt.mpr fun p ↦ (hasDerivAt_fractionalGraphSlope s p).continuousAt

theorem strictMono_fractionalGraphSlope {s : ℝ} : StrictMono (fractionalGraphSlope s) := by
  intro p q hpq
  have hsub : fractionalGraphSlope s q - fractionalGraphSlope s p =
      ∫ t in p..q, (1 + t ^ 2) ^ (-(2 + s) / 2) := by
    unfold fractionalGraphSlope
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_slopeKernel s).intervalIntegrable 0 p)
      ((continuous_slopeKernel s).intervalIntegrable p q), add_sub_cancel_left]
  rw [← sub_pos, hsub]
  exact intervalIntegral.integral_pos hpq (continuous_slopeKernel s).continuousOn
    (fun t _ ↦ (slopeKernel_pos s t).le) ⟨p, left_mem_Icc.mpr hpq.le, slopeKernel_pos s p⟩

theorem abs_fractionalGraphSlope_sub_le {s : ℝ} (hs : -2 ≤ s) (p q : ℝ) :
    |fractionalGraphSlope s p - fractionalGraphSlope s q| ≤ |p - q| := by
  wlog hpq : q ≤ p generalizing p q
  · rw [abs_sub_comm, abs_sub_comm p q]
    exact this q p (le_of_not_ge hpq)
  have hdiff : fractionalGraphSlope s p - fractionalGraphSlope s q =
      ∫ t in q..p, (1 + t ^ 2) ^ (-(2 + s) / 2) := by
    unfold fractionalGraphSlope
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_slopeKernel s).intervalIntegrable 0 q)
      ((continuous_slopeKernel s).intervalIntegrable q p), add_sub_cancel_left]
  rw [abs_of_nonneg (sub_nonneg.mpr (strictMono_fractionalGraphSlope.monotone hpq)),
    abs_of_nonneg (sub_nonneg.mpr hpq), hdiff]
  calc
    ∫ t in q..p, (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ ∫ _ in q..p, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hpq ((continuous_slopeKernel s).intervalIntegrable q p)
        intervalIntegrable_const fun t _ ↦ slopeKernel_le_one hs t
    _ = p - q := by simp

theorem abs_fractionalGraphSlope_le {s : ℝ} (hs0 : 0 < s) (p : ℝ) :
    |fractionalGraphSlope s p| ≤ 1 + 1 / (1 + s) := by
  wlog hp : 0 ≤ p generalizing p
  · have h := this (-p) (by linarith)
    simpa [fractionalGraphSlope_neg] using h
  rw [abs_of_nonneg (by
    rw [← fractionalGraphSlope_zero s]
    exact strictMono_fractionalGraphSlope.monotone hp)]
  rcases le_or_gt p 1 with hp1 | hp1
  · calc
      fractionalGraphSlope s p ≤ fractionalGraphSlope s 1 :=
        strictMono_fractionalGraphSlope.monotone hp1
      _ = |fractionalGraphSlope s 1 - fractionalGraphSlope s 0| := by
          rw [fractionalGraphSlope_zero, sub_zero, abs_of_nonneg (by
            rw [← fractionalGraphSlope_zero s]
            exact strictMono_fractionalGraphSlope.monotone zero_le_one)]
      _ ≤ |1 - (0 : ℝ)| := abs_fractionalGraphSlope_sub_le (by linarith [hs0] : -2 ≤ s) 1 0
      _ ≤ 1 + 1 / (1 + s) := by norm_num; positivity
  · have hsplit : fractionalGraphSlope s p =
        fractionalGraphSlope s 1 + ∫ t in (1 : ℝ)..p, (1 + t ^ 2) ^ (-(2 + s) / 2) := by
      unfold fractionalGraphSlope
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_slopeKernel s).intervalIntegrable 0 1)
        ((continuous_slopeKernel s).intervalIntegrable 1 p)).symm
    have h1 : fractionalGraphSlope s 1 ≤ 1 := by
      have h := abs_fractionalGraphSlope_sub_le (by linarith [hs0] : -2 ≤ s) 1 0
      rw [fractionalGraphSlope_zero, sub_zero, sub_zero, abs_of_nonneg (by
        rw [← fractionalGraphSlope_zero s]
        exact strictMono_fractionalGraphSlope.monotone zero_le_one), abs_one] at h
      exact h
    have h2 : ∫ t in (1 : ℝ)..p, (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ 1 / (1 + s) := by
      have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(2 + s))) volume 1 p :=
        ((continuousOn_id.rpow_const fun t ht ↦
          Or.inl (by linarith [ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hp1.le)
      have hle_pow : ∫ t in (1 : ℝ)..p, (1 + t ^ 2) ^ (-(2 + s) / 2) ≤
          ∫ t in (1 : ℝ)..p, t ^ (-(2 + s)) := by
        refine intervalIntegral.integral_mono_on hp1.le
          ((continuous_slopeKernel s).intervalIntegrable 1 p) hint_pow fun t ht ↦ ?_
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        calc
          (1 + t ^ 2) ^ (-(2 + s) / 2) ≤ (t ^ 2) ^ (-(2 + s) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos htpos) (by linarith) (by linarith)
          _ = t ^ (-(2 + s)) := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul htpos.le]
            congr 1; push_cast; ring
      refine hle_pow.trans ?_
      rw [integral_rpow (Or.inr ⟨ne_of_lt (by linarith [hs0] : -(2 + s) < -1),
        by rw [uIcc_of_le hp1.le]; simp [zero_lt_one]⟩), Real.one_rpow]
      have hpos_p : 0 < p ^ (-(2 + s) + 1) := Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _
      have hneg_denom : -(2 + s) + 1 < 0 := by linarith
      have hdiv_le : p ^ (-(2 + s) + 1) / (-(2 + s) + 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hpos_p.le hneg_denom.le
      have heq : -1 / (-(2 + s) + 1) = 1 / (1 + s) := by
        rw [show -(2 + s) + 1 = -(1 + s) by ring, neg_div_neg_eq]
      have hsub : (p ^ (-(2 + s) + 1) - 1) / (-(2 + s) + 1) =
          p ^ (-(2 + s) + 1) / (-(2 + s) + 1) + -1 / (-(2 + s) + 1) := by ring
      linarith
    linarith

end FractionalGraphSlope

/-! ### Folded nonlocal graph mean curvature and `C^{1,η}` estimates -/

section FoldedMeanCurvature

/-- The folded principal-value nonlocal graph mean curvature of `u : ℝ → ℝ` at `x : ℝ`. -/
def fractionalGraphMeanCurvature (s : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ h in Ioi (0 : ℝ),
    h ^ (-(1 + s)) *
      (fractionalGraphSlope s ((u x - u (x + h)) / h) +
       fractionalGraphSlope s ((u x - u (x - h)) / h))

theorem fractionalGraphMeanCurvature_def (s : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fractionalGraphMeanCurvature s u x =
      ∫ h in Ioi (0 : ℝ),
        h ^ (-(1 + s)) *
          (fractionalGraphSlope s ((u x - u (x + h)) / h) +
           fractionalGraphSlope s ((u x - u (x - h)) / h)) := by
  rfl

private lemma c1alpha_second_diff_bound {η c₁ c₂ : ℝ} (hη0 : 0 < η) {u : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    {C : ℝ≥0} (hu_hold : HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    ∀ x ∈ Icc c₁ c₂, ∀ h : ℝ, 0 < h → x + h ∈ Icc c₁ c₂ → x - h ∈ Icc c₁ c₂ →
      |(u x - u (x + h)) / h + (u x - u (x - h)) / h| ≤ 2 * (C : ℝ) * h ^ η := by
  intro x hx h hh hxh hxmh
  have hdiffOn : DifferentiableOn ℝ u (Icc c₁ c₂) := hu_cd.differentiableOn one_ne_zero
  have hcontOn : ContinuousOn u (Icc c₁ c₂) := hu_cd.continuousOn
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη0.le
  have hhold_real : ∀ y ∈ Icc c₁ c₂, ∀ z ∈ Icc c₁ c₂,
      |derivWithin u (Icc c₁ c₂) y - derivWithin u (Icc c₁ c₂) z| ≤ (C : ℝ) * |y - z| ^ η := by
    intro y hy z hz
    have hxy := hu_hold y hy z hz
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hη_coe] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
  have hderiv_eq : ∀ ξ ∈ Ioo c₁ c₂, derivWithin u (Icc c₁ c₂) ξ = deriv u ξ := fun ξ hξ ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hξ.1 hξ.2)
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope u (show x < x + h by linarith)
    (hcontOn.mono (Icc_subset_Icc hx.1 hxh.2))
    (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx.1 hxh.2)))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope u (show x - h < x by linarith)
    (hcontOn.mono (Icc_subset_Icc hxmh.1 hx.2))
    (hdiffOn.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hxmh.1 hx.2)))
  have hξ₁_Icc : ξ₁ ∈ Icc c₁ c₂ := Ioo_subset_Icc_self (Ioo_subset_Ioo hx.1 hxh.2 hξ₁_mem)
  have hξ₂_Icc : ξ₂ ∈ Icc c₁ c₂ := Ioo_subset_Icc_self (Ioo_subset_Ioo hxmh.1 hx.2 hξ₂_mem)
  have h1 : |(u (x + h) - u x) / h - derivWithin u (Icc c₁ c₂) x| ≤ (C : ℝ) * h ^ η := by
    rw [show x + h - x = h by ring] at hξ₁_eq
    rw [← hξ₁_eq, ← hderiv_eq ξ₁ (Ioo_subset_Ioo hx.1 hxh.2 hξ₁_mem)]
    refine (hhold_real ξ₁ hξ₁_Icc x hx).trans ?_
    gcongr
    rw [abs_of_pos (sub_pos.mpr hξ₁_mem.1)]
    linarith [hξ₁_mem.2]
  have h2 : |(u x - u (x - h)) / h - derivWithin u (Icc c₁ c₂) x| ≤ (C : ℝ) * h ^ η := by
    rw [show x - (x - h) = h by ring] at hξ₂_eq
    rw [← hξ₂_eq, ← hderiv_eq ξ₂ (Ioo_subset_Ioo hxmh.1 hx.2 hξ₂_mem)]
    refine (hhold_real ξ₂ hξ₂_Icc x hx).trans ?_
    gcongr
    rw [abs_of_neg (sub_neg.mpr hξ₂_mem.2), neg_sub]
    linarith [hξ₂_mem.1]
  have hsum_eq : (u x - u (x + h)) / h + (u x - u (x - h)) / h =
      ((u x - u (x - h)) / h - derivWithin u (Icc c₁ c₂) x) -
      ((u (x + h) - u x) / h - derivWithin u (Icc c₁ c₂) x) := by ring
  rw [hsum_eq]
  exact (abs_sub _ _).trans (by linarith)

private lemma slope_sum_c1alpha_bound {s η c₁ c₂ : ℝ} (hs0 : 0 < s) (hη0 : 0 < η) {u : ℝ → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    {C : ℝ≥0} (hu_hold : HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    ∀ x ∈ Icc c₁ c₂, ∀ h : ℝ, 0 < h → x + h ∈ Icc c₁ c₂ → x - h ∈ Icc c₁ c₂ →
      |fractionalGraphSlope s ((u x - u (x + h)) / h) +
       fractionalGraphSlope s ((u x - u (x - h)) / h)| ≤ 2 * (C : ℝ) * h ^ η := by
  intro x hx h hh hxh hxmh
  have hodd : fractionalGraphSlope s ((u x - u (x - h)) / h) =
      -fractionalGraphSlope s (-((u x - u (x - h)) / h)) := by
    rw [fractionalGraphSlope_neg, neg_neg]
  rw [hodd, ← sub_eq_add_neg]
  refine (abs_fractionalGraphSlope_sub_le (by linarith) _ _).trans ?_
  rw [sub_neg_eq_add]
  exact c1alpha_second_diff_bound hη0 hu_cd hu_hold x hx h hh hxh hxmh

private lemma measurable_slope_integrand {s : ℝ} {u : ℝ → ℝ} (hu : Measurable u) (x : ℝ) :
    Measurable fun h : ℝ ↦
      h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x - u (x - h)) / h)) := by
  have hm1 : Measurable fun h : ℝ ↦ h ^ (-(1 + s)) := measurable_id.pow_const _
  have hm2 : Measurable fun h : ℝ ↦ (u x - u (x + h)) / h :=
    (measurable_const.sub (hu.comp (measurable_const.add measurable_id))).div measurable_id
  have hm3 : Measurable fun h : ℝ ↦ (u x - u (x - h)) / h :=
    (measurable_const.sub (hu.comp (measurable_const.sub measurable_id))).div measurable_id
  exact hm1.mul (((continuous_fractionalGraphSlope s).measurable.comp hm2).add
    ((continuous_fractionalGraphSlope s).measurable.comp hm3))

private lemma integrableOn_split_rpow_dominator {s η δ C₁ C₂ : ℝ} (hs0 : 0 < s) (hsη : s < η)
    (hδ : 0 < δ) :
    IntegrableOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
      (Ioi (0 : ℝ)) := by
  have hsplit : Ioi (0 : ℝ) = Ioo 0 δ ∪ Ici δ := by
    ext h; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h0 ↦ lt_or_ge h δ |>.imp (fun h1 ↦ ⟨h0, h1⟩) id,
      fun h1 ↦ h1.elim (fun h2 ↦ h2.1) (fun h2 ↦ hδ.trans_le h2)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : EqOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
        (fun h : ℝ ↦ C₁ * h ^ (η - 1 - s)) (Ioo 0 δ) :=
      fun h hh ↦ ite_eq_left hh.2
    rw [integrableOn_congr_fun hcongr measurableSet_Ioo]
    exact ((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < η - 1 - s)).1.mono_set Ioo_subset_Ioc_self).const_mul C₁
  · have hcongr : EqOn (fun h : ℝ ↦ if h < δ then C₁ * h ^ (η - 1 - s) else C₂ * h ^ (-(1 + s)))
        (fun h : ℝ ↦ C₂ * h ^ (-(1 + s))) (Ici δ) :=
      fun h hh ↦ ite_eq_right (not_lt.mpr hh)
    rw [integrableOn_congr_fun hcongr measurableSet_Ici]
    exact ((integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hδ)).const_mul C₂

theorem integrableOn_fractionalGraphMeanCurvature_integrand {s η c₁ c₂ x : ℝ}
    (hs0 : 0 < s) (hsη : s < η) (hx : x ∈ Ioo c₁ c₂)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_cd : ContDiffOn ℝ 1 u (Icc c₁ c₂))
    (hu_hold : ∃ C : ℝ≥0, HolderOnWith C η.toNNReal (derivWithin u (Icc c₁ c₂)) (Icc c₁ c₂)) :
    IntegrableOn (fun h : ℝ ↦
      h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x - u (x - h)) / h))) (Ioi (0 : ℝ)) := by
  rcases hu_hold with ⟨C, hC⟩
  let δ : ℝ := min (x - c₁) (c₂ - x)
  have hδ : 0 < δ := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  refine (integrableOn_split_rpow_dominator
    (C₁ := 2 * (C : ℝ)) (C₂ := 2 * (1 + 1 / (1 + s))) hs0 hsη hδ).mono'
    (measurable_slope_integrand hu_meas x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  have hh0 : 0 < h := hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0 _)]
  split_ifs with hlt
  · have hxh : x + h ∈ Icc c₁ c₂ :=
      ⟨by linarith [hx.1], by linarith [hlt, min_le_right (x - c₁) (c₂ - x)]⟩
    have hxmh : x - h ∈ Icc c₁ c₂ :=
      ⟨by linarith [hlt, min_le_left (x - c₁) (c₂ - x)], by linarith [hx.2]⟩
    have hb := slope_sum_c1alpha_bound hs0 (hs0.trans hsη) hu_cd hC x (Ioo_subset_Icc_self hx)
      h hh0 hxh hxmh
    calc
      h ^ (-(1 + s)) * |fractionalGraphSlope s ((u x - u (x + h)) / h) +
          fractionalGraphSlope s ((u x - u (x - h)) / h)|
          ≤ h ^ (-(1 + s)) * (2 * (C : ℝ) * h ^ η) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh0.le _)
      _ = 2 * (C : ℝ) * (h ^ (-(1 + s)) * h ^ η) := by ring
      _ = 2 * (C : ℝ) * h ^ (η - 1 - s) := by
            rw [← Real.rpow_add hh0]; congr 2; ring
  · have hb : |fractionalGraphSlope s ((u x - u (x + h)) / h) +
        fractionalGraphSlope s ((u x - u (x - h)) / h)| ≤ 2 * (1 + 1 / (1 + s)) :=
      (abs_add_le _ _).trans (by linarith [abs_fractionalGraphSlope_le hs0 ((u x - u (x + h)) / h),
        abs_fractionalGraphSlope_le hs0 ((u x - u (x - h)) / h)])
    calc
      h ^ (-(1 + s)) * |fractionalGraphSlope s ((u x - u (x + h)) / h) +
          fractionalGraphSlope s ((u x - u (x - h)) / h)|
          ≤ h ^ (-(1 + s)) * (2 * (1 + 1 / (1 + s))) :=
            mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh0.le _)
      _ = 2 * (1 + 1 / (1 + s)) * h ^ (-(1 + s)) := by ring

theorem fractionalGraphMeanCurvature_continuousOn {s η c₁ c₂ r : ℝ}
    (hs0 : 0 < s) (hsη : s < η) (hr : 0 < r)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu_cd : ContDiffOn ℝ 1 u (Icc (c₁ - r) (c₂ + r)))
    (hu_hold : ∃ C : ℝ≥0, HolderOnWith C η.toNNReal
      (derivWithin u (Icc (c₁ - r) (c₂ + r))) (Icc (c₁ - r) (c₂ + r))) :
    ContinuousOn (fractionalGraphMeanCurvature s u) (Icc c₁ c₂) := by
  rcases hu_hold with ⟨C, hC⟩
  intro x₀ hx₀
  let S : Set ℝ := Icc c₁ c₂ ∩ Ioo (x₀ - r / 4) (x₀ + r / 4)
  have hS_nhds : S ∈ 𝓝[Icc c₁ c₂] x₀ :=
    inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith [hr]) (by linarith [hr]))
  suffices hS_cont : Tendsto (fractionalGraphMeanCurvature s u) (𝓝[S] x₀)
      (𝓝 (fractionalGraphMeanCurvature s u x₀)) by
    have h_eq : 𝓝[S] x₀ = 𝓝[Icc c₁ c₂] x₀ := by
      dsimp only [S]
      rw [inter_comm]
      exact nhdsWithin_inter_of_mem (s := Ioo (x₀ - r / 4) (x₀ + r / 4)) (t := Icc c₁ c₂)
        (nhdsWithin_le_nhds (Ioo_mem_nhds (x := x₀) (by linarith [hr]) (by linarith [hr])))
    rwa [h_eq] at hS_cont
  have hsplit_mc : ∀ x ∈ S,
      fractionalGraphMeanCurvature s u x =
        (∫ h in Ioo 0 r, h ^ (-(1 + s)) *
          (fractionalGraphSlope s ((u x - u (x + h)) / h) +
           fractionalGraphSlope s ((u x - u (x - h)) / h))) +
        (∫ y in Ioi (x₀ + r / 2), (Ioi (x + r)).indicator
          (fun y ↦ (y - x) ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x - u y) / (y - x))) y) +
        (∫ y in Iio (x₀ - r / 2), (Iio (x - r)).indicator
          (fun y ↦ (x - y) ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x - u y) / (x - y))) y) := by
    intro x hx
    have hx_sub : x ∈ Ioo (c₁ - r) (c₂ + r) := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hint := integrableOn_fractionalGraphMeanCurvature_integrand hs0 hsη hx_sub hu_meas hu_cd
      ⟨C, hC⟩
    have hIoi_split : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr.le).symm
    unfold fractionalGraphMeanCurvature
    rw [hIoi_split, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi hr.le)),
      integral_Ioc_eq_integral_Ioo]
    have hm1 : Measurable fun h : ℝ ↦
        h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x + h)) / h) :=
      (measurable_id.pow_const _).mul ((continuous_fractionalGraphSlope s).measurable.comp
        ((measurable_const.sub (hu_meas.comp (measurable_const.add measurable_id))).div
          measurable_id))
    have hm2 : Measurable fun h : ℝ ↦
        h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x - h)) / h) :=
      (measurable_id.pow_const _).mul ((continuous_fractionalGraphSlope s).measurable.comp
        ((measurable_const.sub (hu_meas.comp (measurable_const.sub measurable_id))).div
          measurable_id))
    have hint_r : IntegrableOn (fun h : ℝ ↦ h ^ (-(1 + s))) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hr
    have hint1 : IntegrableOn (fun h : ℝ ↦
        h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x + h)) / h)) (Ioi r) := by
      refine (hint_r.const_mul (1 + 1 / (1 + s))).mono' hm1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hr.trans hh) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_fractionalGraphSlope_le hs0 _)
        (Real.rpow_nonneg (hr.trans hh).le _)
    have hint2 : IntegrableOn (fun h : ℝ ↦
        h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x - h)) / h)) (Ioi r) := by
      refine (hint_r.const_mul (1 + 1 / (1 + s))).mono' hm2.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hr.trans hh) _), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_fractionalGraphSlope_le hs0 _)
        (Real.rpow_nonneg (hr.trans hh).le _)
    have hsplit_r : ∫ h in Ioi r, h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u x - u (x + h)) / h) +
         fractionalGraphSlope s ((u x - u (x - h)) / h)) =
        (∫ h in Ioi r, h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x + h)) / h)) +
        (∫ h in Ioi r, h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x - h)) / h)) := by
      simp_rw [mul_add]
      exact integral_add hint1 hint2
    have hplus_eq :
        (∫ h in Ioi r, h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x + h)) / h)) =
          ∫ y in Ioi (x₀ + r / 2), (Ioi (x + r)).indicator
            (fun y ↦ (y - x) ^ (-(1 + s)) *
              fractionalGraphSlope s ((u x - u y) / (y - x))) y := by
      have hpres := measurePreserving_add_left (volume : Measure ℝ) x
      have hemb := (Homeomorph.addLeft x).measurableEmbedding
      have hpre : (x + ·) ⁻¹' Ioi (x + r) = Ioi r := by ext h; simp
      have heq_f : (fun h : ℝ ↦ h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x + h)) / h)) =
          fun h ↦ ((x + h) - x) ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x - u (x + h)) / ((x + h) - x)) := by
        ext h; simp
      rw [← hpre, heq_f,
        hpres.setIntegral_preimage_emb hemb
          (fun y ↦ (y - x) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (y - x)))
          (Ioi (x + r))]
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Ioi (x + r)
      · have hy' : y ∈ Ioi (x₀ + r / 2) := by
          have hy_gt : x + r < y := mem_Ioi.mp hy
          exact mem_Ioi.mpr (by linarith [hx.2.1])
        rw [indicator_of_mem hy, indicator_of_mem hy', indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        by_cases hy' : y ∈ Ioi (x₀ + r / 2)
        · rw [indicator_of_mem hy', indicator_of_notMem hy]
        · rw [indicator_of_notMem hy']
    have hminus_eq :
        (∫ h in Ioi r, h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x - h)) / h)) =
          ∫ y in Iio (x₀ - r / 2), (Iio (x - r)).indicator
            (fun y ↦ (x - y) ^ (-(1 + s)) *
              fractionalGraphSlope s ((u x - u y) / (x - y))) y := by
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv.trans
        (Homeomorph.addLeft x).toMeasurableEquiv
      have hpres : MeasurePreserving e volume volume :=
        (measurePreserving_neg (volume : Measure ℝ)).trans
          (measurePreserving_add_left (volume : Measure ℝ) x)
      have hemb : MeasurableEmbedding e :=
        (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg ℝ).measurableEmbedding
      have he_apply (h : ℝ) : e h = x - h := sub_eq_add_neg x h
      have hpre : e ⁻¹' Iio (x - r) = Ioi r := by
        ext h; simp only [mem_preimage, he_apply, mem_Iio, mem_Ioi]
        exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have heq_f : (fun h : ℝ ↦ h ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u (x - h)) / h)) =
          fun h ↦ (x - e h) ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x - u (e h)) / (x - e h)) := by
        ext h; simp [he_apply]
      rw [← hpre, heq_f,
        hpres.setIntegral_preimage_emb hemb
          (fun y ↦ (x - y) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (x - y)))
          (Iio (x - r))]
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ Iio (x - r)
      · have hy' : y ∈ Iio (x₀ - r / 2) := by
          have hy_lt : y < x - r := mem_Iio.mp hy
          exact mem_Iio.mpr (by linarith [hx.2.2])
        rw [indicator_of_mem hy, indicator_of_mem hy', indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        by_cases hy' : y ∈ Iio (x₀ - r / 2)
        · rw [indicator_of_mem hy', indicator_of_notMem hy]
        · rw [indicator_of_notMem hy']
    rw [hsplit_r, hplus_eq, hminus_eq, add_assoc]
  have hx₀_mem : x₀ ∈ S := ⟨hx₀, ⟨by linarith, by linarith⟩⟩
  rw [tendsto_congr' (eventuallyEq_of_mem self_mem_nhdsWithin hsplit_mc), hsplit_mc x₀ hx₀_mem]
  have hu_at : ContinuousAt u x₀ :=
    (hu_cd.continuousOn.continuousWithinAt ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩).continuousAt
      (Icc_mem_nhds (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  refine (Tendsto.add (Tendsto.add ?_ ?_) ?_)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun h : ℝ ↦ (2 * (C : ℝ)) * h ^ (η - 1 - s)) ?_ ?_
      (((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < η - 1 - s)).1.mono_set Ioo_subset_Ioc_self).const_mul (2 * (C : ℝ))) ?_
    · exact Eventually.of_forall fun x ↦ (measurable_slope_integrand hu_meas x).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
      have hh0 : 0 < h := hh.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0 _)]
      have hxIcc : x ∈ Icc (c₁ - r) (c₂ + r) := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      have hxh : x + h ∈ Icc (c₁ - r) (c₂ + r) :=
        ⟨by linarith [hx.1.1, hh.1], by linarith [hx.1.2, hh.2]⟩
      have hxmh : x - h ∈ Icc (c₁ - r) (c₂ + r) :=
        ⟨by linarith [hx.1.1, hh.2], by linarith [hx.1.2, hh.1]⟩
      have hb := slope_sum_c1alpha_bound hs0 (hs0.trans hsη) hu_cd hC x hxIcc h hh0 hxh hxmh
      calc
        h ^ (-(1 + s)) * |fractionalGraphSlope s ((u x - u (x + h)) / h) +
            fractionalGraphSlope s ((u x - u (x - h)) / h)|
            ≤ h ^ (-(1 + s)) * (2 * (C : ℝ) * h ^ η) :=
              mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh0.le _)
        _ = 2 * (C : ℝ) * h ^ (η - 1 - s) := by
              rw [mul_comm (h ^ (-(1 + s))), mul_assoc, ← Real.rpow_add hh0]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
      have hh0 : 0 < h := hh.1
      have hup_at : ContinuousAt (fun x ↦ u (x + h)) x₀ := by
        have hmem : x₀ + h ∈ Ioo (c₁ - r) (c₂ + r) :=
          ⟨by linarith [hx₀.1, hh.1], by linarith [hx₀.2, hh.2]⟩
        exact ContinuousAt.comp (g := u) (f := fun x : ℝ ↦ x + h)
          ((hu_cd.continuousOn.continuousWithinAt (Ioo_subset_Icc_self hmem)).continuousAt
            (Icc_mem_nhds hmem.1 hmem.2))
          (continuousAt_id.add continuousAt_const)
      have hum_at : ContinuousAt (fun x ↦ u (x - h)) x₀ := by
        have hmem : x₀ - h ∈ Ioo (c₁ - r) (c₂ + r) :=
          ⟨by linarith [hx₀.1, hh.2], by linarith [hx₀.2, hh.1]⟩
        exact ContinuousAt.comp (g := u) (f := fun x : ℝ ↦ x - h)
          ((hu_cd.continuousOn.continuousWithinAt (Ioo_subset_Icc_self hmem)).continuousAt
            (Icc_mem_nhds hmem.1 hmem.2))
          (continuousAt_id.sub continuousAt_const)
      have hc1 : ContinuousAt (fun x ↦ fractionalGraphSlope s ((u x - u (x + h)) / h)) x₀ :=
        (continuous_fractionalGraphSlope s).continuousAt.comp
          ((hu_at.sub hup_at).div_const h)
      have hc2 : ContinuousAt (fun x ↦ fractionalGraphSlope s ((u x - u (x - h)) / h)) x₀ :=
        (continuous_fractionalGraphSlope s).continuousAt.comp
          ((hu_at.sub hum_at).div_const h)
      exact (continuousAt_const.mul (hc1.add hc2)).tendsto.mono_left nhdsWithin_le_nhds
  · let dom2 : ℝ → ℝ := fun y ↦ (1 + 1 / (1 + s)) * (y - (x₀ + r / 4)) ^ (-(1 + s))
    have hdom2_int : IntegrableOn dom2 (Ioi (x₀ + r / 2)) := by
      have hpres := measurePreserving_add_left (volume : Measure ℝ) (x₀ + r / 4)
      have hemb := (Homeomorph.addLeft (x₀ + r / 4)).measurableEmbedding
      have hpre : (fun x : ℝ ↦ x₀ + r / 4 + x) ⁻¹' Ioi (x₀ + r / 2) = Ioi (r / 4) := by
        ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro <;> linarith
      have heq : (dom2 ∘ fun x : ℝ ↦ x₀ + r / 4 + x) =
          fun t : ℝ ↦ (1 + 1 / (1 + s)) * t ^ (-(1 + s)) := by
        ext t; simp [dom2]
      rw [← hpres.integrableOn_comp_preimage hemb, hpre, heq]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith [hs0] : -(1 + s) < -1)
        (by positivity)).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence dom2 ?_ ?_ hdom2_int ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hm : Measurable fun y : ℝ ↦
          (y - x) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (y - x)) :=
        ((measurable_id.sub measurable_const).pow_const _).mul
          ((continuous_fractionalGraphSlope s).measurable.comp
            ((measurable_const.sub hu_meas).div (measurable_id.sub measurable_const)))
      exact (hm.indicator measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_gt : x₀ + r / 2 < y := mem_Ioi.mp hy
      have hy0_pos : 0 < y - (x₀ + r / 4) := by linarith
      by_cases hyx : y ∈ Ioi (x + r)
      · rw [indicator_of_mem hyx, Real.norm_eq_abs, abs_mul]
        have hyx_gt : x + r < y := mem_Ioi.mp hyx
        have hyx_pos : 0 < y - x := by linarith
        have hyx_ge : y - (x₀ + r / 4) ≤ y - x := by linarith [hx.2.2]
        rw [abs_of_pos (Real.rpow_pos_of_pos hyx_pos _)]
        calc
          (y - x) ^ (-(1 + s)) * |fractionalGraphSlope s ((u x - u y) / (y - x))|
              ≤ (y - x) ^ (-(1 + s)) * (1 + 1 / (1 + s)) :=
                mul_le_mul_of_nonneg_left (abs_fractionalGraphSlope_le hs0 _)
                  (Real.rpow_nonneg hyx_pos.le _)
          _ ≤ (y - (x₀ + r / 4)) ^ (-(1 + s)) * (1 + 1 / (1 + s)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hy0_pos hyx_ge (by linarith [hs0] : -(1 + s) ≤ 0))
                  (by positivity)
          _ = dom2 y := by simp [dom2, mul_comm]
      · rw [indicator_of_notMem hyx, norm_zero]
        dsimp only [dom2]; positivity
    · have hne_ae : ∀ᵐ y ∂(volume.restrict (Ioi (x₀ + r / 2))), y ≠ x₀ + r := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (x₀ + r))] with y hy _
        exact hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne_ae] with y hy hyne
      have hy_gt : x₀ + r / 2 < y := mem_Ioi.mp hy
      have hyx₀_pos : 0 < y - x₀ := by linarith
      have hcont_val : ContinuousAt (fun x ↦
          (y - x) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (y - x))) x₀ := by
        have h1 : ContinuousAt (fun x ↦ (y - x) ^ (-(1 + s))) x₀ :=
          ((continuous_const.sub continuous_id).continuousAt).rpow_const
            (Or.inl hyx₀_pos.ne')
        have h2 : ContinuousAt (fun x ↦ fractionalGraphSlope s ((u x - u y) / (y - x))) x₀ :=
          (continuous_fractionalGraphSlope s).continuousAt.comp
            ((hu_at.sub continuousAt_const).div (continuous_const.sub continuous_id).continuousAt
              hyx₀_pos.ne')
        exact h1.mul h2
      rcases lt_or_gt_of_ne hyne with hlt | hgt
      · have hev : ∀ᶠ x in 𝓝[S] x₀, x ∈ Ioi (y - r) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        refine tendsto_const_nhds.congr' (hev.mono fun x hx' ↦ ?_)
        have hx'_gt : y - r < x := mem_Ioi.mp hx'
        dsimp only
        rw [indicator_of_notMem (fun hmem ↦ by have := mem_Ioi.mp hmem; linarith),
          indicator_of_notMem (fun hmem ↦ by have := mem_Ioi.mp hmem; linarith)]
      · have hev : ∀ᶠ x in 𝓝[S] x₀, x ∈ Iio (y - r) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
        have hval : (Ioi (x₀ + r)).indicator (fun y' ↦ (y' - x₀) ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x₀ - u y') / (y' - x₀))) y =
            (y - x₀) ^ (-(1 + s)) * fractionalGraphSlope s ((u x₀ - u y) / (y - x₀)) :=
          indicator_of_mem hgt _
        rw [hval]
        refine (hcont_val.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun x hx' ↦ ?_)
        have hx'_lt : x < y - r := mem_Iio.mp hx'
        dsimp only
        rw [indicator_of_mem (mem_Ioi.mpr (by linarith))]
  · let dom3 : ℝ → ℝ := fun y ↦ (1 + 1 / (1 + s)) * ((x₀ - r / 4) - y) ^ (-(1 + s))
    have hdom3_int : IntegrableOn dom3 (Iio (x₀ - r / 2)) := by
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv.trans
        (Homeomorph.addLeft (x₀ - r / 4)).toMeasurableEquiv
      have hpres : MeasurePreserving e volume volume :=
        (measurePreserving_neg (volume : Measure ℝ)).trans
          (measurePreserving_add_left (volume : Measure ℝ) (x₀ - r / 4))
      have hemb : MeasurableEmbedding e :=
        (Homeomorph.addLeft (x₀ - r / 4)).measurableEmbedding.comp
          (Homeomorph.neg ℝ).measurableEmbedding
      have he_apply (t : ℝ) : e t = (x₀ - r / 4) - t := sub_eq_add_neg _ _
      have hpre : (e : ℝ → ℝ) ⁻¹' Iio (x₀ - r / 2) = Ioi (r / 4) := by
        ext t; simp only [mem_preimage, he_apply, mem_Iio, mem_Ioi]
        exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have heq : (dom3 ∘ e) = fun t : ℝ ↦ (1 + 1 / (1 + s)) * t ^ (-(1 + s)) := by
        ext t; simp [dom3, he_apply]
      rw [← hpres.integrableOn_comp_preimage hemb, hpre, heq]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith [hs0] : -(1 + s) < -1)
        (by positivity)).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence dom3 ?_ ?_ hdom3_int ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have hm : Measurable fun y : ℝ ↦
          (x - y) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (x - y)) :=
        ((measurable_const.sub measurable_id).pow_const _).mul
          ((continuous_fractionalGraphSlope s).measurable.comp
            ((measurable_const.sub hu_meas).div (measurable_const.sub measurable_id)))
      exact (hm.indicator measurableSet_Iio).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      have hy_lt : y < x₀ - r / 2 := mem_Iio.mp hy
      have hy0_pos : 0 < (x₀ - r / 4) - y := by linarith
      by_cases hyx : y ∈ Iio (x - r)
      · rw [indicator_of_mem hyx, Real.norm_eq_abs, abs_mul]
        have hyx_lt : y < x - r := mem_Iio.mp hyx
        have hyx_pos : 0 < x - y := by linarith
        have hyx_ge : (x₀ - r / 4) - y ≤ x - y := by linarith [hx.2.1]
        rw [abs_of_pos (Real.rpow_pos_of_pos hyx_pos _)]
        calc
          (x - y) ^ (-(1 + s)) * |fractionalGraphSlope s ((u x - u y) / (x - y))|
              ≤ (x - y) ^ (-(1 + s)) * (1 + 1 / (1 + s)) :=
                mul_le_mul_of_nonneg_left (abs_fractionalGraphSlope_le hs0 _)
                  (Real.rpow_nonneg hyx_pos.le _)
          _ ≤ ((x₀ - r / 4) - y) ^ (-(1 + s)) * (1 + 1 / (1 + s)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hy0_pos hyx_ge (by linarith [hs0] : -(1 + s) ≤ 0))
                  (by positivity)
          _ = dom3 y := by simp [dom3, mul_comm]
      · rw [indicator_of_notMem hyx, norm_zero]
        dsimp only [dom3]; positivity
    · have hne_ae : ∀ᵐ y ∂(volume.restrict (Iio (x₀ - r / 2))), y ≠ x₀ - r := by
        rw [ae_restrict_iff' measurableSet_Iio]
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (x₀ - r))] with y hy _
        exact hy
      filter_upwards [ae_restrict_mem measurableSet_Iio, hne_ae] with y hy hyne
      have hy_lt : y < x₀ - r / 2 := mem_Iio.mp hy
      have hyx₀_pos : 0 < x₀ - y := by linarith
      have hcont_val : ContinuousAt (fun x ↦
          (x - y) ^ (-(1 + s)) * fractionalGraphSlope s ((u x - u y) / (x - y))) x₀ := by
        have h1 : ContinuousAt (fun x ↦ (x - y) ^ (-(1 + s))) x₀ :=
          ((continuous_id.sub continuous_const).continuousAt).rpow_const
            (Or.inl hyx₀_pos.ne')
        have h2 : ContinuousAt (fun x ↦ fractionalGraphSlope s ((u x - u y) / (x - y))) x₀ :=
          (continuous_fractionalGraphSlope s).continuousAt.comp
            ((hu_at.sub continuousAt_const).div (continuous_id.sub continuous_const).continuousAt
              hyx₀_pos.ne')
        exact h1.mul h2
      rcases lt_or_gt_of_ne hyne with hlt | hgt
      · have hev : ∀ᶠ x in 𝓝[S] x₀, x ∈ Ioi (y + r) :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        have hval : (Iio (x₀ - r)).indicator (fun y' ↦ (x₀ - y') ^ (-(1 + s)) *
            fractionalGraphSlope s ((u x₀ - u y') / (x₀ - y'))) y =
            (x₀ - y) ^ (-(1 + s)) * fractionalGraphSlope s ((u x₀ - u y) / (x₀ - y)) :=
          indicator_of_mem hlt _
        rw [hval]
        refine (hcont_val.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun x hx' ↦ ?_)
        have hx'_gt : y + r < x := mem_Ioi.mp hx'
        dsimp only
        rw [indicator_of_mem (mem_Iio.mpr (by linarith))]
      · have hev : ∀ᶠ x in 𝓝[S] x₀, x ∈ Iio (y + r) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
        refine tendsto_const_nhds.congr' (hev.mono fun x hx' ↦ ?_)
        have hx'_lt : x < y + r := mem_Iio.mp hx'
        dsimp only
        rw [indicator_of_notMem (fun hmem ↦ by have := mem_Iio.mp hmem; linarith),
          indicator_of_notMem (fun hmem ↦ by have := mem_Iio.mp hmem; linarith)]

/-- **Strong maximum principle for nonlocal graph mean curvature**: if `u₁ ≤ u₂` everywhere,
`u₁ a = u₂ a`, and `u₁ < u₂` on a nonempty open interval `(c, d)`, then
`fractionalGraphMeanCurvature s u₂ a < fractionalGraphMeanCurvature s u₁ a`. -/
theorem fractionalGraphMeanCurvature_lt_of_le_of_lt {s a c d : ℝ}
    (hcd : c < d) {u₁ u₂ : ℝ → ℝ} (hle : ∀ x : ℝ, u₁ x ≤ u₂ x) (ha : u₁ a = u₂ a)
    (hlt : ∀ x ∈ Ioo c d, u₁ x < u₂ x)
    (hint₁ : IntegrableOn (fun h : ℝ ↦
      h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u₁ a - u₁ (a + h)) / h) +
         fractionalGraphSlope s ((u₁ a - u₁ (a - h)) / h))) (Ioi (0 : ℝ)))
    (hint₂ : IntegrableOn (fun h : ℝ ↦
      h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u₂ a - u₂ (a + h)) / h) +
         fractionalGraphSlope s ((u₂ a - u₂ (a - h)) / h))) (Ioi (0 : ℝ))) :
    fractionalGraphMeanCurvature s u₂ a < fractionalGraphMeanCurvature s u₁ a := by
  let f₁ : ℝ → ℝ := fun h ↦ h ^ (-(1 + s)) *
    (fractionalGraphSlope s ((u₁ a - u₁ (a + h)) / h) +
     fractionalGraphSlope s ((u₁ a - u₁ (a - h)) / h))
  let f₂ : ℝ → ℝ := fun h ↦ h ^ (-(1 + s)) *
    (fractionalGraphSlope s ((u₂ a - u₂ (a + h)) / h) +
     fractionalGraphSlope s ((u₂ a - u₂ (a - h)) / h))
  have hpt : ∀ h ∈ Ioi (0 : ℝ), f₂ h ≤ f₁ h := by
    intro h hh
    have hh0 : 0 < h := hh
    dsimp only [f₁, f₂]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.rpow_nonneg hh0.le _)
    · exact strictMono_fractionalGraphSlope.monotone
        (div_le_div_of_nonneg_right (by linarith [ha, hle (a + h)]) hh0.le)
    · exact strictMono_fractionalGraphSlope.monotone
        (div_le_div_of_nonneg_right (by linarith [ha, hle (a - h)]) hh0.le)
  have hex_Ioo : ∃ h₁ h₂ : ℝ, 0 ≤ h₁ ∧ h₁ < h₂ ∧ ∀ h ∈ Ioo h₁ h₂, f₂ h < f₁ h := by
    let m : ℝ := (c + d) / 2
    rcases le_or_gt a m with ham | ham
    · refine ⟨m - a, d - a, sub_nonneg.mpr ham, sub_lt_sub_right (by dsimp only [m]; linarith) a,
        fun h hh ↦ ?_⟩
      have hh0 : 0 < h := lt_of_le_of_lt (sub_nonneg.mpr ham) hh.1
      have hmem : a + h ∈ Ioo c d :=
        ⟨by dsimp only [m] at hh; linarith [hh.1], by linarith [hh.2]⟩
      dsimp only [f₁, f₂]
      refine mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le ?_ ?_) (Real.rpow_pos_of_pos hh0 _)
      · exact strictMono_fractionalGraphSlope
          (div_lt_div_of_pos_right (by linarith [ha, hlt (a + h) hmem]) hh0)
      · exact strictMono_fractionalGraphSlope.monotone
          (div_le_div_of_nonneg_right (by linarith [ha, hle (a - h)]) hh0.le)
    · refine ⟨a - m, a - c, sub_nonneg.mpr ham.le, sub_lt_sub_left (by dsimp only [m]; linarith) a,
        fun h hh ↦ ?_⟩
      have hh0 : 0 < h := lt_of_le_of_lt (sub_nonneg.mpr ham.le) hh.1
      have hmem : a - h ∈ Ioo c d :=
        ⟨by linarith [hh.2], by dsimp only [m] at hh; linarith [hh.1]⟩
      dsimp only [f₁, f₂]
      refine mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt ?_ ?_) (Real.rpow_pos_of_pos hh0 _)
      · exact strictMono_fractionalGraphSlope.monotone
          (div_le_div_of_nonneg_right (by linarith [ha, hle (a + h)]) hh0.le)
      · exact strictMono_fractionalGraphSlope
          (div_lt_div_of_pos_right (by linarith [ha, hlt (a - h) hmem]) hh0)
  obtain ⟨h₁, h₂, hh₁, hh₁₂, hstrict⟩ := hex_Ioo
  have hsub_int : IntegrableOn (fun h ↦ f₁ h - f₂ h) (Ioi (0 : ℝ)) := hint₁.sub hint₂
  have hpos : 0 < ∫ h in Ioi (0 : ℝ), (f₁ h - f₂ h) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh ↦ sub_nonneg.mpr (hpt h hh))
      hsub_int]
    have hsub_supp : Ioo h₁ h₂ ⊆ Function.support (fun h ↦ f₁ h - f₂ h) ∩ Ioi (0 : ℝ) := by
      intro h hh
      have hh0 : 0 < h := lt_of_le_of_lt hh₁ hh.1
      exact ⟨Function.mem_support.2 (sub_ne_zero.2 (hstrict h hh).ne'), hh0⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.mpr hh₁₂)
  unfold fractionalGraphMeanCurvature
  rw [integral_sub hint₁ hint₂] at hpos
  exact sub_pos.mp hpos

end FoldedMeanCurvature

end MeasureTheory

end
