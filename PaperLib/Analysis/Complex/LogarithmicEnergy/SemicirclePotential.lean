/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicEnergy.Basic
public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance

/-!
# Semicircle Excess Effective Potential and Equilibrium Logarithmic Potential

The excess effective potential $\mathfrak{v}_{\mathrm{sc}}$ outside $[-2, 2]$, the logarithmic
potential $\mathfrak{u}_\sigma$ of the standard Wigner semicircle law $\sigma$ of mean $0$ and
variance $1$, the equilibrium identity $x^2 / 2 + 2\,\mathfrak{u}_\sigma(x) = 1 +
\mathfrak{v}_{\mathrm{sc}}(x)$, and the exact equilibrium logarithmic and penalized energies
$\mathfrak{E}_{\mathbb{R}}(\sigma) = 1/4$ and $\mathfrak{F}_{\mathbb{R}}(\sigma) = 3/4$.

## Main declarations

* `PaperLib.MeasureTheory.semicircleExcessPotential`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_def`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_eq_zero_of_abs_le_two`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_eq_intervalIntegral_of_two_lt_abs`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_nonneg`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_pos_of_two_lt_abs`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_even`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_eq_of_two_le`,
  `PaperLib.MeasureTheory.semicircleExcessPotential_eq_of_two_le_abs`,
  `PaperLib.MeasureTheory.continuous_semicircleExcessPotential`
* `PaperLib.MeasureTheory.secondMoment_semicircleReal_zero_one`,
  `PaperLib.MeasureTheory.half_sq_add_two_mul_logPotential_semicircle`,
  `PaperLib.MeasureTheory.logPotential_semicircle_eq_of_abs_le_two`,
  `PaperLib.MeasureTheory.logEnergyReal_semicircleReal_zero_one`,
  `PaperLib.MeasureTheory.penalizedLogEnergyRReal_semicircleReal_zero_one`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.MeasureTheory

/-! ### Part 1: Semicircle excess potential $\mathfrak{v}_{\mathrm{sc}}$ -/

/-- The semicircle excess effective potential
$\mathfrak{v}_{\mathrm{sc}}(x) = \mathbf{1}_{|x| > 2} \int_2^{|x|} \sqrt{r^2 - 4}\,dr$. -/
noncomputable def semicircleExcessPotential (x : ℝ) : ℝ :=
  if 2 < |x| then ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4) else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.semicircleExcessPotential`. -/
theorem semicircleExcessPotential_def (x : ℝ) :
    semicircleExcessPotential x =
      if 2 < |x| then ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4) else 0 := by rfl

/-- Inside `[-2, 2]`, `PaperLib.MeasureTheory.semicircleExcessPotential` vanishes. -/
@[simp, grind =]
theorem semicircleExcessPotential_eq_zero_of_abs_le_two {x : ℝ} (hx : |x| ≤ 2) :
    semicircleExcessPotential x = 0 := by
  rw [semicircleExcessPotential_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_le.mpr h)

/-- Outside `[-2, 2]`, `PaperLib.MeasureTheory.semicircleExcessPotential` is given by the interval
integral $\int_2^{|x|} \sqrt{r^2 - 4}\,dr$. -/
theorem semicircleExcessPotential_eq_intervalIntegral_of_two_lt_abs {x : ℝ} (hx : 2 < |x|) :
    semicircleExcessPotential x = ∫ r in (2 : ℝ)..|x|, Real.sqrt (r ^ 2 - 4) := by
  rw [semicircleExcessPotential_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `PaperLib.MeasureTheory.semicircleExcessPotential` is everywhere nonnegative. -/
theorem semicircleExcessPotential_nonneg (x : ℝ) : 0 ≤ semicircleExcessPotential x := by
  rw [semicircleExcessPotential_def]
  split_ifs with hx
  · exact intervalIntegral.integral_nonneg hx.le fun _ _ ↦ Real.sqrt_nonneg _
  · exact le_rfl

/-- Strictly outside `[-2, 2]`, `PaperLib.MeasureTheory.semicircleExcessPotential` is strictly
positive. -/
theorem semicircleExcessPotential_pos_of_two_lt_abs {x : ℝ} (hx : 2 < |x|) :
    0 < semicircleExcessPotential x := by
  rw [semicircleExcessPotential_eq_intervalIntegral_of_two_lt_abs hx]
  refine intervalIntegral.integral_pos hx (by fun_prop) (fun r _ ↦ Real.sqrt_nonneg _) ?_
  refine ⟨(2 + |x|) / 2, ⟨by linarith, by linarith⟩, Real.sqrt_pos.mpr ?_⟩
  nlinarith

/-- `PaperLib.MeasureTheory.semicircleExcessPotential` is an even function. -/
@[simp, grind =]
theorem semicircleExcessPotential_even (x : ℝ) :
    semicircleExcessPotential (-x) = semicircleExcessPotential x := by
  simp only [semicircleExcessPotential_def, abs_neg]

private noncomputable def semicircleExcessPrimitive (r : ℝ) : ℝ :=
  (r / 2) * Real.sqrt (r ^ 2 - 4) - 2 * Real.log ((r + Real.sqrt (r ^ 2 - 4)) / 2)

private lemma hasDerivAt_semicircleExcessPrimitive {r : ℝ} (hr : 2 < r) :
    HasDerivAt semicircleExcessPrimitive (Real.sqrt (r ^ 2 - 4)) r := by
  have hsub_pos : 0 < r ^ 2 - 4 := by nlinarith
  have hs_pos : 0 < Real.sqrt (r ^ 2 - 4) := Real.sqrt_pos.mpr hsub_pos
  have hs_sq : Real.sqrt (r ^ 2 - 4) ^ 2 = r ^ 2 - 4 := Real.sq_sqrt hsub_pos.le
  have hsum_pos : 0 < (r + Real.sqrt (r ^ 2 - 4)) / 2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 4) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 4))
      (1 / (2 * Real.sqrt (r ^ 2 - 4)) * (2 * r)) r :=
    (Real.hasDerivAt_sqrt hsub_pos.ne').comp r h1
  have h3_raw : HasDerivAt (fun t : ℝ ↦ (t / 2) * Real.sqrt (t ^ 2 - 4))
      ((1 / 2) * Real.sqrt (r ^ 2 - 4) +
        (r / 2) * (1 / (2 * Real.sqrt (r ^ 2 - 4)) * (2 * r))) r := by
    convert ((hasDerivAt_id r).div_const (2 : ℝ)).mul h2 using 1
    · ext t; simp [Pi.mul_apply]
    · simp
  have h4 : HasDerivAt (fun t : ℝ ↦ (t + Real.sqrt (t ^ 2 - 4)) / 2)
      ((1 + 1 / (2 * Real.sqrt (r ^ 2 - 4)) * (2 * r)) / 2) r :=
    ((hasDerivAt_id r).add h2).div_const (2 : ℝ)
  have h5 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log ((t + Real.sqrt (t ^ 2 - 4)) / 2))
      (2 * (((1 + 1 / (2 * Real.sqrt (r ^ 2 - 4)) * (2 * r)) / 2) /
        ((r + Real.sqrt (r ^ 2 - 4)) / 2))) r :=
    (h4.log hsum_pos.ne').const_mul (2 : ℝ)
  convert h3_raw.sub h5 using 1
  · rfl
  · have hne_sum : r + Real.sqrt (r ^ 2 - 4) ≠ 0 := by linarith
    have hs_ne : Real.sqrt (r ^ 2 - 4) ≠ 0 := hs_pos.ne'
    field_simp
    rw [show Real.sqrt (r ^ 2 - 4) ^ 2 = r ^ 2 - 4 from hs_sq]
    ring

/-- Closed-form evaluation of `PaperLib.MeasureTheory.semicircleExcessPotential` for `2 ≤ x`. -/
theorem semicircleExcessPotential_eq_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    semicircleExcessPotential x =
      (x / 2) * Real.sqrt (x ^ 2 - 4) - 2 * Real.log ((x + Real.sqrt (x ^ 2 - 4)) / 2) := by
  change semicircleExcessPotential x = semicircleExcessPrimitive x
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [semicircleExcessPotential_eq_zero_of_abs_le_two (by norm_num)]
    norm_num [semicircleExcessPrimitive]
  · have habs : 2 < |x| := by rwa [abs_of_pos (by linarith)]
    rw [semicircleExcessPotential_eq_intervalIntegral_of_two_lt_abs habs,
      abs_of_pos (by linarith)]
    have hcont : ContinuousOn semicircleExcessPrimitive (Icc (2 : ℝ) x) := by
      unfold semicircleExcessPrimitive
      fun_prop (disch := intro r hr; exact ne_of_gt (by
        have := Real.sqrt_nonneg (r ^ 2 - 4); linarith [hr.1]))
    have hderiv : ∀ r ∈ Ioo (2 : ℝ) x,
        HasDerivAt semicircleExcessPrimitive (Real.sqrt (r ^ 2 - 4)) r :=
      fun r hr ↦ hasDerivAt_semicircleExcessPrimitive hr.1
    have hint : IntervalIntegrable (fun r : ℝ ↦ Real.sqrt (r ^ 2 - 4)) volume 2 x :=
      (by fun_prop : Continuous fun r : ℝ ↦ Real.sqrt (r ^ 2 - 4)).intervalIntegrable 2 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont hderiv hint]
    have h2 : semicircleExcessPrimitive 2 = 0 := by norm_num [semicircleExcessPrimitive]
    linarith

/-- Closed-form evaluation of `PaperLib.MeasureTheory.semicircleExcessPotential` for `2 ≤ |x|`. -/
theorem semicircleExcessPotential_eq_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) :
    semicircleExcessPotential x =
      (|x| / 2) * Real.sqrt (x ^ 2 - 4) - 2 * Real.log ((|x| + Real.sqrt (x ^ 2 - 4)) / 2) := by
  have h1 : semicircleExcessPotential x = semicircleExcessPotential |x| := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
    · rw [abs_of_nonpos hx0, semicircleExcessPotential_even]
  rw [h1, semicircleExcessPotential_eq_of_two_le hx, sq_abs]

/-- `PaperLib.MeasureTheory.semicircleExcessPotential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_semicircleExcessPotential : Continuous semicircleExcessPotential := by
  have hcont_prim : ContinuousOn semicircleExcessPrimitive (Ici (2 : ℝ)) := by
    unfold semicircleExcessPrimitive
    fun_prop (disch := intro r hr; exact ne_of_gt (by
      have := Real.sqrt_nonneg (r ^ 2 - 4); linarith [show (2 : ℝ) ≤ r from hr]))
  have heq : semicircleExcessPotential = fun x : ℝ ↦ semicircleExcessPrimitive (max |x| 2) := by
    ext x
    rcases le_total |x| 2 with hx | hx
    · rw [semicircleExcessPotential_eq_zero_of_abs_le_two hx, max_eq_right hx]
      norm_num [semicircleExcessPrimitive]
    · rw [semicircleExcessPotential_eq_of_two_le_abs hx, max_eq_left hx,
        semicircleExcessPrimitive, sq_abs]
  rw [heq]
  exact hcont_prim.comp_continuous (continuous_abs.max continuous_const) fun x ↦ le_max_right _ _

/-! ### Part 2: Logarithmic potential and semicircle equilibrium values -/

/-- The standard semicircle law `TauCeti.Probability.semicircleReal 0 1` has second moment `1`. -/
theorem secondMoment_semicircleReal_zero_one :
    secondMoment (TauCeti.Probability.semicircleReal 0 1) = 1 := by
  have hvar := TauCeti.Probability.variance_id_semicircleReal 0 1
  have hmean := TauCeti.Probability.integral_id_semicircleReal 0 1
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.semicircleReal 0 1) :=
    TauCeti.Probability.integrable_pow_semicircleReal 0 1 2
  have hmem : MemLp (id : ℝ → ℝ) 2 (TauCeti.Probability.semicircleReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint2
  rw [ProbabilityTheory.variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, id_eq, hmean, NNReal.coe_one] at hvar
  norm_num at hvar
  rw [secondMoment_def]
  simpa only [Real.norm_eq_abs, sq_abs] using hvar

private lemma semicircleReal_zero_one_le_smul_volume :
    TauCeti.Probability.semicircleReal 0 1 ≤ ENNReal.ofReal (Real.pi⁻¹) • volume := by
  refine le_ofReal_smul_volume_of_withDensity
    (TauCeti.Probability.semicircleReal_eq_withDensity 0 zero_lt_one) (.of_forall fun x ↦ ?_)
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsqrt_le : Real.sqrt (4 - x ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2) ≤ (2 * Real.pi)⁻¹ * 2 := by gcongr
    _ = Real.pi⁻¹ := by field_simp

private lemma integral_semicircleReal_zero_one_eq_trig {f : ℝ → ℝ} (hf : Measurable f)
    (hf_int : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2 * f (2 * Real.cos θ))
      volume 0 (2 * Real.pi)) :
    ∫ y : ℝ, f y ∂(TauCeti.Probability.semicircleReal 0 1) =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * f (2 * Real.cos θ) := by
  rw [TauCeti.Probability.semicircleReal_def,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
  simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_add, smul_eq_mul]
  have hsub1 : ∫ u in (-1 : ℝ)..1, Real.sqrt (1 - u ^ 2) * f (2 * u) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (2 * Real.cos θ) := by
    have himg : Real.cos '' Ioo 0 Real.pi = Ioo (-1 : ℝ) 1 := by
      ext u; simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨θ, hθ, h⟩ ↦ h ▸ Real.mapsTo_cos_Ioo hθ,
        fun hu ↦ ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩,
          Real.cos_arccos hu.1.le hu.2.le⟩⟩
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := Real.cos) (f' := fun θ : ℝ ↦ -Real.sin θ)
      (g := fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) * f (2 * u)) measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self)
    rw [himg] at hjac
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hjac]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩
    have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_right, Real.sqrt_sq hsin_nn]
    rw [smul_eq_mul, abs_neg, abs_of_nonneg hsin_nn, hsqrt]; ring
  have hsub2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * f (2 * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (2 * Real.cos θ) := by
    have hpi1 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hpi2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have hmem : Real.pi ∈ uIcc (0 : ℝ) (2 * Real.pi) :=
      ⟨by simp [hpi1, hpi2.trans' hpi1], by simp [hpi2]⟩
    have hint1 := hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
    have hint2 := hf_int.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hrefl : ∫ θ in Real.pi..(2 * Real.pi), Real.sin θ ^ 2 * f (2 * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 * f (2 * Real.cos θ) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ Real.sin θ ^ 2 * f (2 * Real.cos θ)) (2 * Real.pi)
        (a := 0) (b := Real.pi)
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub]; ring
    linarith
  rw [hsub1, hsub2]; ring

private lemma integral_cos_nat_mul_zero_two_pi {m : ℕ} (hm : 0 < m) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) / (m : ℝ))
        (Real.cos ((m : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    convert ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1).div_const (m : ℝ) using 1
    · ext t; rfl
    · field_simp
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h2m : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  simp [h2m]

private lemma integral_cos_two_mul_cos_nat_zero_two_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.cos ((m : ℝ) * θ) =
      if m = 2 then Real.pi else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos (2 * θ) * Real.cos ((m : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
        Real.cos ((Int.natAbs ((m : ℤ) - 2) : ℝ) * θ)) := by
    intro θ
    have h1 := Real.cos_add_cos (((m + 2 : ℕ) : ℝ) * θ) (((m : ℝ) - 2) * θ)
    have ha1 : (((m + 2 : ℕ) : ℝ) * θ + ((m : ℝ) - 2) * θ) / 2 = (m : ℝ) * θ := by push_cast; ring
    have ha2 : (((m + 2 : ℕ) : ℝ) * θ - ((m : ℝ) - 2) * θ) / 2 = 2 * θ := by push_cast; ring
    rw [ha1, ha2] at h1
    have habs : Real.cos (((m : ℝ) - 2) * θ) =
        Real.cos ((Int.natAbs ((m : ℤ) - 2) : ℝ) * θ) := by
      rcases le_total 2 m with hm2 | hm2
      · have hcast : (Int.natAbs ((m : ℤ) - 2) : ℝ) = (m : ℝ) - 2 := by
          have : Int.natAbs ((m : ℤ) - 2) = m - 2 := by omega
          rw [this, Nat.cast_sub hm2]; simp
        rw [hcast]
      · have hcast : (Int.natAbs ((m : ℤ) - 2) : ℝ) = 2 - (m : ℝ) := by
          have : Int.natAbs ((m : ℤ) - 2) = 2 - m := by omega
          rw [this, Nat.cast_sub hm2]; simp
        rw [hcast, show (2 - (m : ℝ)) * θ = -(((m : ℝ) - 2) * θ) by ring, Real.cos_neg]
    rw [← habs]; linarith
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((m + 2 : ℕ) : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (((m + 2 : ℕ) : ℝ) * θ)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((Int.natAbs ((m : ℤ) - 2) : ℝ) * θ))
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Real.cos ((Int.natAbs ((m : ℤ) - 2) : ℝ) * θ)).intervalIntegrable _ _
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    integral_cos_nat_mul_zero_two_pi (by omega)]
  by_cases hm2 : m = 2
  · subst hm2
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm2, integral_cos_nat_mul_zero_two_pi (by omega)]
    ring

private lemma integral_cos_two_mul_sin_nat_zero_two_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ) = 0 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ)) (2 * Real.pi)
    (a := 0) (b := 2 * Real.pi)
  rw [sub_zero, sub_self] at hcomp
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (2 * (2 * Real.pi - θ)) * Real.sin ((m : ℝ) * (2 * Real.pi - θ)) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcos : Real.cos (2 * (2 * Real.pi - θ)) = Real.cos (2 * θ) := by
      rw [show 2 * (2 * Real.pi - θ) = (2 * Real.pi - 2 * θ) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_two_pi_sub]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi - θ)) = -Real.sin ((m : ℝ) * θ) := by
      rw [show (m : ℝ) * (2 * Real.pi - θ) = (m : ℝ) * (2 * Real.pi) - (m : ℝ) * θ by ring,
        Real.sin_nat_mul_two_pi_sub]
    rw [hcos, hsin]; ring
  linarith

private lemma log_norm_one_sub_radius_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (α : ℝ) :
    HasSum (fun n : ℕ ↦ -(r ^ (n + 1) / ((n : ℝ) + 1)) * Real.cos (((n : ℝ) + 1) * α))
      (Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    simpa [z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I] using hr1
  have hsum := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have hre : (-Complex.log (1 - z)).re = -Real.log ‖1 - z‖ := by
    rw [Complex.neg_re, Complex.log_re]
  have hsum_re :
      HasSum (fun n : ℕ ↦ (z ^ (n + 1) / ((n : ℂ) + 1)).re) (-Real.log ‖1 - z‖) := by
    rw [← hre]; exact Complex.reCLM.hasSum hsum
  have hsum_pos :
      HasSum (fun n : ℕ ↦ -(z ^ (n + 1) / ((n : ℂ) + 1)).re) (Real.log ‖1 - z‖) := by
    simpa [neg_neg] using hsum_re.neg
  refine hsum_pos.congr_fun fun n ↦ ?_
  have hpow : z ^ (n + 1) =
      ((r ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp ((((n + 1 : ℕ) : ℝ) * α : ℝ) * Complex.I) := by
    simp only [z, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hdiv : z ^ (n + 1) / ((n : ℂ) + 1) =
      (((r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) *
        Complex.exp ((((n : ℝ) + 1) * α : ℝ) * Complex.I)) := by
    rw [hpow]; push_cast; ring
  rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  push_cast; ring

private lemma integral_one_sub_cos_two_mul_log_norm_radius {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖ =
      (Real.pi / 2) * r ^ 2 * (ζ ^ 2).re := by
  let ρ : ℝ := r * ‖ζ‖
  let β : ℝ := Complex.arg ζ
  have hρ0 : 0 ≤ ρ := mul_nonneg hr0 (norm_nonneg ζ)
  have hρ1 : ρ < 1 := (mul_le_mul_of_nonneg_left hζ hr0).trans_lt (by simpa using hr1)
  have hζ_polar : ζ = (‖ζ‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I ζ).symm
  let F : ℕ → ℝ → ℝ := fun n θ ↦
    (1 - Real.cos (2 * θ)) *
      (-(ρ ^ (n + 1) / ((n : ℝ) + 1)) * Real.cos (((n : ℝ) + 1) * (θ + β)))
  have hF_sum : ∀ θ : ℝ, HasSum (fun n : ℕ ↦ F n θ)
      ((1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖) := by
    intro θ
    have hterm_eq : (1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I) =
        (1 : ℂ) - (ρ : ℂ) * Complex.exp (((θ + β : ℝ) : ℂ) * Complex.I) := by
      rw [hζ_polar]
      simp only [ρ, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    rw [hterm_eq]
    exact (log_norm_one_sub_radius_series hρ0 hρ1 (θ + β)).mul_left (1 - Real.cos (2 * θ))
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_of_le h2pi]
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun n ↦
    ((by fun_prop : Continuous (F n)).intervalIntegrable 0 (2 * Real.pi)).1
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ θ in Ioc 0 (2 * Real.pi), ‖F n θ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * Real.pi))
    calc ∫ θ in Ioc 0 (2 * Real.pi), ‖F n θ‖
        ≤ ∫ _ in Ioc 0 (2 * Real.pi), (2 * ρ ^ n : ℝ) := by
          refine setIntegral_mono_on (hF_int n).norm (integrable_const _) measurableSet_Ioc
            fun θ _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (div_nonneg (pow_nonneg hρ0 _) (by positivity))]
          have h1 : |1 - Real.cos (2 * θ)| ≤ 2 := abs_le.mpr
            ⟨by linarith [Real.cos_le_one (2 * θ)], by linarith [Real.neg_one_le_cos (2 * θ)]⟩
          have h2 : ρ ^ (n + 1) / ((n : ℝ) + 1) ≤ ρ ^ n := by
            calc ρ ^ (n + 1) / ((n : ℝ) + 1) ≤ ρ ^ (n + 1) / 1 :=
                  div_le_div_of_nonneg_left (pow_nonneg hρ0 _) zero_lt_one (by linarith)
              _ = ρ ^ n * ρ := by rw [div_one, pow_succ]
              _ ≤ ρ ^ n * 1 := mul_le_mul_of_nonneg_left hρ1.le (pow_nonneg hρ0 _)
              _ = ρ ^ n := mul_one _
          have h3 : |Real.cos (((n : ℝ) + 1) * (θ + β))| ≤ 1 := Real.abs_cos_le_one _
          calc |1 - Real.cos (2 * θ)| * (ρ ^ (n + 1) / ((n : ℝ) + 1) * |Real.cos _|)
              ≤ 2 * (ρ ^ n * 1) := by gcongr
            _ = 2 * ρ ^ n := by rw [mul_one]
      _ = 4 * Real.pi * ρ ^ n := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal h2pi, smul_eq_mul]; ring
  have htsum_eq : ∫ θ in Ioc 0 (2 * Real.pi),
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖ =
      ∑' n : ℕ, ∫ θ in Ioc 0 (2 * Real.pi), F n θ := by
    rw [integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ (hF_sum θ).tsum_eq.symm)
  rw [htsum_eq]
  have hterm_int : ∀ n : ℕ, ∫ θ in Ioc 0 (2 * Real.pi), F n θ =
      if n = 1 then (Real.pi / 2) * r ^ 2 * (ζ ^ 2).re else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le h2pi]
    let m : ℕ := n + 1
    have hm_pos : 0 < m := Nat.succ_pos n
    have hexpand : ∀ θ : ℝ, F n θ =
        -(ρ ^ m / (m : ℝ)) *
          (Real.cos ((m : ℝ) * β) * Real.cos ((m : ℝ) * θ) -
           Real.sin ((m : ℝ) * β) * Real.sin ((m : ℝ) * θ) -
           Real.cos ((m : ℝ) * β) * (Real.cos (2 * θ) * Real.cos ((m : ℝ) * θ)) +
           Real.sin ((m : ℝ) * β) * (Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ))) := by
      intro θ; dsimp only [F, m]; push_cast
      rw [show ((n : ℝ) + 1) * (θ + β) = (n + 1 : ℝ) * β + (n + 1 : ℝ) * θ by ring,
        Real.cos_add]; ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_cos_nat_mul_zero_two_pi hm_pos
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * θ) = 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ ↦ -(Real.cos ((m : ℝ) * t) / (m : ℝ)))
            (Real.sin ((m : ℝ) * θ)) θ := by
        intro θ _
        have h1' : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
        convert (((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ h1').div_const (m : ℝ)).neg using 1
        · ext t; rfl
        · field_simp
      have hint' : IntervalIntegrable (fun θ : ℝ ↦ Real.sin ((m : ℝ) * θ))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin ((m : ℝ) * θ)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint']
      simp [Real.cos_nat_mul_two_pi]
    have h3 := integral_cos_two_mul_cos_nat_zero_two_pi m
    have h4 := integral_cos_two_mul_sin_nat_zero_two_pi m
    have hint_c : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _
    have hint_s : IntervalIntegrable (fun θ : ℝ ↦ Real.sin ((m : ℝ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin ((m : ℝ) * θ)).intervalIntegrable _ _
    have hint_cc : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.cos ((m : ℝ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (2 * θ) * Real.cos ((m : ℝ) * θ)).intervalIntegrable _ _
    have hint_cs : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (2 * θ) * Real.sin ((m : ℝ) * θ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add
        ((hint_c.const_mul _).sub (hint_s.const_mul _) |>.sub (hint_cc.const_mul _))
        (hint_cs.const_mul _),
      intervalIntegral.integral_sub ((hint_c.const_mul _).sub (hint_s.const_mul _))
        (hint_cc.const_mul _),
      intervalIntegral.integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h1, h2, h3, h4]
    by_cases hn1 : n = 1
    · subst hn1
      simp only [m, Nat.reduceAdd, ↓reduceIte]
      have hζ2 : (ζ ^ 2).re = ‖ζ‖ ^ 2 * Real.cos (2 * β) := by
        have hz_eq : ζ ^ 2 =
            ((‖ζ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) := by
          calc ζ ^ 2 = ((‖ζ‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) ^ 2 := by rw [← hζ_polar]
            _ = ((‖ζ‖ : ℂ) ^ 2) * (Complex.exp ((β : ℂ) * Complex.I)) ^ 2 := mul_pow _ _ 2
            _ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) := by
                rw [← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
        rw [hz_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re]; ring
      rw [hζ2]; dsimp only [ρ]; push_cast; ring
    · have hm_ne2 : m ≠ 2 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne2, ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
      ring
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

private lemma norm_one_sub_radius_mul_ge {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(1 : ℂ) - u‖ / 4 ≤ ‖(1 : ℂ) - (r : ℂ) * u‖ := by
  have h1 : ‖(1 : ℂ) - u‖ ≤ ‖(1 : ℂ) - (r : ℂ) * u‖ + (1 - r) * ‖u‖ := by
    calc ‖(1 : ℂ) - u‖ = ‖((1 : ℂ) - (r : ℂ) * u) - ((1 - r : ℝ) : ℂ) * u‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖(1 : ℂ) - (r : ℂ) * u‖ + ‖((1 - r : ℝ) : ℂ) * u‖ := norm_sub_le _ _
      _ = ‖(1 : ℂ) - (r : ℂ) * u‖ + (1 - r) * ‖u‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h2 : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * u‖ := by
    have hre : 1 - r ≤ ((1 : ℂ) - (r : ℂ) * u).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hure : u.re ≤ 1 := (Complex.re_le_norm u).trans hu
      nlinarith
    exact hre.trans (Complex.re_le_norm _)
  nlinarith

private lemma countable_one_sub_mul_exp_eq_zero (ζ : ℂ) :
    ({θ : ℝ | (1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I) = 0} ∩
      Ioc 0 (2 * Real.pi)).Countable := by
  refine Set.Subsingleton.countable fun θ₁ h₁ θ₂ h₂ ↦ ?_
  have heq1 : ζ * Complex.exp ((θ₁ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h₁.1).symm
  have heq2 : ζ * Complex.exp ((θ₂ : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h₂.1).symm
  have hζ_ne : ζ ≠ 0 := left_ne_zero_of_mul_eq_one heq1
  have heq : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_left_cancel₀ hζ_ne (heq1.trans heq2.symm)
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨n, hn⟩
  have hn' : (θ₁ : ℂ) = (θ₂ : ℂ) + (n : ℂ) * (2 * Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hn)
  have hreal : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hn'
  have hn0 : n = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.2.1, h₂.2.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith [h₁.2.2, h₂.2.1, Real.pi_pos]
  subst hn0
  simpa using hreal

private lemma intervalIntegrable_log_norm_one_sub_mul_exp (ζ : ℂ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖)
      volume 0 (2 * Real.pi) := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 : ℂ) - ζ * Complex.exp (z * Complex.I)) univ :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul
      (analyticOnNhd_cexp.comp (analyticOnNhd_id.mul analyticOnNhd_const) (mapsTo_univ _ _)))
  have hmer : MeromorphicOn
      (fun θ : ℝ ↦ (1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I))
      (uIcc (0 : ℝ) (2 * Real.pi)) := fun θ _ ↦
    ((ha (θ : ℂ) (mem_univ _)).restrictScalars.comp (Complex.ofRealCLM.analyticAt θ)).meromorphicAt
  simpa [Function.comp_def] using hmer.intervalIntegrable_log_norm

private lemma ae_bound_one_sub_cos_two_mul_log_norm {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {θ : ℝ}
    (hne : (1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0) :
    ‖(1 - Real.cos (2 * θ)) *
      Real.log ‖(1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖‖ ≤
      2 * (Real.log 4 + |Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖|) := by
  let u : ℂ := ζ * Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ ≤ 1 := by simpa [u, Complex.norm_exp_ofReal_mul_I] using hζ
  have h1 : |1 - Real.cos (2 * θ)| ≤ 2 := abs_le.mpr
    ⟨by linarith [Real.cos_le_one (2 * θ)], by linarith [Real.neg_one_le_cos (2 * θ)]⟩
  have h2 : |Real.log ‖(1 : ℂ) - (r : ℂ) * u‖| ≤
      Real.log 4 + |Real.log ‖(1 : ℂ) - u‖| := by
    have hub : ‖(1 : ℂ) - (r : ℂ) * u‖ ≤ 2 := by
      calc ‖(1 : ℂ) - (r : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * u‖ := norm_sub_le _ _
        _ ≤ 1 + 1 * 1 := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            gcongr
        _ = 2 := by ring
    have hupos : 0 < ‖(1 : ℂ) - u‖ := norm_pos_iff.mpr hne
    have hrpos : 0 < ‖(1 : ℂ) - (r : ℂ) * u‖ :=
      lt_of_lt_of_le (by positivity) (norm_one_sub_radius_mul_ge hr0 hr1.le hu)
    have hlow : Real.log ‖(1 : ℂ) - u‖ - Real.log 4 ≤
        Real.log ‖(1 : ℂ) - (r : ℂ) * u‖ := by
      rw [← Real.log_div hupos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (norm_one_sub_radius_mul_ge hr0 hr1.le hu)
    have hhigh : Real.log ‖(1 : ℂ) - (r : ℂ) * u‖ ≤ Real.log 4 :=
      (Real.log_le_log hrpos hub).trans (Real.log_le_log (by norm_num) (by norm_num))
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖(1 : ℂ) - u‖)],
      by linarith [abs_nonneg (Real.log ‖(1 : ℂ) - u‖)]⟩
  rw [Real.norm_eq_abs, abs_mul]
  have hmul_u : (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I) = (r : ℂ) * u := by
    dsimp only [u]; ring
  rw [hmul_u]
  calc |1 - Real.cos (2 * θ)| * |Real.log ‖(1 : ℂ) - (r : ℂ) * u‖|
      ≤ 2 * (Real.log 4 + |Real.log ‖(1 : ℂ) - u‖|) := by gcongr

private lemma integral_one_sub_cos_two_mul_log_norm_unit {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos (2 * θ)) * Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖ =
      (Real.pi / 2) * (ζ ^ 2).re := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [intervalIntegral.integral_of_le h2pi]
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_ge : ∀ k : ℕ, 1 / 2 ≤ rSeq k := fun k ↦ by
    dsimp only [rSeq]
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    linarith
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ sub_lt_self 1 (by positivity)
  have hr_tend : Tendsto rSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rSeq] using tendsto_const_nhds.sub h0
  let μIoc : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hdom_int : Integrable (fun θ : ℝ ↦
      2 * (Real.log 4 + |Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖|)) μIoc :=
    ((integrable_const (Real.log 4)).add
      (intervalIntegrable_log_norm_one_sub_mul_exp ζ).1.abs).const_mul 2
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (fun θ : ℝ ↦
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (rSeq k : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖) μIoc :=
    fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦ 1 - Real.cos (2 * θ)).aestronglyMeasurable.mul
      (Real.measurable_log.comp (by fun_prop : Continuous fun θ : ℝ ↦
        ‖(1 : ℂ) - (rSeq k : ℂ) * ζ *
          Complex.exp ((θ : ℂ) * Complex.I)‖).measurable).aestronglyMeasurable
  have hae_ne : ∀ᵐ θ : ℝ ∂μIoc, (1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null (fun (θ : ℝ) hθ ↦ ?_)
      ((countable_one_sub_mul_exp_eq_zero ζ).measure_zero volume)
    simp only [mem_inter_iff, not_not] at hθ
    exact ⟨hθ.1, hθ.2⟩
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ : ℝ ∂μIoc,
      ‖(1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (rSeq k : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖‖ ≤
        2 * (Real.log 4 + |Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖|) :=
    fun k ↦ hae_ne.mono fun _ hne ↦ ae_bound_one_sub_cos_two_mul_log_norm (hr_ge k) (hr_lt k) hζ hne
  have hF_lim : ∀ᵐ θ : ℝ ∂μIoc, Tendsto (fun k : ℕ ↦
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - (rSeq k : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖) atTop
      (𝓝 ((1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖)) := by
    filter_upwards [hae_ne] with θ hne
    have hlog_at := (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto
    refine tendsto_const_nhds.mul (hlog_at.comp ?_)
    have hc : Continuous (fun r : ℝ ↦
        ‖(1 : ℂ) - (r : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖) := by fun_prop
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hr_tend
  have hseq : (fun k : ℕ ↦ (Real.pi / 2) * (rSeq k) ^ 2 * (ζ ^ 2).re) =
      fun k : ℕ ↦ ∫ θ in Ioc 0 (2 * Real.pi),
        (1 - Real.cos (2 * θ)) *
          Real.log ‖(1 : ℂ) - (rSeq k : ℂ) * ζ * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    ext k
    rw [← integral_one_sub_cos_two_mul_log_norm_radius (by linarith [hr_ge k]) (hr_lt k) hζ,
      intervalIntegral.integral_of_le h2pi]
  have hdct : Tendsto (fun k : ℕ ↦ (Real.pi / 2) * (rSeq k) ^ 2 * (ζ ^ 2).re) atTop
      (𝓝 (∫ θ in Ioc 0 (2 * Real.pi),
        (1 - Real.cos (2 * θ)) *
          Real.log ‖(1 : ℂ) - ζ * Complex.exp ((θ : ℂ) * Complex.I)‖)) := by
    rw [hseq]
    exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hF_meas)
      (Eventually.of_forall hF_bound) hdom_int hF_lim
  exact tendsto_nhds_unique hdct
    (by simpa using ((hr_tend.pow 2).const_mul (Real.pi / 2)).mul_const (ζ ^ 2).re)

private lemma integral_log_abs_sub_semicircle_of_joukowsky {x : ℝ} {w : ℂ} (hw : 1 ≤ ‖w‖)
    (hxw : (x : ℂ) = w + w⁻¹) :
    ∫ y : ℝ, Real.log |x - y| ∂(TauCeti.Probability.semicircleReal 0 1) =
      Real.log ‖w‖ + (1 / 2) * (w⁻¹ ^ 2).re := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hwinv_le : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfactor : ∀ θ : ℝ, |x - 2 * Real.cos θ| =
      ‖w‖ * ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ *
        ‖(1 : ℂ) - w⁻¹ * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ := by
    intro θ
    have hexp_neg : Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) =
        (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      have h1 : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
          (2 * Real.pi : ℂ) * Complex.I - (θ : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]
    have h2cos : (2 * Real.cos θ : ℂ) =
        Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
        ← Complex.two_cos, Complex.ofReal_cos]
    have halg : ((x - 2 * Real.cos θ : ℝ) : ℂ) =
        w * ((1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((1 : ℂ) - w⁻¹ * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, hxw, h2cos, hexp_neg]
      field_simp; ring
    calc |x - 2 * Real.cos θ| = ‖((x - 2 * Real.cos θ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖w * ((1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((1 : ℂ) - w⁻¹ * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I))‖ := by
          rw [halg]
      _ = ‖w‖ * ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ *
            ‖(1 : ℂ) - w⁻¹ * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ := by
          rw [norm_mul, norm_mul]
  have hf_int : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2 * Real.log |x - 2 * Real.cos θ|)
      volume 0 (2 * Real.pi) := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ ↦ (x : ℂ) - 2 * Complex.cos z) univ :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul Complex.analyticOnNhd_cos)
    have hmer : MeromorphicOn (fun θ : ℝ ↦ (x : ℂ) - 2 * Complex.cos (θ : ℂ))
        (uIcc (0 : ℝ) (2 * Real.pi)) := fun θ _ ↦
      ((ha (θ : ℂ) (mem_univ _)).restrictScalars.comp
        (Complex.ofRealCLM.analyticAt θ)).meromorphicAt
    have hlog : IntervalIntegrable (fun θ : ℝ ↦ Real.log |x - 2 * Real.cos θ|)
        volume 0 (2 * Real.pi) := by
      convert hmer.intervalIntegrable_log_norm using 2 with θ
      rw [← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hlog.continuousOn_mul (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ 2).continuousOn
  rw [integral_semicircleReal_zero_one_eq_trig (by fun_prop) hf_int]
  have hsin_eq : ∀ θ : ℝ, Real.sin θ ^ 2 = (1 / 2 : ℝ) * (1 - Real.cos (2 * θ)) := fun θ ↦ by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  have hlog_split : ∀ᵐ θ ∂volume, θ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      Real.sin θ ^ 2 * Real.log |x - 2 * Real.cos θ| =
        (1 / 2 : ℝ) * ((1 - Real.cos (2 * θ)) * Real.log ‖w‖ +
          (1 - Real.cos (2 * θ)) *
            Real.log ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ +
          (1 - Real.cos (2 * θ)) *
            Real.log
              ‖(1 : ℂ) - w⁻¹ * Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖) := by
    have hcnt2 : ({θ : ℝ | (1 : ℂ) - w⁻¹ *
        Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) = 0} ∩
        Ioc 0 (2 * Real.pi)).Countable := by
      have hcnt_icc : ({ψ : ℝ | (1 : ℂ) - w⁻¹ * Complex.exp ((ψ : ℂ) * Complex.I) = 0} ∩
          Icc 0 (2 * Real.pi)).Countable := by
        have hsub_icc : ({ψ : ℝ | (1 : ℂ) - w⁻¹ * Complex.exp ((ψ : ℂ) * Complex.I) = 0} ∩
            Icc 0 (2 * Real.pi)) ⊆
            ({ψ : ℝ | (1 : ℂ) - w⁻¹ * Complex.exp ((ψ : ℂ) * Complex.I) = 0} ∩
              Ioc 0 (2 * Real.pi)) ∪ {0} := by
          intro ψ hψ
          rcases eq_or_lt_of_le hψ.2.1 with rfl | hpos
          · exact Or.inr rfl
          · exact Or.inl ⟨hψ.1, ⟨hpos, hψ.2.2⟩⟩
        exact ((countable_one_sub_mul_exp_eq_zero w⁻¹).union (Set.countable_singleton 0)).mono
          hsub_icc
      have himg : ({θ : ℝ | (1 : ℂ) - w⁻¹ *
          Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) = 0} ∩
          Ioc 0 (2 * Real.pi)) ⊆
          (fun ψ : ℝ ↦ 2 * Real.pi - ψ) ''
            ({ψ : ℝ | (1 : ℂ) - w⁻¹ * Complex.exp ((ψ : ℂ) * Complex.I) = 0} ∩
              Icc 0 (2 * Real.pi)) := by
        intro θ hθ
        exact ⟨2 * Real.pi - θ, ⟨by simpa using hθ.1, ⟨by linarith [hθ.2.2], by linarith [hθ.2.1]⟩⟩,
          by ring⟩
      exact (hcnt_icc.image _).mono himg
    have hae1 : ∀ᵐ θ ∂volume,
        θ ∉ {θ : ℝ | (1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) = 0} ∩
          Ioc 0 (2 * Real.pi) :=
      compl_mem_ae_iff.mpr ((countable_one_sub_mul_exp_eq_zero w⁻¹).measure_zero _)
    have hae2 : ∀ᵐ θ ∂volume,
        θ ∉ {θ : ℝ | (1 : ℂ) - w⁻¹ *
          Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I) = 0} ∩
          Ioc 0 (2 * Real.pi) :=
      compl_mem_ae_iff.mpr (hcnt2.measure_zero _)
    filter_upwards [hae1, hae2] with θ h1 h2 hθ
    rw [uIoc_of_le h2pi] at hθ
    have hne1 : ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ h1 ⟨h0, hθ⟩
    have hne2 : ‖(1 : ℂ) - w⁻¹ *
        Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ h2 ⟨h0, hθ⟩
    rw [hsin_eq θ, hfactor θ, Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hw_ne) hne1) hne2,
      Real.log_mul (norm_ne_zero_iff.mpr hw_ne) hne1]; ring
  rw [intervalIntegral.integral_congr_ae hlog_split, intervalIntegral.integral_const_mul]
  have hint_a : IntervalIntegrable (fun θ : ℝ ↦ (1 - Real.cos (2 * θ)) * Real.log ‖w‖)
      volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      (1 - Real.cos (2 * θ)) * Real.log ‖w‖).intervalIntegrable _ _
  have hint_b : IntervalIntegrable (fun θ : ℝ ↦
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖)
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_log_norm_one_sub_mul_exp w⁻¹).continuousOn_mul
      (by fun_prop : Continuous fun θ : ℝ ↦ 1 - Real.cos (2 * θ)).continuousOn
  have hint_c : IntervalIntegrable (fun θ : ℝ ↦
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - w⁻¹ *
          Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖)
      volume 0 (2 * Real.pi) := by
    have hcomp := hint_b.comp_sub_left (2 * Real.pi)
    rw [sub_self, sub_zero] at hcomp
    refine hcomp.symm.congr (fun θ _ ↦ ?_)
    have hcos : Real.cos (2 * (2 * Real.pi - θ)) = Real.cos (2 * θ) := by
      rw [show 2 * (2 * Real.pi - θ) = (2 * Real.pi - 2 * θ) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_two_pi_sub]
    simp [hcos]
  rw [intervalIntegral.integral_add (hint_a.add hint_b) hint_c,
    intervalIntegral.integral_add hint_a hint_b]
  have hval_a : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (2 * θ)) * Real.log ‖w‖ =
      2 * Real.pi * Real.log ‖w‖ := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (2 * θ)).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      show (fun x : ℝ ↦ Real.cos (2 * x)) = fun x : ℝ ↦ Real.cos (((2 : ℕ) : ℝ) * x) by
        norm_num,
      integral_cos_nat_mul_zero_two_pi (by norm_num)]
    ring
  have hval_b := integral_one_sub_cos_two_mul_log_norm_unit hwinv_le
  have hval_c : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - w⁻¹ *
          Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ =
      (Real.pi / 2) * (w⁻¹ ^ 2).re := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (1 - Real.cos (2 * θ)) *
        Real.log ‖(1 : ℂ) - w⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)‖)
      (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    rw [sub_zero, sub_self] at hcomp
    have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - Real.cos (2 * θ)) *
          Real.log ‖(1 : ℂ) - w⁻¹ *
            Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - Real.cos (2 * (2 * Real.pi - θ))) *
            Real.log ‖(1 : ℂ) - w⁻¹ *
              Complex.exp (((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I)‖ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hcos : Real.cos (2 * (2 * Real.pi - θ)) = Real.cos (2 * θ) := by
        rw [show 2 * (2 * Real.pi - θ) = (2 * Real.pi - 2 * θ) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_two_pi_sub]
      rw [hcos]
    rw [heq, hcomp, hval_b]
  rw [hval_a, hval_b, hval_c]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma integral_log_abs_sub_semicircle_eq (x : ℝ) :
    ∫ y : ℝ, Real.log |x - y| ∂(TauCeti.Probability.semicircleReal 0 1) =
      x ^ 2 / 4 - 1 / 2 - (1 / 2) * semicircleExcessPotential x := by
  have heven_lhs : ∀ z : ℝ,
      ∫ y : ℝ, Real.log |-z - y| ∂(TauCeti.Probability.semicircleReal 0 1) =
        ∫ y : ℝ, Real.log |z - y| ∂(TauCeti.Probability.semicircleReal 0 1) := by
    intro z
    have hmap : (TauCeti.Probability.semicircleReal 0 1).map (fun y : ℝ ↦ -y) =
        TauCeti.Probability.semicircleReal 0 1 := by
      simpa using TauCeti.Probability.map_affine_semicircleReal 0 0 (-1) 1
    have hm_log : AEStronglyMeasurable (fun y : ℝ ↦ Real.log |-z - y|)
        ((TauCeti.Probability.semicircleReal 0 1).map (fun y : ℝ ↦ -y)) :=
      (Real.measurable_log.comp
        (by fun_prop : Measurable fun y : ℝ ↦ |-z - y|)).aestronglyMeasurable
    calc ∫ y : ℝ, Real.log |-z - y| ∂(TauCeti.Probability.semicircleReal 0 1)
        = ∫ y : ℝ, Real.log |-z - y| ∂((TauCeti.Probability.semicircleReal 0 1).map
            (fun y : ℝ ↦ -y)) := by rw [hmap]
      _ = ∫ y : ℝ, Real.log |-z - -y| ∂(TauCeti.Probability.semicircleReal 0 1) :=
          integral_map (by fun_prop) hm_log
      _ = ∫ y : ℝ, Real.log |z - y| ∂(TauCeti.Probability.semicircleReal 0 1) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [show -z - -y = -(z - y) by ring, abs_neg]
  suffices hnonneg : ∀ z : ℝ, 0 ≤ z →
      ∫ y : ℝ, Real.log |z - y| ∂(TauCeti.Probability.semicircleReal 0 1) =
        z ^ 2 / 4 - 1 / 2 - (1 / 2) * semicircleExcessPotential z by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← heven_lhs x, hnonneg (-x) (by linarith), semicircleExcessPotential_even]; ring
  intro z hz0
  rcases le_or_gt z 2 with hz2 | hz2
  · have habs : |z| ≤ 2 := abs_le.mpr ⟨by linarith, hz2⟩
    rw [semicircleExcessPotential_eq_zero_of_abs_le_two habs]
    let φ : ℝ := Real.arccos (z / 2)
    let w : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have hcosφ : Real.cos φ = z / 2 := Real.cos_arccos (by linarith) (by linarith)
    have hxw : (z : ℂ) = w + w⁻¹ := by
      rw [← Complex.exp_neg, show -((φ : ℂ) * Complex.I) = (-(φ : ℂ)) * Complex.I by ring,
        ← Complex.two_cos, ← Complex.ofReal_cos, hcosφ]
      push_cast; ring
    rw [integral_log_abs_sub_semicircle_of_joukowsky (by linarith) hxw, hw_norm, Real.log_one,
      zero_add]
    have hwinv2 : (w⁻¹ ^ 2).re = Real.cos (2 * φ) := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      push_cast
      have harg : (2 : ℂ) * -((φ : ℂ) * Complex.I) = ((-2 * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re, show -2 * φ = -(2 * φ) by ring, Real.cos_neg]
    rw [hwinv2, Real.cos_two_mul, hcosφ]; ring
  · have habs : 2 ≤ |z| := by rw [abs_of_pos (by linarith)]; exact hz2.le
    rw [semicircleExcessPotential_eq_of_two_le_abs habs, abs_of_pos (by linarith)]
    have hsub_pos : 0 < z ^ 2 - 4 := by nlinarith
    have hs_pos : 0 < Real.sqrt (z ^ 2 - 4) := Real.sqrt_pos.mpr hsub_pos
    have hs_sq : Real.sqrt (z ^ 2 - 4) ^ 2 = z ^ 2 - 4 := Real.sq_sqrt hsub_pos.le
    let ρ : ℝ := (z + Real.sqrt (z ^ 2 - 4)) / 2
    have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
    let w : ℂ := (ρ : ℂ)
    have hw_norm : ‖w‖ = ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hwinv_val : w⁻¹ = (((z - Real.sqrt (z ^ 2 - 4)) / 2 : ℝ) : ℂ) := by
      have hprod : ρ * ((z - Real.sqrt (z ^ 2 - 4)) / 2) = 1 := by dsimp only [ρ]; nlinarith [hs_sq]
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (by
        dsimp only [w]; exact Complex.ofReal_ne_zero.mpr (by linarith))]
      dsimp only [w]; rw [← Complex.ofReal_mul, mul_comm, hprod, Complex.ofReal_one]
    have hxw : (z : ℂ) = w + w⁻¹ := by
      rw [hwinv_val]; dsimp only [w, ρ]; rw [← Complex.ofReal_add]; congr 1; ring
    rw [integral_log_abs_sub_semicircle_of_joukowsky (by linarith) hxw, hw_norm]
    have hwinv2 : (w⁻¹ ^ 2).re = ((z - Real.sqrt (z ^ 2 - 4)) / 2) ^ 2 := by
      rw [hwinv_val, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hwinv2]; dsimp only [ρ]; nlinarith [hs_sq]

/-- **Semicircle equilibrium potential identity**: for every $x \in \mathbb{R}$,
$$x^2 / 2 + 2\,\mathfrak{u}_\sigma(x) = 1 + \mathfrak{v}_{\mathrm{sc}}(x),$$
where $\sigma = \mathrm{TauCeti.Probability.semicircleReal}\;0\;1$. -/
theorem half_sq_add_two_mul_logPotential_semicircle (x : ℝ) :
    x ^ 2 / 2 + 2 * logPotential (TauCeti.Probability.semicircleReal 0 1) (x : ℂ) =
      1 + semicircleExcessPotential x := by
  rw [logPotential_def]
  have heq : (fun y : ℝ ↦ -Real.log ‖(x : ℂ) - (y : ℂ)‖) =
      fun y : ℝ ↦ -Real.log |x - y| := by
    ext y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq, integral_neg, integral_log_abs_sub_semicircle_eq x]
  ring

/-- Inside `[-2, 2]`, the logarithmic potential of `TauCeti.Probability.semicircleReal 0 1`
equals $1 / 2 - x^2 / 4$. -/
theorem logPotential_semicircle_eq_of_abs_le_two {x : ℝ} (hx : |x| ≤ 2) :
    logPotential (TauCeti.Probability.semicircleReal 0 1) (x : ℂ) = 1 / 2 - x ^ 2 / 4 := by
  have h := half_sq_add_two_mul_logPotential_semicircle x
  rw [semicircleExcessPotential_eq_zero_of_abs_le_two hx] at h
  linarith

/-- The real logarithmic energy of `TauCeti.Probability.semicircleReal 0 1` is `1 / 4`. -/
theorem logEnergyReal_semicircleReal_zero_one :
    logEnergyReal (TauCeti.Probability.semicircleReal 0 1) = 1 / 4 := by
  let σ := TauCeti.Probability.semicircleReal 0 1
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) σ :=
    TauCeti.Probability.integrable_pow_semicircleReal 0 1 2
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (σ.prod σ) :=
    integrable_neg_log_abs_sub_of_le_smul_volume_real (by positivity)
      semicircleReal_zero_one_le_smul_volume hint2
  rw [logEnergyReal_eq_integral_of_le_smul_volume_real (by positivity)
    semicircleReal_zero_one_le_smul_volume hint2, integral_prod _ hint_prod]
  have hae : ∀ᵐ x ∂σ, (∫ y : ℝ, -Real.log |x - y| ∂σ) = 1 / 2 - x ^ 2 / 4 := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at hx
    have heq : (fun y : ℝ ↦ -Real.log |x - y|) =
        fun y : ℝ ↦ -Real.log ‖(x : ℂ) - (y : ℂ)‖ := by
      ext y
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq, ← logPotential_def, logPotential_semicircle_eq_of_abs_le_two (abs_le.mpr hx)]
  rw [integral_congr_ae hae,
    integral_sub (integrable_const (1 / 2 : ℝ)) (hint2.div_const (4 : ℝ)),
    integral_const, probReal_univ, one_smul, integral_div]
  have hm2 : ∫ x : ℝ, x ^ 2 ∂σ = 1 := by
    simpa only [secondMoment_def, Real.norm_eq_abs, sq_abs] using
      secondMoment_semicircleReal_zero_one
  rw [hm2]
  norm_num

/-- The real quadratically penalized logarithmic energy of
`TauCeti.Probability.semicircleReal 0 1` is `3 / 4`. -/
theorem penalizedLogEnergyRReal_semicircleReal_zero_one :
    penalizedLogEnergyRReal (TauCeti.Probability.semicircleReal 0 1) = 3 / 4 := by
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.semicircleReal 0 1) :=
    TauCeti.Probability.integrable_pow_semicircleReal 0 1 2
  have htop : logEnergyEReal (TauCeti.Probability.semicircleReal 0 1) ≠ ⊤ :=
    logEnergyEReal_ne_top_of_le_smul_volume_real (inv_nonneg.mpr Real.pi_pos.le)
      semicircleReal_zero_one_le_smul_volume
  have hbot : logEnergyEReal (TauCeti.Probability.semicircleReal 0 1) ≠ ⊥ :=
    logEnergyEReal_ne_bot_of_integrable_sq_real hint2
  rw [penalizedLogEnergyRReal_eq_add hint2 htop hbot, secondMoment_semicircleReal_zero_one,
    logEnergyReal_semicircleReal_zero_one]
  norm_num

end PaperLib.MeasureTheory
