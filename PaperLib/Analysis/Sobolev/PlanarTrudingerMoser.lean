/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.SobolevSymmetrization.MoserTrudinger
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Whole-Space Planar Trudinger–Moser Inequality in `H¹(ℝ²)`

This module establishes Cao's whole-space Trudinger–Moser inequality on `ℝ²` for functions in
`W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2`, derived from the sharp subcritical
bounded-domain Moser–Trudinger inequality
(`PaperLib.Analysis.SobolevSymmetrization.MoserTrudinger`) by superlevel decomposition and
smooth compactly supported density:

1. **Explicit whole-space constant**: for `0 ≤ α < 4π`,
   `Sobolev.wholeSpaceTMConst α = (e^α - 1) + (8π / (4π - α)) exp(α (α + 4π) / (4π - α))`
   is strictly positive.
2. **Sharp subcritical whole-space Trudinger–Moser bound (`α < 4π`)**: for every `u ∈ H¹(ℝ²)`
   with `‖∇ u‖_{L²(ℝ²)} ≤ 1`,
   `∫_{ℝ²} (exp(α u²) - 1) ≤ wholeSpaceTMConst α · ‖u‖_{L²(ℝ²)}²`
   in both `ℝ≥0∞` (`∫⁻`) and Bochner (`∫`) forms, yielding uniform bounds on balls
   `‖∇ u‖_{L²} ≤ 1`, `‖u‖_{L²} ≤ M` (and under scaled gradient bounds `‖∇ u‖_{L²} ≤ R` with
   `α R² < 4π`).
3. **Unconditional exponential integrability**: for every `u ∈ H¹(ℝ²)` and every `α ≥ 0`,
   `x ↦ exp(α (u x)²) - 1` is Lebesgue integrable on `ℝ²`.
4. **Non-vacuity witness**: a normalized smooth compactly supported planar bump function exhibits
   strictly positive subcritical exponential integral satisfying the explicit whole-space bound.

## Main declarations

* `Sobolev.wholeSpaceTMConst`, `Sobolev.wholeSpaceTMConst_def`,
  `Sobolev.wholeSpaceTMConst_pos`, `Sobolev.wholeSpaceTMConst_zero`.
* `Sobolev.lintegral_exp_mul_sq_sub_one_le`, `Sobolev.integral_exp_mul_sq_sub_one_le`,
  `Sobolev.exists_wholeSpace_trudingerMoser_const`.
* `Sobolev.integrable_exp_mul_sq_sub_one`.
* `Sobolev.lintegral_exp_mul_sq_sub_one_le_of_grad_le`,
  `Sobolev.integral_exp_mul_sq_sub_one_le_of_grad_le`,
  `Sobolev.exists_wholeSpace_trudingerMoser_const_of_grad_le`.
* `Sobolev.exists_wholeSpace_trudingerMoser_witness`.
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal NNReal

/-! ### 1. Explicit Whole-Space Trudinger–Moser Constant -/

section Constant

/-- Explicit constant in the whole-space planar Trudinger–Moser inequality for `0 ≤ α < 4π`,
arising from the level-set split `{|u| ≤ 1}`, `{u > 1}`, `{u < -1}` with intermediate exponent
`β = (α + 4π) / 2`. -/
def wholeSpaceTMConst (α : ℝ) : ℝ :=
  (Real.exp α - 1) +
    (8 * Real.pi / (4 * Real.pi - α)) *
      Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α))

/-- Definitional formula for `Sobolev.wholeSpaceTMConst`. -/
theorem wholeSpaceTMConst_def (α : ℝ) :
    wholeSpaceTMConst α =
      (Real.exp α - 1) +
        (8 * Real.pi / (4 * Real.pi - α)) *
          Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) := by
  rfl

/-- At `α = 0`, `Sobolev.wholeSpaceTMConst 0 = 2`. -/
@[simp, grind =]
theorem wholeSpaceTMConst_zero : wholeSpaceTMConst 0 = 2 := by
  rw [wholeSpaceTMConst_def]
  simp only [Real.exp_zero, sub_self, zero_add, sub_zero, zero_mul, zero_div, mul_one]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- For every `0 ≤ α < 4π`, `Sobolev.wholeSpaceTMConst α` is strictly positive. -/
theorem wholeSpaceTMConst_pos {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 4 * Real.pi) :
    0 < wholeSpaceTMConst α := by
  rw [wholeSpaceTMConst_def]
  have h1 : 0 ≤ Real.exp α - 1 := sub_nonneg.2 (Real.one_le_exp hα0)
  have h2 : 0 < 8 * Real.pi / (4 * Real.pi - α) :=
    div_pos (by positivity) (sub_pos.2 hα)
  have h3 : 0 < Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) := Real.exp_pos _
  linarith [mul_pos h2 h3]

end Constant

/-! ### 2. Elementary Real Inequalities and Test-Function Decomposition -/

section TestFunctionEstimate

private lemma ae_of_ae_restrict_top {p : EuclideanSpace ℝ (Fin 2) → Prop}
    (h : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _), p x) :
    ∀ᵐ x ∂volume, p x := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private lemma integrable_sq_of_testFunction
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Integrable (fun x ↦ (φ x) ^ 2) volume :=
  (φ.continuous.pow 2).integrable_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (zero_pow (by decide)))

private lemma aestronglyMeasurable_exp_mul_sq_sub_one (α : ℝ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2) :
    AEStronglyMeasurable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume := by
  have hval : AEStronglyMeasurable (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.aestronglyMeasurable (W1p.value u)
  exact ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2))).sub continuous_const).comp_aestronglyMeasurable
    hval

private lemma exp_mul_sub_one_le_of_mem_Icc (α : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (α * s) - 1 ≤ (Real.exp α - 1) * s := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ α) (sub_nonneg.2 hs1) hs0
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm s α] at h
  linarith

private lemma exp_sub_one_le_mul_exp (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  have h2 : (-t + 1) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma mul_sq_le_mul_sub_one_sq_add {α β : ℝ} (hαβ : α < β) (y : ℝ) :
    α * (y + 1) ^ 2 ≤ β * y ^ 2 + α * β / (β - α) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hsq : 0 ≤ (β - α) * (y - α / (β - α)) ^ 2 := mul_nonneg hβα.le (sq_nonneg _)
  have hid : (β - α) * (y - α / (β - α)) ^ 2 =
      β * y ^ 2 + α * β / (β - α) - α * (y + 1) ^ 2 := by
    field_simp [hβα.ne']
    ring
  linarith

private lemma volume_real_superlevel_add_sublevel_le
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    volume.real {x : EuclideanSpace ℝ (Fin 2) | 1 < φ x} +
      volume.real {x : EuclideanSpace ℝ (Fin 2) | 1 < -φ x} ≤
      ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 := by
  set Spos : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < φ x}
  set Sneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < -φ x}
  have hSpos_open : IsOpen Spos := isOpen_lt continuous_const φ.continuous
  have hSneg_open : IsOpen Sneg := isOpen_lt continuous_const φ.continuous.neg
  have hSpos_sub : Spos ⊆ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun x (hx : 1 < φ x) ↦
    subset_tsupport _ (show φ x ≠ 0 by linarith)
  have hSneg_sub : Sneg ⊆ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun x (hx : 1 < -φ x) ↦
    subset_tsupport _ (show φ x ≠ 0 by linarith)
  have hSpos_fin : volume Spos ≠ ⊤ :=
    (φ.hasCompactSupport.isBounded.subset hSpos_sub).measure_lt_top.ne
  have hSneg_fin : volume Sneg ≠ ⊤ :=
    (φ.hasCompactSupport.isBounded.subset hSneg_sub).measure_lt_top.ne
  have hdisj : Disjoint Spos Sneg := Set.disjoint_left.2 fun x (h1 : 1 < φ x) (h2 : 1 < -φ x) ↦ by
    linarith
  have hunion_eq : volume.real Spos + volume.real Sneg = volume.real (Spos ∪ Sneg) :=
    (measureReal_union hdisj hSneg_open.measurableSet hSpos_fin hSneg_fin).symm
  have hunion_meas : MeasurableSet (Spos ∪ Sneg) :=
    hSpos_open.measurableSet.union hSneg_open.measurableSet
  have hunion_fin : volume (Spos ∪ Sneg) ≠ ⊤ :=
    ((measure_union_le Spos Sneg).trans_lt
      (ENNReal.add_lt_top.2 ⟨hSpos_fin.lt_top, hSneg_fin.lt_top⟩)).ne
  have hind_int : Integrable ((Spos ∪ Sneg).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const hunion_fin).integrable_indicator hunion_meas
  have hpt : ∀ x, (Spos ∪ Sneg).indicator (fun _ ↦ (1 : ℝ)) x ≤ (φ x) ^ 2 := fun x ↦ by
    by_cases hx : x ∈ Spos ∪ Sneg
    · rw [Set.indicator_of_mem hx]
      rcases hx with (h1 : 1 < φ x) | (h2 : 1 < -φ x)
      · nlinarith only [h1]
      · nlinarith only [h2]
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  rw [hunion_eq, W1p.norm_value_ofTestFunctionₗ_top_sq]
  calc volume.real (Spos ∪ Sneg)
      = ∫ x, (Spos ∪ Sneg).indicator (fun _ ↦ (1 : ℝ)) x := by
          rw [integral_indicator hunion_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x, (φ x) ^ 2 := integral_mono hind_int (integrable_sq_of_testFunction φ) hpt

private lemma superlevel_sub_one_w1p0 (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ≤ 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨{x | 1 < φ x}, isOpen_lt continuous_const φ.continuous⟩
    have : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ u : W1p0 volume Ω ((2 : ℕ) : ℝ≥0∞),
        W1p.value (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] (fun x ↦ φ x - 1) ∧
        ‖W1p.gradient (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞))‖ ≤ 1 := by
  intro Ω _
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := fun x (hx : 1 < φ x) ↦
    subset_tsupport _ (show φ x ≠ 0 by linarith)
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    φ.hasCompactSupport.isBounded.subset hΩ_sub
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hΩ_bdd.measure_lt_top.ne
  let u_res : W1p volume Ω ((2 : ℕ) : ℝ≥0∞) :=
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ ((2 : ℕ) : ℝ≥0∞) φ)
  let u_one : W1p volume Ω ((2 : ℕ) : ℝ≥0∞) := W1p.const 1
  let u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞) := u_res - u_one
  have hu_val : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ φ x - 1 := by
    have hconst := Lp.coeFn_const ((2 : ℕ) : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)
    filter_upwards [W1p.value_sub_ae u_res u_one,
      W1p.value_restrictL_ofTestFunctionₗ_ae (p := ((2 : ℕ) : ℝ≥0∞)) (le_top : Ω ≤ ⊤) φ,
      hconst] with x hsub hres hc
    rw [hsub, Pi.sub_apply, hres, W1p.value_const, hc, Function.const_apply]
  have hu_grad : ‖W1p.gradient u‖ ≤ 1 := by
    have hgrad_eq :
        ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ ((2 : ℕ) : ℝ≥0∞) φ)‖ =
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ := by
      have hae1 : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ ((2 : ℕ) : ℝ≥0∞) φ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)]
          _root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := ((2 : ℕ) : ℝ≥0∞)) φ
      have hae2 : W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)]
          _root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2, Nat.cast_ofNat]
    have hres_le :
        ‖W1p.gradient u‖ ≤
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ ((2 : ℕ) : ℝ≥0∞) φ)‖ := by
      change ‖W1p.gradient (u_res - u_one)‖ ≤ _
      rw [W1p.gradient_sub, W1p.gradient_const, sub_zero, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_measure _
          (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) le_rfl))
    exact hres_le.trans (hgrad_eq.trans_le hgrad)
  have hu_mem : u ∈ w1p0Submodule volume Ω ((2 : ℕ) : ℝ≥0∞) := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (ENNReal.natCast_ne_top 2) hΩ_bdd
      (g := fun x ↦ φ x - 1) (φ.continuous.sub continuous_const).continuousOn ?_ hu_val
    intro x hx
    have hcl : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {y | 1 ≤ φ y} := fun y (hy : 1 < φ y) ↦
      hy.le
    have hge : 1 ≤ φ x :=
      closure_minimal hcl (isClosed_le continuous_const φ.continuous) hx.1
    have hnot : ¬ (1 < φ x) := by
      have hmem : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa only [Ω.isOpen.interior_eq] using hx.2
      exact hmem
    linarith [le_of_not_gt hnot]
  exact ⟨hΩ_bdd, ⟨u, hu_mem⟩, hu_val, hu_grad⟩

private lemma setLIntegral_exp_superlevel_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 4 * Real.pi)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ≤ 1) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | 1 < φ x},
        ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1) ≤
      ENNReal.ofReal
        ((8 * Real.pi / (4 * Real.pi - α)) *
          Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) *
          volume.real {x : EuclideanSpace ℝ (Fin 2) | 1 < φ x}) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x | 1 < φ x}, isOpen_lt continuous_const φ.continuous⟩
  have : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hΩ_bdd, u, hu_val, hu_grad⟩ := superlevel_sub_one_w1p0 φ hgrad
  have hβ_def : (α + 4 * Real.pi) / 2 = (α + 4 * Real.pi) / 2 := rfl
  generalize hβ_eq : (α + 4 * Real.pi) / 2 = β at hβ_def
  have hαβ : α < β := by linarith
  have hβ0 : 0 ≤ β := by linarith [Real.pi_pos]
  have hβ_crit : β < moserCritExp 2 := by rw [moserCritExp_two]; linarith
  have hmt := setLIntegral_exp_moserTrudinger_le_of_norm_gradient_le_one (n := 2) le_rfl hΩ_bdd
    hβ0 hβ_crit u hu_grad
  have hmt_phi :
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (Real.exp (β * (φ x - 1) ^ 2)) ≤
        ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
          (1 - β / (4 * Real.pi))) := by
    rw [moserCritExp_two] at hmt
    have hae : (fun x ↦ ENNReal.ofReal (Real.exp (β * (φ x - 1) ^ 2))) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun x ↦ ENNReal.ofReal (Real.exp (β *
          |W1p.value (u : W1p volume Ω ((2 : ℕ) : ℝ≥0∞)) x| ^ ((2 : ℝ) / ((2 : ℝ) - 1))))) := by
      filter_upwards [hu_val] with x hx
      rw [hx, show ((2 : ℝ) / ((2 : ℝ) - 1)) = (2 : ℝ) by norm_num, Real.rpow_two, sq_abs]
    rw [lintegral_congr_ae hae]
    exact hmt
  have hK_eq : α * β / (β - α) = α * (α + 4 * Real.pi) / (4 * Real.pi - α) := by
    have hβα : β - α = (4 * Real.pi - α) / 2 := by linarith
    have h4 : 4 * Real.pi - α ≠ 0 := (sub_pos.2 hα).ne'
    rw [hβα, ← hβ_eq]
    field_simp [h4]
  have hden_eq :
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / (1 - β / (4 * Real.pi)) =
        (8 * Real.pi / (4 * Real.pi - α)) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    have h1 : 1 - β / (4 * Real.pi) = (4 * Real.pi - α) / (8 * Real.pi) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      rw [← hβ_eq]
      field_simp [hpi]
      ring
    rw [h1, div_eq_mul_inv, inv_div, mul_comm]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1) ≤
        ENNReal.ofReal (Real.exp (α * β / (β - α))) *
          ENNReal.ofReal (Real.exp (β * (φ x - 1) ^ 2)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : α * (φ x) ^ 2 ≤ α * β / (β - α) + β * (φ x - 1) ^ 2 := by
      have h := mul_sq_le_mul_sub_one_sq_add hαβ (φ x - 1)
      have hadd : (φ x - 1) + 1 = φ x := by ring
      rw [hadd] at h
      linarith only [h]
    linarith only [Real.exp_le_exp.2 hexp]
  calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1)
      ≤ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          ENNReal.ofReal (Real.exp (α * β / (β - α))) *
            ENNReal.ofReal (Real.exp (β * (φ x - 1) ^ 2)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (α * β / (β - α))) *
          ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
            ENNReal.ofReal (Real.exp (β * (φ x - 1) ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (α * β / (β - α))) *
          ENNReal.ofReal (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) /
            (1 - β / (4 * Real.pi))) :=
        mul_le_mul_right hmt_phi _
    _ = ENNReal.ofReal
          ((8 * Real.pi / (4 * Real.pi - α)) *
            Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hK_eq, hden_eq]
        congr 1
        ring

private lemma setLIntegral_exp_abs_le_one_le {α : ℝ} (hα0 : 0 ≤ α)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | |φ x| ≤ 1},
        ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1) ≤
      ENNReal.ofReal ((Real.exp α - 1) *
        ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
  have hA0_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | |φ x| ≤ 1} :=
    (isClosed_le φ.continuous.abs continuous_const).measurableSet
  have hpt_ae : ∀ᵐ x ∂volume.restrict {x : EuclideanSpace ℝ (Fin 2) | |φ x| ≤ 1},
      ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1) ≤
        ENNReal.ofReal (Real.exp α - 1) * ENNReal.ofReal ((φ x) ^ 2) := by
    filter_upwards [ae_restrict_mem hA0_meas] with x (hx : |φ x| ≤ 1)
    rw [← ENNReal.ofReal_mul (sub_nonneg.2 (Real.one_le_exp hα0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_le : (φ x) ^ 2 ≤ 1 := by
      have h2 : |φ x| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (φ x)]) hx
      simpa only [sq_abs, one_pow] using h2
    exact exp_mul_sub_one_le_of_mem_Icc α (sq_nonneg (φ x)) hsq_le
  calc ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | |φ x| ≤ 1},
          ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1)
      ≤ ∫⁻ x in {x : EuclideanSpace ℝ (Fin 2) | |φ x| ≤ 1},
          ENNReal.ofReal (Real.exp α - 1) * ENNReal.ofReal ((φ x) ^ 2) :=
        lintegral_mono_ae hpt_ae
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp α - 1) * ENNReal.ofReal ((φ x) ^ 2) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp α - 1) * ∫⁻ x, ENNReal.ofReal ((φ x) ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp α - 1) * ENNReal.ofReal (∫ x, (φ x) ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_of_testFunction φ)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal ((Real.exp α - 1) *
          ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.2 (Real.one_le_exp hα0)),
          W1p.norm_value_ofTestFunctionₗ_top_sq]

private lemma lintegral_exp_mul_sq_sub_one_ofTestFunction_le {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 4 * Real.pi) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (hgrad : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1) ≤
      ENNReal.ofReal
        (wholeSpaceTMConst α * ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (α * (φ x) ^ 2) - 1)
  let A0 : Set (EuclideanSpace ℝ (Fin 2)) := {x | |φ x| ≤ 1}
  let Spos : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < φ x}
  let Sneg : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < -φ x}
  have hcover : (univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ A0 ∪ (Spos ∪ Sneg) := fun x _ ↦ by
    by_cases h0 : |φ x| ≤ 1
    · exact Or.inl h0
    · push Not at h0
      rcases lt_abs.1 h0 with hpos | hneg
      · exact Or.inr (Or.inl hpos)
      · exact Or.inr (Or.inr hneg)
  have hA0 : ∫⁻ x in A0, f x ≤
      ENNReal.ofReal ((Real.exp α - 1) *
        ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) :=
    setLIntegral_exp_abs_le_one_le hα0 φ
  have hCexp_nn : 0 ≤ (8 * Real.pi / (4 * Real.pi - α)) *
      Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) :=
    mul_nonneg (div_nonneg (by positivity) (sub_pos.2 hα).le) (Real.exp_pos _).le
  have hSpos : ∫⁻ x in Spos, f x ≤
      ENNReal.ofReal ((8 * Real.pi / (4 * Real.pi - α)) *
        Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) * volume.real Spos) :=
    setLIntegral_exp_superlevel_le hα0 hα φ hgrad
  have hSneg : ∫⁻ x in Sneg, f x ≤
      ENNReal.ofReal ((8 * Real.pi / (4 * Real.pi - α)) *
        Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) * volume.real Sneg) := by
    have hgrad_neg : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (-φ))‖ ≤ 1 := by
      simpa only [map_neg, W1p.gradient_neg, norm_neg] using hgrad
    have hneg := setLIntegral_exp_superlevel_le hα0 hα (-φ) hgrad_neg
    have hneg_apply : ∀ x, (-φ) x = -φ x := fun _ ↦ rfl
    have hset : {x : EuclideanSpace ℝ (Fin 2) | 1 < (-φ) x} = Sneg := by
      ext x
      simp only [Set.mem_ofPred_eq, hneg_apply, Sneg]
    have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (α * ((-φ) x) ^ 2) - 1)) = f := by
      ext x
      simp only [hneg_apply, neg_sq, f]
    simpa only [hset, hfun] using hneg
  have hvol_mul :
      (8 * Real.pi / (4 * Real.pi - α)) *
          Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) *
          (volume.real Spos + volume.real Sneg) ≤
        (8 * Real.pi / (4 * Real.pi - α)) *
          Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) *
          ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (volume_real_superlevel_add_sublevel_le φ) hCexp_nn
  calc ∫⁻ x, f x
      = ∫⁻ x in (univ : Set (EuclideanSpace ℝ (Fin 2))), f x := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in A0 ∪ (Spos ∪ Sneg), f x := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in A0, f x) + ∫⁻ x in Spos ∪ Sneg, f x := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in A0, f x) + ((∫⁻ x in Spos, f x) + ∫⁻ x in Sneg, f x) :=
          add_le_add le_rfl (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal ((Real.exp α - 1) *
            ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) +
          (ENNReal.ofReal ((8 * Real.pi / (4 * Real.pi - α)) *
              Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) * volume.real Spos) +
            ENNReal.ofReal ((8 * Real.pi / (4 * Real.pi - α)) *
              Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) * volume.real Sneg)) :=
          add_le_add hA0 (add_le_add hSpos hSneg)
    _ = ENNReal.ofReal
          ((Real.exp α - 1) * ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 +
            (8 * Real.pi / (4 * Real.pi - α)) *
              Real.exp (α * (α + 4 * Real.pi) / (4 * Real.pi - α)) *
              (volume.real Spos + volume.real Sneg)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hCexp_nn measureReal_nonneg)
              (mul_nonneg hCexp_nn measureReal_nonneg),
            ← mul_add,
            ← ENNReal.ofReal_add
              (mul_nonneg (sub_nonneg.2 (Real.one_le_exp hα0)) (sq_nonneg _))
              (mul_nonneg hCexp_nn (add_nonneg measureReal_nonneg measureReal_nonneg))]
    _ ≤ ENNReal.ofReal
          (wholeSpaceTMConst α * ‖W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [wholeSpaceTMConst_def, add_mul]
          exact add_le_add le_rfl hvol_mul

end TestFunctionEstimate

/-! ### 3. Sharp Subcritical Whole-Space Trudinger–Moser Inequality -/

section SharpWholeSpace

/-- **Whole-space planar Trudinger–Moser inequality (`ℝ≥0∞` form, explicit constant).**
For every `0 ≤ α < 4π` and every `u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ 1`,
`∫⁻ x, ENNReal.ofReal (exp(α (u x)²) - 1) ≤ ENNReal.ofReal (wholeSpaceTMConst α * ‖u‖_{L²}²)`. -/
theorem lintegral_exp_mul_sq_sub_one_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 4 * Real.pi)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hu : ‖W1p.gradient u‖ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤
      ENNReal.ofReal (wholeSpaceTMConst α * ‖W1p.value u‖ ^ 2) := by
  have hdense := W1p.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (p := (2 : ℝ≥0∞)) (by simp)
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1 (hdense u)
  choose φ hφ using hv_range
  have hval_lim : Tendsto (fun k ↦ W1p.value (v_seq k)) atTop (𝓝 (W1p.value u)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto u).comp hv_lim
  obtain ⟨ψ, hψ_mono, hψ_ae_top⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have hψ_ae := ae_of_ae_restrict_top hψ_ae_top
  let c : ℕ → ℝ := fun k ↦ (max 1 ‖W1p.gradient (v_seq (ψ k))‖)⁻¹
  have hc_pos : ∀ k, 0 < c k := fun k ↦
    inv_pos.2 (zero_lt_one.trans_le (le_max_left 1 _))
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hgrad_lim : Tendsto (fun k ↦ ‖W1p.gradient (v_seq (ψ k))‖) atTop
        (𝓝 ‖W1p.gradient u‖) := by
      simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL.continuous.norm.tendsto u).comp hv_lim).comp hψ_mono.tendsto_atTop
    have hmax_lim : Tendsto (fun k ↦ max 1 ‖W1p.gradient (v_seq (ψ k))‖) atTop (𝓝 1) := by
      simpa only [max_eq_left hu] using (tendsto_const_nhds (x := (1 : ℝ))).max hgrad_lim
    simpa only [inv_one] using hmax_lim.inv₀ one_ne_zero
  let φ_scaled : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := fun k ↦ c k • φ (ψ k)
  let F_seq : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal (Real.exp (α * (φ_scaled k x) ^ 2) - 1)
  let F_lim : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (Real.exp (α * (W1p.value u x) ^ 2) - 1)
  have hF_meas : ∀ k, AEMeasurable (F_seq k) volume := fun k ↦
    (ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp
        (continuous_const.mul ((φ_scaled k).continuous.pow 2))).sub
        continuous_const)).measurable.aemeasurable
  have hF_ae : ∀ᵐ x ∂volume, F_lim x = liminf (fun k ↦ F_seq k x) atTop := by
    have hphi_ae : ∀ᵐ x ∂volume, ∀ k, W1p.value (v_seq (ψ k)) x = φ (ψ k) x := by
      rw [ae_all_iff]
      intro k
      rw [← hφ (ψ k)]
      exact W1p.value_ofTestFunctionₗ_top_ae (φ (ψ k))
    filter_upwards [hψ_ae, hphi_ae] with x hx hpx
    have hscaled_lim : Tendsto (fun k ↦ φ_scaled k x) atTop (𝓝 (W1p.value u x)) := by
      have hmul : Tendsto (fun k ↦ c k * W1p.value (v_seq (ψ k)) x) atTop
          (𝓝 (1 * W1p.value u x)) := hc_lim.mul hx
      rw [one_mul] at hmul
      refine hmul.congr fun k ↦ ?_
      change c k * W1p.value (v_seq (ψ k)) x = c k * φ (ψ k) x
      rw [hpx k]
    have htend : Tendsto (fun k ↦ F_seq k x) atTop (𝓝 (F_lim x)) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (((Real.continuous_exp.tendsto _).comp
          ((hscaled_lim.pow 2).const_mul α)).sub tendsto_const_nhds))
    exact htend.liminf_eq.symm
  have hstep : ∀ k, ∫⁻ x, F_seq k x ≤
      ENNReal.ofReal
        (wholeSpaceTMConst α * ‖W1p.value (c k • v_seq (ψ k))‖ ^ 2) := fun k ↦ by
    have hof : W1p.ofTestFunctionₗ volume ⊤ 2 (φ_scaled k) = c k • v_seq (ψ k) := by
      dsimp only [φ_scaled]
      rw [map_smul, hφ (ψ k)]
    have hgrad_le : ‖W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 (φ_scaled k))‖ ≤ 1 := by
      rw [hof, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hc_pos k)]
      exact inv_mul_le_one_of_le₀ (le_max_right 1 _) (zero_le_one.trans (le_max_left 1 _))
    simpa only [F_seq, hof] using
      lintegral_exp_mul_sq_sub_one_ofTestFunction_le hα0 hα (φ_scaled k) hgrad_le
  have hrhs_lim :
      Tendsto (fun k ↦ ENNReal.ofReal
          (wholeSpaceTMConst α * ‖W1p.value (c k • v_seq (ψ k))‖ ^ 2))
        atTop (𝓝 (ENNReal.ofReal (wholeSpaceTMConst α * ‖W1p.value u‖ ^ 2))) := by
    have hv_norm : Tendsto (fun k ↦ ‖W1p.value (c k • v_seq (ψ k))‖) atTop
        (𝓝 ‖W1p.value u‖) := by
      have h1 : Tendsto (fun k ↦ c k * ‖W1p.value (v_seq (ψ k))‖) atTop
          (𝓝 (1 * ‖W1p.value u‖)) :=
        hc_lim.mul ((hval_lim.norm).comp hψ_mono.tendsto_atTop)
      rw [one_mul] at h1
      refine h1.congr fun k ↦ ?_
      symm
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hc_pos k)]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((hv_norm.pow 2).const_mul (wholeSpaceTMConst α))
  calc ∫⁻ x, F_lim x
      = ∫⁻ x, liminf (fun k ↦ F_seq k x) atTop := lintegral_congr_ae hF_ae
    _ ≤ liminf (fun k ↦ ∫⁻ x, F_seq k x) atTop := lintegral_liminf_le' hF_meas
    _ ≤ liminf (fun k ↦ ENNReal.ofReal
          (wholeSpaceTMConst α * ‖W1p.value (c k • v_seq (ψ k))‖ ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal (wholeSpaceTMConst α * ‖W1p.value u‖ ^ 2) := hrhs_lim.liminf_eq

private lemma integrable_exp_mul_sq_sub_one_of_norm_gradient_le_one {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < 4 * Real.pi)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hu : ‖W1p.gradient u‖ ≤ 1) :
    Integrable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume := by
  refine ⟨aestronglyMeasurable_exp_mul_sq_sub_one α u, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hα0 (sq_nonneg _))))]
  exact (lintegral_exp_mul_sq_sub_one_le hα0 hα u hu).trans_lt ENNReal.ofReal_lt_top

/-- **Whole-space planar Trudinger–Moser inequality (Bochner integral form, explicit constant).**
For every `0 ≤ α < 4π` and every `u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ 1`,
`∫ x, (exp(α (u x)²) - 1) ≤ wholeSpaceTMConst α * ‖u‖_{L²}²`. -/
theorem integral_exp_mul_sq_sub_one_le {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 4 * Real.pi)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hu : ‖W1p.gradient u‖ ≤ 1) :
    ∫ x, (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤
      wholeSpaceTMConst α * ‖W1p.value u‖ ^ 2 := by
  have hint := integrable_exp_mul_sq_sub_one_of_norm_gradient_le_one hα0 hα u hu
  have hlint := lintegral_exp_mul_sq_sub_one_le hα0 hα u hu
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg hα0 (sq_nonneg _))))] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (wholeSpaceTMConst_pos hα0 hα).le (sq_nonneg _))).1 hlint

/-- **Cao's sharp subcritical whole-space Trudinger–Moser inequality (uniform constant form).**
For every `M > 0` and `0 ≤ α < 4π`, there exists a constant `C > 0` such that every
`u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ 1` and `‖u‖_{L²(ℝ²)} ≤ M` satisfies
`Integrable (fun x ↦ exp(α (u x)²) - 1) volume` and `∫ x, (exp(α (u x)²) - 1) ≤ C`. -/
theorem exists_wholeSpace_trudingerMoser_const {M α : ℝ} (hM : 0 < M) (hα0 : 0 ≤ α)
    (hα : α < 4 * Real.pi) :
    ∃ C > 0, ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      ‖W1p.gradient u‖ ≤ 1 → ‖W1p.value u‖ ≤ M →
      Integrable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume ∧
        ∫ x, (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤ C := by
  refine ⟨wholeSpaceTMConst α * M ^ 2, mul_pos (wholeSpaceTMConst_pos hα0 hα) (sq_pos_of_pos hM),
    fun u hgrad hval ↦ ⟨integrable_exp_mul_sq_sub_one_of_norm_gradient_le_one hα0 hα u hgrad, ?_⟩⟩
  have hsq : ‖W1p.value u‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (W1p.value u)]) hval
  exact (integral_exp_mul_sq_sub_one_le hα0 hα u hgrad).trans
    (mul_le_mul_of_nonneg_left hsq (wholeSpaceTMConst_pos hα0 hα).le)

end SharpWholeSpace

/-! ### 4. Unconditional Exponential Integrability for Every `α ≥ 0` -/

section UnconditionalIntegrability

/-- **Unconditional planar exponential integrability.** For every `u ∈ W^{1,2}(ℝ²)` and every
`α ≥ 0` (arbitrarily large), the function `x ↦ exp(α (u x)²) - 1` is integrable on `ℝ²`. -/
theorem integrable_exp_mul_sq_sub_one
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2) {α : ℝ} (hα0 : 0 ≤ α) :
    Integrable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · exact (integrable_zero (EuclideanSpace ℝ (Fin 2)) ℝ volume).congr
      (Eventually.of_forall fun x ↦ by simp)
  set r : ℝ := Real.sqrt (Real.pi / α)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (div_pos Real.pi_pos hα_pos)
  have hr_sq : r ^ 2 = Real.pi / α := Real.sq_sqrt (div_pos Real.pi_pos hα_pos).le
  have hdense := W1p.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (p := (2 : ℝ≥0∞)) (by simp)
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (hdense u) r hr_pos
  set v : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 :=
    u - W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have hv_grad : ‖W1p.gradient v‖ ≤ r :=
    (W1p.norm_gradient_le v).trans (by simpa only [v, dist_eq_norm] using hdist.le)
  set w : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 := r⁻¹ • v
  have hw_grad : ‖W1p.gradient w‖ ≤ 1 := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr_pos)]
    exact inv_mul_le_one_of_le₀ hv_grad hr_pos.le
  obtain ⟨K, hK⟩ := φ.continuous.abs.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport.abs
  have hK_bound : ∀ x, |φ x| ≤ K := fun x ↦ hK ⟨x, rfl⟩
  have h2pi_lt : 2 * Real.pi < 4 * Real.pi := by linarith [Real.pi_pos]
  have hw_int : Integrable (fun x ↦ Real.exp (2 * Real.pi * (W1p.value w x) ^ 2) - 1) volume :=
    integrable_exp_mul_sq_sub_one_of_norm_gradient_le_one (by positivity) h2pi_lt w hw_grad
  set C0 : ℝ := Real.exp (2 * α * K ^ 2)
  have hdom : Integrable
      (fun x ↦ C0 * (Real.exp (2 * Real.pi * (W1p.value w x) ^ 2) - 1) +
        (2 * α * C0) * (φ x) ^ 2) volume :=
    (hw_int.const_mul C0).add ((integrable_sq_of_testFunction φ).const_mul (2 * α * C0))
  refine hdom.mono' (aestronglyMeasurable_exp_mul_sq_sub_one α u) ?_
  have hv_ae : ∀ᵐ x ∂volume, W1p.value v x = W1p.value u x - φ x := by
    filter_upwards [ae_of_ae_restrict_top (W1p.value_sub_ae u (W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
      W1p.value_ofTestFunctionₗ_top_ae (p := 2) φ] with x hsub hphi
    rw [hsub, Pi.sub_apply, hphi]
  have hw_ae : ∀ᵐ x ∂volume, W1p.value w x = r⁻¹ * W1p.value v x := by
    filter_upwards [ae_of_ae_restrict_top (W1p.value_smul_ae r⁻¹ v)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  filter_upwards [hv_ae, hw_ae] with x hxv hxw
  rw [Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hα0 (sq_nonneg _))))]
  have hsq_u : (W1p.value u x) ^ 2 ≤ 2 * (W1p.value v x) ^ 2 + 2 * (φ x) ^ 2 := by
    have hu_eq : W1p.value u x = W1p.value v x + φ x := by linarith only [hxv]
    rw [hu_eq]
    nlinarith only [sq_nonneg (W1p.value v x - φ x)]
  have hv_sq : 2 * α * (W1p.value v x) ^ 2 = 2 * Real.pi * (W1p.value w x) ^ 2 := by
    have hv_eq : W1p.value v x = r * W1p.value w x := by
      rw [hxw, mul_inv_cancel_left₀ hr_pos.ne']
    rw [hv_eq, mul_pow, hr_sq]
    field_simp [hα_pos.ne']
  have hphi_le : 2 * α * (φ x) ^ 2 ≤ 2 * α * K ^ 2 := by
    have hsq : (φ x) ^ 2 ≤ K ^ 2 := by
      have h1 : |φ x| ^ 2 ≤ K ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (φ x), hK_bound x]) (hK_bound x)
      simpa only [sq_abs] using h1
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hexp_le :
      Real.exp (α * (W1p.value u x) ^ 2) ≤
        Real.exp (2 * Real.pi * (W1p.value w x) ^ 2) * Real.exp (2 * α * (φ x) ^ 2) := by
    rw [← Real.exp_add, ← hv_sq]
    have hmul := mul_le_mul_of_nonneg_left hsq_u hα0
    exact Real.exp_le_exp.2 (by linarith only [hmul])
  have hterm1 :
      Real.exp (2 * α * (φ x) ^ 2) *
          (Real.exp (2 * Real.pi * (W1p.value w x) ^ 2) - 1) ≤
        C0 * (Real.exp (2 * Real.pi * (W1p.value w x) ^ 2) - 1) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hphi_le)
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))
  have hterm2 : Real.exp (2 * α * (φ x) ^ 2) - 1 ≤ (2 * α * C0) * (φ x) ^ 2 := by
    have h1 := exp_sub_one_le_mul_exp (2 * α * (φ x) ^ 2)
    have h2 : (2 * α * (φ x) ^ 2) * Real.exp (2 * α * (φ x) ^ 2) ≤
        (2 * α * (φ x) ^ 2) * C0 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hphi_le) (by positivity)
    linarith only [h1, h2]
  linarith only [hexp_le, hterm1, hterm2]

end UnconditionalIntegrability

/-! ### 5. Scaled Gradient Corollaries (`‖∇ u‖ ≤ R`, `α R² < 4π`) -/

section ScaledGradient

/-- **Scaled whole-space planar Trudinger–Moser inequality (`ℝ≥0∞` form).**
For `R > 0`, `0 ≤ α` with `α R² < 4π`, and `u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ R`,
`∫⁻ x, ENNReal.ofReal (exp(α (u x)²) - 1) ≤
  ENNReal.ofReal (wholeSpaceTMConst (α R²) / R² * ‖u‖_{L²}²)`. -/
theorem lintegral_exp_mul_sq_sub_one_le_of_grad_le {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α)
    (hα : α * R ^ 2 < 4 * Real.pi)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hu : ‖W1p.gradient u‖ ≤ R) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤
      ENNReal.ofReal (wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * ‖W1p.value u‖ ^ 2) := by
  set w : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 := R⁻¹ • u
  have hw_grad : ‖W1p.gradient w‖ ≤ 1 := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hR)]
    exact inv_mul_le_one_of_le₀ hu hR.le
  have h1 := lintegral_exp_mul_sq_sub_one_le (mul_nonneg hα0 (sq_nonneg R)) hα w hw_grad
  have hae : (fun x ↦ ENNReal.ofReal (Real.exp (α * (W1p.value u x) ^ 2) - 1)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (Real.exp ((α * R ^ 2) * (W1p.value w x) ^ 2) - 1)) := by
    filter_upwards [ae_of_ae_restrict_top (W1p.value_smul_ae R⁻¹ u)] with x hx
    have hxw : W1p.value w x = R⁻¹ * W1p.value u x := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    rw [hxw, mul_pow]
    congr 3
    field_simp [hR.ne']
  rw [lintegral_congr_ae hae]
  refine h1.trans_eq ?_
  have hw_val : ‖W1p.value w‖ ^ 2 = ‖W1p.value u‖ ^ 2 / R ^ 2 := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hR), mul_pow, inv_pow, div_eq_inv_mul]
  rw [hw_val]
  congr 1
  ring

/-- **Scaled whole-space planar Trudinger–Moser inequality (Bochner integral form).**
For `R > 0`, `0 ≤ α` with `α R² < 4π`, and `u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ R`,
`∫ x, (exp(α (u x)²) - 1) ≤ wholeSpaceTMConst (α R²) / R² * ‖u‖_{L²}²`. -/
theorem integral_exp_mul_sq_sub_one_le_of_grad_le {R α : ℝ} (hR : 0 < R) (hα0 : 0 ≤ α)
    (hα : α * R ^ 2 < 4 * Real.pi)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2)
    (hu : ‖W1p.gradient u‖ ≤ R) :
    ∫ x, (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤
      wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * ‖W1p.value u‖ ^ 2 := by
  have hint := integrable_exp_mul_sq_sub_one u hα0
  have hlint := lintegral_exp_mul_sq_sub_one_le_of_grad_le hR hα0 hα u hu
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦
      sub_nonneg.2 (Real.one_le_exp (mul_nonneg hα0 (sq_nonneg _))))] at hlint
  have hrhs_nn : 0 ≤ wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * ‖W1p.value u‖ ^ 2 :=
    mul_nonneg (div_nonneg (wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα).le
      (sq_nonneg R)) (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hlint

/-- **Uniform whole-space Trudinger–Moser bound for scaled gradient `‖∇ u‖ ≤ R`.**
For every `R > 0`, `M > 0`, and `0 ≤ α` with `α R² < 4π`, there exists a constant `C > 0` such
that every `u ∈ W^{1,2}(ℝ²)` with `‖∇ u‖_{L²(ℝ²)} ≤ R` and `‖u‖_{L²(ℝ²)} ≤ M` satisfies
`Integrable (fun x ↦ exp(α (u x)²) - 1) volume` and `∫ x, (exp(α (u x)²) - 1) ≤ C`. -/
theorem exists_wholeSpace_trudingerMoser_const_of_grad_le {R M α : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hα0 : 0 ≤ α) (hα : α * R ^ 2 < 4 * Real.pi) :
    ∃ C > 0, ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      ‖W1p.gradient u‖ ≤ R → ‖W1p.value u‖ ≤ M →
      Integrable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume ∧
        ∫ x, (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤ C := by
  have hC_pos : 0 < wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * M ^ 2 :=
    mul_pos (div_pos (wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα) (sq_pos_of_pos hR))
      (sq_pos_of_pos hM)
  refine ⟨wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * M ^ 2, hC_pos, fun u hgrad hval ↦
    ⟨integrable_exp_mul_sq_sub_one u hα0, ?_⟩⟩
  have hsq : ‖W1p.value u‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (W1p.value u)]) hval
  exact (integral_exp_mul_sq_sub_one_le_of_grad_le hR hα0 hα u hgrad).trans
    (mul_le_mul_of_nonneg_left hsq
      (div_nonneg (wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα).le (sq_nonneg R)))

end ScaledGradient

/-! ### 6. Domain-Authentic Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness on `ℝ²`.** There exists a nonzero `u ∈ W^{1,2}(ℝ²)` with
`‖∇ u‖_{L²(ℝ²)} ≤ 1` and `0 < ‖u‖_{L²(ℝ²)}` whose subcritical exponential integral at `α = 2π`
is strictly positive and bounded by `wholeSpaceTMConst (2π) * ‖u‖_{L²(ℝ²)}²`. -/
theorem exists_wholeSpace_trudingerMoser_witness :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      ‖W1p.gradient u‖ ≤ 1 ∧ 0 < ‖W1p.value u‖ ∧
        0 < ∫ x, (Real.exp (2 * Real.pi * (W1p.value u x) ^ 2) - 1) ∧
        ∫ x, (Real.exp (2 * Real.pi * (W1p.value u x) ^ 2) - 1) ≤
          wholeSpaceTMConst (2 * Real.pi) * ‖W1p.value u‖ ^ 2 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let v : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 :=
    W1p.ofTestFunctionₗ volume ⊤ 2 φ
  set c : ℝ := (max 1 ‖W1p.gradient v‖)⁻¹
  have hc_pos : 0 < c := inv_pos.2 (zero_lt_one.trans_le (le_max_left 1 _))
  let u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 := c • v
  have hu_grad : ‖W1p.gradient u‖ ≤ 1 := by
    rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 _) (zero_le_one.trans (le_max_left 1 _))
  have hu_ae : ∀ᵐ x ∂volume, W1p.value u x = c * b x := by
    filter_upwards [ae_of_ae_restrict_top (W1p.value_smul_ae c v),
      W1p.value_ofTestFunctionₗ_top_ae (p := 2) φ] with x h1 h2
    have h1' : W1p.value u x = c * W1p.value v x := by
      simpa only [u, Pi.smul_apply, smul_eq_mul] using h1
    have h2' : W1p.value v x = b x := h2
    rw [h1', h2']
  have hball_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hball_fin : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hval_sq_pos : 0 < ‖W1p.value u‖ ^ 2 := by
    have hsq_eq : ‖W1p.value u‖ ^ 2 = ∫ x, (W1p.value u x) ^ 2 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (W1p.integral_value_sq_eq_norm_value_sq u).symm
    rw [hsq_eq]
    have hint_u : Integrable (fun x ↦ (W1p.value u x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using (W1p.memLp_value u).integrable_sq
    have hind_int : Integrable
        ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ c ^ 2)) volume :=
      (integrableOn_const hball_fin).integrable_indicator measurableSet_ball
    have hle : ∀ᵐ x ∂volume,
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ c ^ 2) x ≤
          (W1p.value u x) ^ 2 := by
      filter_upwards [hu_ae] with x hx
      by_cases hbx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · rw [Set.indicator_of_mem hbx, hx, b.one_of_mem_closedBall (ball_subset_closedBall hbx),
          mul_one]
      · rw [Set.indicator_of_notMem hbx]
        exact sq_nonneg _
    have hlow : 0 < ∫ x, (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ c ^ 2) x := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      exact mul_pos hball_pos (sq_pos_of_pos hc_pos)
    exact hlow.trans_le (integral_mono_ae hind_int hint_u hle)
  have hu_val_pos : 0 < ‖W1p.value u‖ := by
    by_contra hle
    have h0 : ‖W1p.value u‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    rw [h0, zero_pow (by decide)] at hval_sq_pos
    exact lt_irrefl 0 hval_sq_pos
  have h2pi_nn : 0 ≤ 2 * Real.pi := by positivity
  have h2pi_lt : 2 * Real.pi < 4 * Real.pi := by linarith [Real.pi_pos]
  have hexp_pos : 0 < ∫ x, (Real.exp (2 * Real.pi * (W1p.value u x) ^ 2) - 1) := by
    set a : ℝ := Real.exp (2 * Real.pi * c ^ 2) - 1
    have ha_pos : 0 < a := sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
    have hind_int : Integrable
        ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ a)) volume :=
      (integrableOn_const hball_fin).integrable_indicator measurableSet_ball
    have hle : ∀ᵐ x ∂volume,
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ a) x ≤
          Real.exp (2 * Real.pi * (W1p.value u x) ^ 2) - 1 := by
      filter_upwards [hu_ae] with x hx
      by_cases hbx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · rw [Set.indicator_of_mem hbx, hx, b.one_of_mem_closedBall (ball_subset_closedBall hbx),
          mul_one]
      · rw [Set.indicator_of_notMem hbx]
        exact sub_nonneg.2 (Real.one_le_exp (by positivity))
    have hlow : 0 < ∫ x, (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ a) x := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
      exact mul_pos hball_pos ha_pos
    exact hlow.trans_le (integral_mono_ae hind_int (integrable_exp_mul_sq_sub_one u h2pi_nn) hle)
  exact ⟨u, hu_grad, hu_val_pos, hexp_pos,
    integral_exp_mul_sq_sub_one_le h2pi_nn h2pi_lt u hu_grad⟩

end Witness

end Sobolev

end
