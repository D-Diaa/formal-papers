/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hysteresis.PreisachArea

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Preisach Differential Sector Rate Bounds and Absolute Continuity

This module develops the differential regularity theory of the scalar Preisach hysteresis operator
`PaperLib.Hysteresis.preisachOperator` for bounded compactly supported measurable weights `μ`:

1. **Differential sector rate bounds** (`PaperLib.Hysteresis.preisachSlopeLower`,
   `PaperLib.Hysteresis.preisachSlopeUpper`, `PaperLib.Hysteresis.preisachSlopeLower_nonpos`,
   `PaperLib.Hysteresis.preisachSlopeUpper_nonneg`, `PaperLib.Hysteresis.preisachSlopeLower_dual`,
   `PaperLib.Hysteresis.preisachSlopeUpper_dual`): extrema of vertical and horizontal slice
   integrals of `μ` across `PaperLib.Hysteresis.preisachPlane` and reflection duality.
2. **Oscillation Lipschitz bounds, AC preservation, and differential sector theorem**
   (`PaperLib.Hysteresis.abs_preisachStaticOutput_sub_le`,
   `PaperLib.Hysteresis.abs_preisachOperator_sub_le`,
   `PaperLib.Hysteresis.abs_preisachOperator_sub_input_le`,
   `PaperLib.Hysteresis.absolutelyContinuousOnInterval_preisachOperator`,
   `PaperLib.Hysteresis.exists_preisach_deriv_sector`): uniform `4 * R * M * D`
   interface-oscillation and input-perturbation bounds, preservation of absolute continuity, and the
   almost-everywhere differential sector inequality `y'(t) = ψ(t) u'(t)` with `λ_m(μ) ≤ ψ(t) ≤
   λ_M(μ)`.

## Main declarations

* `PaperLib.Hysteresis.preisachSlopeLower`, `PaperLib.Hysteresis.preisachSlopeLower_def`,
  `PaperLib.Hysteresis.preisachSlopeUpper`, `PaperLib.Hysteresis.preisachSlopeUpper_def`
* `PaperLib.Hysteresis.preisachSlopeLower_dual`, `PaperLib.Hysteresis.preisachSlopeUpper_dual`,
  `PaperLib.Hysteresis.preisachSlopeLower_nonpos`, `PaperLib.Hysteresis.preisachSlopeUpper_nonneg`
* `PaperLib.Hysteresis.abs_preisachStaticOutput_sub_le`,
  `PaperLib.Hysteresis.abs_preisachOperator_sub_le`,
  `PaperLib.Hysteresis.abs_preisachOperator_sub_input_le`
* `PaperLib.Hysteresis.absolutelyContinuousOnInterval_preisachOperator`,
  `PaperLib.Hysteresis.exists_preisach_deriv_sector`
-/

public section

namespace PaperLib.Hysteresis

open Filter MeasureTheory Set
open scoped Interval NNReal Topology

private lemma continuous_sub_right' (r : ℝ) : Continuous (fun x : ℝ ↦ x - r) :=
  continuous_id.sub continuous_const

private lemma continuous_add_right' (r : ℝ) : Continuous (fun x : ℝ ↦ x + r) :=
  continuous_id.add continuous_const

private lemma monotone_add_right' (r : ℝ) : Monotone (fun x : ℝ ↦ x + r) :=
  fun _ _ h ↦ by linarith

/-! ### 1. Differential sector rate bounds -/

section SectorBounds

/-- Lower differential sector rate bound `λ_m(μ)` obtained from vertical and horizontal slice
integrals of `μ` across `PaperLib.Hysteresis.preisachPlane`. -/
noncomputable def preisachSlopeLower (μ : ℝ × ℝ → ℝ) : ℝ :=
  2 * min
    (sInf ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
    (sInf ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane))

/-- Definitional expansion of `PaperLib.Hysteresis.preisachSlopeLower`. -/
theorem preisachSlopeLower_def (μ : ℝ × ℝ → ℝ) :
    preisachSlopeLower μ =
      2 * min
        (sInf ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
        (sInf ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane)) := by rfl

/-- Upper differential sector rate bound `λ_M(μ)` obtained from vertical and horizontal slice
integrals of `μ` across `PaperLib.Hysteresis.preisachPlane`. -/
noncomputable def preisachSlopeUpper (μ : ℝ × ℝ → ℝ) : ℝ :=
  2 * max
    (sSup ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
    (sSup ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane))

/-- Definitional expansion of `PaperLib.Hysteresis.preisachSlopeUpper`. -/
theorem preisachSlopeUpper_def (μ : ℝ × ℝ → ℝ) :
    preisachSlopeUpper μ =
      2 * max
        (sSup ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
        (sSup ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane)) := by rfl

private lemma vert_slice_image_dual (μ : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (-β, -p.1)) '' preisachPlane =
      (fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨γ, κ⟩, hp, rfl⟩
    refine ⟨(-κ, -γ), ?_, ?_⟩
    · simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
    · simpa using
        (intervalIntegral.integral_comp_neg (fun α ↦ μ (α, -γ)) (a := κ) (b := γ)).symm
  · rintro ⟨⟨γ, κ⟩, hp, rfl⟩
    refine ⟨(-κ, -γ), ?_, ?_⟩
    · simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
    · simpa [neg_neg] using
        (intervalIntegral.integral_comp_neg (fun α ↦ μ (α, κ)) (a := -γ) (b := -κ))

private lemma horiz_slice_image_dual (μ : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (-p.2, -α)) '' preisachPlane =
      (fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨γ, κ⟩, hp, rfl⟩
    refine ⟨(-κ, -γ), ?_, ?_⟩
    · simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
    · simpa using
        (intervalIntegral.integral_comp_neg (fun β ↦ μ (-κ, β)) (a := κ) (b := γ)).symm
  · rintro ⟨⟨γ, κ⟩, hp, rfl⟩
    refine ⟨(-κ, -γ), ?_, ?_⟩
    · simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
    · simpa [neg_neg] using
        (intervalIntegral.integral_comp_neg (fun β ↦ μ (γ, β)) (a := -γ) (b := -κ))

/-- Reflection duality for `preisachSlopeLower`. -/
theorem preisachSlopeLower_dual (μ : ℝ × ℝ → ℝ) :
    preisachSlopeLower (fun p ↦ μ (-p.2, -p.1)) = preisachSlopeLower μ := by
  rw [preisachSlopeLower_def, preisachSlopeLower_def, vert_slice_image_dual,
    horiz_slice_image_dual, min_comm]

/-- Reflection duality for `preisachSlopeUpper`. -/
theorem preisachSlopeUpper_dual (μ : ℝ × ℝ → ℝ) :
    preisachSlopeUpper (fun p ↦ μ (-p.2, -p.1)) = preisachSlopeUpper μ := by
  rw [preisachSlopeUpper_def, preisachSlopeUpper_def, vert_slice_image_dual,
    horiz_slice_image_dual, max_comm]

private lemma vert_slice_abs_le {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) {γ κ : ℝ} (hκγ : κ < γ) :
    |∫ β in κ..γ, μ (γ, β)| ≤ 2 * R * M := by
  rw [intervalIntegral.integral_of_le hκγ.le]
  have hmeas : Measurable (fun β : ℝ ↦ μ (γ, β)) :=
    hμ_meas.comp (measurable_const.prodMk measurable_id)
  have hIoc_ne : volume (Ioc κ γ) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hae_lt : ∀ᵐ β ∂(volume.restrict (Ioc κ γ)), β ≠ γ :=
    ae_iff.mpr (by
      have hsing : volume {β : ℝ | ¬β ≠ γ} = 0 := by simp
      exact le_antisymm ((Measure.restrict_le_self _).trans hsing.le) bot_le)
  have hInt : IntegrableOn (fun β : ℝ ↦ μ (γ, β)) (Ioc κ γ) := by
    refine Integrable.mono' (integrableOn_const (C := M) (hs := hIoc_ne))
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_lt] with β hβ hne
    rw [Real.norm_eq_abs]
    exact hμ_bdd (γ, β) (mem_preisachPlane.mpr (lt_of_le_of_ne hβ.2 hne))
  have hae_le : ∀ᵐ β ∂(volume.restrict (Ioc κ γ)),
      ‖μ (γ, β)‖ ≤ Set.indicator (Icc (-R) R) (fun _ ↦ M) β := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_lt] with β hβ hne
    have hp : (γ, β) ∈ preisachPlane := mem_preisachPlane.mpr (lt_of_le_of_ne hβ.2 hne)
    rw [Real.norm_eq_abs]
    by_cases hβR : β ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hβR]
      exact hμ_bdd (γ, β) hp
    · rw [Set.indicator_of_notMem hβR]
      have hgt : R < |β| := by
        by_contra hle; push Not at hle; exact hβR (abs_le.mp hle)
      rw [hμ_supp (γ, β) hp (Or.inr hgt), abs_zero]
  have hInt_ind : IntegrableOn (Set.indicator (Icc (-R) R) (fun _ : ℝ ↦ M)) (Ioc κ γ) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (C := M)
        (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))).integrableOn
  rw [← Real.norm_eq_abs]
  calc ‖∫ β in Ioc κ γ, μ (γ, β)‖
      ≤ ∫ β in Ioc κ γ, ‖μ (γ, β)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ β in Ioc κ γ, Set.indicator (Icc (-R) R) (fun _ ↦ M) β :=
        integral_mono_ae hInt.norm hInt_ind hae_le
    _ = M * (volume.real (Ioc κ γ ∩ Icc (-R) R)) := by
        rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ M * (volume.real (Icc (-R) R)) :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono inter_subset_right
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          hM
    _ = 2 * R * M := by
        rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        ring

private lemma vert_slice_bddBelow {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) :
    BddBelow ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane) := by
  refine ⟨-(2 * R * M), ?_⟩
  rintro _ ⟨⟨γ, κ⟩, hp, rfl⟩
  exact (abs_le.mp (vert_slice_abs_le hμ_meas hR hM hμ_supp hμ_bdd (mem_preisachPlane.mp hp))).1

private lemma vert_slice_bddAbove {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) :
    BddAbove ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane) := by
  refine ⟨2 * R * M, ?_⟩
  rintro _ ⟨⟨γ, κ⟩, hp, rfl⟩
  exact (abs_le.mp (vert_slice_abs_le hμ_meas hR hM hμ_supp hμ_bdd (mem_preisachPlane.mp hp))).2

private lemma vert_slice_zero_outside {μ : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0) :
    (0 : ℝ) ∈ (fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane := by
  refine ⟨(R + 2, R + 1), by simp [mem_preisachPlane], ?_⟩
  dsimp only
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine integral_eq_zero_of_ae ?_
  have hae_lt : ∀ᵐ β ∂(volume.restrict (Ioc (R + 1) (R + 2))), β ≠ R + 2 :=
    ae_iff.mpr (by
      have hsing : volume {β : ℝ | ¬β ≠ R + 2} = 0 := by simp
      exact le_antisymm ((Measure.restrict_le_self _).trans hsing.le) bot_le)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_lt] with β hβ hne
  exact hμ_supp (R + 2, β) (mem_preisachPlane.mpr (lt_of_le_of_ne hβ.2 hne))
    (Or.inl (by rw [abs_of_nonneg (by linarith)]; linarith))

/-- For a bounded compactly supported measurable weight `μ`, `preisachSlopeLower μ ≤ 0`. -/
theorem preisachSlopeLower_nonpos {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) :
    preisachSlopeLower μ ≤ 0 := by
  rw [preisachSlopeLower_def]
  have hle := csInf_le (vert_slice_bddBelow hμ_meas hR hM hμ_supp hμ_bdd)
    (vert_slice_zero_outside hR hμ_supp)
  have hmin : min
      (sInf ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
      (sInf ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane)) ≤ 0 :=
    (min_le_left _ _).trans hle
  linarith

/-- For a bounded compactly supported measurable weight `μ`, `0 ≤ preisachSlopeUpper μ`. -/
theorem preisachSlopeUpper_nonneg {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) :
    0 ≤ preisachSlopeUpper μ := by
  rw [preisachSlopeUpper_def]
  have hge := le_csSup (vert_slice_bddAbove hμ_meas hR hM hμ_supp hμ_bdd)
    (vert_slice_zero_outside hR hμ_supp)
  have hmax : 0 ≤ max
      (sSup ((fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane))
      (sSup ((fun p : ℝ × ℝ ↦ ∫ α in p.2..p.1, μ (α, p.2)) '' preisachPlane)) :=
    hge.trans (le_max_left _ _)
  linarith

private lemma two_mul_vert_slice_mem_Icc {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M) {γ κ : ℝ} (hκγ : κ ≤ γ) :
    preisachSlopeLower μ ≤ 2 * ∫ β in κ..γ, μ (γ, β) ∧
      2 * ∫ β in κ..γ, μ (γ, β) ≤ preisachSlopeUpper μ := by
  rcases eq_or_lt_of_le hκγ with rfl | hlt
  · simp only [intervalIntegral.integral_same, mul_zero]
    exact ⟨preisachSlopeLower_nonpos hμ_meas hR hM hμ_supp hμ_bdd,
      preisachSlopeUpper_nonneg hμ_meas hR hM hμ_supp hμ_bdd⟩
  · have hp : (γ, κ) ∈ preisachPlane := mem_preisachPlane.mpr hlt
    have hmem : (∫ β in κ..γ, μ (γ, β)) ∈
        (fun p : ℝ × ℝ ↦ ∫ β in p.2..p.1, μ (p.1, β)) '' preisachPlane := ⟨(γ, κ), hp, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [preisachSlopeLower_def]
      gcongr
      exact (min_le_left _ _).trans
        (csInf_le (vert_slice_bddBelow hμ_meas hR hM hμ_supp hμ_bdd) hmem)
    · rw [preisachSlopeUpper_def]
      gcongr
      exact (le_csSup (vert_slice_bddAbove hμ_meas hR hM hμ_supp hμ_bdd) hmem).trans
        (le_max_left _ _)

end SectorBounds

/-! ### 2. Oscillation Lipschitz estimate, AC preservation, and differential sector theorem -/

section RegularityAndSector

private noncomputable def midHalfLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 + q.2, q.1 - q.2)
  invFun p := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  map_add' q₁ q₂ := by ext <;> simp <;> ring
  map_smul' c q := by ext <;> simp <;> ring
  left_inv q := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring

private noncomputable def midHalfEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  midHalfLinearEquiv.toContinuousLinearEquiv

private lemma midHalfEquiv_apply (q : ℝ × ℝ) : midHalfEquiv q = (q.1 + q.2, q.1 - q.2) := rfl

private lemma det_midHalfLinearEquiv :
    LinearMap.det (midHalfLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, midHalfLinearEquiv, Fin.isValue]
  norm_num

/-- Uniform interface oscillation estimate on static Preisach outputs: if `μ` is Borel measurable,
bounded by `M` on `preisachPlane`, and supported in `[-R, R]² ∩ preisachPlane`, then any two
interfaces `L₁, L₂` differing by at most `D` on `(0, R]` satisfy
`|preisachStaticOutput μ L₂ - preisachStaticOutput μ L₁| ≤ 4 * R * M * D`. -/
theorem abs_preisachStaticOutput_sub_le {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    (L₁ L₂ : PreisachInterface) {D : ℝ}
    (hD : ∀ r ∈ Ioc 0 R, |L₂.mid r - L₁.mid r| ≤ D) :
    |preisachStaticOutput μ L₂ - preisachStaticOutput μ L₁| ≤ 4 * R * M * D := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : ∀ L : PreisachInterface, preisachStaticOutput μ L = 0 := fun L ↦ by
      rw [preisachStaticOutput_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
      have hgt : 0 < |p.1| ∨ 0 < |p.2| := by
        by_contra hle; push Not at hle
        have h1 : p.1 = 0 := abs_nonpos_iff.mp hle.1
        have h2 : p.2 = 0 := abs_nonpos_iff.mp hle.2
        have hp' : p.2 < p.1 := mem_preisachPlane.mp hp
        linarith
      rw [hμ_supp p hp hgt, zero_mul]
    rw [hzero L₂, hzero L₁, sub_self, abs_zero]
    simp
  · have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD R ⟨hR_pos, le_rfl⟩)
    have hμ_int := integrableOn_preisachPlane_of_bounded_support hμ_meas hμ_supp hμ_bdd
    have hInt₁ := integrableOn_preisachStaticOutput hμ_int L₁
    have hInt₂ := integrableOn_preisachStaticOutput hμ_int L₂
    rw [preisachStaticOutput_def, preisachStaticOutput_def, ← integral_sub hInt₂ hInt₁]
    let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Ioc 0 R
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Ioc
    have hQ_sub : midHalfEquiv '' Q ⊆ preisachPlane := by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_preisachPlane, midHalfEquiv_apply]
      linarith [hq.2.1]
    have hQ_img_meas : MeasurableSet (midHalfEquiv '' Q) :=
      midHalfEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hQ_meas
    let diffFun : ℝ × ℝ → ℝ := fun p ↦
      μ p * (if (p.1 + p.2) / 2 < L₂.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1) -
      μ p * (if (p.1 + p.2) / 2 < L₁.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1)
    have h_off_zero : ∀ p ∈ preisachPlane \ midHalfEquiv '' Q, diffFun p = 0 := by
      intro p hp
      by_cases hsupp : R < |p.1| ∨ R < |p.2|
      · simp [diffFun, hμ_supp p hp.1 hsupp]
      · exfalso
        push Not at hsupp
        refine hp.2 ⟨midHalfEquiv.symm p, ⟨?_, ?_⟩, midHalfEquiv.apply_symm_apply p⟩
        · have hm : |(p.1 + p.2) / 2| ≤ R := by
            calc |(p.1 + p.2) / 2| = |p.1 + p.2| / 2 := abs_div _ 2 |>.trans (by simp)
              _ ≤ (|p.1| + |p.2|) / 2 := by gcongr; exact abs_add_le _ _
              _ ≤ (R + R) / 2 := by gcongr; exacts [hsupp.1, hsupp.2]
              _ = R := by ring
          exact abs_le.mp hm
        · have hr_pos : 0 < (p.1 - p.2) / 2 := half_pos (sub_pos.mpr (mem_preisachPlane.mp hp.1))
          have hr_le : (p.1 - p.2) / 2 ≤ R := by
            calc (p.1 - p.2) / 2 ≤ |p.1 - p.2| / 2 := by gcongr; exact le_abs_self _
              _ ≤ (|p.1| + |p.2|) / 2 := by gcongr; exact abs_sub _ _
              _ ≤ (R + R) / 2 := by gcongr; exacts [hsupp.1, hsupp.2]
              _ = R := by ring
          exact ⟨hr_pos, hr_le⟩
    have h_split : ∫ p in preisachPlane, diffFun p = ∫ p in midHalfEquiv '' Q, diffFun p := by
      have hInt_diff := hInt₂.sub hInt₁
      have h1 := setIntegral_union disjoint_sdiff_self_right
        (measurableSet_preisachPlane.diff hQ_img_meas)
        (hInt_diff.mono_set hQ_sub) (hInt_diff.mono_set sdiff_subset)
      rw [union_sdiff_cancel hQ_sub] at h1
      change ∫ p in preisachPlane, diffFun p =
        (∫ p in midHalfEquiv '' Q, diffFun p) +
          ∫ p in preisachPlane \ midHalfEquiv '' Q, diffFun p at h1
      rw [h1, setIntegral_eq_zero_of_forall_eq_zero h_off_zero, add_zero]
    let g : ℝ × ℝ → ℝ := fun q ↦
      μ (q.1 + q.2, q.1 - q.2) *
        ((if q.1 < L₂.mid q.2 then (1 : ℝ) else -1) - (if q.1 < L₁.mid q.2 then (1 : ℝ) else -1))
    have h_img_eq : ∫ p in midHalfEquiv '' Q, diffFun p = 2 * ∫ q in Q, g q := by
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hQ_meas
        (fun q _ ↦ midHalfEquiv.hasFDerivWithinAt) midHalfEquiv.injective.injOn,
        ← integral_const_mul]
      refine setIntegral_congr_fun hQ_meas fun q _ ↦ ?_
      change |(LinearMap.det (midHalfLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))| •
          diffFun (midHalfEquiv q) = 2 * g q
      rw [det_midHalfLinearEquiv, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        smul_eq_mul, midHalfEquiv_apply]
      dsimp only [diffFun, g]
      have h1 : (q.1 + q.2 + (q.1 - q.2)) / 2 = q.1 := by ring
      have h2 : (q.1 + q.2 - (q.1 - q.2)) / 2 = q.2 := by ring
      rw [h1, h2]
      ring
    have hg_meas : Measurable g := by
      refine (hμ_meas.comp ((measurable_fst.add measurable_snd).prodMk
        (measurable_fst.sub measurable_snd))).mul ?_
      refine (Measurable.ite
          (measurableSet_lt measurable_fst (L₂.continuous.measurable.comp measurable_snd))
          measurable_const measurable_const).sub
        (Measurable.ite
          (measurableSet_lt measurable_fst (L₁.continuous.measurable.comp measurable_snd))
          measurable_const measurable_const)
    have hswap_vol : volume (Ioc 0 R ×ˢ Icc (-R) R) ≠ ⊤ := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hg_swap_int : IntegrableOn (fun q : ℝ × ℝ ↦ g q.swap) (Ioc 0 R ×ˢ Icc (-R) R) := by
      refine Integrable.mono' (integrableOn_const (C := 2 * M) (hs := hswap_vol))
        (hg_meas.comp measurable_swap).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with q hq
      rw [Real.norm_eq_abs]
      dsimp only [g, Prod.swap]
      have hp : (q.2 + q.1, q.2 - q.1) ∈ preisachPlane := by
        simp only [mem_preisachPlane]; linarith [hq.1.1]
      have hite : |(if q.2 < L₂.mid q.1 then (1 : ℝ) else -1) -
          (if q.2 < L₁.mid q.1 then (1 : ℝ) else -1)| ≤ 2 := by
        split_ifs <;> norm_num
      rw [abs_mul]
      exact (mul_le_mul (hμ_bdd _ hp) hite (abs_nonneg _) hM).trans_eq (mul_comm M 2)
    have h_fub : ∫ q in Q, g q = ∫ r in Ioc 0 R, ∫ m in Icc (-R) R, g (m, r) := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hg_swap_int ⊢
      rw [← setIntegral_prod_swap (Icc (-R) R) (Ioc 0 R) g]
      exact setIntegral_prod (fun q : ℝ × ℝ ↦ g q.swap) hg_swap_int
    have h_slice_bound : ∀ r ∈ Ioc 0 R, ‖∫ m in Icc (-R) R, g (m, r)‖ ≤ 2 * M * D := by
      intro r hr
      let a := min (L₁.mid r) (L₂.mid r)
      let b := max (L₁.mid r) (L₂.mid r)
      have hab : a ≤ b := min_le_max
      have hgm_int : IntegrableOn (fun m : ℝ ↦ g (m, r)) (Icc (-R) R) := by
        have hm_vol : volume (Icc (-R) R) ≠ ⊤ := by
          rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
        refine Integrable.mono' (integrableOn_const (C := 2 * M) (hs := hm_vol))
          (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with m _
        rw [Real.norm_eq_abs]
        dsimp only [g]
        have hp : (m + r, m - r) ∈ preisachPlane := by
          simp only [mem_preisachPlane]; linarith [hr.1]
        have hite : |(if m < L₂.mid r then (1 : ℝ) else -1) -
            (if m < L₁.mid r then (1 : ℝ) else -1)| ≤ 2 := by
          split_ifs <;> norm_num
        rw [abs_mul]
        exact (mul_le_mul (hμ_bdd _ hp) hite (abs_nonneg _) hM).trans_eq (mul_comm M 2)
      have hInd_int : IntegrableOn (Set.indicator (Ioc a b) (fun _ : ℝ ↦ 2 * M)) (Icc (-R) R) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (C := 2 * M)
            (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).integrableOn
      have hne1 : ∀ᵐ m ∂(volume.restrict (Icc (-R) R)), m ≠ L₁.mid r :=
        ae_iff.mpr (by
          have hsing : volume {m : ℝ | ¬m ≠ L₁.mid r} = 0 := by simp
          exact le_antisymm ((Measure.restrict_le_self _).trans hsing.le) bot_le)
      have hne2 : ∀ᵐ m ∂(volume.restrict (Icc (-R) R)), m ≠ L₂.mid r :=
        ae_iff.mpr (by
          have hsing : volume {m : ℝ | ¬m ≠ L₂.mid r} = 0 := by simp
          exact le_antisymm ((Measure.restrict_le_self _).trans hsing.le) bot_le)
      have hae_le : ∀ᵐ m ∂(volume.restrict (Icc (-R) R)),
          ‖g (m, r)‖ ≤ Set.indicator (Ioc a b) (fun _ ↦ 2 * M) m := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne1, hne2] with m _ hm1 hm2
        rw [Real.norm_eq_abs]
        dsimp only [g]
        have hp : (m + r, m - r) ∈ preisachPlane := by
          simp only [mem_preisachPlane]; linarith [hr.1]
        by_cases hm_in : m ∈ Ioc a b
        · rw [Set.indicator_of_mem hm_in, abs_mul]
          have hite : |(if m < L₂.mid r then (1 : ℝ) else -1) -
              (if m < L₁.mid r then (1 : ℝ) else -1)| ≤ 2 := by
            split_ifs <;> norm_num
          exact (mul_le_mul (hμ_bdd _ hp) hite (abs_nonneg _) hM).trans_eq (mul_comm M 2)
        · rw [Set.indicator_of_notMem hm_in]
          have hdiff0 : (if m < L₂.mid r then (1 : ℝ) else -1) -
              (if m < L₁.mid r then (1 : ℝ) else -1) = 0 := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hm_in
            rcases hm_in with hle_a | hgt_b
            · have hm_ne_a : m ≠ a := by
                dsimp only [a]
                rcases min_cases (L₁.mid r) (L₂.mid r) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
                exacts [hm1, hm2]
              have hm_lt_a : m < a := lt_of_le_of_ne hle_a hm_ne_a
              have hlt1 : m < L₁.mid r := lt_of_lt_of_le hm_lt_a (min_le_left _ _)
              have hlt2 : m < L₂.mid r := lt_of_lt_of_le hm_lt_a (min_le_right _ _)
              simp [hlt1, hlt2]
            · have hnot1 : ¬ m < L₁.mid r := not_lt.mpr (le_trans (le_max_left _ _) hgt_b.le)
              have hnot2 : ¬ m < L₂.mid r := not_lt.mpr (le_trans (le_max_right _ _) hgt_b.le)
              simp [hnot1, hnot2]
          rw [hdiff0, mul_zero, abs_zero]
      calc ‖∫ m in Icc (-R) R, g (m, r)‖
          ≤ ∫ m in Icc (-R) R, ‖g (m, r)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ m in Icc (-R) R, Set.indicator (Ioc a b) (fun _ ↦ 2 * M) m :=
            integral_mono_ae hgm_int.norm hInd_int hae_le
        _ ≤ ∫ m : ℝ, Set.indicator (Ioc a b) (fun _ ↦ 2 * M) m := by
            refine setIntegral_le_integral ?_ ?_
            · rw [integrable_indicator_iff measurableSet_Ioc]
              exact integrableOn_const (C := 2 * M)
                (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            · exact Eventually.of_forall fun m ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) m
        _ = (2 * M) * (b - a) := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
              measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
              mul_comm]
        _ = 2 * M * |L₂.mid r - L₁.mid r| := by
            rw [max_sub_min_eq_abs, abs_sub_comm]
        _ ≤ 2 * M * D := by gcongr; exact hD r hr
    have houter_int : IntegrableOn (fun r ↦ ‖∫ m in Icc (-R) R, g (m, r)‖) (Ioc 0 R) := by
      have hg_fub_int : IntegrableOn (fun r ↦ ∫ m in Icc (-R) R, g (m, r)) (Ioc 0 R) := by
        rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hg_swap_int
        exact hg_swap_int.integral_prod_left
      exact hg_fub_int.norm
    have hIoc_vol : volume (Ioc 0 R) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have h_outer_le : ∫ r in Ioc 0 R, ‖∫ m in Icc (-R) R, g (m, r)‖ ≤
        ∫ _ in Ioc 0 R, (2 * M * D) :=
      setIntegral_mono_on houter_int (integrableOn_const (C := 2 * M * D) (hs := hIoc_vol))
        measurableSet_Ioc h_slice_bound
    have h_rhs : ∫ _ in Ioc 0 R, (2 * M * D) = R * (2 * M * D) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hR_pos.le]
    rw [h_split, h_img_eq, h_fub, ← Real.norm_eq_abs, norm_mul]
    calc ‖(2 : ℝ)‖ * ‖∫ r in Ioc 0 R, ∫ m in Icc (-R) R, g (m, r)‖
        ≤ 2 * ∫ r in Ioc 0 R, ‖∫ m in Icc (-R) R, g (m, r)‖ := by
            rw [Real.norm_of_nonneg (by norm_num)]
            gcongr
            exact norm_integral_le_integral_norm _
      _ ≤ 2 * (R * (2 * M * D)) := by gcongr; exact h_outer_le.trans_eq h_rhs
      _ = 4 * R * M * D := by ring

/-- Time-increment oscillation Lipschitz estimate:
`|preisachOperator μ u L₀ t₂ - preisachOperator μ u L₀ t₁| ≤ 4 * R * M * D` whenever `0 ≤ t₁ ≤ t₂`
and `|u τ - u t₁| ≤ D` on `[t₁, t₂]`. -/
theorem abs_preisachOperator_sub_le {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t₁ t₂ D : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hD : ∀ τ ∈ Icc t₁ t₂, |u τ - u t₁| ≤ D) :
    |preisachOperator μ u L₀ t₂ - preisachOperator μ u L₀ t₁| ≤ 4 * R * M * D := by
  rw [preisachOperator_eq_staticOutput μ hu_cont L₀ (le_trans ht₁ ht₁₂),
    preisachOperator_eq_staticOutput μ hu_cont L₀ ht₁]
  exact abs_preisachStaticOutput_sub_le hμ_meas hR hM hμ_supp hμ_bdd
    (preisachInterfaceAt u L₀ t₁) (preisachInterfaceAt u L₀ t₂) fun r hr ↦
      abs_preisachInterfaceAt_mid_sub_le hu_cont L₀ ht₁ ht₁₂ hD hr.1.le

/-- Input-perturbation oscillation Lipschitz estimate: if `u₁, u₂` are continuous on `[0, ∞)` and
differ by at most `D ≥ 0` on `[0, τ]`, then
`|preisachOperator μ u₁ L₀ τ - preisachOperator μ u₂ L₀ τ| ≤ 4 * R * M * D`. -/
theorem abs_preisachOperator_sub_input_le {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ (Ici 0)) (hu₂ : ContinuousOn u₂ (Ici 0))
    (L₀ : PreisachInterface) {τ D : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (hu_diff : ∀ s ∈ Icc 0 τ, |u₁ s - u₂ s| ≤ D) :
    |preisachOperator μ u₁ L₀ τ - preisachOperator μ u₂ L₀ τ| ≤ 4 * R * M * D := by
  rw [preisachOperator_eq_staticOutput μ hu₁ L₀ hτ, preisachOperator_eq_staticOutput μ hu₂ L₀ hτ]
  refine abs_preisachStaticOutput_sub_le hμ_meas hR hM hμ_supp hμ_bdd
    (preisachInterfaceAt u₂ L₀ τ) (preisachInterfaceAt u₁ L₀ τ) fun r hr ↦ ?_
  rw [preisachInterfaceAt_mid_of_pos hu₁ L₀ hτ hr.1,
    preisachInterfaceAt_mid_of_pos hu₂ L₀ hτ hr.1]
  have hlip_r : LipschitzWith 1 (fun x : ℝ ↦ x - r) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
  have hlip_l : LipschitzWith 1 (fun x : ℝ ↦ x + r) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by simp [Real.dist_eq]
  have hstab := abs_generalizedPlay_sub_le_of_lipschitzWith
    (fun _ _ h ↦ sub_le_sub_right h r) (monotone_add_right' r) (fun x ↦ by linarith [hr.1])
    hlip_r hlip_l hu₁ hu₂ (L₀.mid r) (L₀.mid r) le_rfl hτ hD hu_diff
  have h0 : |generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u₁ (L₀.mid r) 0 -
      generalizedPlay (fun x ↦ x - r) (fun x ↦ x + r) u₂ (L₀.mid r) 0| ≤ D := by
    rw [generalizedPlay_zero, generalizedPlay_zero]
    have hcl := abs_playClamp_sub_le (fun x : ℝ ↦ x - r) (fun x : ℝ ↦ x + r)
      (u₁ 0) (u₂ 0) (L₀.mid r) (L₀.mid r)
    simp only [sub_self, abs_zero] at hcl
    have hsub1 : |(u₁ 0 + r) - (u₂ 0 + r)| = |u₁ 0 - u₂ 0| := by congr 1; ring
    have hsub2 : |(u₁ 0 - r) - (u₂ 0 - r)| = |u₁ 0 - u₂ 0| := by congr 1; ring
    rw [hsub1, hsub2, max_self, max_eq_right (abs_nonneg _)] at hcl
    exact hcl.trans (hu_diff 0 ⟨le_rfl, hτ⟩)
  refine hstab.trans ?_
  simp only [NNReal.coe_one, one_mul]
  exact max_le h0 le_rfl

/-- Absolute continuity preservation: if `u` is continuous on `[0, ∞)` and absolutely continuous on
`[a, b] ⊆ [0, ∞)`, then `preisachOperator μ u L₀` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_preisachOperator {μ : ℝ × ℝ → ℝ}
    (hμ_meas : Measurable μ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu_ac : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (preisachOperator μ u L₀) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  let C : ℝ := 4 * R * M + 1
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hδ_ac⟩ :=
    (absolutelyContinuousOnInterval_iff u a b).mp hu_ac (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  rcases E with ⟨n, I⟩
  have hmax : ∀ i : ℕ, ∃ τ : ℝ, i ∈ Finset.range n →
      τ ∈ Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2) ∧
        ∀ s ∈ Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2),
          |u s - u (min (I i).1 (I i).2)| ≤ |u τ - u (min (I i).1 (I i).2)| := by
    intro i
    by_cases hi : i ∈ Finset.range n
    · have hs_mem : min (I i).1 (I i).2 ∈ Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2) :=
        left_mem_Icc.mpr min_le_max
      have hsub : Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2) ⊆ Ici 0 := fun s hs ↦ by
        have hm := hE.1 i hi
        rw [uIcc_of_le hab] at hm
        exact le_trans ha (le_trans (le_min hm.1.1 hm.2.1) hs.1)
      have hcont : ContinuousOn (fun s ↦ |u s - u (min (I i).1 (I i).2)|)
          (Icc (min (I i).1 (I i).2) (max (I i).1 (I i).2)) :=
        ((hu_cont.mono hsub).sub continuousOn_const).abs
      obtain ⟨τ, hτ_mem, hτ_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨min (I i).1 (I i).2, hs_mem⟩ hcont
      exact ⟨τ, fun _ ↦ ⟨hτ_mem, fun s hs ↦ hτ_max hs⟩⟩
    · exact ⟨a, fun h ↦ absurd h hi⟩
  choose τ hτ using hmax
  let J : ℕ → ℝ × ℝ := fun i ↦
    if i ∈ Finset.range n then (min (I i).1 (I i).2, τ i) else (a, a)
  have hJ_mem : (n, J) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · simp only [J, hi, ↓reduceIte]
      have hm := hE.1 i hi
      rw [uIcc_of_le hab] at hm ⊢
      have hmin_mem : min (I i).1 (I i).2 ∈ Icc a b :=
        ⟨le_min hm.1.1 hm.2.1, min_le_of_left_le hm.1.2⟩
      have hmax_mem : max (I i).1 (I i).2 ∈ Icc a b :=
        ⟨le_max_of_le_left hm.1.1, max_le hm.1.2 hm.2.2⟩
      exact ⟨hmin_mem, ⟨le_trans hmin_mem.1 (hτ i hi).1.1,
        le_trans (hτ i hi).1.2 hmax_mem.2⟩⟩
    · have hi' : i ∈ Finset.range n := hi
      have hj' : j ∈ Finset.range n := hj
      have hJi : J i = (min (I i).1 (I i).2, τ i) := by simp only [J, hi', ↓reduceIte]
      have hJj : J j = (min (I j).1 (I j).2, τ j) := by simp only [J, hj', ↓reduceIte]
      change Disjoint (uIoc (J i).1 (J i).2) (uIoc (J j).1 (J j).2)
      rw [hJi, hJj]
      have hsub1 : uIoc (min (I i).1 (I i).2) (τ i) ⊆ uIoc (I i).1 (I i).2 := by
        rw [uIoc_of_le (hτ i hi').1.1]
        exact Ioc_subset_Ioc_right (hτ i hi').1.2
      have hsub2 : uIoc (min (I j).1 (I j).2) (τ j) ⊆ uIoc (I j).1 (I j).2 := by
        rw [uIoc_of_le (hτ j hj').1.1]
        exact Ioc_subset_Ioc_right (hτ j hj').1.2
      exact (hE.2 hi hj hij).mono hsub1 hsub2
  have hJ_len : ∑ i ∈ Finset.range n, dist (J i).1 (J i).2 < δ := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi ↦ ?_) hlen
    simp only [J, hi, ↓reduceIte, Real.dist_eq]
    rw [abs_sub_comm (min (I i).1 (I i).2) (τ i),
      abs_of_nonneg (sub_nonneg.mpr (hτ i hi).1.1)]
    have hmax_eq : |(I i).1 - (I i).2| = max (I i).1 (I i).2 - min (I i).1 (I i).2 := by
      rcases le_total (I i).1 (I i).2 with h | h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h, min_eq_left h]
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]
    rw [hmax_eq]
    exact sub_le_sub_right (hτ i hi).1.2 _
  have hu_sum := hδ_ac (n, J) hJ_mem hJ_len
  let y : ℝ → ℝ := preisachOperator μ u L₀
  have hterm : ∀ i ∈ Finset.range n,
      dist (y (I i).1) (y (I i).2) ≤ (4 * R * M) * dist (u (J i).1) (u (J i).2) := by
    intro i hi
    have hm := hE.1 i hi
    rw [uIcc_of_le hab] at hm
    have hmin_0 : 0 ≤ min (I i).1 (I i).2 := le_trans ha (le_min hm.1.1 hm.2.1)
    have hle_minmax : min (I i).1 (I i).2 ≤ max (I i).1 (I i).2 := min_le_max
    have hosc := abs_preisachOperator_sub_le hμ_meas hR hM hμ_supp hμ_bdd hu_cont L₀
      hmin_0 hle_minmax (hτ i hi).2
    have hdist_y : dist (y (I i).1) (y (I i).2) =
        |y (max (I i).1 (I i).2) - y (min (I i).1 (I i).2)| := by
      rw [Real.dist_eq]
      rcases le_total (I i).1 (I i).2 with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12, abs_sub_comm]
      · rw [max_eq_left h21, min_eq_right h21]
    have hdist_u : dist (u (J i).1) (u (J i).2) = |u (τ i) - u (min (I i).1 (I i).2)| := by
      simp only [J, hi, ↓reduceIte, Real.dist_eq, abs_sub_comm]
    rw [hdist_y, hdist_u]
    exact hosc
  calc ∑ i ∈ Finset.range n, dist (y (I i).1) (y (I i).2)
      ≤ ∑ i ∈ Finset.range n, (4 * R * M) * dist (u (J i).1) (u (J i).2) :=
          Finset.sum_le_sum hterm
    _ = (4 * R * M) * ∑ i ∈ Finset.range n, dist (u (J i).1) (u (J i).2) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * R * M) * (ε / C) := by gcongr
    _ < C * (ε / C) := by gcongr; linarith
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma deriv_preisachOperator_eq_zero_of_deriv_eq_zero {μ : ℝ × ℝ → ℝ}
    (hμ_meas : Measurable μ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t : ℝ} (ht : 0 ≤ t) (hdu : DifferentiableAt ℝ u t)
    (hdy : DifferentiableAt ℝ (preisachOperator μ u L₀) t)
    (h0 : deriv u t = 0) :
    deriv (preisachOperator μ u L₀) t = 0 := by
  let y : ℝ → ℝ := preisachOperator μ u L₀
  have hbound : ∀ ε > 0, |deriv y t| ≤ ε := by
    intro ε hε
    let K : ℝ := 4 * R * M + 1
    have hK : 0 < K := by positivity
    have hslope_u := hdu.hasDerivAt.tendsto_slope_zero_right
    rw [h0] at hslope_u
    obtain ⟨δ, hδ, hδ_u⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_u (ε / K) (div_pos hε hK)
    have hslope_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (deriv y t)) :=
      hdy.hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), |h⁻¹ • (y (t + h) - y t)| ≤ ε := by
      have hIoo : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
      filter_upwards [hIoo] with h hh
      have hD : ∀ τ ∈ Icc t (t + h), |u τ - u t| ≤ (ε / K) * h := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | htτ
        · rw [sub_self, abs_zero]
          exact mul_nonneg (div_nonneg hε.le hK.le) hh.1.le
        · set s : ℝ := τ - t
          have hs_mem : s ∈ Ioi (0 : ℝ) := sub_pos.mpr htτ
          have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem]; linarith [hτ.2, hh.2]
          have hsu := hδ_u hs_mem hs_dist
          rw [Real.dist_eq, sub_zero, smul_eq_mul, add_sub_cancel] at hsu
          have hsu' : |s⁻¹ * (u τ - u t)| < ε / K := hsu
          rw [abs_mul, abs_inv, abs_of_pos hs_mem] at hsu'
          have hle1 : |u τ - u t| < (ε / K) * s := by
            calc |u τ - u t| = s * (s⁻¹ * |u τ - u t|) := by
                  rw [← mul_assoc, mul_inv_cancel₀ hs_mem.ne', one_mul]
              _ < s * (ε / K) := mul_lt_mul_of_pos_left hsu' hs_mem
              _ = (ε / K) * s := mul_comm _ _
          exact hle1.le.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity))
      have hosc := abs_preisachOperator_sub_le hμ_meas hR hM hμ_supp hμ_bdd hu_cont L₀
        ht (by linarith [hh.1]) hD
      rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hh.1]
      calc h⁻¹ * |y (t + h) - y t|
          ≤ h⁻¹ * (4 * R * M * ((ε / K) * h)) :=
            mul_le_mul_of_nonneg_left hosc (inv_nonneg.mpr hh.1.le)
        _ = (4 * R * M / K) * ε := by
            field_simp [hh.1.ne', hK.ne']
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hK).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    have hnorm : Tendsto (fun h : ℝ ↦ |h⁻¹ • (y (t + h) - y t)|) (𝓝[>] 0) (𝓝 |deriv y t|) :=
      hslope_y.abs
    exact le_of_tendsto hnorm hev
  by_contra hne
  have hpos : 0 < |deriv y t| := abs_pos.mpr hne
  linarith [hbound (|deriv y t| / 2) (half_pos hpos)]

private lemma preisach_sector_of_deriv_pos {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {t : ℝ} (ht : 0 ≤ t) (hdu : DifferentiableAt ℝ u t)
    (hdy : DifferentiableAt ℝ (preisachOperator μ u L₀) t) (hc : 0 < deriv u t) :
    preisachSlopeLower μ * deriv u t ≤ deriv (preisachOperator μ u L₀) t ∧
      deriv (preisachOperator μ u L₀) t ≤ preisachSlopeUpper μ * deriv u t := by
  let y : ℝ → ℝ := preisachOperator μ u L₀
  let c : ℝ := deriv u t
  let L_t : PreisachInterface := preisachInterfaceAt u L₀ t
  let v : ℝ → ℝ := fun s ↦ u t + c * s
  have hv_cont : ContinuousOn v (Ici 0) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have hμ_int : IntegrableOn μ preisachPlane :=
    integrableOn_preisachPlane_of_bounded_support hμ_meas hμ_supp hμ_bdd
  have hL_t_zero : L_t.mid 0 = u t := preisachInterfaceAt_mid_zero hu_cont L₀ ht
  have hv_slice : ∀ h : ℝ, 0 < h →
      preisachSlopeLower μ * (c * h) ≤ preisachOperator μ v L_t h - preisachStaticOutput μ L_t ∧
        preisachOperator μ v L_t h - preisachStaticOutput μ L_t ≤
          preisachSlopeUpper μ * (c * h) := by
    intro h hh
    let L_h : PreisachInterface := preisachInterfaceAt v L_t h
    have hL_h_mid : ∀ {r : ℝ}, 0 < r → L_h.mid r = max (u t + c * h - r) (L_t.mid r) := by
      intro r hr
      rw [preisachInterfaceAt_mid_of_pos hv_cont L_t hh.le hr]
      have hv_mono : MonotoneOn v (Icc 0 h) := fun s₁ _ s₂ _ h12 ↦ by
        dsimp only [v]; linarith [mul_le_mul_of_nonneg_left h12 hc.le]
      have hw₀ : L_t.mid r ∈ Icc (v 0 - r) (v 0 + r) := by
        simpa [v, hL_t_zero] using L_t.mem_Icc_mid_zero hr.le
      have hmax := generalizedPlay_eq_max_of_monotoneOn (fun _ _ h ↦ sub_le_sub_right h r)
        (monotone_add_right' r) (fun x ↦ by linarith) (continuous_sub_right' r)
        (continuous_add_right' r) hv_cont hw₀ hh.le hv_mono
      simpa [v] using hmax
    have hInt_h := integrableOn_preisachStaticOutput hμ_int L_h
    have hInt_t := integrableOn_preisachStaticOutput hμ_int L_t
    have hout_eq : preisachOperator μ v L_t h - preisachStaticOutput μ L_t =
        ∫ p in preisachPlane,
          (μ p * (if (p.1 + p.2) / 2 < L_h.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1) -
           μ p * (if (p.1 + p.2) / 2 < L_t.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1)) := by
      rw [preisachOperator_eq_staticOutput μ hv_cont L_t hh.le,
        preisachStaticOutput_def, preisachStaticOutput_def, ← integral_sub hInt_h hInt_t]
    let S_h : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p ∈ preisachPlane ∧ u t < p.1 ∧ p.1 < u t + c * h ∧
        L_t.mid ((p.1 - p.2) / 2) < (p.1 + p.2) / 2}
    have hS_meas : MeasurableSet S_h := by
      have hS_eq : S_h = preisachPlane ∩
          (({p : ℝ × ℝ | u t < p.1} ∩ {p : ℝ × ℝ | p.1 < u t + c * h}) ∩
            {p : ℝ × ℝ | L_t.mid ((p.1 - p.2) / 2) < (p.1 + p.2) / 2}) := by
        ext p; simp only [S_h, mem_inter_iff, mem_ofPred_eq, and_assoc]
      rw [hS_eq]
      exact measurableSet_preisachPlane.inter
        (((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)).inter
          (measurableSet_lt
            (L_t.continuous.measurable.comp ((measurable_fst.sub measurable_snd).div_const 2))
            ((measurable_fst.add measurable_snd).div_const 2)))
    have hS_sub : S_h ⊆ preisachPlane := fun _ hp ↦ hp.1
    have hnull_t : volume.restrict preisachPlane
        {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L_t.mid ((p.1 - p.2) / 2)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans (volume_preisach_graph_eq_zero L_t).le)
        bot_le
    have hnull_h : volume.restrict preisachPlane
        {p : ℝ × ℝ | p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L_h.mid ((p.1 - p.2) / 2)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans (volume_preisach_graph_eq_zero L_h).le)
        bot_le
    have hae_not_t : ∀ᵐ p ∂(volume.restrict preisachPlane),
        ¬ (p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L_t.mid ((p.1 - p.2) / 2)) :=
      ae_iff.mpr (by simpa using hnull_t)
    have hae_not_h : ∀ᵐ p ∂(volume.restrict preisachPlane),
        ¬ (p ∈ preisachPlane ∧ (p.1 + p.2) / 2 = L_h.mid ((p.1 - p.2) / 2)) :=
      ae_iff.mpr (by simpa using hnull_h)
    have hae_eq :
        (fun p : ℝ × ℝ ↦
          μ p * (if (p.1 + p.2) / 2 < L_h.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1) -
          μ p * (if (p.1 + p.2) / 2 < L_t.mid ((p.1 - p.2) / 2) then (1 : ℝ) else -1))
          =ᵐ[volume.restrict preisachPlane] Set.indicator S_h (fun p ↦ (2 : ℝ) * μ p) := by
      filter_upwards [ae_restrict_mem measurableSet_preisachPlane, hae_not_t, hae_not_h] with
        p hp hne_t hne_h
      have hβα : p.2 < p.1 := mem_preisachPlane.mp hp
      have hr_pos : 0 < (p.1 - p.2) / 2 := half_pos (sub_pos.mpr hβα)
      have hm_ne_t : (p.1 + p.2) / 2 ≠ L_t.mid ((p.1 - p.2) / 2) := fun heq ↦ hne_t ⟨hp, heq⟩
      have hm_ne_h : (p.1 + p.2) / 2 ≠ L_h.mid ((p.1 - p.2) / 2) := fun heq ↦ hne_h ⟨hp, heq⟩
      have hLh := hL_h_mid hr_pos
      rcases lt_or_gt_of_ne hm_ne_t with hlt_t | hgt_t
      · have hlt_h : (p.1 + p.2) / 2 < L_h.mid ((p.1 - p.2) / 2) := by
          rw [hLh]; exact lt_of_lt_of_le hlt_t (le_max_right _ _)
        have hp_not : p ∉ S_h := fun hs ↦ absurd hs.2.2.2 (not_lt.mpr hlt_t.le)
        rw [Set.indicator_of_notMem hp_not]
        simp [hlt_t, hlt_h]
      · rcases lt_or_gt_of_ne hm_ne_h with hlt_h | hgt_h
        · have hnot_t : ¬ (p.1 + p.2) / 2 < L_t.mid ((p.1 - p.2) / 2) := not_lt.mpr hgt_t.le
          have hlt_max : (p.1 + p.2) / 2 < u t + c * h - (p.1 - p.2) / 2 := by
            rw [hLh, lt_max_iff] at hlt_h
            exact hlt_h.resolve_right hnot_t
          have hp1_lt : p.1 < u t + c * h := by linarith
          have hmem0 := L_t.mem_Icc_mid_zero hr_pos.le
          rw [hL_t_zero] at hmem0
          have hut_lt : u t < p.1 := by linarith [hmem0.1]
          have hp_mem : p ∈ S_h := ⟨hp, hut_lt, hp1_lt, hgt_t⟩
          rw [Set.indicator_of_mem hp_mem]
          simp only [hlt_h, hnot_t, ↓reduceIte]
          ring
        · have hnot_t : ¬ (p.1 + p.2) / 2 < L_t.mid ((p.1 - p.2) / 2) := not_lt.mpr hgt_t.le
          have hnot_h : ¬ (p.1 + p.2) / 2 < L_h.mid ((p.1 - p.2) / 2) := not_lt.mpr hgt_h.le
          have hle_max : u t + c * h - (p.1 - p.2) / 2 ≤ (p.1 + p.2) / 2 := by
            rw [hLh] at hgt_h; exact le_trans (le_max_left _ _) hgt_h.le
          have hp_not : p ∉ S_h := fun hs ↦ absurd hs.2.2.1 (not_lt.mpr (by linarith))
          rw [Set.indicator_of_notMem hp_not]
          simp [hnot_t, hnot_h]
    have hdiff_eq : preisachOperator μ v L_t h - preisachStaticOutput μ L_t =
        2 * ∫ p in S_h, μ p := by
      rw [hout_eq, integral_congr_ae hae_eq, setIntegral_indicator hS_meas,
        inter_eq_self_of_subset_right hS_sub, integral_const_mul]
    let Rect : Set (ℝ × ℝ) := Ioo (u t) (u t + c * h) ×ˢ Icc (-R) R
    have hRect_eq : ∫ p in S_h, μ p = ∫ p in Rect, Set.indicator S_h μ p := by
      have hInt_Sh : IntegrableOn μ S_h := hμ_int.mono_set hS_sub
      have hRect_meas : MeasurableSet Rect := measurableSet_Ioo.prod measurableSet_Icc
      have hsplit : ∫ p in S_h, μ p =
          (∫ p in (S_h ∩ Rect), μ p) + ∫ p in (S_h \ Rect), μ p := by
        conv_lhs => rw [← inter_union_sdiff S_h Rect]
        exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (hS_meas.diff hRect_meas) (hInt_Sh.mono_set inter_subset_left)
          (hInt_Sh.mono_set sdiff_subset)
      have hzero_off : ∫ p in (S_h \ Rect), μ p = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
        have hpS := hp.1
        have hp_not : p ∉ Rect := hp.2
        have hnot2 : p.2 ∉ Icc (-R) R := fun h2 ↦ hp_not ⟨⟨hpS.2.1, hpS.2.2.1⟩, h2⟩
        have hgt : R < |p.2| := by
          by_contra hle; push Not at hle; exact hnot2 (abs_le.mp hle)
        exact hμ_supp p hpS.1 (Or.inr hgt)
      rw [hsplit, hzero_off, add_zero, inter_comm S_h Rect, ← setIntegral_indicator hS_meas]
    have hRect_vol : volume Rect ≠ ⊤ := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hRect_int : IntegrableOn (Set.indicator S_h μ) Rect := by
      refine Integrable.mono' (integrableOn_const (C := M) (hs := hRect_vol))
        (hμ_meas.indicator hS_meas).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      by_cases hpS : p ∈ S_h
      · rw [Set.indicator_of_mem hpS]; exact hμ_bdd p hpS.1
      · rw [Set.indicator_of_notMem hpS, abs_zero]; exact hM
    have h_fub : ∫ p in Rect, Set.indicator S_h μ p =
        ∫ α in Ioo (u t) (u t + c * h), ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) := by
      have hprod := hRect_int
      rw [Measure.volume_eq_prod ℝ ℝ] at hprod ⊢
      exact setIntegral_prod (Set.indicator S_h μ) hprod
    have h_outer_int : IntegrableOn
        (fun α : ℝ ↦ ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β))
        (Ioo (u t) (u t + c * h)) := by
      have hprod := hRect_int
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
      exact hprod.integral_prod_left
    have h_slice : ∀ α ∈ Ioo (u t) (u t + c * h),
        preisachSlopeLower μ / 2 ≤ ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) ∧
          ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) ≤ preisachSlopeUpper μ / 2 := by
      intro α hα
      by_cases hαR : α ≤ -R
      · have hzero : ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ ?_
          have hnotS : (α, β) ∉ S_h := fun h ↦
            absurd (mem_preisachPlane.mp h.1) (not_lt.mpr (by linarith [hβ.1]))
          exact Set.indicator_of_notMem hnotS _
        rw [hzero]
        have hlo := preisachSlopeLower_nonpos hμ_meas hR hM hμ_supp hμ_bdd
        have hhi := preisachSlopeUpper_nonneg hμ_meas hR hM hμ_supp hμ_bdd
        exact ⟨by linarith, by linarith⟩
      · have hα_gt_R : -R < α := lt_of_not_ge hαR
        let A : Set ℝ :=
          {β : ℝ | -R - 1 < β ∧ β < α ∧ L_t.mid ((α - β) / 2) < (α + β) / 2}
        have hA_ne : A.Nonempty := by
          let g : ℝ → ℝ := fun r ↦ L_t.mid r + r
          have hg_cont : Continuous g := L_t.continuous.add continuous_id
          obtain ⟨δg, hδg, hδg_cont⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
            (α - u t) (sub_pos.mpr hα.1)
          have hsum_pos : 0 < α + R + 1 := by linarith
          let r₀ : ℝ := min (δg / 2) ((α + R + 1) / 4)
          have hr₀_pos : 0 < r₀ := lt_min (half_pos hδg) (by linarith)
          have hr₀_dist : dist r₀ 0 < δg := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]
            exact (min_le_left _ _).trans_lt (half_lt_self hδg)
          have hg_lt : g r₀ < α := by
            have hg0 : g 0 = u t := by simp [g, hL_t_zero]
            have hdist := hδg_cont hr₀_dist
            rw [Real.dist_eq, hg0] at hdist
            linarith [(abs_lt.mp hdist).2]
          refine ⟨α - 2 * r₀, ?_, by linarith, ?_⟩
          · have : r₀ ≤ (α + R + 1) / 4 := min_le_right _ _
            linarith
          · have h1 : (α - (α - 2 * r₀)) / 2 = r₀ := by ring
            have h2 : (α + (α - 2 * r₀)) / 2 = α - r₀ := by ring
            rw [h1, h2]
            dsimp only [g] at hg_lt
            linarith
        have hA_bdd : BddBelow A := ⟨-R - 1, fun _ h ↦ h.1.le⟩
        set κ : ℝ := sInf A
        have hκ_ge : -R - 1 ≤ κ := le_csInf hA_ne fun _ h ↦ h.1.le
        have hκ_lt : κ < α := by
          obtain ⟨β₀, hβ₀⟩ := hA_ne
          exact lt_of_le_of_lt (csInf_le hA_bdd hβ₀) hβ₀.2.1
        have hae_ne : ∀ᵐ β : ℝ, β ≠ κ ∧ β ≠ α := by
          have hnull : volume ({κ, α} : Set ℝ) = 0 := by
            rw [← Set.singleton_union]
            exact measure_union_null (by simp) (by simp)
          refine ae_iff.mpr ?_
          have heq : {β : ℝ | ¬ (β ≠ κ ∧ β ≠ α)} = {κ, α} := by
            ext β; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ne_eq]; tauto
          rwa [heq]
        have heq_ind :
            (fun β : ℝ ↦
              Set.indicator (Icc (-R) R) (fun β ↦ Set.indicator S_h μ (α, β)) β) =ᵐ[volume]
              Set.indicator (Ioc κ α) (fun β ↦ μ (α, β)) := by
          filter_upwards [hae_ne] with β ⟨hβκ, hβα⟩
          by_cases hβR : β ∈ Icc (-R) R
          · rw [Set.indicator_of_mem hβR]
            rcases lt_or_gt_of_ne hβκ with hlt_κ | hgt_κ
            · have hnotA : β ∉ A := fun h ↦ absurd (csInf_le hA_bdd h) (not_le.mpr hlt_κ)
              have hnotS : (α, β) ∉ S_h := fun hS ↦
                hnotA ⟨by linarith [hβR.1], mem_preisachPlane.mp hS.1, hS.2.2.2⟩
              have hnotI : β ∉ Ioc κ α := fun h ↦ absurd h.1 (not_lt.mpr hlt_κ.le)
              rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hnotI]
            · rcases lt_or_gt_of_ne hβα with hlt_α | hgt_α
              · have hmemI : β ∈ Ioc κ α := ⟨hgt_κ, hlt_α.le⟩
                obtain ⟨β', hβ'A, hβ'lt⟩ := exists_lt_of_csInf_lt hA_ne hgt_κ
                have hr_le : (α - β) / 2 ≤ (α - β') / 2 := by linarith
                have hr_0 : 0 ≤ (α - β) / 2 := by linarith
                have hadd := L_t.add_mono hr_0 (le_trans hr_0 hr_le) hr_le
                have hm_lt : L_t.mid ((α - β) / 2) < (α + β) / 2 := by
                  have hlt' := hβ'A.2.2
                  linarith
                have hmemS : (α, β) ∈ S_h := ⟨mem_preisachPlane.mpr hlt_α, hα.1, hα.2, hm_lt⟩
                rw [Set.indicator_of_mem hmemS, Set.indicator_of_mem hmemI]
              · have hnotS : (α, β) ∉ S_h := fun hS ↦
                  absurd (mem_preisachPlane.mp hS.1) (not_lt.mpr hgt_α.le)
                have hnotI : β ∉ Ioc κ α := fun h ↦ absurd h.2 (not_le.mpr hgt_α)
                rw [Set.indicator_of_notMem hnotS, Set.indicator_of_notMem hnotI]
          · rw [Set.indicator_of_notMem hβR]
            by_cases hmemI : β ∈ Ioc κ α
            · have hp : (α, β) ∈ preisachPlane :=
                mem_preisachPlane.mpr (lt_of_le_of_ne hmemI.2 hβα)
              have hgt : R < |β| := by
                by_contra hle; push Not at hle; exact hβR (abs_le.mp hle)
              rw [Set.indicator_of_mem hmemI, hμ_supp (α, β) hp (Or.inr hgt)]
            · rw [Set.indicator_of_notMem hmemI]
        have hint_eq : ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) = ∫ β in κ..α, μ (α, β) := by
          rw [← integral_indicator measurableSet_Icc, integral_congr_ae heq_ind,
            integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hκ_lt.le]
        rw [hint_eq]
        have hslice := two_mul_vert_slice_mem_Icc hμ_meas hR hM hμ_supp hμ_bdd hκ_lt.le
        exact ⟨by linarith [hslice.1], by linarith [hslice.2]⟩
    have hIoo_vol : volume (Ioo (u t) (u t + c * h)) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hch_pos : 0 < c * h := mul_pos hc hh
    have h_const_vol : volume.real (Ioo (u t) (u t + c * h)) = c * h := by
      rw [measureReal_def, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal hch_pos.le]
    have h_low_le : (preisachSlopeLower μ / 2) * (c * h) ≤
        ∫ α in Ioo (u t) (u t + c * h), ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β) := by
      have h1 := setIntegral_mono_on
        (integrableOn_const (C := preisachSlopeLower μ / 2) (hs := hIoo_vol))
        h_outer_int measurableSet_Ioo fun α hα ↦ (h_slice α hα).1
      rw [setIntegral_const, smul_eq_mul, h_const_vol, mul_comm (c * h)] at h1
      exact h1
    have h_hi_le : (∫ α in Ioo (u t) (u t + c * h), ∫ β in Icc (-R) R, Set.indicator S_h μ (α, β)) ≤
        (preisachSlopeUpper μ / 2) * (c * h) := by
      have h1 := setIntegral_mono_on h_outer_int
        (integrableOn_const (C := preisachSlopeUpper μ / 2) (hs := hIoo_vol))
        measurableSet_Ioo fun α hα ↦ (h_slice α hα).2
      rw [setIntegral_const, smul_eq_mul, h_const_vol, mul_comm (c * h)] at h1
      exact h1
    rw [hdiff_eq, hRect_eq, h_fub]
    exact ⟨by linarith, by linarith⟩
  have hu_shift_cont : ContinuousOn (fun s ↦ u (t + s)) (Ici 0) :=
    hu_cont.comp (continuousOn_const.add continuousOn_id) fun _ hs ↦ add_nonneg ht hs
  have hbound : ∀ ε > 0,
      preisachSlopeLower μ * c - 4 * R * M * ε ≤ deriv y t ∧
        deriv y t ≤ preisachSlopeUpper μ * c + 4 * R * M * ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_u⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hdu.hasDerivAt.tendsto_slope_zero_right ε hε
    have hslope_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (deriv y t)) :=
      hdy.hasDerivAt.tendsto_slope_zero_right
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        preisachSlopeLower μ * c - 4 * R * M * ε ≤ h⁻¹ • (y (t + h) - y t) ∧
          h⁻¹ • (y (t + h) - y t) ≤ preisachSlopeUpper μ * c + 4 * R * M * ε := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      have hD : ∀ s ∈ Icc 0 h, |u (t + s) - v s| ≤ ε * h := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · dsimp only [v]; rw [mul_zero, add_zero, add_zero, sub_self, abs_zero]
          exact mul_nonneg hε.le hh.1.le
        · have hs_dist : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith [hs.2, hh.2]
          have hsu := hδ_u hs_pos hs_dist
          rw [Real.dist_eq, smul_eq_mul] at hsu
          have hmul : s * |s⁻¹ * (u (t + s) - u t) - c| ≤ s * ε :=
            mul_le_mul_of_nonneg_left hsu.le hs_pos.le
          have heq_abs : s * |s⁻¹ * (u (t + s) - u t) - c| = |u (t + s) - v s| := by
            calc s * |s⁻¹ * (u (t + s) - u t) - c|
                = |s| * |s⁻¹ * (u (t + s) - u t) - c| := by rw [abs_of_pos hs_pos]
              _ = |s * (s⁻¹ * (u (t + s) - u t) - c)| := (abs_mul _ _).symm
              _ = |u (t + s) - v s| := by
                  congr 1; dsimp only [v]; field_simp [hs_pos.ne']; ring
          rw [heq_abs] at hmul
          exact hmul.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hs.2 hε.le)
      have hinput := abs_preisachOperator_sub_input_le hμ_meas hR hM hμ_supp hμ_bdd
        hu_shift_cont hv_cont L_t hh.1.le (mul_nonneg hε.le hh.1.le) hD
      have hy_shift : y (t + h) = preisachOperator μ (fun s ↦ u (t + s)) L_t h := by
        dsimp only [y]
        rw [preisachOperator_eq_staticOutput μ hu_cont L₀ (add_nonneg ht hh.1.le),
          preisachInterfaceAt_add hu_cont L₀ ht hh.1.le,
          ← preisachOperator_eq_staticOutput μ hu_shift_cont L_t hh.1.le]
      have hy_t : y t = preisachStaticOutput μ L_t :=
        preisachOperator_eq_staticOutput μ hu_cont L₀ ht
      have hslice := hv_slice h hh.1
      have herr : |y (t + h) - y t - (preisachOperator μ v L_t h - preisachStaticOutput μ L_t)| ≤
          4 * R * M * (ε * h) := by
        rw [hy_shift, hy_t]
        simpa [sub_sub_sub_cancel_right] using hinput
      obtain ⟨herr_lo, herr_hi⟩ := abs_le.mp herr
      rw [smul_eq_mul]
      have hinv_pos : 0 ≤ h⁻¹ := inv_nonneg.mpr hh.1.le
      constructor
      · have htot : preisachSlopeLower μ * (c * h) - 4 * R * M * (ε * h) ≤ y (t + h) - y t := by
          linarith [hslice.1, herr_lo]
        have hmul := mul_le_mul_of_nonneg_left htot hinv_pos
        calc preisachSlopeLower μ * c - 4 * R * M * ε
            = h⁻¹ * (preisachSlopeLower μ * (c * h) - 4 * R * M * (ε * h)) := by
              field_simp [hh.1.ne']
          _ ≤ h⁻¹ * (y (t + h) - y t) := hmul
      · have htot : y (t + h) - y t ≤ preisachSlopeUpper μ * (c * h) + 4 * R * M * (ε * h) := by
          linarith [hslice.2, herr_hi]
        have hmul := mul_le_mul_of_nonneg_left htot hinv_pos
        calc h⁻¹ * (y (t + h) - y t)
            ≤ h⁻¹ * (preisachSlopeUpper μ * (c * h) + 4 * R * M * (ε * h)) := hmul
          _ = preisachSlopeUpper μ * c + 4 * R * M * ε := by
              field_simp [hh.1.ne']
    exact ⟨ge_of_tendsto hslope_y (hev.mono fun _ h ↦ h.1),
      le_of_tendsto hslope_y (hev.mono fun _ h ↦ h.2)⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    set gap : ℝ := preisachSlopeLower μ * c - deriv y t
    have hgap : 0 < gap := sub_pos.mpr hlt
    have h1 := (hbound (gap / (2 * (4 * R * M + 1))) (by positivity)).1
    have h4 : 4 * R * M * (gap / (2 * (4 * R * M + 1))) < gap := by
      have hlt1 : 4 * R * M < 2 * (4 * R * M + 1) := by linarith [mul_nonneg hR hM]
      calc 4 * R * M * (gap / (2 * (4 * R * M + 1)))
          = (4 * R * M / (2 * (4 * R * M + 1))) * gap := by ring
        _ < 1 * gap := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt1) hgap
        _ = gap := one_mul gap
    linarith
  · by_contra hlt
    push Not at hlt
    set gap : ℝ := deriv y t - preisachSlopeUpper μ * c
    have hgap : 0 < gap := sub_pos.mpr hlt
    have h2 := (hbound (gap / (2 * (4 * R * M + 1))) (by positivity)).2
    have h4 : 4 * R * M * (gap / (2 * (4 * R * M + 1))) < gap := by
      have hlt1 : 4 * R * M < 2 * (4 * R * M + 1) := by linarith [mul_nonneg hR hM]
      calc 4 * R * M * (gap / (2 * (4 * R * M + 1)))
          = (4 * R * M / (2 * (4 * R * M + 1))) * gap := by ring
        _ < 1 * gap := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt1) hgap
        _ = gap := one_mul gap
    linarith

/-- **Differential sector rate relation** (`\label{thm:hyst-preisach-sector}`(iii)): if `μ` is
Borel measurable, bounded by `M` on `preisachPlane`, and vanishes outside `[-R, R]² ∩
preisachPlane` (`R, M ≥ 0`), and `u` is continuous on `[0, ∞)` and absolutely continuous on `[0, T]`
(`0 ≤ T`), then there exists `ψ : ℝ → ℝ` satisfying
`preisachSlopeLower μ ≤ ψ t ≤ preisachSlopeUpper μ` for all `t : ℝ` and
`deriv (preisachOperator μ u L₀) t = ψ t * deriv u t` for almost every `t ∈ Ioo 0 T`. -/
theorem exists_preisach_deriv_sector {μ : ℝ × ℝ → ℝ} (hμ_meas : Measurable μ) {R M : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hμ_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ p = 0)
    (hμ_bdd : ∀ p ∈ preisachPlane, |μ p| ≤ M)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (L₀ : PreisachInterface)
    {T : ℝ} (hT : 0 ≤ T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T) :
    ∃ ψ : ℝ → ℝ, (∀ t : ℝ, ψ t ∈ Icc (preisachSlopeLower μ) (preisachSlopeUpper μ)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        deriv (preisachOperator μ u L₀) t = ψ t * deriv u t := by
  let y : ℝ → ℝ := preisachOperator μ u L₀
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
    absolutelyContinuousOnInterval_preisachOperator hμ_meas hR hM hμ_supp hμ_bdd
      hu_cont L₀ le_rfl hT hu_ac
  have hlo0 := preisachSlopeLower_nonpos hμ_meas hR hM hμ_supp hμ_bdd
  have hhi0 := preisachSlopeUpper_nonneg hμ_meas hR hM hμ_supp hμ_bdd
  have hlohi : preisachSlopeLower μ ≤ preisachSlopeUpper μ := le_trans hlo0 hhi0
  let ψ : ℝ → ℝ := fun t ↦
    if deriv u t = 0 then 0
    else max (preisachSlopeLower μ) (min (preisachSlopeUpper μ) (deriv y t / deriv u t))
  refine ⟨ψ, fun t ↦ ?_, ?_⟩
  · dsimp only [ψ]
    split_ifs
    · exact ⟨hlo0, hhi0⟩
    · exact ⟨le_max_left _ _, max_le hlohi (min_le_left _ _)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hu_ac.ae_differentiableAt,
      ae_restrict_of_ae hy_ac.ae_differentiableAt] with t ht hdu hdy
    have htc : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht.1.le, ht.2.le⟩
    have hdu' : DifferentiableAt ℝ u t := hdu htc
    have hdy' : DifferentiableAt ℝ y t := hdy htc
    have ht0 : 0 ≤ t := ht.1.le
    rcases lt_trichotomy (deriv u t) 0 with hneg | hzero | hpos
    · let μ' : ℝ × ℝ → ℝ := fun p ↦ μ (-p.2, -p.1)
      have hμ'_meas : Measurable μ' :=
        hμ_meas.comp (measurable_snd.neg.prodMk measurable_fst.neg)
      have hμ'_supp : ∀ p ∈ preisachPlane, R < |p.1| ∨ R < |p.2| → μ' p = 0 := by
        intro p hp hgt
        have hp' : (-p.2, -p.1) ∈ preisachPlane := by
          simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
        refine hμ_supp (-p.2, -p.1) hp' ?_
        rcases hgt with h1 | h2
        · exact Or.inr (by simpa [abs_neg] using h1)
        · exact Or.inl (by simpa [abs_neg] using h2)
      have hμ'_bdd : ∀ p ∈ preisachPlane, |μ' p| ≤ M := fun p hp ↦ by
        have hp' : (-p.2, -p.1) ∈ preisachPlane := by
          simpa [mem_preisachPlane] using neg_lt_neg (mem_preisachPlane.mp hp)
        exact hμ_bdd (-p.2, -p.1) hp'
      have hdu_neg : DifferentiableAt ℝ (-u) t := hdu'.neg
      have hy_neg_ev : preisachOperator μ' (-u) L₀.neg =ᶠ[𝓝 t] -y := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact preisachOperator_neg hu_cont L₀ hs.le
      have hdy_neg : DifferentiableAt ℝ (preisachOperator μ' (-u) L₀.neg) t :=
        hdy'.neg.congr_of_eventuallyEq hy_neg_ev
      have hderiv_u_neg : 0 < deriv (-u) t := by
        rw [show deriv (-u) t = -deriv u t from deriv.neg]
        linarith
      have hsec_neg := preisach_sector_of_deriv_pos hμ'_meas hR hM hμ'_supp hμ'_bdd
        hu_cont.neg L₀.neg ht0 hdu_neg hdy_neg hderiv_u_neg
      rw [preisachSlopeLower_dual, preisachSlopeUpper_dual, hy_neg_ev.deriv_eq,
        show deriv (-u) t = -deriv u t from deriv.neg,
        show deriv (-y) t = -deriv y t from deriv.neg] at hsec_neg
      have hlo_q : preisachSlopeLower μ ≤ deriv y t / deriv u t := by
        rw [le_div_iff_of_neg hneg]; linarith [hsec_neg.2]
      have hhi_q : deriv y t / deriv u t ≤ preisachSlopeUpper μ := by
        rw [div_le_iff_of_neg hneg]; linarith [hsec_neg.1]
      simp only [ψ, hneg.ne, ↓reduceIte, min_eq_right hhi_q, max_eq_right hlo_q,
        div_mul_cancel₀ _ hneg.ne]
      rfl
    · have hdy0 := deriv_preisachOperator_eq_zero_of_deriv_eq_zero hμ_meas hR hM hμ_supp hμ_bdd
        hu_cont L₀ ht0 hdu' hdy' hzero
      simp only [ψ, hzero, ↓reduceIte, mul_zero]
      exact hdy0
    · have hsec := preisach_sector_of_deriv_pos hμ_meas hR hM hμ_supp hμ_bdd
        hu_cont L₀ ht0 hdu' hdy' hpos
      have hlo_q : preisachSlopeLower μ ≤ deriv y t / deriv u t :=
        (le_div_iff₀ hpos).mpr hsec.1
      have hhi_q : deriv y t / deriv u t ≤ preisachSlopeUpper μ :=
        (div_le_iff₀ hpos).mpr hsec.2
      simp only [ψ, hpos.ne', ↓reduceIte, min_eq_right hhi_q, max_eq_right hlo_q,
        div_mul_cancel₀ _ hpos.ne']
      rfl

end RegularityAndSector

end PaperLib.Hysteresis

end
