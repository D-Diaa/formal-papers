/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveHomogeneous.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.TietzeExtension

/-!
# Generalized Polar Coordinates and Surface Radon Measure

This module constructs the generalized polar-coordinate homeomorphism, the radial density measure,
and the canonical generator-independent surface Radon measure associated to a positive homogeneous
function `P : V → ℝ` on a finite-dimensional real normed space `V` equipped with an additive Haar
measure `m`.

For any exponent generator `E ∈ exponentSet P`, the polar map
`(r, η) ↦ E.rpowEnd r.1 η.1` defines a homeomorphism `(0, ∞) × unitalLevelSet P ≃ₜ {ξ | ξ ≠ 0}`
with inverse `ξ ↦ (P ξ, E.rpowEnd (P ξ)⁻¹ ξ)`. Pulling back `m` along this homeomorphism on the
unital cylinder `(0, 1) × unitalLevelSet P` and scaling by `homogeneousOrder P` produces a finite
Borel measure `surfaceMeasureWith m hP hE` on `unitalLevelSet P` whose product with
`radialMeasure (homogeneousOrder P)` pushes forward to `m`. A shell differentiation argument
`(1/ε) ∫_{1 ≤ P(ξ) < 1+ε} h(ξ) dm → ∫_{S_P} h(η) dσ_E(η)` combined with Tietze extension on the
closed set `unitalLevelSet P` proves that `surfaceMeasureWith m hP hE` is independent of `E`,
yielding the canonical `surfaceMeasure m P` and the Bui–Randles polar integration formulas.

## Main declarations

* `ContinuousLinearMap.IsPositiveHomogeneous.polarHomeomorph`: the homeomorphism
  `(Set.Ioi (0 : ℝ) × unitalLevelSet P) ≃ₜ ({ξ : V | ξ ≠ 0} : Set V)`, with `@[simp]` lemmas
  `polarHomeomorph_apply`, `polarHomeomorph_symm_apply_fst`, `polarHomeomorph_symm_apply_snd`,
  `measurable_coe_polarHomeomorph`, and `measurableEmbedding_coe_polarHomeomorph`.
* `ContinuousLinearMap.radialMeasure`: the radial measure on `Set.Ioi (0 : ℝ)` with density
  `r ^ (μ - 1)`, with `radialMeasure_Iio`, `radialMeasure_Ioc`, `sigmaFinite_radialMeasure`,
  `lintegral_radialMeasure`, and `integral_radialMeasure`.
* `ContinuousLinearMap.sectorSet`, `ContinuousLinearMap.surfaceMeasureWith`, and
  `ContinuousLinearMap.surfaceMeasure`: the generalized surface Radon measure, with
  `surfaceMeasureWith_apply`, `isFiniteMeasure_surfaceMeasureWith`,
  `IsPositiveHomogeneous.measurePreserving_polarHomeomorph_with`, generator independence
  `surfaceMeasureWith_eq_surfaceMeasureWith`, `surfaceMeasure_eq_surfaceMeasureWith`,
  `isFiniteMeasure_surfaceMeasure`, `surfaceMeasure_univ`, `surfaceMeasure_real_univ`,
  `surfaceMeasure_pos_of_isOpen`, and `IsPositiveHomogeneous.measurePreserving_polarHomeomorph`.
* `ContinuousLinearMap.IsPositiveHomogeneous.lintegral_eq_polar`,
  `ContinuousLinearMap.IsPositiveHomogeneous.integrable_iff_polar`,
  `ContinuousLinearMap.IsPositiveHomogeneous.integral_eq_polar`,
  `ContinuousLinearMap.IsPositiveHomogeneous.setIntegral_sublevelSet_eq`, and
  `ContinuousLinearMap.IsPositiveHomogeneous.setIntegral_sublevelSet_sdiff_eq`: generalized
  polar-coordinate integration formulas and `LocallyIntegrable` / `Continuous` specializations.
* `ContinuousLinearMap.surfaceMeasure_norm_rpow_univ`,
  `ContinuousLinearMap.surfaceMeasure_abs_sq_univ`, and
  `ContinuousLinearMap.setIntegral_sublevelSet_abs_sq`: concrete norm-power and one-dimensional
  benchmarks verifying exact constants.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal intervalIntegral

namespace ContinuousLinearMap

/-! ### 1. Polar Homeomorphism and Measurable Embedding -/

section PolarHomeomorphism

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- For a positive homogeneous function `P` and generator `E ∈ exponentSet P`, `(r, η) ↦ r ^ E η`
defines a homeomorphism `(0, ∞) × S_P ≃ₜ {ξ | ξ ≠ 0}` with inverse `ξ ↦ (P ξ, P(ξ)⁻¹ ^ E ξ)`. -/
noncomputable def IsPositiveHomogeneous.polarHomeomorph {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    (Set.Ioi (0 : ℝ) × unitalLevelSet P) ≃ₜ ({ξ : V | ξ ≠ 0} : Set V) where
  toFun p :=
    ⟨E.rpowEnd p.1.1 p.2.1, fun h0 ↦ by
      have hη0 : p.2.1 = 0 := by
        calc p.2.1 = E.rpowEnd p.1.1⁻¹ (E.rpowEnd p.1.1 p.2.1) :=
            (E.rpowEnd_inv_apply p.1.1 p.2.1).symm
          _ = E.rpowEnd p.1.1⁻¹ 0 := by rw [h0]
          _ = 0 := (E.rpowEnd p.1.1⁻¹).map_zero
      have hP0 : P p.2.1 = 0 := by rw [hη0]; exact hP.map_zero
      have hP1 : P p.2.1 = 1 := p.2.2
      linarith⟩
  invFun ξ :=
    (⟨P ξ.1, hP.posDef.pos_of_ne_zero ξ.2⟩,
      ⟨E.rpowEnd (P ξ.1)⁻¹ ξ.1, rpowEnd_symm_mem_unitalLevelSet hP.posDef hE ξ.2⟩)
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨η, hη⟩⟩
    have hη1 : P η = 1 := hη
    ext
    · change P (E.rpowEnd r η) = r
      rw [hE hr η, smul_eq_mul, hη1, mul_one]
    · change E.rpowEnd (P (E.rpowEnd r η))⁻¹ (E.rpowEnd r η) = η
      rw [hE hr η, smul_eq_mul, hη1, mul_one, E.rpowEnd_inv_apply]
  right_inv ξ := by
    rcases ξ with ⟨ξ, hξ⟩
    ext
    change E.rpowEnd (P ξ) (E.rpowEnd (P ξ)⁻¹ ξ) = ξ
    exact E.rpowEnd_apply_inv (P ξ) ξ
  continuous_toFun := by
    have hr : Continuous fun p : Set.Ioi (0 : ℝ) × unitalLevelSet P ↦ E.rpowEnd p.1.1 :=
      (continuousOn_iff_continuous_domRestrict.mp E.continuousOn_rpowEnd).comp continuous_fst
    have hη : Continuous fun p : Set.Ioi (0 : ℝ) × unitalLevelSet P ↦ (p.2 : V) :=
      continuous_subtype_val.comp continuous_snd
    exact (hr.clm_apply hη).subtype_mk _
  continuous_invFun := by
    have hPcont : Continuous fun ξ : {ξ : V | ξ ≠ 0} ↦ P ξ.1 :=
      hP.continuous.comp continuous_subtype_val
    have hPfst : Continuous fun ξ : {ξ : V | ξ ≠ 0} ↦ (⟨P ξ.1,
        hP.posDef.pos_of_ne_zero ξ.2⟩ : Set.Ioi (0 : ℝ)) :=
      hPcont.subtype_mk _
    have hPinv : Continuous fun ξ : {ξ : V | ξ ≠ 0} ↦ (P ξ.1)⁻¹ :=
      hPcont.inv₀ fun ξ ↦ (hP.posDef.pos_of_ne_zero ξ.2).ne'
    have hEinv : Continuous fun ξ : {ξ : V | ξ ≠ 0} ↦ E.rpowEnd (P ξ.1)⁻¹ :=
      E.continuousOn_rpowEnd.comp_continuous hPinv fun ξ ↦
        inv_pos.mpr (hP.posDef.pos_of_ne_zero ξ.2)
    have hPsnd : Continuous fun ξ : {ξ : V | ξ ≠ 0} ↦
        (⟨E.rpowEnd (P ξ.1)⁻¹ ξ.1,
          rpowEnd_symm_mem_unitalLevelSet hP.posDef hE ξ.2⟩ : unitalLevelSet P) :=
      (hEinv.clm_apply continuous_subtype_val).subtype_mk _
    exact hPfst.prodMk hPsnd

@[simp]
theorem IsPositiveHomogeneous.polarHomeomorph_apply {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (p : Set.Ioi (0 : ℝ) × unitalLevelSet P) :
    ((hP.polarHomeomorph hE p : {ξ : V | ξ ≠ 0}) : V) = E.rpowEnd p.1.1 p.2.1 :=
  rfl

@[simp]
theorem IsPositiveHomogeneous.polarHomeomorph_symm_apply_fst {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (ξ : {ξ : V | ξ ≠ 0}) :
    (((hP.polarHomeomorph hE).symm ξ).1 : ℝ) = P ξ.1 :=
  rfl

@[simp]
theorem IsPositiveHomogeneous.polarHomeomorph_symm_apply_snd {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (ξ : {ξ : V | ξ ≠ 0}) :
    (((hP.polarHomeomorph hE).symm ξ).2 : V) = E.rpowEnd (P ξ.1)⁻¹ ξ.1 :=
  rfl

/-- Measurability of the ambient-space evaluation of `polarHomeomorph`. -/
theorem IsPositiveHomogeneous.measurable_coe_polarHomeomorph [MeasurableSpace V]
    [BorelSpace V] {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    Measurable (Subtype.val ∘ hP.polarHomeomorph hE) :=
  (continuous_subtype_val.comp (hP.polarHomeomorph hE).continuous).measurable

/-- The ambient-space evaluation `Subtype.val ∘ hP.polarHomeomorph hE` is a measurable
embedding into `V`. -/
theorem IsPositiveHomogeneous.measurableEmbedding_coe_polarHomeomorph [MeasurableSpace V]
    [BorelSpace V] {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    MeasurableEmbedding (Subtype.val ∘ hP.polarHomeomorph hE) := by
  have hmeas : MeasurableSet ({ξ : V | ξ ≠ 0} : Set V) := isOpen_ne.measurableSet
  exact (MeasurableEmbedding.subtype_coe hmeas).comp
    (hP.polarHomeomorph hE).measurableEmbedding

end PolarHomeomorphism

/-! ### 2. Radial Measure on `(0, ∞)` -/

section RadialMeasure

/-- The radial measure on `(0, ∞)` with density `r ^ (μ - 1)` relative to Lebesgue measure. -/
noncomputable def radialMeasure (μ : ℝ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap Subtype.val volume).withDensity fun r ↦ ENNReal.ofReal ((r : ℝ) ^ (μ - 1))

/-- Definitional formula for `radialMeasure`. -/
theorem radialMeasure_def (μ : ℝ) :
    radialMeasure μ =
      (Measure.comap Subtype.val volume).withDensity fun r ↦
        ENNReal.ofReal ((r : ℝ) ^ (μ - 1)) :=
  rfl

private lemma measurable_radialDensity (μ : ℝ) :
    Measurable fun r : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ (μ - 1)) :=
  (continuous_subtype_val.rpow_const fun r ↦ Or.inl r.2.ne').measurable.ennreal_ofReal

/-- `radialMeasure μ` is σ-finite on `(0, ∞)` for every `μ : ℝ`. -/
instance sigmaFinite_radialMeasure (μ : ℝ) : SigmaFinite (radialMeasure μ) := by
  refine ⟨⟨{
    set k := Subtype.val ⁻¹' Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1)
    set_mem _ := mem_univ _
    finite k := by
      have hmeas : MeasurableSet (Subtype.val ⁻¹' Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1) :
          Set (Set.Ioi (0 : ℝ))) :=
        measurableSet_Icc.preimage measurable_subtype_coe
      rw [radialMeasure_def, withDensity_apply _ hmeas,
        setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ ↦ ENNReal.ofReal (r ^ (μ - 1)))]
      have him : Subtype.val '' (Subtype.val ⁻¹' Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1) :
          Set (Set.Ioi (0 : ℝ))) = Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1) := by
        rw [Subtype.image_preimage_coe, inter_eq_right]
        intro r hr
        exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) hr.1
      rw [him]
      have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (μ - 1)) (Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1)) :=
        ContinuousOn.rpow_const continuousOn_id fun r hr ↦
          Or.inl (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hr.1).ne'
      obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
      have hle : ∫⁻ r in Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1), ENNReal.ofReal (r ^ (μ - 1)) ≤
          ∫⁻ _ in Set.Icc (((k : ℝ) + 1)⁻¹) (k + 1), ENNReal.ofReal C :=
        setLIntegral_mono measurable_const fun r hr ↦ ENNReal.ofReal_le_ofReal (hC ⟨r, hr, rfl⟩)
      refine hle.trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
    spanning := by
      refine iUnion_eq_univ_iff.mpr fun r ↦ ?_
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt r.2
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (r : ℝ)
      refine ⟨max k₁ k₂, ?_⟩
      simp only [mem_preimage, mem_Icc]
      refine ⟨?_, ?_⟩
      · have hpos : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
        have hle : ((max k₁ k₂ : ℕ) : ℝ) + 1 ≥ (k₁ : ℝ) + 1 := by
          gcongr
          exact Nat.cast_le.mpr (le_max_left _ _)
        exact le_trans (inv_anti₀ hpos hle) (by simpa [one_div] using hk₁.le)
      · calc (r : ℝ) ≤ (k₂ : ℝ) := hk₂.le
          _ ≤ ((max k₁ k₂ : ℕ) : ℝ) + 1 := by
            have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
            linarith }⟩⟩

/-- Measure of `(a, b]` inside `Set.Ioi 0` under `radialMeasure μ` for `0 < μ` and `0 ≤ a ≤ b`. -/
theorem radialMeasure_Ioc {μ : ℝ} (hμ : 0 < μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    radialMeasure μ (Subtype.val ⁻¹' Set.Ioc a b) = ENNReal.ofReal ((b ^ μ - a ^ μ) / μ) := by
  rw [radialMeasure_def, withDensity_apply _ (measurableSet_Ioc.preimage measurable_subtype_coe),
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ ↦ ENNReal.ofReal (r ^ (μ - 1)))]
  have him : Subtype.val '' (Subtype.val ⁻¹' Set.Ioc a b : Set (Set.Ioi (0 : ℝ))) =
      Set.Ioc a b := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact fun r hr ↦ lt_of_le_of_lt ha hr.1
  rw [him]
  have hint : IntervalIntegrable (fun r : ℝ ↦ r ^ (μ - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 ?_, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact Real.rpow_nonneg (ha.trans hr.1.le) _

/-- Measure of `Set.Ioc a b` in `Set.Ioi (0 : ℝ)` under `radialMeasure μ` for `0 < μ` and
`a ≤ b`. -/
theorem radialMeasure_Ioc_subtype {μ : ℝ} (hμ : 0 < μ) {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    radialMeasure μ (Set.Ioc a b) = ENNReal.ofReal (((b : ℝ) ^ μ - (a : ℝ) ^ μ) / μ) := by
  change radialMeasure μ (Subtype.val ⁻¹' Set.Ioc (a : ℝ) (b : ℝ)) = _
  exact radialMeasure_Ioc hμ a.2.le hab

/-- Measure of `Set.Iio x` in `Set.Ioi (0 : ℝ)` under `radialMeasure μ` for `0 < μ`. -/
theorem radialMeasure_Iio {μ : ℝ} (hμ : 0 < μ) (x : Set.Ioi (0 : ℝ)) :
    radialMeasure μ (Set.Iio x) = ENNReal.ofReal ((x : ℝ) ^ μ / μ) := by
  have hnull : radialMeasure μ {x} = 0 := by
    rw [radialMeasure_def, withDensity_apply _ (measurableSet_singleton x),
      setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ ↦ ENNReal.ofReal (r ^ (μ - 1)))]
    simp
  have heq : Set.Iio x =ᵐ[radialMeasure μ] Subtype.val ⁻¹' Set.Ioc (0 : ℝ) (x : ℝ) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have h0 : Set.Iio x \ (Subtype.val ⁻¹' Set.Ioc (0 : ℝ) (x : ℝ)) = ∅ := by
        ext r
        simp only [Set.mem_sdiff, mem_Iio, mem_preimage, mem_Ioc, mem_empty_iff_false, iff_false]
        exact fun ⟨hr1, hr2⟩ ↦ hr2 ⟨r.2, hr1.le⟩
      simp [h0]
    · refine measure_mono_null (fun r hr ↦ ?_) hnull
      simp only [Set.mem_sdiff, mem_preimage, mem_Ioc, mem_Iio, not_lt, mem_singleton_iff] at hr ⊢
      exact Subtype.ext (le_antisymm hr.1.2 hr.2)
  rw [measure_congr heq, radialMeasure_Ioc hμ le_rfl x.2.le, Real.zero_rpow hμ.ne', sub_zero]

private def finiteSpanningSetsInRadialMeasureRangeIio {μ : ℝ} (hμ : 0 < μ) :
    Measure.FiniteSpanningSetsIn (radialMeasure μ) (Set.range Set.Iio) where
  set k := Set.Iio ⟨(k : ℝ) + 1, mem_Ioi.mpr k.cast_add_one_pos⟩
  set_mem _ := mem_range_self _
  finite k := by simp [radialMeasure_Iio hμ]
  spanning := iUnion_eq_univ_iff.mpr fun r ↦ ⟨⌊(r : ℝ)⌋₊, Nat.lt_floor_add_one (r : ℝ)⟩

/-- Lebesgue integration against `radialMeasure μ`. -/
theorem lintegral_radialMeasure (μ : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r : Set.Ioi (0 : ℝ), g (r : ℝ) ∂radialMeasure μ =
      ∫⁻ r in Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (μ - 1)) := by
  rw [radialMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_radialDensity μ) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi fun r : ℝ ↦ ENNReal.ofReal (r ^ (μ - 1)) * g r]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  exact mul_comm _ _

/-- Bochner integration against `radialMeasure μ`. -/
theorem integral_radialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ) (g : ℝ → F) :
    ∫ r : Set.Ioi (0 : ℝ), g (r : ℝ) ∂radialMeasure μ =
      ∫ r in Set.Ioi (0 : ℝ), (r ^ (μ - 1)) • g r := by
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul (measurable_radialDensity μ)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : Set.Ioi (0 : ℝ) ↦ (ENNReal.ofReal ((x : ℝ) ^ (μ - 1))).toReal • g x.1) =
      fun x : Set.Ioi (0 : ℝ) ↦ ((x : ℝ) ^ (μ - 1)) • g x.1 := by
    ext x
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg x.2.le _)]
  rw [hcongr, integral_subtype_comap measurableSet_Ioi fun r : ℝ ↦ (r ^ (μ - 1)) • g r]

/-- Integrability characterization for `radialMeasure μ`. -/
theorem integrable_radialMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : ℝ) (g : ℝ → F) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ g (r : ℝ)) (radialMeasure μ) ↔
      IntegrableOn (fun r : ℝ ↦ (r ^ (μ - 1)) • g r) (Set.Ioi 0) := by
  rw [radialMeasure_def, integrable_withDensity_iff_integrable_smul' (measurable_radialDensity μ)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine integrable_congr ?_
  filter_upwards with r
  simp [ENNReal.toReal_ofReal (Real.rpow_nonneg r.2.le _)]

end RadialMeasure

/-! ### 3. Polar Sectors and Generalized Surface Radon Measure -/

section SectorSet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Polar sector `C_t(A) = {r ^ E η : 0 < r < t, η ∈ A}` associated to `E : V →L[ℝ] V`, radius
`t : ℝ`, and subset `A ⊆ unitalLevelSet P`. -/
def sectorSet (P : V → ℝ) (E : V →L[ℝ] V) (t : ℝ) (A : Set (unitalLevelSet P)) : Set V :=
  {ξ : V | ∃ r ∈ Set.Ioo (0 : ℝ) t, ∃ η ∈ A, ξ = E.rpowEnd r η.1}

/-- Definitional formula for `sectorSet`. -/
theorem sectorSet_def (P : V → ℝ) (E : V →L[ℝ] V) (t : ℝ) (A : Set (unitalLevelSet P)) :
    sectorSet P E t A = {ξ : V | ∃ r ∈ Set.Ioo (0 : ℝ) t, ∃ η ∈ A, ξ = E.rpowEnd r η.1} :=
  rfl

@[simp, grind =]
theorem mem_sectorSet_iff (P : V → ℝ) (E : V →L[ℝ] V) (t : ℝ) (A : Set (unitalLevelSet P))
    (ξ : V) :
    ξ ∈ sectorSet P E t A ↔ ∃ r ∈ Set.Ioo (0 : ℝ) t, ∃ η ∈ A, ξ = E.rpowEnd r η.1 :=
  Iff.rfl

/-- Every polar sector `sectorSet P E t A` lies in `sublevelSet P t`. -/
theorem sectorSet_subset_sublevelSet {P : V → ℝ} {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (t : ℝ) (A : Set (unitalLevelSet P)) :
    sectorSet P E t A ⊆ sublevelSet P t := by
  rintro ξ ⟨r, ⟨hr0, hrt⟩, η, _, rfl⟩
  have hη1 : P η.1 = 1 := η.2
  rw [mem_sublevelSet_iff, hE hr0 η.1, smul_eq_mul, hη1, mul_one]
  exact hrt

private lemma preimage_sublevelSet_sdiff_indicator {P : V → ℝ} {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) {F : Type*} [Zero F] (f : V → F) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (η : unitalLevelSet P) :
    (sublevelSet P τ₂ \ sublevelSet P τ₁).indicator f (E.rpowEnd r η.1) =
      (Set.Ico τ₁ τ₂).indicator (fun s ↦ f (E.rpowEnd s η.1)) r := by
  have hη1 : P η.1 = 1 := η.2
  have hmem : E.rpowEnd r η.1 ∈ sublevelSet P τ₂ \ sublevelSet P τ₁ ↔ r ∈ Set.Ico τ₁ τ₂ := by
    simp only [Set.mem_sdiff, mem_sublevelSet_iff, hE hr η.1, smul_eq_mul,
      hη1, mul_one, not_lt, mem_Ico, and_comm]
  by_cases hr_mem : r ∈ Set.Ico τ₁ τ₂
  · rw [Set.indicator_of_mem (hmem.mpr hr_mem), Set.indicator_of_mem hr_mem]
  · rw [Set.indicator_of_notMem (mt hmem.mp hr_mem), Set.indicator_of_notMem hr_mem]

variable [CompleteSpace V]

/-- Under `Subtype.val ∘ hP.polarHomeomorph hE`, the cylinder `(0, t) × A` maps onto
`sectorSet P E t A`. -/
theorem image_coe_polarHomeomorph_Iio_prod {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) (t : ℝ) (A : Set (unitalLevelSet P)) :
    (Subtype.val ∘ hP.polarHomeomorph hE) '' ((Subtype.val ⁻¹' Set.Iio t) ×ˢ A) =
      sectorSet P E t A := by
  ext ξ
  simp only [mem_image, mem_prod, mem_preimage, mem_Iio, Function.comp_apply,
    IsPositiveHomogeneous.polarHomeomorph_apply, mem_sectorSet_iff, Prod.exists]
  constructor
  · rintro ⟨⟨r, hr0⟩, η, ⟨hrt, hηA⟩, rfl⟩
    exact ⟨r, ⟨hr0, hrt⟩, η, hηA, rfl⟩
  · rintro ⟨r, ⟨hr0, hrt⟩, η, hηA, rfl⟩
    exact ⟨⟨r, hr0⟩, η, ⟨hrt, hηA⟩, rfl⟩

/-- The full sector `sectorSet P E t Set.univ` equals `sublevelSet P t \ {0}`. -/
theorem sectorSet_univ {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) (t : ℝ) :
    sectorSet P E t Set.univ = sublevelSet P t \ {0} := by
  rw [sublevelSet_diff_zero_eq hP.posDef hE t]
  ext ξ
  simp only [mem_sectorSet_iff, mem_univ, true_and, Set.mem_ofPred_eq, Subtype.exists,
    exists_prop]

/-- Rescaling a unit sector by `E.rpowEnd t` (`t > 0`) gives `sectorSet P E t A`. -/
theorem rpowEnd_image_sectorSet {P : V → ℝ} {E : V →L[ℝ] V} {t : ℝ} (ht : 0 < t)
    (A : Set (unitalLevelSet P)) :
    E.rpowEnd t '' sectorSet P E 1 A = sectorSet P E t A := by
  ext ξ
  simp only [mem_image, mem_sectorSet_iff]
  constructor
  · rintro ⟨ζ, ⟨r, ⟨hr0, hr1⟩, η, hηA, rfl⟩, rfl⟩
    refine ⟨t * r, ⟨mul_pos ht hr0, ?_⟩, η, hηA, ?_⟩
    · simpa using mul_lt_mul_of_pos_left hr1 ht
    · exact (E.rpowEnd_mul_apply ht hr0 η.1).symm
  · rintro ⟨s, ⟨hs0, hst⟩, η, hηA, rfl⟩
    refine ⟨E.rpowEnd (t⁻¹ * s) η.1, ⟨t⁻¹ * s, ⟨mul_pos (inv_pos.mpr ht) hs0, ?_⟩,
      η, hηA, rfl⟩, ?_⟩
    · rwa [inv_mul_lt_iff₀ ht, mul_one]
    · rw [← E.rpowEnd_mul_apply ht (mul_pos (inv_pos.mpr ht) hs0) η.1,
        mul_inv_cancel_left₀ ht.ne']

/-- Polar sectors over open subsets of `unitalLevelSet P` are open in `V`. -/
theorem isOpen_sectorSet {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V}
    (hE : E ∈ exponentSet P) (t : ℝ) {U : Set (unitalLevelSet P)} (hU : IsOpen U) :
    IsOpen (sectorSet P E t U) := by
  rw [← image_coe_polarHomeomorph_Iio_prod hP hE t U, image_comp]
  have hopen1 : IsOpen ((hP.polarHomeomorph hE) '' ((Subtype.val ⁻¹' Set.Iio t) ×ˢ U)) :=
    (hP.polarHomeomorph hE).isOpen_image.mpr
      ((isOpen_Iio.preimage continuous_subtype_val).prod hU)
  exact isOpen_ne.isOpenMap_subtype_val _ hopen1

end SectorSet

section SurfaceMeasureWith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

/-- Generator-dependent surface measure on `unitalLevelSet P` obtained by pulling back `m` along
`Subtype.val ∘ hP.polarHomeomorph hE`, restricting to `(0, 1) × unitalLevelSet P`, pushing
forward to `unitalLevelSet P`, and scaling by `homogeneousOrder P`. -/
noncomputable def surfaceMeasureWith (m : Measure V) {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    Measure (unitalLevelSet P) :=
  ENNReal.ofReal (homogeneousOrder P) •
    Measure.map Prod.snd
      ((m.comap (Subtype.val ∘ hP.polarHomeomorph hE)).restrict
        ((Subtype.val ⁻¹' Set.Iio (1 : ℝ) : Set (Set.Ioi (0 : ℝ))) ×ˢ Set.univ))

/-- Definitional formula for `surfaceMeasureWith`. -/
theorem surfaceMeasureWith_def (m : Measure V) {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    surfaceMeasureWith m hP hE =
      ENNReal.ofReal (homogeneousOrder P) •
        Measure.map Prod.snd
          ((m.comap (Subtype.val ∘ hP.polarHomeomorph hE)).restrict
            ((Subtype.val ⁻¹' Set.Iio (1 : ℝ) : Set (Set.Ioi (0 : ℝ))) ×ˢ Set.univ)) :=
  rfl

variable [BorelSpace V]

/-- Evaluation of `surfaceMeasureWith m hP hE` on measurable subsets of `unitalLevelSet P`. -/
theorem surfaceMeasureWith_apply (m : Measure V) {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {A : Set (unitalLevelSet P)}
    (hA : MeasurableSet A) :
    surfaceMeasureWith m hP hE A = ENNReal.ofReal (homogeneousOrder P) * m (sectorSet P E 1 A) := by
  rw [surfaceMeasureWith_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
  have hinter :
      Prod.snd ⁻¹' A ∩ ((Subtype.val ⁻¹' Set.Iio (1 : ℝ) : Set (Set.Ioi (0 : ℝ))) ×ˢ
          (Set.univ : Set (unitalLevelSet P))) =
        (Subtype.val ⁻¹' Set.Iio (1 : ℝ) : Set (Set.Ioi (0 : ℝ))) ×ˢ A := by
    ext p
    simp [and_comm]
  rw [hinter, (hP.measurableEmbedding_coe_polarHomeomorph hE).comap_apply,
    image_coe_polarHomeomorph_Iio_prod]

/-- `surfaceMeasureWith` is a finite Borel measure on `unitalLevelSet P`. -/
instance isFiniteMeasure_surfaceMeasureWith (m : Measure V) [m.IsAddHaarMeasure]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    IsFiniteMeasure (surfaceMeasureWith m hP hE) where
  measure_univ_lt_top := by
    rw [surfaceMeasureWith_apply m hP hE MeasurableSet.univ]
    obtain ⟨R, hR⟩ := (hP.isBounded_sublevelSet 1).subset_closedBall 0
    have hm1 : m (sublevelSet P 1) < ⊤ :=
      (measure_mono hR).trans_lt (isCompact_closedBall (0 : V) R).measure_lt_top
    have hm_sec : m (sectorSet P E 1 Set.univ) < ⊤ :=
      (measure_mono (sectorSet_subset_sublevelSet hE 1 Set.univ)).trans_lt hm1
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm_sec

private lemma measure_singleton_zero_eq_zero [Nontrivial V] (m : Measure V) [m.IsAddHaarMeasure] :
    m {(0 : V)} = 0 := by
  convert Measure.addHaar_submodule m ⊥ bot_ne_top

/-- On a nontrivial finite-dimensional space, the polar homeomorphism pushes forward the product
of `radialMeasure (homogeneousOrder P)` and `surfaceMeasureWith m hP hE` to `m`. -/
theorem IsPositiveHomogeneous.measurePreserving_polarHomeomorph_with [Nontrivial V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (m : Measure V) [m.IsAddHaarMeasure] :
    MeasurePreserving (Subtype.val ∘ hP.polarHomeomorph hE)
      ((radialMeasure (homogeneousOrder P)).prod (surfaceMeasureWith m hP hE)) m := by
  let Φ := Subtype.val ∘ hP.polarHomeomorph hE
  let ρ := radialMeasure (homogeneousOrder P)
  let σ := surfaceMeasureWith m hP hE
  have hme : MeasurableEmbedding Φ := hP.measurableEmbedding_coe_polarHomeomorph hE
  have hrange : Set.range Φ = ({(0 : V)}ᶜ : Set V) := by
    ext ξ
    simp only [Φ, mem_range, Function.comp_apply, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      exact (hP.polarHomeomorph hE p).2
    · intro hξ
      refine ⟨(hP.polarHomeomorph hE).symm ⟨ξ, hξ⟩, ?_⟩
      exact congrArg Subtype.val ((hP.polarHomeomorph hE).apply_symm_apply ⟨ξ, hξ⟩)
  have hae : ∀ᵐ ξ ∂m, ξ ∈ ({(0 : V)}ᶜ : Set V) := by
    rw [ae_iff]
    simp [measure_singleton_zero_eq_zero m]
  have hmap : (m.comap Φ).map Φ = m := by
    rw [hme.map_comap, hrange, Measure.restrict_eq_self_of_ae_mem hae]
  have hprod : ρ.prod σ = m.comap Φ := by
    refine Measure.prod_eq_generateFrom
      ((borel_eq_generateFrom_Iio (Set.Ioi (0 : ℝ))).symm.trans BorelSpace.measurable_eq.symm)
      MeasurableSpace.generateFrom_measurableSet isPiSystem_Iio
      MeasurableSpace.isPiSystem_measurableSet
      (finiteSpanningSetsInRadialMeasureRangeIio hP.homogeneousOrder_pos)
      σ.toFiniteSpanningSetsIn ?_
    rintro _ ⟨r, rfl⟩ A hA
    rw [hme.comap_apply]
    have him : Φ '' (Set.Iio r ×ˢ A) = sectorSet P E r.1 A := by
      have hpre : Set.Iio r = Subtype.val ⁻¹' Set.Iio r.1 := rfl
      rw [hpre]
      exact image_coe_polarHomeomorph_Iio_prod hP hE r.1 A
    rw [him, ← rpowEnd_image_sectorSet r.2 A,
      Measure.addHaar_image_continuousLinearMap m (E.rpowEnd r.1) (sectorSet P E 1 A)]
    change ENNReal.ofReal |(E.rpowEnd r.1).det| * m (sectorSet P E 1 A) =
      ρ (Set.Iio r) * σ A
    rw [det_rpowEnd E r.2, ← hP.homogeneousOrder_eq_trace hE,
      abs_of_pos (Real.rpow_pos_of_pos r.2 _)]
    rw [radialMeasure_Iio hP.homogeneousOrder_pos r, surfaceMeasureWith_apply m hP hE hA,
      ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_pos_of_pos r.2 _).le
        hP.homogeneousOrder_pos.le),
      div_mul_cancel₀ _ hP.homogeneousOrder_pos.ne']
  refine ⟨hP.measurable_coe_polarHomeomorph hE, ?_⟩
  rw [hprod, hmap]

private theorem IsPositiveHomogeneous.integral_eq_polar_with [Nontrivial V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : Integrable f m) :
    ∫ ξ, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in Set.Ioi (0 : ℝ), (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasureWith m hP hE) := by
  have hmp := hP.measurePreserving_polarHomeomorph_with hE m
  have hme := hP.measurableEmbedding_coe_polarHomeomorph hE
  rw [← hmp.integral_comp hme f]
  have hf' : Integrable (f ∘ (Subtype.val ∘ hP.polarHomeomorph hE))
      ((radialMeasure (homogeneousOrder P)).prod (surfaceMeasureWith m hP hE)) :=
    (hmp.integrable_comp_emb hme).mpr hf
  rw [MeasureTheory.integral_prod_symm
    (fun p ↦ f ((Subtype.val ∘ hP.polarHomeomorph hE) p)) hf']
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  simp only [Function.comp_apply, IsPositiveHomogeneous.polarHomeomorph_apply]
  exact integral_radialMeasure (homogeneousOrder P) fun r ↦ f (E.rpowEnd r η.1)

private lemma setIntegral_Ioi_indicator_Ico {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (g : ℝ → F) :
    ∫ r in Set.Ioi (0 : ℝ), (Set.Ico τ₁ τ₂).indicator g r = ∫ r in τ₁..τ₂, g r := by
  rw [setIntegral_indicator measurableSet_Ico]
  have hae : Set.Ioi (0 : ℝ) ∩ Set.Ico τ₁ τ₂ =ᵐ[volume] Set.Ioc τ₁ τ₂ := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton τ₁)
      rcases hr with ⟨⟨_, hτ₁r, hrτ₂⟩, hnot⟩
      simp only [mem_singleton_iff]
      by_contra hne
      exact hnot ⟨lt_of_le_of_ne hτ₁r (Ne.symm hne), hrτ₂.le⟩
    · refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton τ₂)
      rcases hr with ⟨⟨hτ₁r, hrτ₂⟩, hnot⟩
      simp only [mem_singleton_iff]
      by_contra hne
      exact hnot ⟨lt_of_le_of_lt hτ₁ hτ₁r, hτ₁r.le, lt_of_le_of_ne hrτ₂ hne⟩
  rw [setIntegral_congr_set hae, intervalIntegral.integral_of_le hτ₁₂]

private theorem IsPositiveHomogeneous.setIntegral_sublevelSet_sdiff_eq_with [Nontrivial V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hf : IntegrableOn f (sublevelSet P τ₂ \ sublevelSet P τ₁) m) :
    ∫ ξ in sublevelSet P τ₂ \ sublevelSet P τ₁, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in τ₁..τ₂, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasureWith m hP hE) := by
  have hmeas : MeasurableSet (sublevelSet P τ₂ \ sublevelSet P τ₁) :=
    (hP.measurableSet_sublevelSet τ₂).diff (hP.measurableSet_sublevelSet τ₁)
  rw [← integral_indicator hmeas]
  have hf_ind : Integrable ((sublevelSet P τ₂ \ sublevelSet P τ₁).indicator f) m :=
    (integrable_indicator_iff hmeas).mpr hf
  rw [hP.integral_eq_polar_with hE hf_ind]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hcongr : Set.EqOn
      (fun r : ℝ ↦ (r ^ (homogeneousOrder P - 1)) •
        (sublevelSet P τ₂ \ sublevelSet P τ₁).indicator f (E.rpowEnd r η.1))
      (fun r : ℝ ↦ (Set.Ico τ₁ τ₂).indicator
        (fun s ↦ (s ^ (homogeneousOrder P - 1)) • f (E.rpowEnd s η.1)) r)
      (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [preimage_sublevelSet_sdiff_indicator hE f τ₁ τ₂ hr η, Set.indicator_apply,
      Set.indicator_apply]
    split_ifs <;> simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_Ioi_indicator_Ico hτ₁ hτ₁₂]

/-- Shell differentiation limit for continuous functions `h : C(V, ℝ)` against
`surfaceMeasureWith m hP hE`. -/
theorem IsPositiveHomogeneous.tendsto_shell_integral [Nontrivial V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (m : Measure V) [m.IsAddHaarMeasure] (h : C(V, ℝ)) :
    Tendsto (fun ε ↦ ε⁻¹ * ∫ ξ in sublevelSet P (1 + ε) \ sublevelSet P 1, h ξ ∂m)
      (𝓝[>] 0) (𝓝 (∫ η : unitalLevelSet P, h η.1 ∂surfaceMeasureWith m hP hE)) := by
  let σ := surfaceMeasureWith m hP hE
  let μ := homogeneousOrder P
  have hK_comp : IsCompact (Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P) :=
    isCompact_Icc.prod hP.isCompact_unitalLevelSet
  let φ : ℝ × V → ℝ := fun p ↦ p.1 ^ (μ - 1) * h (E.rpowEnd p.1 p.2)
  have hφ_cont : ContinuousOn φ (Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P) := by
    have h1 : ContinuousOn (fun p : ℝ × V ↦ p.1 ^ (μ - 1))
        (Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P) :=
      continuousOn_fst.rpow_const fun p hp ↦ Or.inl (zero_lt_one.trans_le hp.1.1).ne'
    have hEcont : ContinuousOn (fun p : ℝ × V ↦ E.rpowEnd p.1)
        (Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P) :=
      E.continuousOn_rpowEnd.comp continuousOn_fst fun p hp ↦ zero_lt_one.trans_le hp.1.1
    have h2 : ContinuousOn (fun p : ℝ × V ↦ h (E.rpowEnd p.1 p.2))
        (Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P) :=
      h.continuous.comp_continuousOn (hEcont.clm_apply continuousOn_snd)
    exact h1.mul h2
  obtain ⟨M, hM⟩ := hK_comp.bddAbove_image hφ_cont.norm
  let C : ℝ := max M 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have h_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε⁻¹ * ∫ ξ in sublevelSet P (1 + ε) \ sublevelSet P 1, h ξ ∂m =
        ∫ η : unitalLevelSet P,
          (ε⁻¹ * ∫ r in (1 : ℝ)..(1 + ε), r ^ (μ - 1) * h (E.rpowEnd r η.1)) ∂σ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint : IntegrableOn h (sublevelSet P (1 + ε) \ sublevelSet P 1) m := by
      have hcomp : IsCompact (closure (sublevelSet P (1 + ε))) :=
        (hP.isBounded_sublevelSet (1 + ε)).isCompact_closure
      exact (h.continuous.continuousOn.integrableOn_compact hcomp).mono_set
        (sdiff_subset.trans subset_closure)
    rw [hP.setIntegral_sublevelSet_sdiff_eq_with hE zero_le_one (by linarith [hε.out]) hint]
    simp_rw [smul_eq_mul]
    rw [← integral_const_mul]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  refine tendsto_integral_filter_of_norm_le_const (F := fun ε (η : unitalLevelSet P) ↦
      ε⁻¹ * ∫ r in (1 : ℝ)..(1 + ε), r ^ (μ - 1) * h (E.rpowEnd r η.1)) (f := fun η ↦ h η.1)
      ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε hε
    let g_cont : unitalLevelSet P × ℝ → ℝ := fun p ↦
      (max p.2 (2⁻¹ : ℝ)) ^ (μ - 1) * h (E.rpowEnd (max p.2 (2⁻¹ : ℝ)) p.1.1)
    have hg_cont : Continuous g_cont := by
      have hmax : Continuous fun p : unitalLevelSet P × ℝ ↦ max p.2 (2⁻¹ : ℝ) :=
        continuous_snd.max continuous_const
      have hpos : ∀ p : unitalLevelSet P × ℝ, 0 < max p.2 (2⁻¹ : ℝ) := fun p ↦
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have h1 : Continuous fun p : unitalLevelSet P × ℝ ↦ (max p.2 (2⁻¹ : ℝ)) ^ (μ - 1) :=
        hmax.rpow_const fun p ↦ Or.inl (hpos p).ne'
      have hE' : Continuous fun p : unitalLevelSet P × ℝ ↦ E.rpowEnd (max p.2 (2⁻¹ : ℝ)) :=
        E.continuousOn_rpowEnd.comp_continuous hmax fun p ↦ hpos p
      have h2 : Continuous fun p : unitalLevelSet P × ℝ ↦
          h (E.rpowEnd (max p.2 (2⁻¹ : ℝ)) p.1.1) :=
        h.continuous.comp (hE'.clm_apply (continuous_subtype_val.comp continuous_fst))
      exact h1.mul h2
    have hcont_int : Continuous fun η : unitalLevelSet P ↦
        ∫ r in (1 : ℝ)..(1 + ε), g_cont (η, r) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 1 (1 + ε)
    have heq_int : (fun η : unitalLevelSet P ↦
        ε⁻¹ * ∫ r in (1 : ℝ)..(1 + ε), r ^ (μ - 1) * h (E.rpowEnd r η.1)) =
        fun η : unitalLevelSet P ↦ ε⁻¹ * ∫ r in (1 : ℝ)..(1 + ε), g_cont (η, r) := by
      ext η
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hε.1])] at hr
      have hmax_eq : max r (2⁻¹ : ℝ) = r := max_eq_left (by linarith [hr.1])
      simp only [g_cont, hmax_eq]
    rw [heq_int]
    exact (continuous_const.mul hcont_int).aestronglyMeasurable
  · refine ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with ε hε
    refine Eventually.of_forall fun η ↦ ?_
    have hle : ‖∫ r in (1 : ℝ)..(1 + ε), r ^ (μ - 1) * h (E.rpowEnd r η.1)‖ ≤
        C * |(1 + ε) - 1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      rw [Set.uIoc_of_le (by linarith [hε.1])] at hr
      have hr_mem : (r, η.1) ∈ Set.Icc (1 : ℝ) 2 ×ˢ unitalLevelSet P :=
        ⟨⟨hr.1.le, hr.2.trans (by linarith [hε.2])⟩, η.2⟩
      exact (hM ⟨(r, η.1), hr_mem, rfl⟩).trans (le_max_left _ _)
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le)]
    have habs : |(1 + ε) - 1| = ε := by simp [abs_of_pos hε.1]
    rw [habs] at hle
    have hεinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.1.le
    calc ε⁻¹ * ‖∫ r in (1 : ℝ)..(1 + ε), r ^ (μ - 1) * h (E.rpowEnd r η.1)‖
        ≤ ε⁻¹ * (C * ε) := by gcongr
      _ = C := by field_simp [hε.1.ne']
  · refine Eventually.of_forall fun η ↦ ?_
    let g : ℝ → ℝ := fun r ↦ r ^ (μ - 1) * h (E.rpowEnd r η.1)
    have hg_cont : ContinuousOn g (Set.Icc (2⁻¹ : ℝ) 2) := by
      have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (μ - 1)) (Set.Icc (2⁻¹ : ℝ) 2) :=
        continuousOn_id.rpow_const fun r hr ↦ Or.inl (by change r ≠ 0; linarith [hr.1])
      have h2 : ContinuousOn (fun r : ℝ ↦ h (E.rpowEnd r η.1)) (Set.Icc (2⁻¹ : ℝ) 2) :=
        h.continuous.comp_continuousOn <|
          (E.continuousOn_rpowEnd.mono fun r hr ↦
            by change 0 < r; linarith [hr.1]).clm_apply continuousOn_const
      exact h1.mul h2
    have hg_int : IntervalIntegrable g volume 1 (1 : ℝ) := IntervalIntegrable.refl
    have hg_meas : StronglyMeasurableAtFilter g (𝓝 (1 : ℝ)) := by
      have hsub : Set.Icc (2⁻¹ : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
      exact ⟨Set.Icc (2⁻¹ : ℝ) 2, hsub, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    have hg_at1 : ContinuousAt g 1 :=
      hg_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    have hderiv : HasDerivAt (fun x ↦ ∫ r in (1 : ℝ)..x, g r) (g 1) 1 :=
      intervalIntegral.integral_hasDerivAt_right hg_int hg_meas hg_at1
    have hslope : Tendsto
        (fun x ↦ (x - 1)⁻¹ * ∫ r in (1 : ℝ)..x, g r)
        (𝓝[≠] 1) (𝓝 (g 1)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun x ↦ ?_
      simp [slope_def_module, smul_eq_mul, intervalIntegral.integral_same]
    have hadd : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝 0) (𝓝 (1 + 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add (continuousAt_id (x := (0 : ℝ))).tendsto
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp [ne_of_gt hε]
    have hcomp := hslope.comp hadd
    have hg1 : g 1 = h η.1 := by simp [g]
    rw [hg1] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp [g]

/-- Generator independence: `surfaceMeasureWith m hP hE₁ = surfaceMeasureWith m hP hE₂` for all
`E₁, E₂ ∈ exponentSet P`. -/
theorem surfaceMeasureWith_eq_surfaceMeasureWith (m : Measure V) [m.IsAddHaarMeasure]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E₁ E₂ : V →L[ℝ] V}
    (hE₁ : E₁ ∈ exponentSet P) (hE₂ : E₂ ∈ exponentSet P) :
    surfaceMeasureWith m hP hE₁ = surfaceMeasureWith m hP hE₂ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : IsEmpty (unitalLevelSet P) := ⟨fun η ↦ by
      have h0 : η.1 = 0 := Subsingleton.elim _ _
      have hP0 : P η.1 = 0 := by rw [h0]; exact hP.map_zero
      have hP1 : P η.1 = 1 := η.2
      linarith⟩
    exact Subsingleton.elim _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hclosed : IsClosed (unitalLevelSet P) := isClosed_singleton.preimage hP.continuous
  obtain ⟨h, hh⟩ := f.toContinuousMap.exists_extension hclosed.isClosedEmbedding_subtypeVal
  have hh_apply (η : unitalLevelSet P) : h η.1 = f η :=
    DFunLike.congr_fun hh η
  have hlim1 := hP.tendsto_shell_integral hE₁ m h
  have hlim2 := hP.tendsto_shell_integral hE₂ m h
  have heq : ∫ η : unitalLevelSet P, h η.1 ∂surfaceMeasureWith m hP hE₁ =
      ∫ η : unitalLevelSet P, h η.1 ∂surfaceMeasureWith m hP hE₂ :=
    tendsto_nhds_unique hlim1 hlim2
  simpa only [hh_apply] using heq

end SurfaceMeasureWith

/-! ### 4. Canonical Guarded Surface Measure -/

section SurfaceMeasure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

/-- Canonical generalized surface Radon measure on `unitalLevelSet P` associated to an additive
Haar measure `m` on `V`, defined via `surfaceMeasureWith` when `IsPositiveHomogeneous P` and
guarded to `0` otherwise. -/
noncomputable def surfaceMeasure (m : Measure V) (P : V → ℝ) : Measure (unitalLevelSet P) :=
  @dite (Measure (unitalLevelSet P)) (IsPositiveHomogeneous P) (Classical.propDecidable _)
    (fun hP ↦ surfaceMeasureWith m hP hP.nonempty_exponentSet.some_mem)
    (fun _ ↦ 0)

/-- Definitional formula for `surfaceMeasure`. -/
theorem surfaceMeasure_def (m : Measure V) (P : V → ℝ) :
    surfaceMeasure m P =
      @dite (Measure (unitalLevelSet P)) (IsPositiveHomogeneous P) (Classical.propDecidable _)
        (fun hP ↦ surfaceMeasureWith m hP hP.nonempty_exponentSet.some_mem)
        (fun _ ↦ 0) :=
  rfl

/-- Outside `IsPositiveHomogeneous P`, `surfaceMeasure m P` defaults to `0`. -/
theorem surfaceMeasure_eq_of_not_isPositiveHomogeneous (m : Measure V) {P : V → ℝ}
    (hP : ¬ IsPositiveHomogeneous P) :
    surfaceMeasure m P = 0 := by
  rw [surfaceMeasure_def]
  split_ifs
  rfl

variable [BorelSpace V]

/-- For a positive homogeneous function `P` and any `E ∈ exponentSet P`, `surfaceMeasure m P`
equals `surfaceMeasureWith m hP hE`. -/
theorem surfaceMeasure_eq_surfaceMeasureWith (m : Measure V) [m.IsAddHaarMeasure]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) :
    surfaceMeasure m P = surfaceMeasureWith m hP hE := by
  rw [surfaceMeasure_def]
  split_ifs
  exact surfaceMeasureWith_eq_surfaceMeasureWith m hP hP.nonempty_exponentSet.some_mem hE

/-- Evaluation of `surfaceMeasure m P` on measurable subsets of `unitalLevelSet P`. -/
theorem surfaceMeasure_apply (m : Measure V) [m.IsAddHaarMeasure] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {A : Set (unitalLevelSet P)} (hA : MeasurableSet A) :
    surfaceMeasure m P A = ENNReal.ofReal (homogeneousOrder P) * m (sectorSet P E 1 A) := by
  rw [surfaceMeasure_eq_surfaceMeasureWith m hP hE, surfaceMeasureWith_apply m hP hE hA]

/-- `surfaceMeasure m P` is always a finite Borel measure on `unitalLevelSet P`. -/
instance isFiniteMeasure_surfaceMeasure (m : Measure V) [m.IsAddHaarMeasure] (P : V → ℝ) :
    IsFiniteMeasure (surfaceMeasure m P) := by
  by_cases hP : IsPositiveHomogeneous P
  · obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
    rw [surfaceMeasure_eq_surfaceMeasureWith m hP hE]
    infer_instance
  · rw [surfaceMeasure_eq_of_not_isPositiveHomogeneous m hP]
    infer_instance

/-- Total mass of `surfaceMeasure m P`: `σ_P(S_P) = μ_P * m(B_P(1))`. -/
theorem surfaceMeasure_univ (m : Measure V) [m.IsAddHaarMeasure] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) :
    surfaceMeasure m P Set.univ = ENNReal.ofReal (homogeneousOrder P) * m (sublevelSet P 1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hμ0 : homogeneousOrder P = 0 := by
      obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
      rw [hP.homogeneousOrder_eq_trace hE, Subsingleton.elim (E : V →ₗ[ℝ] V) 0, map_zero]
    have hempty : IsEmpty (unitalLevelSet P) := ⟨fun η ↦ by
      have h0 : η.1 = 0 := Subsingleton.elim _ _
      have hP0 : P η.1 = 0 := by rw [h0]; exact hP.map_zero
      have hP1 : P η.1 = 1 := η.2
      linarith⟩
    rw [Set.univ_eq_empty_iff.mpr hempty, measure_empty, hμ0, ENNReal.ofReal_zero, zero_mul]
  · obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
    rw [surfaceMeasure_apply m hP hE MeasurableSet.univ, sectorSet_univ hP hE 1,
      measure_sdiff_null (measure_singleton_zero_eq_zero m)]

/-- Real-valued total mass of `surfaceMeasure m P`: `σ_P.real(S_P) = μ_P * m.real(B_P(1))`. -/
theorem surfaceMeasure_real_univ (m : Measure V) [m.IsAddHaarMeasure] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) :
    (surfaceMeasure m P).real Set.univ = homogeneousOrder P * m.real (sublevelSet P 1) := by
  simp only [Measure.real, surfaceMeasure_univ m hP, ENNReal.toReal_mul]
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
    have hμ0 : homogeneousOrder P = 0 := by
      rw [hP.homogeneousOrder_eq_trace hE, Subsingleton.elim (E : V →ₗ[ℝ] V) 0, map_zero]
    simp [hμ0]
  · rw [ENNReal.toReal_ofReal hP.homogeneousOrder_pos.le]

/-- `surfaceMeasure m P` is strictly positive on nonempty open subsets of `unitalLevelSet P`. -/
theorem surfaceMeasure_pos_of_isOpen (m : Measure V) [m.IsAddHaarMeasure] {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {U : Set (unitalLevelSet P)} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    0 < surfaceMeasure m P U := by
  obtain ⟨η, hη⟩ := hUne
  have hη0 : η.1 ≠ 0 := by
    intro h0
    have hP0 : P η.1 = 0 := by rw [h0]; exact hP.map_zero
    have hP1 : P η.1 = 1 := η.2
    linarith
  have : Nontrivial V := ⟨⟨η.1, 0, hη0⟩⟩
  obtain ⟨E, hE⟩ := hP.nonempty_exponentSet
  rw [surfaceMeasure_apply m hP hE hUo.measurableSet]
  have hopen : IsOpen (sectorSet P E 1 U) := isOpen_sectorSet hP hE 1 hUo
  have hne : (sectorSet P E 1 U).Nonempty :=
    ⟨E.rpowEnd (1 / 2) η.1, 1 / 2, ⟨by norm_num, by norm_num⟩, η, hη, rfl⟩
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hP.homogeneousOrder_pos).ne'
    (hopen.measure_pos m hne).ne'

/-- On a nontrivial finite-dimensional space, `surfaceMeasure m P` has strictly positive total
mass. -/
theorem surfaceMeasure_univ_pos [Nontrivial V] (m : Measure V) [m.IsAddHaarMeasure]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    0 < surfaceMeasure m P Set.univ :=
  have : Nonempty (unitalLevelSet P) := hP.nonempty_unitalLevelSet.to_subtype
  surfaceMeasure_pos_of_isOpen m hP isOpen_univ Set.univ_nonempty

/-- On a nontrivial finite-dimensional space, `(surfaceMeasure m P).real Set.univ > 0`. -/
theorem surfaceMeasure_real_univ_pos [Nontrivial V] (m : Measure V) [m.IsAddHaarMeasure]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) :
    0 < (surfaceMeasure m P).real Set.univ :=
  ENNReal.toReal_pos (surfaceMeasure_univ_pos m hP).ne' (measure_ne_top _ _)

/-- On a nontrivial finite-dimensional space, `Subtype.val ∘ hP.polarHomeomorph hE` is measure
preserving from `(radialMeasure (homogeneousOrder P)).prod (surfaceMeasure m P)` to `m`. -/
theorem IsPositiveHomogeneous.measurePreserving_polarHomeomorph [Nontrivial V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (m : Measure V) [m.IsAddHaarMeasure] :
    MeasurePreserving (Subtype.val ∘ hP.polarHomeomorph hE)
      ((radialMeasure (homogeneousOrder P)).prod (surfaceMeasure m P)) m := by
  rw [surfaceMeasure_eq_surfaceMeasureWith m hP hE]
  exact hP.measurePreserving_polarHomeomorph_with hE m

end SurfaceMeasure

/-! ### 5. Generalized Polar-Coordinate Integration Formulas -/

section IntegrableOnSublevel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V]

/-- Any locally integrable function is `IntegrableOn` every sublevel set `sublevelSet P τ`. -/
theorem IsPositiveHomogeneous.integrableOn_sublevelSet_of_locallyIntegrable {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {m : Measure V} {F : Type*} [NormedAddCommGroup F]
    {f : V → F} (hf : LocallyIntegrable f m) (τ : ℝ) :
    IntegrableOn f (sublevelSet P τ) m :=
  (hf.integrableOn_isCompact (hP.isBounded_sublevelSet τ).isCompact_closure).mono_set
    subset_closure

/-- Any locally integrable function is `IntegrableOn` every annular sublevel difference
`sublevelSet P τ₂ \ sublevelSet P τ₁`. -/
theorem IsPositiveHomogeneous.integrableOn_sublevelSet_sdiff_of_locallyIntegrable {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {m : Measure V} {F : Type*} [NormedAddCommGroup F]
    {f : V → F} (hf : LocallyIntegrable f m) (τ₁ τ₂ : ℝ) :
    IntegrableOn f (sublevelSet P τ₂ \ sublevelSet P τ₁) m :=
  (hP.integrableOn_sublevelSet_of_locallyIntegrable hf τ₂).mono_set sdiff_subset

/-- Any function continuous on `closure (sublevelSet P τ)` is `IntegrableOn (sublevelSet P τ)`. -/
theorem IsPositiveHomogeneous.integrableOn_sublevelSet_of_continuousOn [BorelSpace V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) (m : Measure V) [m.IsAddHaarMeasure] {F : Type*}
    [NormedAddCommGroup F] {f : V → F} {τ : ℝ}
    (hf : ContinuousOn f (closure (sublevelSet P τ))) :
    IntegrableOn f (sublevelSet P τ) m :=
  (hf.integrableOn_compact (hP.isBounded_sublevelSet τ).isCompact_closure).mono_set
    subset_closure

/-- Any function continuous on `closure (sublevelSet P τ₂)` is `IntegrableOn` the annular
difference `sublevelSet P τ₂ \ sublevelSet P τ₁`. -/
theorem IsPositiveHomogeneous.integrableOn_sublevelSet_sdiff_of_continuousOn [BorelSpace V]
    {P : V → ℝ} (hP : IsPositiveHomogeneous P) (m : Measure V) [m.IsAddHaarMeasure] {F : Type*}
    [NormedAddCommGroup F] {f : V → F} (τ₁ : ℝ) {τ₂ : ℝ}
    (hf : ContinuousOn f (closure (sublevelSet P τ₂))) :
    IntegrableOn f (sublevelSet P τ₂ \ sublevelSet P τ₁) m :=
  (hP.integrableOn_sublevelSet_of_continuousOn m hf).mono_set sdiff_subset

end IntegrableOnSublevel

section PolarIntegration

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Polar-coordinate integration for `ℝ≥0∞`-valued measurable functions (Tonelli form). -/
theorem IsPositiveHomogeneous.lintegral_eq_polar {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {m : Measure V} [m.IsAddHaarMeasure]
    {f : V → ℝ≥0∞} (hf : AEMeasurable f m) :
    ∫⁻ ξ, f ξ ∂m =
      ∫⁻ η : unitalLevelSet P,
        (∫⁻ r in Set.Ioi (0 : ℝ),
          f (E.rpowEnd r η.1) * ENNReal.ofReal (r ^ (homogeneousOrder P - 1)))
        ∂(surfaceMeasure m P) := by
  have hmp := hP.measurePreserving_polarHomeomorph hE m
  have hme := hP.measurableEmbedding_coe_polarHomeomorph hE
  rw [← hmp.lintegral_comp_emb hme f]
  have hf' : AEMeasurable (f ∘ (Subtype.val ∘ hP.polarHomeomorph hE))
      ((radialMeasure (homogeneousOrder P)).prod (surfaceMeasure m P)) :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [MeasureTheory.lintegral_prod_symm
    (fun p ↦ f ((Subtype.val ∘ hP.polarHomeomorph hE) p)) hf']
  refine lintegral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only
  simp only [Function.comp_apply, IsPositiveHomogeneous.polarHomeomorph_apply]
  exact lintegral_radialMeasure (homogeneousOrder P) fun r ↦ f (E.rpowEnd r η.1)

/-- Polar-coordinate characterization of Bochner integrability. -/
theorem IsPositiveHomogeneous.integrable_iff_polar {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) (m : Measure V) [m.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F}
    (hf : AEStronglyMeasurable f m) :
    Integrable f m ↔
      (∀ᵐ η ∂surfaceMeasure m P,
        IntegrableOn (fun r : ℝ ↦ (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
          (Set.Ioi 0)) ∧
      Integrable (fun η : unitalLevelSet P ↦
        ∫ r in Set.Ioi (0 : ℝ), r ^ (homogeneousOrder P - 1) * ‖f (E.rpowEnd r η.1)‖)
        (surfaceMeasure m P) := by
  have hmp := hP.measurePreserving_polarHomeomorph hE m
  have hme := hP.measurableEmbedding_coe_polarHomeomorph hE
  rw [← hmp.integrable_comp_emb hme]
  have hf' : AEStronglyMeasurable (f ∘ (Subtype.val ∘ hP.polarHomeomorph hE))
      ((radialMeasure (homogeneousOrder P)).prod (surfaceMeasure m P)) :=
    hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [MeasureTheory.integrable_prod_iff' hf']
  simp only [Function.comp_apply, IsPositiveHomogeneous.polarHomeomorph_apply]
  refine and_congr ?_ ?_
  · refine eventually_congr (Eventually.of_forall fun η ↦ ?_)
    exact integrable_radialMeasure_iff (homogeneousOrder P) fun r ↦ f (E.rpowEnd r η.1)
  · refine integrable_congr (Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [integral_radialMeasure (homogeneousOrder P) fun r ↦ ‖f (E.rpowEnd r η.1)‖]
    simp_rw [smul_eq_mul]

/-- Polar-coordinate integration formula for Bochner integrable functions (Fubini form). -/
theorem IsPositiveHomogeneous.integral_eq_polar {P : V → ℝ} (hP : IsPositiveHomogeneous P)
    {E : V →L[ℝ] V} (hE : E ∈ exponentSet P) {m : Measure V} [m.IsAddHaarMeasure]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} (hf : Integrable f m) :
    ∫ ξ, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in Set.Ioi (0 : ℝ), (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) := by
  rw [surfaceMeasure_eq_surfaceMeasureWith m hP hE]
  exact hP.integral_eq_polar_with hE hf

/-- Polar-coordinate integration formula on annular sublevel differences
`sublevelSet P τ₂ \ sublevelSet P τ₁` (`0 ≤ τ₁ ≤ τ₂`). -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_sdiff_eq {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hf : IntegrableOn f (sublevelSet P τ₂ \ sublevelSet P τ₁) m) :
    ∫ ξ in sublevelSet P τ₂ \ sublevelSet P τ₁, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in τ₁..τ₂, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) := by
  rw [surfaceMeasure_eq_surfaceMeasureWith m hP hE]
  exact hP.setIntegral_sublevelSet_sdiff_eq_with hE hτ₁ hτ₁₂ hf

/-- Polar-coordinate integration formula on sublevel sets `sublevelSet P τ` (`τ > 0`). -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_eq {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {τ : ℝ} (hτ : 0 < τ)
    (hf : IntegrableOn f (sublevelSet P τ) m) :
    ∫ ξ in sublevelSet P τ, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in (0 : ℝ)..τ, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) := by
  have hsub0 : sublevelSet P 0 = ∅ := by
    ext ξ
    simp only [mem_sublevelSet_iff, mem_empty_iff_false, iff_false, not_lt]
    exact hP.posDef.nonneg ξ
  have hsdiff : sublevelSet P τ \ sublevelSet P 0 = sublevelSet P τ := by
    rw [hsub0, sdiff_empty]
  have hf' : IntegrableOn f (sublevelSet P τ \ sublevelSet P 0) m := by
    rwa [hsdiff]
  simpa only [hsdiff] using
    hP.setIntegral_sublevelSet_sdiff_eq hE le_rfl hτ.le hf'

/-- Polar-coordinate integration formula on `sublevelSet P τ` (`τ > 0`) for locally integrable
functions. -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_eq_of_locallyIntegrable {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} (hf : LocallyIntegrable f m) {τ : ℝ} (hτ : 0 < τ) :
    ∫ ξ in sublevelSet P τ, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in (0 : ℝ)..τ, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) :=
  hP.setIntegral_sublevelSet_eq hE hτ (hP.integrableOn_sublevelSet_of_locallyIntegrable hf τ)

/-- Polar-coordinate integration formula on `sublevelSet P τ₂ \ sublevelSet P τ₁` for locally
integrable functions. -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_sdiff_eq_of_locallyIntegrable {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    {m : Measure V} [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} (hf : LocallyIntegrable f m) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) :
    ∫ ξ in sublevelSet P τ₂ \ sublevelSet P τ₁, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in τ₁..τ₂, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) :=
  hP.setIntegral_sublevelSet_sdiff_eq hE hτ₁ hτ₁₂
    (hP.integrableOn_sublevelSet_sdiff_of_locallyIntegrable hf τ₁ τ₂)

/-- Polar-coordinate integration formula on `sublevelSet P τ` (`τ > 0`) for functions continuous on
`closure (sublevelSet P τ)`. -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_eq_of_continuousOn {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (m : Measure V) [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {τ : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn f (closure (sublevelSet P τ))) :
    ∫ ξ in sublevelSet P τ, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in (0 : ℝ)..τ, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) :=
  hP.setIntegral_sublevelSet_eq hE hτ (hP.integrableOn_sublevelSet_of_continuousOn m hf)

/-- Polar-coordinate integration formula on `sublevelSet P τ₂ \ sublevelSet P τ₁` (`0 ≤ τ₁ ≤ τ₂`)
for functions continuous on `closure (sublevelSet P τ₂)`. -/
theorem IsPositiveHomogeneous.setIntegral_sublevelSet_sdiff_eq_of_continuousOn {P : V → ℝ}
    (hP : IsPositiveHomogeneous P) {E : V →L[ℝ] V} (hE : E ∈ exponentSet P)
    (m : Measure V) [m.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hf : ContinuousOn f (closure (sublevelSet P τ₂))) :
    ∫ ξ in sublevelSet P τ₂ \ sublevelSet P τ₁, f ξ ∂m =
      ∫ η : unitalLevelSet P,
        (∫ r in τ₁..τ₂, (r ^ (homogeneousOrder P - 1)) • f (E.rpowEnd r η.1))
        ∂(surfaceMeasure m P) :=
  hP.setIntegral_sublevelSet_sdiff_eq hE hτ₁ hτ₁₂
    (hP.integrableOn_sublevelSet_sdiff_of_continuousOn m τ₁ hf)

end PolarIntegration

/-! ### 6. Benchmarks and Exact Constant Verification -/

section Benchmarks

/-- Total surface measure of the unital level set of `x ↦ ‖x‖ ^ ν` (`ν > 0`) equals
`(dim V / ν) * m(ball 0 1)`. -/
theorem surfaceMeasure_norm_rpow_univ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V)
    [m.IsAddHaarMeasure] {ν : ℝ} (hν : 0 < ν) :
    surfaceMeasure m (fun x : V ↦ ‖x‖ ^ ν) Set.univ =
      ENNReal.ofReal ((Module.finrank ℝ V : ℝ) / ν) * m (Metric.ball 0 1) := by
  have hP := norm_rpow_isPositiveHomogeneous (V := V) hν
  have hsub : sublevelSet (fun x : V ↦ ‖x‖ ^ ν) 1 = Metric.ball (0 : V) 1 := by
    ext x
    simp only [mem_sublevelSet_iff, mem_ball_zero_iff]
    constructor
    · intro hx
      by_contra hle
      have hge : 1 ≤ ‖x‖ ^ ν := Real.one_le_rpow (not_lt.mp hle) hν.le
      linarith
    · intro hx
      exact Real.rpow_lt_one (norm_nonneg x) hx hν
  rw [surfaceMeasure_univ m hP, homogeneousOrder_norm_rpow hν, hsub]

private lemma abs_sq_eq_sq : (fun x : ℝ ↦ |x| ^ 2) = fun x : ℝ ↦ x ^ 2 := by
  ext x
  exact sq_abs x

/-- Concrete 1D benchmark: on `ℝ`, `surfaceMeasure volume (fun x : ℝ ↦ |x| ^ 2) Set.univ = 1`. -/
theorem surfaceMeasure_abs_sq_univ :
    surfaceMeasure (volume : Measure ℝ) (fun x : ℝ ↦ |x| ^ 2) Set.univ = 1 := by
  rw [abs_sq_eq_sq]
  have hP := even_pow_real_isPositiveHomogeneous (m := 2) (by norm_num) (by decide)
  have hsub : sublevelSet (fun x : ℝ ↦ x ^ 2) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [mem_sublevelSet_iff, mem_Ioo]
    rw [← abs_lt, ← sq_lt_one_iff_abs_lt_one]
  rw [surfaceMeasure_univ volume hP, homogeneousOrder_even_pow_real (m := 2) (by norm_num)
    (by decide), hsub, Real.volume_Ioo]
  rw [show (1 - (-1 : ℝ)) = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Real-valued total surface measure benchmark:
`(surfaceMeasure volume (fun x : ℝ ↦ |x| ^ 2)).real Set.univ = 1`. -/
theorem surfaceMeasure_real_abs_sq_univ :
    (surfaceMeasure (volume : Measure ℝ) (fun x : ℝ ↦ |x| ^ 2)).real Set.univ = 1 := by
  simp [Measure.real, surfaceMeasure_abs_sq_univ]

/-- Polar `setIntegral` benchmark on `ℝ`: integrating `1` over `sublevelSet (fun x : ℝ ↦ |x| ^ 2) τ`
(`τ > 0`) via `setIntegral_sublevelSet_eq` evaluates to `2 * √τ`. -/
theorem setIntegral_sublevelSet_abs_sq {τ : ℝ} (hτ : 0 < τ) :
    ∫ _ in sublevelSet (fun x : ℝ ↦ |x| ^ 2) τ, (1 : ℝ) = 2 * √τ := by
  have hP : IsPositiveHomogeneous (fun x : ℝ ↦ |x| ^ 2) := by
    rw [abs_sq_eq_sq]
    exact even_pow_real_isPositiveHomogeneous (m := 2) (by norm_num) (by decide)
  have horder : homogeneousOrder (fun x : ℝ ↦ |x| ^ 2) = (2 : ℝ)⁻¹ := by
    rw [abs_sq_eq_sq, homogeneousOrder_even_pow_real (m := 2) (by norm_num) (by decide)]
    norm_num
  have hE : ((2 : ℝ)⁻¹ • (1 : ℝ →L[ℝ] ℝ)) ∈ exponentSet (fun x : ℝ ↦ |x| ^ 2) := by
    have h := smul_one_mem_exponentSet_norm_rpow (V := ℝ) (ν := (2 : ℝ)) (by norm_num)
    convert h using 2
    ext x
    simp [Real.norm_eq_abs]
  have hint : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (sublevelSet (fun x : ℝ ↦ |x| ^ 2) τ) volume :=
    hP.integrableOn_sublevelSet_of_locallyIntegrable (locallyIntegrable_const (1 : ℝ)) τ
  rw [hP.setIntegral_sublevelSet_eq hE hτ hint, horder]
  simp only [smul_eq_mul, mul_one, integral_const, Measure.real,
    surfaceMeasure_abs_sq_univ, ENNReal.toReal_one]
  rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]
  norm_num [Real.sqrt_eq_rpow]
  ring

end Benchmarks

end ContinuousLinearMap
