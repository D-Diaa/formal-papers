/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Multivariate Symmetric α-Stable Probability Measures

Multivariate symmetric `α`-stable probability measures on finite-dimensional real inner product
spaces constructed from finite spectral measures on the unit sphere, with directional scale APIs,
characteristic-function uniqueness, linear and convolution operations, weak convergence criteria,
fractional absolute moments, and `[Nontrivial]` witnesses.

## Main declarations

* `ProbabilityTheory.symmSphereDirac`, `ProbabilityTheory.symmSpectralAtom`,
  `ProbabilityTheory.spectralMixtureMeasure`: sphere point masses, spectral atoms, and mixtures.
* `ProbabilityTheory.spectralScalePow`, `ProbabilityTheory.spectralScale`,
  `ProbabilityTheory.continuous_spectralScalePow`, `ProbabilityTheory.continuous_spectralScale`,
  `ProbabilityTheory.abs_spectralScalePow_sphere_sub_le_of_mem_Ioc_zero_one`,
  `ProbabilityTheory.abs_spectralScalePow_sphere_sub_le_of_mem_Ioc_one_two`: directional scales,
  continuity, and uniform Hölder/Lipschitz sphere bounds.
* `ProbabilityTheory.multivariateSymmStable`, `ProbabilityTheory.charFun_multivariateSymmStable`,
  `ProbabilityTheory.eq_multivariateSymmStable_iff_charFun`: multivariate symmetric `α`-stable law
  and characteristic-function uniqueness.
* `ProbabilityTheory.multivariateSymmStable_conv`, `ProbabilityTheory.map_smul_stableMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_smul_stableMeasure`,
  `ProbabilityTheory.map_inner_multivariateSymmStable`,
  `ProbabilityTheory.map_continuousLinearMap_multivariateSymmStable`: convolution, linear
  combinations, 1D projections, and continuous linear pushforwards.
* `ProbabilityTheory.tendsto_multivariateSymmStable_iff_forall`,
  `ProbabilityTheory.tendsto_multivariateSymmStable_iff_forall_sphere`,
  `ProbabilityTheory.integrable_abs_inner_rpow_multivariateSymmStable`,
  `ProbabilityTheory.integral_abs_inner_rpow_multivariateSymmStable`,
  `ProbabilityTheory.integrable_norm_rpow_multivariateSymmStable`: weak convergence and moments.
* `ProbabilityTheory.IsMultivariateSymmStable`,
  `ProbabilityTheory.exists_isMultivariateSymmStable_pos_mass_euclidean2`,
  `ProbabilityTheory.not_isMultivariateSymmStable_dirac_of_ne_zero`,
  `ProbabilityTheory.exists_not_isMultivariateSymmStable_euclidean2`: predicate and witnesses.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

private lemma isFiniteMeasure_finset_sum {X : Type*} [MeasurableSpace X] {ι : Type*}
    (s : Finset ι) (Γ : ι → Measure X) [∀ i, IsFiniteMeasure (Γ i)] :
    IsFiniteMeasure (∑ i ∈ s, Γ i) where
  measure_univ_lt_top := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨measure_lt_top (Γ i) univ, ih⟩

private lemma inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E} (hh : h ≠ 0) : ‖h‖⁻¹ • h ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

private lemma abs_inner_sphere_le_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : sphere (0 : E) 1) (t : E) : |⟪(s : E), t⟫_ℝ| ≤ ‖t‖ :=
  (abs_real_inner_le_norm (s : E) t).trans_eq (by rw [norm_eq_of_mem_sphere s, one_mul])

/-! ### Section 1: Symmetrized Sphere Dirac, Directional Spectral Atom & Spectral Mixtures -/

section SymmSphereDirac
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
/-- The symmetrized Dirac probability measure `(1 / 2) • (δ_s + δ_{-s})` on the unit sphere. -/
def symmSphereDirac (s : sphere (0 : E) 1) : Measure (sphere (0 : E) 1) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac s + Measure.dirac (-s))

theorem symmSphereDirac_def (s : sphere (0 : E) 1) :
    symmSphereDirac s = (2⁻¹ : ℝ≥0∞) • (Measure.dirac s + Measure.dirac (-s)) := by rfl

@[simp, grind =] theorem symmSphereDirac_apply (s : sphere (0 : E) 1)
    {A : Set (sphere (0 : E) 1)} (hA : MeasurableSet A) :
    symmSphereDirac s A = (2⁻¹ : ℝ≥0∞) * (A.indicator 1 s + A.indicator 1 (-s)) := by
  rw [symmSphereDirac_def, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, smul_eq_mul]

/-- Every symmetrized sphere Dirac measure is a probability measure. -/
instance isProbabilityMeasure_symmSphereDirac (s : sphere (0 : E) 1) :
    IsProbabilityMeasure (symmSphereDirac s) where
  measure_univ := by
    rw [symmSphereDirac_def, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (mem_univ s), Measure.dirac_apply_of_mem (mem_univ (-s)),
      smul_eq_mul, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

@[simp, grind =] theorem symmSphereDirac_neg (s : sphere (0 : E) 1) :
    symmSphereDirac (-s) = symmSphereDirac s := by
  rw [symmSphereDirac_def, symmSphereDirac_def, neg_neg, add_comm]
end SymmSphereDirac

section SymmSphereDiracBorel
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
private lemma measurable_symmSphereDirac : Measurable (symmSphereDirac (E := E)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [symmSphereDirac_apply _ hA]
  exact ((measurable_one.indicator hA).add
    ((measurable_one.indicator hA).comp measurable_neg)).const_mul _

/-- Integrating any Banach-space-valued function against `symmSphereDirac s` averages `f (±s)`. -/
theorem integral_symmSphereDirac {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (s : sphere (0 : E) 1) (f : sphere (0 : E) 1 → F) :
    ∫ u : sphere (0 : E) 1, f u ∂symmSphereDirac s = (2⁻¹ : ℝ) • (f s + f (-s)) := by
  rw [symmSphereDirac_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
end SymmSphereDiracBorel

section SymmSpectralAtom
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
/-- Symmetric directional spectral atom on the unit sphere associated to `h : E` at exponent `α`. -/
def symmSpectralAtom (α : ℝ) (h : E) : Measure (sphere (0 : E) 1) := by
  classical
  exact if hh : h = 0 then 0 else ENNReal.ofReal (‖h‖ ^ α) • symmSphereDirac
      ⟨‖h‖⁻¹ • h, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]⟩

theorem symmSpectralAtom_def (α : ℝ) (h : E) :
    symmSpectralAtom α h = by
      classical
      exact if hh : h = 0 then 0 else ENNReal.ofReal (‖h‖ ^ α) • symmSphereDirac
          ⟨‖h‖⁻¹ • h, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]⟩ := by rfl

@[simp, grind =] theorem symmSpectralAtom_zero (α : ℝ) : symmSpectralAtom α (0 : E) = 0 := by
  classical simp [symmSpectralAtom_def]

theorem symmSpectralAtom_of_ne_zero (α : ℝ) {h : E} (hh : h ≠ 0) :
    symmSpectralAtom α h = ENNReal.ofReal (‖h‖ ^ α) • symmSphereDirac ⟨‖h‖⁻¹ • h, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]⟩ := by classical simp [symmSpectralAtom_def, hh]

@[simp, grind =] theorem symmSpectralAtom_neg (α : ℝ) (h : E) :
    symmSpectralAtom α (-h) = symmSpectralAtom α h := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rw [symmSpectralAtom_of_ne_zero α (neg_ne_zero.mpr hh), symmSpectralAtom_of_ne_zero α hh,
      show (⟨‖-h‖⁻¹ • -h, inv_norm_smul_mem_sphere (neg_ne_zero.mpr hh)⟩ : sphere (0 : E) 1) =
        -⟨‖h‖⁻¹ • h, inv_norm_smul_mem_sphere hh⟩ by ext1; simp [norm_neg, smul_neg],
      symmSphereDirac_neg, norm_neg]

/-- Every directional spectral atom is a finite measure on the unit sphere. -/
instance isFiniteMeasure_symmSpectralAtom (α : ℝ) (h : E) :
    IsFiniteMeasure (symmSpectralAtom α h) where
  measure_univ_lt_top := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    · rw [symmSpectralAtom_of_ne_zero α hh, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top

/-- For `0 < α`, the total `ℝ≥0∞`-mass of `symmSpectralAtom α h` is `ENNReal.ofReal (‖h‖ ^ α)`. -/
theorem symmSpectralAtom_univ {α : ℝ} (hα : 0 < α) (h : E) :
    symmSpectralAtom α h univ = ENNReal.ofReal (‖h‖ ^ α) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hα.ne']
  · rw [symmSpectralAtom_of_ne_zero α hh, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- For `0 < α`, the total real mass of `symmSpectralAtom α h` is `‖h‖ ^ α`. -/
theorem symmSpectralAtom_real_univ {α : ℝ} (hα : 0 < α) (h : E) :
    (symmSpectralAtom α h).real univ = ‖h‖ ^ α := by
  rw [measureReal_def, symmSpectralAtom_univ hα,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg h) α)]

/-- Positive-exponent homogeneity of `symmSpectralAtom` under real scalar multiplication. -/
theorem symmSpectralAtom_smul {α : ℝ} (hα : 0 < α) (c : ℝ) (h : E) :
    symmSpectralAtom α (c • h) = ENNReal.ofReal (|c| ^ α) • symmSpectralAtom α h := by
  have hpos {r : ℝ} (hr : 0 < r) :
      symmSpectralAtom α (r • h) = ENNReal.ofReal (r ^ α) • symmSpectralAtom α h := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp
    have hrh : r • h ≠ 0 := smul_ne_zero hr.ne' hh
    rw [symmSpectralAtom_of_ne_zero α hrh, symmSpectralAtom_of_ne_zero α hh,
      show (⟨‖r • h‖⁻¹ • (r • h), inv_norm_smul_mem_sphere hrh⟩ : sphere (0 : E) 1) =
        ⟨‖h‖⁻¹ • h, inv_norm_smul_mem_sphere hh⟩ by
        ext1; change ‖r • h‖⁻¹ • (r • h) = ‖h‖⁻¹ • h
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv, smul_smul,
          show r⁻¹ * ‖h‖⁻¹ * r = ‖h‖⁻¹ by field_simp [hr.ne']],
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg h),
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α), mul_smul]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • h = -((-c) • h) by simp, symmSpectralAtom_neg, hpos (neg_pos.mpr hc),
      abs_of_neg hc]
  · simp [Real.zero_rpow hα.ne']
  · rw [hpos hc, abs_of_pos hc]

/-- Integrating directional spectral atoms against `g : X → E` and mixing measure `ν`. -/
def spectralMixtureMeasure {X : Type*} [MeasurableSpace X] (α : ℝ) (g : X → E) (ν : Measure X) :
    Measure (sphere (0 : E) 1) := ν.bind (fun x ↦ symmSpectralAtom α (g x))

theorem spectralMixtureMeasure_def {X : Type*} [MeasurableSpace X] (α : ℝ) (g : X → E)
    (ν : Measure X) : spectralMixtureMeasure α g ν = ν.bind (fun x ↦ symmSpectralAtom α (g x)) := by
  rfl
end SymmSpectralAtom

section SymmSpectralAtomBorel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `0 < α`, `symmSpectralAtom α` is measurable from `E` into `Measure (sphere (0 : E) 1)`. -/
theorem measurable_symmSpectralAtom {α : ℝ} (hα : 0 < α) :
    Measurable (symmSpectralAtom (E := E) α) := by
  rcases isEmpty_or_nonempty (sphere (0 : E) 1) with h_empty | h_ne
  · refine Measure.measurable_measure.mpr fun A _ ↦ ?_
    rw [show (fun h : E ↦ symmSpectralAtom α h A) = fun _ ↦ 0 from funext fun h ↦ by
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      · exact False.elim (h_empty.false ⟨‖h‖⁻¹ • h, inv_norm_smul_mem_sphere hh⟩)]
    exact measurable_const
  · obtain ⟨e⟩ := h_ne
    rw [show symmSpectralAtom (E := E) α =
        fun h ↦ ENNReal.ofReal (‖h‖ ^ α) • symmSphereDirac (TauCeti.sphereDirection e h) from by
      ext h A hA; rcases eq_or_ne h 0 with rfl | hh
      · simp [Real.zero_rpow hα.ne']
      · rw [symmSpectralAtom_of_ne_zero α hh, show (⟨‖h‖⁻¹ • h, inv_norm_smul_mem_sphere hh⟩ :
          sphere (0 : E) 1) = TauCeti.sphereDirection e h from
          Subtype.ext (TauCeti.coe_sphereDirection_of_ne_zero e hh).symm]]
    refine Measure.measurable_measure.mpr fun A hA ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact (by fun_prop : Measurable fun h : E ↦ ENNReal.ofReal (‖h‖ ^ α)).mul
      ((Measure.measurable_coe hA).comp
        (measurable_symmSphereDirac.comp (TauCeti.measurable_sphereDirection e)))

/-- Finiteness of `spectralMixtureMeasure α g ν` when `0 < α` and `x ↦ ‖g x‖ ^ α` is integrable. -/
theorem isFiniteMeasure_spectralMixtureMeasure {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 0 < α) {g : X → E} {ν : Measure X} (hg : AEMeasurable g ν)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ α) ν) :
    IsFiniteMeasure (spectralMixtureMeasure α g ν) where
  measure_univ_lt_top := by
    have hK : AEMeasurable (fun x ↦ symmSpectralAtom α (g x)) ν :=
      (measurable_symmSpectralAtom hα).comp_aemeasurable hg
    rw [spectralMixtureMeasure_def, Measure.bind_apply MeasurableSet.univ hK]
    simp_rw [symmSpectralAtom_univ hα, show ∀ x, ENNReal.ofReal (‖g x‖ ^ α) = ‖‖g x‖ ^ α‖ₑ from
      fun x ↦ (Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg (g x)) α)).symm]
    exact hint.hasFiniteIntegral

/-- Total real mass of `spectralMixtureMeasure α g ν` equals `∫ x, ‖g x‖ ^ α ∂ν`. -/
theorem spectralMixtureMeasure_real_univ {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 0 < α) {g : X → E} {ν : Measure X} (hg : AEMeasurable g ν)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ α) ν) :
    (spectralMixtureMeasure α g ν).real univ = ∫ x, ‖g x‖ ^ α ∂ν := by
  have hK : AEMeasurable (fun x ↦ symmSpectralAtom α (g x)) ν :=
    (measurable_symmSpectralAtom hα).comp_aemeasurable hg
  rw [measureReal_def, spectralMixtureMeasure_def, Measure.bind_apply MeasurableSet.univ hK]
  simp_rw [symmSpectralAtom_univ hα]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) α),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) α)]
end SymmSpectralAtomBorel

/-! ### Section 2: Directional Scale Power & Scale Function -/

section SpectralScaleBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
/-- Directional scale power `∫ s, |⟪s, t⟫_ℝ| ^ α ∂Γ` of a spectral measure `Γ` on the sphere. -/
def spectralScalePow (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) : ℝ :=
  ∫ s : sphere (0 : E) 1, |⟪(s : E), t⟫_ℝ| ^ α ∂Γ

theorem spectralScalePow_def (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    spectralScalePow α Γ t = ∫ s : sphere (0 : E) 1, |⟪(s : E), t⟫_ℝ| ^ α ∂Γ := by rfl

/-- Directional scale `((spectralScalePow α Γ t) ^ (1 / α)).toNNReal` of a spectral measure `Γ`. -/
def spectralScale (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) : ℝ≥0 :=
  Real.toNNReal (spectralScalePow α Γ t ^ (1 / α))

theorem spectralScale_def (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    spectralScale α Γ t = Real.toNNReal (spectralScalePow α Γ t ^ (1 / α)) := by rfl

/-- `spectralScalePow` is nonnegative for all exponents, measures, and evaluation vectors. -/
theorem spectralScalePow_nonneg (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    0 ≤ spectralScalePow α Γ t := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α

/-- Coercion of `spectralScale` to `ℝ` equals `spectralScalePow α Γ t ^ (1 / α)`. -/
theorem coe_spectralScale (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    (spectralScale α Γ t : ℝ) = spectralScalePow α Γ t ^ (1 / α) :=
  Real.coe_toNNReal _ (Real.rpow_nonneg (spectralScalePow_nonneg α Γ t) _)

@[simp, grind =] theorem spectralScalePow_zero_measure (α : ℝ) (t : E) :
    spectralScalePow α (0 : Measure (sphere (0 : E) 1)) t = 0 := by simp [spectralScalePow_def]

@[simp, grind =] theorem spectralScalePow_zero_right {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) : spectralScalePow α Γ 0 = 0 := by
  simp [spectralScalePow_def, Real.zero_rpow hα.ne']

/-- Raising `spectralScale α Γ t` to the `α`-th power recovers `spectralScalePow α Γ t`. -/
@[simp, grind =] theorem spectralScale_rpow {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    (spectralScale α Γ t : ℝ) ^ α = spectralScalePow α Γ t := by
  rw [coe_spectralScale, ← Real.rpow_mul (spectralScalePow_nonneg α Γ t),
    one_div_mul_cancel hα.ne', Real.rpow_one]

/-- Homogeneity of `spectralScalePow` in the evaluation vector. -/
theorem spectralScalePow_smul_right (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) (r : ℝ) (t : E) :
    spectralScalePow α Γ (r • t) = |r| ^ α * spectralScalePow α Γ t := by
  rw [spectralScalePow_def, spectralScalePow_def, ← integral_const_mul]
  congr 1 with s; rw [real_inner_smul_right, abs_mul, Real.mul_rpow (abs_nonneg r) (abs_nonneg _)]

/-- Positive-homogeneous scaling of `spectralScale` in the evaluation vector. -/
theorem spectralScale_smul_right {α : ℝ} (hα : 0 < α) (Γ : Measure (sphere (0 : E) 1))
    (r : ℝ) (t : E) : spectralScale α Γ (r • t) = ‖r‖₊ * spectralScale α Γ t := by
  ext; rw [coe_spectralScale, spectralScalePow_smul_right α,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg r) α) (spectralScalePow_nonneg α Γ t),
    ← Real.rpow_mul (abs_nonneg r), mul_one_div_cancel hα.ne', Real.rpow_one,
    NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, coe_spectralScale]

/-- Scaling the spectral measure scales `spectralScalePow` by `c.toReal`. -/
theorem spectralScalePow_smul_measure (α : ℝ) (c : ℝ≥0∞) (Γ : Measure (sphere (0 : E) 1)) (t : E) :
    spectralScalePow α (c • Γ) t = c.toReal * spectralScalePow α Γ t := by
  rw [spectralScalePow_def, spectralScalePow_def, integral_smul_measure, smul_eq_mul]
end SpectralScaleBasic

section SpectralScaleBorel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Integrating `|⟪u, t⟫_ℝ| ^ α` against `symmSphereDirac s` recovers `|⟪s, t⟫_ℝ| ^ α`. -/
@[simp] theorem integral_abs_inner_rpow_symmSphereDirac (s : sphere (0 : E) 1) (α : ℝ) (t : E) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), t⟫_ℝ| ^ α ∂symmSphereDirac s = |⟪(s : E), t⟫_ℝ| ^ α := by
  rw [integral_symmSphereDirac, show ((-s : sphere (0 : E) 1) : E) = -(s : E) from rfl,
    inner_neg_left, abs_neg, smul_eq_mul]; ring

/-- Integrating `|⟪u, t⟫_ℝ| ^ α` against `symmSpectralAtom α h` gives `|⟪h, t⟫_ℝ| ^ α` (`0 < α`). -/
@[simp] theorem integral_abs_inner_rpow_symmSpectralAtom {α : ℝ} (hα : 0 < α) (h t : E) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), t⟫_ℝ| ^ α ∂symmSpectralAtom α h = |⟪h, t⟫_ℝ| ^ α := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [Real.zero_rpow hα.ne']
  · rw [symmSpectralAtom_of_ne_zero α hh, integral_smul_measure,
      integral_abs_inner_rpow_symmSphereDirac,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg h) α), smul_eq_mul,
      real_inner_smul_left, abs_mul, abs_inv, abs_norm,
      Real.mul_rpow (inv_nonneg.mpr (norm_nonneg h)) (abs_nonneg _), ← mul_assoc,
      ← Real.mul_rpow (norm_nonneg h) (inv_nonneg.mpr (norm_nonneg h)),
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), Real.one_rpow, one_mul]

private lemma integrable_abs_inner_rpow_spectralMixtureMeasure {X : Type*} [MeasurableSpace X]
    {α : ℝ} (hα : 0 < α) {g : X → E} {ν : Measure X} (hg : AEMeasurable g ν)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ α) ν) (t : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ |⟪(u : E), t⟫_ℝ| ^ α)
      (spectralMixtureMeasure α g ν) := by
  let g' : X → E := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  rw [show spectralMixtureMeasure α g ν = ν.bind (fun x ↦ symmSpectralAtom α (g' x)) from
    Measure.bind_congr_right (hg.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])]
  have hf_cont : Continuous (fun u : sphere (0 : E) 1 ↦ |⟪(u : E), t⟫_ℝ| ^ α) :=
    ((continuous_subtype_val.inner continuous_const).abs).rpow_const fun _ ↦ Or.inr hα.le
  have hK : Measurable (fun x ↦ symmSpectralAtom α (g' x)) :=
    (measurable_symmSpectralAtom hα).comp hg'_meas
  rw [Measure.integrable_bind_iff hK hf_cont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun _ ↦ Integrable.of_bound hf_cont.aestronglyMeasurable (‖t‖ ^ α)
    (Eventually.of_forall fun u ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)).trans_le
      (Real.rpow_le_rpow (abs_nonneg _) (abs_inner_sphere_le_norm u t) hα.le)), ?_⟩
  rw [show (fun x ↦ ∫ u : sphere (0 : E) 1, ‖|⟪(u : E), t⟫_ℝ| ^ α‖ ∂symmSpectralAtom α (g' x)) =
      fun x ↦ |⟪g' x, t⟫_ℝ| ^ α from funext fun x ↦ by
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    exact integral_abs_inner_rpow_symmSpectralAtom hα (g' x) t]
  have hint' : Integrable (fun x ↦ ‖g' x‖ ^ α) ν :=
    hint.congr (hg.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
  refine (hint'.const_mul (‖t‖ ^ α)).mono'
    (by fun_prop : Measurable fun x ↦ |⟪g' x, t⟫_ℝ| ^ α).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α), mul_comm (‖t‖ ^ α),
    ← Real.mul_rpow (norm_nonneg (g' x)) (norm_nonneg t)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm (g' x) t) hα.le

/-- Integral of `|⟪u, t⟫_ℝ| ^ α` against `spectralMixtureMeasure α g ν`. -/
theorem integral_abs_inner_rpow_spectralMixtureMeasure {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 0 < α) {g : X → E} {ν : Measure X} (hg : AEMeasurable g ν)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ α) ν) (t : E) :
    ∫ u : sphere (0 : E) 1, |⟪(u : E), t⟫_ℝ| ^ α ∂spectralMixtureMeasure α g ν =
      ∫ x, |⟪g x, t⟫_ℝ| ^ α ∂ν := by
  have hf_int := integrable_abs_inner_rpow_spectralMixtureMeasure hα hg hint t
  have hK : AEMeasurable (fun x ↦ symmSpectralAtom α (g x)) ν :=
    (measurable_symmSpectralAtom hα).comp_aemeasurable hg
  rw [spectralMixtureMeasure_def] at hf_int ⊢
  rw [Measure.integral_bind hK hf_int]; simp_rw [integral_abs_inner_rpow_symmSpectralAtom hα]

private lemma integrable_abs_inner_rpow_sphere {α : ℝ} (hα : 0 ≤ α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (t : E) :
    Integrable (fun s : sphere (0 : E) 1 ↦ |⟪(s : E), t⟫_ℝ| ^ α) Γ :=
  Integrable.of_bound (((continuous_subtype_val.inner continuous_const).abs.rpow_const
    fun _ ↦ Or.inr hα).aestronglyMeasurable) (‖t‖ ^ α) (Eventually.of_forall fun s ↦
    (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)).trans_le
      (Real.rpow_le_rpow (abs_nonneg _) (abs_inner_sphere_le_norm s t) hα))

/-- Additivity of `spectralScalePow` with respect to finite spectral measures. -/
theorem spectralScalePow_add {α : ℝ} (hα : 0 < α)
    (Γ₁ Γ₂ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂] (t : E) :
    spectralScalePow α (Γ₁ + Γ₂) t = spectralScalePow α Γ₁ t + spectralScalePow α Γ₂ t :=
  integral_add_measure (integrable_abs_inner_rpow_sphere hα.le Γ₁ t)
    (integrable_abs_inner_rpow_sphere hα.le Γ₂ t)

/-- Finite-sum additivity of `spectralScalePow` with respect to finite spectral measures. -/
theorem spectralScalePow_finset_sum {ι : Type*} {α : ℝ} (hα : 0 < α) (s : Finset ι)
    (Γ : ι → Measure (sphere (0 : E) 1)) [∀ i, IsFiniteMeasure (Γ i)] (t : E) :
    spectralScalePow α (∑ i ∈ s, Γ i) t = ∑ i ∈ s, spectralScalePow α (Γ i) t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    let _ := isFiniteMeasure_finset_sum s Γ
    rw [Finset.sum_insert hi, spectralScalePow_add hα, ih, Finset.sum_insert hi]

@[simp] theorem spectralScalePow_symmSpectralAtom {α : ℝ} (hα : 0 < α) (h t : E) :
    spectralScalePow α (symmSpectralAtom α h) t = |⟪h, t⟫_ℝ| ^ α :=
  integral_abs_inner_rpow_symmSpectralAtom hα h t

/-- The directional scale power of `spectralMixtureMeasure α g ν` is `∫ x, |⟪g x, t⟫_ℝ| ^ α ∂ν`. -/
theorem spectralScalePow_spectralMixtureMeasure {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 0 < α) {g : X → E} {ν : Measure X} (hg : AEMeasurable g ν)
    (hint : Integrable (fun x ↦ ‖g x‖ ^ α) ν) (t : E) :
    spectralScalePow α (spectralMixtureMeasure α g ν) t = ∫ x, |⟪g x, t⟫_ℝ| ^ α ∂ν :=
  integral_abs_inner_rpow_spectralMixtureMeasure hα hg hint t

/-- Global upper bound `spectralScalePow α Γ t ≤ Γ.real Set.univ * ‖t‖ ^ α` (`0 < α`). -/
theorem spectralScalePow_le_measureReal_univ_mul_norm_rpow {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (t : E) :
    spectralScalePow α Γ t ≤ Γ.real univ * ‖t‖ ^ α := by
  rw [spectralScalePow_def, ← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_abs_inner_rpow_sphere hα.le Γ t) (integrable_const _)
    fun s ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_inner_sphere_le_norm s t) hα.le

/-- Continuity of `spectralScalePow α Γ` for `0 < α` and a finite spectral measure `Γ`. -/
theorem continuous_spectralScalePow {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] : Continuous (spectralScalePow α Γ) := by
  rw [continuous_iff_continuousAt]; intro t₀
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun t ↦
      (integrable_abs_inner_rpow_sphere hα.le Γ t).aestronglyMeasurable) ⟨(‖t₀‖ + 1) ^ α, ?_⟩
    (Eventually.of_forall fun s ↦
      (((continuous_const.inner continuous_id).abs).rpow_const fun _ ↦ Or.inr hα.le).continuousAt)
  filter_upwards [ball_mem_nhds t₀ zero_lt_one] with t ht
  refine Eventually.of_forall fun s ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
  refine Real.rpow_le_rpow (abs_nonneg _) ((abs_inner_sphere_le_norm s t).trans ?_) hα.le
  linarith [mem_ball_iff_norm.mp ht, norm_sub_norm_le t t₀]

/-- Continuity of `spectralScale α Γ` for `0 < α` and a finite spectral measure `Γ`. -/
theorem continuous_spectralScale {α : ℝ} (hα : 0 < α)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] : Continuous (spectralScale α Γ) :=
  continuous_real_toNNReal.comp
    ((continuous_spectralScalePow hα Γ).rpow_const fun _ ↦ Or.inr (by positivity))

private lemma abs_rpow_sub_rpow_le_of_mem_Ioc_zero_one {α : ℝ} (hα : α ∈ Ioc 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a ^ α - b ^ α| ≤ |a - b| ^ α := by
  wlog hba : b ≤ a generalizing a b
  · rw [← neg_sub (b ^ α), abs_neg, ← neg_sub b, abs_neg]; exact this hb ha (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hα.1.le)),
    abs_of_nonneg (sub_nonneg.mpr hba), sub_le_iff_le_add']
  rcases eq_or_lt_of_le (hb.trans hba) with rfl | ha_pos
  · simp [le_antisymm hba hb, Real.zero_rpow hα.1.ne']
  have hsum : (1 : ℝ) ≤ (b / a) ^ α + ((a - b) / a) ^ α := by
    rw [show (1 : ℝ) = (b + (a - b)) / a by rw [add_sub_cancel, div_self ha_pos.ne'], add_div]
    exact add_le_add
      (Real.self_le_rpow_of_le_one (div_nonneg hb ha_pos.le) ((div_le_one ha_pos).mpr hba) hα.2)
      (Real.self_le_rpow_of_le_one (div_nonneg (sub_nonneg.mpr hba) ha_pos.le)
        ((div_le_one ha_pos).mpr (sub_le_self a hb)) hα.2)
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg ha_pos.le α)
  rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hb ha_pos.le) ha_pos.le,
    div_mul_cancel₀ b ha_pos.ne', ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr hba) ha_pos.le)
      ha_pos.le, div_mul_cancel₀ (a - b) ha_pos.ne'] at hmul

private lemma abs_rpow_sub_rpow_le_of_one_le {α : ℝ} (hα : 1 ≤ α)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ α - b ^ α| ≤ α * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [← neg_sub (b ^ α), abs_neg, ← neg_sub b, abs_neg]
    exact this hb0 hb1 ha0 ha1 (le_of_not_ge hba)
  rcases hba.eq_or_lt with rfl | hlt
  · simp
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hlt.le (zero_le_one.trans hα))),
    abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ α) hlt
    (Real.continuous_rpow_const (zero_le_one.trans hα)).continuousOn fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne α
        (lt_of_le_of_lt hb0 ht.1).ne').differentiableWithinAt
  have hc_pos : 0 < c := lt_of_le_of_lt hb0 hc.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ α) c = α * c ^ (α - 1) := by
    simpa using (Real.hasDerivAt_rpow_const (x := c) (p := α) (Or.inl hc_pos.ne')).deriv
  rw [hderiv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
  have hc_pow : c ^ (α - 1) ≤ 1 := (Real.rpow_le_rpow hc_pos.le (hc.2.le.trans ha1)
    (sub_nonneg.mpr hα)).trans_eq (Real.one_rpow _)
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  have hab : 0 ≤ a - b := sub_nonneg.mpr hlt.le
  calc a ^ α - b ^ α = α * c ^ (α - 1) * (a - b) := hslope.symm
    _ ≤ α * 1 * (a - b) := by gcongr
    _ = α * (a - b) := by ring

/-- Uniform `α`-Hölder difference bound on the unit sphere for `spectralScalePow` (`α ∈ (0, 1]`). -/
theorem abs_spectralScalePow_sphere_sub_le_of_mem_Ioc_zero_one {α : ℝ} (hα : α ∈ Ioc 0 1)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (u v : sphere (0 : E) 1) :
    |spectralScalePow α Γ u - spectralScalePow α Γ v| ≤ Γ.real univ * ‖(u : E) - (v : E)‖ ^ α := by
  rw [spectralScalePow_def, spectralScalePow_def,
    ← integral_sub (integrable_abs_inner_rpow_sphere hα.1.le Γ u)
      (integrable_abs_inner_rpow_sphere hα.1.le Γ v), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (((integrable_abs_inner_rpow_sphere hα.1.le Γ u).sub
      (integrable_abs_inner_rpow_sphere hα.1.le Γ v)).norm) (integrable_const _)
      fun s ↦ ?_).trans_eq (by rw [integral_const, smul_eq_mul]))
  rw [Real.norm_eq_abs]
  refine (abs_rpow_sub_rpow_le_of_mem_Ioc_zero_one hα (abs_nonneg _) (abs_nonneg _)).trans
    (Real.rpow_le_rpow (abs_nonneg _) ?_ hα.1.le)
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans
    (by rw [← inner_sub_right]; exact abs_inner_sphere_le_norm s ((u : E) - (v : E)))

/-- Uniform Lipschitz difference bound on the unit sphere for `spectralScalePow` (`α ∈ (1, 2]`). -/
theorem abs_spectralScalePow_sphere_sub_le_of_mem_Ioc_one_two {α : ℝ} (hα : α ∈ Ioc 1 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (u v : sphere (0 : E) 1) :
    |spectralScalePow α Γ u - spectralScalePow α Γ v| ≤
      α * Γ.real univ * ‖(u : E) - (v : E)‖ := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.1.le
  rw [spectralScalePow_def, spectralScalePow_def,
    ← integral_sub (integrable_abs_inner_rpow_sphere hα0 Γ u)
      (integrable_abs_inner_rpow_sphere hα0 Γ v), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (g := fun _ ↦ α * ‖(u : E) - (v : E)‖)
      (((integrable_abs_inner_rpow_sphere hα0 Γ u).sub
        (integrable_abs_inner_rpow_sphere hα0 Γ v)).norm) (integrable_const _) fun s ↦ ?_).trans_eq
      (by rw [integral_const, smul_eq_mul]; ring))
  rw [Real.norm_eq_abs]
  have hu1 := (abs_inner_sphere_le_norm s (u : E)).trans_eq (norm_eq_of_mem_sphere u)
  have hv1 := (abs_inner_sphere_le_norm s (v : E)).trans_eq (norm_eq_of_mem_sphere v)
  exact (abs_rpow_sub_rpow_le_of_one_le hα.1.le (abs_nonneg _) hu1 (abs_nonneg _) hv1).trans
    (mul_le_mul_of_nonneg_left ((abs_abs_sub_abs_le_abs_sub _ _).trans
      (by rw [← inner_sub_right]; exact abs_inner_sphere_le_norm s ((u : E) - (v : E)))) hα0)

end SpectralScaleBorel

/-! ### Section 3: Multivariate Symmetric α-Stable Probability Measure -/

private lemma charFun_stableMeasure_symm {α : ℝ} (hα : α ∈ Ioc 0 2) (s : ℝ≥0) (t : ℝ) :
    charFun (TauCeti.Probability.stableMeasure α 0 s 0) t =
      Complex.exp (-((|(s : ℝ) * t| ^ α : ℝ) : ℂ)) := by
  have hψ : TauCeti.Probability.stableCharacteristicExponent α 0 (s * t) =
      ((-|s * t| ^ α : ℝ) : ℂ) := Complex.ext (by simp [hα.1.ne'])
    (by rw [TauCeti.Probability.stableCharacteristicExponent_im_eq_mul]; simp)
  rw [TauCeti.Probability.charFun_stableMeasure hα (by simp), hψ]; simp

section MultivariateSymmStable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma exists_discrete_multivariateSymmStable {ι : Type*} [Fintype ι] {α : ℝ}
    (hα : α ∈ Ioc 0 2) (w : ι → ℝ≥0) (s : ι → sphere (0 : E) 1) :
    ∃ P : ProbabilityMeasure E, ∀ t : E,
      charFun (P : Measure E) t =
        Complex.exp (-((∑ j : ι, (w j : ℝ) ^ α * |⟪(s j : E), t⟫_ℝ| ^ α : ℝ) : ℂ)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα (by norm_num) 1 0
  let μ : ι → Measure E := fun j ↦
    (TauCeti.Probability.stableMeasure α 0 1 0).map (fun r : ℝ ↦ ((w j : ℝ) * r) • (s j : E))
  let P_meas : Measure E := (Measure.pi μ).map (fun p : ι → E ↦ ∑ j, p j)
  refine ⟨⟨P_meas, inferInstance⟩, fun t ↦ ?_⟩
  have hchar_j (j : ι) : charFun (μ j) t =
      Complex.exp (-(((w j : ℝ) ^ α * |⟪(s j : E), t⟫_ℝ| ^ α : ℝ) : ℂ)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [show ∀ r : ℝ, (⟪((w j : ℝ) * r) • (s j : E), t⟫_ℝ : ℂ) * Complex.I =
      (((w j : ℝ) * ⟪(s j : E), t⟫_ℝ : ℝ) : ℂ) * (r : ℂ) * Complex.I from fun r ↦ by
      rw [real_inner_smul_left]; push_cast; ring]
    rw [← charFun_apply_real, charFun_stableMeasure_symm hα 1, NNReal.coe_one, one_mul,
      abs_mul, NNReal.abs_eq, Real.mul_rpow (NNReal.coe_nonneg (w j)) (abs_nonneg _)]
  change charFun P_meas t = _
  rw [congrFun (charFun_map_sum_pi_eq_prod μ) t, Finset.prod_apply]
  simp_rw [hchar_j, ← Complex.exp_sum]; congr 1; rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]

private lemma exists_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    ∃ μ : ProbabilityMeasure E,
      charFun (μ : Measure E) = fun t ↦ Complex.exp (-(spectralScalePow α Γ t : ℂ)) := by
  let hm_id := (measurable_id : Measurable (id : sphere (0 : E) 1 → _)).stronglyMeasurable
  let φ : ℕ → SimpleFunc (sphere (0 : E) 1) (sphere (0 : E) 1) := hm_id.approx
  let w (n : ℕ) (u : ↥(φ n).range) : ℝ≥0 := Real.toNNReal ((Γ.real (φ n ⁻¹' {u.1})) ^ (1 / α))
  let P (n : ℕ) := (exists_discrete_multivariateSymmStable hα (w n) Subtype.val).choose
  have hP_char (n : ℕ) (t : E) : charFun (P n : Measure E) t = Complex.exp
      (-((∫ x : sphere (0 : E) 1, |⟪((φ n x : sphere (0 : E) 1) : E), t⟫_ℝ| ^ α ∂Γ : ℝ) : ℂ)) := by
    rw [(exists_discrete_multivariateSymmStable hα (w n) Subtype.val).choose_spec t]; congr 3
    simp_rw [show ∀ u : ↥(φ n).range, (w n u : ℝ) ^ α = Γ.real (φ n ⁻¹' {u.1}) from fun u ↦ by
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg measureReal_nonneg _),
        ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hα.1.ne', Real.rpow_one]]
    let g (u : sphere (0 : E) 1) : ℝ := |⟪(u : E), t⟫_ℝ| ^ α
    change ∑ u : ↥(φ n).range, Γ.real (φ n ⁻¹' {u.1}) * g u.1 = ∫ x, g (φ n x) ∂Γ
    rw [Finset.sum_coe_sort (φ n).range (fun u ↦ Γ.real (φ n ⁻¹' {u}) * g u)]
    simp_rw [show ∀ u, Γ.real (φ n ⁻¹' {u}) * g u =
      ∫ x, (φ n ⁻¹' {u}).indicator (fun _ ↦ g u) x ∂Γ from fun u ↦ by
      rw [integral_indicator_const (g u) ((φ n).measurableSet_fiber u), smul_eq_mul]]
    rw [← integral_finsetSum _ fun u _ ↦
      (integrable_const (g u)).indicator ((φ n).measurableSet_fiber u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [Finset.sum_eq_single (φ n x)]
    · simp
    · exact fun u _ hu ↦
        indicator_of_notMem (fun hx ↦ hu (mem_singleton_iff.mp hx).symm) (fun _ ↦ g u)
    · exact fun hx ↦ False.elim (hx ((φ n).mem_range_self x))
  have h_cont : Continuous (fun t : E ↦ Complex.exp (-(spectralScalePow α Γ t : ℂ))) :=
    Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (continuous_spectralScalePow hα.1 Γ)).neg
  have hP_lim (t : E) : Tendsto (fun n ↦ charFun (P n : Measure E) t) atTop
      (𝓝 (Complex.exp (-(spectralScalePow α Γ t : ℂ)))) := by
    simp_rw [hP_char]
    refine (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousAt.tendsto.comp ?_
    rw [spectralScalePow_def]
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun n ↦ ?_)
      ⟨‖t‖ ^ α, Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_⟩
      (Eventually.of_forall fun x ↦ ?_)
    · have hsub : Measurable (fun x : sphere (0 : E) 1 ↦ ((φ n x : sphere (0 : E) 1) : E)) :=
        measurable_subtype_coe.comp (φ n).measurable
      exact (by fun_prop : Measurable fun x : sphere (0 : E) 1 ↦
        |⟪((φ n x : sphere (0 : E) 1) : E), t⟫_ℝ| ^ α).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_inner_sphere_le_norm (φ n x) t) hα.1.le
    · exact (((continuous_subtype_val.inner continuous_const).abs).rpow_const
        fun _ ↦ Or.inr hα.1.le).tendsto x |>.comp (hm_id.tendsto_approx x)
  obtain ⟨μ₀, hμ₀, -⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := P) h_cont.continuousAt hP_lim
  exact ⟨μ₀, hμ₀.1⟩

/-- Multivariate symmetric `α`-stable measure on `E` with spectral measure `Γ`: the unique
probability measure with characteristic function `t ↦ exp (-spectralScalePow α Γ t)` for
`α ∈ (0, 2]` and finite `Γ`, and `0` otherwise. -/
def multivariateSymmStable (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) : Measure E := by
  classical
  exact if h : α ∈ Ioc 0 2 ∧ IsFiniteMeasure Γ then
      (let _ : IsFiniteMeasure Γ := h.2; ((exists_multivariateSymmStable h.1 Γ).choose : Measure E))
    else 0

/-- Outside `0 < α ≤ 2` or for an infinite spectral measure, `multivariateSymmStable` is `0`. -/
@[simp] theorem multivariateSymmStable_of_invalid {α : ℝ} {Γ : Measure (sphere (0 : E) 1)}
    (h : α ≤ 0 ∨ 2 < α ∨ ¬ IsFiniteMeasure Γ) : multivariateSymmStable α Γ = 0 := by
  classical
  rw [multivariateSymmStable, dite_eq_right_iff]; rintro ⟨hα, hΓ⟩
  rcases h with h | h | h
  · linarith [hα.1]
  · linarith [hα.2]
  · exact absurd hΓ h

private lemma multivariateSymmStable_of_not_valid {α : ℝ} {Γ : Measure (sphere (0 : E) 1)}
    (h : ¬ (α ∈ Ioc 0 2 ∧ IsFiniteMeasure Γ)) : multivariateSymmStable α Γ = 0 :=
  multivariateSymmStable_of_invalid (by simpa only [mem_Ioc, not_and_or, not_lt, not_le, or_assoc]
    using h)

/-- For `α ∈ (0, 2]` and finite `Γ`, `multivariateSymmStable α Γ` is a probability measure. -/
theorem isProbabilityMeasure_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [hΓ : IsFiniteMeasure Γ] :
    IsProbabilityMeasure (multivariateSymmStable α Γ) := by
  classical rw [multivariateSymmStable, dite_eq_left ⟨hα, hΓ⟩]; infer_instance

/-- `multivariateSymmStable α Γ` is always a finite measure. -/
instance isFiniteMeasure_multivariateSymmStable (α : ℝ) (Γ : Measure (sphere (0 : E) 1)) :
    IsFiniteMeasure (multivariateSymmStable α Γ) := by
  by_cases h : α ∈ Ioc 0 2 ∧ IsFiniteMeasure Γ
  · let _ := h.2; let _ := isProbabilityMeasure_multivariateSymmStable h.1 Γ; infer_instance
  · rw [multivariateSymmStable_of_not_valid h]; infer_instance

/-- Characteristic function of `multivariateSymmStable α Γ` for `α ∈ (0, 2]` and finite `Γ`. -/
@[simp] theorem charFun_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [hΓ : IsFiniteMeasure Γ] (t : E) :
    charFun (multivariateSymmStable α Γ) t = Complex.exp (-(spectralScalePow α Γ t : ℂ)) := by
  classical
  rw [multivariateSymmStable, dite_eq_left ⟨hα, hΓ⟩]
  exact congrFun (exists_multivariateSymmStable hα Γ).choose_spec t

/-- Characteristic-function uniqueness characterization of `multivariateSymmStable α Γ`. -/
theorem eq_multivariateSymmStable_iff_charFun {α : ℝ} (hα : α ∈ Ioc 0 2) {μ : Measure E}
    [IsFiniteMeasure μ] {Γ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure Γ] :
    μ = multivariateSymmStable α Γ ↔
      ∀ t : E, charFun μ t = Complex.exp (-(spectralScalePow α Γ t : ℂ)) :=
  ⟨fun h t ↦ h ▸ charFun_multivariateSymmStable hα Γ t, fun h ↦ Measure.ext_of_charFun
    (funext fun t ↦ (h t).trans (charFun_multivariateSymmStable hα Γ t).symm)⟩

/-- At the zero spectral measure (`α ∈ (0, 2]`), `multivariateSymmStable` is `Measure.dirac 0`. -/
@[simp] theorem multivariateSymmStable_zero_measure {α : ℝ} (hα : α ∈ Ioc 0 2) :
    multivariateSymmStable (E := E) α 0 = Measure.dirac 0 := by
  symm; rw [eq_multivariateSymmStable_iff_charFun hα]; intro t; simp

/-- Convolution of multivariate symmetric `α`-stable laws adds their spectral measures. -/
theorem multivariateSymmStable_conv {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ₁ Γ₂ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ₁] [IsFiniteMeasure Γ₂] :
    multivariateSymmStable α Γ₁ ∗ multivariateSymmStable α Γ₂ =
      multivariateSymmStable α (Γ₁ + Γ₂) := by
  rw [eq_multivariateSymmStable_iff_charFun hα]; intro t
  rw [charFun_conv, charFun_multivariateSymmStable hα Γ₁ t,
    charFun_multivariateSymmStable hα Γ₂ t, ← Complex.exp_add, spectralScalePow_add hα.1]
  push_cast; ring_nf

/-- Pushing forward `stableMeasure α 0 σ 0` along `r ↦ r • v` gives spectral atom `(σ : ℝ) • v`. -/
theorem map_smul_stableMeasure {α : ℝ} (hα : α ∈ Ioc 0 2) (σ : ℝ≥0) (v : E) :
    (TauCeti.Probability.stableMeasure α 0 σ 0).map (fun r : ℝ ↦ r • v) =
      multivariateSymmStable α (symmSpectralAtom α ((σ : ℝ) • v)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα (by norm_num) σ 0
  rw [eq_multivariateSymmStable_iff_charFun hα]; intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [show ∀ r : ℝ, (⟪r • v, t⟫_ℝ : ℂ) * Complex.I = (⟪v, t⟫_ℝ : ℂ) * (r : ℂ) * Complex.I from
    fun r ↦ by rw [real_inner_smul_left]; push_cast; ring]
  rw [← charFun_apply_real, charFun_stableMeasure_symm hα σ,
    spectralScalePow_symmSpectralAtom hα.1, real_inner_smul_left]

/-- Independent finite linear combinations `∑ i, X i ω • v i` of symmetric scalar `α`-stable random
variables have law `multivariateSymmStable α (∑ i, symmSpectralAtom α ((σ i : ℝ) • v i))`. -/
theorem iIndepFun.hasLaw_sum_smul_stableMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {α : ℝ} {σ : ι → ℝ≥0}
    (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.stableMeasure α 0 (σ i) 0) P)
    (hα : α ∈ Ioc 0 2) (v : ι → E) :
    HasLaw (fun ω ↦ ∑ i, X i ω • v i)
      (multivariateSymmStable α (∑ i : ι, symmSpectralAtom α ((σ i : ℝ) • v i))) P := by
  let Y : ι → Ω → E := fun i ω ↦ X i ω • v i
  have hY_meas (i : ι) : AEMeasurable (Y i) P :=
    (by fun_prop : Measurable fun r : ℝ ↦ r • v i).comp_aemeasurable (hX i).aemeasurable
  have hY_indep : iIndepFun Y P := hindep.comp (fun i (r : ℝ) ↦ r • v i) (fun i ↦ by fun_prop)
  have hY_map (i : ι) :
      P.map (Y i) = multivariateSymmStable α (symmSpectralAtom α ((σ i : ℝ) • v i)) := by
    change P.map ((fun r : ℝ ↦ r • v i) ∘ X i) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX i).aemeasurable, (hX i).map_eq,
      map_smul_stableMeasure hα (σ i) (v i)]
  let _ := isFiniteMeasure_finset_sum Finset.univ (fun i ↦ symmSpectralAtom α ((σ i : ℝ) • v i))
  refine ⟨Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hY_meas i,
    (eq_multivariateSymmStable_iff_charFun hα).mpr fun t ↦ ?_⟩
  rw [congrFun (hY_indep.charFun_map_fun_sum_eq_prod hY_meas) t, Finset.prod_apply]
  simp_rw [hY_map, charFun_multivariateSymmStable hα _ t, ← Complex.exp_sum,
    spectralScalePow_finset_sum hα.1]
  congr 1; rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]

/-- 1D inner-product projection `x ↦ ⟪x, u⟫_ℝ` of `multivariateSymmStable α Γ` is
`stableMeasure α 0 (spectralScale α Γ u) 0`. -/
theorem map_inner_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (u : E) :
    (multivariateSymmStable α Γ).map (fun x : E ↦ ⟪x, u⟫_ℝ) =
      TauCeti.Probability.stableMeasure α 0 (spectralScale α Γ u) 0 := by
  have _ : IsFiniteMeasure ((multivariateSymmStable α Γ).map (fun x : E ↦ ⟪x, u⟫_ℝ)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun; ext r
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    charFun_stableMeasure_symm hα (spectralScale α Γ u) r]
  simp_rw [show ∀ x : E, (r : ℂ) * (⟪x, u⟫_ℝ : ℂ) * Complex.I = (⟪x, r • u⟫_ℝ : ℂ) * Complex.I from
    fun x ↦ by rw [real_inner_smul_right]; push_cast; ring]
  rw [← charFun_apply, charFun_multivariateSymmStable hα Γ (r • u),
    spectralScalePow_smul_right α Γ r u, abs_mul, NNReal.abs_eq,
    Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg r), spectralScale_rpow hα.1, mul_comm]

/-- Left-slot 1D inner-product projection `x ↦ ⟪u, x⟫_ℝ` of `multivariateSymmStable α Γ`. -/
theorem map_inner_left_multivariateSymmStable {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (u : E) :
    (multivariateSymmStable α Γ).map (fun x : E ↦ ⟪u, x⟫_ℝ) =
      TauCeti.Probability.stableMeasure α 0 (spectralScale α Γ u) 0 := by
  rw [show (fun x : E ↦ ⟪u, x⟫_ℝ) = fun x : E ↦ ⟪x, u⟫_ℝ from funext fun x ↦ real_inner_comm x u,
    map_inner_multivariateSymmStable hα Γ u]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_clm_norm_rpow_sphere [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} (hα : 0 < α) (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ]
    (L : E →L[ℝ] F) : Integrable (fun s : sphere (0 : E) 1 ↦ ‖L (s : E)‖ ^ α) Γ :=
  Integrable.of_bound (((L.continuous.comp continuous_subtype_val).norm.rpow_const
    fun _ ↦ Or.inr hα.le).aestronglyMeasurable) (‖L‖ ^ α) (Eventually.of_forall fun s ↦
    (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) α)).trans_le
      (Real.rpow_le_rpow (norm_nonneg _) ((L.le_opNorm (s : E)).trans_eq
        (by rw [norm_eq_of_mem_sphere s, mul_one])) hα.le))

/-- Pushing forward `multivariateSymmStable α Γ` along `L : E →L[ℝ] F` yields spectral measure
`spectralMixtureMeasure α (fun s ↦ L (s : E)) Γ`. -/
theorem map_continuousLinearMap_multivariateSymmStable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {α : ℝ} (hα : α ∈ Ioc 0 2) (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ]
    (L : E →L[ℝ] F) : (multivariateSymmStable α Γ).map L = multivariateSymmStable α
      (spectralMixtureMeasure α (fun s : sphere (0 : E) 1 ↦ L (s : E)) Γ) := by
  have hg_meas : AEMeasurable (fun s : sphere (0 : E) 1 ↦ L (s : E)) Γ :=
    (L.continuous.comp continuous_subtype_val).measurable.aemeasurable
  have hg_int := integrable_clm_norm_rpow_sphere hα.1 Γ L
  let _ : IsFiniteMeasure (spectralMixtureMeasure α (fun s : sphere (0 : E) 1 ↦ L (s : E)) Γ) :=
    isFiniteMeasure_spectralMixtureMeasure hα.1 hg_meas hg_int
  have _ : IsFiniteMeasure ((multivariateSymmStable α Γ).map L) := Measure.isFiniteMeasure_map _ _
  rw [eq_multivariateSymmStable_iff_charFun hα]; intro y
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    spectralScalePow_spectralMixtureMeasure hα.1 hg_meas hg_int y]
  simp_rw [fun x : E ↦ (ContinuousLinearMap.adjoint_inner_right L x y).symm]
  rw [← charFun_apply, charFun_multivariateSymmStable hα Γ (L.adjoint y), spectralScalePow_def]

/-- Weak convergence of `multivariateSymmStable α (Γ_seq n)` to `multivariateSymmStable α Γ` in
`ProbabilityMeasure E` is equivalent to pointwise convergence of `spectralScalePow` on `E`. -/
theorem tendsto_multivariateSymmStable_iff_forall {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ_seq : ℕ → Measure (sphere (0 : E) 1)) [∀ n, IsFiniteMeasure (Γ_seq n)]
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    Tendsto (β := ProbabilityMeasure E) (fun n : ℕ ↦ (⟨multivariateSymmStable α (Γ_seq n),
      isProbabilityMeasure_multivariateSymmStable hα (Γ_seq n)⟩ : ProbabilityMeasure E)) atTop
      (𝓝 (⟨multivariateSymmStable α Γ,
        isProbabilityMeasure_multivariateSymmStable hα Γ⟩ : ProbabilityMeasure E)) ↔
      ∀ t : E, Tendsto (fun n ↦ spectralScalePow α (Γ_seq n) t) atTop
        (𝓝 (spectralScalePow α Γ t)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.trans ?_
  simp_rw [ProbabilityMeasure.coe_mk, charFun_multivariateSymmStable hα]
  refine forall_congr' fun t ↦ ⟨fun h ↦ ?_, fun h ↦
    (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousAt.tendsto.comp h⟩
  have hnorm := h.norm
  simp_rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hnorm
  have hlog := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hnorm
  simp only [Function.comp_def, Real.log_exp] at hlog; simpa only [neg_neg] using hlog.neg

/-- Weak convergence of `multivariateSymmStable α (Γ_seq n)` to `multivariateSymmStable α Γ` is
equivalent to pointwise convergence of `spectralScalePow` on the unit sphere. -/
theorem tendsto_multivariateSymmStable_iff_forall_sphere {α : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ_seq : ℕ → Measure (sphere (0 : E) 1)) [∀ n, IsFiniteMeasure (Γ_seq n)]
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] :
    Tendsto (β := ProbabilityMeasure E) (fun n : ℕ ↦ (⟨multivariateSymmStable α (Γ_seq n),
      isProbabilityMeasure_multivariateSymmStable hα (Γ_seq n)⟩ : ProbabilityMeasure E)) atTop
      (𝓝 (⟨multivariateSymmStable α Γ,
        isProbabilityMeasure_multivariateSymmStable hα Γ⟩ : ProbabilityMeasure E)) ↔
      ∀ u : sphere (0 : E) 1, Tendsto (fun n ↦ spectralScalePow α (Γ_seq n) (u : E)) atTop
        (𝓝 (spectralScalePow α Γ (u : E))) := by
  refine (tendsto_multivariateSymmStable_iff_forall hα Γ_seq Γ).trans
    ⟨fun h u ↦ h (u : E), fun h t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp [spectralScalePow_zero_right hα.1]
  · let u : sphere (0 : E) 1 := ⟨‖t‖⁻¹ • t, inv_norm_smul_mem_sphere ht⟩
    have ht_eq : t = ‖t‖ • (u : E) := (smul_inv_smul₀ (norm_ne_zero_iff.mpr ht) t).symm
    rw [ht_eq]; simp_rw [spectralScalePow_smul_right α _ ‖t‖ (u : E)]
    exact (h u).const_mul (|‖t‖| ^ α)

/-- Fractional absolute inner-product moments of order `0 ≤ q < α` are integrable (`α ∈ (0, 2]`). -/
theorem integrable_abs_inner_rpow_multivariateSymmStable {α q : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (hq0 : 0 ≤ q) (hqα : q < α) (u : E) :
    Integrable (fun x : E ↦ |⟪x, u⟫_ℝ| ^ q) (multivariateSymmStable α Γ) := by
  rcases hq0.eq_or_lt with rfl | hq
  · simp only [Real.rpow_zero]; exact integrable_const 1
  · have h := integrable_map_measure (μ := multivariateSymmStable α Γ)
      (f := fun x : E ↦ ⟪x, u⟫_ℝ) (g := fun y : ℝ ↦ |y| ^ q) (by fun_prop) (by fun_prop)
    rw [map_inner_multivariateSymmStable hα Γ u] at h
    exact h.mp ((TauCeti.Probability.integrable_abs_rpow_stableMeasure_iff hα (by norm_num) hq).mpr
      (Or.inr (Or.inr hqα)))

/-- Exact directional scaling for fractional absolute inner-product moments (`0 < q < α`). -/
theorem integral_abs_inner_rpow_multivariateSymmStable {α q : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (hq : 0 < q) (hqα : q < α) (u : E) :
    ∫ x : E, |⟪x, u⟫_ℝ| ^ q ∂multivariateSymmStable α Γ = (spectralScale α Γ u : ℝ) ^ q *
      ∫ z : ℝ, |z| ^ q ∂TauCeti.Probability.stableMeasure α 0 1 0 := by
  have hproj : ∫ x : E, |⟪x, u⟫_ℝ| ^ q ∂multivariateSymmStable α Γ =
      ∫ y : ℝ, |y - 0| ^ q ∂TauCeti.Probability.stableMeasure α 0 (spectralScale α Γ u) 0 := by
    rw [← map_inner_multivariateSymmStable hα Γ u, integral_map (by fun_prop) (by fun_prop)]
    simp only [sub_zero]
  have hstd := TauCeti.Probability.integral_abs_sub_rpow_stableMeasure hα hq hqα 1 0
  simp only [sub_zero, NNReal.coe_one, Real.one_rpow, one_mul] at hstd
  rw [hproj,
    TauCeti.Probability.integral_abs_sub_rpow_stableMeasure hα hq hqα (spectralScale α Γ u) 0,
    hstd]
  ring

/-- Norm moments `x ↦ ‖x‖ ^ q` of order `0 ≤ q < α` are integrable (`α ∈ (0, 2]`). -/
theorem integrable_norm_rpow_multivariateSymmStable {α q : ℝ} (hα : α ∈ Ioc 0 2)
    (Γ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure Γ] (hq0 : 0 ≤ q) (hqα : q < α) :
    Integrable (fun x : E ↦ ‖x‖ ^ q) (multivariateSymmStable α Γ) := by
  rcases hq0.eq_or_lt with rfl | hq
  · simp only [Real.rpow_zero]; exact integrable_const 1
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  rcases eq_or_ne d 0 with hd0 | hd
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    rw [show (fun x : E ↦ ‖x‖ ^ q) = fun _ ↦ 0 from funext fun x ↦ by
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow hq.ne']]
    exact integrable_zero _ _ _
  have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
  refine ((integrable_finsetSum Finset.univ fun i _ ↦
    integrable_abs_inner_rpow_multivariateSymmStable hα Γ hq.le hqα (b i)).const_mul
    ((d : ℝ) ^ q)).mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hq.le).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |⟪x, b i⟫_ℝ|) hne
  have h_norm_le : ‖x‖ ≤ (d : ℝ) * |⟪x, b i₀⟫_ℝ| := by
    calc ‖x‖ = ‖∑ i : Fin d, ⟪b i, x⟫_ℝ • b i‖ := by rw [b.sum_repr' x]
      _ ≤ ∑ i : Fin d, ‖⟪b i, x⟫_ℝ • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |⟪x, b i⟫_ℝ| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, b.norm_eq_one i, mul_one, real_inner_comm]
      _ ≤ ∑ _i : Fin d, |⟪x, b i₀⟫_ℝ| := Finset.sum_le_sum fun i hi ↦ hi₀ i hi
      _ = (d : ℝ) * |⟪x, b i₀⟫_ℝ| := by simp [d]
  exact (Real.rpow_le_rpow (norm_nonneg x) h_norm_le hq.le).trans
    ((Real.mul_rpow (Nat.cast_nonneg d) (abs_nonneg _)).trans_le (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i : Fin d ↦ |⟪x, b i⟫_ℝ| ^ q)
        (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Finset.mem_univ i₀))
      (Real.rpow_nonneg (Nat.cast_nonneg d) q)))

/-! ### Section 4: Predicate & Nontrivial Witnesses -/

/-- Predicate asserting that `μ : Measure E` is `multivariateSymmStable α Γ` for some finite
spectral measure `Γ` on the unit sphere. -/
def IsMultivariateSymmStable (α : ℝ) (μ : Measure E) : Prop :=
  ∃ Γ : Measure (sphere (0 : E) 1), IsFiniteMeasure Γ ∧ μ = multivariateSymmStable α Γ

@[simp, grind =] theorem isMultivariateSymmStable_iff {α : ℝ} {μ : Measure E} :
    IsMultivariateSymmStable α μ ↔
      ∃ Γ : Measure (sphere (0 : E) 1), IsFiniteMeasure Γ ∧ μ = multivariateSymmStable α Γ := by
  rfl

/-- Every `IsMultivariateSymmStable α μ` with `α ∈ (0, 2]` is a probability measure. -/
theorem IsMultivariateSymmStable.isProbabilityMeasure {α : ℝ} (hα : α ∈ Ioc 0 2) {μ : Measure E}
    (hμ : IsMultivariateSymmStable α μ) : IsProbabilityMeasure μ := by
  rcases hμ with ⟨Γ, hΓ, rfl⟩; exact isProbabilityMeasure_multivariateSymmStable hα Γ

/-- `IsMultivariateSymmStable α` is closed under measure convolution for `α ∈ (0, 2]`. -/
theorem IsMultivariateSymmStable.conv {α : ℝ} (hα : α ∈ Ioc 0 2) {μ₁ μ₂ : Measure E}
    (h₁ : IsMultivariateSymmStable α μ₁) (h₂ : IsMultivariateSymmStable α μ₂) :
    IsMultivariateSymmStable α (μ₁ ∗ μ₂) := by
  rcases h₁ with ⟨Γ₁, hΓ₁, rfl⟩; rcases h₂ with ⟨Γ₂, hΓ₂, rfl⟩
  exact ⟨Γ₁ + Γ₂, inferInstance, multivariateSymmStable_conv hα Γ₁ Γ₂⟩

/-- `IsMultivariateSymmStable α` is preserved under continuous linear maps (`0 < α ≤ 2`). -/
theorem IsMultivariateSymmStable.map_continuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {α : ℝ} (hα : α ∈ Ioc 0 2) {μ : Measure E} (hμ : IsMultivariateSymmStable α μ)
    (L : E →L[ℝ] F) : IsMultivariateSymmStable α (μ.map L) := by
  rcases hμ with ⟨Γ, hΓ, rfl⟩
  exact ⟨spectralMixtureMeasure α (fun s : sphere (0 : E) 1 ↦ L (s : E)) Γ,
    isFiniteMeasure_spectralMixtureMeasure hα.1
      (L.continuous.comp continuous_subtype_val).measurable.aemeasurable
      (integrable_clm_norm_rpow_sphere hα.1 Γ L),
    map_continuousLinearMap_multivariateSymmStable hα Γ L⟩

/-- A nonzero point mass `Measure.dirac v` (`v ≠ 0`) is never multivariate symmetric `α`-stable. -/
theorem not_isMultivariateSymmStable_dirac_of_ne_zero (α : ℝ) {v : E} (hv : v ≠ 0) :
    ¬ IsMultivariateSymmStable α (Measure.dirac v) := by
  rintro ⟨Γ, hΓ, h_eq⟩
  by_cases hα : α ∈ Ioc 0 2
  · let t : E := (Real.pi / (2 * ‖v‖ ^ 2)) • v
    have hchar := congrArg (fun μ : Measure E ↦ (charFun μ t).im) h_eq
    rw [charFun_multivariateSymmStable hα Γ t, charFun_dirac, ← Complex.ofReal_neg,
      Complex.exp_ofReal_im] at hchar
    have hvt : ⟪v, t⟫_ℝ = Real.pi / 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
    rw [hvt, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two] at hchar; linarith
  · rw [multivariateSymmStable_of_not_valid (fun h ↦ hα h.1)] at h_eq
    have huniv := congrArg (fun μ : Measure E ↦ μ univ) h_eq; simp at huniv
end MultivariateSymmStable

section Witnesses
/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` with positive spectral mass. -/
theorem exists_isMultivariateSymmStable_pos_mass_euclidean2 {α : ℝ} (hα : α ∈ Ioc 0 2) :
    ∃ (Γ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (μ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsFiniteMeasure Γ ∧ 0 < Γ.real univ ∧ μ = multivariateSymmStable α Γ ∧
        IsMultivariateSymmStable α μ ∧ μ ≠ Measure.dirac 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let Γ := symmSpectralAtom α e₀
  refine ⟨Γ, multivariateSymmStable α Γ, inferInstance, ?_, rfl, ⟨Γ, inferInstance, rfl⟩, ?_⟩
  · rw [symmSpectralAtom_real_univ hα.1, he₀_norm, Real.one_rpow]; exact zero_lt_one
  · intro hdirac
    have hchar := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ (charFun ν e₀).re) hdirac
    rw [charFun_multivariateSymmStable hα Γ e₀, charFun_dirac, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re,
      spectralScalePow_symmSpectralAtom hα.1, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
      abs_one, Real.one_rpow, ← Complex.ofReal_neg, Complex.exp_ofReal_re] at hchar
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` for every `α : ℝ`. -/
theorem exists_not_isMultivariateSymmStable_euclidean2 (α : ℝ) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ ¬ IsMultivariateSymmStable α μ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg norm h
  exact ⟨Measure.dirac e₀, inferInstance, not_isMultivariateSymmStable_dirac_of_ne_zero α he₀_ne⟩
end Witnesses

end ProbabilityTheory
