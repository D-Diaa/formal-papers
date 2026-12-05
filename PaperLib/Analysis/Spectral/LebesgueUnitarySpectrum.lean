/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.Spectral.UnitaryMultiplicity
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Lebesgue and Simple Lebesgue Unitary Spectrum

Lebesgue and simple Lebesgue unitary spectrum for unitary operators `U : H ≃ₗᵢ[ℂ] H` on a
complex Hilbert space `H`:

1. **Lebesgue unitary spectrum (`HasLebesgueUnitarySpectrum`)**: equivalence of the maximal
   spectral type to `TauCeti.Probability.uniformSphereMeasure ℂ`, unitary conjugacy invariance,
   null-projection characterization (`HasLebesgueUnitarySpectrum.proj_eq_zero_iff`), and
   implication of continuous unitary spectrum.
2. **Simple Lebesgue unitary spectrum (`HasSimpleLebesgueUnitarySpectrum`)**: unitary equivalence
   with `JacobiOperator.bilateralShift` on `ℓ²(ℤ, ℂ)`, conjugacy invariance, explicit intertwining
   equivalences from `mulCircleEquiv (uniformSphereMeasure ℂ)` and `mulExpUnitIntervalEquiv`,
   implications for simple, Lebesgue, and continuous spectrum, and non-vacuity/sharpness
   witnesses.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VII.2.
* M. Queffélec, *Substitution Dynamical Systems — Spectral Analysis*, 2nd ed., LNM 1294,
  Springer (2010), Chapter 2.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace MeasureTheory

/-! ### Private Circle and Reindexing Helpers -/

private local instance instFactTwoPiPosLUS : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private local instance instFactOnePosLUS : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def homeomorphCircleSphere : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  AddCircle.homeomorphCircle'

private lemma map_homeomorphCircleSphere_haar :
    (AddCircle.haarAddCircle (T := 2 * π)).map homeomorphCircleSphere =
      TauCeti.Probability.uniformSphereMeasure ℂ :=
  TauCeti.Probability.map_homeomorphCircle'_haarAddCircle

private lemma homeomorphCircle'_coe_eq_fourier_one (x : AddCircle (2 * π)) :
    (homeomorphCircleSphere x : ℂ) = fourier (T := 2 * π) 1 x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change ((AddCircle.homeomorphCircle' (t : AddCircle (2 * π)) : Circle) : ℂ) =
      fourier (T := 2 * π) 1 (t : AddCircle (2 * π))
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, fourier_coe_apply]
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]

private lemma uniformSphereMeasure_complex_singleton (z : Metric.sphere (0 : ℂ) 1) :
    TauCeti.Probability.uniformSphereMeasure ℂ {z} = 0 := by
  rw [← map_homeomorphCircleSphere_haar,
    Measure.map_apply homeomorphCircleSphere.measurable (measurableSet_singleton z)]
  have hpre : homeomorphCircleSphere ⁻¹' {z} = {homeomorphCircleSphere.symm z} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact homeomorphCircleSphere.toEquiv.eq_symm_apply.symm
  rw [hpre]
  have hvol : (volume : Measure (AddCircle (2 * π))) {homeomorphCircleSphere.symm z} = 0 := by
    have hmp := AddCircle.measurePreserving_mk (2 * π) 0
    have hmeas : Measurable (fun t : ℝ ↦ (t : AddCircle (2 * π))) :=
      (AddCircle.continuous_mk' _).measurable
    rw [← hmp.map_eq, Measure.map_apply hmeas (measurableSet_singleton _),
      Measure.restrict_apply (hmeas (measurableSet_singleton _))]
    have hsub : ((↑) : ℝ → AddCircle (2 * π)) ⁻¹' {homeomorphCircleSphere.symm z} ∩
        Set.Ioc 0 (0 + 2 * π) ⊆
          {(AddCircle.equivIoc (2 * π) 0 (homeomorphCircleSphere.symm z)).1} := by
      intro t ⟨ht1, ht2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht1 ⊢
      have h2 := AddCircle.equivIoc_coe_eq (p := 2 * π) (a := 0) ht2
      rw [ht1] at h2; exact congrArg Subtype.val h2.symm
    exact measure_mono_null hsub (measure_singleton _)
  have hsmul := congrArg (fun μ : Measure (AddCircle (2 * π)) ↦ μ {homeomorphCircleSphere.symm z})
    (AddCircle.volume_eq_smul_haarAddCircle (T := 2 * π))
  simp only [smul_apply, smul_eq_mul, hvol] at hsmul
  exact (mul_eq_zero.mp hsmul.symm).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-! ### 1. Lebesgue Unitary Spectrum -/

section LebesgueSpectrum

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unitary operator `U : H ≃ₗᵢ[ℂ] H` has **Lebesgue unitary spectrum** if its maximal spectral
type is equivalent to `TauCeti.Probability.uniformSphereMeasure ℂ`. -/
def HasLebesgueUnitarySpectrum (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ ψ : H, (unitaryEquivSpectralPVM U).diag ψ ≪ TauCeti.Probability.uniformSphereMeasure ℂ) ∧
    ∃ ψ₀ : H, TauCeti.Probability.uniformSphereMeasure ℂ ≪ (unitaryEquivSpectralPVM U).diag ψ₀

/-- Definitional unfolding of `MeasureTheory.HasLebesgueUnitarySpectrum`. -/
lemma hasLebesgueUnitarySpectrum_def (U : H ≃ₗᵢ[ℂ] H) :
    HasLebesgueUnitarySpectrum U =
      ((∀ ψ : H,
          (unitaryEquivSpectralPVM U).diag ψ ≪ TauCeti.Probability.uniformSphereMeasure ℂ) ∧
        ∃ ψ₀ : H,
          TauCeti.Probability.uniformSphereMeasure ℂ ≪ (unitaryEquivSpectralPVM U).diag ψ₀) := by
  rfl

/-- Characterization of `MeasureTheory.HasLebesgueUnitarySpectrum`. -/
theorem hasLebesgueUnitarySpectrum_iff (U : H ≃ₗᵢ[ℂ] H) :
    HasLebesgueUnitarySpectrum U ↔
      (∀ ψ : H,
          (unitaryEquivSpectralPVM U).diag ψ ≪ TauCeti.Probability.uniformSphereMeasure ℂ) ∧
        ∃ ψ₀ : H,
          TauCeti.Probability.uniformSphereMeasure ℂ ≪ (unitaryEquivSpectralPVM U).diag ψ₀ := by
  rfl

/-- Unitary conjugacy invariance of Lebesgue unitary spectrum. -/
theorem hasLebesgueUnitarySpectrum_iff_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    HasLebesgueUnitarySpectrum U ↔ HasLebesgueUnitarySpectrum V := by
  rw [hasLebesgueUnitarySpectrum_iff, hasLebesgueUnitarySpectrum_iff]
  constructor
  · rintro ⟨h1, ψ₀, h2⟩
    exact ⟨fun η ↦ by
        rw [← W.apply_symm_apply η, unitaryEquivSpectralPVM_diag_of_intertwines W hW]
        exact h1 (W.symm η),
      W ψ₀, by rw [unitaryEquivSpectralPVM_diag_of_intertwines W hW]; exact h2⟩
  · rintro ⟨h1, η₀, h2⟩
    exact ⟨fun ψ ↦ by
        rw [← unitaryEquivSpectralPVM_diag_of_intertwines W hW]; exact h1 (W ψ),
      W.symm η₀, by
        rw [← unitaryEquivSpectralPVM_diag_of_intertwines W hW, W.apply_symm_apply]; exact h2⟩

/-- Under Lebesgue unitary spectrum, a measurable spectral projection vanishes if and only if the
Borel set has zero uniform circle measure. -/
theorem HasLebesgueUnitarySpectrum.proj_eq_zero_iff {U : H ≃ₗᵢ[ℂ] H}
    (hU : HasLebesgueUnitarySpectrum U) {B : Set (Metric.sphere (0 : ℂ) 1)}
    (hB : MeasurableSet B) :
    (unitaryEquivSpectralPVM U).proj B hB = 0 ↔
      TauCeti.Probability.uniformSphereMeasure ℂ B = 0 := by
  rw [ProjValMeasure.proj_eq_zero_iff_forall_diag_apply_eq_zero]
  rcases hU with ⟨h1, ψ₀, h2⟩
  exact ⟨fun h ↦ h2 (h ψ₀), fun h ψ ↦ h1 ψ h⟩

/-- Every unitary operator with Lebesgue unitary spectrum has continuous unitary spectrum. -/
theorem HasLebesgueUnitarySpectrum.hasContinuousUnitarySpectrum {U : H ≃ₗᵢ[ℂ] H}
    (hU : HasLebesgueUnitarySpectrum U) :
    HasContinuousUnitarySpectrum U :=
  (hasContinuousUnitarySpectrum_iff U).mpr fun ψ z ↦
    hU.1 ψ (uniformSphereMeasure_complex_singleton z)

end LebesgueSpectrum

/-! ### 2. Simple Lebesgue Unitary Spectrum -/

section SimpleLebesgue

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A unitary operator `U : H ≃ₗᵢ[ℂ] H` has **simple Lebesgue unitary spectrum** if it is
unitarily equivalent to the bilateral shift `JacobiOperator.bilateralShift` on `ℓ²(ℤ, ℂ)`. -/
def HasSimpleLebesgueUnitarySpectrum (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ W : H ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
    ∀ v, W (U v) = JacobiOperator.bilateralShift (W v)

/-- Definitional unfolding of `MeasureTheory.HasSimpleLebesgueUnitarySpectrum`. -/
lemma hasSimpleLebesgueUnitarySpectrum_def (U : H ≃ₗᵢ[ℂ] H) :
    HasSimpleLebesgueUnitarySpectrum U =
      (∃ W : H ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
        ∀ v, W (U v) = JacobiOperator.bilateralShift (W v)) := by
  rfl

/-- Characterization of `MeasureTheory.HasSimpleLebesgueUnitarySpectrum`. -/
theorem hasSimpleLebesgueUnitarySpectrum_iff (U : H ≃ₗᵢ[ℂ] H) :
    HasSimpleLebesgueUnitarySpectrum U ↔
      ∃ W : H ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2,
        ∀ v, W (U v) = JacobiOperator.bilateralShift (W v) := by
  rfl

/-- Unitary conjugacy invariance of simple Lebesgue unitary spectrum. -/
theorem hasSimpleLebesgueUnitarySpectrum_iff_of_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) :
    HasSimpleLebesgueUnitarySpectrum U ↔ HasSimpleLebesgueUnitarySpectrum V := by
  rw [hasSimpleLebesgueUnitarySpectrum_iff, hasSimpleLebesgueUnitarySpectrum_iff]
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨W.symm.trans Φ, fun y ↦ ?_⟩
    simp only [LinearIsometryEquiv.trans_apply]
    have h1 : W.symm (V y) = U (W.symm y) := by
      apply W.injective; rw [W.apply_symm_apply, hW, W.apply_symm_apply]
    rw [h1, hΦ]
  · rintro ⟨Φ, hΦ⟩
    exact ⟨W.trans Φ, fun x ↦ by simp only [LinearIsometryEquiv.trans_apply, hW, hΦ]⟩

end SimpleLebesgue

/-! ### 3. Explicit Unitary Models for Simple Lebesgue Spectrum -/

section ExplicitModels

private lemma exp_two_pi_I_norm (x : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * (π : ℂ) * Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma measurable_exp_two_pi_I :
    Measurable fun x : ℝ ↦ Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ)) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable

/-- The unitary multiplication operator `(M f)(x) = exp(2πi x) * f(x)` on
`Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))`. -/
def mulExpUnitIntervalEquiv :
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  mulUnitModulusEquiv (volume.restrict (Set.Icc (0 : ℝ) 1))
    (fun x : ℝ ↦ Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ)))
    measurable_exp_two_pi_I exp_two_pi_I_norm

/-- Almost-everywhere pointwise action of `MeasureTheory.mulExpUnitIntervalEquiv`. -/
theorem coeFn_mulExpUnitIntervalEquiv (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⇑(mulExpUnitIntervalEquiv f) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ Complex.exp (2 * (π : ℂ) * Complex.I * (x : ℂ)) * f x :=
  coeFn_mulUnitModulusEquiv _ _ measurable_exp_two_pi_I exp_two_pi_I_norm f

private def lpIntNegEquiv : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  have hmem : ∀ ψ : lp (fun _ : ℤ ↦ ℂ) 2, Memℓp (fun n : ℤ ↦ ψ (-n)) 2 := fun ψ ↦ by
    have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ -n)
      (fun _ _ _ _ heq ↦ neg_injective heq)
    rwa [Set.indicator_univ] at h
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ ↦ ⟨fun n ↦ ψ (-n), hmem ψ⟩
      invFun := fun ψ ↦ ⟨fun n ↦ ψ (-n), hmem ψ⟩
      left_inv := fun ψ ↦ by ext n; simp
      right_inv := fun ψ ↦ by ext n; simp
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun n : ℤ ↦ -n) (fun _ _ _ _ heq ↦ neg_injective heq) fun n ↦ by simp)
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun n : ℤ ↦ -n) (fun _ _ _ _ heq ↦ neg_injective heq) fun n ↦ by simp)

private lemma lpIntNegEquiv_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    lpIntNegEquiv ψ n = ψ (-n) := rfl

private lemma measurePreserving_homeomorphCircleSphere :
    MeasurePreserving homeomorphCircleSphere (AddCircle.haarAddCircle (T := 2 * π))
      (TauCeti.Probability.uniformSphereMeasure ℂ) :=
  ⟨homeomorphCircleSphere.measurable, map_homeomorphCircleSphere_haar⟩

private lemma measurePreserving_homeomorphCircleSphere_symm :
    MeasurePreserving homeomorphCircleSphere.symm (TauCeti.Probability.uniformSphereMeasure ℂ)
      (AddCircle.haarAddCircle (T := 2 * π)) :=
  ⟨homeomorphCircleSphere.symm.measurable, by
    rw [← map_homeomorphCircleSphere_haar,
      Measure.map_map homeomorphCircleSphere.symm.measurable homeomorphCircleSphere.measurable,
      show (homeomorphCircleSphere.symm : Metric.sphere (0 : ℂ) 1 → AddCircle (2 * π)) ∘
        homeomorphCircleSphere = id from funext homeomorphCircleSphere.symm_apply_apply,
      Measure.map_id]⟩

private def circleUniformToAddCircleEquiv :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_homeomorphCircleSphere
    measurePreserving_homeomorphCircleSphere_symm
    (EventuallyEq.of_eq (funext homeomorphCircleSphere.apply_symm_apply))

private lemma coeFn_circleUniformToAddCircleEquiv
    (f : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ)) :
    ⇑(circleUniformToAddCircleEquiv f) =ᵐ[AddCircle.haarAddCircle (T := 2 * π)]
      ⇑f ∘ homeomorphCircleSphere :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_homeomorphCircleSphere
    measurePreserving_homeomorphCircleSphere_symm _ f

/-- Explicit unitary equivalence between `Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ)`
and `ℓ²(ℤ, ℂ)` intertwining `mulCircleEquiv (uniformSphereMeasure ℂ)` with
`JacobiOperator.bilateralShift`. -/
def mulCircleHaarEquivBilateralShift :
    Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ) ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (circleUniformToAddCircleEquiv.trans (fourierBasis (T := 2 * π)).repr).trans lpIntNegEquiv

/-- `mulCircleHaarEquivBilateralShift` intertwines `mulCircleEquiv (uniformSphereMeasure ℂ)`
with `JacobiOperator.bilateralShift`. -/
theorem mulCircleHaarEquivBilateralShift_mulCircleEquiv
    (f : Lp ℂ 2 (TauCeti.Probability.uniformSphereMeasure ℂ)) :
    mulCircleHaarEquivBilateralShift
        (mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ) f) =
      JacobiOperator.bilateralShift (mulCircleHaarEquivBilateralShift f) := by
  ext n
  simp only [mulCircleHaarEquivBilateralShift, LinearIsometryEquiv.trans_apply,
    lpIntNegEquiv_apply, JacobiOperator.bilateralShift_apply, fourierBasis_repr]
  have hae : ⇑(circleUniformToAddCircleEquiv
        (mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ) f)) =ᵐ[
          AddCircle.haarAddCircle (T := 2 * π)]
      ⇑((fourierLp (T := 2 * π) ∞ 1 • circleUniformToAddCircleEquiv f :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)))) := by
    filter_upwards [coeFn_circleUniformToAddCircleEquiv
        (mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ) f),
      measurePreserving_homeomorphCircleSphere.quasiMeasurePreserving.ae_eq_comp
        (coeFn_mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ) f),
      coeFn_circleUniformToAddCircleEquiv f,
      TauCeti.coeFn_fourierLp_smul (T := 2 * π) 1 (circleUniformToAddCircleEquiv f)]
      with x h1 h2 h3 h4
    rw [h1, h2, Function.comp_apply, h4, h3, Function.comp_apply]
    exact congrArg (· * f (homeomorphCircleSphere x)) (homeomorphCircle'_coe_eq_fourier_one x)
  rw [fourierCoeff_congr_ae hae, TauCeti.fourierCoeff_fourierLp_smul]; congr 1; ring

private lemma measurePreserving_equivIoc_unitInterval :
    MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIoc (1 : ℝ) 0 x).1)
      (AddCircle.haarAddCircle (T := (1 : ℝ))) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h12 : MeasurePreserving (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIoc (1 : ℝ) 0 x).1)
      (volume : Measure (AddCircle (1 : ℝ))) (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))) :=
    MeasurePreserving.comp
      ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc volume⟩
      (AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := 0))
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    show AddCircle.haarAddCircle (T := (1 : ℝ)) = volume by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]]
  simpa only [zero_add] using h12

private lemma measurePreserving_mk_unitInterval :
    MeasurePreserving (fun x : ℝ ↦ (x : AddCircle (1 : ℝ)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    show AddCircle.haarAddCircle (T := (1 : ℝ)) = volume by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]]
  simpa only [zero_add] using AddCircle.measurePreserving_mk (1 : ℝ) 0

private def unitIntervalToAddCircleEquiv :
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_mk_unitInterval
    measurePreserving_equivIoc_unitInterval
    (EventuallyEq.of_eq (funext fun _ ↦ AddCircle.coe_equivIoc))).symm

private lemma coeFn_unitIntervalToAddCircleEquiv
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ⇑(unitIntervalToAddCircleEquiv f) =ᵐ[AddCircle.haarAddCircle (T := (1 : ℝ))]
      ⇑f ∘ (fun x : AddCircle (1 : ℝ) ↦ (AddCircle.equivIoc (1 : ℝ) 0 x).1) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ measurePreserving_mk_unitInterval
    measurePreserving_equivIoc_unitInterval _ f

/-- Explicit unitary equivalence between `Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))` and
`ℓ²(ℤ, ℂ)` intertwining `mulExpUnitIntervalEquiv` with `JacobiOperator.bilateralShift`. -/
def unitIntervalEquivBilateralShift :
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (unitIntervalToAddCircleEquiv.trans (fourierBasis (T := (1 : ℝ))).repr).trans lpIntNegEquiv

/-- `unitIntervalEquivBilateralShift` intertwines `mulExpUnitIntervalEquiv` with
`JacobiOperator.bilateralShift`. -/
theorem unitIntervalEquivBilateralShift_mulExpUnitIntervalEquiv
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    unitIntervalEquivBilateralShift (mulExpUnitIntervalEquiv f) =
      JacobiOperator.bilateralShift (unitIntervalEquivBilateralShift f) := by
  ext n
  simp only [unitIntervalEquivBilateralShift, LinearIsometryEquiv.trans_apply,
    lpIntNegEquiv_apply, JacobiOperator.bilateralShift_apply, fourierBasis_repr]
  have hae : ⇑(unitIntervalToAddCircleEquiv (mulExpUnitIntervalEquiv f)) =ᵐ[
        AddCircle.haarAddCircle (T := (1 : ℝ))]
      ⇑((fourierLp (T := (1 : ℝ)) ∞ 1 • unitIntervalToAddCircleEquiv f :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))))) := by
    filter_upwards [coeFn_unitIntervalToAddCircleEquiv (mulExpUnitIntervalEquiv f),
      measurePreserving_equivIoc_unitInterval.quasiMeasurePreserving.ae_eq_comp
        (coeFn_mulExpUnitIntervalEquiv f),
      coeFn_unitIntervalToAddCircleEquiv f,
      TauCeti.coeFn_fourierLp_smul (T := (1 : ℝ)) 1 (unitIntervalToAddCircleEquiv f)]
      with x h1 h2 h3 h4
    rw [h1, h2, Function.comp_apply, h4, h3, Function.comp_apply]; congr 1
    symm; conv_lhs => rw [← AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := x)]
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  rw [fourierCoeff_congr_ae hae, TauCeti.fourierCoeff_fourierLp_smul]; congr 1; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma simpleLebesgue_intertwines_mulCircle {U : H ≃ₗᵢ[ℂ] H}
    {W : H ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2}
    (hW : ∀ v, W (U v) = JacobiOperator.bilateralShift (W v)) (v : H) :
    (W.trans mulCircleHaarEquivBilateralShift.symm) (U v) =
      mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ)
        ((W.trans mulCircleHaarEquivBilateralShift.symm) v) := by
  simp only [LinearIsometryEquiv.trans_apply, hW]
  apply mulCircleHaarEquivBilateralShift.injective
  rw [mulCircleHaarEquivBilateralShift.apply_symm_apply,
    mulCircleHaarEquivBilateralShift_mulCircleEquiv,
    mulCircleHaarEquivBilateralShift.apply_symm_apply]

/-- Every unitary operator with simple Lebesgue spectrum has simple unitary spectrum. -/
theorem HasSimpleLebesgueUnitarySpectrum.hasSimpleUnitarySpectrum {U : H ≃ₗᵢ[ℂ] H}
    (hU : HasSimpleLebesgueUnitarySpectrum U) :
    HasSimpleUnitarySpectrum U := by
  rcases hU with ⟨W, hW⟩
  rw [hasSimpleUnitarySpectrum_iff_exists_mulCircleEquiv]
  exact ⟨TauCeti.Probability.uniformSphereMeasure ℂ, inferInstance,
    W.trans mulCircleHaarEquivBilateralShift.symm, simpleLebesgue_intertwines_mulCircle hW⟩

/-- Every unitary operator with simple Lebesgue spectrum has Lebesgue unitary spectrum. -/
theorem HasSimpleLebesgueUnitarySpectrum.hasLebesgueUnitarySpectrum {U : H ≃ₗᵢ[ℂ] H}
    (hU : HasSimpleLebesgueUnitarySpectrum U) :
    HasLebesgueUnitarySpectrum U := by
  rcases hU with ⟨W, hW⟩
  rw [hasLebesgueUnitarySpectrum_iff_of_intertwines
      (W.trans mulCircleHaarEquivBilateralShift.symm)
      (simpleLebesgue_intertwines_mulCircle hW),
    hasLebesgueUnitarySpectrum_iff]
  exact ⟨fun ψ ↦ by
      rw [unitaryEquivSpectralPVM_mulCircleEquiv_diag]
      exact withDensity_absolutelyContinuous _ _,
    Lp.const 2 (TauCeti.Probability.uniformSphereMeasure ℂ) (1 : ℂ), by
      rw [unitaryEquivSpectralPVM_mulCircleEquiv_diag_const_one]⟩

/-- Every unitary operator with simple Lebesgue spectrum has continuous unitary spectrum. -/
theorem HasSimpleLebesgueUnitarySpectrum.hasContinuousUnitarySpectrum {U : H ≃ₗᵢ[ℂ] H}
    (hU : HasSimpleLebesgueUnitarySpectrum U) :
    HasContinuousUnitarySpectrum U :=
  hU.hasLebesgueUnitarySpectrum.hasContinuousUnitarySpectrum

end ExplicitModels

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: the bilateral shift on `ℓ²(ℤ, ℂ)` has simple Lebesgue unitary
spectrum. -/
@[simp] theorem hasSimpleLebesgueUnitarySpectrum_bilateralShift :
    HasSimpleLebesgueUnitarySpectrum JacobiOperator.bilateralShift :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ ↦ rfl⟩

/-- Non-vacuity witness: multiplication by `exp(2πi x)` on `L²([0, 1])` has simple Lebesgue
unitary spectrum. -/
@[simp] theorem hasSimpleLebesgueUnitarySpectrum_mulExpUnitIntervalEquiv :
    HasSimpleLebesgueUnitarySpectrum mulExpUnitIntervalEquiv :=
  ⟨unitIntervalEquivBilateralShift, unitIntervalEquivBilateralShift_mulExpUnitIntervalEquiv⟩

/-- Sharpness witness: the identity unitary operator on `ℂ` does not have Lebesgue unitary
spectrum. -/
theorem not_hasLebesgueUnitarySpectrum_refl_complex :
    ¬ HasLebesgueUnitarySpectrum (LinearIsometryEquiv.refl ℂ ℂ) :=
  fun h ↦ not_hasContinuousUnitarySpectrum_refl_complex h.hasContinuousUnitarySpectrum

end Witnesses

end MeasureTheory

end
