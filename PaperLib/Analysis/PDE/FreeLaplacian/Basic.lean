/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
public import TauCeti.Analysis.Fourier.L2Multiplier

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# The Free Self-Adjoint Laplacian on `L²`

Develops the free self-adjoint Laplacian `MeasureTheory.freeLaplacian E` on `Lp ℂ 2 volume` over a
finite-dimensional real inner product space `E`, defined by unitary conjugation of the real Fourier
multiplication operator `ξ ↦ -(2π)² ‖ξ‖²` by the inverse `L²`-Fourier transform
`(MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm`.

## Main declarations

* `MeasureTheory.freeLaplacian`, `MeasureTheory.freeLaplacian_def`,
  `MeasureTheory.mem_freeLaplacian_domain_iff`, `MeasureTheory.fourier_freeLaplacian_apply`,
  `MeasureTheory.coeFn_fourier_freeLaplacian_apply`: definition and Fourier-side action.
* `MeasureTheory.isSelfAdjoint_freeLaplacian`, `MeasureTheory.dense_freeLaplacian_domain`,
  `MeasureTheory.re_inner_freeLaplacian_nonpos`,
  `MeasureTheory.hasLowerBound_neg_freeLaplacian_zero`,
  `MeasureTheory.isNonnegative_neg_freeLaplacian`, `MeasureTheory.isSelfAdjoint_neg_freeLaplacian`:
  self-adjointness and nonpositivity.
* `MeasureTheory.mem_freeLaplacian_domain_iff_memSobolev`,
  `MeasureTheory.toTemperedDistribution_freeLaplacian_apply`,
  `MeasureTheory.schwartz_mem_freeLaplacian_domain`, `MeasureTheory.freeLaplacian_toLp_schwartz`:
  identification of `(freeLaplacian E).domain` with `H²(E)` and agreement with `Δ`.
* `MeasureTheory.spectrum_freeLaplacian_eq_of_finrank_pos`,
  `MeasureTheory.spectrum_freeLaplacian_eq_singleton_zero_of_finrank_zero`,
  `MeasureTheory.discreteSpectrum_freeLaplacian_eq_empty`,
  `MeasureTheory.nonDiscreteSpectrum_freeLaplacian_eq`,
  `MeasureTheory.pointSpectrum_freeLaplacian_eq_empty`,
  `MeasureTheory.isPurelyAbsolutelyContinuousOn_freeLaplacian_pvm`: spectrum `(-∞, 0]`, empty
  discrete and point spectra, and pure absolute continuity of the spectral PVM for `0 < dim E`.
* `MeasureTheory.mem_resolventSet_freeLaplacian_iff_of_finrank_pos`,
  `MeasureTheory.mem_resolventSet_freeLaplacian_iff_of_finrank_zero`,
  `MeasureTheory.ofReal_pos_mem_resolventSet_freeLaplacian`,
  `MeasureTheory.memLp_top_freeLaplacianResolventSymbol`,
  `MeasureTheory.resolvent_freeLaplacian_eq_fourierMultiplierCLM`,
  `MeasureTheory.coeFn_fourier_resolvent_freeLaplacian`,
  `MeasureTheory.toTemperedDistribution_resolvent_freeLaplacian_ofReal`: resolvent characterization
  for all `ζ ∉ σ(freeLaplacian E)` and compatibility with `TemperedDistribution.laplacianResolvent`.
* `MeasureTheory.coeFn_fourier_star`, `MeasureTheory.star_mem_freeLaplacian_domain_iff`,
  `MeasureTheory.freeLaplacian_star`, `MeasureTheory.resolvent_freeLaplacian_ofReal_star`,
  `MeasureTheory.star_resolvent_freeLaplacian_of_star_eq`,
  `MeasureTheory.ae_im_eq_zero_resolvent_freeLaplacian_ofReal`: complex-conjugation (`star`)
  symmetry.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology FourierTransform
open scoped ENNReal InnerProductSpace ComplexInnerProductSpace LinearPMap SchwartzMap
  Laplacian Real

namespace MeasureTheory

section FreeLaplacian

open TemperedDistribution

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **free Laplacian** `Δ` on `Lp ℂ 2 (volume : Measure E)`, defined by unitary conjugation of
the maximal real multiplication operator `ξ ↦ -(2π)² ‖ξ‖²` by the inverse `L²` Fourier
transform `(MeasureTheory.Lp.fourierTransformₗᵢ E ℂ).symm`. -/
def freeLaplacian : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)))

/-- Definitional unfolding of `MeasureTheory.freeLaplacian`. -/
theorem freeLaplacian_def :
    freeLaplacian E =
      LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2))) :=
  rfl

variable {E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_laplacianRealSymbol :
    Measurable (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) := by fun_prop

/-- Membership in `(freeLaplacian E).domain` means `(2π)² ‖ξ‖² (𝓕 u)(ξ) ∈ L²(E)`. -/
@[simp, grind =]
theorem mem_freeLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (freeLaplacian E).domain ↔
      MemLp (fun ξ : E ↦
        ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ)
        2 (volume : Measure E) := by
  rw [freeLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, MeasureTheory.mem_mulRealLp_domain_iff]
  rfl

/-- Fourier-side evaluation of `freeLaplacian E` as real multiplication. -/
theorem fourier_freeLaplacian_apply (u : (freeLaplacian E).domain) :
    (𝓕 (freeLaplacian E u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) =
      MeasureTheory.mulRealLp volume (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2))
        ⟨(𝓕 (u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)),
          (MeasureTheory.mem_mulRealLp_domain_iff volume _ _).mpr
            ((mem_freeLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E))).mp u.2)⟩ := by
  have h0 := congrArg (Lp.fourierTransformₗᵢ E ℂ)
    (LinearPMap.unitaryConj_apply (Lp.fourierTransformₗᵢ E ℂ).symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2))) u)
  change (𝓕 (freeLaplacian E u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) = _
  rw [LinearIsometryEquiv.apply_symm_apply] at h0
  refine h0.trans ?_
  congr 1

/-- Almost-everywhere Fourier-side formula `𝓕(Δ u)(ξ) = -(2π)² ‖ξ‖² (𝓕 u)(ξ)`. -/
theorem coeFn_fourier_freeLaplacian_apply (u : (freeLaplacian E).domain) :
    ((𝓕 (freeLaplacian E u : Lp ℂ 2 (volume : Measure E)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦
        ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          ((𝓕 (u : Lp ℂ 2 (volume : Measure E)) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  rw [fourier_freeLaplacian_apply u]
  exact MeasureTheory.coeFn_mulRealLp_apply volume _ _

variable (E) in
/-- **Self-adjointness of the free Laplacian** on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_freeLaplacian : IsSelfAdjoint (freeLaplacian E) := by
  rw [freeLaplacian_def]
  exact LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _ measurable_laplacianRealSymbol.aemeasurable)

variable (E) in
/-- The domain of `freeLaplacian E` is dense in `Lp ℂ 2 (volume : Measure E)`. -/
theorem dense_freeLaplacian_domain :
    Dense ((freeLaplacian E).domain : Set (Lp ℂ 2 (volume : Measure E))) :=
  (isSelfAdjoint_freeLaplacian E).dense_domain

/-- **Nonpositivity of the free Laplacian**: `Re ⟪u, Δ u⟫ ≤ 0` for every `u ∈ D(Δ)`. -/
theorem re_inner_freeLaplacian_nonpos (u : (freeLaplacian E).domain) :
    (⟪(u : Lp ℂ 2 (volume : Measure E)), freeLaplacian E u⟫_ℂ).re ≤ 0 := by
  rw [← Lp.inner_fourier_eq (u : Lp ℂ 2 (volume : Measure E)) (freeLaplacian E u),
    L2.inner_def, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm]
  · refine integral_nonpos_of_ae ?_
    filter_upwards [coeFn_fourier_freeLaplacian_apply u] with ξ hξ
    rw [Complex.reCLM_apply, hξ, RCLike.inner_apply]
    have hmul :
        ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            ((𝓕 (u : Lp ℂ 2 (volume : Measure E)) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ *
            (starRingEnd ℂ) (((𝓕 (u : Lp ℂ 2 (volume : Measure E)) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) =
          ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) *
            ‖((𝓕 (u : Lp ℂ 2 (volume : Measure E)) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.ofReal_re, Pi.zero_apply]
    nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖),
      sq_nonneg ‖((𝓕 (u : Lp ℂ 2 (volume : Measure E)) :
        Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖]
  · exact L2.integrable_inner _ _

variable (E) in
/-- `-freeLaplacian E` has lower bound `0`. -/
theorem hasLowerBound_neg_freeLaplacian_zero : (-freeLaplacian E).HasLowerBound 0 := fun u ↦ by
  rw [zero_mul, LinearPMap.neg_apply, inner_neg_right, RCLike.re_to_complex, Complex.neg_re,
    neg_nonneg]
  exact re_inner_freeLaplacian_nonpos ⟨u.1, u.2⟩

variable (E) in
/-- `-freeLaplacian E` is nonnegative (`(-freeLaplacian E).IsNonnegative`). -/
theorem isNonnegative_neg_freeLaplacian : (-freeLaplacian E).IsNonnegative :=
  hasLowerBound_neg_freeLaplacian_zero E

variable (E) in
/-- `-freeLaplacian E` is self-adjoint on `Lp ℂ 2 (volume : Measure E)`. -/
theorem isSelfAdjoint_neg_freeLaplacian : IsSelfAdjoint (-freeLaplacian E) := by
  have hneg : -freeLaplacian E = (-1 : ℂ) • freeLaplacian E := by
    refine LinearPMap.ext (by simp) fun x hx₁ hx₂ ↦ ?_
    simp
  rw [hneg, LinearPMap.isSelfAdjoint_def, LinearPMap.adjoint_smul _ (by norm_num),
    LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_freeLaplacian E), map_neg, map_one]

/-- **Sobolev characterization of the Laplacian domain**: `u ∈ D(freeLaplacian E)` if and only if
`u` belongs to the Bessel-potential Sobolev space `H²(E) = MemSobolev 2 2 (u : 𝓢'(E, ℂ))`. -/
theorem mem_freeLaplacian_domain_iff_memSobolev (u : Lp ℂ 2 (volume : Measure E)) :
    u ∈ (freeLaplacian E).domain ↔ TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(E, ℂ)) := by
  rw [mem_freeLaplacian_domain_iff, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  let fu : Lp ℂ 2 (volume : Measure E) := 𝓕 u
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)
  let m : E → ℂ := fun ξ ↦ ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hw_tg : w.HasTemperateGrowth := by fun_prop
  have hwu : ∀ ξ : E, w ξ * (fu : E → ℂ) ξ =
      (fu : E → ℂ) ξ - (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * (m ξ * (fu : E → ℂ) ξ) := fun ξ ↦ by
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [w, m, h2, Real.rpow_one, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi) ^ 2 ≠ 0)
    field_simp
    ring
  have hmu : ∀ ξ : E, m ξ * (fu : E → ℂ) ξ =
      (-(2 * Real.pi) ^ 2 : ℂ) * (w ξ * (fu : E → ℂ) ξ - (fu : E → ℂ) ξ) := fun ξ ↦ by
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [w, m, h2, Real.rpow_one, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  constructor
  · intro hm
    have hw_mem : MemLp (fun ξ : E ↦ w ξ * (fu : E → ℂ) ξ) 2 (volume : Measure E) := by
      have hsub := (Lp.memLp fu).sub (hm.const_smul (((2 * Real.pi) ^ 2)⁻¹ : ℂ))
      exact hsub.ae_eq (Eventually.of_forall fun ξ ↦ (hwu ξ).symm)
    refine ⟨hw_mem.toLp _, ?_⟩
    ext φ
    rw [Lp.fourier_toTemperedDistribution_eq u,
      Lp.smulLeftCLM_toTemperedDistribution_apply hw_tg fu φ, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hw_mem.coeFn_toLp] with ξ hξ
    rw [hξ]
    simp only [smul_eq_mul]
  · rintro ⟨f', hf'⟩
    have hloc : LocallyIntegrable (fun ξ : E ↦ w ξ * (fu : E → ℂ) ξ) volume := by
      refine locallyIntegrable_iff.2 fun K hK ↦ ?_
      exact (((Lp.memLp fu).locallyIntegrable (by norm_num)).integrableOn_isCompact
        hK).continuousOn_mul hw_tg.1.continuous.continuousOn hK
    have hae : (f' : E → ℂ) =ᵐ[volume] fun ξ : E ↦ w ξ * (fu : E → ℂ) ξ := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ ?_
      rw [← hf', Lp.fourier_toTemperedDistribution_eq u,
        Lp.smulLeftCLM_toTemperedDistribution_apply hw_tg fu φ]
      simp [smul_eq_mul]
    have hw_mem : MemLp (fun ξ : E ↦ w ξ * (fu : E → ℂ) ξ) 2 (volume : Measure E) :=
      (Lp.memLp f').ae_eq hae
    have hsub := (hw_mem.sub (Lp.memLp fu)).const_smul (-(2 * Real.pi) ^ 2 : ℂ)
    exact hsub.ae_eq (Eventually.of_forall fun ξ ↦ (hmu ξ).symm)

/-- On `(freeLaplacian E).domain`, the `L²` free Laplacian coincides with the distributional
Laplacian `Δ` on `𝓢'(E, ℂ)`. -/
theorem toTemperedDistribution_freeLaplacian_apply (u : (freeLaplacian E).domain) :
    ((freeLaplacian E u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      Δ ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  let m : E → ℂ := fun ξ : E ↦ ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  have hm_tg : m.HasTemperateGrowth := by fun_prop
  have hsmul_eq :
      (TemperedDistribution.smulLeftCLM ℂ m (𝓕 ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)))) =
        ((𝓕 (freeLaplacian E u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) :
          𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_eq (u : Lp ℂ 2 (volume : Measure E)),
      Lp.smulLeftCLM_toTemperedDistribution_apply hm_tg, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourier_freeLaplacian_apply u] with ξ hξ
    rw [hξ]
    simp only [smul_eq_mul]
    rfl
  have hm_eq : m = ((-(2 * Real.pi) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    ext ξ
    simp [m]
  have hΔ :
      Δ ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ m
          ((u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, hm_eq,
      TemperedDistribution.fourierMultiplierCLM_smul (by fun_prop), smul_apply,
      Complex.coe_smul]
  rw [hΔ, TemperedDistribution.fourierMultiplierCLM_apply, hsmul_eq,
    ← Lp.fourier_toTemperedDistribution_eq, FourierTransform.fourierInv_fourier_eq]

/-- Every Schwartz function `φ : 𝓢(E, ℂ)` lies in `(freeLaplacian E).domain`. -/
theorem schwartz_mem_freeLaplacian_domain (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 (volume : Measure E) ∈ (freeLaplacian E).domain := by
  rw [mem_freeLaplacian_domain_iff_memSobolev, Lp.toTemperedDistribution_toLp_eq]
  exact φ.memSobolev

/-- On Schwartz functions, `freeLaplacian E` agrees with the classical Schwartz Laplacian. -/
theorem freeLaplacian_toLp_schwartz (φ : 𝓢(E, ℂ)) :
    freeLaplacian E ⟨φ.toLp 2, schwartz_mem_freeLaplacian_domain φ⟩ = (Δ φ).toLp 2 := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [toTemperedDistribution_freeLaplacian_apply, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq, TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

/-! ### Spectrum, Spectral PVM, Resolvent, and Conjugation Symmetry -/

private lemma map_laplacianRealSymbol_absolutelyContinuous (hdim : 0 < Module.finrank ℝ E) :
    (volume : Measure E).map (fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) ≪ volume := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  let f : E → ℝ := fun ξ ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  let f₁ : ℝ → ℝ := fun r ↦ -((2 * Real.pi) ^ 2 * r ^ 2)
  let g_inv : ℝ → ℝ := fun t ↦ Real.sqrt (-t) / (2 * Real.pi)
  have hf₁ : Measurable f₁ := by fun_prop
  have himg : f₁ '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      simp only [f₁, mem_Iio, Left.neg_neg_iff]
      have hr0 : 0 < r := Set.mem_Ioi.mp hr
      positivity
    · intro ht
      refine ⟨Real.sqrt (-t) / (2 * Real.pi), div_pos (Real.sqrt_pos.mpr (neg_pos.mpr ht))
        (by positivity), ?_⟩
      simp only [f₁, div_pow, Real.sq_sqrt (neg_nonneg.mpr ht.le)]
      have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
      field_simp [hpi]
  have hinv : ∀ r ∈ Set.Ioi (0 : ℝ), g_inv (f₁ r) = r := fun r hr ↦ by
    simp only [g_inv, f₁, neg_neg, Real.sqrt_mul (sq_nonneg (2 * Real.pi)),
      Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hr.le]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  have hdiff : DifferentiableOn ℝ g_inv (f₁ '' Set.Ioi (0 : ℝ)) := by
    rw [himg]
    intro t ht
    have hnt : -t ≠ 0 := ne_of_gt (neg_pos.mpr ht)
    exact (((Real.hasDerivAt_sqrt hnt).differentiableAt.comp t
      differentiableAt_id.neg).div_const _).differentiableWithinAt
  have hac_r : ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).map f₁ ≪ volume :=
    MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse hf₁ hinv hdiff
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply measurable_laplacianRealSymbol hB]
  have hB0_r : (volume : Measure ℝ) {r : ℝ | 0 < r ∧ f₁ r ∈ B} = 0 := by
    have hm := hac_r hB0
    rw [Measure.map_apply hf₁ hB, Measure.restrict_apply (hf₁ hB)] at hm
    simpa only [Set.inter_def, Set.mem_preimage, Set.mem_Ioi, and_comm] using hm
  let R : Set (Set.Ioi (0 : ℝ)) := {r | f₁ r.1 ∈ B}
  have hR_meas : MeasurableSet R := (hf₁.comp measurable_subtype_coe) hB
  have hcomap_r : ((volume : Measure ℝ).comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)) R = 0 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    have himg_sub :
        (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' R = {r : ℝ | 0 < r ∧ f₁ r ∈ B} := by
      ext r
      simp only [R, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_Ioi]
      exact ⟨fun ⟨r', hr', hB', heq⟩ ↦ heq ▸ ⟨hr', hB'⟩,
        fun ⟨hr', hB'⟩ ↦ ⟨r, hr', hB', rfl⟩⟩
    rw [himg_sub, hB0_r]
  have hvol_pow : Measure.volumeIoiPow (Module.finrank ℝ E - 1) R = 0 := by
    rw [Measure.volumeIoiPow, withDensity_apply _ hR_meas,
      Measure.restrict_eq_zero.mpr hcomap_r, lintegral_zero_measure]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
  have hpre_eq :
      (homeomorphUnitSphereProd E) ⁻¹' (Set.univ ×ˢ R) =
        (Subtype.val : ({0}ᶜ : Set E) → E) ⁻¹' (f ⁻¹' B) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, R, Set.mem_ofPred_eq,
      homeomorphUnitSphereProd_apply_snd_coe, f, f₁]
  have hdiff0 : (volume : Measure E) (f ⁻¹' B \ {0}) = 0 := by
    have himg_e :
        (Subtype.val : ({0}ᶜ : Set E) → E) ''
            ((Subtype.val : ({0}ᶜ : Set E) → E) ⁻¹' (f ⁻¹' B)) =
          f ⁻¹' B \ {0} := by
      ext ξ
      simp [Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
    rw [← himg_e,
      ← (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comap_apply,
      ← hpre_eq, hmp.measure_preimage (MeasurableSet.univ.prod hR_meas).nullMeasurableSet,
      Measure.prod_prod, hvol_pow, mul_zero]
  have hnull0 : (volume : Measure E) {0} = 0 := measure_singleton 0
  exact measure_mono_null (fun ξ hξ ↦ by
    by_cases h0 : ξ = 0
    · exact Or.inr h0
    · exact Or.inl ⟨hξ, h0⟩) (measure_union_null hdiff0 hnull0)

variable (E) in
/-- **Spectrum of the free Laplacian** for `0 < dim E`: `σ(freeLaplacian E) = (-∞, 0] ⊆ ℂ`. -/
theorem spectrum_freeLaplacian_eq_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) :
    (freeLaplacian E).spectrum = Complex.ofReal '' Set.Iic (0 : ℝ) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hdim
  let f : E → ℝ := fun ξ ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have himg : f '' Set.univ = Set.Iic (0 : ℝ) := by
    ext r
    constructor
    · rintro ⟨ξ, -, rfl⟩
      simp only [f, mem_Iic, Left.neg_nonpos_iff]
      positivity
    · intro hr
      rcases eq_or_lt_of_le (mem_Iic.mp hr) with rfl | hr_neg
      · exact ⟨0, trivial, by simp [f]⟩
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let c : ℝ := Real.sqrt (-r) / (2 * Real.pi * ‖v‖)
        refine ⟨c • v, trivial, ?_⟩
        simp only [f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, c, div_pow,
          Real.sq_sqrt (neg_nonneg.mpr hr_neg.le)]
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hv_pos.ne']
  rw [freeLaplacian_def, LinearPMap.spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume f
      measurable_laplacianRealSymbol.aemeasurable,
    MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ
      (by simp) (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne') hf_cont.continuousOn,
    himg, closure_Iic]

variable (E) in
/-- **Spectrum of the free Laplacian in dimension zero**: when `dim E = 0`,
`σ(freeLaplacian E) = {0}`. -/
theorem spectrum_freeLaplacian_eq_singleton_zero_of_finrank_zero
    (hdim : Module.finrank ℝ E = 0) :
    (freeLaplacian E).spectrum = {0} := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  let f : E → ℝ := fun ξ ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  have hf_cont : Continuous f := by fun_prop
  have himg : f '' Set.univ = {(0 : ℝ)} := by
    ext r
    constructor
    · rintro ⟨ξ, -, rfl⟩
      simp [f, Subsingleton.elim ξ 0]
    · intro hr
      rw [mem_singleton_iff.mp hr]
      exact ⟨0, trivial, by simp [f]⟩
  rw [freeLaplacian_def, LinearPMap.spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume f
      measurable_laplacianRealSymbol.aemeasurable,
    MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ
      (by simp) (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne') hf_cont.continuousOn,
    himg, closure_singleton]
  ext z
  simp

variable (E) in
/-- When `0 < dim E`, the free Laplacian has empty discrete spectrum. -/
theorem discreteSpectrum_freeLaplacian_eq_empty (hdim : 0 < Module.finrank ℝ E) :
    (freeLaplacian E).discreteSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z hz
  rw [LinearPMap.mem_discreteSpectrum_iff] at hz
  obtain ⟨hz_spec, ⟨r, hr, hball⟩, -, -⟩ := hz
  rw [spectrum_freeLaplacian_eq_of_finrank_pos E hdim] at hz_spec hball
  obtain ⟨x, hx, rfl⟩ := hz_spec
  let y : ℝ := x - r / 2
  have hy_le : y ≤ 0 := by dsimp [y]; linarith [mem_Iic.mp hx]
  have hy_mem : (y : ℂ) ∈ Complex.ofReal '' Set.Iic (0 : ℝ) := ⟨y, mem_Iic.mpr hy_le, rfl⟩
  have hy_ball : (y : ℂ) ∈ Metric.ball (x : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    linarith
  have hxy : (y : ℂ) = (x : ℂ) := Set.mem_singleton_iff.mp (hball ▸ ⟨hy_ball, hy_mem⟩)
  have hy_eq : x - r / 2 = x := Complex.ofReal_injective hxy
  linarith

variable (E) in
/-- **Essential (non-discrete) spectrum of the free Laplacian** for `0 < dim E`:
`σ_ess(freeLaplacian E) = (-∞, 0] ⊆ ℂ`. -/
theorem nonDiscreteSpectrum_freeLaplacian_eq (hdim : 0 < Module.finrank ℝ E) :
    (freeLaplacian E).nonDiscreteSpectrum = Complex.ofReal '' Set.Iic (0 : ℝ) := by
  rw [LinearPMap.nonDiscreteSpectrum_def, spectrum_freeLaplacian_eq_of_finrank_pos E hdim,
    discreteSpectrum_freeLaplacian_eq_empty E hdim, Set.sdiff_empty]

variable (E) in
/-- **Absence of eigenvalues** for the free Laplacian when `0 < dim E`. -/
theorem pointSpectrum_freeLaplacian_eq_empty (hdim : 0 < Module.finrank ℝ E) :
    (freeLaplacian E).pointSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hspec : z ∈ (freeLaplacian E).spectrum :=
    LinearPMap.pointSpectrum_subset_spectrum _ hz
  have him : z.im = 0 := (isSelfAdjoint_freeLaplacian E).spectrum_subset_im_eq_zero hspec
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [freeLaplacian_def, LinearPMap.pointSpectrum_unitaryConj] at hz
  obtain ⟨g, hg0, hMg⟩ := (LinearPMap.mem_pointSpectrum_iff).mp hz
  have hnull : (volume : Measure E) ((fun ξ : E ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) ⁻¹'
      {z.re}) = 0 := by
    rw [← Measure.map_apply measurable_laplacianRealSymbol (measurableSet_singleton z.re)]
    exact map_laplacianRealSymbol_absolutelyContinuous hdim Real.volume_singleton
  exact hg0 (MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero volume _ hnull g
    (hz_eq ▸ hMg))

variable (E) in
/-- **Pure absolute continuity of the free Laplacian**: for `0 < dim E`, the real spectral PVM
of `freeLaplacian E` is purely absolutely continuous on `Set.univ`. -/
theorem isPurelyAbsolutelyContinuousOn_freeLaplacian_pvm (hdim : 0 < Module.finrank ℝ E) :
    ((freeLaplacian E).realSpectralPVM
      (isSelfAdjoint_freeLaplacian E)).IsPurelyAbsolutelyContinuousOn Set.univ := by
  let f : E → ℝ := fun ξ ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  let M := MeasureTheory.mulRealLp volume f
  have hM_sa : IsSelfAdjoint M :=
    MeasureTheory.isSelfAdjoint_mulRealLp volume f measurable_laplacianRealSymbol.aemeasurable
  have hpvm :
      M.realSpectralPVM hM_sa =
        MeasureTheory.mulRealLpPVM volume f measurable_laplacianRealSymbol := by
    symm
    refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM_sa
      (Q := MeasureTheory.mulRealLpPVM volume f measurable_laplacianRealSymbol)
      (hz := (by simp : (-Complex.I).im ≠ 0)) ?_
    exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM volume f
      measurable_laplacianRealSymbol (z := -Complex.I) (by simp)).symm
  have hunit :
      (freeLaplacian E).realSpectralPVM (isSelfAdjoint_freeLaplacian E) =
        (MeasureTheory.mulRealLpPVM volume f measurable_laplacianRealSymbol).unitaryConj
          (Lp.fourierTransformₗᵢ E ℂ).symm := by
    change (LinearPMap.unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm M).realSpectralPVM _ = _
    rw [LinearPMap.realSpectralPVM_unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm hM_sa, hpvm]
  rw [hunit, TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM volume f
    measurable_laplacianRealSymbol (map_laplacianRealSymbol_absolutelyContinuous hdim) Set.univ

variable (E) in
/-- Resolvent-set characterization for `freeLaplacian E` when `0 < dim E`:
`ζ ∈ ρ(freeLaplacian E)` if and only if `ζ ∉ (-∞, 0]`. -/
theorem mem_resolventSet_freeLaplacian_iff_of_finrank_pos (hdim : 0 < Module.finrank ℝ E)
    (ζ : ℂ) :
    ζ ∈ (freeLaplacian E).resolventSet ↔ ζ ∉ Complex.ofReal '' Set.Iic (0 : ℝ) := by
  have h := LinearPMap.mem_spectrum_iff (freeLaplacian E) ζ
  rw [spectrum_freeLaplacian_eq_of_finrank_pos E hdim] at h
  tauto

variable (E) in
/-- Resolvent-set characterization for `freeLaplacian E` when `dim E = 0`:
`ζ ∈ ρ(freeLaplacian E)` if and only if `ζ ≠ 0`. -/
theorem mem_resolventSet_freeLaplacian_iff_of_finrank_zero (hdim : Module.finrank ℝ E = 0)
    (ζ : ℂ) :
    ζ ∈ (freeLaplacian E).resolventSet ↔ ζ ≠ 0 := by
  have h := LinearPMap.mem_spectrum_iff (freeLaplacian E) ζ
  rw [spectrum_freeLaplacian_eq_singleton_zero_of_finrank_zero E hdim,
    Set.mem_singleton_iff] at h
  tauto

variable (E) in
/-- Every strictly positive real parameter `c > 0` lies in `(freeLaplacian E).resolventSet`. -/
theorem ofReal_pos_mem_resolventSet_freeLaplacian {c : ℝ} (hc : 0 < c) :
    (c : ℂ) ∈ (freeLaplacian E).resolventSet := by
  by_cases hdim : 0 < Module.finrank ℝ E
  · rw [mem_resolventSet_freeLaplacian_iff_of_finrank_pos E hdim]
    rintro ⟨r, hr, hcr⟩
    linarith [Complex.ofReal_injective hcr, Set.mem_Iic.mp hr]
  · have h0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
    rw [mem_resolventSet_freeLaplacian_iff_of_finrank_zero E h0]
    exact Complex.ofReal_ne_zero.mpr hc.ne'

private lemma exists_lower_bound_resolvent_denom {ζ : ℂ}
    (hζ : ζ ∉ (freeLaplacian E).spectrum) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : E, δ ≤ ‖(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ‖ := by
  by_cases hdim : 0 < Module.finrank ℝ E
  · rw [spectrum_freeLaplacian_eq_of_finrank_pos E hdim] at hζ
    by_cases him : ζ.im = 0
    · have hpos : 0 < ζ.re := by
        by_contra hle
        exact hζ ⟨ζ.re, Set.mem_Iic.mpr (not_lt.mp hle), Complex.ext rfl him.symm⟩
      refine ⟨ζ.re, hpos, fun ξ ↦ ?_⟩
      have hre : ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ).re =
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + ζ.re := by
        rw [Complex.add_re, Complex.ofReal_re]
      calc ζ.re ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + ζ.re := le_add_of_nonneg_left (by positivity)
        _ ≤ |((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ).re| := hre ▸ le_abs_self _
        _ ≤ ‖(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ‖ := Complex.abs_re_le_norm _
    · refine ⟨|ζ.im|, abs_pos.mpr him, fun ξ ↦ ?_⟩
      have him_eq : ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ).im = ζ.im := by
        rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact him_eq ▸ Complex.abs_im_le_norm _
  · have h0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hdim
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    rw [spectrum_freeLaplacian_eq_singleton_zero_of_finrank_zero E h0,
      Set.mem_singleton_iff] at hζ
    refine ⟨‖ζ‖, norm_pos_iff.mpr hζ, fun ξ ↦ ?_⟩
    simp [Subsingleton.elim ξ 0]

variable (E) in
/-- For every `ζ ∉ σ(freeLaplacian E)`, the resolvent symbol
`m_ζ(ξ) = ((2π)² ‖ξ‖² + ζ)⁻¹` belongs to `L^∞(E)`. -/
theorem memLp_top_freeLaplacianResolventSymbol {ζ : ℂ}
    (hζ : ζ ∉ (freeLaplacian E).spectrum) :
    MemLp (fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ)⁻¹) ∞
      (volume : Measure E) := by
  obtain ⟨δ, hδ, hbound⟩ := exists_lower_bound_resolvent_denom (E := E) hζ
  have hcont : Continuous fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_
    exact norm_pos_iff.mp (hδ.trans_le (hbound ξ))
  refine memLp_top_of_bound hcont.aestronglyMeasurable δ⁻¹ (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_inv]
  exact inv_anti₀ hδ (hbound ξ)

/-- **Resolvent characterization of the free Laplacian**: for every `ζ ∉ σ(freeLaplacian E)`,
`(freeLaplacian E).resolvent ζ` equals the `L²` Fourier multiplier with symbol
`m_ζ(ξ) = ((2π)² ‖ξ‖² + ζ)⁻¹`. -/
theorem resolvent_freeLaplacian_eq_fourierMultiplierCLM {ζ : ℂ}
    (hζ : ζ ∉ (freeLaplacian E).spectrum) :
    (freeLaplacian E).resolvent ζ =
      Lp.fourierMultiplierCLM ℂ
        ((memLp_top_freeLaplacianResolventSymbol E hζ).toLp
          (fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ)⁻¹)) := by
  let f : E → ℝ := fun ξ ↦ -((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)
  let M := MeasureTheory.mulRealLp volume f
  let mζ := (memLp_top_freeLaplacianResolventSymbol E hζ).toLp
    (fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ)⁻¹)
  have hζ_res : ζ ∈ (freeLaplacian E).resolventSet :=
    not_not.mp ((LinearPMap.mem_spectrum_iff (freeLaplacian E) ζ).not.mp hζ)
  have hζ_M : ζ ∈ M.resolventSet := by
    rwa [freeLaplacian_def, LinearPMap.mem_resolventSet_unitaryConj_iff] at hζ_res
  ext1 g
  change (freeLaplacian E).resolvent ζ g = Lp.fourierMultiplierCLM ℂ mζ g
  have hres_eq :
      (freeLaplacian E).resolvent ζ g =
        (Lp.fourierTransformₗᵢ E ℂ).symm (M.resolvent ζ (Lp.fourierTransformₗᵢ E ℂ g)) := by
    rw [freeLaplacian_def, LinearPMap.resolvent_unitaryConj (Lp.fourierTransformₗᵢ E ℂ).symm hζ_M]
    rfl
  rw [hres_eq, Lp.fourierMultiplierCLM_apply]
  congr 1
  refine Lp.ext ?_
  filter_upwards [MeasureTheory.resolvent_mulRealLp_apply_ae volume f
      measurable_laplacianRealSymbol.aemeasurable hζ_M (Lp.fourierTransformₗᵢ E ℂ g),
    Lp.coeFn_lpSMul (r := 2) mζ (𝓕 g),
    (memLp_top_freeLaplacianResolventSymbol E hζ).coeFn_toLp] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply', smul_eq_mul, h3]
  have heq : ζ - (f ξ : ℂ) = (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ := by
    simp only [f, Complex.ofReal_neg, sub_neg_eq_add]
    ring
  rw [heq]
  rfl

/-- Almost-everywhere Fourier-side formula for the resolvent of `freeLaplacian E`. -/
theorem coeFn_fourier_resolvent_freeLaplacian {ζ : ℂ} (hζ : ζ ∉ (freeLaplacian E).spectrum)
    (g : Lp ℂ 2 (volume : Measure E)) :
    ((𝓕 ((freeLaplacian E).resolvent ζ g) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦
        ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ζ)⁻¹ *
          ((𝓕 g : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ := by
  rw [resolvent_freeLaplacian_eq_fourierMultiplierCLM hζ, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((memLp_top_freeLaplacianResolventSymbol E hζ).toLp _) (𝓕 g),
    (memLp_top_freeLaplacianResolventSymbol E hζ).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, h2]

/-- **Compatibility with the distributional Laplacian resolvent**: for every real `c > 0` and
`f ∈ L²(E)`, the resolvent `(freeLaplacian E).resolvent c f` equals
`TemperedDistribution.laplacianResolvent ℂ c f` as a tempered distribution. -/
theorem toTemperedDistribution_resolvent_freeLaplacian_ofReal {c : ℝ} (hc : 0 < c)
    (f : Lp ℂ 2 (volume : Measure E)) :
    (((freeLaplacian E).resolvent (c : ℂ) f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      TemperedDistribution.laplacianResolvent ℂ c (f : 𝓢'(E, ℂ)) := by
  have hc_res : (c : ℂ) ∈ (freeLaplacian E).resolventSet :=
    ofReal_pos_mem_resolventSet_freeLaplacian E hc
  have hc_nspec : (c : ℂ) ∉ (freeLaplacian E).spectrum := by
    rwa [LinearPMap.mem_spectrum_iff, not_not]
  let g : E → ℂ := fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 + c)⁻¹ : ℝ) : ℂ)
  have hg_tg : g.HasTemperateGrowth := by
    have h := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := E) (a := (2 * Real.pi) ^ 2)
      (by positivity) hc
    fun_prop
  have hg_top : MemLp g ∞ (volume : Measure E) := by
    have heq : g = fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (c : ℂ))⁻¹ := by
      ext ξ
      simp [g]
    rw [heq]
    exact memLp_top_freeLaplacianResolventSymbol E hc_nspec
  have hsym_eq :
      hg_top.toLp g =
        (memLp_top_freeLaplacianResolventSymbol E hc_nspec).toLp
          (fun ξ : E ↦ ((((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (c : ℂ))⁻¹) := by
    refine Lp.ext ?_
    filter_upwards [hg_top.coeFn_toLp,
      (memLp_top_freeLaplacianResolventSymbol E hc_nspec).coeFn_toLp] with ξ h1 h2
    rw [h1, h2]
    simp [g]
  rw [resolvent_freeLaplacian_eq_fourierMultiplierCLM hc_nspec, ← hsym_eq,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq f hg_tg hg_top,
    TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM]

private lemma fourier_star_eq (f : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (star f) : Lp ℂ 2 (volume : Measure E)) =
      star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) (𝓕 f)) := by
  let compNeg : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : E → E)
      (Measure.measurePreserving_neg (volume : Measure E))).toContinuousLinearMap.restrictScalars ℝ
  let starL : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        change star ((r : ℂ) • x) = (r : ℂ) • star x
        rw [star_smul, RCLike.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  let F : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((Lp.fourierTransformₗᵢ E ℂ :
      Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] _).toContinuousLinearEquiv :
      Lp ℂ 2 (volume : Measure E) →L[ℂ] _).restrictScalars ℝ
  let L₁ : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    F ∘L starL
  let L₂ : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    starL ∘L compNeg ∘L F
  have heq : L₁ = L₂ := ContinuousLinearMap.ext fun g ↦ congrFun
    ((SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).equalizer L₁.continuous L₂.continuous (funext fun φ ↦ ?_)) g
  · exact DFunLike.congr_fun heq f
  · dsimp only [Function.comp_apply, L₁, L₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, starL, compNeg,
      LinearMap.coe_mk, AddHom.coe_mk]
    let ψ : 𝓢(E, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
    have hstar_φ : star (φ.toLp 2 (volume : Measure E)) = ψ.toLp 2 (volume : Measure E) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_star (φ.toLp 2 (volume : Measure E)),
        φ.coeFn_toLp 2 volume, ψ.coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, Pi.star_apply, h2, h3]
      rfl
    have hcomp_eq :
        Lp.compMeasurePreserving (Neg.neg : E → E) (Measure.measurePreserving_neg volume)
            (Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 (volume : Measure E))) =
          ((𝓕 φ : 𝓢(E, ℂ)).compCLMOfContinuousLinearEquiv ℂ
            (LinearIsometryEquiv.neg ℝ (E := E))).toLp 2 (volume : Measure E) := by
      refine Lp.ext ?_
      have hfu_ae :
          ((Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 (volume : Measure E)) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(E, ℂ)) := by
        change ((𝓕 (φ.toLp 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) :
            E → ℂ) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(E, ℂ))
        rw [SchwartzMap.toLp_fourier_eq]
        exact (𝓕 φ).coeFn_toLp 2 volume
      have h1 := Lp.coeFn_compMeasurePreserving
        (Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 (volume : Measure E)))
        (Measure.measurePreserving_neg (volume : Measure E))
      have h2 :=
        (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
          hfu_ae
      have h3 := ((𝓕 φ : 𝓢(E, ℂ)).compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv).coeFn_toLp 2 volume
      filter_upwards [h1, h2, h3] with ξ ha hb hc
      rw [ha, hb, hc]
      rfl
    change 𝓕 (star (φ.toLp 2 (volume : Measure E))) =
      star (Lp.compMeasurePreserving (Neg.neg : E → E) (Measure.measurePreserving_neg volume)
        (Lp.fourierTransformₗᵢ E ℂ (φ.toLp 2 (volume : Measure E))))
    rw [hstar_φ, SchwartzMap.toLp_fourier_eq, hcomp_eq]
    refine Lp.ext ?_
    filter_upwards [(𝓕 ψ).coeFn_toLp 2 volume,
      Lp.coeFn_star (((𝓕 φ : 𝓢(E, ℂ)).compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E))).toLp 2 (volume : Measure E)),
      ((𝓕 φ : 𝓢(E, ℂ)).compCLMOfContinuousLinearEquiv ℂ
        (LinearIsometryEquiv.neg ℝ (E := E))).coeFn_toLp 2 volume] with ξ h1 h2 h3
    rw [h1, h2, Pi.star_apply, h3]
    change 𝓕 (ψ : E → ℂ) ξ = star (𝓕 (φ : E → ℂ) (-ξ))
    have hrhs : star (𝓕 (φ : E → ℂ) (-ξ)) =
        Complex.conjCLE.toContinuousLinearMap
          (∫ x : E, (𝐞 (-inner ℝ x (-ξ)) : ℂ) * φ x) := by
      rw [Real.fourier_eq]
      rfl
    rw [Real.fourier_eq, hrhs, ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm]
    · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Circle.smul_def, smul_eq_mul]
      have hconj_e' :
          (starRingEnd ℂ) (𝐞 (-inner ℝ x (-ξ)) : ℂ) = (𝐞 (-inner ℝ x ξ) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, neg_neg]
        push_cast
        ring
      rw [hconj_e']
      rfl
    · refine φ.integrable.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
          φ.continuous.aestronglyMeasurable
      · simp

/-- Almost-everywhere Fourier-transform formula under pointwise complex conjugation:
`(𝓕 (star f))(ξ) = star ((𝓕 f)(-ξ))`. -/
theorem coeFn_fourier_star (f : Lp ℂ 2 (volume : Measure E)) :
    ((𝓕 (star f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ star ((𝓕 f : Lp ℂ 2 (volume : Measure E)) (-ξ)) := by
  rw [fourier_star_eq]
  have h1 := Lp.coeFn_star
    (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) (𝓕 f))
  have h2 :=
    Lp.coeFn_compMeasurePreserving (𝓕 f) (Measure.measurePreserving_neg (volume : Measure E))
  filter_upwards [h1, h2] with ξ ha hb
  rw [ha, Pi.star_apply, hb, Function.comp_apply]

/-- Complex conjugation preserves `(freeLaplacian E).domain`. -/
theorem star_mem_freeLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E)) :
    star u ∈ (freeLaplacian E).domain ↔ u ∈ (freeLaplacian E).domain := by
  have hstep : ∀ v : Lp ℂ 2 (volume : Measure E),
      v ∈ (freeLaplacian E).domain → star v ∈ (freeLaplacian E).domain := fun v hv ↦ by
    rw [mem_freeLaplacian_domain_iff] at hv ⊢
    have hcomp :
        MemLp ((fun ξ : E ↦
          ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) ∘ Neg.neg)
          2 (volume : Measure E) :=
      hv.comp_measurePreserving (Measure.measurePreserving_neg volume)
    have hstar :
        MemLp (star ((fun ξ : E ↦
          ((-((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) ∘ Neg.neg))
          2 (volume : Measure E) := hcomp.star
    refine hstar.ae_eq ?_
    filter_upwards [coeFn_fourier_star v] with ξ hξ
    simp only [Pi.star_apply, Function.comp_apply, map_mul, Complex.conj_ofReal, norm_neg,
      hξ, RCLike.star_def]
  exact ⟨fun h ↦ by simpa only [star_star] using hstep (star u) h, hstep u⟩

/-- **Complex-conjugation symmetry of the free Laplacian**: `freeLaplacian E` commutes with
pointwise complex conjugation `star`. -/
theorem freeLaplacian_star (u : (freeLaplacian E).domain) :
    freeLaplacian E ⟨star (u : Lp ℂ 2 (volume : Measure E)),
      (star_mem_freeLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E))).mpr u.2⟩ =
      star (freeLaplacian E u) := by
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  refine Lp.ext ?_
  have h1 := coeFn_fourier_freeLaplacian_apply ⟨star (u : Lp ℂ 2 (volume : Measure E)),
    (star_mem_freeLaplacian_domain_iff (u : Lp ℂ 2 (volume : Measure E))).mpr u.2⟩
  have h2 := coeFn_fourier_star (u : Lp ℂ 2 (volume : Measure E))
  have h3 := coeFn_fourier_star (freeLaplacian E u)
  have h4 := ((Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourier_freeLaplacian_apply u))
  filter_upwards [h1, h2, h3, h4] with ξ ha hb hc hd
  change ((𝓕 (freeLaplacian E _) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ =
    ((𝓕 (star (freeLaplacian E u)) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ
  rw [ha, hb, hc, Function.comp_apply] at *
  rw [hd]
  simp [Complex.conj_ofReal, norm_neg]

/-- **Complex-conjugation symmetry of real resolvents**: for every real `r` with
`(r : ℂ) ∈ (freeLaplacian E).resolventSet`, the resolvent commutes with `star`. -/
theorem resolvent_freeLaplacian_ofReal_star {r : ℝ}
    (hr : (r : ℂ) ∈ (freeLaplacian E).resolventSet) (f : Lp ℂ 2 (volume : Measure E)) :
    (freeLaplacian E).resolvent (r : ℂ) (star f) =
      star ((freeLaplacian E).resolvent (r : ℂ) f) := by
  let w : Lp ℂ 2 (volume : Measure E) := (freeLaplacian E).resolvent (r : ℂ) f
  have hw_dom : w ∈ (freeLaplacian E).domain := LinearPMap.resolvent_mem_domain hr f
  have hsw_dom : star w ∈ (freeLaplacian E).domain :=
    (star_mem_freeLaplacian_domain_iff w).mpr hw_dom
  have hid : (r : ℂ) • w - freeLaplacian E ⟨w, hw_dom⟩ = f :=
    LinearPMap.smul_sub_apply_resolvent hr f
  have hsid : (r : ℂ) • star w - freeLaplacian E ⟨star w, hsw_dom⟩ = star f := by
    rw [freeLaplacian_star ⟨w, hw_dom⟩, ← hid, star_sub, star_smul, RCLike.star_def,
      Complex.conj_ofReal]
  have hres := LinearPMap.resolvent_smul_sub_apply hr ⟨star w, hsw_dom⟩
  rwa [hsid] at hres

/-- If `f ∈ L²(E)` is real-valued (`star f = f`), then its real resolvent is also real-valued. -/
theorem star_resolvent_freeLaplacian_of_star_eq {r : ℝ}
    (hr : (r : ℂ) ∈ (freeLaplacian E).resolventSet) {f : Lp ℂ 2 (volume : Measure E)}
    (hf : star f = f) :
    star ((freeLaplacian E).resolvent (r : ℂ) f) = (freeLaplacian E).resolvent (r : ℂ) f := by
  rw [← resolvent_freeLaplacian_ofReal_star hr f, hf]

/-- For `c > 0`, if `f ∈ L²(E)` is almost everywhere real-valued (`(f x).im = 0`), then so is
`(freeLaplacian E).resolvent c f`. -/
theorem ae_im_eq_zero_resolvent_freeLaplacian_ofReal {c : ℝ} (hc : 0 < c)
    {f : Lp ℂ 2 (volume : Measure E)} (hf : ∀ᵐ x ∂volume, ((f : E → ℂ) x).im = 0) :
    ∀ᵐ x ∂volume, (((freeLaplacian E).resolvent (c : ℂ) f : E → ℂ) x).im = 0 := by
  have hstar_f : star f = f := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star f, hf] with x h1 h2
    rw [h1, Pi.star_apply, RCLike.star_def, Complex.conj_eq_iff_im.mpr h2]
  have hstar_res := star_resolvent_freeLaplacian_of_star_eq
    (ofReal_pos_mem_resolventSet_freeLaplacian E hc) hstar_f
  filter_upwards [Lp.coeFn_star ((freeLaplacian E).resolvent (c : ℂ) f),
    Lp.ext_iff.mp hstar_res] with x h1 h2
  have heq : (starRingEnd ℂ) (((freeLaplacian E).resolvent (c : ℂ) f : E → ℂ) x) =
      ((freeLaplacian E).resolvent (c : ℂ) f : E → ℂ) x := by
    simpa only [h1, Pi.star_apply, RCLike.star_def] using h2
  exact Complex.conj_eq_iff_im.mp heq

end FreeLaplacian

end MeasureTheory

