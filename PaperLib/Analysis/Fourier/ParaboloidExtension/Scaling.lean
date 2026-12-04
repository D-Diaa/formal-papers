/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Oscillatory Paraboloid Fourier Extension Operator and Parabolic Rescaling

On a finite-dimensional Borel real inner product space `E` of dimension `n = finrank ℝ E`,
the oscillatory Fourier extension operator associated to the paraboloid in Euclidean spacetime
`WithLp 2 (ℝ × E)` (of ambient dimension `d = n + 1`) is given by

`paraboloidExt g (τ, x) = ∫ ξ : E, 𝐞 (2 π ‖ξ‖² τ + ⟪ξ, x⟫) • g ξ`

where `𝐞 t = exp(2 π i t)` is Mathlib's real Fourier character `Real.fourierChar`. The factor
`2 π` in the quadratic frequency term `2 π ‖ξ‖² τ` aligns the time-zero slice `(0, x)` with
Mathlib's inverse Fourier transform `𝓕⁻ g x` and matches the free Schrödinger evolution
`i ∂_t u - Δ_x u = 0`.

This module develops the core analytic and scaling infrastructure for `paraboloidExt`:
* basic algebraic linearity, continuity, and the `L¹ → L^∞` contraction bound;
* standard spatial dilation `spatialDilate t g x = g (t • x)` and parabolic spacetime dilation
  `parabolicDilate t F (τ, x) = F (t² τ, t • x)`, together with the bundled continuous linear
  automorphism `parabolicDilateCLE`, its determinant `t² * tⁿ`, and exact `eLpNorm` scaling laws
  with exponents `-n / p` and `-(n + 2) / q`;
* the exact parabolic intertwining law
  `parabolicDilate t (paraboloidExt g) = |t|⁻ⁿ • paraboloidExt (spatialDilate t⁻¹ g)`
  and its `eLpNorm` consequences.

## Main declarations

* `MeasureTheory.paraboloidPhase`: the phase function `(ξ, (τ, x)) ↦ 2 π ‖ξ‖² τ + ⟪ξ, x⟫`.
* `MeasureTheory.paraboloidExt`, `MeasureTheory.paraboloidExtOn`: the paraboloid Fourier extension
  operator and its restriction to a frequency subset `U ⊆ E`.
* `MeasureTheory.paraboloidExt_zero_fst`: time-zero slice `paraboloidExt g (0, x) = 𝓕⁻ g x`.
* `MeasureTheory.continuous_paraboloidExt`, `MeasureTheory.norm_paraboloidExt_le`,
  `MeasureTheory.eLpNorm_paraboloidExt_top_le`: continuity and `L¹ → L^∞` contraction estimates.
* `MeasureTheory.spatialDilate`, `MeasureTheory.parabolicDilate`,
  `MeasureTheory.parabolicDilateCLE`: spatial and parabolic dilations.
* `MeasureTheory.det_parabolicDilateCLE`: determinant `t² * tⁿ` of parabolic dilation.
* `MeasureTheory.eLpNorm_spatialDilate`, `MeasureTheory.eLpNorm_spatialDilate_inv`,
  `MeasureTheory.eLpNorm_parabolicDilate`: exact `eLpNorm` scaling laws.
* `MeasureTheory.support_spatialDilate`: support transformation under spatial dilation.
* `MeasureTheory.parabolicDilate_paraboloidExt`,
  `MeasureTheory.eLpNorm_parabolicDilate_paraboloidExt`,
  `MeasureTheory.eLpNorm_paraboloidExt_spatialDilate_inv`: parabolic intertwining laws for
  `paraboloidExt`.
* `MeasureTheory.exists_nonzero_paraboloidExt`: non-vacuity witness on any finite-dimensional
  real inner product space.
-/

public section

noncomputable section

open MeasureTheory Module Filter Topology
open scoped ENNReal NNReal FourierTransform InnerProductSpace Real Pointwise

namespace MeasureTheory

/-! ### Paraboloid phase -/

section Phase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real phase `(ξ, (τ, x)) ↦ 2 π ‖ξ‖² τ + ⟪ξ, x⟫` for the paraboloid Fourier extension
operator in Euclidean spacetime `WithLp 2 (ℝ × E)`. -/
def paraboloidPhase (ξ : E) (p : WithLp 2 (ℝ × E)) : ℝ :=
  2 * Real.pi * ‖ξ‖ ^ 2 * p.fst + ⟪ξ, p.snd⟫_ℝ

theorem paraboloidPhase_def (ξ : E) (p : WithLp 2 (ℝ × E)) :
    paraboloidPhase ξ p = 2 * Real.pi * ‖ξ‖ ^ 2 * p.fst + ⟪ξ, p.snd⟫_ℝ := by
  rfl

@[simp, grind =]
theorem paraboloidPhase_zero_fst (ξ x : E) :
    paraboloidPhase ξ (WithLp.toLp 2 ((0 : ℝ), x)) = ⟪ξ, x⟫_ℝ := by
  simp [paraboloidPhase]

@[simp, grind =]
theorem paraboloidPhase_zero_left (p : WithLp 2 (ℝ × E)) :
    paraboloidPhase (0 : E) p = 0 := by
  simp [paraboloidPhase]

@[simp, grind =]
theorem paraboloidPhase_zero_right (ξ : E) :
    paraboloidPhase ξ (0 : WithLp 2 (ℝ × E)) = 0 := by
  simp [paraboloidPhase]

/-- Parabolic spacetime scaling on the phase equals frequency scaling:
`paraboloidPhase ξ (t² τ, t • x) = paraboloidPhase (t • ξ) (τ, x)`. -/
theorem paraboloidPhase_parabolic_scale (t : ℝ) (ξ : E) (p : WithLp 2 (ℝ × E)) :
    paraboloidPhase ξ (WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd)) =
      paraboloidPhase (t • ξ) p := by
  simp only [paraboloidPhase, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The paraboloid phase is jointly continuous in frequency and spacetime. -/
theorem continuous_paraboloidPhase :
    Continuous fun xp : E × WithLp 2 (ℝ × E) ↦ paraboloidPhase xp.1 xp.2 := by
  unfold paraboloidPhase
  have hfst : Continuous fun xp : E × WithLp 2 (ℝ × E) ↦ xp.2.fst :=
    (WithLp.fstL 2 ℝ ℝ E).continuous.comp continuous_snd
  have hsnd : Continuous fun xp : E × WithLp 2 (ℝ × E) ↦ xp.2.snd :=
    (WithLp.sndL 2 ℝ ℝ E).continuous.comp continuous_snd
  have hnorm : Continuous fun xp : E × WithLp 2 (ℝ × E) ↦ ‖xp.1‖ ^ 2 :=
    (continuous_norm.comp continuous_fst).pow 2
  exact ((continuous_const.mul hnorm).mul hfst).add (continuous_fst.inner hsnd)

end Phase

/-! ### Oscillatory paraboloid Fourier extension operator -/

section ParaboloidExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The oscillatory paraboloid Fourier extension operator** on a finite-dimensional Borel real
inner product space `E`:
`paraboloidExt g (τ, x) = ∫ ξ : E, 𝐞 (2 π ‖ξ‖² τ + ⟪ξ, x⟫) • g ξ`. -/
def paraboloidExt (g : E → ℂ) (p : WithLp 2 (ℝ × E)) : ℂ :=
  ∫ ξ : E, Real.fourierChar (paraboloidPhase ξ p) • g ξ

theorem paraboloidExt_def (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    paraboloidExt g p = ∫ ξ : E, Real.fourierChar (paraboloidPhase ξ p) • g ξ := by
  rfl

/-- **The paraboloid Fourier extension operator restricted to a frequency set `U ⊆ E`:**
`paraboloidExtOn U g = paraboloidExt (U.indicator g)`. -/
def paraboloidExtOn (U : Set E) (g : E → ℂ) : WithLp 2 (ℝ × E) → ℂ :=
  paraboloidExt (U.indicator g)

theorem paraboloidExtOn_def (U : Set E) (g : E → ℂ) :
    paraboloidExtOn U g = paraboloidExt (U.indicator g) := by
  rfl

@[simp, grind =]
theorem paraboloidExtOn_apply (U : Set E) (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U g p = paraboloidExt (U.indicator g) p := by
  rfl

@[simp, grind =]
theorem paraboloidExtOn_univ (g : E → ℂ) :
    paraboloidExtOn Set.univ g = paraboloidExt g := by
  ext p
  simp [paraboloidExtOn]

@[simp, grind =]
theorem paraboloidExt_zero (p : WithLp 2 (ℝ × E)) :
    paraboloidExt (0 : E → ℂ) p = 0 := by
  simp [paraboloidExt]

@[grind =]
theorem paraboloidExtOn_zero (U : Set E) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U (0 : E → ℂ) p = 0 := by
  simp [paraboloidExtOn]

@[simp, grind =]
theorem paraboloidExt_smul (c : ℂ) (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    paraboloidExt (c • g) p = c • paraboloidExt g p := by
  simp only [paraboloidExt, Pi.smul_apply, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  ring

theorem paraboloidExt_const_mul (c : ℂ) (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    paraboloidExt (fun ξ ↦ c * g ξ) p = c * paraboloidExt g p :=
  paraboloidExt_smul c g p

@[grind =]
theorem paraboloidExtOn_smul (U : Set E) (c : ℂ) (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U (c • g) p = c • paraboloidExtOn U g p := by
  have hind : U.indicator (c • g) = c • U.indicator g := by
    ext ξ
    by_cases hξ : ξ ∈ U <;> simp [hξ]
  rw [paraboloidExtOn_apply, hind, paraboloidExt_smul, paraboloidExtOn_apply]

private theorem integrable_paraboloidIntegrand {g : E → ℂ} (hg : Integrable g volume)
    (p : WithLp 2 (ℝ × E)) :
    Integrable (fun ξ : E ↦ Real.fourierChar (paraboloidPhase ξ p) • g ξ) volume := by
  have hcont : Continuous fun ξ : E ↦ (Real.fourierChar (paraboloidPhase ξ p) : ℂ) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_paraboloidPhase.comp
        (continuous_id.prodMk continuous_const)))
  refine hg.norm.mono' ?_ (ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul])
  have hmul : AEStronglyMeasurable
      (fun ξ : E ↦ (Real.fourierChar (paraboloidPhase ξ p) : ℂ) * g ξ) volume :=
    hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  simpa only [Circle.smul_def, smul_eq_mul] using hmul

theorem paraboloidExt_add {g₁ g₂ : E → ℂ} (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (p : WithLp 2 (ℝ × E)) :
    paraboloidExt (g₁ + g₂) p = paraboloidExt g₁ p + paraboloidExt g₂ p := by
  simp only [paraboloidExt, Pi.add_apply, smul_add]
  exact integral_add (integrable_paraboloidIntegrand hg₁ p) (integrable_paraboloidIntegrand hg₂ p)

theorem paraboloidExt_sub {g₁ g₂ : E → ℂ} (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (p : WithLp 2 (ℝ × E)) :
    paraboloidExt (g₁ - g₂) p = paraboloidExt g₁ p - paraboloidExt g₂ p := by
  simp only [paraboloidExt, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_paraboloidIntegrand hg₁ p) (integrable_paraboloidIntegrand hg₂ p)

theorem paraboloidExt_congr_ae {g₁ g₂ : E → ℂ} (h : g₁ =ᵐ[volume] g₂) (p : WithLp 2 (ℝ × E)) :
    paraboloidExt g₁ p = paraboloidExt g₂ p := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  rw [hξ]

theorem paraboloidExtOn_eq_setIntegral {U : Set E} (hU : MeasurableSet U) (g : E → ℂ)
    (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U g p = ∫ ξ in U, Real.fourierChar (paraboloidPhase ξ p) • g ξ := by
  rw [paraboloidExtOn_apply, paraboloidExt, ← integral_indicator hU]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ U <;> simp [hξ]

theorem paraboloidExtOn_add {U : Set E} (hU : MeasurableSet U) {g₁ g₂ : E → ℂ}
    (hg₁ : IntegrableOn g₁ U volume) (hg₂ : IntegrableOn g₂ U volume) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U (g₁ + g₂) p = paraboloidExtOn U g₁ p + paraboloidExtOn U g₂ p := by
  have hind : U.indicator (g₁ + g₂) = U.indicator g₁ + U.indicator g₂ := by
    ext ξ
    by_cases hξ : ξ ∈ U <;> simp [hξ]
  rw [paraboloidExtOn_apply, hind, paraboloidExt_add
    ((integrable_indicator_iff hU).2 hg₁) ((integrable_indicator_iff hU).2 hg₂)]
  rfl

theorem paraboloidExtOn_sub {U : Set E} (hU : MeasurableSet U) {g₁ g₂ : E → ℂ}
    (hg₁ : IntegrableOn g₁ U volume) (hg₂ : IntegrableOn g₂ U volume) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U (g₁ - g₂) p = paraboloidExtOn U g₁ p - paraboloidExtOn U g₂ p := by
  have hind : U.indicator (g₁ - g₂) = U.indicator g₁ - U.indicator g₂ := by
    ext ξ
    by_cases hξ : ξ ∈ U <;> simp [hξ]
  rw [paraboloidExtOn_apply, hind, paraboloidExt_sub
    ((integrable_indicator_iff hU).2 hg₁) ((integrable_indicator_iff hU).2 hg₂)]
  rfl

theorem paraboloidExtOn_congr_ae {U : Set E} (hU : MeasurableSet U) {g₁ g₂ : E → ℂ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) (p : WithLp 2 (ℝ × E)) :
    paraboloidExtOn U g₁ p = paraboloidExtOn U g₂ p := by
  rw [paraboloidExtOn_eq_setIntegral hU, paraboloidExtOn_eq_setIntegral hU]
  refine setIntegral_congr_ae hU ?_
  filter_upwards [(ae_restrict_iff' hU).1 h] with ξ hξ hξU
  rw [hξ hξU]

/-- At time `τ = 0`, the paraboloid Fourier extension operator coincides with Mathlib's inverse
Fourier transform `𝓕⁻`. -/
@[simp, grind =]
theorem paraboloidExt_zero_fst (g : E → ℂ) (x : E) :
    paraboloidExt g (WithLp.toLp 2 ((0 : ℝ), x)) = 𝓕⁻ g x := by
  simp [paraboloidExt, Real.fourierInv_eq]

/-- For an integrable frequency profile `g : E → ℂ`, `paraboloidExt g` is continuous on spacetime
`WithLp 2 (ℝ × E)`. -/
theorem continuous_paraboloidExt {g : E → ℂ} (hg : Integrable g volume) :
    Continuous (paraboloidExt g) := by
  refine continuous_of_dominated
    (F := fun p ξ ↦ Real.fourierChar (paraboloidPhase ξ p) • g ξ) (bound := fun ξ ↦ ‖g ξ‖)
    (fun p ↦ (integrable_paraboloidIntegrand hg p).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul]) hg.norm ?_
  refine ae_of_all _ fun ξ ↦ ?_
  have hcont : Continuous fun p : WithLp 2 (ℝ × E) ↦
      (Real.fourierChar (paraboloidPhase ξ p) : ℂ) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_paraboloidPhase.comp
        (continuous_const.prodMk continuous_id)))
  have hmul : Continuous fun p : WithLp 2 (ℝ × E) ↦
      (Real.fourierChar (paraboloidPhase ξ p) : ℂ) * g ξ :=
    hcont.mul continuous_const
  simpa only [Circle.smul_def, smul_eq_mul] using hmul

/-- For `g` integrable on a measurable set `U`, `paraboloidExtOn U g` is continuous on spacetime. -/
theorem continuous_paraboloidExtOn {U : Set E} (hU : MeasurableSet U) {g : E → ℂ}
    (hg : IntegrableOn g U volume) :
    Continuous (paraboloidExtOn U g) :=
  continuous_paraboloidExt ((integrable_indicator_iff hU).2 hg)

/-- Pointwise `L¹ → L^∞` bound for `paraboloidExt`. -/
theorem norm_paraboloidExt_le (g : E → ℂ) (p : WithLp 2 (ℝ × E)) :
    ‖paraboloidExt g p‖ ≤ ∫ ξ : E, ‖g ξ‖ := by
  calc ‖paraboloidExt g p‖
      ≤ ∫ ξ : E, ‖Real.fourierChar (paraboloidPhase ξ p) • g ξ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : E, ‖g ξ‖ := by simp [Circle.norm_smul]

/-- Pointwise `L¹(U) → L^∞` bound for `paraboloidExtOn`. -/
theorem norm_paraboloidExtOn_le {U : Set E} (hU : MeasurableSet U) (g : E → ℂ)
    (p : WithLp 2 (ℝ × E)) :
    ‖paraboloidExtOn U g p‖ ≤ ∫ ξ in U, ‖g ξ‖ := by
  calc ‖paraboloidExtOn U g p‖
      ≤ ∫ ξ : E, ‖U.indicator g ξ‖ := norm_paraboloidExt_le _ p
    _ = ∫ ξ in U, ‖g ξ‖ := by
        rw [← integral_indicator hU]
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        by_cases hξ : ξ ∈ U <;> simp [hξ]

/-- **`L¹ → L^∞` contraction bound for `paraboloidExt`:** for every integrable `g : E → ℂ`,
`eLpNorm (paraboloidExt g) ∞ volume ≤ eLpNorm g 1 volume`. -/
theorem eLpNorm_paraboloidExt_top_le {g : E → ℂ} (hg : Integrable g volume) :
    eLpNorm (paraboloidExt g) ∞ volume ≤ eLpNorm g 1 volume := by
  have h1 : ENNReal.ofReal (∫ ξ : E, ‖g ξ‖) = eLpNorm g 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg]
  rw [eLpNorm_exponent_top (continuous_paraboloidExt hg).aestronglyMeasurable, ← h1]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun p ↦ norm_paraboloidExt_le g p)

/-- **`L¹(U) → L^∞` contraction bound for `paraboloidExtOn`:** for every measurable `U` and
`g` integrable on `U`, `eLpNorm (paraboloidExtOn U g) ∞ volume ≤ eLpNorm g 1 (volume.restrict U)`.
-/
theorem eLpNorm_paraboloidExtOn_top_le {U : Set E} (hU : MeasurableSet U) {g : E → ℂ}
    (hg : IntegrableOn g U volume) :
    eLpNorm (paraboloidExtOn U g) ∞ volume ≤ eLpNorm g 1 (volume.restrict U) := by
  have hg_ind : Integrable (U.indicator g) volume := (integrable_indicator_iff hU).2 hg
  have h1 : eLpNorm (U.indicator g) 1 volume = eLpNorm g 1 (volume.restrict U) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_ind.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable, ← lintegral_indicator hU]
    refine lintegral_congr fun ξ ↦ ?_
    by_cases hξ : ξ ∈ U <;> simp [hξ]
  rw [paraboloidExtOn_def, ← h1]
  exact eLpNorm_paraboloidExt_top_le hg_ind

end ParaboloidExt

/-! ### Spatial and parabolic dilations -/

section Dilations

variable {E α : Type*}

/-- Standard spatial dilation `δ_t g (x) = g (t • x)`. -/
def spatialDilate [SMul ℝ E] (t : ℝ) (g : E → α) (x : E) : α :=
  g (t • x)

theorem spatialDilate_def [SMul ℝ E] (t : ℝ) (g : E → α) (x : E) :
    spatialDilate t g x = g (t • x) := by
  rfl

@[simp, grind =]
theorem spatialDilate_apply [SMul ℝ E] (t : ℝ) (g : E → α) (x : E) :
    spatialDilate t g x = g (t • x) := by
  rfl

@[simp, grind =]
theorem spatialDilate_one [MulAction ℝ E] (g : E → α) :
    spatialDilate (1 : ℝ) g = g := by
  ext x
  simp [spatialDilate]

theorem spatialDilate_mul [MulAction ℝ E] (s t : ℝ) (g : E → α) :
    spatialDilate (s * t) g = spatialDilate t (spatialDilate s g) := by
  ext x
  simp [spatialDilate, mul_smul]

theorem spatialDilate_indicator [MulAction ℝ E] [Zero α] (U : Set E) (g : E → α)
    {t : ℝ} (ht : t ≠ 0) :
    spatialDilate t⁻¹ (U.indicator g) = (t • U).indicator (spatialDilate t⁻¹ g) := by
  ext x
  by_cases hx : x ∈ t • U
  · have hmem : t⁻¹ • x ∈ U := (Set.mem_smul_set_iff_inv_smul_mem₀ ht U x).1 hx
    simp [spatialDilate, hx, hmem]
  · have hmem : t⁻¹ • x ∉ U := fun h ↦ hx ((Set.mem_smul_set_iff_inv_smul_mem₀ ht U x).2 h)
    simp [spatialDilate, hx, hmem]

/-- Support transformation under spatial dilation: for `t ≠ 0`,
`support (spatialDilate t g) = (t⁻¹ • ·) '' support g`. -/
theorem support_spatialDilate [MulAction ℝ E] [Zero α] (g : E → α) {t : ℝ} (ht : t ≠ 0) :
    Function.support (spatialDilate t g) = (t⁻¹ • ·) '' Function.support g := by
  ext x
  constructor
  · intro hx
    refine ⟨t • x, hx, ?_⟩
    simp [inv_smul_smul₀ ht]
  · rintro ⟨y, hy, rfl⟩
    simpa [spatialDilate, Function.mem_support, smul_inv_smul₀ ht] using hy

/-- Parabolic spacetime dilation `δ_t^{para} F (τ, x) = F (t² τ, t • x)` on `WithLp 2 (ℝ × E)`. -/
def parabolicDilate [SMul ℝ E] (t : ℝ) (F : WithLp 2 (ℝ × E) → α) (p : WithLp 2 (ℝ × E)) : α :=
  F (WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd))

theorem parabolicDilate_def [SMul ℝ E] (t : ℝ) (F : WithLp 2 (ℝ × E) → α)
    (p : WithLp 2 (ℝ × E)) :
    parabolicDilate t F p = F (WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd)) := by
  rfl

@[simp, grind =]
theorem parabolicDilate_apply [SMul ℝ E] (t : ℝ) (F : WithLp 2 (ℝ × E) → α)
    (p : WithLp 2 (ℝ × E)) :
    parabolicDilate t F p = F (WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd)) := by
  rfl

@[simp, grind =]
theorem parabolicDilate_one [MulAction ℝ E] (F : WithLp 2 (ℝ × E) → α) :
    parabolicDilate (1 : ℝ) F = F := by
  ext p
  simp only [parabolicDilate, one_pow, one_mul, one_smul]
  rfl

theorem parabolicDilate_mul [MulAction ℝ E] (s t : ℝ) (F : WithLp 2 (ℝ × E) → α) :
    parabolicDilate (s * t) F = parabolicDilate t (parabolicDilate s F) := by
  ext p
  simp only [parabolicDilate, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow, mul_assoc, mul_smul]

end Dilations

/-! ### Parabolic dilation continuous linear automorphism and `Lᵖ` scaling -/

section ParabolicDilateCLE

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parabolic dilation `(τ, x) ↦ (t² τ, t • x)` on `WithLp 2 (ℝ × E)` as a continuous real
linear equivalence for `t ≠ 0`. -/
def parabolicDilateCLE {t : ℝ} (ht : t ≠ 0) :
    WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (t ^ 2) (pow_ne_zero 2 ht))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm

@[simp, grind =]
theorem parabolicDilateCLE_apply {t : ℝ} (ht : t ≠ 0) (p : WithLp 2 (ℝ × E)) :
    parabolicDilateCLE E ht p = WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd) := by
  rfl

@[simp, grind =]
theorem parabolicDilateCLE_symm_apply {t : ℝ} (ht : t ≠ 0) (p : WithLp 2 (ℝ × E)) :
    (parabolicDilateCLE E ht).symm p = WithLp.toLp 2 ((t ^ 2)⁻¹ * p.fst, t⁻¹ • p.snd) := by
  rfl

@[simp]
theorem parabolicDilateCLE_one :
    parabolicDilateCLE E (one_ne_zero : (1 : ℝ) ≠ 0) = ContinuousLinearEquiv.refl ℝ _ := by
  ext p
  simp only [parabolicDilateCLE_apply, one_pow, one_mul, one_smul,
    ContinuousLinearEquiv.refl_apply]
  exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)

theorem parabolicDilateCLE_trans {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (parabolicDilateCLE E ht).trans (parabolicDilateCLE E hs) =
      parabolicDilateCLE E (mul_ne_zero hs ht) := by
  ext p
  simp [mul_pow, mul_assoc, mul_smul]

theorem parabolicDilate_eq_comp_parabolicDilateCLE {α : Type*} (F : WithLp 2 (ℝ × E) → α)
    {t : ℝ} (ht : t ≠ 0) :
    parabolicDilate t F = F ∘ parabolicDilateCLE E ht := by
  rfl

/-- The determinant of parabolic dilation `(τ, x) ↦ (t² τ, t • x)` on `WithLp 2 (ℝ × E)` is
`t² * tⁿ`, where `n = finrank ℝ E`. -/
theorem det_parabolicDilateCLE [FiniteDimensional ℝ E] {t : ℝ} (ht : t ≠ 0) :
    LinearMap.det ((parabolicDilateCLE E ht : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E)) :
      WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) = t ^ 2 * t ^ finrank ℝ E := by
  let e : (ℝ × E) ≃ₗ[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toLinearEquiv
  let f : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
    LinearMap.prodMap ((t ^ 2) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (t • (LinearMap.id : E →ₗ[ℝ] E))
  have hconj :
      ((parabolicDilateCLE E ht : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E)) :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
        (e : (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)).comp
          (f.comp (e.symm : WithLp 2 (ℝ × E) →ₗ[ℝ] (ℝ × E))) := by
    apply LinearMap.ext
    intro p
    rfl
  rw [hconj, LinearMap.det_conj f e]
  simp only [f, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_self, pow_one]

end ParabolicDilateCLE

/-! ### `Lᵖ` scaling laws and parabolic intertwining -/

section ScalingLaws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Spatial dilation scaling of `eLpNorm`:** for `t ≠ 0`,
`‖spatialDilate t g‖_p = |t| ^ (-n / p) * ‖g‖_p`, where `n = finrank ℝ E`. -/
theorem eLpNorm_spatialDilate {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : E → G) {t : ℝ} (ht : t ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (spatialDilate t g) p volume =
      ENNReal.ofReal (|t| ^ (-(finrank ℝ E : ℝ) / p.toReal)) * eLpNorm g p volume := by
  have h := Measure.eLpNorm_comp_inv_smul (volume : Measure E) g (inv_ne_zero ht) p
  simp only [inv_inv, abs_inv] at h
  rw [show spatialDilate t g = fun x ↦ g (t • x) from rfl, h]
  congr 2
  rw [Real.inv_rpow (abs_nonneg t), ← Real.rpow_neg (abs_nonneg t), neg_div]

/-- **Inverse spatial dilation scaling of `eLpNorm`:** for `t ≠ 0`,
`‖spatialDilate t⁻¹ g‖_p = |t| ^ (n / p) * ‖g‖_p`, where `n = finrank ℝ E`. -/
theorem eLpNorm_spatialDilate_inv {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : E → G) {t : ℝ} (ht : t ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (spatialDilate t⁻¹ g) p volume =
      ENNReal.ofReal (|t| ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm g p volume :=
  Measure.eLpNorm_comp_inv_smul (volume : Measure E) g ht p

/-- Specialization of `eLpNorm_spatialDilate` to `0 < t`. -/
theorem eLpNorm_spatialDilate_of_pos {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : E → G) {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    eLpNorm (spatialDilate t g) p volume =
      ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / p.toReal)) * eLpNorm g p volume := by
  simpa [abs_of_pos ht] using eLpNorm_spatialDilate g ht.ne' p

/-- Specialization of `eLpNorm_spatialDilate_inv` to `0 < t`. -/
theorem eLpNorm_spatialDilate_inv_of_pos {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (g : E → G) {t : ℝ} (ht : 0 < t) (p : ℝ≥0∞) :
    eLpNorm (spatialDilate t⁻¹ g) p volume =
      ENNReal.ofReal (t ^ ((finrank ℝ E : ℝ) / p.toReal)) * eLpNorm g p volume := by
  simpa [abs_of_pos ht] using eLpNorm_spatialDilate_inv g ht.ne' p

/-- **Parabolic dilation scaling of `eLpNorm`:** for `t ≠ 0`,
`‖parabolicDilate t F‖_q = |t| ^ (-(n + 2) / q) * ‖F‖_q`, where `n = finrank ℝ E` (so `n + 2`
equals `d + 1` in ambient spacetime dimension `d = n + 1`). -/
theorem eLpNorm_parabolicDilate {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (F : WithLp 2 (ℝ × E) → G) {t : ℝ} (ht : t ≠ 0) (q : ℝ≥0∞) :
    eLpNorm (parabolicDilate t F) q volume =
      ENNReal.ofReal (|t| ^ (-((finrank ℝ E : ℝ) + 2) / q.toReal)) * eLpNorm F q volume := by
  rw [parabolicDilate_eq_comp_parabolicDilateCLE E F ht,
    Measure.eLpNorm_comp_continuousLinearEquiv volume F (parabolicDilateCLE E ht) q]
  congr 1
  have hdet : LinearMap.det
      ((parabolicDilateCLE E ht : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E)) :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) = t ^ 2 * t ^ finrank ℝ E :=
    det_parabolicDilateCLE E ht
  rw [hdet, abs_inv, abs_mul, abs_pow, abs_pow, ← pow_add,
    ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 1
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg t), one_div, ENNReal.toReal_inv, Nat.cast_add, Nat.cast_ofNat]
  congr 1
  ring

/-- Specialization of `eLpNorm_parabolicDilate` to `0 < t`. -/
theorem eLpNorm_parabolicDilate_of_pos {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    (F : WithLp 2 (ℝ × E) → G) {t : ℝ} (ht : 0 < t) (q : ℝ≥0∞) :
    eLpNorm (parabolicDilate t F) q volume =
      ENNReal.ofReal (t ^ (-((finrank ℝ E : ℝ) + 2) / q.toReal)) * eLpNorm F q volume := by
  simpa [abs_of_pos ht] using eLpNorm_parabolicDilate F ht.ne' q

/-- **Pointwise parabolic intertwining law for `paraboloidExt`:** for every `t ≠ 0`,
`parabolicDilate t (paraboloidExt g) p = |t|⁻ⁿ • paraboloidExt (spatialDilate t⁻¹ g) p`. -/
theorem parabolicDilate_paraboloidExt_apply (g : E → ℂ) {t : ℝ} (ht : t ≠ 0)
    (p : WithLp 2 (ℝ × E)) :
    parabolicDilate t (paraboloidExt g) p =
      (|t| ^ (-(finrank ℝ E : ℝ))) • paraboloidExt (spatialDilate t⁻¹ g) p := by
  simp only [parabolicDilate_apply, paraboloidExt_def]
  have hrew : (fun ξ : E ↦
      Real.fourierChar (paraboloidPhase ξ (WithLp.toLp 2 (t ^ 2 * p.fst, t • p.snd))) • g ξ) =
      fun ξ : E ↦
        Real.fourierChar (paraboloidPhase (t • ξ) p) • spatialDilate t⁻¹ g (t • ξ) := by
    ext ξ
    rw [paraboloidPhase_parabolic_scale, spatialDilate_apply, inv_smul_smul₀ ht]
  rw [hrew, Measure.integral_comp_smul volume
    (fun u : E ↦ Real.fourierChar (paraboloidPhase u p) • spatialDilate t⁻¹ g u) t]
  congr 1
  rw [abs_inv, abs_pow, Real.rpow_neg (abs_nonneg t), Real.rpow_natCast]

/-- **Parabolic intertwining law for `paraboloidExt`:** for every `t ≠ 0`,
`parabolicDilate t (paraboloidExt g) = fun p ↦ |t|⁻ⁿ • paraboloidExt (spatialDilate t⁻¹ g) p`. -/
theorem parabolicDilate_paraboloidExt (g : E → ℂ) {t : ℝ} (ht : t ≠ 0) :
    parabolicDilate t (paraboloidExt g) =
      fun p ↦ (|t| ^ (-(finrank ℝ E : ℝ))) • paraboloidExt (spatialDilate t⁻¹ g) p :=
  funext fun p ↦ parabolicDilate_paraboloidExt_apply g ht p

/-- **Parabolic intertwining law for `paraboloidExtOn`:** for every `t ≠ 0`,
`parabolicDilate t (paraboloidExtOn U g) p` equals
`|t|⁻ⁿ • paraboloidExtOn (t • U) (spatialDilate t⁻¹ g) p`. -/
theorem parabolicDilate_paraboloidExtOn_apply (U : Set E) (g : E → ℂ) {t : ℝ} (ht : t ≠ 0)
    (p : WithLp 2 (ℝ × E)) :
    parabolicDilate t (paraboloidExtOn U g) p =
      (|t| ^ (-(finrank ℝ E : ℝ))) • paraboloidExtOn (t • U) (spatialDilate t⁻¹ g) p := by
  rw [paraboloidExtOn_def, parabolicDilate_paraboloidExt_apply (U.indicator g) ht p,
    spatialDilate_indicator U g ht, paraboloidExtOn_apply]

/-- **`eLpNorm` form of the parabolic intertwining law:** for every `t ≠ 0`,
`‖parabolicDilate t (paraboloidExt g)‖_q = |t|⁻ⁿ * ‖paraboloidExt (spatialDilate t⁻¹ g)‖_q`. -/
theorem eLpNorm_parabolicDilate_paraboloidExt (g : E → ℂ) {t : ℝ} (ht : t ≠ 0) (q : ℝ≥0∞) :
    eLpNorm (parabolicDilate t (paraboloidExt g)) q volume =
      ENNReal.ofReal (|t| ^ (-(finrank ℝ E : ℝ))) *
        eLpNorm (paraboloidExt (spatialDilate t⁻¹ g)) q volume := by
  rw [parabolicDilate_paraboloidExt g ht]
  change eLpNorm ((|t| ^ (-(finrank ℝ E : ℝ))) • paraboloidExt (spatialDilate t⁻¹ g)) q volume = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]

/-- **Direct `L^q` scaling law of `paraboloidExt` under frequency dilation:** for every `t ≠ 0`,
`‖paraboloidExt (spatialDilate t⁻¹ g)‖_q = |t| ^ (n - (n + 2) / q) * ‖paraboloidExt g‖_q`,
where `n = finrank ℝ E`. -/
theorem eLpNorm_paraboloidExt_spatialDilate_inv (g : E → ℂ) {t : ℝ} (ht : t ≠ 0) (q : ℝ≥0∞) :
    eLpNorm (paraboloidExt (spatialDilate t⁻¹ g)) q volume =
      ENNReal.ofReal (|t| ^ ((finrank ℝ E : ℝ) - ((finrank ℝ E : ℝ) + 2) / q.toReal)) *
        eLpNorm (paraboloidExt g) q volume := by
  have h1 := eLpNorm_parabolicDilate (paraboloidExt g) ht q
  have h2 := eLpNorm_parabolicDilate_paraboloidExt g ht q
  have heq : ENNReal.ofReal (|t| ^ (-(finrank ℝ E : ℝ))) *
      eLpNorm (paraboloidExt (spatialDilate t⁻¹ g)) q volume =
      ENNReal.ofReal (|t| ^ (-((finrank ℝ E : ℝ) + 2) / q.toReal)) *
        eLpNorm (paraboloidExt g) q volume :=
    h2.symm.trans h1
  have hpos : 0 < |t| := abs_pos.2 ht
  have hmul := congrArg (ENNReal.ofReal (|t| ^ (finrank ℝ E : ℝ)) * ·) heq
  simp only [← mul_assoc] at hmul
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos] at hmul
  rw [hmul]
  congr 3
  ring

/-- Non-vacuity witness: on any finite-dimensional Borel real inner product space `E`,
`paraboloidExt` is nonzero on the indicator of the unit ball. -/
theorem exists_nonzero_paraboloidExt :
    ∃ g : E → ℂ, Integrable g volume ∧ paraboloidExt g 0 ≠ 0 := by
  let g : E → ℂ := (Metric.ball (0 : E) 1).indicator fun _ ↦ (1 : ℂ)
  have hmeas : MeasurableSet (Metric.ball (0 : E) 1) := Metric.isOpen_ball.measurableSet
  have hlt : volume (Metric.ball (0 : E) 1) < ∞ := measure_ball_lt_top
  have hpos : 0 < volume (Metric.ball (0 : E) 1) :=
    Metric.measure_ball_pos volume (0 : E) zero_lt_one
  refine ⟨g, (integrable_indicator_iff hmeas).2 (integrableOn_const (hs := hlt.ne)), ?_⟩
  have hval : paraboloidExt g 0 = (volume.real (Metric.ball (0 : E) 1) : ℂ) := by
    simp only [paraboloidExt, paraboloidPhase_zero_right, AddChar.map_zero_eq_one,
      Circle.smul_def, Circle.coe_one, smul_eq_mul, one_mul, g]
    rw [integral_indicator hmeas, setIntegral_const]
    simp
  rw [hval]
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hpos.ne' hlt.ne).ne'

end ScalingLaws

end MeasureTheory
