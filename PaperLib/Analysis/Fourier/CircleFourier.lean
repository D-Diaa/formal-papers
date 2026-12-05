/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolarHarmonic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Unit-Circle Fourier Analysis and Phase-Modulated Harmonic Bases

Develops the normalized arc-length surface measure on
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, its measure-preserving identifications with
`(-π, π]`, `(0, 2π]`, and `(2π) • AddCircle.haarAddCircle`, and the standard and phase-modulated
Fourier orthonormal Hilbert bases of `L²(S¹)` under standard Lean axioms.

## Main declarations

- `InnerProductSpace.planarToComplex`, `InnerProductSpace.planarToComplexLI`,
  `InnerProductSpace.planarArg`, `InnerProductSpace.polarUnitSphere`,
  `InnerProductSpace.polarAddCircleHomeomorph`: planar complex coordinates, principal polar angle,
  angular unit-circle parametrization, and quotient homeomorphism from `AddCircle (2 * Real.pi)`.
- `MeasureTheory.unitCircleMeasure`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc_neg_pi_pi`,
  `MeasureTheory.map_polarAddCircleHomeomorph_haarAddCircle`,
  `MeasureTheory.measurePreserving_polarAddCircleHomeomorph`,
  `MeasureTheory.measurePreserving_polarAddCircleHomeomorph_symm`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc_zero_two_pi`,
  `MeasureTheory.unitCircleMeasure_univ`, `MeasureTheory.unitCircleMeasure_real_univ`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable_zero_two_pi`,
  `MeasureTheory.measurePreserving_neg_unitCircleMeasure`: planar unit-circle arc-length measure,
  pushforward identities, interval-integral reductions, and antipodal invariance.
- `MeasureTheory.planarAngularMode`, `MeasureTheory.circleFourierFun`,
  `MeasureTheory.circleFourierFun_eq_zpow`, `MeasureTheory.continuous_circleFourierFun`,
  `MeasureTheory.circleFourierFun_polarUnitSphere`, `MeasureTheory.circleFourierFun_neg_mode`,
  `MeasureTheory.circleFourierFun_antipodal`, `MeasureTheory.norm_circleFourierFun`,
  `MeasureTheory.circleFourierFun_zero`, `MeasureTheory.modulatedCircleFourierFun`,
  `MeasureTheory.continuous_modulatedCircleFourierFun`,
  `MeasureTheory.modulatedCircleFourierFun_antipodal`,
  `MeasureTheory.norm_modulatedCircleFourierFun`: planar angular modes and standard /
  phase-modulated circle Fourier harmonics.
- `MeasureTheory.addCircleL2ToUnitCircleL2`, `MeasureTheory.circleFourierBasis`,
  `MeasureTheory.coeFn_circleFourierBasis`, `MeasureTheory.circleFourierBasis_repr_apply`,
  `MeasureTheory.modulatedCircleFourierBasis`,
  `MeasureTheory.coeFn_modulatedCircleFourierBasis`,
  `MeasureTheory.modulatedCircleFourierBasis_repr_apply`,
  `MeasureTheory.norm_circleFourierBasis_zero`: unitary `L²` pullback, standard and phase-modulated
  Fourier Hilbert bases of `L²(S¹)`, coefficient formulas, and zero-mode benchmark.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Planar Complex Identification, Polar Angle, and Unit-Circle Parametrization -/

namespace InnerProductSpace

/-- Canonical `ℝ`-linear isometric identification `(x₀, x₁) ↦ x₀ + I * x₁` of the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
def planarToComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- Definitional unfolding of `InnerProductSpace.planarToComplex`. -/
theorem planarToComplex_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by rfl

@[simp, grind =] theorem re_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).re = x 0 := by simp [planarToComplex_def]

@[simp, grind =] theorem im_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex x).im = x 1 := by simp [planarToComplex_def]

@[simp, grind =] theorem planarToComplex_zero : planarToComplex 0 = 0 := by
  simp [planarToComplex_def]

/-- Additivity of `planarToComplex`. -/
theorem planarToComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (x + y) = planarToComplex x + planarToComplex y := by
  simp only [planarToComplex_def, PiLp.add_apply, Complex.ofReal_add]; ring

@[simp, grind =] theorem planarToComplex_neg (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (-x) = -planarToComplex x := by
  simp only [planarToComplex_def, PiLp.neg_apply, Complex.ofReal_neg]; ring

@[simp, grind =] theorem planarToComplex_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (r • x) = (r : ℂ) * planarToComplex x := by
  simp only [planarToComplex_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- `planarToComplex` preserves Euclidean norms. -/
@[simp, grind =] theorem norm_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarToComplex x‖ = ‖x‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, re_planarToComplex, im_planarToComplex,
    EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- `ℝ`-linear isometric equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ` induced by
`planarToComplex`. -/
def planarToComplexLI : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun := planarToComplex
  invFun z := !₂[z.re, z.im]
  map_add' := planarToComplex_add
  map_smul' r x := by simp [planarToComplex_smul, Complex.real_smul]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' := norm_planarToComplex

@[simp, grind =] theorem coe_planarToComplexLI : ⇑planarToComplexLI = planarToComplex := by rfl

@[simp, grind =] theorem planarToComplexLI_symm_apply (z : ℂ) (i : Fin 2) :
    planarToComplexLI.symm z i = ![z.re, z.im] i := by rfl

/-- Continuity of `planarToComplex`. -/
@[fun_prop] theorem continuous_planarToComplex : Continuous planarToComplex :=
  planarToComplexLI.continuous

@[simp, grind =] theorem planarToComplex_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    planarToComplex x = 0 ↔ x = 0 := planarToComplexLI.map_eq_zero_iff

/-- Evaluates `planarToComplex` on the polar unit radial vector `polarUnitVec θ`. -/
@[simp, grind =] theorem planarToComplex_polarUnitVec (θ : ℝ) :
    planarToComplex (polarUnitVec θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [planarToComplex_def, polarUnitVec_apply, polarUnitVec_apply, Complex.exp_mul_I]
  simp [mul_comm Complex.I]

/-- Principal polar angle `arg (x₀ + I * x₁) ∈ (-π, π]` of `x : EuclideanSpace ℝ (Fin 2)`. -/
def planarArg (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg (planarToComplex x)

/-- Definitional unfolding of `InnerProductSpace.planarArg`. -/
theorem planarArg_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarArg x = Complex.arg (planarToComplex x) := by rfl

/-- Borel measurability of `planarArg`. -/
@[fun_prop] theorem measurable_planarArg : Measurable planarArg :=
  Complex.measurable_arg.comp continuous_planarToComplex.measurable

/-- Positive radial scaling leaves the planar polar angle unchanged. -/
theorem planarArg_smul_of_pos {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    planarArg (r • x) = planarArg x := by
  rw [planarArg_def, planarToComplex_smul, Complex.arg_real_mul _ hr, planarArg_def]

/-- Parametrization `θ ↦ (cos θ, sin θ)` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def polarUnitSphere (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨polarUnitVec θ, by simp⟩

/-- Definitional unfolding of `InnerProductSpace.polarUnitSphere`. -/
theorem polarUnitSphere_def (θ : ℝ) : polarUnitSphere θ = ⟨polarUnitVec θ, by simp⟩ := by rfl

@[simp, grind =] theorem coe_polarUnitSphere (θ : ℝ) :
    (polarUnitSphere θ : EuclideanSpace ℝ (Fin 2)) = polarUnitVec θ := by rfl

/-- `2π`-periodicity of `polarUnitSphere`. -/
theorem polarUnitSphere_periodic : Function.Periodic polarUnitSphere (2 * Real.pi) := fun θ ↦ by
  apply Subtype.ext; ext i; fin_cases i <;> simp [polarUnitSphere_def, polarUnitVec_apply]

@[simp, grind =]
theorem polarUnitSphere_add_two_pi (θ : ℝ) :
    polarUnitSphere (θ + 2 * Real.pi) = polarUnitSphere θ := polarUnitSphere_periodic θ

/-- Shifting the angle by `π` maps `polarUnitSphere θ` to its antipode `-polarUnitSphere θ`. -/
theorem polarUnitSphere_add_pi (θ : ℝ) :
    polarUnitSphere (θ + Real.pi) = -polarUnitSphere θ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [polarUnitSphere_def, polarUnitVec_apply]

/-- Continuity of `polarUnitSphere`. -/
@[fun_prop]
theorem continuous_polarUnitSphere : Continuous polarUnitSphere :=
  (contDiff_polarUnitVec (n := 1)).continuous.subtype_mk _

private def circleHomeomorphUnitSphere :
    Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨planarToComplexLI.symm (z : ℂ),
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z)⟩
  invFun u := ⟨planarToComplex (u : EuclideanSpace ℝ (Fin 2)),
    mem_sphere_zero_iff_norm.mpr (by simp)⟩
  left_inv z := by apply Subtype.ext; simp [← coe_planarToComplexLI]
  right_inv u := by apply Subtype.ext; simp [← coe_planarToComplexLI]
  continuous_toFun := Continuous.subtype_mk
    (planarToComplexLI.symm.continuous.comp continuous_subtype_val) fun z ↦
      mem_sphere_zero_iff_norm.mpr <| by
        dsimp only [Function.comp_def]; rw [LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z
  continuous_invFun := Continuous.subtype_mk
    (continuous_planarToComplex.comp continuous_subtype_val)
    fun _ ↦ mem_sphere_zero_iff_norm.mpr (by simp)

/-- Canonical homeomorphism from `AddCircle (2 * Real.pi)` onto the planar unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` induced by `polarUnitSphere`. -/
def polarAddCircleHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle (T := 2 * Real.pi) Real.two_pi_pos.ne').trans
    circleHomeomorphUnitSphere

@[simp, grind =]
theorem polarAddCircleHomeomorph_coe (θ : ℝ) :
    polarAddCircleHomeomorph (θ : AddCircle (2 * Real.pi)) = polarUnitSphere θ := by
  apply Subtype.ext; apply planarToComplexLI.injective
  have h1 : planarToComplexLI (polarAddCircleHomeomorph (θ : AddCircle (2 * Real.pi))) =
      ((AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) : Circle) : ℂ) := by
    change planarToComplexLI (planarToComplexLI.symm
      ((AddCircle.homeomorphCircle Real.two_pi_pos.ne' (θ : AddCircle (2 * Real.pi)) :
        Circle) : ℂ)) = _
    rw [planarToComplexLI.apply_symm_apply, AddCircle.homeomorphCircle_apply]
  rw [h1, AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp, coe_planarToComplexLI,
    coe_polarUnitSphere, planarToComplex_polarUnitVec]
  congr 1; push_cast; field_simp [Real.two_pi_pos.ne']

/-- Recovering a unit vector on `S¹` from its principal polar angle `planarArg`. -/
@[simp, grind =]
theorem polarUnitSphere_planarArg (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    polarUnitSphere (planarArg (u : EuclideanSpace ℝ (Fin 2))) = u := by
  apply Subtype.ext; apply planarToComplexLI.injective
  rw [coe_planarToComplexLI, coe_polarUnitSphere, planarToComplex_polarUnitVec, planarArg_def]
  have hnorm : ‖planarToComplex (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hexp := Complex.norm_mul_exp_arg_mul_I (planarToComplex (u : EuclideanSpace ℝ (Fin 2)))
  rwa [hnorm, Complex.ofReal_one, one_mul] at hexp

@[simp, grind =]
theorem polarAddCircleHomeomorph_symm_apply
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    polarAddCircleHomeomorph.symm u =
      (planarArg (u : EuclideanSpace ℝ (Fin 2)) : AddCircle (2 * Real.pi)) := by
  apply polarAddCircleHomeomorph.injective; simp

end InnerProductSpace

/-! ### 2. Arc-Length Measure on `S¹` and Interval-Integral Bridges -/

namespace MeasureTheory

local instance instFactTwoPiPosCircleFourier : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Normalized arc-length surface measure on the planar unit circle
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, defined as `(volume).toSphere`. -/
def unitCircleMeasure : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere

/-- Definitional unfolding of `MeasureTheory.unitCircleMeasure`. -/
theorem unitCircleMeasure_def :
    unitCircleMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by rfl

/-- `unitCircleMeasure` is a finite measure on `S¹`. -/
instance instIsFiniteMeasureUnitCircleMeasure : IsFiniteMeasure unitCircleMeasure :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure E2).toSphere)

/-- `unitCircleMeasure` is σ-finite. -/
instance instSigmaFiniteUnitCircleMeasure : SigmaFinite unitCircleMeasure := inferInstance

/-- `unitCircleMeasure` is s-finite. -/
instance instSFiniteUnitCircleMeasure : SFinite unitCircleMeasure := inferInstance

private def clampUnitSphere (x : E2) : S1 :=
  if hx : x = 0 then InnerProductSpace.polarUnitSphere 0 else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private def radialConeExt (φ : C(S1, ℝ)) (x : E2) : ℝ := ‖x‖ * φ (clampUnitSphere x)

private lemma continuous_radialConeExt (φ : C(S1, ℝ)) : Continuous (radialConeExt φ) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (‖φ‖ + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    have h0 : radialConeExt φ 0 = 0 := by simp [radialConeExt]
    rw [h0, dist_zero_right]; simp only [radialConeExt, Real.norm_eq_abs, abs_mul, abs_norm]
    calc ‖y‖ * |φ (clampUnitSphere y)|
        ≤ ‖y‖ * (‖φ‖ + 1) := mul_le_mul_of_nonneg_left
            ((φ.norm_coe_le_norm _).trans (by linarith)) (norm_nonneg y)
      _ < (ε / (‖φ‖ + 1)) * (‖φ‖ + 1) := mul_lt_mul_of_pos_right hy (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · have hray : ContinuousAt (fun z : E2 ↦ ‖z‖⁻¹ • z) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    have hclamp : ContinuousAt clampUnitSphere x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <| hray.congr <|
        (eventually_ne_nhds hx).mono fun z hz ↦ by simp [clampUnitSphere, hz]
    exact continuous_norm.continuousAt.mul (φ.continuous.continuousAt.comp hclamp)

private lemma radialConeExt_smul_sphere (φ : C(S1, ℝ)) {r : ℝ} (hr : 0 ≤ r) (u : S1) :
    radialConeExt φ (r • (u : E2)) = r * φ u := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp [radialConeExt]
  · have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hne : r • (u : E2) ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; simp [norm_smul, hu, hrpos.ne'] at this
    have hnorm : ‖r • (u : E2)‖ = r := by
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hrpos.le]
    have hclamp : clampUnitSphere (r • (u : E2)) = u := by
      apply Subtype.ext; simp [clampUnitSphere, hne, hnorm, smul_smul, hrpos.ne']
    rw [radialConeExt, hnorm, hclamp]

/-- Pushforward of Lebesgue measure on `(-π, π]` under `polarUnitSphere` equals
`unitCircleMeasure`. -/
theorem map_polarUnitSphere_restrict_Ioc_neg_pi_pi :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc (-Real.pi) Real.pi)) =
      unitCircleMeasure := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
  let φ : C(S1, ℝ) := ψ.toContinuousMap
  change ∫ u, φ u ∂_ = ∫ u, φ u ∂unitCircleMeasure
  have hcontF : Continuous (radialConeExt φ) := continuous_radialConeExt φ
  have hsq_int : ∫ s in (0 : ℝ)..1, s ^ 2 = (1 / 3 : ℝ) := by rw [integral_pow]; norm_num
  have hball : ∫ x in Metric.ball (0 : E2) 1, radialConeExt φ x =
      (1 / 3 : ℝ) * ∫ u, φ u ∂unitCircleMeasure := by
    have hint : IntegrableOn (radialConeExt φ) (Metric.ball (0 : E2) 1) volume :=
      (hcontF.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
    have hdim : Module.finrank ℝ E2 - 1 = 1 := by simp
    rw [hdim, ← unitCircleMeasure_def]
    have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ 1 • ∫ u, radialConeExt φ (s • (u : E2)) ∂unitCircleMeasure =
          s ^ 2 * ∫ u, φ u ∂unitCircleMeasure := fun s hs ↦ by
      simp_rw [pow_one, radialConeExt_smul_sphere φ hs.1.le, integral_const_mul, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hsq_int]
  have hball_complex : ∫ x in Metric.ball (0 : E2) 1, radialConeExt φ x =
      (1 / 3 : ℝ) * ∫ u, φ u ∂(Measure.map InnerProductSpace.polarUnitSphere
        (volume.restrict (Ioc (-Real.pi) Real.pi))) := by
    let fC : ℂ → ℝ := fun z ↦ radialConeExt φ (InnerProductSpace.planarToComplexLI.symm z)
    have hfC : Continuous fC := hcontF.comp InnerProductSpace.planarToComplexLI.symm.continuous
    have hmp := InnerProductSpace.planarToComplexLI.symm.measurePreserving
    have hpre : InnerProductSpace.planarToComplexLI.symm ⁻¹' Metric.ball (0 : E2) 1 =
        Metric.ball (0 : ℂ) 1 := by ext z; simp
    have htrans : ∫ x in Metric.ball (0 : E2) 1, radialConeExt φ x =
        ∫ z in Metric.ball (0 : ℂ) 1, fC z := by
      rw [← hmp.setIntegral_preimage_emb
        InnerProductSpace.planarToComplexLI.symm.toMeasurableEquiv.measurableEmbedding, hpre]
    have hae_ball : (Metric.ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] Metric.closedBall (0 : ℂ) 1 :=
      ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
        (Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : ℂ) 1).le
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
    have hann_set : Metric.closedBall (0 : ℂ) 1 = {z : ℂ | (0 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    have hcircle (r θ : ℝ) :
        InnerProductSpace.planarToComplexLI.symm (circleMap 0 r θ) =
          r • (InnerProductSpace.polarUnitSphere θ : E2) := by
      apply InnerProductSpace.planarToComplexLI.injective
      rw [InnerProductSpace.planarToComplexLI.apply_symm_apply,
        InnerProductSpace.coe_planarToComplexLI, InnerProductSpace.planarToComplex_smul,
        InnerProductSpace.coe_polarUnitSphere, InnerProductSpace.planarToComplex_polarUnitVec,
        circleMap_zero]
    rw [htrans, setIntegral_congr_set hae_ball, hann_set,
      TauCeti.integral_annulus_eq_integral_circleMap le_rfl zero_le_one hfC.continuousOn]
    have hrad_congr : ∫ r in (0 : ℝ)..1, r • ∫ θ in -Real.pi..Real.pi, fC (circleMap 0 r θ) =
        ∫ r in (0 : ℝ)..1,
          r ^ 2 * (∫ θ in -Real.pi..Real.pi, φ (InnerProductSpace.polarUnitSphere θ)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hr
      have hθ_eq (θ : ℝ) : fC (circleMap 0 r θ) =
          r * φ (InnerProductSpace.polarUnitSphere θ) := by
        dsimp only [fC]; rw [hcircle, radialConeExt_smul_sphere φ hr.1.le]
      simp_rw [hθ_eq, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    rw [hrad_congr, intervalIntegral.integral_mul_const, hsq_int,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_map InnerProductSpace.continuous_polarUnitSphere.aemeasurable
        φ.continuous.aestronglyMeasurable]
  linarith

private theorem map_polarUnitSphere_restrict_Ioc_eq_map_addCircle (a : ℝ) :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc a (a + 2 * Real.pi))) =
      Measure.map InnerProductSpace.polarAddCircleHomeomorph
        (volume : Measure (AddCircle (2 * Real.pi))) := by
  have hcomp : InnerProductSpace.polarUnitSphere =
      InnerProductSpace.polarAddCircleHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    funext fun θ ↦ (InnerProductSpace.polarAddCircleHomeomorph_coe θ).symm
  rw [hcomp, ← Measure.map_map InnerProductSpace.polarAddCircleHomeomorph.continuous.measurable
    AddCircle.measurable_mk', (AddCircle.measurePreserving_mk (2 * Real.pi) a).map_eq]

/-- Pushforward of `(2π) • AddCircle.haarAddCircle` on `AddCircle (2π)` under
`polarAddCircleHomeomorph` equals `unitCircleMeasure`. -/
theorem map_polarAddCircleHomeomorph_haarAddCircle :
    Measure.map InnerProductSpace.polarAddCircleHomeomorph
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) = unitCircleMeasure := by
  rw [← AddCircle.volume_eq_smul_haarAddCircle,
    ← map_polarUnitSphere_restrict_Ioc_eq_map_addCircle (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring, map_polarUnitSphere_restrict_Ioc_neg_pi_pi]

/-- `polarAddCircleHomeomorph` is measure-preserving from `(2π) • AddCircle.haarAddCircle` to
`unitCircleMeasure`. -/
theorem measurePreserving_polarAddCircleHomeomorph :
    MeasurePreserving InnerProductSpace.polarAddCircleHomeomorph
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) unitCircleMeasure :=
  ⟨InnerProductSpace.polarAddCircleHomeomorph.continuous.measurable,
    map_polarAddCircleHomeomorph_haarAddCircle⟩

/-- `polarAddCircleHomeomorph.symm` is measure-preserving from `unitCircleMeasure` to
`(2π) • AddCircle.haarAddCircle`. -/
theorem measurePreserving_polarAddCircleHomeomorph_symm :
    MeasurePreserving InnerProductSpace.polarAddCircleHomeomorph.symm
      unitCircleMeasure (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) :=
  (show MeasurePreserving InnerProductSpace.polarAddCircleHomeomorph.toMeasurableEquiv
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) unitCircleMeasure from
    ⟨InnerProductSpace.polarAddCircleHomeomorph.toMeasurableEquiv.measurable,
      map_polarAddCircleHomeomorph_haarAddCircle⟩).symm

/-- Pushforward of Lebesgue measure on `(a, a + 2π]` under `polarUnitSphere` equals
`unitCircleMeasure` for every `a : ℝ`. -/
theorem map_polarUnitSphere_restrict_Ioc (a : ℝ) :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc a (a + 2 * Real.pi))) =
      unitCircleMeasure := by
  rw [map_polarUnitSphere_restrict_Ioc_eq_map_addCircle a,
    AddCircle.volume_eq_smul_haarAddCircle, map_polarAddCircleHomeomorph_haarAddCircle]

/-- Pushforward of Lebesgue measure on `(0, 2π]` under `polarUnitSphere` equals
`unitCircleMeasure`. -/
theorem map_polarUnitSphere_restrict_Ioc_zero_two_pi :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc 0 (2 * Real.pi))) =
      unitCircleMeasure := by simpa using map_polarUnitSphere_restrict_Ioc 0

/-- Total arc-length measure of the planar unit circle `S¹` in `ℝ≥0∞` equals `2π`. -/
@[simp, grind =]
theorem unitCircleMeasure_univ :
    unitCircleMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [← map_polarUnitSphere_restrict_Ioc_zero_two_pi,
    Measure.map_apply InnerProductSpace.continuous_polarUnitSphere.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]

/-- Total real-valued arc-length measure of the planar unit circle `S¹` equals `2π`. -/
@[simp, grind =]
theorem unitCircleMeasure_real_univ : unitCircleMeasure.real Set.univ = 2 * Real.pi := by
  rw [Measure.real, unitCircleMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Integrating any Banach-valued function over `unitCircleMeasure` reduces to the interval
integral over `a .. a + 2π` along `polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in a..a + 2 * Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  let e := InnerProductSpace.polarAddCircleHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (AddCircle (2 * Real.pi))) = unitCircleMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; exact map_polarAddCircleHomeomorph_haarAddCircle
  rw [← hmap, e.measurableEmbedding.integral_map]
  change ∫ b : AddCircle (2 * Real.pi), f (InnerProductSpace.polarAddCircleHomeomorph b) = _
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) a]
  simp only [InnerProductSpace.polarAddCircleHomeomorph_coe]

/-- Integrating over `unitCircleMeasure` equals the interval integral over `-π .. π` along
`polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in -Real.pi..Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  have h := integral_unitCircleMeasure_eq_intervalIntegral (-Real.pi) f
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h

/-- Integrating over `unitCircleMeasure` equals the interval integral over `0 .. 2π` along
`polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  simpa using integral_unitCircleMeasure_eq_intervalIntegral 0 f

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`a .. a + 2π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi {E : Type*}
    [NormedAddCommGroup E] (a : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume a
        (a + 2 * Real.pi) := by
  let eIoc : Ioc a (a + 2 * Real.pi) ≃ᵐ S1 :=
    (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm.trans
      InnerProductSpace.polarAddCircleHomeomorph.toMeasurableEquiv
  have hmap_sub : Measure.map (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm
      (Measure.comap Subtype.val volume) = (volume : Measure (AddCircle (2 * Real.pi))) := by
    have heq : ⇑(AddCircle.measurableEquivIoc (2 * Real.pi) a) =
        AddCircle.equivIoc (2 * Real.pi) a := rfl
    have hmp' : MeasurePreserving (AddCircle.measurableEquivIoc (2 * Real.pi) a)
        volume (Measure.comap Subtype.val volume) := by
      rw [heq]; exact AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := a)
    exact hmp'.symm.map_eq
  have hmap_e : Measure.map eIoc (Measure.comap Subtype.val volume) = unitCircleMeasure := by
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map
      InnerProductSpace.polarAddCircleHomeomorph.toMeasurableEquiv.measurable
      (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm.measurable, hmap_sub,
      AddCircle.volume_eq_smul_haarAddCircle]
    exact map_polarAddCircleHomeomorph_haarAddCircle
  rw [← hmap_e, eIoc.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
    integrableOn_iff_comap_subtypeVal measurableSet_Ioc]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  change f (InnerProductSpace.polarAddCircleHomeomorph (x.1 : AddCircle (2 * Real.pi))) =
    f (InnerProductSpace.polarUnitSphere x.1)
  rw [InnerProductSpace.polarAddCircleHomeomorph_coe]

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`-π .. π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume
        (-Real.pi) Real.pi := by
  have h := integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi (-Real.pi) (f := f)
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`0 .. 2π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable_zero_two_pi {E : Type*}
    [NormedAddCommGroup E] {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume
        0 (2 * Real.pi) := by
  simpa using integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi 0 (f := f)

/-- Antipodal negation `u ↦ -u` on `S¹` preserves `unitCircleMeasure`. -/
theorem measurePreserving_neg_unitCircleMeasure :
    MeasurePreserving Neg.neg unitCircleMeasure unitCircleMeasure := by
  let f : E2 ≃ₗᵢ[ℝ] E2 := LinearIsometryEquiv.neg ℝ
  have hmap := f.map_toSphere (volume : Measure E2)
  rw [f.measurePreserving.map_eq, ← unitCircleMeasure_def] at hmap
  have hfun : (Subtype.map f fun x hx ↦ by simpa using hx : S1 → S1) = Neg.neg := by ext u i; rfl
  rw [hfun] at hmap
  exact ⟨continuous_neg.measurable, hmap⟩

/-! ### 3. Planar Angular Modes and Phase-Modulated Circle Fourier Modes -/

/-- Normalized `m`-th angular Fourier mode `x ↦ exp (I * m * planarArg x) / √(2π)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarAngularMode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ)) /
    Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `MeasureTheory.planarAngularMode`. -/
theorem planarAngularMode_def (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode m x =
      Complex.exp (Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ)) /
        Real.sqrt (2 * Real.pi) := by rfl

/-- Borel measurability of `planarAngularMode m`. -/
@[fun_prop]
theorem measurable_planarAngularMode (m : ℤ) : Measurable (planarAngularMode m) := by
  rw [funext (planarAngularMode_def m)]
  exact (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      InnerProductSpace.measurable_planarArg))).div_const _

/-- Positive radial scaling leaves `planarAngularMode m` invariant. -/
theorem planarAngularMode_smul_of_pos (m : ℤ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode m (r • x) = planarAngularMode m x := by
  rw [planarAngularMode_def, InnerProductSpace.planarArg_smul_of_pos hr, planarAngularMode_def]

/-- Norm of `planarAngularMode m x` equals `(√(2π))⁻¹` for every `x` in the plane. -/
@[simp, grind =]
theorem norm_planarAngularMode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarAngularMode m x‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [planarAngularMode_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ) =
      (((m : ℝ) * InnerProductSpace.planarArg x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_div]

/-- Conjugating `planarAngularMode m` negates the angular frequency `m`. -/
theorem planarAngularMode_neg_mode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode (-m) x = conj (planarAngularMode m x) := by
  rw [planarAngularMode_def, planarAngularMode_def, map_div₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2; simp [Int.cast_neg]

/-- Normalized `m`-th Fourier mode `u ↦ exp (I * m * planarArg u) / √(2π)` on the planar unit
circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def circleFourierFun (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  planarAngularMode m (u : EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `MeasureTheory.circleFourierFun`. -/
theorem circleFourierFun_def (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m u = planarAngularMode m (u : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- On `S¹`, `circleFourierFun m u` agrees everywhere with the integer power
`(planarToComplex u) ^ m / √(2π)` without any branch-cut discontinuity. -/
theorem circleFourierFun_eq_zpow (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m u =
      (InnerProductSpace.planarToComplex (u : EuclideanSpace ℝ (Fin 2))) ^ m /
        Real.sqrt (2 * Real.pi) := by
  rw [circleFourierFun_def, planarAngularMode_def, InnerProductSpace.planarArg_def]
  set z : ℂ := InnerProductSpace.planarToComplex (u : E2)
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_norm, Complex.ofReal_one, one_mul] at h
  rw [show Complex.I * (m : ℂ) * (Complex.arg z : ℂ) =
    (m : ℂ) * ((Complex.arg z : ℂ) * Complex.I) by ring, Complex.exp_int_mul, hexp]

/-- Continuity of `circleFourierFun m` on the planar unit circle `S¹`. -/
@[fun_prop] theorem continuous_circleFourierFun (m : ℤ) : Continuous (circleFourierFun m) := by
  rw [funext (circleFourierFun_eq_zpow m)]
  have hcont : Continuous (fun u : S1 ↦ InnerProductSpace.planarToComplex (u : E2)) :=
    InnerProductSpace.continuous_planarToComplex.comp continuous_subtype_val
  refine (hcont.zpow₀ m fun u ↦ Or.inl fun hu ↦ ?_).div_const _
  have h1 : ‖InnerProductSpace.planarToComplex (u : E2)‖ = 1 := by simp
  simp [hu] at h1

/-- Evaluates `circleFourierFun m` at `polarUnitSphere θ` for every real angle `θ : ℝ`. -/
@[simp, grind =] theorem circleFourierFun_polarUnitSphere (m : ℤ) (θ : ℝ) :
    circleFourierFun m (InnerProductSpace.polarUnitSphere θ) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / Real.sqrt (2 * Real.pi) := by
  rw [circleFourierFun_eq_zpow, InnerProductSpace.coe_polarUnitSphere,
    InnerProductSpace.planarToComplex_polarUnitVec, ← Complex.exp_int_mul]
  congr 2; ring

/-- Negating the frequency index `m` conjugates `circleFourierFun m`. -/
theorem circleFourierFun_neg_mode (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun (-m) u = conj (circleFourierFun m u) := planarAngularMode_neg_mode m (u : E2)

/-- Antipodal parity of `circleFourierFun m` on `S¹`: `e_m(-u) = (-1)^m e_m(u)`. -/
theorem circleFourierFun_antipodal (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m (-u) = (-1 : ℂ) ^ m * circleFourierFun m u := by
  rw [circleFourierFun_eq_zpow, circleFourierFun_eq_zpow]
  have hneg : InnerProductSpace.planarToComplex ((-u : S1) : E2) =
      (-1 : ℂ) * InnerProductSpace.planarToComplex (u : E2) := by simp
  rw [hneg, mul_zpow, mul_div_assoc]

/-- Pointwise modulus of `circleFourierFun m` on `S¹` equals `(√(2π))⁻¹`. -/
@[simp, grind =] theorem norm_circleFourierFun (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖circleFourierFun m u‖ = (Real.sqrt (2 * Real.pi))⁻¹ := norm_planarAngularMode m (u : E2)

/-- The zero-frequency mode `circleFourierFun 0` is the constant `(√(2π))⁻¹`. -/
@[simp, grind =] theorem circleFourierFun_zero
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun 0 u = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) := by
  rw [circleFourierFun_eq_zpow, zpow_zero, one_div, Complex.ofReal_inv]

/-- Phase-modulated `m`-th Fourier mode `u ↦ exp (-I * κ * ⟪c, u⟫) * circleFourierFun m u` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
    circleFourierFun m u

/-- Definitional unfolding of `MeasureTheory.modulatedCircleFourierFun`. -/
theorem modulatedCircleFourierFun_def (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ c m u =
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
        circleFourierFun m u := by rfl

@[simp, grind =] theorem modulatedCircleFourierFun_zero_wavenumber (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun 0 c m u = circleFourierFun m u := by
  simp [modulatedCircleFourierFun_def]

@[simp, grind =] theorem modulatedCircleFourierFun_zero_center (κ : ℝ) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ 0 m u = circleFourierFun m u := by
  simp [modulatedCircleFourierFun_def]

/-- Continuity of `modulatedCircleFourierFun κ c m` on `S¹`. -/
@[fun_prop] theorem continuous_modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) : Continuous (modulatedCircleFourierFun κ c m) := by
  rw [funext (modulatedCircleFourierFun_def κ c m)]
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtype_val)))).mul (continuous_circleFourierFun m)

/-- Antipodal transformation of `modulatedCircleFourierFun`: negating the direction `u` flips the
center `c` to `-c` and multiplies by `(-1)^m`. -/
theorem modulatedCircleFourierFun_antipodal (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ c m (-u) =
      (-1 : ℂ) ^ m * modulatedCircleFourierFun κ (-c) m u := by
  rw [modulatedCircleFourierFun_def, modulatedCircleFourierFun_def, circleFourierFun_antipodal]
  have hinner : ⟪c, ((-u : S1) : E2)⟫_ℝ = ⟪-c, (u : E2)⟫_ℝ := by simp
  rw [hinner]; ring

/-- Pointwise modulus of `modulatedCircleFourierFun κ c m` on `S¹` equals `(√(2π))⁻¹`. -/
@[simp, grind =] theorem norm_modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖modulatedCircleFourierFun κ c m u‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [modulatedCircleFourierFun_def, norm_mul, norm_circleFourierFun,
    show -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) =
      ((-κ * ⟪c, (u : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 4. Orthonormal Hilbert Bases of `L²(S¹)` -/

private lemma map_hilbertBasis_apply {ι 𝕜 G₁ G₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    (b : HilbertBasis ι 𝕜 G₁) (U : G₁ ≃ₗᵢ[𝕜] G₂) (i : ι) :
    HilbertBasis.ofRepr (U.symm.trans b.repr) i = U (b i) := by
  classical
  change U (b.repr.symm (lp.single 2 i (1 : 𝕜))) = U (b i)
  rw [b.repr_symm_single]

private lemma ae_eq_smul_haarAddCircle_iff {α : Type*} {f g : AddCircle (2 * Real.pi) → α} :
    f =ᵐ[ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle] g ↔
      f =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] g := by
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  simp only [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

private lemma memLp_unitCircle_of_haarAddCircle
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    MemLp (fun u ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      f (InnerProductSpace.polarAddCircleHomeomorph.symm u)) 2 unitCircleMeasure := by
  have hvol : MemLp f 2 (volume : Measure (AddCircle (2 * Real.pi))) := hf.of_haarAddCircle
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hvol
  exact (hvol.comp_measurePreserving measurePreserving_polarAddCircleHomeomorph_symm).const_mul _

private lemma memLp_haarAddCircle_of_unitCircle {g : S1 → ℂ} (hg : MemLp g 2 unitCircleMeasure) :
    MemLp (fun θ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
      g (InnerProductSpace.polarAddCircleHomeomorph θ)) 2 AddCircle.haarAddCircle := by
  have hcomp := (hg.comp_measurePreserving measurePreserving_polarAddCircleHomeomorph).const_mul
    (Real.sqrt (2 * Real.pi) : ℂ)
  rw [← AddCircle.volume_eq_smul_haarAddCircle] at hcomp
  exact hcomp.haarAddCircle

private def addCircleL2LinearEquiv :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toFun f := (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _
  invFun g := (memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).toLp _
  map_add' f₁ f₂ := by
    apply Lp.ext
    have hcomp := measurePreserving_polarAddCircleHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr (Lp.coeFn_add f₁ f₂))
    filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      Lp.coeFn_add (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₁)).toLp
        (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₂)).toLp,
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₁)).coeFn_toLp,
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₂)).coeFn_toLp, hcomp] with u hs ha h₁ h₂ hc
    dsimp only [Function.comp_def, Pi.add_apply] at ha hc ⊢
    rw [hs, ha, h₁, h₂, hc, mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hcomp := measurePreserving_polarAddCircleHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr (Lp.coeFn_smul c f))
    filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _),
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp, hcomp] with u hcs hs hf hc
    dsimp only [RingHom.id_apply, Function.comp_def, Pi.smul_apply, smul_eq_mul] at hs hc ⊢
    rw [hcs, hs, hf, hc]; ring
  left_inv f := by
    apply Lp.ext
    have h₁ := (memLp_haarAddCircle_of_unitCircle
      (Lp.memLp ((memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _))).coeFn_toLp
    have h₂ := ae_eq_smul_haarAddCircle_iff.mp
      (measurePreserving_polarAddCircleHomeomorph.quasiMeasurePreserving.ae_eq_comp
        (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp)
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [h₁, h₂] with θ ha hb
    dsimp only [Function.comp_def] at hb
    rw [InnerProductSpace.polarAddCircleHomeomorph.symm_apply_apply] at hb
    rw [ha, hb, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  right_inv g := by
    apply Lp.ext
    have h₁ := (memLp_unitCircle_of_haarAddCircle
      (Lp.memLp ((memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).toLp _))).coeFn_toLp
    have h₂ := measurePreserving_polarAddCircleHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr
        (memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).coeFn_toLp)
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [h₁, h₂] with u ha hb
    dsimp only [Function.comp_def] at hb
    rw [InnerProductSpace.polarAddCircleHomeomorph.apply_symm_apply] at hb
    rw [ha, hb, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Unitary `LinearIsometryEquiv` transporting `Lp ℂ 2 (AddCircle.haarAddCircle (T := 2π))` onto
`Lp ℂ 2 unitCircleMeasure` via pullback along `polarAddCircleHomeomorph.symm` and scaling by
`(√(2π))⁻¹`. -/
def addCircleL2ToUnitCircleL2 :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗᵢ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toLinearEquiv := addCircleL2LinearEquiv
  norm_map' f := by
    change ‖addCircleL2LinearEquiv f‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg f),
      norm_sq_eq_re_inner (𝕜 := ℂ) (addCircleL2LinearEquiv f), norm_sq_eq_re_inner (𝕜 := ℂ) f]
    congr 1; rw [L2.inner_def, L2.inner_def]
    have hcongr : ∫ u, ⟪(addCircleL2LinearEquiv f) u, (addCircleL2LinearEquiv f) u⟫_ℂ
        ∂unitCircleMeasure =
        ∫ u, (2 * Real.pi : ℂ)⁻¹ *
          ⟪f (InnerProductSpace.polarAddCircleHomeomorph.symm u),
            f (InnerProductSpace.polarAddCircleHomeomorph.symm u)⟫_ℂ ∂unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp] with u hu
      have hu' : (addCircleL2LinearEquiv f) u = ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          f (InnerProductSpace.polarAddCircleHomeomorph.symm u) := hu
      have hsq : ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) =
          (2 * Real.pi : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]; push_cast; rfl
      rw [hu']
      simp only [RCLike.inner_apply, map_mul, Complex.conj_inv, Complex.conj_ofReal]
      calc ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              f (InnerProductSpace.polarAddCircleHomeomorph.symm u)) *
            ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              conj (f (InnerProductSpace.polarAddCircleHomeomorph.symm u)))
          = ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
              (f (InnerProductSpace.polarAddCircleHomeomorph.symm u) *
                conj (f (InnerProductSpace.polarAddCircleHomeomorph.symm u))) := by ring
        _ = (2 * Real.pi : ℂ)⁻¹ *
              (f (InnerProductSpace.polarAddCircleHomeomorph.symm u) *
                conj (f (InnerProductSpace.polarAddCircleHomeomorph.symm u))) := by rw [hsq]
    have hint_comp := measurePreserving_polarAddCircleHomeomorph_symm.integral_comp
      InnerProductSpace.polarAddCircleHomeomorph.symm.toMeasurableEquiv.measurableEmbedding
      (fun θ ↦ ⟪f θ, f θ⟫_ℂ)
    rw [hcongr, integral_const_mul, hint_comp,
      ← AddCircle.volume_eq_smul_haarAddCircle, AddCircle.integral_haarAddCircle,
      Complex.real_smul]
    push_cast; ring

/-- Standard orthonormal Fourier basis `(e_m)_{m ∈ ℤ}` of `L²(S¹)`, transported from
`fourierBasis` on `AddCircle (2π)` via `addCircleL2ToUnitCircleL2`. -/
def circleFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 unitCircleMeasure) :=
  HilbertBasis.ofRepr (addCircleL2ToUnitCircleL2.symm.trans fourierBasis.repr)

/-- Definitional unfolding of `MeasureTheory.circleFourierBasis`. -/
theorem circleFourierBasis_def :
    circleFourierBasis =
      HilbertBasis.ofRepr (addCircleL2ToUnitCircleL2.symm.trans fourierBasis.repr) := by rfl

/-- Almost-everywhere evaluation of `circleFourierBasis m` as `circleFourierFun m`. -/
theorem coeFn_circleFourierBasis (m : ℤ) :
    ⇑(circleFourierBasis m) =ᵐ[unitCircleMeasure] circleFourierFun m := by
  rw [circleFourierBasis_def, map_hilbertBasis_apply]
  have h₁ := (memLp_unitCircle_of_haarAddCircle
    (Lp.memLp (fourierBasis (T := 2 * Real.pi) m))).coeFn_toLp
  have hfb : ⇑(fourierBasis (T := 2 * Real.pi) m) =ᵐ[AddCircle.haarAddCircle]
      fourier (T := 2 * Real.pi) m := by
    simpa only [coe_fourierBasis] using coeFn_fourierLp (T := 2 * Real.pi) 2 m
  have h₂ := measurePreserving_polarAddCircleHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
    (ae_eq_smul_haarAddCircle_iff.mpr hfb)
  filter_upwards [h₁, h₂] with u ha hb
  dsimp only [Function.comp_def] at hb
  have ha' : (addCircleL2ToUnitCircleL2 (fourierBasis m)) u =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (fourierBasis (T := 2 * Real.pi) m) (InnerProductSpace.polarAddCircleHomeomorph.symm u) :=
    ha
  rw [ha', hb, InnerProductSpace.polarAddCircleHomeomorph_symm_apply, fourier_coe_apply,
    circleFourierFun_def, planarAngularMode_def, div_eq_mul_inv, mul_comm]
  congr 2; push_cast; field_simp [Real.two_pi_pos.ne']

/-- Fourier coefficient formula for `circleFourierBasis.repr`. -/
theorem circleFourierBasis_repr_apply (f : Lp ℂ 2 unitCircleMeasure) (m : ℤ) :
    circleFourierBasis.repr f m = ∫ u, conj (circleFourierFun m u) * f u ∂unitCircleMeasure := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  exact integral_congr_ae ((coeFn_circleFourierBasis m).mono fun _ hu ↦ by simp [hu, mul_comm])

private def phaseModulationFun (κ : ℝ) (c : E2) (u : S1) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ))

private lemma continuous_phaseModulationFun (κ : ℝ) (c : E2) :
    Continuous (phaseModulationFun κ c) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtype_val)))

private lemma norm_phaseModulationFun (κ : ℝ) (c : E2) (u : S1) :
    ‖phaseModulationFun κ c u‖ = 1 := by
  rw [phaseModulationFun, show -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) =
    ((-κ * ⟪c, (u : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma phaseModulationFun_mul_neg (κ : ℝ) (c : E2) (u : S1) :
    phaseModulationFun (-κ) c u * phaseModulationFun κ c u = 1 := by
  rw [phaseModulationFun, phaseModulationFun, ← Complex.exp_add]
  have h0 : -Complex.I * ((-κ : ℝ) : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) +
      -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

private lemma memLp_phaseModulation_mul (κ : ℝ) (c : E2) {f : S1 → ℂ}
    (hf : MemLp f 2 unitCircleMeasure) :
    MemLp (fun u ↦ phaseModulationFun κ c u * f u) 2 unitCircleMeasure :=
  hf.norm.mono'
    ((continuous_phaseModulationFun κ c).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp [norm_phaseModulationFun])

private def phaseModulationLinearEquiv (κ : ℝ) (c : E2) :
    Lp ℂ 2 unitCircleMeasure ≃ₗ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toFun f := (memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _
  invFun g := (memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).toLp _
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      Lp.coeFn_add (memLp_phaseModulation_mul κ c (Lp.memLp f₁)).toLp
        (memLp_phaseModulation_mul κ c (Lp.memLp f₂)).toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f₁)).coeFn_toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f₂)).coeFn_toLp,
      Lp.coeFn_add f₁ f₂] with u hsum hadd h₁ h₂ hf
    dsimp only [Pi.add_apply] at hadd hf ⊢; rw [hsum, hadd, h₁, h₂, hf, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (a • f))).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _),
      (memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul a f] with u ha hs hf hfa
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hs hfa ⊢
    rw [ha, hs, hf, hfa]; ring
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul (-κ) c
      (Lp.memLp ((memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _))).coeFn_toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp] with u h₁ h₂
    rw [h₁, h₂, ← mul_assoc, phaseModulationFun_mul_neg, one_mul]
  right_inv g := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c
      (Lp.memLp ((memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).toLp _))).coeFn_toLp,
      (memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).coeFn_toLp] with u h₁ h₂
    rw [h₁, h₂, ← mul_assoc, mul_comm (phaseModulationFun κ c u), phaseModulationFun_mul_neg,
      one_mul]

private def phaseModulationL2Equiv (κ : ℝ) (c : E2) :
    Lp ℂ 2 unitCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toLinearEquiv := phaseModulationLinearEquiv κ c
  norm_map' f := by
    change ‖phaseModulationLinearEquiv κ c f‖ = ‖f‖
    rw [Lp.norm_def (phaseModulationLinearEquiv κ c f), Lp.norm_def f]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp] with u hu
    have hu' : (phaseModulationLinearEquiv κ c f) u = phaseModulationFun κ c u * f u := hu
    rw [hu', norm_mul, norm_phaseModulationFun, one_mul]

/-- Phase-modulated orthonormal Fourier basis `(e^c_m)_{m ∈ ℤ}` of `L²(S¹)`. -/
def modulatedCircleFourierBasis (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 unitCircleMeasure) :=
  HilbertBasis.ofRepr ((phaseModulationL2Equiv κ c).symm.trans circleFourierBasis.repr)

/-- Almost-everywhere evaluation of `modulatedCircleFourierBasis κ c m` as
`modulatedCircleFourierFun κ c m`. -/
theorem coeFn_modulatedCircleFourierBasis (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    ⇑(modulatedCircleFourierBasis κ c m) =ᵐ[unitCircleMeasure]
      modulatedCircleFourierFun κ c m := by
  rw [modulatedCircleFourierBasis, map_hilbertBasis_apply]
  filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (circleFourierBasis m))).coeFn_toLp,
    coeFn_circleFourierBasis m] with u h₁ h₂
  have h₁' : (phaseModulationL2Equiv κ c (circleFourierBasis m)) u =
      phaseModulationFun κ c u * (circleFourierBasis m) u := h₁
  rw [h₁', h₂, modulatedCircleFourierFun_def, phaseModulationFun]

/-- Expansion coefficient formula for `modulatedCircleFourierBasis κ c`. -/
theorem modulatedCircleFourierBasis_repr_apply (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (f : Lp ℂ 2 unitCircleMeasure) (m : ℤ) :
    (modulatedCircleFourierBasis κ c).repr f m =
      ∫ u, conj (modulatedCircleFourierFun κ c m u) * f u ∂unitCircleMeasure := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  exact integral_congr_ae ((coeFn_modulatedCircleFourierBasis κ c m).mono fun _ hu ↦
    by simp [hu, mul_comm])

/-- Positive benchmark: `circleFourierBasis 0` in `L²(S¹)` has unit `L²` norm and equals
`(√(2π))⁻¹` almost everywhere. -/
theorem norm_circleFourierBasis_zero :
    ‖circleFourierBasis 0‖ = 1 ∧
      (∀ᵐ u ∂unitCircleMeasure, circleFourierBasis 0 u = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)) :=
  ⟨circleFourierBasis.orthonormal.1 0,
    (coeFn_circleFourierBasis 0).mono fun _ hu ↦ hu.trans (circleFourierFun_zero _)⟩

end MeasureTheory
