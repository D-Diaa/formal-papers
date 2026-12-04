/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.MagneticSchrodinger.RadialLaguerre
public import PaperLib.Analysis.MagneticSchrodinger.TransverseGauge

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Gradient

/-!
# Polar Magnetic Energy Identities and Aharonov–Bohm Hardy Inequality

Develops the polar-coordinate decomposition of the planar magnetic Dirichlet form in the
transverse gauge on `EuclideanSpace ℝ (Fin 2)` and derives the Aharonov–Bohm magnetic Hardy
inequality for compactly supported `C¹` test functions vanishing near the origin.

## Main declarations

* `MagneticSchrodinger.polarPoint2_eq_polarPoint`: compatibility lemma identifying `polarPoint2`
  from `RadialLaguerre` with `polarPoint` from `TransverseGauge`.
* `MagneticSchrodinger.polar_magnetic_gradient_norm_sq`,
  `MagneticSchrodinger.polar_magnetic_fderiv_norm_sq`: pointwise polar decomposition of the
  squared magnetic gradient `‖∇(Re f)(x) + (Im f)(x) • v‖² + ‖∇(Im f)(x) - (Re f)(x) • v‖²`
  at `x = polarPoint r θ` (`r > 0`) for any transverse vector
  `v = (α / r) • rotVec (polarPoint 1 θ)`.
* `MagneticSchrodinger.magneticEnergy_ofContDiffCompactSupport_eq_integral`: classical integral
  formula for `magneticEnergy A (ComplexW12.ofContDiffCompactSupport hf hfs)`.
* `MagneticSchrodinger.magneticEnergy_ofContDiffCompactSupport_eq_polar`,
  `MagneticSchrodinger.magneticEnergy_rescaled_ofContDiffCompactSupport_eq_polar`,
  `MagneticSchrodinger.magneticEnergy_aharonovBohm_ofContDiffCompactSupport_eq_polar`: integrated
  polar magnetic energy identities for `transversePotential B`, `rescaledPotential B s`, and
  `aharonovBohmPotential B`.
* `MagneticSchrodinger.aharonovBohm_hardy_ofContDiffCompactSupport`: Aharonov–Bohm magnetic Hardy
  inequality `fluxDist B ^ 2 * ∫ ‖f x‖² / ‖x‖² ≤ magneticEnergy (aharonovBohmPotential B) u` for
  `f ∈ C¹_c(ℝ² \ {0})`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MagneticSchrodinger

open PaperLib.MeasureTheory.Integral
  (polarPoint2 polarPoint2_def continuous_polarPoint2 integral_euclideanTwo_eq_polar)

/-! ### Section 1: Polar Coordinate Compatibility and Pointwise Polar Magnetic Gradient -/

/-- `polarPoint2` (`RadialLaguerre`) and `polarPoint` (`TransverseGauge`) agree identically. -/
theorem polarPoint2_eq_polarPoint (r θ : ℝ) : polarPoint2 r θ = polarPoint r θ := by
  rw [polarPoint2_def, polarPoint_def]

private theorem ae_of_ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂μ.restrict (⊤ : Opens E), p x) :
    ∀ᵐ x ∂μ, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private theorem setIntegral_top_eq {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {f : E → F} :
    ∫ x in ((⊤ : Opens E) : Set E), f x ∂μ = ∫ x, f x ∂μ := by
  rw [Opens.coe_top, setIntegral_univ]

private theorem hasDerivAt_polarPoint_radius (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ polarPoint ρ θ) (polarPoint 1 θ) r := by
  have hlin : (fun ρ : ℝ ↦ polarPoint ρ θ) = fun ρ ↦ ρ • polarPoint 1 θ := by
    ext ρ; rw [smul_polarPoint, mul_one]
  rw [hlin]
  simpa using (hasDerivAt_id r).smul_const (polarPoint 1 θ)

private theorem hasDerivAt_polarPoint_angle (r θ : ℝ) :
    HasDerivAt (fun τ ↦ polarPoint r τ) (r • rotVec (polarPoint 1 θ)) θ := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hcoord : HasDerivAt (fun τ : ℝ ↦ ![r * Real.cos τ, r * Real.sin τ])
      ![-(r * Real.sin θ), r * Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
    · simpa using (Real.hasDerivAt_sin θ).const_mul r
  have hcomp := L.hasFDerivAt.comp_hasDerivAt θ hcoord
  have hfun : L ∘ (fun τ : ℝ ↦ ![r * Real.cos τ, r * Real.sin τ]) = fun τ ↦ polarPoint r τ := by
    ext τ i; fin_cases i <;> rfl
  have hval : L ![-(r * Real.sin θ), r * Real.cos θ] = r • rotVec (polarPoint 1 θ) := by
    ext i; fin_cases i <;> simp [L]
  rwa [hfun, hval] at hcomp

private theorem pythagoras_polar_frame (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = ⟪v, polarPoint 1 θ⟫_ℝ ^ 2 + ⟪v, rotVec (polarPoint 1 θ)⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [polarPoint_apply_zero, polarPoint_apply_one, rotVec_apply_zero, rotVec_apply_one,
    one_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * (Real.cos_sq_add_sin_sq θ).symm

/-- **Pointwise Polar Magnetic Gradient Identity**:
For any `f : EuclideanSpace ℝ (Fin 2) → ℂ` differentiable at `x = polarPoint r θ` (`r > 0`) and
any vector `v = (α / r) • rotVec (polarPoint 1 θ)`, the squared Euclidean norm of `(∇ - i v) f(x)`
splits orthogonally into radial and magnetic angular derivatives:
`‖∇(Re f)(x) + (Im f)(x) • v‖² + ‖∇(Im f)(x) - (Re f)(x) • v‖² =`
`‖∂_r (f ∘ polarPoint · θ)(r)‖² + r⁻² ‖∂_θ (f ∘ polarPoint r)(θ) - i α f(x)‖²`. -/
theorem polar_magnetic_gradient_norm_sq {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (θ α : ℝ) (hf : DifferentiableAt ℝ f (polarPoint r θ)) :
    ‖∇ (fun y ↦ (f y).re) (polarPoint r θ) +
        (f (polarPoint r θ)).im • ((α / r) • rotVec (polarPoint 1 θ))‖ ^ 2 +
      ‖∇ (fun y ↦ (f y).im) (polarPoint r θ) -
        (f (polarPoint r θ)).re • ((α / r) • rotVec (polarPoint 1 θ))‖ ^ 2 =
      ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
        r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
          Complex.I * (α : ℂ) * f (polarPoint r θ)‖ ^ 2 := by
  set x := polarPoint r θ
  have hdr : HasDerivAt (fun ρ ↦ f (polarPoint ρ θ)) (fderiv ℝ f x (polarPoint 1 θ)) r :=
    hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_radius r θ)
  have hdθ : HasDerivAt (fun τ ↦ f (polarPoint r τ))
      (fderiv ℝ f x (r • rotVec (polarPoint 1 θ))) θ :=
    hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPoint_angle r θ)
  have hfderiv_re (w : EuclideanSpace ℝ (Fin 2)) :
      (fderiv ℝ f x w).re = ⟪∇ (fun y ↦ (f y).re) x, w⟫_ℝ := by
    have h1 : fderiv ℝ (fun y ↦ (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
      (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    rw [gradient, InnerProductSpace.toDual_symm_apply, h1]; rfl
  have hfderiv_im (w : EuclideanSpace ℝ (Fin 2)) :
      (fderiv ℝ f x w).im = ⟪∇ (fun y ↦ (f y).im) x, w⟫_ℝ := by
    have h1 : fderiv ℝ (fun y ↦ (f y).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
      (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    rw [gradient, InnerProductSpace.toDual_symm_apply, h1]; rfl
  have he_θ_norm : ⟪rotVec (polarPoint 1 θ), rotVec (polarPoint 1 θ)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotVec, norm_polarPoint zero_le_one, one_pow]
  have horth : ⟪rotVec (polarPoint 1 θ), polarPoint 1 θ⟫_ℝ = 0 := inner_rotVec_self _
  set g₁ := ∇ (fun y ↦ (f y).re) x
  set g₂ := ∇ (fun y ↦ (f y).im) x
  rw [pythagoras_polar_frame θ (g₁ + (f x).im • ((α / r) • rotVec (polarPoint 1 θ))),
    pythagoras_polar_frame θ (g₂ - (f x).re • ((α / r) • rotVec (polarPoint 1 θ))),
    hdr.deriv, hdθ.deriv, map_smul, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, horth, he_θ_norm,
    mul_zero, mul_one, add_zero, sub_zero, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, hfderiv_re, hfderiv_im]
  field_simp [hr.ne']
  ring

/-- `fderiv` formulation of `polar_magnetic_gradient_norm_sq` at `x = polarPoint r θ` (`r > 0`). -/
theorem polar_magnetic_fderiv_norm_sq {f : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℝ} (hr : 0 < r)
    (θ α : ℝ) (hf : DifferentiableAt ℝ f (polarPoint r θ)) :
    ‖fderiv ℝ (Complex.re ∘ f) (polarPoint r θ) +
        (f (polarPoint r θ)).im • ((α / r) • innerSL ℝ (rotVec (polarPoint 1 θ)))‖ ^ 2 +
      ‖fderiv ℝ (Complex.im ∘ f) (polarPoint r θ) -
        (f (polarPoint r θ)).re • ((α / r) • innerSL ℝ (rotVec (polarPoint 1 θ)))‖ ^ 2 =
      ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
        r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
          Complex.I * (α : ℂ) * f (polarPoint r θ)‖ ^ 2 := by
  set x := polarPoint r θ
  let Φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  have h1 : Φ (∇ (fun y ↦ (f y).re) x + (f x).im • ((α / r) • rotVec (polarPoint 1 θ))) =
      fderiv ℝ (Complex.re ∘ f) x + (f x).im • ((α / r) • innerSL ℝ (rotVec (polarPoint 1 θ))) := by
    rw [map_add, map_smul, map_smul, gradient, LinearIsometryEquiv.apply_symm_apply]; rfl
  have h2 : Φ (∇ (fun y ↦ (f y).im) x - (f x).re • ((α / r) • rotVec (polarPoint 1 θ))) =
      fderiv ℝ (Complex.im ∘ f) x - (f x).re • ((α / r) • innerSL ℝ (rotVec (polarPoint 1 θ))) := by
    rw [map_sub, map_smul, map_smul, gradient, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [← h1, ← h2, Φ.norm_map, Φ.norm_map]
  exact polar_magnetic_gradient_norm_sq hr θ α hf

/-! ### Section 2: Polar Coordinate Regularity, Integrability, and Energy Identities -/

/-- The polar coordinate parametrization `(r, θ) ↦ polarPoint r θ` is `C¹`. -/
theorem contDiff_polarPoint : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  let L : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have hcoord : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ![p.1 * Real.cos p.2, p.1 * Real.sin p.2]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
    · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)
  exact L.contDiff.comp hcoord

/-- Joint continuity of the radial derivative `(r, θ) ↦ ∂_r (f (polarPoint · θ))(r)` for `C¹`
planar functions `f`. -/
theorem continuous_deriv_polar_radius {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ f (polarPoint ρ p.2)) p.1) := by
  have hcomp_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f (polarPoint p.1 p.2)) :=
    hf.comp contDiff_polarPoint
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ f (polarPoint ρ p.2)) p.1) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f (polarPoint q.1 q.2)) p (1, 0) := by
    ext ⟨r, θ⟩
    exact ((hcomp_cd.differentiable one_ne_zero (r, θ)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))).deriv
  rw [heq]
  exact (hcomp_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Continuity and uniform boundedness of `rescaledPotential B s` for `B ∈ C_c(ℝ²)`. -/
theorem continuous_and_bounded_rescaledPotential
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (s : ℝ) :
    Continuous (rescaledPotential B s) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖rescaledPotential B s x‖ ≤ M := by
  obtain ⟨⟨C, hC_nn, hC⟩, _⟩ := transversePotential_bounded_and_tendsto_zero hB_cont hB_supp
  refine ⟨?_, Real.exp (s / 2) * C, mul_nonneg (Real.exp_pos _).le hC_nn, fun x ↦ ?_⟩
  · rw [funext (rescaledPotential_def B s)]
    exact (continuous_const (y := Real.exp (s / 2))).smul
      ((continuous_transversePotential hB_cont).comp
        ((continuous_const (y := Real.exp (s / 2))).smul continuous_id))
  · rw [rescaledPotential_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le

private theorem rescaledPotential_polarPoint (B : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    rescaledPotential B s (polarPoint r θ) =
      (polarAlpha B (Real.exp (s / 2) * r) θ / r) • rotVec (polarPoint 1 θ) := by
  have hexp : 0 < Real.exp (s / 2) := Real.exp_pos (s / 2)
  rw [rescaledPotential_def, smul_polarPoint,
    transversePotential_polarPoint B (mul_pos hexp hr) θ, smul_smul]
  congr 1; field_simp [hexp.ne', hr.ne']

private theorem polarAngle_polarPoint_of_mem_Ioo {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    polarAngle (polarPoint r θ) = θ := by
  rw [polarAngle_def, polarPoint_apply_zero, polarPoint_apply_one]
  have hz : ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [hz, mul_comm (r : ℂ), Complex.arg_mul_real hr,
    Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  exact ⟨hθ.1, by linarith [hθ.2]⟩

private theorem aharonovBohmPotential_polarPoint_of_ne_pi {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (hpi : θ ≠ Real.pi) :
    aharonovBohmPotential B (polarPoint r θ) =
      (polarAlphaInf B θ / r) • rotVec (polarPoint 1 θ) := by
  set x := polarPoint r θ
  have hx_norm : ‖x‖ = r := norm_polarPoint hr.le θ
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have hrot : rotVec x = r • rotVec (polarPoint 1 θ) := by
    rw [show x = r • polarPoint 1 θ by rw [smul_polarPoint, mul_one], rotVec_smul]
  have hα : polarAlphaInf B (polarAngle x) = polarAlphaInf B θ := by
    rcases lt_or_gt_of_ne hpi with hlt | hgt
    · rw [polarAngle_polarPoint_of_mem_Ioo hr ⟨by linarith [Real.pi_pos, hθ.1], hlt⟩]
    · have hsub : polarPoint r (θ - 2 * Real.pi) = x := by
        simpa [sub_add_cancel] using (polarPoint_add_two_pi r (θ - 2 * Real.pi)).symm
      have hang : polarAngle x = θ - 2 * Real.pi := by
        rw [← hsub]
        exact polarAngle_polarPoint_of_mem_Ioo hr ⟨by linarith, by linarith [hθ.2]⟩
      rw [hang]
      simpa [sub_add_cancel] using (polarAlphaInf_periodic B (θ - 2 * Real.pi)).symm
  rw [aharonovBohmPotential_def, ite_eq_right hx_ne, hx_norm, hα, hrot, smul_smul]
  congr 1; field_simp [hr.ne']

/-- Classical integral representation of `magneticEnergy A` on `C¹_c(ℝ²; ℂ)`. -/
theorem magneticEnergy_ofContDiffCompactSupport_eq_integral
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    magneticEnergy A (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ x, (‖∇ (fun y ↦ (f y).re) x + (f x).im • A x‖ ^ 2 +
        ‖∇ (fun y ↦ (f y).im) x - (f x).re • A x‖ ^ 2) := by
  let u := ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs
  rw [magneticEnergy_def, setIntegral_top_eq]
  refine integral_congr_ae ?_
  filter_upwards [ComplexW12.toLp_ofContDiffCompactSupport_ae (μ := volume) hf hfs,
    ae_of_ae_restrict_top (ComplexW12.toLp_apply_ae u),
    ComplexW12.reGrad_ofContDiffCompactSupport_ae (μ := volume) hf hfs,
    ComplexW12.imGrad_ofContDiffCompactSupport_ae (μ := volume) hf hfs] with x hval hlp hgr hgi
  have hre_val : TauCeti.W1p.value (ComplexW12.rePart u) x = (f x).re := by
    simpa using congrArg Complex.re (hlp.symm.trans hval)
  have him_val : TauCeti.W1p.value (ComplexW12.imPart u) x = (f x).im := by
    simpa using congrArg Complex.im (hlp.symm.trans hval)
  rw [magneticGradNormSq_def, magGradRe_def, magGradIm_def, hgr, hgi, hre_val, him_val]

/-- Every compactly supported complex function on `ℝ²` has topological support inside some closed
ball `closedBall 0 R` with `0 < R`. -/
theorem exists_support_radius_complex {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hfs : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Metric.closedBall 0 R := by
  obtain ⟨R₀, hR₀⟩ := hfs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  refine ⟨max R₀ 0 + 1, by positivity, hR₀.trans (Metric.closedBall_subset_closedBall ?_)⟩
  linarith [le_max_left R₀ 0]

private theorem norm_ge_half_of_mem_tsupport {f : EuclideanSpace ℝ (Fin 2) → ℂ} {δ : ℝ}
    (hvan0 : ∀ x, ‖x‖ < δ → f x = 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ tsupport f) :
    δ / 2 ≤ ‖x‖ := by
  have hsub : tsupport f ⊆ {y : EuclideanSpace ℝ (Fin 2) | δ ≤ ‖y‖} :=
    closure_minimal (fun y hy ↦ le_of_not_gt fun hlt ↦ hy (hvan0 y hlt))
      (isClosed_le continuous_const continuous_norm)
  have hge : δ ≤ ‖x‖ := hsub hx
  linarith [norm_nonneg x]

/-- A nonnegative measurable function on `ℝ²` that is bounded and vanishes outside a ball is
integrable on `ℝ²` and its polar pullback `r • G (polarPoint2 r θ)` is integrable on
`(0, ∞) × (0, 2π)`. -/
theorem polar_integrable_of_bounded_ball {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG_meas : Measurable G) {R₀ Bnd : ℝ} (hR₀ : 0 < R₀) (hBnd : 0 ≤ Bnd)
    (hG_bound : ∀ x, 0 ≤ G x ∧ G x ≤ Bnd)
    (hG_van : ∀ x, R₀ < ‖x‖ → G x = 0) :
    Integrable G volume ∧
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • G (polarPoint2 p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume := by
  have hG_int : Integrable G volume := by
    have hB_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Bnd)
        (Metric.closedBall 0 R₀) volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R₀)
    refine ((MeasureTheory.integrable_indicator_iff measurableSet_closedBall).mpr hB_int).mono
      hG_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ R₀
    · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hx),
        Real.norm_of_nonneg (hG_bound x).1, Real.norm_of_nonneg hBnd]
      exact (hG_bound x).2
    · rw [hG_van x (not_le.mp hx), norm_zero]; exact norm_nonneg _
  refine ⟨hG_int, ?_⟩
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  rw [← MeasureTheory.integrable_indicator_iff hS_meas]
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) R₀ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_int : IntegrableOn (fun _ : ℝ × ℝ ↦ R₀ * Bnd) K volume :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmeas_p : Measurable (fun p : ℝ × ℝ ↦ p.1 • G (polarPoint2 p.1 p.2)) :=
    measurable_fst.smul (hG_meas.comp continuous_polarPoint2.measurable)
  refine ((MeasureTheory.integrable_indicator_iff
    (measurableSet_Icc.prod measurableSet_Icc)).mpr hK_int).mono
    (hmeas_p.aestronglyMeasurable.indicator hS_meas) (ae_of_all _ fun p ↦ ?_)
  by_cases hpS : p ∈ S
  · rw [Set.indicator_of_mem hpS]
    by_cases hpR : p.1 ≤ R₀
    · have hpK : p ∈ K := ⟨⟨hpS.1.le, hpR⟩, Set.Ioo_subset_Icc_self hpS.2⟩
      rw [Set.indicator_of_mem hpK, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hpS.1.le (hG_bound _).1),
        Real.norm_of_nonneg (mul_nonneg hR₀.le hBnd)]
      exact mul_le_mul hpR (hG_bound _).2 (hG_bound _).1 hR₀.le
    · have hgt : R₀ < ‖polarPoint2 p.1 p.2‖ := by
        rw [polarPoint2_eq_polarPoint, norm_polarPoint hpS.1.le]; exact not_le.mp hpR
      simp [hG_van _ hgt]
  · simp [Set.indicator_of_notMem hpS]

/-- Value, radial derivative, and angular derivative all vanish outside `tsupport f`. -/
theorem deriv_polar_eq_zero_of_notMem_tsupport {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {r θ : ℝ} (hmem : polarPoint r θ ∉ tsupport f) :
    f (polarPoint r θ) = 0 ∧
      deriv (fun ρ ↦ f (polarPoint ρ θ)) r = 0 ∧
      deriv (fun τ ↦ f (polarPoint r τ)) θ = 0 := by
  have hopen : IsOpen ((tsupport f)ᶜ) := isOpen_compl_iff.mpr (isClosed_tsupport f)
  refine ⟨image_eq_zero_of_notMem_tsupport hmem, ?_, ?_⟩
  · have hnhd : (fun ρ ↦ f (polarPoint ρ θ)) =ᶠ[𝓝 r] 0 := by
      filter_upwards [(continuous_polarPoint.comp
        (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hmem)] with ρ hρ
      exact image_eq_zero_of_notMem_tsupport hρ
    exact (hnhd.hasDerivAt_iff.mpr (hasDerivAt_const r (0 : ℂ))).deriv
  · have hnhd : (fun τ ↦ f (polarPoint r τ)) =ᶠ[𝓝 θ] 0 := by
      filter_upwards [(continuous_polarPoint.comp
        (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hmem)] with τ hτ
      exact image_eq_zero_of_notMem_tsupport hτ
    exact (hnhd.hasDerivAt_iff.mpr (hasDerivAt_const θ (0 : ℂ))).deriv

/-- The gradient of a real-valued function vanishes wherever the function is locally zero. -/
theorem gradient_eq_zero_of_eventuallyEq_zero {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hnhd : h =ᶠ[𝓝 x] 0) : ∇ h x = 0 := by
  have hd : HasFDerivAt h (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hnhd
  rw [gradient, hd.fderiv, map_zero]

/-- Radial slice integrability for a weighted polar product `g r θ * w r`. -/
theorem integrableOn_polar_mul_weight {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2 * w p.1)
      (I ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume) :
    IntegrableOn (fun r : ℝ ↦ (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g r θ) * w r) I volume := by
  have h1 : IntegrableOn (fun r : ℝ ↦ ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g r θ * w r)
      I volume :=
    Integrable.integral_prod_left (f := fun p : ℝ × ℝ ↦ g p.1 p.2 * w p.1)
      (μ := volume.restrict I) (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])
  exact h1.congr_fun (fun r _ ↦ MeasureTheory.integral_mul_const (w r) _) hI

/-- Fubini swap for weighted polar integrals over `I × (0, 2π)`. -/
theorem polar_fubini_mul_weight {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I)
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2 * w p.1)
      (I ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) volume) :
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ∫ r in I, g r θ * w r) =
      ∫ r in I, (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g r θ) * w r := by
  have h1 : Integrable (Function.uncurry fun r θ ↦ g r θ * w r)
      ((volume.restrict I).prod (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [← integral_integral_swap h1]
  exact setIntegral_congr_fun hI fun r _ ↦ MeasureTheory.integral_mul_const (w r) _

/-- Unified polar magnetic energy identity and radial integrability for any measurable transverse
vector potential bounded on `tsupport f`. -/
theorem magneticEnergy_eq_polar_and_integrable
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ → ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    (hA_meas : Measurable A)
    {M : ℝ} (hA_bdd_supp : ∀ x, x ∈ tsupport f → ‖A x‖ ≤ M)
    (hA_polar : ∀ r θ, 0 < r → θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) → θ ≠ Real.pi →
      polarPoint r θ ∈ tsupport f →
      A (polarPoint r θ) = (α r θ / r) • rotVec (polarPoint 1 θ)) :
    magneticEnergy A (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
            r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (α r θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r ∧
    IntegrableOn
      (fun r : ℝ ↦ (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
          r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
            Complex.I * (α r θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r)
      (Set.Ioi (0 : ℝ)) volume := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ‖∇ (fun y ↦ (f y).re) x + (f x).im • A x‖ ^ 2 +
      ‖∇ (fun y ↦ (f y).im) x - (f x).re • A x‖ ^ 2
  let P₀ : ℝ → ℝ → ℝ := fun r θ ↦
    ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
      r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
        Complex.I * (α r θ : ℂ) * f (polarPoint r θ)‖ ^ 2
  have hgrad_re_cont : Continuous (∇ fun y ↦ (f y).re) :=
    (Complex.reCLM.contDiff.comp hf).continuous_gradient one_ne_zero
  have hgrad_im_cont : Continuous (∇ fun y ↦ (f y).im) :=
    (Complex.imCLM.contDiff.comp hf).continuous_gradient one_ne_zero
  have hG_supp : ∀ x, x ∉ tsupport f → G x = 0 := fun x hx ↦ by
    have hnhd : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hgre : ∇ (fun y ↦ (f y).re) x = 0 :=
      gradient_eq_zero_of_eventuallyEq_zero (hnhd.mono fun y (hy : f y = 0) ↦ by simp [hy])
    have hgim : ∇ (fun y ↦ (f y).im) x = 0 :=
      gradient_eq_zero_of_eventuallyEq_zero (hnhd.mono fun y (hy : f y = 0) ↦ by simp [hy])
    simp [G, image_eq_zero_of_notMem_tsupport hx, hgre, hgim]
  have hG_meas : Measurable G :=
    ((hgrad_re_cont.measurable.add
        ((Complex.continuous_im.comp hf.continuous).measurable.smul hA_meas)).norm.pow_const 2).add
      ((hgrad_im_cont.measurable.sub
        ((Complex.continuous_re.comp hf.continuous).measurable.smul hA_meas)).norm.pow_const 2)
  obtain ⟨R₀, hR₀_pos, htsupp_ball⟩ := exists_support_radius_complex hfs
  obtain ⟨C₁, hC₁⟩ := hfs.bddAbove_image
    ((hgrad_re_cont.norm.add hgrad_im_cont.norm).add hf.continuous.norm).continuousOn
  let C₁' := max C₁ 0; let M' := max M 0; let Bnd : ℝ := 2 * (C₁' + M' * C₁') ^ 2
  have hG_bound : ∀ x, 0 ≤ G x ∧ G x ≤ Bnd := fun x ↦ by
    by_cases hx : x ∈ tsupport f
    · have hC : ‖∇ (fun y ↦ (f y).re) x‖ + ‖∇ (fun y ↦ (f y).im) x‖ + ‖f x‖ ≤ C₁' :=
        (hC₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hAx : ‖A x‖ ≤ M' := (hA_bdd_supp x hx).trans (le_max_left _ _)
      have hre_le : ‖∇ (fun y ↦ (f y).re) x‖ ≤ C₁' := by
        linarith [norm_nonneg (∇ (fun y ↦ (f y).im) x), norm_nonneg (f x)]
      have him_le : ‖∇ (fun y ↦ (f y).im) x‖ ≤ C₁' := by
        linarith [norm_nonneg (∇ (fun y ↦ (f y).re) x), norm_nonneg (f x)]
      have hfx_le : ‖f x‖ ≤ C₁' := by
        linarith [norm_nonneg (∇ (fun y ↦ (f y).re) x), norm_nonneg (∇ (fun y ↦ (f y).im) x)]
      have htri (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (hv : ‖v‖ ≤ C₁') (ht : |t| ≤ C₁') :
          ‖v + t • A x‖ ≤ C₁' + M' * C₁' := by
        have hm : |t| * ‖A x‖ ≤ C₁' * M' :=
          mul_le_mul ht hAx (norm_nonneg _) (le_max_right C₁ 0)
        calc ‖v + t • A x‖ ≤ ‖v‖ + |t| * ‖A x‖ :=
              (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
          _ ≤ C₁' + M' * C₁' := by linarith
      have hn1 := htri _ (f x).im hre_le ((Complex.abs_im_le_norm (f x)).trans hfx_le)
      have hn2 : ‖∇ (fun y ↦ (f y).im) x - (f x).re • A x‖ ≤ C₁' + M' * C₁' := by
        simpa [sub_eq_add_neg, neg_smul] using htri _ (-(f x).re) him_le
          (by rw [abs_neg]; exact (Complex.abs_re_le_norm (f x)).trans hfx_le)
      exact ⟨by dsimp [G]; positivity, by
        dsimp [G, Bnd]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn1 2, pow_le_pow_left₀ (norm_nonneg _) hn2 2]⟩
    · rw [hG_supp x hx]; exact ⟨le_rfl, by dsimp [Bnd]; positivity⟩
  have hG_van : ∀ x, R₀ < ‖x‖ → G x = 0 := fun x hx ↦ hG_supp x fun hm ↦ by
    have hb := htsupp_ball hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
  obtain ⟨hG_int, hpolar_int⟩ :=
    polar_integrable_of_bounded_ball hG_meas hR₀_pos (by dsimp [Bnd]; positivity) hG_bound hG_van
  let S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hae_pi : ∀ᵐ p : ℝ × ℝ ∂volume.restrict S, p.2 ≠ Real.pi := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≠ Real.pi} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_of_ae ((volume : Measure ℝ).ae_ne Real.pi)
  have hcongr : ∀ᵐ p : ℝ × ℝ ∂volume.restrict S,
      p.1 • G (polarPoint2 p.1 p.2) = P₀ p.1 p.2 * p.1 := by
    filter_upwards [ae_restrict_mem hS_meas, hae_pi] with ⟨r, θ⟩ ⟨hr, hθ⟩ hpi
    dsimp only [smul_eq_mul, P₀]
    rw [polarPoint2_eq_polarPoint, mul_comm r]
    congr 1
    by_cases hmem : polarPoint r θ ∈ tsupport f
    · dsimp only [G]; rw [hA_polar r θ hr hθ hpi hmem]
      exact polar_magnetic_gradient_norm_sq hr θ (α r θ) (hf.differentiable one_ne_zero _)
    · obtain ⟨hfx, hdr0, hdθ0⟩ := deriv_polar_eq_zero_of_notMem_tsupport hmem
      rw [hG_supp (polarPoint r θ) hmem, hfx, hdr0, hdθ0]; simp
  have hP_int : IntegrableOn (fun p : ℝ × ℝ ↦ P₀ p.1 p.2 * p.1) S volume :=
    hpolar_int.congr_fun_ae hcongr
  refine ⟨?_, integrableOn_polar_mul_weight (g := P₀) (w := fun r ↦ r) measurableSet_Ioi hP_int⟩
  rw [magneticEnergy_ofContDiffCompactSupport_eq_integral hf hfs]
  change ∫ x, G x = _
  rw [integral_euclideanTwo_eq_polar G hG_int, MeasureTheory.integral_congr_ae hcongr,
    Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ MeasureTheory.integral_mul_const r _

/-- **Polar Magnetic Energy Identity**:
For `B ∈ C_c(ℝ²)` and `f ∈ C¹_c(ℝ²; ℂ)`,
`magneticEnergy (transversePotential B) (ofContDiffCompactSupport hf hfs) =`
`∫_{r > 0} (∫_{θ ∈ (0, 2π)} (‖∂_r f(r, θ)‖² + r⁻² ‖∂_θ f(r, θ) - i α(r, θ) f(r, θ)‖²)) r`. -/
theorem magneticEnergy_ofContDiffCompactSupport_eq_polar
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    magneticEnergy (transversePotential B)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
            r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (polarAlpha B r θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r := by
  obtain ⟨⟨C, _, hC⟩, _⟩ := transversePotential_bounded_and_tendsto_zero hB_cont hB_supp
  exact (magneticEnergy_eq_polar_and_integrable hf hfs
    (continuous_transversePotential hB_cont).measurable (fun x _ ↦ hC x)
    (fun r θ hr _ _ _ ↦ transversePotential_polarPoint B hr θ)).1

/-- **Rescaled Polar Magnetic Energy Identity**:
For `B ∈ C_c(ℝ²)`, `s ∈ ℝ`, and `f ∈ C¹_c(ℝ²; ℂ)`, `magneticEnergy (rescaledPotential B s)` splits
into radial and angular magnetic derivatives with profile `polarAlpha B (exp (s / 2) * r) θ`. -/
theorem magneticEnergy_rescaled_ofContDiffCompactSupport_eq_polar
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    (s : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    magneticEnergy (rescaledPotential B s)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
            r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (polarAlpha B (Real.exp (s / 2) * r) θ : ℂ) *
                f (polarPoint r θ)‖ ^ 2)) * r := by
  obtain ⟨hcont_res, M, _, hM⟩ := continuous_and_bounded_rescaledPotential hB_cont hB_supp s
  exact (magneticEnergy_eq_polar_and_integrable hf hfs hcont_res.measurable (fun x _ ↦ hM x)
    (fun r θ hr _ _ _ ↦ rescaledPotential_polarPoint B s hr θ)).1

private theorem measurable_aharonovBohmPotential {B : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hB_cont : Continuous B) (hB_supp : HasCompactSupport B) :
    Measurable (aharonovBohmPotential B) := by
  have hmeas_angle : Measurable polarAngle := by
    have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj 0).continuous).add
        ((Complex.continuous_ofReal.comp (EuclideanSpace.proj 1).continuous).mul continuous_const)
    exact Complex.measurable_arg.comp hlin.measurable
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (((continuous_polarAlphaInf hB_cont hB_supp).measurable.comp hmeas_angle).div
    (continuous_norm.measurable.pow_const 2)).smul continuous_rotVec.measurable

private theorem aharonovBohm_polar_and_integrable
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 < δ) (hvan0 : ∀ x, ‖x‖ < δ → f x = 0) :
    magneticEnergy (aharonovBohmPotential B)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
            r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (polarAlphaInf B θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r ∧
    IntegrableOn
      (fun r : ℝ ↦ (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
          r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
            Complex.I * (polarAlphaInf B θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r)
      (Set.Ioi (0 : ℝ)) volume := by
  obtain ⟨Cα, hCα, _, hα_inf⟩ := exists_polarAlpha_bound hB_cont hB_supp
  refine magneticEnergy_eq_polar_and_integrable hf hfs
    (measurable_aharonovBohmPotential hB_cont hB_supp)
    (M := Cα / (δ / 2)) (fun x hx ↦ ?_)
    (fun r θ hr hθ hpi _ ↦ aharonovBohmPotential_polarPoint_of_ne_pi hr hθ hpi)
  have hx_ge : δ / 2 ≤ ‖x‖ := norm_ge_half_of_mem_tsupport hvan0 hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos hδ) hx_ge
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  rw [aharonovBohmPotential_def, ite_eq_right hx_ne, norm_smul, norm_rotVec, Real.norm_eq_abs,
    abs_div, abs_of_pos (pow_pos hx_pos 2),
    show |polarAlphaInf B (polarAngle x)| / ‖x‖ ^ 2 * ‖x‖ =
      |polarAlphaInf B (polarAngle x)| / ‖x‖ by field_simp [hx_pos.ne']]
  exact (div_le_div_of_nonneg_right (hα_inf _) hx_pos.le).trans
    (div_le_div_of_nonneg_left hCα (half_pos hδ) hx_ge)

/-- **Aharonov–Bohm Polar Magnetic Energy Identity**:
For `B ∈ C_c(ℝ²)` and `f ∈ C¹_c(ℝ²; ℂ)` vanishing on `{x | ‖x‖ < δ}` (`δ > 0`),
`magneticEnergy (aharonovBohmPotential B)` splits into radial and angular magnetic derivatives
with asymptotic profile `polarAlphaInf B θ`. -/
theorem magneticEnergy_aharonovBohm_ofContDiffCompactSupport_eq_polar
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 < δ) (hvan0 : ∀ x, ‖x‖ < δ → f x = 0) :
    magneticEnergy (aharonovBohmPotential B)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) =
      ∫ r in Set.Ioi (0 : ℝ),
        (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
            r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
              Complex.I * (polarAlphaInf B θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r :=
  (aharonovBohm_polar_and_integrable hB_cont hB_supp hf hfs hδ hvan0).1

/-! ### Section 3: Circle Magnetic Poincaré Bound and Aharonov–Bohm Hardy Inequality -/

private theorem contDiff_polarSlice_angle {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ 1 f) (r : ℝ) :
    ContDiff ℝ 1 (fun θ ↦ f (polarPoint r θ)) :=
  hf.comp (contDiff_polarPoint.comp (contDiff_const.prodMk contDiff_id))

private theorem periodic_polarSlice_angle (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ) :
    Function.Periodic (fun θ ↦ f (polarPoint r θ)) (2 * Real.pi) :=
  fun θ ↦ by simp only [polarPoint_add_two_pi]

/-- Circle magnetic Poincaré inequality on `{polarPoint r θ | θ ∈ (0, 2π)}` for a `2π`-periodic
continuous angular magnetic potential `α`. -/
theorem angular_poincare_circle {α : ℝ → ℝ} (hα_cont : Continuous α)
    (hα_per : Function.Periodic α (2 * Real.pi))
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    let Φ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), α θ
    let β := Metric.infDist Φ (Set.range (Int.cast : ℤ → ℝ))
    β ^ 2 * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 ≤
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
          Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2 := by
  intro Φ β
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hpoinc := periodic_magnetic_poincare hα_cont hα_per (contDiff_polarSlice_angle hf r)
    (periodic_polarSlice_angle f r)
  dsimp only at hpoinc
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 =
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le h2pi, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
          Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2 =
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
          Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le h2pi, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rwa [h1, h2] at hpoinc

/-- Splits the circle integral of the polar magnetic energy density at radius `r > 0` into its
radial and angular magnetic parts. -/
theorem circle_energy_split {α : ℝ → ℝ} (hα_cont : Continuous α)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2 +
          r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
            Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2)) * r =
      (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2) * r +
        r⁻¹ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
            Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2 := by
  have hint_rad : IntegrableOn (fun θ ↦ ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2)
      (Set.Ioo 0 (2 * Real.pi)) volume :=
    ((((continuous_deriv_polar_radius hf).comp (continuous_const.prodMk continuous_id)).norm.pow
      2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_ang : IntegrableOn
      (fun θ ↦ r⁻¹ ^ 2 * ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
        Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2)
      (Set.Ioo 0 (2 * Real.pi)) volume := by
    have hd := (contDiff_polarSlice_angle hf r).continuous_deriv le_rfl
    have hcont : Continuous (fun θ ↦ ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
        Complex.I * (α θ : ℂ) * f (polarPoint r θ)‖ ^ 2) :=
      (hd.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hα_cont)).mul
        (hf.continuous.comp (continuous_polarPoint.comp
          (continuous_const.prodMk continuous_id))))).norm.pow 2
    exact ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self).const_mul _
  rw [integral_add hint_rad hint_ang, MeasureTheory.integral_const_mul]
  field_simp [hr.ne']

/-- **Aharonov–Bohm Magnetic Hardy Inequality**:
For `B ∈ C_c(ℝ²)` and `f ∈ C¹_c(ℝ²; ℂ)` vanishing in a neighborhood `{x | ‖x‖ < δ}` (`δ > 0`) of
the origin,
`fluxDist B ^ 2 * ∫ ‖f x‖² / ‖x‖² ≤ magneticEnergy (aharonovBohmPotential B) u`. -/
theorem aharonovBohm_hardy_ofContDiffCompactSupport
    {B : EuclideanSpace ℝ (Fin 2) → ℝ} (hB_cont : Continuous B) (hB_supp : HasCompactSupport B)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f)
    {δ : ℝ} (hδ : 0 < δ) (hvan0 : ∀ x, ‖x‖ < δ → f x = 0) :
    fluxDist B ^ 2 * ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤
      magneticEnergy (aharonovBohmPotential B)
        (ComplexW12.ofContDiffCompactSupport (μ := volume) hf hfs) := by
  obtain ⟨hEq, hRHS_int⟩ := aharonovBohm_polar_and_integrable hB_cont hB_supp hf hfs hδ hvan0
  rw [hEq]
  obtain ⟨R₀, hR₀_pos, htsupp_ball⟩ := exists_support_radius_complex hfs
  obtain ⟨Cf, hCf⟩ := hfs.bddAbove_image hf.continuous.norm.continuousOn
  let BndF : ℝ := (max Cf 0) ^ 2 / (δ / 2) ^ 2
  have hF_supp : ∀ x, x ∉ tsupport f → ‖f x‖ ^ 2 / ‖x‖ ^ 2 = 0 := fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hF_bound : ∀ x, 0 ≤ ‖f x‖ ^ 2 / ‖x‖ ^ 2 ∧ ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤ BndF := fun x ↦ by
    refine ⟨by positivity, ?_⟩
    by_cases hx : x ∈ tsupport f
    · have hfx : ‖f x‖ ≤ max Cf 0 := (hCf ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hge : (δ / 2) ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (half_pos hδ).le (norm_ge_half_of_mem_tsupport hvan0 hx) 2
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfx 2)
        (sq_nonneg _)).trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (half_pos hδ) 2) hge)
    · rw [hF_supp x hx]; dsimp [BndF]; positivity
  have hF_van : ∀ x, R₀ < ‖x‖ → ‖f x‖ ^ 2 / ‖x‖ ^ 2 = 0 := fun x hx ↦
    hF_supp x fun hm ↦ by
      have hb := htsupp_ball hm; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
  obtain ⟨hF_int, hF_polar_int⟩ := polar_integrable_of_bounded_ball
    (G := fun x ↦ ‖f x‖ ^ 2 / ‖x‖ ^ 2)
    ((hf.continuous.norm.measurable.pow_const 2).div (continuous_norm.measurable.pow_const 2))
    hR₀_pos (by dsimp [BndF]; positivity) hF_bound hF_van
  rw [integral_euclideanTwo_eq_polar _ hF_int, Measure.volume_eq_prod,
    setIntegral_prod _ (by rwa [← Measure.volume_eq_prod]), ← MeasureTheory.integral_const_mul]
  have hLHS_int : IntegrableOn
      (fun r : ℝ ↦ fluxDist B ^ 2 *
        ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          r • (‖f (polarPoint2 r θ)‖ ^ 2 / ‖polarPoint2 r θ‖ ^ 2))
      (Set.Ioi (0 : ℝ)) volume :=
    (Integrable.integral_prod_left (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))
      (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])).const_mul _
  refine setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hpoinc := angular_poincare_circle (continuous_polarAlphaInf hB_cont hB_supp)
    (polarAlphaInf_periodic B) hf r
  dsimp only at hpoinc
  rw [average_polarAlphaInf_eq_totalFlux hB_cont hB_supp, ← fluxDist_def] at hpoinc
  have hcongr_lhs : ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        r • (‖f (polarPoint2 r θ)‖ ^ 2 / ‖polarPoint2 r θ‖ ^ 2) =
      r⁻¹ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [polarPoint2_eq_polarPoint, norm_polarPoint hr_pos.le, smul_eq_mul]
    field_simp [hr_pos.ne']
  rw [hcongr_lhs, circle_energy_split (continuous_polarAlphaInf hB_cont hB_supp) hf hr_pos]
  have hnonneg_rad : 0 ≤ (∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ‖deriv (fun ρ ↦ f (polarPoint ρ θ)) r‖ ^ 2) * r :=
    mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hr_pos.le
  calc fluxDist B ^ 2 * (r⁻¹ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2)
      = r⁻¹ * (fluxDist B ^ 2 *
          ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ‖f (polarPoint r θ)‖ ^ 2) := by ring
    _ ≤ r⁻¹ * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ‖deriv (fun τ ↦ f (polarPoint r τ)) θ -
            Complex.I * (polarAlphaInf B θ : ℂ) * f (polarPoint r θ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hpoinc (inv_nonneg.mpr hr_pos.le)
    _ ≤ _ := le_add_of_nonneg_left hnonneg_rad

end MagneticSchrodinger

end
end
