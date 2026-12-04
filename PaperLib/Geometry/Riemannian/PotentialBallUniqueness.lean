/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.EuclideanBall
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.GaugeEquivalence

/-!
# Anisotropic Potential-Attenuated Uniqueness on Euclidean Balls

Unconditional $L^\infty$ uniqueness, microlocal kernel smoothness, and anisotropy properties for
exact-potential attenuated geodesic X-ray transforms on Euclidean balls `Metric.ball (0 : E) r` in
dimension `2 ≤ Module.finrank ℝ E`, proved under standard Lean axioms:
1. Combining phase-space Santaló validity and unattenuated $L^\infty$ injectivity on
   `euclideanBallRayBundle` with exponential gauge conjugation
   `isAttenuatedXRayInjective_potentialAttenuation_iff` establishes unconditional
   $L^\infty$ injectivity, microlocal kernel smoothness, $L^\infty$ difference uniqueness, and
   pointwise vanishing of continuous sources on `Metric.closedBall 0 r` for
   `potentialAttenuation 𝓘(ℝ, E) ψ` and `c * potentialAttenuation 𝓘(ℝ, E) ψ` for every $C^1$
   scalar potential `ψ : E → ℝ` (both `ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ` and `ContDiff ℝ 1 ψ`).
2. The radial directional attenuation `PaperLib.Geometry.Riemannian.radialSphereAttenuation`
   (`(x, v) ↦ ⟪x, v⟫_ℝ`) equals `potentialAttenuation 𝓘(ℝ, E) (fun x ↦ 2⁻¹ * ‖x‖ ^ 2)`, defines
   a continuous and genuinely anisotropic smooth unit-sphere attenuation (not coinciding with any
   isotropic attenuation on the unit-sphere bundle of any positive-radius Euclidean ball in a
   nontrivial real inner product space), and has unconditionally injective attenuated X-ray
   transform on `euclideanBallRayBundle r`.

## Main definitions

* `PaperLib.Geometry.Riemannian.radialSphereAttenuation`: the radial directional attenuation
  `(x, v) ↦ ⟪x, v⟫_ℝ` on `TangentBundle 𝓘(ℝ, E) E`.

## Main results

In `namespace PaperLib.Geometry.Riemannian`:

* `isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle`,
  `isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle`:
  unconditional $L^\infty$ injectivity for `δψ` and `c * δψ` (`ContMDiff`).
* `isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle_of_contDiff`,
  `isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle_of_contDiff`:
  Fréchet `ContDiff ℝ 1` formulations on Euclidean balls.
* `hasSmoothAttenuatedXRayKernel_potentialAttenuation_euclideanBallRayBundle`,
  `hasSmoothAttenuatedXRayKernel_const_mul_potentialAttenuation_euclideanBallRayBundle`:
  microlocal kernel smoothness for `I_{δψ}` and `I_{c δψ}`.
* `ae_eq_of_potentialAttenuation_euclideanBallRayBundle_ae_eq`,
  `ae_eq_of_const_mul_potentialAttenuation_euclideanBallRayBundle_ae_eq`:
  $L^\infty$ difference uniqueness on `euclideanBallRayBundle r`.
* `eqOn_closedBall_of_potentialAttenuation_euclideanBallRayBundle_ae_eq_zero`,
  `eqOn_closedBall_of_const_mul_potentialAttenuation_euclideanBallRayBundle_ae_eq_zero`:
  pointwise vanishing on `Metric.closedBall 0 r` for continuous kernel sources.
* `radialSphereAttenuation_apply`, `radialSphereAttenuation_zero_proj`,
  `radialSphereAttenuation_add_fiber`, `radialSphereAttenuation_smul_fiber`,
  `radialSphereAttenuation_neg_fiber`, `abs_radialSphereAttenuation_le`,
  `continuous_radialSphereAttenuation`:
  evaluation, fiberwise linearity, Cauchy–Schwarz bound, and continuity of
  `radialSphereAttenuation`.
* `exists_unit_tangent_radialSphereAttenuation_ne`,
  `not_eqOn_isotropicAttenuation_radialSphereAttenuation`,
  `not_eqOn_isotropicAttenuation_radialSphereAttenuation_euclideanBallDomain`:
  fiberwise separation and non-isotropy of `radialSphereAttenuation` on unit-sphere bundles.
* `radialSphereAttenuation_eq_potentialAttenuation`,
  `contMDiff_radialSphereAttenuation`, `isSmoothSphereAttenuation_radialSphereAttenuation`,
  `isAttenuatedXRayInjective_radialSphereAttenuation_euclideanBallRayBundle`,
  `hasSmoothAttenuatedXRayKernel_radialSphereAttenuation_euclideanBallRayBundle`,
  `ae_eq_of_radialSphereAttenuation_euclideanBallRayBundle_ae_eq`,
  `eqOn_closedBall_of_radialSphereAttenuation_euclideanBallRayBundle_ae_eq_zero`:
  exact-potential identity, smoothness, and unconditional ball uniqueness for
  `radialSphereAttenuation`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 3
  and 8, ISBN 0-07-100276-6.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and
  Fourier Analysis*][hormander2003] (2003), Classics in Mathematics, Chapter VII (§7.1),
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Graduate Texts in Mathematics
  218, Chapters 3, 10, and 13, doi:10.1007/978-1-4419-9982-5.

## Tags

geodesic X-ray transform, potential attenuation, Santalo bundle, Euclidean ball, uniqueness
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Manifold PaperLib.Geometry.Integral.GeodesicXRayTransform
open scoped Bundle ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Riemannian

/-! ### Unconditional Anisotropic Potential-Attenuated Uniqueness on Euclidean Balls -/

section PotentialUniqueness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional $L^\infty$ injectivity for exact-potential attenuations `δψ` on Euclidean
balls** (`ψ ∈ C^1(E; ℝ)` in manifold form `ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ`). -/
theorem isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (potentialAttenuation 𝓘(ℝ, E) ψ) :=
  (isAttenuatedXRayInjective_potentialAttenuation_iff
    (isSantaloRayBundle_euclideanBallRayBundle hdim hr) hψ).mpr
    (isAttenuatedXRayInjective_zero_euclideanBallRayBundle hdim hr)

/-- **Unconditional $L^\infty$ injectivity for scaled potential attenuations `c * δψ` on Euclidean
balls.** -/
theorem isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) (c : ℝ) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) := by
  rw [← potentialAttenuation_const_mul 𝓘(ℝ, E) c ψ]
  exact isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr
    ((contMDiff_const (c := c)).mul hψ)

/-- Fréchet `ContDiff ℝ 1` form of
`isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle`. -/
theorem isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle_of_contDiff
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (potentialAttenuation 𝓘(ℝ, E) ψ) :=
  isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr hψ.contMDiff

/-- Fréchet `ContDiff ℝ 1` form of
`isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle`. -/
theorem isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle_of_contDiff
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (c : ℝ) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) :=
  isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle hdim hr
    hψ.contMDiff c

/-- **Microlocal kernel smoothness for `I_{δψ}` on `euclideanBallRayBundle r`.** -/
theorem hasSmoothAttenuatedXRayKernel_potentialAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) :
    HasSmoothAttenuatedXRayKernel 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (potentialAttenuation 𝓘(ℝ, E) ψ) :=
  (isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr hψ)
    |>.hasSmoothAttenuatedXRayKernel

/-- **Microlocal kernel smoothness for `I_{c δψ}` on `euclideanBallRayBundle r`.** -/
theorem hasSmoothAttenuatedXRayKernel_const_mul_potentialAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) (c : ℝ) :
    HasSmoothAttenuatedXRayKernel 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) :=
  (isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle hdim hr hψ c)
    |>.hasSmoothAttenuatedXRayKernel

/-- **$L^\infty$ difference uniqueness for `I_{δψ}` on `euclideanBallRayBundle r`.** -/
theorem ae_eq_of_potentialAttenuation_euclideanBallRayBundle_ae_eq
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) {S₁ S₂ : E → ℝ}
    (hS₁ : MemLp S₁ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (hS₂ : MemLp S₂ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (heq : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (potentialAttenuation 𝓘(ℝ, E) ψ) S₁
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure]
      attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (potentialAttenuation 𝓘(ℝ, E) ψ) S₂) :
    S₁ =ᵐ[(euclideanBallRayBundle (E := E) r).baseMeasure] S₂ :=
  (isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr hψ).ae_eq_of_ae_eq
    (isSantaloRayBundle_euclideanBallRayBundle hdim hr)
    (continuous_potentialAttenuation_of_contMDiff_one 𝓘(ℝ, E) hψ).continuousOn hS₁ hS₂ heq

/-- **$L^\infty$ difference uniqueness for `I_{c δψ}` on `euclideanBallRayBundle r`.** -/
theorem ae_eq_of_const_mul_potentialAttenuation_euclideanBallRayBundle_ae_eq
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) (c : ℝ) {S₁ S₂ : E → ℝ}
    (hS₁ : MemLp S₁ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (hS₂ : MemLp S₂ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (heq : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) S₁
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure]
      attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) S₂) :
    S₁ =ᵐ[(euclideanBallRayBundle (E := E) r).baseMeasure] S₂ :=
  (isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle hdim hr hψ c)
    |>.ae_eq_of_ae_eq (isSantaloRayBundle_euclideanBallRayBundle hdim hr)
      ((continuous_const.mul
        (continuous_potentialAttenuation_of_contMDiff_one 𝓘(ℝ, E) hψ)).continuousOn) hS₁ hS₂ heq

/-- **Pointwise vanishing on `Metric.closedBall 0 r` for continuous sources in the kernel of
`I_{δψ}`.** -/
theorem eqOn_closedBall_of_potentialAttenuation_euclideanBallRayBundle_ae_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ)
    {S : E → ℝ} (hS : ContinuousOn S (Metric.closedBall (0 : E) r))
    (hker : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (potentialAttenuation 𝓘(ℝ, E) ψ) S
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure] 0) :
    EqOn S 0 (Metric.closedBall (0 : E) r) := by
  rw [← euclideanBallDomain_closureSet (0 : E) hr.ne'] at hS ⊢
  exact (isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle hdim hr hψ)
    |>.eqOn_closureSet_of_continuousOn (isSantaloRayBundle_euclideanBallRayBundle hdim hr) hS hker

/-- **Pointwise vanishing on `Metric.closedBall 0 r` for continuous sources in the kernel of
`I_{c δψ}`.** -/
theorem eqOn_closedBall_of_const_mul_potentialAttenuation_euclideanBallRayBundle_ae_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {ψ : E → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ψ) (c : ℝ)
    {S : E → ℝ} (hS : ContinuousOn S (Metric.closedBall (0 : E) r))
    (hker : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        (fun z ↦ c * potentialAttenuation 𝓘(ℝ, E) ψ z) S
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure] 0) :
    EqOn S 0 (Metric.closedBall (0 : E) r) := by
  rw [← euclideanBallDomain_closureSet (0 : E) hr.ne'] at hS ⊢
  exact (isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle
    hdim hr hψ c).eqOn_closureSet_of_continuousOn
    (isSantaloRayBundle_euclideanBallRayBundle hdim hr) hS hker

end PotentialUniqueness

/-! ### Radial Directional Attenuation and Anisotropy -/

section RadialSphereAttenuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **radial directional attenuation** `ω_rad(x, v) = ⟪x, v⟫_ℝ` on `TangentBundle 𝓘(ℝ, E) E`. -/
def radialSphereAttenuation (z : TangentBundle 𝓘(ℝ, E) E) : ℝ :=
  ⟪z.proj, NormedSpace.fromTangentSpace z.proj z.2⟫_ℝ

/-- Evaluation formula for `radialSphereAttenuation`. -/
@[grind =]
theorem radialSphereAttenuation_apply (z : TangentBundle 𝓘(ℝ, E) E) :
    radialSphereAttenuation z = ⟪z.proj, NormedSpace.fromTangentSpace z.proj z.2⟫_ℝ := by
  unfold radialSphereAttenuation
  rfl

/-- Exact-potential representation `radialSphereAttenuation = δ(x ↦ 2⁻¹ * ‖x‖ ^ 2)`. -/
theorem radialSphereAttenuation_eq_potentialAttenuation :
    (radialSphereAttenuation : TangentBundle 𝓘(ℝ, E) E → ℝ) =
      potentialAttenuation 𝓘(ℝ, E) (fun x : E ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2) := by
  have hsq : (fun x : E ↦ (2⁻¹ : ℝ) * ‖x‖ ^ 2) =
      fun x : E ↦ (2⁻¹ : ℝ) * shiftedNormSq (0 : E) 0 x := by
    ext x
    rw [shiftedNormSq_apply, sub_zero, sub_zero]
  ext z
  rw [radialSphereAttenuation_apply, hsq, potentialAttenuation_const_mul]
  dsimp only
  rw [potentialAttenuation_shiftedNormSq, sub_zero]
  ring

/-- Vanishing of `radialSphereAttenuation` over the origin `0 : E`. -/
@[simp]
theorem radialSphereAttenuation_zero_proj (v : TangentSpace 𝓘(ℝ, E) (0 : E)) :
    radialSphereAttenuation (E := E) ⟨0, v⟩ = 0 := by
  rw [radialSphereAttenuation_apply, inner_zero_left]

/-- Fiberwise additivity of `radialSphereAttenuation`. -/
theorem radialSphereAttenuation_add_fiber (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    radialSphereAttenuation (E := E) ⟨x, v + w⟩ =
      radialSphereAttenuation (E := E) ⟨x, v⟩ + radialSphereAttenuation (E := E) ⟨x, w⟩ := by
  rw [radialSphereAttenuation_apply, radialSphereAttenuation_apply, radialSphereAttenuation_apply,
    map_add, inner_add_right]

/-- Fiberwise scalar homogeneity of `radialSphereAttenuation`. -/
theorem radialSphereAttenuation_smul_fiber (x : E) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    radialSphereAttenuation (E := E) ⟨x, c • v⟩ = c * radialSphereAttenuation (E := E) ⟨x, v⟩ := by
  rw [radialSphereAttenuation_apply, radialSphereAttenuation_apply, map_smul, real_inner_smul_right]

/-- Fiberwise negation equivariance of `radialSphereAttenuation`. -/
@[simp]
theorem radialSphereAttenuation_neg_fiber (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    radialSphereAttenuation (E := E) ⟨x, -v⟩ = -radialSphereAttenuation (E := E) ⟨x, v⟩ := by
  rw [radialSphereAttenuation_apply, radialSphereAttenuation_apply, map_neg, inner_neg_right]

/-- Cauchy–Schwarz pointwise bound `|ω_rad(x, v)| ≤ ‖x‖ * ‖v‖`. -/
theorem abs_radialSphereAttenuation_le (z : TangentBundle 𝓘(ℝ, E) E) :
    |radialSphereAttenuation z| ≤ ‖z.proj‖ * ‖z.2‖ := by
  rw [radialSphereAttenuation_apply, norm_tangentSpace_vectorSpace]
  exact abs_real_inner_le_norm z.proj (NormedSpace.fromTangentSpace z.proj z.2)

/-- Global continuity of `radialSphereAttenuation` on `TangentBundle 𝓘(ℝ, E) E`. -/
@[fun_prop]
theorem continuous_radialSphereAttenuation :
    Continuous (radialSphereAttenuation (E := E)) := by
  rw [radialSphereAttenuation_eq_potentialAttenuation]
  exact continuous_potentialAttenuation_of_contMDiff_one 𝓘(ℝ, E)
    ((contMDiff_const (c := (2⁻¹ : ℝ))).mul (contDiff_norm_sq ℝ (E := E)).contMDiff)

/-- Over any nonzero basepoint `x : E`, `radialSphereAttenuation` takes distinct values on
unit tangent vectors in `TangentSpace 𝓘(ℝ, E) x`. -/
theorem exists_unit_tangent_radialSphereAttenuation_ne {x : E} (hx : x ≠ 0) :
    ∃ v₁ v₂ : TangentSpace 𝓘(ℝ, E) x, ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧
      radialSphereAttenuation (E := E) ⟨x, v₁⟩ ≠
        radialSphereAttenuation (E := E) ⟨x, v₂⟩ := by
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  let v₁ : TangentSpace 𝓘(ℝ, E) x := (NormedSpace.fromTangentSpace x).symm u
  let v₂ : TangentSpace 𝓘(ℝ, E) x := -v₁
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm_pos),
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hv₁_norm : ‖v₁‖ = 1 := by
    dsimp only [v₁]
    rwa [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
  have hv₂_norm : ‖v₂‖ = 1 := by
    rw [show v₂ = -v₁ from rfl, norm_neg, hv₁_norm]
  have hval₁ : radialSphereAttenuation (E := E) ⟨x, v₁⟩ = ‖x‖ := by
    dsimp only [v₁, u]
    rw [radialSphereAttenuation_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hx_norm_pos.ne', one_mul]
  have hval₂ : radialSphereAttenuation (E := E) ⟨x, v₂⟩ = -‖x‖ := by
    rw [show v₂ = -v₁ from rfl, radialSphereAttenuation_neg_fiber, hval₁]
  refine ⟨v₁, v₂, hv₁_norm, hv₂_norm, ?_⟩
  rw [hval₁, hval₂]
  linarith

/-- On any boundary domain `D` whose closure contains a nonzero point, `radialSphereAttenuation`
does not coincide on `D.unitSphereSet 𝓘(ℝ, E)` with any isotropic attenuation
`isotropicAttenuation 𝓘(ℝ, E) a`. -/
theorem not_eqOn_isotropicAttenuation_radialSphereAttenuation
    {D : RiemannianBoundaryDomain E} {x : E} (hx : x ∈ D.closureSet) (hx0 : x ≠ 0)
    (a : E → ℝ) :
    ¬ EqOn (radialSphereAttenuation (E := E)) (isotropicAttenuation 𝓘(ℝ, E) a)
        (D.unitSphereSet 𝓘(ℝ, E)) := by
  intro hEq
  obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ := exists_unit_tangent_radialSphereAttenuation_ne hx0
  have h₁ : (⟨x, v₁⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ D.unitSphereSet 𝓘(ℝ, E) := ⟨hx, hv₁⟩
  have h₂ : (⟨x, v₂⟩ : TangentBundle 𝓘(ℝ, E) E) ∈ D.unitSphereSet 𝓘(ℝ, E) := ⟨hx, hv₂⟩
  exact hne ((hEq h₁).trans (hEq h₂).symm)

/-- In any nontrivial real inner product space `E` (in particular when `2 ≤ Module.finrank ℝ E`),
`radialSphereAttenuation` is genuinely anisotropic on the unit-sphere bundle of every
positive-radius Euclidean ball `euclideanBallDomain 0 r`: it does not coincide there with any
isotropic attenuation `isotropicAttenuation 𝓘(ℝ, E) a`. -/
theorem not_eqOn_isotropicAttenuation_radialSphereAttenuation_euclideanBallDomain
    [Nontrivial E] {r : ℝ} (hr : 0 < r) (a : E → ℝ) :
    ¬ EqOn (radialSphereAttenuation (E := E)) (isotropicAttenuation 𝓘(ℝ, E) a)
        ((euclideanBallDomain (0 : E) r).unitSphereSet 𝓘(ℝ, E)) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let x : E := ((r / 2) * ‖y‖⁻¹) • y
  have hx_norm : ‖x‖ = r / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (half_pos hr) (inv_pos.mpr hy_norm_pos)), mul_assoc,
      inv_mul_cancel₀ hy_norm_pos.ne', mul_one]
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, norm_zero] at hx_norm
    linarith
  have hx_cl : x ∈ (euclideanBallDomain (0 : E) r).closureSet := by
    rw [euclideanBallDomain_closureSet 0 hr.ne', Metric.mem_closedBall, dist_zero_right, hx_norm]
    linarith
  exact not_eqOn_isotropicAttenuation_radialSphereAttenuation hx_cl hx0 a

end RadialSphereAttenuation

section RadialSphereAttenuationSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global `C^∞` smoothness of `radialSphereAttenuation` on `TangentBundle 𝓘(ℝ, E) E`. -/
theorem contMDiff_radialSphereAttenuation :
    ContMDiff (𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞ (radialSphereAttenuation (E := E)) := by
  rw [radialSphereAttenuation_eq_potentialAttenuation]
  exact contMDiff_potentialAttenuation 𝓘(ℝ, E)
    ((contMDiff_const (c := (2⁻¹ : ℝ))).mul (contDiff_norm_sq ℝ (E := E)).contMDiff)

/-- `radialSphereAttenuation` restricts to a smooth unit-sphere attenuation on every boundary domain
`D : RiemannianBoundaryDomain E` (in particular `euclideanBallDomain 0 r`). -/
theorem isSmoothSphereAttenuation_radialSphereAttenuation (D : RiemannianBoundaryDomain E) :
    IsSmoothSphereAttenuation 𝓘(ℝ, E) D (radialSphereAttenuation (E := E)) :=
  contMDiff_radialSphereAttenuation.contMDiffOn

end RadialSphereAttenuationSmooth

section RadialSphereAttenuationBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unconditional $L^\infty$ injectivity for `radialSphereAttenuation` on Euclidean balls.** -/
theorem isAttenuatedXRayInjective_radialSphereAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (radialSphereAttenuation (E := E)) := by
  rw [radialSphereAttenuation_eq_potentialAttenuation]
  exact isAttenuatedXRayInjective_potentialAttenuation_euclideanBallRayBundle_of_contDiff hdim hr
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- **Microlocal kernel smoothness for `radialSphereAttenuation` on Euclidean balls.** -/
theorem hasSmoothAttenuatedXRayKernel_radialSphereAttenuation_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    HasSmoothAttenuatedXRayKernel 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
      (radialSphereAttenuation (E := E)) :=
  (isAttenuatedXRayInjective_radialSphereAttenuation_euclideanBallRayBundle hdim hr)
    |>.hasSmoothAttenuatedXRayKernel

/-- **$L^\infty$ difference uniqueness for `radialSphereAttenuation` on Euclidean balls.** -/
theorem ae_eq_of_radialSphereAttenuation_euclideanBallRayBundle_ae_eq
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {S₁ S₂ : E → ℝ}
    (hS₁ : MemLp S₁ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (hS₂ : MemLp S₂ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (heq : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        radialSphereAttenuation S₁
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure]
      attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        radialSphereAttenuation S₂) :
    S₁ =ᵐ[(euclideanBallRayBundle (E := E) r).baseMeasure] S₂ :=
  (isAttenuatedXRayInjective_radialSphereAttenuation_euclideanBallRayBundle hdim hr).ae_eq_of_ae_eq
    (isSantaloRayBundle_euclideanBallRayBundle hdim hr)
    (isSmoothSphereAttenuation_radialSphereAttenuation _).continuousOn hS₁ hS₂ heq

/-- **Pointwise vanishing on `Metric.closedBall 0 r` for continuous sources in the kernel of
`radialSphereAttenuation`.** -/
theorem eqOn_closedBall_of_radialSphereAttenuation_euclideanBallRayBundle_ae_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {S : E → ℝ} (hS : ContinuousOn S (Metric.closedBall (0 : E) r))
    (hker : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r)
        radialSphereAttenuation S
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure] 0) :
    EqOn S 0 (Metric.closedBall (0 : E) r) := by
  rw [← euclideanBallDomain_closureSet (0 : E) hr.ne'] at hS ⊢
  exact (isAttenuatedXRayInjective_radialSphereAttenuation_euclideanBallRayBundle hdim hr)
    |>.eqOn_closureSet_of_continuousOn (isSantaloRayBundle_euclideanBallRayBundle hdim hr) hS hker

end RadialSphereAttenuationBall

end PaperLib.Geometry.Riemannian
