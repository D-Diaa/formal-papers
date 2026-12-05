/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Complex Spherical $L^2$ and Fractional Sobolev Scales $H^s(S^d; \mathbb{C})$

For $d \ge 0$, let $S^d = \mathrm{sphere}(0 : \mathbb{R}^{d+1}, 1)$ carry the canonical spherical
surface measure `volume.toSphere` (identified with normalized $d$-dimensional Euclidean Hausdorff
measure `PaperLib.SphereSobolev.sphereSurfaceMeasure` restricted to $S^d$). Using the
complexification of the pure-degree real spherical harmonic Hilbert basis
`MvPolynomial.sphericalHarmonicToSphereHilbertBasis`, this module develops the full real-exponent
complex fractional Sobolev scale $H^s(S^d; \mathbb{C})$ ($s \in \mathbb{R}$, including $s < 0$,
$s = 0$, $s = k$, and $s = k + 1/2$):

1. **Complex $L^2(S^d)$ and surface measure bridges**:
   `PaperLib.SphereSobolev.SphereL2Complex`,
   `PaperLib.SphereSobolev.complexLpEquivComplexification`,
   `PaperLib.SphereSobolev.sphereL2ComplexEquivLp`,
   `PaperLib.SphereSobolev.sphereSurfaceMeasure`,
   `PaperLib.SphereSobolev.sphereL2ComplexEquivFrontierLp`,
   `PaperLib.SphereSobolev.SphereHarmonicIdx`, `PaperLib.SphereSobolev.sphereEigenvalue`,
   `PaperLib.SphereSobolev.sphereHarmonicBasis`, and the complexified pure-degree spherical
   harmonic basis `PaperLib.SphereSobolev.sphericalHarmonicComplexHilbertBasis`.
2. **Fractional Hilbert scale `PaperLib.SphereSobolev.SphereHs d s` ($s \in \mathbb{R}$)**:
   `PaperLib.SphereSobolev.MemSphereHs`, `PaperLib.SphereSobolev.sphereHsNorm`,
   `PaperLib.SphereSobolev.SphereHs`, `PaperLib.SphereSobolev.SphereHs.toLpEquiv`,
   `PaperLib.SphereSobolev.SphereHs.toL2Equiv`, `PaperLib.SphereSobolev.SphereHs.inclCLM`
   (injective contraction for $s \le t$), and Rellich--Kondrachov spectral compactness
   `PaperLib.SphereSobolev.SphereHs.isCompactOperator_inclCLM` for $s < t$ via
   `lp.isCompactOperator_diagonalCLM`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Springer, 2011.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* H. Triebel, *Theory of Function Spaces*, Birkhäuser/Springer, 1983.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti Topology
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Complex $L^2$ Complexification, Measure Bridges, and Spherical Harmonic Basis -/

section L2AndBasis

/-- Canonical `ℂ`-linear isometric equivalence identifying `Lp ℂ 2 μ` with the `L²`
complexification `WithLp 2 (Complexification (Lp ℝ 2 μ))`, sending `f ↦ (Re f) + i (Im f)`. -/
@[expose]
def complexLpEquivComplexification {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] WithLp 2 (Complexification (Lp ℝ 2 μ)) where
  toFun f := WithLp.toLp 2 ⟨Complex.reCLM.compLp f, Complex.imCLM.compLp f⟩
  invFun z :=
    Complex.ofRealCLM.compLp z.ofLp.re +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    apply Complexification.ext
    · apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLp (f + g), Lp.coeFn_add f g,
        Lp.coeFn_add (Complex.reCLM.compLp f) (Complex.reCLM.compLp g),
        Complex.reCLM.coeFn_compLp f, Complex.reCLM.coeFn_compLp g] with x h1 h2 h3 h4 h5
      simp only [Complexification.add_re, Pi.add_apply, Complex.reCLM_apply] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5, Complex.add_re]
    · apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLp (f + g), Lp.coeFn_add f g,
        Lp.coeFn_add (Complex.imCLM.compLp f) (Complex.imCLM.compLp g),
        Complex.imCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp g] with x h1 h2 h3 h4 h5
      simp only [Complexification.add_im, Pi.add_apply, Complex.imCLM_apply] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5, Complex.add_im]
  map_smul' c f := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    apply Complexification.ext
    · apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLp (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_sub (c.re • Complex.reCLM.compLp f) (c.im • Complex.imCLM.compLp f),
        Lp.coeFn_smul c.re (Complex.reCLM.compLp f),
        Lp.coeFn_smul c.im (Complex.imCLM.compLp f),
        Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
      simp only [RingHom.id_apply, Complexification.smul_re,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 ⊢
      rw [h1, h2, h3, h4, h5, h6, h7]
      simp [Complex.mul_re]
    · apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLp (c • f), Lp.coeFn_smul c f,
        Lp.coeFn_add (c.im • Complex.reCLM.compLp f) (c.re • Complex.imCLM.compLp f),
        Lp.coeFn_smul c.im (Complex.reCLM.compLp f),
        Lp.coeFn_smul c.re (Complex.imCLM.compLp f),
        Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5 h6 h7
      simp only [RingHom.id_apply, Complexification.smul_im,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 ⊢
      rw [h1, h2, h3, h4, h5, h6, h7]
      simp only [Complex.imCLM_apply, Complex.reCLM_apply, Complex.mul_im]
      ring
  left_inv f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp f))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp (Complex.imCLM.compLp f)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp f),
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp (Complex.imCLM.compLp f),
      Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5]
    simp only [Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
    apply Complex.ext <;> simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp]
    apply Complexification.ext
    · apply Lp.ext
      filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp z.ofLp.re +
          ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
        Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im]
        with x h1 h2 h3 h4
      rw [h1, Complex.reCLM_apply, h2, Pi.add_apply, h3, h4]
      simp [Complex.real_smul]
    · apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLp (Complex.ofRealCLM.compLp z.ofLp.re +
          ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
        Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
        Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im]
        with x h1 h2 h3 h4
      rw [h1, Complex.imCLM_apply, h2, Pi.add_apply, h3, h4]
      simp [Complex.real_smul]
  norm_map' f := by
    have hnorm_sq_real : ∀ g : Lp ℝ 2 μ, ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := fun g ↦ by
      rw [@norm_sq_eq_re_inner ℝ, L2.inner_def]
      have hcomm := (RCLike.reCLM : ℝ →L[ℝ] ℝ).integral_comp_comm (L2.integrable_inner g g)
      have hre_eq : RCLike.re (∫ a, inner ℝ (g a) (g a) ∂μ) =
          (RCLike.reCLM : ℝ →L[ℝ] ℝ) (∫ a, inner ℝ (g a) (g a) ∂μ) := rfl
      rw [hre_eq, ← hcomm]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change RCLike.re (inner ℝ (g x) (g x)) = ‖g x‖ ^ 2
      exact (@norm_sq_eq_re_inner ℝ _ _ _ _ (g x)).symm
    have hnorm_sq_complex : ∀ g : Lp ℂ 2 μ, ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := fun g ↦ by
      rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
      have hcomm := (RCLike.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm (L2.integrable_inner g g)
      have hre_eq : RCLike.re (∫ a, inner ℂ (g a) (g a) ∂μ) =
          (RCLike.reCLM : ℂ →L[ℝ] ℝ) (∫ a, inner ℂ (g a) (g a) ∂μ) := rfl
      rw [hre_eq, ← hcomm]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change RCLike.re (inner ℂ (g x) (g x)) = ‖g x‖ ^ 2
      exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (g x)).symm
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(WithLp.toLp 2 (⟨Complex.reCLM.compLp f, Complex.imCLM.compLp f⟩ :
        Complexification (Lp ℝ 2 μ)))‖ ^ 2 = ‖f‖ ^ 2
    rw [WithLp.complexification_norm_sq_eq, WithLp.ofLp_toLp,
      hnorm_sq_real, hnorm_sq_real, hnorm_sq_complex]
    have hint1 : Integrable (fun x ↦ ‖(Complex.reCLM.compLp f) x‖ ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Complex.reCLM.compLp f)).integrable_sq
    have hint2 : Integrable (fun x ↦ ‖(Complex.imCLM.compLp f) x‖ ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (Complex.imCLM.compLp f)).integrable_sq
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [Complex.reCLM.coeFn_compLp f, Complex.imCLM.coeFn_compLp f] with x hre him
    rw [hre, him, Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply, sq, sq]

@[simp]
theorem complexLpEquivComplexification_apply_re {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℂ 2 μ) :
    (complexLpEquivComplexification μ f).ofLp.re = Complex.reCLM.compLp f := rfl

@[simp]
theorem complexLpEquivComplexification_apply_im {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℂ 2 μ) :
    (complexLpEquivComplexification μ f).ofLp.im = Complex.imCLM.compLp f := rfl

@[simp]
theorem complexLpEquivComplexification_symm_toLp_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℝ 2 μ) :
    (complexLpEquivComplexification μ).symm (WithLp.toLp 2 (Complexification.ofReal f)) =
      Complex.ofRealCLM.compLp f := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  apply Complexification.ext
  · apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x h1 h2
    simp [h1, h2]
  · simp only [Complexification.ofReal_im, complexLpEquivComplexification_apply_im]
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLp (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f, Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h0
    rw [h1, h2, h0]
    simp

/-- Complexified $L^2(S^d)$ space with respect to spherical surface measure `volume.toSphere`. -/
abbrev SphereL2Complex (d : ℕ) : Type _ :=
  WithLp 2 (Complexification
    (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)))

/-- Canonical `ℂ`-linear isometric equivalence between `SphereL2Complex d` and
`Lp ℂ 2 (volume.toSphere)`. -/
@[expose]
def sphereL2ComplexEquivLp (d : ℕ) :
    SphereL2Complex d ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) :=
  (complexLpEquivComplexification _).symm

/-- Unfolding lemma for `PaperLib.SphereSobolev.sphereL2ComplexEquivLp`. -/
theorem sphereL2ComplexEquivLp_def (d : ℕ) :
    sphereL2ComplexEquivLp d = (complexLpEquivComplexification _).symm := rfl

/-- Normalized $d$-dimensional Euclidean Hausdorff measure restricted to the unit sphere
`sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`. -/
@[expose]
def sphereSurfaceMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
  (Measure.euclideanHausdorffMeasure d).restrict
    (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- Unfolding lemma for `PaperLib.SphereSobolev.sphereSurfaceMeasure`. -/
theorem sphereSurfaceMeasure_def (d : ℕ) :
    sphereSurfaceMeasure d =
      (Measure.euclideanHausdorffMeasure d).restrict
        (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := rfl

/-- On `ℝ^{d+1}`, `sphereSurfaceMeasure d` agrees with Euclidean Hausdorff measure restricted to
`frontier (ball 0 1)`. -/
theorem sphereSurfaceMeasure_eq_frontier (d : ℕ) :
    sphereSurfaceMeasure d =
      (Measure.euclideanHausdorffMeasure d).restrict
        (frontier (ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  rw [sphereSurfaceMeasure_def, frontier_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) one_ne_zero]

/-- Inclusion `((↑) : sphere 0 1 → EuclideanSpace ℝ (Fin (d + 1)))` is measure-preserving from
`volume.toSphere` to `sphereSurfaceMeasure d`. -/
theorem measurePreserving_coe_sphereSurfaceMeasure (d : ℕ) :
    MeasurePreserving ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
        EuclideanSpace ℝ (Fin (d + 1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      (sphereSurfaceMeasure d) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [sphereSurfaceMeasure_def]
  have h := (euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin (d + 1)))).symm
  simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] using h

/-- Measurable retraction sending points of `ℝ^{d+1}` on the unit sphere to themselves and other
points to `EuclideanSpace.single 0 1`. -/
@[expose]
def radialRetractSphere (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  classical
  exact fun x ↦ if hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 then ⟨x, hx⟩
    else ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

/-- Measurability of `PaperLib.SphereSobolev.radialRetractSphere`. -/
theorem measurable_radialRetractSphere (d : ℕ) : Measurable (radialRetractSphere d) := by
  classical
  exact Measurable.dite measurable_id measurable_const isClosed_sphere.measurableSet

/-- On `sphere 0 1`, `PaperLib.SphereSobolev.radialRetractSphere` acts as the identity. -/
theorem radialRetractSphere_coe (d : ℕ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    radialRetractSphere d (θ : EuclideanSpace ℝ (Fin (d + 1))) = θ := by
  classical
  simp [radialRetractSphere]

/-- Measure preservation of `PaperLib.SphereSobolev.radialRetractSphere` from
`sphereSurfaceMeasure d` to `volume.toSphere`. -/
theorem measurePreserving_radialRetractSphere (d : ℕ) :
    MeasurePreserving (radialRetractSphere d)
      (sphereSurfaceMeasure d)
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) := by
  refine ⟨measurable_radialRetractSphere d, ?_⟩
  have hmp := measurePreserving_coe_sphereSurfaceMeasure d
  have hcomp : (radialRetractSphere d) ∘
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1))) =
      id := funext (radialRetractSphere_coe d)
  rw [← hmp.map_eq, Measure.map_map (measurable_radialRetractSphere d) measurable_subtype_coe,
    hcomp, Measure.map_id]

/-- Canonical `ℂ`-linear isometric equivalence identifying `SphereL2Complex d` with
`Lp ℂ 2 (sphereSurfaceMeasure d)`. -/
@[expose]
def sphereL2ComplexEquivFrontierLp (d : ℕ) :
    SphereL2Complex d ≃ₗᵢ[ℂ] Lp ℂ 2 (sphereSurfaceMeasure d) :=
  (sphereL2ComplexEquivLp d).trans
    (Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ
      (measurePreserving_radialRetractSphere d)
      (measurePreserving_coe_sphereSurfaceMeasure d)
      (ae_of_all _ (radialRetractSphere_coe d)))

/-- Unfolding lemma for `PaperLib.SphereSobolev.sphereL2ComplexEquivFrontierLp`. -/
theorem sphereL2ComplexEquivFrontierLp_def (d : ℕ) :
    sphereL2ComplexEquivFrontierLp d =
      (sphereL2ComplexEquivLp d).trans
        (Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ
          (measurePreserving_radialRetractSphere d)
          (measurePreserving_coe_sphereSurfaceMeasure d)
          (ae_of_all _ (radialRetractSphere_coe d))) := rfl

/-- Almost-everywhere evaluation under `sphereL2ComplexEquivFrontierLp` agrees with the
complexification value on the unit sphere. -/
theorem coeFn_sphereL2ComplexEquivFrontierLp_comp_coe (d : ℕ) (f : SphereL2Complex d) :
    (fun θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        sphereL2ComplexEquivFrontierLp d f (θ : EuclideanSpace ℝ (Fin (d + 1))))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere]
      sphereL2ComplexEquivLp d f := by
  have hmp := measurePreserving_coe_sphereSurfaceMeasure d
  have h1 := hmp.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ
      (measurePreserving_radialRetractSphere d) hmp
      (ae_of_all _ (radialRetractSphere_coe d))
      (sphereL2ComplexEquivLp d f))
  filter_upwards [h1] with θ hθ
  dsimp only [sphereL2ComplexEquivFrontierLp, LinearIsometryEquiv.trans_apply]
  rw [hθ]
  change (sphereL2ComplexEquivLp d f) (radialRetractSphere d θ) = sphereL2ComplexEquivLp d f θ
  rw [radialRetractSphere_coe]

/-- Index set `Σ ℓ, Fin (dim H_ℓ(S^d))` for pure-degree spherical harmonics on `S^d`. -/
abbrev SphereHarmonicIdx (d : ℕ) : Type :=
  Σ ℓ : ℕ,
    Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ))

/-- Laplace--Beltrami eigenvalue `ℓ * (ℓ + d - 1)` on the unit `d`-sphere `S^d`. -/
@[expose]
def sphereEigenvalue (d ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)

theorem sphereEigenvalue_def (d ℓ : ℕ) :
    sphereEigenvalue d ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := rfl

@[simp]
theorem sphereEigenvalue_zero (d : ℕ) : sphereEigenvalue d 0 = 0 := by
  simp [sphereEigenvalue_def]

/-- Continuous pure-degree real spherical harmonic basis function on `S^d` representing
`MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx`. -/
def sphereHarmonicBasis (d : ℕ) (idx : SphereHarmonicIdx d) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (d + 1)) idx)).choose

theorem sphereHarmonicBasis_def (d : ℕ) (idx : SphereHarmonicIdx d) :
    sphereHarmonicBasis d idx =
      (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (d + 1)) idx)).choose :=
  by rw [sphereHarmonicBasis]

theorem sphereHarmonicBasis_mem (d : ℕ) (idx : SphereHarmonicIdx d) :
    sphereHarmonicBasis d idx ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) idx.1 :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (d + 1)) idx)).choose_spec.1

theorem toLp_sphereHarmonicBasis (d : ℕ) (idx : SphereHarmonicIdx d) :
    ContinuousMap.toLp 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) ℝ
        (sphereHarmonicBasis d idx) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx :=
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin (d + 1)) idx)).choose_spec.2

theorem integral_sphereHarmonicBasis_mul (d : ℕ) (i j : SphereHarmonicIdx d) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        sphereHarmonicBasis d i θ * sphereHarmonicBasis d j θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      if i = j then 1 else 0 := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let fᵢ := ContinuousMap.toLp 2 μ ℝ (sphereHarmonicBasis d i)
  let fⱼ := ContinuousMap.toLp 2 μ ℝ (sphereHarmonicBasis d j)
  have hint : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      sphereHarmonicBasis d i θ * sphereHarmonicBasis d j θ ∂μ = ⟪fᵢ, fⱼ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
        (sphereHarmonicBasis d i),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)
        (sphereHarmonicBasis d j)] with θ hθi hθj
    rw [hθi, hθj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint]
  dsimp only [fᵢ, fⱼ, μ]
  rw [toLp_sphereHarmonicBasis, toLp_sphereHarmonicBasis]
  exact orthonormal_iff_ite.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1))).orthonormal i j

theorem finrank_sphericalHarmonicToSphereLpSubmodule (d ℓ : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ) =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) := by
  rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def,
    ← (Submodule.equivMapOfInjective _
      (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) _).finrank_eq,
    MvPolynomial.finrank_sphericalHarmonicSubmodule]

theorem finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le (d : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin (d + 1)) ℓ) =
      (d + ℓ).choose ℓ - (d + ℓ - 2).choose (ℓ - 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, ℓ = e + 2 := ⟨ℓ - 2, by omega⟩
  rw [finrank_sphericalHarmonicToSphereLpSubmodule,
    MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
    Nat.multichoose_eq, Nat.multichoose_eq,
    show d + 1 + (e + 2) - 1 = d + (e + 2) by omega,
    show d + 1 + e - 1 = d + (e + 2) - 2 by omega,
    show e + 2 - 2 = e by omega]

/-- Density of the complexified spherical harmonic span in `SphereL2Complex d`. -/
theorem span_complexify_topologicalClosure_eq_top (d : ℕ) :
    (Submodule.span ℂ (Set.range fun idx : SphereHarmonicIdx d ↦
      WithLp.toLp 2 (Complexification.ofReal
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx)))
      ).topologicalClosure = ⊤ := by
  let b₀ := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1))
  let S : Submodule ℝ (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)) :=
    Submodule.span ℝ (Set.range b₀)
  have hS_dense : Dense (S : Set (Lp ℝ 2
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere))) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      show S.topologicalClosure = ⊤ from b₀.dense_span]
    rfl
  have hC_dense : Dense (S.complexifyL2 : Set (SphereL2Complex d)) :=
    (Submodule.dense_complexifyL2_iff S).mpr hS_dense
  let T : Submodule ℂ (SphereL2Complex d) :=
    Submodule.span ℂ (Set.range fun idx : SphereHarmonicIdx d ↦
      WithLp.toLp 2 (Complexification.ofReal (b₀ idx)))
  have hle : S.complexifyL2 ≤ T := by
    intro z hz
    obtain ⟨hre, him⟩ := (Submodule.mem_complexifyL2 S z).1 hz
    have hofReal : ∀ x ∈ S, WithLp.toLp 2 (Complexification.ofReal x) ∈ T := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨idx, rfl⟩ := hy
        exact Submodule.subset_span ⟨idx, rfl⟩
      | zero =>
        rw [Complexification.ofReal_zero]
        exact T.zero_mem
      | add x y _ _ hx' hy' =>
        have hadd : WithLp.toLp 2 (Complexification.ofReal (x + y)) =
            WithLp.toLp 2 (Complexification.ofReal x) +
              WithLp.toLp 2 (Complexification.ofReal y) := by
          apply WithLp.ofLp_injective 2; ext <;> simp
        rw [hadd]
        exact T.add_mem hx' hy'
      | smul a x _ hx' =>
        have hsm : WithLp.toLp 2 (Complexification.ofReal (a • x)) =
            (a : ℂ) • WithLp.toLp 2 (Complexification.ofReal x) := by
          apply WithLp.ofLp_injective 2; ext <;> simp
        rw [hsm]
        exact T.smul_mem (a : ℂ) hx'
    have hsplit : z = WithLp.toLp 2 (Complexification.ofReal z.ofLp.re) +
        Complex.I • WithLp.toLp 2 (Complexification.ofReal z.ofLp.im) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    rw [hsplit]
    exact T.add_mem (hofReal _ hre) (T.smul_mem Complex.I (hofReal _ him))
  rw [SetLike.ext'_iff, Submodule.topologicalClosure_coe]
  rw [dense_iff_closure_eq] at hC_dense
  exact eq_top_iff.mpr fun x _ ↦ closure_mono hle (hC_dense.ge (Set.mem_univ x))

/-- Orthonormality of the complexified pure-degree spherical harmonics in `SphereL2Complex d`. -/
theorem orthonormal_sphericalHarmonicComplex (d : ℕ) :
    Orthonormal ℂ (fun idx : SphereHarmonicIdx d ↦
      (WithLp.toLp 2 (Complexification.ofReal
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx)) :
          SphereL2Complex d)) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  have h := orthonormal_iff_ite.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1))).orthonormal i j
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, Complexification.ofReal_re,
      Complexification.ofReal_im, inner_zero_left, add_zero]
    rw [h]
    split_ifs <;> simp
  · simp only [WithLp.complexification_im_inner, Complexification.ofReal_re,
      Complexification.ofReal_im, inner_zero_left, inner_zero_right, sub_zero]
    split_ifs <;> simp

/-- Complex pure-degree orthonormal spherical harmonic Hilbert basis of `SphereL2Complex d`. -/
def sphericalHarmonicComplexHilbertBasis (d : ℕ) :
    HilbertBasis (SphereHarmonicIdx d) ℂ (SphereL2Complex d) :=
  HilbertBasis.mk (orthonormal_sphericalHarmonicComplex d)
    (span_complexify_topologicalClosure_eq_top d).ge

@[simp]
theorem sphericalHarmonicComplexHilbertBasis_apply (d : ℕ) (idx : SphereHarmonicIdx d) :
    sphericalHarmonicComplexHilbertBasis d idx =
      WithLp.toLp 2 (Complexification.ofReal
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx)) := by
  simp [sphericalHarmonicComplexHilbertBasis]

private theorem complexifyHilbertBasis_repr_ofReal {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (bR : HilbertBasis ι ℝ E) (bC : HilbertBasis ι ℂ (WithLp 2 (Complexification E))) (i : ι)
    (hi : bC i = WithLp.toLp 2 (Complexification.ofReal (bR i))) (g : E) :
    bC.repr (WithLp.toLp 2 (Complexification.ofReal g)) i = (bR.repr g i : ℂ) := by
  rw [bC.repr_apply_apply, hi, bR.repr_apply_apply]
  apply Complex.ext
  · rw [WithLp.complexification_re_inner]
    simp only [Complexification.ofReal_re, Complexification.ofReal_im,
      inner_zero_left, add_zero, Complex.ofReal_re]
  · rw [WithLp.complexification_im_inner]
    simp only [Complexification.ofReal_re, Complexification.ofReal_im,
      inner_zero_left, inner_zero_right, sub_zero, Complex.ofReal_im]

/-- Basis representation of a real-valued `SphereL2Complex d` element agrees with the real
basis representation of `MvPolynomial.sphericalHarmonicToSphereHilbertBasis`. -/
theorem sphericalHarmonicComplexHilbertBasis_repr_ofReal (d : ℕ)
    (f : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere))
    (idx : SphereHarmonicIdx d) :
    (sphericalHarmonicComplexHilbertBasis d).repr
        (WithLp.toLp 2 (Complexification.ofReal f)) idx =
      ((MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1))).repr f idx : ℂ) :=
  complexifyHilbertBasis_repr_ofReal
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)))
    (sphericalHarmonicComplexHilbertBasis d) idx
    (sphericalHarmonicComplexHilbertBasis_apply d idx) f

end L2AndBasis

/-! ### Section 2: Fractional Spherical Sobolev Scale `SphereHs d s` ($s \in \mathbb{R}$) -/

section FractionalScale

/-- Spectral weight `1 + sphereEigenvalue d idx.1 = 1 + ℓ (ℓ + d - 1) ≥ 1` on `S^d`. -/
@[expose]
def sphereWeight (d : ℕ) (idx : SphereHarmonicIdx d) : ℝ :=
  1 + sphereEigenvalue d idx.1

theorem sphereWeight_def (d : ℕ) (idx : SphereHarmonicIdx d) :
    sphereWeight d idx = 1 + sphereEigenvalue d idx.1 := rfl

theorem sphereEigenvalue_nonneg (d ℓ : ℕ) : 0 ≤ sphereEigenvalue d ℓ := by
  rw [sphereEigenvalue_def]
  cases ℓ with
  | zero => simp
  | succ m =>
    have h1 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + (d : ℝ) - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) d]
    exact mul_nonneg h1 h2

theorem one_le_sphereWeight (d : ℕ) (idx : SphereHarmonicIdx d) : 1 ≤ sphereWeight d idx := by
  rw [sphereWeight_def]
  linarith [sphereEigenvalue_nonneg d idx.1]

theorem sphereWeight_pos (d : ℕ) (idx : SphereHarmonicIdx d) : 0 < sphereWeight d idx :=
  zero_lt_one.trans_le (one_le_sphereWeight d idx)

/-- Membership predicate for the fractional spherical Sobolev space $H^s(S^d; \mathbb{C})$ on
mode sequences `ξ : SphereHarmonicIdx d → ℂ` ($s \in \mathbb{R}$):
$\sum_{\ell, m} (1 + \ell(\ell + d - 1))^s |\xi_{\ell, m}|^2 < \infty$. -/
@[expose]
def MemSphereHs (d : ℕ) (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) : Prop :=
  Summable fun idx ↦ (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2

theorem memSphereHs_def (d : ℕ) (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) :
    MemSphereHs d s ξ ↔ Summable fun idx ↦ (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2 :=
  Iff.rfl

/-- Hilbert--Sobolev norm on mode sequences `ξ : SphereHarmonicIdx d → ℂ`:
`Real.sqrt (∑' idx, (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2)`. -/
def sphereHsNorm (d : ℕ) (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) : ℝ :=
  Real.sqrt (∑' idx, (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2)

theorem sphereHsNorm_def (d : ℕ) (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) :
    sphereHsNorm d s ξ = Real.sqrt (∑' idx, (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2) := by
  rw [sphereHsNorm]

theorem sphereHsNorm_sq (d : ℕ) (s : ℝ) (ξ : SphereHarmonicIdx d → ℂ) :
    sphereHsNorm d s ξ ^ 2 = ∑' idx, (sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2 := by
  rw [sphereHsNorm_def]
  exact Real.sq_sqrt (tsum_nonneg fun idx ↦
    mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _))

/-- Membership in $H^s(S^d; \mathbb{C})$ for $L^2$ elements `f : SphereL2Complex d`. -/
def MemSphereL2Hs (d : ℕ) (s : ℝ) (f : SphereL2Complex d) : Prop :=
  MemSphereHs d s ((sphericalHarmonicComplexHilbertBasis d).repr f)

theorem memSphereL2Hs_def (d : ℕ) (s : ℝ) (f : SphereL2Complex d) :
    MemSphereL2Hs d s f ↔ MemSphereHs d s ((sphericalHarmonicComplexHilbertBasis d).repr f) := by
  rw [MemSphereL2Hs]

theorem memSphereHs_zero_of_memL2 (d : ℕ) (f : SphereL2Complex d) :
    MemSphereHs d 0 ((sphericalHarmonicComplexHilbertBasis d).repr f) := by
  rw [memSphereHs_def]
  have h := (sphericalHarmonicComplexHilbertBasis d).summable_norm_sq_inner f
  refine h.congr fun idx ↦ ?_
  rw [Real.rpow_zero, one_mul, HilbertBasis.repr_apply_apply]

/-- The complex fractional spherical Sobolev Hilbert space $H^s(S^d; \mathbb{C})$ for any
real order $s \in \mathbb{R}$, realized via summable weighted spherical-harmonic mode sequences. -/
@[ext]
structure SphereHs (d : ℕ) (s : ℝ) : Type where
  /-- Spherical-harmonic mode coefficients in `SphereHarmonicIdx d → ℂ`. -/
  coeff : SphereHarmonicIdx d → ℂ
  /-- Weighted $\ell^2$ summability witness in $H^s(S^d; \mathbb{C})$. -/
  mem : MemSphereHs d s coeff

namespace SphereHs

/-- Closure of `MemSphereHs d s` under coefficientwise negation. -/
theorem memSphereHs_neg {d : ℕ} {s : ℝ} {ξ : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d s ξ) : MemSphereHs d s (-ξ) := by
  simpa [MemSphereHs] using hξ

/-- Closure of `MemSphereHs d s` under coefficientwise addition. -/
theorem memSphereHs_add {d : ℕ} {s : ℝ} {ξ η : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d s ξ) (hη : MemSphereHs d s η) : MemSphereHs d s (ξ + η) := by
  refine Summable.of_nonneg_of_le (fun idx ↦ ?_) (fun idx ↦ ?_)
    ((hξ.mul_left 2).add (hη.mul_left 2))
  · exact mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _)
  · have htri : ‖ξ idx + η idx‖ ≤ ‖ξ idx‖ + ‖η idx‖ := norm_add_le _ _
    have hsq : ‖ξ idx + η idx‖ ^ 2 ≤ (‖ξ idx‖ + ‖η idx‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hnorm : ‖ξ idx + η idx‖ ^ 2 ≤ 2 * ‖ξ idx‖ ^ 2 + 2 * ‖η idx‖ ^ 2 := by
      nlinarith [hsq, sq_nonneg (‖ξ idx‖ - ‖η idx‖)]
    calc (sphereWeight d idx) ^ s * ‖(ξ + η) idx‖ ^ 2
        ≤ (sphereWeight d idx) ^ s * (2 * ‖ξ idx‖ ^ 2 + 2 * ‖η idx‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (sphereWeight_pos d idx).le s)
      _ = 2 * ((sphereWeight d idx) ^ s * ‖ξ idx‖ ^ 2) +
            2 * ((sphereWeight d idx) ^ s * ‖η idx‖ ^ 2) := by ring

/-- Closure of `MemSphereHs d s` under coefficientwise subtraction. -/
theorem memSphereHs_sub {d : ℕ} {s : ℝ} {ξ η : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d s ξ) (hη : MemSphereHs d s η) : MemSphereHs d s (ξ - η) := by
  simpa only [sub_eq_add_neg] using memSphereHs_add hξ (memSphereHs_neg hη)

/-- Closure of `MemSphereHs d s` under complex scalar multiplication. -/
theorem memSphereHs_smul {d : ℕ} {s : ℝ} (c : ℂ) {ξ : SphereHarmonicIdx d → ℂ}
    (hξ : MemSphereHs d s ξ) : MemSphereHs d s (c • ξ) := by
  simpa only [MemSphereHs, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_left_comm] using
    hξ.mul_left (‖c‖ ^ 2)

/-- Weighted `ℓ²` membership of `((sphereWeight d idx) ^ (s / 2)) * u.coeff idx`. -/
theorem memEll2_weighted {d : ℕ} {s : ℝ} (u : SphereHs d s) :
    Memℓp (fun idx ↦ (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) * u.coeff idx) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d _).le _), mul_pow]
  have hterm : (fun idx ↦ ((sphereWeight d idx) ^ (s / 2)) ^ 2 * ‖u.coeff idx‖ ^ 2) =
      fun idx ↦ (sphereWeight d idx) ^ s * ‖u.coeff idx‖ ^ 2 := by
    ext idx
    rw [← Real.rpow_natCast ((sphereWeight d idx) ^ (s / 2)) 2,
      ← Real.rpow_mul (sphereWeight_pos d idx).le]
    congr 2; ring
  rw [hterm]
  exact u.mem

/-- Weighted `ℓ²` mode-sequence representation of `u : SphereHs d s`. -/
@[expose]
def toLpFun {d : ℕ} {s : ℝ} (u : SphereHs d s) :
    lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 :=
  ⟨fun idx ↦ (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) * u.coeff idx, memEll2_weighted u⟩

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.toLpFun`. -/
theorem toLpFun_apply {d : ℕ} {s : ℝ} (u : SphereHs d s) (idx : SphereHarmonicIdx d) :
    toLpFun u idx = (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) * u.coeff idx := rfl

/-- Inverse weighted `ℓ²` membership in `MemSphereHs d s`. -/
theorem memSphereHs_of_lp {d : ℕ} (s : ℝ)
    (f : lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2) :
    MemSphereHs d s (fun idx ↦ (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) * f idx) := by
  rw [memSphereHs_def]
  have hf : Summable fun idx ↦ ‖f idx‖ ^ 2 := by
    have h := lp.memℓp f
    rw [memℓp_gen_iff (by norm_num)] at h
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  refine hf.congr fun idx ↦ ?_
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _), mul_pow,
    ← mul_assoc, ← Real.rpow_natCast ((sphereWeight d idx) ^ (-(s / 2))) 2,
    ← Real.rpow_mul (sphereWeight_pos d idx).le, ← Real.rpow_add (sphereWeight_pos d idx)]
  have hexp : s + -(s / 2) * (2 : ℕ) = 0 := by push_cast; ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- Inverse `ℓ²` mode-sequence map into `SphereHs d s`. -/
@[expose]
def fromLpFun {d : ℕ} (s : ℝ) (f : lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2) :
    SphereHs d s where
  coeff idx := (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) * f idx
  mem := memSphereHs_of_lp s f

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.fromLpFun`. -/
theorem coeff_fromLpFun {d : ℕ} (s : ℝ) (f : lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2)
    (idx : SphereHarmonicIdx d) :
    (fromLpFun s f).coeff idx =
      (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) * f idx := rfl

/-- Zero element of `SphereHs d s`. -/
instance instZero (d : ℕ) (s : ℝ) : Zero (SphereHs d s) where
  zero := ⟨0, by simp [MemSphereHs]⟩

/-- Pointwise modewise addition on `SphereHs d s`. -/
instance instAdd (d : ℕ) (s : ℝ) : Add (SphereHs d s) where
  add u v := ⟨u.coeff + v.coeff, memSphereHs_add u.mem v.mem⟩

/-- Pointwise modewise negation on `SphereHs d s`. -/
instance instNeg (d : ℕ) (s : ℝ) : Neg (SphereHs d s) where
  neg u := ⟨-u.coeff, memSphereHs_neg u.mem⟩

/-- Pointwise modewise subtraction on `SphereHs d s`. -/
instance instSub (d : ℕ) (s : ℝ) : Sub (SphereHs d s) where
  sub u v := ⟨u.coeff - v.coeff, memSphereHs_sub u.mem v.mem⟩

/-- Complex scalar multiplication on `SphereHs d s`. -/
instance instSMul (d : ℕ) (s : ℝ) : SMul ℂ (SphereHs d s) where
  smul c u := ⟨c • u.coeff, memSphereHs_smul c u.mem⟩

/-- Natural scalar multiplication on `SphereHs d s`. -/
instance instSMulNat (d : ℕ) (s : ℝ) : SMul ℕ (SphereHs d s) where
  smul n u := (n : ℂ) • u

/-- Integer scalar multiplication on `SphereHs d s`. -/
instance instSMulInt (d : ℕ) (s : ℝ) : SMul ℤ (SphereHs d s) where
  smul z u := (z : ℂ) • u

@[simp] theorem coeff_zero (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    (0 : SphereHs d s).coeff idx = 0 := rfl

@[simp] theorem coeff_add (d : ℕ) (s : ℝ) (u v : SphereHs d s) (idx : SphereHarmonicIdx d) :
    (u + v).coeff idx = u.coeff idx + v.coeff idx := rfl

@[simp] theorem coeff_neg (d : ℕ) (s : ℝ) (u : SphereHs d s) (idx : SphereHarmonicIdx d) :
    (-u).coeff idx = -u.coeff idx := rfl

@[simp] theorem coeff_sub (d : ℕ) (s : ℝ) (u v : SphereHs d s) (idx : SphereHarmonicIdx d) :
    (u - v).coeff idx = u.coeff idx - v.coeff idx := rfl

@[simp] theorem coeff_smul (d : ℕ) (s : ℝ) (c : ℂ) (u : SphereHs d s)
    (idx : SphereHarmonicIdx d) :
    (c • u).coeff idx = c * u.coeff idx := rfl

/-- Injectivity of `SphereHs.coeff`. -/
theorem coeff_injective (d : ℕ) (s : ℝ) :
    Function.Injective (coeff : SphereHs d s → SphereHarmonicIdx d → ℂ) :=
  fun _ _ ↦ SphereHs.ext

/-- Additive commutative group structure on `SphereHs d s`. -/
instance instAddCommGroup (d : ℕ) (s : ℝ) : AddCommGroup (SphereHs d s) :=
  (coeff_injective d s).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

/-- `ℂ`-module structure on `SphereHs d s`. -/
instance instModule (d : ℕ) (s : ℝ) : Module ℂ (SphereHs d s) :=
  (coeff_injective d s).module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical `ℂ`-linear equivalence `SphereHs d s ≃ₗ[ℂ] lp (fun _ ↦ ℂ) 2`. -/
@[expose]
def toLpLinearEquiv (d : ℕ) (s : ℝ) :
    SphereHs d s ≃ₗ[ℂ] lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 where
  toFun := toLpFun
  map_add' u v := by
    ext idx
    change toLpFun (u + v) idx = toLpFun u idx + toLpFun v idx
    simp [toLpFun, mul_add]
  map_smul' c u := by
    ext idx
    simp only [toLpFun, coeff_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring
  invFun := fromLpFun s
  left_inv u := by
    ext idx
    change (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) *
        ((((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) * u.coeff idx) = u.coeff idx
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (sphereWeight_pos d idx),
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
  right_inv f := by
    ext idx
    change (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) *
        ((((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) * f idx) = f idx
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (sphereWeight_pos d idx),
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- `ℂ`-linear map sending `u : SphereHs d s` to its weighted `ℓ²` sequence. -/
@[expose]
def toLpLinearMap (d : ℕ) (s : ℝ) :
    SphereHs d s →ₗ[ℂ] lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 :=
  (toLpLinearEquiv d s).toLinearMap

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.toLpLinearMap`. -/
theorem toLpLinearMap_apply (d : ℕ) (s : ℝ) (u : SphereHs d s) :
    toLpLinearMap d s u = toLpFun u := rfl

/-- Additive monoid homomorphism sending `u : SphereHs d s` to its weighted `ℓ²` sequence. -/
@[expose]
def toLpAddMonoidHom (d : ℕ) (s : ℝ) :
    SphereHs d s →+ lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 :=
  (toLpLinearEquiv d s).toAddMonoidHom

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.toLpAddMonoidHom`. -/
theorem toLpAddMonoidHom_apply (d : ℕ) (s : ℝ) (u : SphereHs d s) :
    toLpAddMonoidHom d s u = toLpFun u := rfl

/-- Injectivity of `SphereHs.toLpFun`. -/
theorem toLpFun_injective (d : ℕ) (s : ℝ) :
    Function.Injective (toLpFun (d := d) (s := s)) :=
  (toLpLinearEquiv d s).injective

/-- Normed additive commutative group structure on `SphereHs d s` induced from `ℓ²`. -/
instance instNormedAddCommGroup (d : ℕ) (s : ℝ) : NormedAddCommGroup (SphereHs d s) :=
  NormedAddCommGroup.induced (SphereHs d s) _ (toLpLinearEquiv d s : SphereHs d s ≃ₗ[ℂ] _)
    (toLpLinearEquiv d s).injective

/-- Norm characterization `‖u‖ = ‖toLpFun u‖` on `SphereHs d s`. -/
theorem norm_def {d : ℕ} {s : ℝ} (u : SphereHs d s) : ‖u‖ = ‖toLpFun u‖ := rfl

/-- Complex normed space structure on `SphereHs d s` induced from `ℓ²`. -/
instance instNormedSpace (d : ℕ) (s : ℝ) : NormedSpace ℂ (SphereHs d s) :=
  NormedSpace.induced ℂ _ _ (toLpLinearEquiv d s : SphereHs d s ≃ₗ[ℂ] _)

/-- Complex Hilbert inner-product structure on `SphereHs d s` induced from `ℓ²`. -/
instance instInnerProductSpace (d : ℕ) (s : ℝ) : InnerProductSpace ℂ (SphereHs d s) :=
  InnerProductSpace.induced (toLpLinearEquiv d s : SphereHs d s ≃ₗ[ℂ] _)

/-- Inner product characterization `⟪u, v⟫_ℂ = ⟪toLpFun u, toLpFun v⟫_ℂ` on `SphereHs d s`. -/
theorem inner_def {d : ℕ} {s : ℝ} (u v : SphereHs d s) :
    ⟪u, v⟫_ℂ = ⟪toLpFun u, toLpFun v⟫_ℂ := rfl

/-- Canonical `ℂ`-linear isometric equivalence `SphereHs d s ≃ₗᵢ[ℂ] lp (fun _ ↦ ℂ) 2`
multiplying the `idx`-th mode by `(sphereWeight d idx) ^ (s / 2)`. -/
@[expose]
def toLpEquiv (d : ℕ) (s : ℝ) :
    SphereHs d s ≃ₗᵢ[ℂ] lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2 :=
  { toLpLinearEquiv d s with norm_map' := fun _ ↦ rfl }

@[simp]
theorem toLpEquiv_apply (d : ℕ) (s : ℝ) (u : SphereHs d s) (idx : SphereHarmonicIdx d) :
    toLpEquiv d s u idx = (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) * u.coeff idx := rfl

@[simp]
theorem coeff_toLpEquiv_symm (d : ℕ) (s : ℝ)
    (f : lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2) (idx : SphereHarmonicIdx d) :
    ((toLpEquiv d s).symm f).coeff idx =
      (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) * f idx := rfl

/-- Completeness of `SphereHs d s`. -/
instance instCompleteSpace (d : ℕ) (s : ℝ) : CompleteSpace (SphereHs d s) :=
  (toLpEquiv d s).toIsometryEquiv.completeSpace

/-- The norm of `u : SphereHs d s` equals `sphereHsNorm d s u.coeff`. -/
theorem norm_eq_sphereHsNorm {d : ℕ} {s : ℝ} (u : SphereHs d s) :
    ‖u‖ = sphereHsNorm d s u.coeff := by
  have hlp : ‖toLpFun u‖ ^ 2 = ∑' idx, ‖toLpFun u idx‖ ^ 2 := by
    have h1 := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (toLpFun u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have h : ‖u‖ ^ 2 = sphereHsNorm d s u.coeff ^ 2 := by
    rw [norm_def, sphereHsNorm_sq, hlp]
    refine tsum_congr fun idx ↦ ?_
    simp only [toLpFun, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _), mul_pow,
      ← Real.rpow_natCast ((sphereWeight d idx) ^ (s / 2)) 2,
      ← Real.rpow_mul (sphereWeight_pos d idx).le]
    congr 2
    ring
  have hnn : 0 ≤ sphereHsNorm d s u.coeff := by
    rw [sphereHsNorm_def]
    exact Real.sqrt_nonneg _
  exact (sq_eq_sq₀ (norm_nonneg u) hnn).mp h

/-- Squared norm of `u : SphereHs d s` as a weighted series of squared mode norms. -/
theorem norm_sq_eq_tsum {d : ℕ} {s : ℝ} (u : SphereHs d s) :
    ‖u‖ ^ 2 = ∑' idx, (sphereWeight d idx) ^ s * ‖u.coeff idx‖ ^ 2 := by
  rw [norm_eq_sphereHsNorm, sphereHsNorm_sq]

/-- Inner product formula on `SphereHs d s`:
`⟪u, v⟫_ℂ = ∑' idx, ((sphereWeight d idx ^ s : ℝ) : ℂ) * star (u.coeff idx) * v.coeff idx`. -/
theorem inner_eq_tsum {d : ℕ} {s : ℝ} (u v : SphereHs d s) :
    ⟪u, v⟫_ℂ = ∑' idx, (((sphereWeight d idx) ^ s : ℝ) : ℂ) * star (u.coeff idx) * v.coeff idx := by
  rw [inner_def, lp.inner_eq_tsum]
  refine tsum_congr fun idx ↦ ?_
  rw [RCLike.inner_apply']
  dsimp only [toLpFun]
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
  have hw : (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) *
      (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) = (((sphereWeight d idx) ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (sphereWeight_pos d idx)]
    congr 2; ring
  linear_combination (star (u.coeff idx) * v.coeff idx) * hw

/-- Canonical `ℂ`-linear isometric equivalence `SphereHs d 0 ≃ₗᵢ[ℂ] SphereL2Complex d`. -/
def toL2Equiv (d : ℕ) : SphereHs d 0 ≃ₗᵢ[ℂ] SphereL2Complex d :=
  (toLpEquiv d 0).trans (sphericalHarmonicComplexHilbertBasis d).repr.symm

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.toL2Equiv`. -/
theorem toL2Equiv_def (d : ℕ) :
    toL2Equiv d = (toLpEquiv d 0).trans (sphericalHarmonicComplexHilbertBasis d).repr.symm := by
  rw [toL2Equiv]

@[simp]
theorem repr_toL2Equiv_apply (d : ℕ) (u : SphereHs d 0) (idx : SphereHarmonicIdx d) :
    (sphericalHarmonicComplexHilbertBasis d).repr (toL2Equiv d u) idx = u.coeff idx := by
  rw [toL2Equiv_def]
  change ((sphericalHarmonicComplexHilbertBasis d).repr
    ((sphericalHarmonicComplexHilbertBasis d).repr.symm (toLpEquiv d 0 u))) idx = u.coeff idx
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp

@[simp]
theorem coeff_toL2Equiv_symm_apply (d : ℕ) (f : SphereL2Complex d)
    (idx : SphereHarmonicIdx d) :
    ((toL2Equiv d).symm f).coeff idx = (sphericalHarmonicComplexHilbertBasis d).repr f idx := by
  rw [toL2Equiv_def]
  change ((toLpEquiv d 0).symm ((sphericalHarmonicComplexHilbertBasis d).repr f)).coeff idx = _
  rw [coeff_toLpEquiv_symm]
  simp

/-- Standard orthonormal basis element `single d s idx` in `SphereHs d s` supported at `idx`,
with mode amplitude `(sphereWeight d idx) ^ (-(s / 2))` so `‖single d s idx‖ = 1`. -/
def single (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) : SphereHs d s :=
  (toLpEquiv d s).symm (lp.single 2 idx (1 : ℂ))

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.single`. -/
theorem single_def (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    single d s idx = (toLpEquiv d s).symm (lp.single 2 idx (1 : ℂ)) := by
  rw [single]

@[simp]
theorem toLpEquiv_single (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    toLpEquiv d s (single d s idx) = lp.single 2 idx (1 : ℂ) := by
  rw [single_def, (toLpEquiv d s).apply_symm_apply]

theorem coeff_single (d : ℕ) (s : ℝ) (idx j : SphereHarmonicIdx d) :
    (single d s idx).coeff j =
      if j = idx then (((sphereWeight d idx) ^ (-(s / 2)) : ℝ) : ℂ) else 0 := by
  classical
  rw [single_def, coeff_toLpEquiv_symm, lp.single_apply]
  by_cases hj : j = idx
  · subst hj; simp
  · simp [hj]

theorem norm_single (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    ‖single d s idx‖ = 1 := by
  rw [single_def, LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num), norm_one]

/-- Pure spherical-harmonic basis element `basisVec d s idx` in `SphereHs d s` corresponding to
`sphericalHarmonicComplexHilbertBasis d idx`, with mode `1` at `idx` and `0` elsewhere. -/
def basisVec (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) : SphereHs d s :=
  (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) • single d s idx

/-- Unfolding lemma for `PaperLib.SphereSobolev.SphereHs.basisVec`. -/
theorem basisVec_def (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    basisVec d s idx = (((sphereWeight d idx) ^ (s / 2) : ℝ) : ℂ) • single d s idx := by
  rw [basisVec]

@[simp]
theorem coeff_basisVec (d : ℕ) (s : ℝ) (idx j : SphereHarmonicIdx d) :
    (basisVec d s idx).coeff j = if j = idx then (1 : ℂ) else 0 := by
  classical
  rw [basisVec_def, coeff_smul, coeff_single]
  split_ifs with h
  · subst h
    rw [← Complex.ofReal_mul, ← Real.rpow_add (sphereWeight_pos d j), add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  · simp

theorem norm_basisVec (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    ‖basisVec d s idx‖ = (sphereWeight d idx) ^ (s / 2) := by
  rw [basisVec_def, norm_smul, norm_single, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _)]

/-- Orthonormal Hilbert basis of `SphereHs d s` consisting of `single d s idx`. -/
def hilbertBasis (d : ℕ) (s : ℝ) :
    HilbertBasis (SphereHarmonicIdx d) ℂ (SphereHs d s) :=
  HilbertBasis.ofRepr (toLpEquiv d s)

@[simp]
theorem hilbertBasis_apply (d : ℕ) (s : ℝ) (idx : SphereHarmonicIdx d) :
    hilbertBasis d s idx = single d s idx := by
  classical
  rw [hilbertBasis, ← HilbertBasis.repr_symm_single]
  rfl

/-! #### Scale Inclusions and Spectral Compactness -/

theorem memSphereHs_mono {d : ℕ} {s t : ℝ} {ξ : SphereHarmonicIdx d → ℂ} (hst : s ≤ t)
    (hξ : MemSphereHs d t ξ) : MemSphereHs d s ξ := by
  refine Summable.of_nonneg_of_le (fun idx ↦ ?_) (fun idx ↦ ?_) hξ
  · exact mul_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le s) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_sphereWeight d idx) hst) (sq_nonneg _)

/-- Continuous linear scale inclusion `SphereHs d t →L[ℂ] SphereHs d s` for `s ≤ t`, preserving
mode coefficients, injective, and of operator norm at most `1`. -/
def inclCLM (d : ℕ) {s t : ℝ} (hst : s ≤ t) : SphereHs d t →L[ℂ] SphereHs d s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff, memSphereHs_mono hst u.mem⟩
      map_add' := fun u v ↦ by ext idx; simp
      map_smul' := fun c u ↦ by ext idx; simp }
    1
    fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine (memSphereHs_mono hst u.mem).tsum_le_tsum (fun idx ↦ ?_) u.mem
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_sphereWeight d idx) hst) (sq_nonneg _)

theorem inclCLM_def (d : ℕ) {s t : ℝ} (hst : s ≤ t) (u : SphereHs d t) :
    inclCLM d hst u = ⟨u.coeff, memSphereHs_mono hst u.mem⟩ := by
  rw [inclCLM]; rfl

@[simp]
theorem coeff_inclCLM_apply (d : ℕ) {s t : ℝ} (hst : s ≤ t) (u : SphereHs d t)
    (idx : SphereHarmonicIdx d) :
    (inclCLM d hst u).coeff idx = u.coeff idx := by
  rw [inclCLM_def]

theorem norm_inclCLM_le_self (d : ℕ) {s t : ℝ} (hst : s ≤ t) (u : SphereHs d t) :
    ‖inclCLM d hst u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum, norm_sq_eq_tsum]
  refine (memSphereHs_mono hst u.mem).tsum_le_tsum (fun idx ↦ ?_) u.mem
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_sphereWeight d idx) hst) (sq_nonneg _)

theorem opNorm_inclCLM_le (d : ℕ) {s t : ℝ} (hst : s ≤ t) :
    ‖inclCLM d hst‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_inclCLM_le_self d hst u

theorem inclCLM_injective (d : ℕ) {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (inclCLM d hst) := by
  intro u v huv
  ext idx
  exact congrArg (fun w : SphereHs d s ↦ w.coeff idx) huv

theorem inclCLM_comp (d : ℕ) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    (inclCLM d hrs).comp (inclCLM d hst) = inclCLM d (hrs.trans hst) := by
  ext1 u; ext idx; simp

@[simp]
theorem inclCLM_refl (d : ℕ) (s : ℝ) :
    inclCLM d (le_refl s) = ContinuousLinearMap.id ℂ (SphereHs d s) := by
  ext1 u; ext idx; simp

/-- The spectral weights `sphereWeight d idx` diverge to `+∞` along the cofinite filter for
every `d : ℕ` (`d = 0` via finiteness of `SphereHarmonicIdx 0`, `1 ≤ d` via finite multiplicity
of each harmonic eigenspace). -/
theorem tendsto_sphereWeight_cofinite (d : ℕ) :
    Tendsto (sphereWeight d) cofinite atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [eventually_cofinite]
  cases d with
  | zero =>
    have hfin : ∀ ℓ ≥ 2,
        IsEmpty (Fin (Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 1) ℓ))) := by
      intro ℓ hℓ
      have h0 : Module.finrank ℝ
          (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 1) ℓ) = 0 := by
        rw [finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le 0 hℓ]
        simp
      rw [h0]
      infer_instance
    have hsub : {idx : SphereHarmonicIdx 0 | ¬ B ≤ sphereWeight 0 idx} ⊆
        (((Finset.range 2).sigma fun _ ↦ Finset.univ :
          Finset (SphereHarmonicIdx 0)) : Set (SphereHarmonicIdx 0)) := by
      rintro ⟨ℓ, j⟩ _
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
      by_contra hge
      exact (hfin ℓ (Nat.not_lt.mp hge)).false j
    exact (Finset.finite_toSet _).subset hsub
  | succ d' =>
    let N : ℕ := Nat.floor (max B 0) + 1
    have hsub : {idx : SphereHarmonicIdx (d' + 1) | ¬ B ≤ sphereWeight (d' + 1) idx} ⊆
        (((Finset.range N).sigma fun _ ↦ Finset.univ :
          Finset (SphereHarmonicIdx (d' + 1))) : Set (SphereHarmonicIdx (d' + 1))) := by
      rintro ⟨ℓ, j⟩ hidx
      rw [Set.mem_ofPred_eq, not_le] at hidx
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
      have h1 : (ℓ : ℝ) ≤ sphereWeight (d' + 1) ⟨ℓ, j⟩ := by
        rw [sphereWeight_def, sphereEigenvalue_def]
        cases ℓ with
        | zero => simp
        | succ m =>
          have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + ((d' + 1 : ℕ) : ℝ) - 1 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) d']
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : (ℓ : ℝ) < max B 0 := lt_of_le_of_lt h1 (lt_of_lt_of_le hidx (le_max_left _ _))
      exact Nat.lt_of_lt_of_le (Nat.cast_lt.mp (h2.trans_le (by
        have := Nat.lt_floor_add_one (max B 0)
        exact_mod_cast this.le))) le_rfl
    exact (Finset.finite_toSet _).subset hsub

/-- **Rellich--Kondrachov spectral compactness on $S^d$**: for any `s < t`, the scale embedding
`SphereHs.inclCLM d hst : SphereHs d t →L[ℂ] SphereHs d s` is a compact linear operator. -/
theorem isCompactOperator_inclCLM (d : ℕ) {s t : ℝ} (hst : s < t) :
    IsCompactOperator (inclCLM d hst.le) := by
  let μ : SphereHarmonicIdx d → ℂ := fun idx ↦ (((sphereWeight d idx) ^ ((s - t) / 2) : ℝ) : ℂ)
  have hμ_mem : Memℓp μ ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨idx, rfl⟩
    change ‖μ idx‖ ≤ 1
    simp only [μ, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d idx).le _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_sphereWeight d idx) (by linarith)
  let diag : lp (fun _ : SphereHarmonicIdx d ↦ ℂ) ∞ := ⟨μ, hμ_mem⟩
  have hμ_zero : Tendsto (fun idx ↦ ‖diag idx‖) cofinite (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (-((t - s) / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hcomp : Tendsto (fun idx ↦ (sphereWeight d idx) ^ ((s - t) / 2)) cofinite (𝓝 0) := by
      have hfun : (fun idx ↦ (sphereWeight d idx) ^ ((s - t) / 2)) =
          (fun x : ℝ ↦ x ^ (-((t - s) / 2))) ∘ sphereWeight d := by
        ext idx; congr 1; ring
      rw [hfun]
      exact hpow.comp (tendsto_sphereWeight_cofinite d)
    simpa only [diag, μ, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (sphereWeight_pos d _).le _)] using hcomp
  have hdiag : IsCompactOperator (lp.diagonalCLM (p := 2) diag) :=
    lp.isCompactOperator_diagonalCLM diag hμ_zero
  have hfac : inclCLM d hst.le =
      (toLpEquiv d s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) diag).comp
          (toLpEquiv d t).toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 u
    apply (toLpEquiv d s).injective
    ext idx
    change toLpEquiv d s (inclCLM d hst.le u) idx =
      toLpEquiv d s ((toLpEquiv d s).symm
        ((lp.diagonalCLM (p := 2) diag) (toLpEquiv d t u))) idx
    rw [(toLpEquiv d s).apply_symm_apply, lp.diagonalCLM_apply, toLpEquiv_apply, toLpEquiv_apply,
      coeff_inclCLM_apply]
    dsimp only [diag, μ]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (sphereWeight_pos d idx)]
    congr 3
    ring
  rw [hfac]
  have hcomp1 : IsCompactOperator
      ((lp.diagonalCLM (p := 2) diag).comp
        (toLpEquiv d t).toContinuousLinearEquiv.toContinuousLinearMap :
        SphereHs d t →L[ℂ] lp (fun _ : SphereHarmonicIdx d ↦ ℂ) 2) :=
    hdiag.comp_clm (toLpEquiv d t).toContinuousLinearEquiv.toContinuousLinearMap
  exact hcomp1.clm_comp (toLpEquiv d s).symm.toContinuousLinearEquiv.toContinuousLinearMap

end SphereHs

end FractionalScale

end PaperLib.SphereSobolev

end
