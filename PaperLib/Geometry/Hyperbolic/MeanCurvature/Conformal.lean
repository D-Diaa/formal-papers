/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.CodimOneGauss
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

/-!
# Hyperbolic Mean Curvature and the Upper Half-Space Conformal Relation

Normalized scalar mean curvature for codimension-one immersions, conformal rescaling of mean
curvature under $e^{2\psi} g$, the upper half-space covariant acceleration and conformal
mean-curvature identity $H = z H_e + (N^e)_z$ in `TauCeti.UpperHalfSpace`, and concrete horosphere
($H = 1$) and vertical totally geodesic plane ($H = 0$) witnesses.

## Main declarations

* `TauCeti.Manifold.normalizedMeanCurvature`: normalized mean curvature
  $H = \frac{1}{\dim M}\langle H_\varphi, \nu\rangle$, bridged to `scalarMeanCurvature`,
  isometric equivariance, and conformal metric rescaling
  `normalizedMeanCurvature_rescale_exp_two_mul`.
* `TauCeti.UpperHalfSpace.hypModelToFin3`: canonical linear isometry equivalence
  `WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`.
* `TauCeti.UpperHalfSpace.tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt`,
  `TauCeti.UpperHalfSpace.tangentSpaceCastModel_acceleration`: Levi-Civita derivative of
  coordinate vector fields and covariant acceleration $c'' + z^{-1}(\|c'\|^2 e_z - 2 c'_z c')$.
* `TauCeti.UpperHalfSpace.euclideanParam`, `TauCeti.UpperHalfSpace.hypUnitNormal`,
  `TauCeti.UpperHalfSpace.hypParamMeanCurvature`,
  `TauCeti.UpperHalfSpace.hypParamMeanCurvature_def`,
  `TauCeti.UpperHalfSpace.hypParamMeanCurvature_eq_half_sum_orthonormal`,
  `TauCeti.UpperHalfSpace.normalizedMeanCurvature_comp_localParam_eq_hypParamMeanCurvature`:
  parametric hyperbolic unit normal, conformal relation $H = z H_e + (N^e)_z$, and bridge to
  `normalizedMeanCurvature`.
* `TauCeti.UpperHalfSpace.horosphere_hypParamMeanCurvature`,
  `TauCeti.UpperHalfSpace.verticalPlane_hypParamMeanCurvature`: concrete `H = 1` horosphere and
  `H = 0` vertical plane witnesses.
-/

@[expose] public section

open Bundle CovariantDerivative Function Manifold Metric Set WithLp
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Normalized Mean Curvature for Codimension-One Immersions -/

section NormalizedMeanCurvature

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

/-- Normalized scalar mean curvature `(dim M)⁻¹ * ⟪H_φ(x), ν⟫` of a smooth map `φ : M → N` at `x`
with respect to a normal vector `ν : T_{φ x} N`. -/
def normalizedMeanCurvature (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) : ℝ :=
  (1 / (Module.finrank ℝ E_M : ℝ)) * inner ℝ (immersionMeanCurvature I_M I_N φ x) ν

variable {I_M I_N}

/-- Definitional unfolding of `TauCeti.Manifold.normalizedMeanCurvature`. -/
theorem normalizedMeanCurvature_def (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    normalizedMeanCurvature I_M I_N φ x ν =
      (1 / (Module.finrank ℝ E_M : ℝ)) * inner ℝ (immersionMeanCurvature I_M I_N φ x) ν := by
  rfl

@[simp]
theorem normalizedMeanCurvature_zero (φ : M → N) (x : M) :
    normalizedMeanCurvature I_M I_N φ x 0 = 0 := by
  simp [normalizedMeanCurvature_def]

@[simp]
theorem normalizedMeanCurvature_neg (φ : M → N) (x : M) (ν : TangentSpace I_N (φ x)) :
    normalizedMeanCurvature I_M I_N φ x (-ν) = -normalizedMeanCurvature I_M I_N φ x ν := by
  simp [normalizedMeanCurvature_def, inner_neg_right]

/-- Scaling the normal vector scales `normalizedMeanCurvature` linearly. -/
theorem normalizedMeanCurvature_smul (φ : M → N) (x : M) (c : ℝ) (ν : TangentSpace I_N (φ x)) :
    normalizedMeanCurvature I_M I_N φ x (c • ν) = c * normalizedMeanCurvature I_M I_N φ x ν := by
  simp [normalizedMeanCurvature_def, real_inner_smul_right]; ring

/-- Bridge between `normalizedMeanCurvature` and `TauCeti.Manifold.scalarMeanCurvature`. -/
theorem normalizedMeanCurvature_eq_neg_div_scalarMeanCurvature [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (ν : TangentSpace I_N (φ x)) :
    normalizedMeanCurvature I_M I_N φ x ν =
      -(scalarMeanCurvature I_M I_N φ x ν) / (Module.finrank ℝ E_M : ℝ) := by
  rw [normalizedMeanCurvature_def, scalarMeanCurvature_def, immersionMeanCurvature_def]
  simp only [scalarSecondFundamentalForm_def, immersionSecondFundamentalFormDiag_def,
    Finset.sum_neg_distrib, neg_neg]
  rw [sum_inner]
  have hsum :
      (∑ i, inner ℝ ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
          (acceleration (leviCivitaConnection I_N N)
            (φ ∘ maximalGeodesic I_M M x (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)) 0)) ν) =
        ∑ i, inner ℝ (manifoldSecondFundamentalForm I_M I_N φ x
          (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)
          (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)) ν := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration hφ]
  rw [hsum]
  ring

/-- Local Riemannian isometry equivariance of `normalizedMeanCurvature`. -/
theorem normalizedMeanCurvature_comp_isometry [I_M.Boundaryless] [T2Space M]
    {E_N' : Type*} [NormedAddCommGroup E_N'] [NormedSpace ℝ E_N'] [FiniteDimensional ℝ E_N']
    {H_N' : Type*} [TopologicalSpace H_N'] {I_N' : ModelWithCorners ℝ E_N' H_N'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H_N' N'] [IsManifold I_N' 2 N']
    [RiemannianBundle (fun z : N' ↦ TangentSpace I_N' z)]
    [IsContMDiffRiemannianBundle I_N' 1 E_N' (fun z : N' ↦ TangentSpace I_N' z)]
    {Φ : N → N'} (hΦ : IsLocalRiemannianIsometry I_N I_N' Φ)
    {φ : M → N} (hφ : ContMDiff I_M I_N 2 φ) (x : M) (ν : TangentSpace I_N (φ x)) :
    normalizedMeanCurvature I_M I_N' (Φ ∘ φ) x (mfderiv I_N I_N' Φ (φ x) ν) =
      normalizedMeanCurvature I_M I_N φ x ν := by
  rw [normalizedMeanCurvature_def, normalizedMeanCurvature_def,
    immersionMeanCurvature_comp_isometry I_M I_N I_N' hΦ hφ x, hΦ.inner_mfderiv]

end NormalizedMeanCurvature

section ConformalRescaleMeanCurvature

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [I_M.Boundaryless] [T2Space M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]

private lemma scalarSecondFundamentalForm_rescale_diag_aux
    (g_M : ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
    (g_N : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {ψ : N → ℝ} (hψ : ContMDiff I_N 𝓘(ℝ) ∞ ψ)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ)
    (hiso : ∀ (x : M) (u v : TangentSpace I_M x),
      g_N.inner (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) = g_M.inner x u v)
    (x : M) {ν : TangentSpace I_N (φ x)}
    (hν_orth : ∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0)
    (b_i : TangentSpace I_M x)
    (hb_norm : g_M.inner x b_i b_i = 1) :
    let f_N : N → ℝ := fun y ↦ Real.exp (2 * ψ y)
    let hf_N : ContMDiff I_N 𝓘(ℝ) ∞ f_N :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hψ)
    let hf_N_pos : ∀ y, 0 < f_N y := fun y ↦ Real.exp_pos _
    let f_M : M → ℝ := fun z ↦ Real.exp (2 * ψ (φ z))
    let hf_M : ContMDiff I_M 𝓘(ℝ) ∞ f_M :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hψ.comp hφ))
    let hf_M_pos : ∀ z, 0 < f_M z := fun z ↦ Real.exp_pos _
    let g_N' := g_N.rescale f_N hf_N hf_N_pos
    let g_M' := g_M.rescale f_M hf_M hf_M_pos
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
       Bundle.instIsContMDiffRiemannianBundle g_M'
     let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
       (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
     scalarSecondFundamentalForm I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)
       (Real.exp (-ψ (φ x)) • b_i) (Real.exp (-ψ (φ x)) • b_i)) =
    Real.exp (-ψ (φ x)) *
      ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
          Bundle.instIsContMDiffRiemannianBundle g_M
        let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
          (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
        scalarSecondFundamentalForm I_M I_N φ x ν b_i b_i) +
       mvfderiv I_N ψ (φ x) ν) := by
  intro f_N hf_N hf_N_pos f_M hf_M hf_M_pos g_N' g_M'
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.of_le (by simp)).contMDiffAt
  have hsmul_step :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       scalarSecondFundamentalForm I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)
         (Real.exp (-ψ (φ x)) • b_i) (Real.exp (-ψ (φ x)) • b_i)) =
      Real.exp (-ψ (φ x)) * (Real.exp (-ψ (φ x))) ^ 2 *
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
           Bundle.instIsContMDiffRiemannianBundle g_M'
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
           (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
         scalarSecondFundamentalForm I_M I_N φ x ν b_i b_i) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M'
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
      (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [scalarSecondFundamentalForm_smul_normal,
      scalarSecondFundamentalForm_smul_left hφ2, scalarSecondFundamentalForm_smul_right hφ2]
    ring
  rw [hsmul_step]
  let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M b_i
  have hV_md : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M b_i
  have hVx : V x = b_i := FiberBundle.extend_apply_self E_M b_i
  have hproj_g : ∀ w : TangentSpace I_N (φ x),
      g_N.inner (φ x)
        ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
          (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection w))
        ν = g_N.inner (φ x) w ν := fun w ↦ by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    let K := (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ
    have hνm : ν ∈ K := by rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩; exact hν_orth u
    change inner ℝ (K.starProjection w) ν = inner ℝ w ν
    rw [K.inner_starProjection_left_eq_right w ν, K.starProjection_eq_self_iff.mpr hνm]
  have hproj_g' : ∀ w : TangentSpace I_N (φ x),
      g_N'.inner (φ x)
        ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
          (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection w))
        ν = g_N'.inner (φ x) w ν := fun w ↦ by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
    let K := (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ
    have hνm : ν ∈ K := by
      rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
      change g_N'.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0
      simp [g_N', Bundle.ContMDiffRiemannianMetric.rescale_inner, hν_orth u]
    change inner ℝ (K.starProjection w) ν = inner ℝ w ν
    rw [K.inner_starProjection_left_eq_right w ν, K.starProjection_eq_self_iff.mpr hνm]
  have hsff_g :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       scalarSecondFundamentalForm I_M I_N φ x ν b_i b_i) =
      -g_N.inner (φ x)
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
           Bundle.instIsContMDiffRiemannianBundle g_M
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
           (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
         ambientCovDerivAlong I_M I_N φ V x b_i) ν := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
      (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [scalarSecondFundamentalForm_def, ← hVx,
      manifoldSecondFundamentalForm_eq_of_section hφ2 hV_md]
    exact congrArg Neg.neg (hproj_g _)
  have hsff_g' :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       scalarSecondFundamentalForm I_M I_N φ x ν b_i b_i) =
      -g_N'.inner (φ x)
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
           Bundle.instIsContMDiffRiemannianBundle g_M'
         let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
           (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
         ambientCovDerivAlong I_M I_N φ V x b_i) ν := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M'
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
      (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [scalarSecondFundamentalForm_def, ← hVx,
      manifoldSecondFundamentalForm_eq_of_section hφ2 hV_md]
    exact congrArg Neg.neg (hproj_g' _)
  let e_N := trivializationAt E_N (TangentSpace I_N) (φ x)
  have he_N : φ x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (φ x)
  let u₀ : E_N := mvfderiv I_M (extChartAt I_N (φ x) ∘ φ) x b_i
  have hu₀_eq : e_N.symmL ℝ (φ x) u₀ = mfderiv I_M I_N φ x b_i := by
    have hcomp := mfderiv_comp_apply x
      (mdifferentiableAt_extChartAt (mem_chart_source H_N (φ x)))
      (hφ2.mdifferentiableAt (by norm_num)) b_i
    have hread : e_N.continuousLinearMapAt ℝ (φ x) (mfderiv I_M I_N φ x b_i) = u₀ := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H_N (φ x))]
      exact hcomp.symm
    rw [← hread, e_N.symmL_continuousLinearMapAt he_N]
  have hamb_diff :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       ambientCovDerivAlong I_M I_N φ V x b_i) =
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       ambientCovDerivAlong I_M I_N φ V x b_i) +
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       conformalConnectionTensor I_N f_N (φ x) (mfderiv I_M I_N φ x b_i)
         (mfderiv I_M I_N φ x b_i)) := by
    let Y_loc : Π y : N, TangentSpace I_N y := fun y ↦ e_N.symm y u₀
    have hY_md : MDiffAt (T% Y_loc) (φ x) := by
      refine (e_N.mdifferentiableAt_section_iff I_N Y_loc he_N).mpr ?_
      have hev : (fun y ↦ (e_N ⟨y, Y_loc y⟩).2) =ᶠ[𝓝 (φ x)] fun _ ↦ u₀ := by
        filter_upwards [e_N.open_baseSet.mem_nhds he_N] with y hy
        exact congrArg Prod.snd (e_N.apply_mk_symm hy u₀)
      exact mdifferentiableAt_const.congr_of_eventuallyEq hev
    have hcov_diff := g_N.leviCivitaConnection_rescale_apply (n := ∞) (by simp) hf_N hf_N_pos hY_md
      (e_N.symm (φ x) u₀)
    have hY_at : Y_loc (φ x) = mfderiv I_M I_N φ x b_i :=
      (e_N.symmL_apply (R := ℝ) he_N u₀).symm.trans hu₀_eq
    have hsymm_eq : e_N.symm (φ x) u₀ = mfderiv I_M I_N φ x b_i := hY_at
    rw [hY_at, hsymm_eq] at hcov_diff
    have hc_g :
        (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
           (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
         (leviCivitaConnection I_N N) Y_loc (φ x) (e_N.symm (φ x) u₀)) =
        e_N.symmL ℝ (φ x)
          (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
             (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
           christoffelMap (Module.finBasis ℝ E_N)
             ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
             (φ x) u₀ u₀) := by
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
        (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      rw [e_N.symmL_apply he_N]
      exact covariantDerivative_symm_apply_symm (Module.finBasis ℝ E_N)
        ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet)) he_N u₀ u₀
    have hc_g' :
        (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
         let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
           (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
         (leviCivitaConnection I_N N) Y_loc (φ x) (e_N.symm (φ x) u₀)) =
        e_N.symmL ℝ (φ x)
          (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
             (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
           christoffelMap (Module.finBasis ℝ E_N)
             ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
             (φ x) u₀ u₀) := by
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
        (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      rw [e_N.symmL_apply he_N]
      exact covariantDerivative_symm_apply_symm (Module.finBasis ℝ E_N)
        ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet)) he_N u₀ u₀
    have hcoord_g :=
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       continuousLinearMapAt_ambientCovDerivAlong hφ2 hV_md b_i)
    have hcoord_g' :=
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       continuousLinearMapAt_ambientCovDerivAlong hφ2 hV_md b_i)
    rw [hVx] at hcoord_g hcoord_g'
    change e_N.continuousLinearMapAt ℝ (φ x) _ = _ at hcoord_g hcoord_g'
    have heq_coord :
        e_N.continuousLinearMapAt ℝ (φ x)
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
             Bundle.instIsContMDiffRiemannianBundle g_M'
           let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
             (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
           ambientCovDerivAlong I_M I_N φ V x b_i) =
        e_N.continuousLinearMapAt ℝ (φ x)
          ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
              Bundle.instIsContMDiffRiemannianBundle g_M
            let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
              (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
            ambientCovDerivAlong I_M I_N φ V x b_i) +
           (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
            conformalConnectionTensor I_N f_N (φ x) (mfderiv I_M I_N φ x b_i)
              (mfderiv I_M I_N φ x b_i))) := by
      rw [hcoord_g', map_add, hcoord_g]
      have hchris :
          e_N.continuousLinearMapAt ℝ (φ x)
            (e_N.symmL ℝ (φ x)
              (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) :=
                 ⟨g_N'.toRiemannianMetric⟩
               let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
                 (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
               christoffelMap (Module.finBasis ℝ E_N)
                 ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
                 (φ x) u₀ u₀)) =
          e_N.continuousLinearMapAt ℝ (φ x)
            (e_N.symmL ℝ (φ x)
              (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
               let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
                 (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
               christoffelMap (Module.finBasis ℝ E_N)
                 ((leviCivitaConnection I_N N).isCovariantDerivativeOn (s := e_N.baseSet))
                 (φ x) u₀ u₀) +
             (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
              conformalConnectionTensor I_N f_N (φ x) (mfderiv I_M I_N φ x b_i)
                (mfderiv I_M I_N φ x b_i))) := by
        rw [← hc_g', ← hc_g, hsymm_eq, hcov_diff]
      rw [e_N.continuousLinearMapAt_symmL he_N, map_add,
        e_N.continuousLinearMapAt_symmL he_N] at hchris
      rw [hchris]; abel
    exact (e_N.continuousLinearEquivAt ℝ (φ x) he_N).injective <| by
      simpa only [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ he_N] using heq_coord
  have hconf_pair :
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       g_N.inner (φ x)
         (conformalConnectionTensor I_N f_N (φ x) (mfderiv I_M I_N φ x b_i)
           (mfderiv I_M I_N φ x b_i)) ν) =
      -mvfderiv I_N ψ (φ x) ν := by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    change inner ℝ (conformalConnectionTensor I_N (fun y ↦ Real.exp (2 * ψ y)) (φ x)
      (mfderiv I_M I_N φ x b_i) (mfderiv I_M I_N φ x b_i)) ν = -mvfderiv I_N ψ (φ x) ν
    rw [conformalConnectionTensor_exp_two_mul_apply,
      inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have horth_b : inner ℝ (mfderiv I_M I_N φ x b_i) ν = 0 := hν_orth b_i
    have hiso_b : inner ℝ (mfderiv I_M I_N φ x b_i) (mfderiv I_M I_N φ x b_i) = 1 :=
      (hiso x b_i b_i).trans hb_norm
    rw [horth_b, mul_zero, add_zero, zero_sub, hiso_b, one_mul, inner_mgradient ν]
  rw [hsff_g', hamb_diff, hsff_g]
  have hg'_val : ∀ w : TangentSpace I_N (φ x),
      g_N'.inner (φ x) w ν = Real.exp (2 * ψ (φ x)) * g_N.inner (φ x) w ν := fun w ↦ by
    simp [g_N', f_N]
  have hg_add : ∀ w₁ w₂ : TangentSpace I_N (φ x),
      g_N.inner (φ x) (w₁ + w₂) ν = g_N.inner (φ x) w₁ ν + g_N.inner (φ x) w₂ ν := fun w₁ w₂ ↦ by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    exact inner_add_left w₁ w₂ ν
  rw [hg'_val, hg_add, hconf_pair]
  have hexp : Real.exp (-ψ (φ x)) * (Real.exp (-ψ (φ x))) ^ 2 * Real.exp (2 * ψ (φ x)) =
      Real.exp (-ψ (φ x)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp (-ψ (φ x)) * (Real.exp (-ψ (φ x))) ^ 2 *
        -(Real.exp (2 * ψ (φ x)) * (g_N.inner (φ x) _ ν + -mvfderiv I_N ψ (φ x) ν))
      = (Real.exp (-ψ (φ x)) * (Real.exp (-ψ (φ x))) ^ 2 * Real.exp (2 * ψ (φ x))) *
          (-g_N.inner (φ x) _ ν + mvfderiv I_N ψ (φ x) ν) := by ring
    _ = Real.exp (-ψ (φ x)) * (-g_N.inner (φ x) _ ν + mvfderiv I_N ψ (φ x) ν) := by
        rw [hexp]

/-- **Conformal rescaling of normalized mean curvature** under $\tilde g = e^{2\psi} g$: for any
$C^\infty$ isometric immersion $\varphi : (M, g_M) \to (N, g_N)$ with $\dim M > 0$ and any
normal $\nu \in (d\varphi_x(T_x M))^\perp$, the rescaled normalized mean curvature along
$e^{-\psi(\varphi x)}\nu$ satisfies
$\tilde H(e^{-\psi}\nu) = e^{-\psi}(H(\nu) - \langle \nu, \nabla^{g_N}\psi(\varphi x)\rangle)$.
-/
theorem normalizedMeanCurvature_rescale_exp_two_mul
    (g_M : ContMDiffRiemannianMetric I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x))
    (g_N : ContMDiffRiemannianMetric I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y))
    {ψ : N → ℝ} (hψ : ContMDiff I_N 𝓘(ℝ) ∞ ψ)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ)
    (hiso : ∀ (x : M) (u v : TangentSpace I_M x),
      g_N.inner (φ x) (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) = g_M.inner x u v)
    (hdim : 0 < Module.finrank ℝ E_M) (x : M)
    {ν : TangentSpace I_N (φ x)}
    (hν_orth : ∀ u : TangentSpace I_M x, g_N.inner (φ x) (mfderiv I_M I_N φ x u) ν = 0) :
    let f_N : N → ℝ := fun y ↦ Real.exp (2 * ψ y)
    let hf_N : ContMDiff I_N 𝓘(ℝ) ∞ f_N :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hψ)
    let hf_N_pos : ∀ y, 0 < f_N y := fun y ↦ Real.exp_pos _
    let f_M : M → ℝ := fun z ↦ Real.exp (2 * ψ (φ z))
    let hf_M : ContMDiff I_M 𝓘(ℝ) ∞ f_M :=
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hψ.comp hφ))
    let hf_M_pos : ∀ z, 0 < f_M z := fun z ↦ Real.exp_pos _
    let g_N' := g_N.rescale f_N hf_N hf_N_pos
    let g_M' := g_M.rescale f_M hf_M hf_M_pos
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
       Bundle.instIsContMDiffRiemannianBundle g_M'
     let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
     let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
       (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
     normalizedMeanCurvature I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)) =
    Real.exp (-ψ (φ x)) *
      ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
          Bundle.instIsContMDiffRiemannianBundle g_M
        let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
          (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
        normalizedMeanCurvature I_M I_N φ x ν) -
       (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
        g_N.inner (φ x) ν (mgradient I_N ψ (φ x)))) := by
  intro f_N hf_N hf_N_pos f_M hf_M hf_M_pos g_N' g_M'
  have hφ2 : ContMDiffAt I_M I_N 2 φ x := (hφ.of_le (by simp)).contMDiffAt
  have hdim_ne : (Module.finrank ℝ E_M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  let b :=
    (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
     stdOrthonormalBasis ℝ (TangentSpace I_M x))
  have hb_inner : ∀ i j, g_M.inner x (b i) (b j) = if i = j then 1 else 0 := fun i j ↦ by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    exact orthonormal_iff_ite.mp b.orthonormal i j
  obtain ⟨b', hb'⟩ := g_M.exists_orthonormalBasis_rescale hf_M hf_M_pos b
  have hb'_eq : ∀ i, b' i = Real.exp (-ψ (φ x)) • b i := fun i ↦ by
    rw [hb' i]
    have hsq : Real.sqrt (f_M x) = Real.exp (ψ (φ x)) := by
      rw [show f_M x = Real.exp (ψ (φ x)) ^ 2 by simp [f_M, ← Real.exp_nat_mul, mul_comm]]
      exact Real.sqrt_sq (Real.exp_pos _).le
    rw [hsq, ← Real.exp_neg]
  have hν_grad :
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       g_N.inner (φ x) ν (mgradient I_N ψ (φ x))) = mvfderiv I_N ψ (φ x) ν := by
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    exact inner_mgradient_right ν
  have hdiag (i : Fin (Module.finrank ℝ (TangentSpace I_M x))) :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       scalarSecondFundamentalForm I_M I_N φ x (Real.exp (-ψ (φ x)) • ν) (b' i) (b' i)) =
      Real.exp (-ψ (φ x)) *
        ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
            Bundle.instIsContMDiffRiemannianBundle g_M
          let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
            (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
          scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b i)) + mvfderiv I_N ψ (φ x) ν) := by
    rw [hb'_eq i]
    exact scalarSecondFundamentalForm_rescale_diag_aux g_M g_N hψ hφ hiso x hν_orth (b i)
      (by simpa using hb_inner i i)
  have hLHS :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M'
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       normalizedMeanCurvature I_M I_N φ x (Real.exp (-ψ (φ x)) • ν)) =
      -(∑ i, Real.exp (-ψ (φ x)) *
          ((let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
              Bundle.instIsContMDiffRiemannianBundle g_M
            let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
              (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
            scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b i)) + mvfderiv I_N ψ (φ x) ν)) /
        (Module.finrank ℝ E_M : ℝ) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M'
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N'.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
      (Bundle.instIsContMDiffRiemannianBundle g_N').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [normalizedMeanCurvature_eq_neg_div_scalarMeanCurvature hφ2,
      scalarMeanCurvature_eq_sum hφ2 _ b']
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hdiag i
  have hRHS :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
         Bundle.instIsContMDiffRiemannianBundle g_M
       let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
         (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
       normalizedMeanCurvature I_M I_N φ x ν) =
      -(∑ i,
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
             Bundle.instIsContMDiffRiemannianBundle g_M
           let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
           let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
             (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
           scalarSecondFundamentalForm I_M I_N φ x ν (b i) (b i))) /
        (Module.finrank ℝ E_M : ℝ) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I_M z) := ⟨g_M.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_M ∞ E_M (fun z : M ↦ TangentSpace I_M z) :=
      Bundle.instIsContMDiffRiemannianBundle g_M
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace I_N y) := ⟨g_N.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
      (Bundle.instIsContMDiffRiemannianBundle g_N).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    rw [normalizedMeanCurvature_eq_neg_div_scalarMeanCurvature hφ2, scalarMeanCurvature_def]
  have hcard :
      ((Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I_M x)))).card : ℝ) =
        Module.finrank ℝ E_M := by
    simp [TauCeti.finrank_tangentSpace]
  rw [hLHS, hRHS, hν_grad, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, hcard]
  field_simp [hdim_ne]
  ring

end ConformalRescaleMeanCurvature

end TauCeti.Manifold

namespace TauCeti.UpperHalfSpace

open TauCeti.Manifold

/-! ### 2. Euclidean Model Equivalence for 3D Upper Half-Space -/

section ModelEquiv

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)

/-- Canonical linear isometry equivalence between the upper half-space model space
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)` and `EuclideanSpace ℝ (Fin 3)`. -/
def hypModelToFin3 : P₃ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![v.fst 0, v.fst 1, v.snd]
  invFun w := toLp 2 (toLp 2 ![w 0, w 1], w 2)
  left_inv v := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ rfl
    ext k; fin_cases k <;> simp
  right_inv w := by
    ext k; fin_cases k <;> simp
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' c v := by ext k; fin_cases k <;> simp
  norm_map' v := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change (v.fst 0) ^ 2 + (v.fst 1) ^ 2 + v.snd ^ 2 = (v.fst 0) ^ 2 + (v.fst 1) ^ 2 + v.snd ^ 2
    ring

@[simp, grind =]
theorem hypModelToFin3_apply_zero (v : P₃) : hypModelToFin3 v 0 = v.fst 0 := rfl

@[simp, grind =]
theorem hypModelToFin3_apply_one (v : P₃) : hypModelToFin3 v 1 = v.fst 1 := rfl

@[simp, grind =]
theorem hypModelToFin3_apply_two (v : P₃) : hypModelToFin3 v 2 = v.snd := rfl

@[simp, grind =]
theorem hypModelToFin3_symm_apply_fst_zero (w : ℝ³) :
    (hypModelToFin3.symm w).fst 0 = w 0 := rfl

@[simp, grind =]
theorem hypModelToFin3_symm_apply_fst_one (w : ℝ³) :
    (hypModelToFin3.symm w).fst 1 = w 1 := rfl

@[simp, grind =]
theorem hypModelToFin3_symm_apply_snd (w : ℝ³) :
    (hypModelToFin3.symm w).snd = w 2 := rfl

@[simp]
theorem hypModelToFin3_toLp_zero_one :
    hypModelToFin3 (toLp 2 ((0 : ℝ²), (1 : ℝ))) = EuclideanSpace.single (2 : Fin 3) 1 := by
  ext k; fin_cases k <;> simp [EuclideanSpace.single]

@[simp]
theorem hypModelToFin3_symm_single_two :
    hypModelToFin3.symm (EuclideanSpace.single (2 : Fin 3) 1) =
      toLp 2 ((0 : ℝ²), (1 : ℝ)) := by
  rw [← hypModelToFin3_toLp_zero_one, LinearIsometryEquiv.symm_apply_apply]

end ModelEquiv

/-! ### 3. Covariant Derivative and Acceleration in Upper Half-Space -/

section ConnectionAndAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

omit [FiniteDimensional ℝ E] in
/-- Directional derivative of `g ∘ coe : UpperHalfSpace E → F` along `u` when `g` has Fréchet
derivative `L` at `(x : P)`. -/
theorem mvfderiv_coe_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → F} {L : P →L[ℝ] F} (x : UpperHalfSpace E) (hg : HasFDerivAt g L (x : P))
    (u : TangentSpace J x) :
    mvfderiv J (g ∘ coe) x u = L (tangentSpaceCastModel J x u) := by
  have hcoe_ev :
      (fun y : P ↦ (coe ((extChartAt J x).symm y) : P)) =ᶠ[𝓝 (extChartAt J x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := J) x] with y hy
    calc (coe ((extChartAt J x).symm y) : P)
        = extChartAt J x ((extChartAt J x).symm y) := by simp [extChartAt]
      _ = y := (extChartAt J x).right_inv hy
  have hf_ev : ((g ∘ coe) ∘ (extChartAt J x).symm) =ᶠ[𝓝 (extChartAt J x x)] g :=
    hcoe_ev.fun_comp g
  have hext_x : extChartAt J x x = (x : P) := by simp [extChartAt]
  have hgd : DifferentiableAt ℝ g (extChartAt J x x) := by
    rw [hext_x]; exact hg.differentiableAt
  have hf_diff : DifferentiableAt ℝ ((g ∘ coe) ∘ (extChartAt J x).symm) (extChartAt J x x) :=
    hgd.congr_of_eventuallyEq hf_ev
  have hf_md : MDifferentiableAt J 𝓘(ℝ, F) (g ∘ coe) x :=
    TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hf_diff
  have h1 := hf_md.tangentSpaceCastModel_mfderiv_apply u
  have hwr : writtenInExtChartAt J 𝓘(ℝ, F) x (g ∘ coe) = (g ∘ coe) ∘ (extChartAt J x).symm := by
    ext y; simp [writtenInExtChartAt]
  rw [hwr, hf_ev.fderiv_eq, hext_x, hg.fderiv] at h1
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact (NormedSpace.fromTangentSpace_apply _ _).symm.trans h1

/-- Coordinate formula for the Levi-Civita derivative of any vector field `X` represented in upper
half-space coordinates by `f : P → P` with `HasFDerivAt f L (x : P)`. -/
theorem tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt
    {X : Π y : UpperHalfSpace E, TangentSpace J y} {f : P → P} {L : P →L[ℝ] P}
    (x : UpperHalfSpace E) (hX : ∀ y, tangentSpaceCastModel J y (X y) = f (y : P))
    (hf : HasFDerivAt f L (x : P)) (u : TangentSpace J x) :
    tangentSpaceCastModel J x (leviCivitaConnection J (UpperHalfSpace E) X x u) =
      L (tangentSpaceCastModel J x u) +
        (height x)⁻¹ • (inner ℝ (tangentSpaceCastModel J x u) (f (x : P)) • toLp 2 (0, 1) -
          (tangentSpaceCastModel J x u).snd • f (x : P) -
          (f (x : P)).snd • tangentSpaceCastModel J x u) := by
  let b := Module.finBasis ℝ P
  let c : Fin (Module.finrank ℝ P) → UpperHalfSpace E → ℝ := fun i y ↦ b.repr (f (y : P)) i
  have hX_sum : X = ∑ i, c i • constantField (b i) := by
    funext y
    apply (tangentSpaceCastModel J y).injective
    rw [hX y, Finset.sum_apply]
    simp only [Pi.smul_apply', map_sum, map_smul, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply, c]
    exact (b.sum_repr (f (y : P))).symm
  have hci_md (i : Fin (Module.finrank ℝ P)) : MDifferentiableAt J 𝓘(ℝ) (c i) x := by
    have hc_eq : c i = (fun p : P ↦ b.repr (f p) i) ∘ coe := rfl
    rw [hc_eq]
    exact (((b.coord i).toContinuousLinearMap.hasFDerivAt.comp (x : P)
      hf).differentiableAt.mdifferentiableAt).comp x (contMDiff_coe.mdifferentiableAt (by simp))
  have hconst_md (i : Fin (Module.finrank ℝ P)) :
      MDifferentiableAt J (J).tangent (T% (constantField (b i))) x :=
    (contMDiff_constantField (b i) x).mdifferentiableAt (by simp)
  have hterm_md (i : Fin (Module.finrank ℝ P)) :
      MDifferentiableAt J (J).tangent (T% (c i • constantField (b i))) x :=
    (hci_md i).smul_section (hconst_md i)
  have hmv (i : Fin (Module.finrank ℝ P)) :
      mvfderiv J (c i) x u = b.repr (L (tangentSpaceCastModel J x u)) i := by
    have hfc : HasFDerivAt (fun p : P ↦ b.repr (f p) i)
        ((b.coord i).toContinuousLinearMap.comp L) (x : P) :=
      (b.coord i).toContinuousLinearMap.hasFDerivAt.comp (x : P) hf
    change mvfderiv J ((fun p : P ↦ b.repr (f p) i) ∘ coe) x u = _
    rw [mvfderiv_coe_comp_apply x hfc u]
    simp [Module.Basis.coord_apply]
  rw [hX_sum, TauCeti.Manifold.covariantDerivative_sum
    (leviCivitaConnection J (UpperHalfSpace E)).isCovariantDerivativeOnUniv (mem_univ x)
    (fun i _ ↦ hterm_md i)]
  simp only [_root_.sum_apply, map_sum]
  have hterm_eq (i : Fin (Module.finrank ℝ P)) :
      tangentSpaceCastModel J x
          (leviCivitaConnection J (UpperHalfSpace E) (c i • constantField (b i)) x u) =
        c i x • ((height x)⁻¹ • (inner ℝ (tangentSpaceCastModel J x u) (b i) • toLp 2 (0, 1) -
            (tangentSpaceCastModel J x u).snd • b i - (b i).snd • tangentSpaceCastModel J x u)) +
          b.repr (L (tangentSpaceCastModel J x u)) i • b i := by
    rw [(leviCivitaConnection J (UpperHalfSpace E)).covariantDerivative_smul_section_apply
      (hci_md i) (hconst_md i) u, map_add, map_smul, map_smul, hmv i]
    congr 1
    · congr 1
      have hcast : u = (tangentSpaceCastModel J x).symm (tangentSpaceCastModel J x u) :=
        ((tangentSpaceCastModel J x).symm_apply_apply u).symm
      conv_lhs => rw [hcast, leviCivitaConnection_const_apply]
    · simp only [constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hterm_eq, Finset.sum_add_distrib]
  have hsumL :
      ∑ i, b.repr (L (tangentSpaceCastModel J x u)) i • b i = L (tangentSpaceCastModel J x u) :=
    b.sum_repr _
  have hsum_c : ∑ i, c i x • b i = f (x : P) := b.sum_repr _
  have hsum_inner :
      ∑ i, c i x • inner ℝ (tangentSpaceCastModel J x u) (b i) =
        inner ℝ (tangentSpaceCastModel J x u) (f (x : P)) := by
    rw [← hsum_c, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, smul_eq_mul]
  have hsum_snd : ∑ i, c i x • (b i).snd = (f (x : P)).snd := by
    have h2 := congrArg (WithLp.sndL 2 ℝ E ℝ) hsum_c
    simpa only [map_sum, map_smul, WithLp.sndL_apply, smul_eq_mul] using h2
  rw [hsumL, add_comm]
  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · rw [← hsum_inner, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_smul]; congr 1; ring
    · rw [← hsum_c, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_smul]; congr 1; ring
  · rw [← hsum_snd, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_smul]; congr 1; ring

/-- **Covariant acceleration formula in upper half-space.** For any `C²` curve
`γ : ℝ → UpperHalfSpace E` at `t`, writing `c r = (γ r : WithLp 2 (E × ℝ))`, its Levi-Civita
covariant acceleration equals `c''(t) + (height (γ t))⁻¹ (‖c'(t)‖² e_z - 2 c'_z(t) c'(t))`. -/
theorem tangentSpaceCastModel_acceleration {γ : ℝ → UpperHalfSpace E} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) J 2 γ t) :
    let c : ℝ → P := fun r ↦ (γ r : P)
    tangentSpaceCastModel J (γ t)
        (acceleration (leviCivitaConnection J (UpperHalfSpace E)) γ t) =
      deriv (deriv c) t +
        (height (γ t))⁻¹ • (‖deriv c t‖ ^ 2 • toLp 2 (0, 1) -
          (2 * (deriv c t).snd) • deriv c t) := by
  intro c
  obtain ⟨U, hU_at, hU_open, htU⟩ :=
    _root_.eventually_nhds_iff.mp ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hγ)
  have hU_nhds : U ∈ 𝓝 t := hU_open.mem_nhds htU
  have hγ_on : ContMDiffOn 𝓘(ℝ, ℝ) J 2 γ U := fun r hr ↦ (hU_at r hr).contMDiffWithinAt
  let e := trivializationAt P (TangentSpace J) (γ t)
  have hmem : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt P (TangentSpace J) (γ t)
  have hacc := accelerationWithin_eq_symmL (leviCivitaConnection J (UpperHalfSpace E)) γ
    hU_open.uniqueDiffOn hγ_on htU hmem
  have hacc' := congrArg (e.continuousLinearMapAt ℝ (γ t)) hacc
  rw [← accelerationWithin_of_mem_nhds (leviCivitaConnection J (UpperHalfSpace E)) γ hU_nhds]
  have hread : tangentSpaceCastModel J (γ t)
      (accelerationWithin (leviCivitaConnection J (UpperHalfSpace E)) γ U t) =
      e.continuousLinearMapAt ℝ (γ t)
        (accelerationWithin (leviCivitaConnection J (UpperHalfSpace E)) γ U t) :=
    (TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self (I := J) (γ t) _).symm
  rw [hread]
  rw [e.continuousLinearMapAt_symmL hmem] at hacc'
  rw [hacc']
  have hext : (extChartAt J (γ t) ∘ γ) = c := by funext r; simp [c, extChartAt]
  have hev_d : derivWithin c U =ᶠ[𝓝 t] deriv c :=
    Filter.eventually_of_mem hU_nhds fun r hr ↦ derivWithin_of_isOpen hU_open hr
  have hdw : derivWithin (derivWithin c U) U t = deriv (deriv c) t := by
    rw [derivWithin_of_isOpen hU_open htU, hev_d.deriv_eq]
  rw [hext, hdw, derivWithin_of_isOpen hU_open htU, christoffelMap_leviCivitaConnection_apply,
    real_inner_self_eq_norm_sq]
  congr 1
  congr 1
  module

end ConnectionAndAcceleration

/-! ### 4. Conformal Mean Curvature Identity in 3D Upper Half-Space -/

section ConformalMeanCurvature

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "J₃" => 𝓘(ℝ, P₃)
local notation "H³" => UpperHalfSpace ℝ²

/-- Euclidean `ℝ³`-valued coordinate expression of a map `φ : ℝ² → H³`. -/
def euclideanParam (φ : ℝ² → H³) (q : ℝ²) : ℝ³ :=
  hypModelToFin3 (φ q : P₃)

theorem euclideanParam_def (φ : ℝ² → H³) (q : ℝ²) :
    euclideanParam φ q = hypModelToFin3 (φ q : P₃) := rfl

/-- Regularity bridge: if `φ : ℝ² → H³` is `C^n` at `p`, then `euclideanParam φ : ℝ² → ℝ³` is
`ContDiffAt ℝ n` at `p`. -/
theorem contDiffAt_euclideanParam {n : ℕ∞ω} {φ : ℝ² → H³} {p : ℝ²}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ n φ p) :
    ContDiffAt ℝ n (euclideanParam φ) p :=
  (hypModelToFin3.toContinuousLinearEquiv.contDiff.contDiffAt (n := n)).comp p
    (contMDiffAt_iff_contDiffAt.mp ((contMDiff_coe.of_le le_top (φ p)).comp p hφ))

/-- Differential bridge identifying `mfderiv` into `H³` with `fderiv ℝ (euclideanParam φ)`. -/
theorem hypModelToFin3_tangentSpaceCastModel_mfderiv {φ : ℝ² → H³} {p : ℝ²}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ φ p) (v : ℝ²) :
    hypModelToFin3 (tangentSpaceCastModel J₃ (φ p)
        (mfderiv 𝓘(ℝ, ℝ²) J₃ φ p (v : TangentSpace 𝓘(ℝ, ℝ²) p))) =
      fderiv ℝ (euclideanParam φ) p v := by
  have h1 := hφ.tangentSpaceCastModel_mfderiv_apply (v : TangentSpace 𝓘(ℝ, ℝ²) p)
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ²) J₃ p φ = fun q : ℝ² ↦ (φ q : P₃) := by
    ext q; simp [writtenInExtChartAt, extChartAt]
  have hext : extChartAt 𝓘(ℝ, ℝ²) p p = p := by simp
  rw [hwr, hext] at h1
  have hv : tangentSpaceCastModel 𝓘(ℝ, ℝ²) p (v : TangentSpace 𝓘(ℝ, ℝ²) p) = v :=
    NormedSpace.fromTangentSpace_apply p v
  rw [h1, hv]
  have hf_eq : (fun q ↦ hypModelToFin3 (φ q : P₃)) =
      hypModelToFin3.toContinuousLinearEquiv ∘ fun q ↦ (φ q : P₃) := rfl
  change _ = fderiv ℝ (fun q ↦ hypModelToFin3 (φ q : P₃)) p v
  rw [hf_eq, hypModelToFin3.toContinuousLinearEquiv.comp_fderiv]
  rfl

/-- Hyperbolic inner product of tangent vectors to `H³` in terms of `hypModelToFin3`. -/
theorem hypModelToFin3_inner_tangentSpaceCastModel (x : H³) (u w : TangentSpace J₃ x) :
    inner ℝ u w =
      inner ℝ (hypModelToFin3 (tangentSpaceCastModel J₃ x u))
        (hypModelToFin3 (tangentSpaceCastModel J₃ x w)) / height x ^ 2 := by
  rw [inner_def, hypModelToFin3.inner_map_map]

/-- Hyperbolic unit normal `z N^e` to a parametrized surface `φ : ℝ² → H³` at `p`. -/
def hypUnitNormal (φ : ℝ² → H³) (p : ℝ²) : TangentSpace J₃ (φ p) :=
  (tangentSpaceCastModel J₃ (φ p)).symm
    (height (φ p) • hypModelToFin3.symm (ParametricSurface.unitNormal (euclideanParam φ) p))

theorem hypUnitNormal_def (φ : ℝ² → H³) (p : ℝ²) :
    hypUnitNormal φ p = (tangentSpaceCastModel J₃ (φ p)).symm
      (height (φ p) • hypModelToFin3.symm (ParametricSurface.unitNormal (euclideanParam φ) p)) :=
  rfl

@[simp]
theorem hypModelToFin3_tangentSpaceCastModel_hypUnitNormal (φ : ℝ² → H³) (p : ℝ²) :
    hypModelToFin3 (tangentSpaceCastModel J₃ (φ p) (hypUnitNormal φ p)) =
      height (φ p) • ParametricSurface.unitNormal (euclideanParam φ) p := by
  rw [hypUnitNormal_def, ContinuousLinearEquiv.apply_symm_apply, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- At any regular point of `euclideanParam φ`, `hypUnitNormal φ p` has hyperbolic unit norm. -/
theorem norm_hypUnitNormal {φ : ℝ² → H³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross (euclideanParam φ) p ≠ 0) :
    ‖hypUnitNormal φ p‖ = 1 := by
  rw [norm_def, hypUnitNormal_def, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
    Real.norm_of_nonneg (height_pos (φ p)).le, hypModelToFin3.symm.norm_map,
    ParametricSurface.norm_unitNormal_of_ne_zero hnc, mul_one,
    div_self (height_pos (φ p)).ne']

/-- `hypUnitNormal φ p` is hyperbolically orthogonal to the range of `dφ_p`. -/
theorem hypUnitNormal_mem_orthogonal {φ : ℝ² → H³} {p : ℝ²}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ φ p) :
    hypUnitNormal φ p ∈ (LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ φ p).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  let v' : ℝ² := v
  change inner ℝ (mfderiv 𝓘(ℝ, ℝ²) J₃ φ p v') (hypUnitNormal φ p) = 0
  rw [hypModelToFin3_inner_tangentSpaceCastModel,
    hypModelToFin3_tangentSpaceCastModel_mfderiv hφ v',
    hypModelToFin3_tangentSpaceCastModel_hypUnitNormal, real_inner_smul_right]
  have horth :
      inner ℝ (fderiv ℝ (euclideanParam φ) p v')
          (ParametricSurface.unitNormal (euclideanParam φ) p) = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      (ParametricSurface.unitNormal_mem_orthogonal_range_fderiv (euclideanParam φ) p) _ ⟨v', rfl⟩
  simp only [horth, mul_zero, zero_div]

/-- Parametric hyperbolic scalar mean curvature `H = z H_e + (N^e)_3` of `φ : ℝ² → H³` at `p`. -/
def hypParamMeanCurvature (φ : ℝ² → H³) (p : ℝ²) : ℝ :=
  height (φ p) * ParametricSurface.meanCurvature (euclideanParam φ) p +
    ParametricSurface.unitNormal (euclideanParam φ) p 2

/-- Definitional unfolding of `TauCeti.UpperHalfSpace.hypParamMeanCurvature`. -/
theorem hypParamMeanCurvature_def (φ : ℝ² → H³) (p : ℝ²) :
    hypParamMeanCurvature φ p =
      height (φ p) * ParametricSurface.meanCurvature (euclideanParam φ) p +
        ParametricSurface.unitNormal (euclideanParam φ) p 2 := rfl

private lemma hasDerivAt_line {p w : ℝ²} (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p + s • w) w r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) r :=
    (hasDerivAt_id' r).smul_const w
  rw [one_smul] at h1
  exact h1.const_add p

private lemma deriv_deriv_euclideanParam_line {σ : ℝ² → ℝ³} {p w : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    deriv (fun r : ℝ ↦ σ (p + r • w)) 0 = fderiv ℝ σ p w ∧
      deriv (deriv (fun r : ℝ ↦ σ (p + r • w))) 0 = fderiv ℝ (fderiv ℝ σ) p w w := by
  have hp0 : p + (0 : ℝ) • w = p := by simp
  have hd1 : HasDerivAt (fun r : ℝ ↦ σ (p + r • w)) (fderiv ℝ σ p w) 0 := by
    have hfd : HasFDerivAt σ (fderiv ℝ σ p) (p + (0 : ℝ) • w) := by
      rw [hp0]; exact (hσ.differentiableAt (by norm_num)).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line 0)
  have hσ_ev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 σ (p + r • w) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ p + r • w) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hcont.tendsto.eventually (by rw [hp0]; exact hσ.eventually (by simp))
  have hev : (fun r : ℝ ↦ deriv (fun s : ℝ ↦ σ (p + s • w)) r) =ᶠ[𝓝 (0 : ℝ)]
      fun r : ℝ ↦ fderiv ℝ σ (p + r • w) w := by
    filter_upwards [hσ_ev] with r hr
    exact ((hr.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_line r)).deriv
  have hfd2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ σ (p + r • w) w)
      (fderiv ℝ (fderiv ℝ σ) p w w) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ σ) (fderiv ℝ (fderiv ℝ σ) p) (p + (0 : ℝ) • w) := by
      rw [hp0]
      exact ((hσ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ σ (p + r • w))
        ((fderiv ℝ (fderiv ℝ σ) p) w) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line 0)
    exact (ContinuousLinearMap.apply ℝ ℝ³ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  exact ⟨hd1.deriv, (hfd2.congr_of_eventuallyEq hev).deriv⟩

/-- **Conformal mean curvature acceleration identity in `H³`.** For any `C²` local parametrization
`φ : ℝ² → H³` regular at `p` and any vectors `w 0, w 1 : ℝ²` whose differentials `dφ_p (w i)` are
hyperbolic-orthonormal, `hypParamMeanCurvature φ p` equals `(1 / 2)` times the sum of the normal
components of the hyperbolic covariant accelerations along `r ↦ φ (p + r • w i)`. -/
theorem hypParamMeanCurvature_eq_half_sum_orthonormal {φ : ℝ² → H³} {p : ℝ²}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 φ p)
    (hnc : ParametricSurface.normalCross (euclideanParam φ) p ≠ 0)
    {w : Fin 2 → ℝ²}
    (hw : Orthonormal ℝ (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℝ²) J₃ φ p (w i))) :
    hypParamMeanCurvature φ p =
      (1 / 2 : ℝ) * ∑ i : Fin 2,
        inner ℝ (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ φ (p + r • w i)) 0)
          (hypUnitNormal φ p) := by
  let σ := euclideanParam φ
  let z := height (φ p)
  have hz : 0 < z := height_pos (φ p)
  have hσ : ContDiffAt ℝ 2 σ p := contDiffAt_euclideanParam hφ
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ φ p := hφ.mdifferentiableAt (by norm_num)
  have hinj : Injective (fderiv ℝ σ p) :=
    (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc
  let e_tan : Fin 2 → ℝ³ := fun i ↦ fderiv ℝ σ p (z⁻¹ • w i)
  have he_on : Orthonormal ℝ e_tan := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij := orthonormal_iff_ite.mp hw i j
    rw [hypModelToFin3_inner_tangentSpaceCastModel,
      hypModelToFin3_tangentSpaceCastModel_mfderiv hφ_md,
      hypModelToFin3_tangentSpaceCastModel_mfderiv hφ_md] at hij
    simp only [e_tan, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [div_eq_iff (pow_ne_zero 2 hz.ne')] at hij
    rw [hij]
    split_ifs <;> field_simp [hz.ne']
  have he_mem (i : Fin 2) : e_tan i ∈ (fderiv ℝ σ p).range := ⟨z⁻¹ • w i, rfl⟩
  let e_sub : Fin 2 → (fderiv ℝ σ p).range := fun i ↦ ⟨e_tan i, he_mem i⟩
  have he_sub_on : Orthonormal ℝ e_sub := by
    rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp he_on i j
  have hdim_range : Module.finrank ℝ (fderiv ℝ σ p).range = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hspan : Submodule.span ℝ (Set.range e_sub) = ⊤ :=
    he_sub_on.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [hdim_range])
  let b_range : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ σ p).range :=
    (Module.Basis.mk he_sub_on.linearIndependent hspan.ge).toOrthonormalBasis (by
      simpa only [Module.Basis.coe_mk] using he_sub_on)
  have hb_range (i : Fin 2) : (b_range i : ℝ³) = fderiv ℝ σ p (z⁻¹ • w i) := by
    simp [b_range, e_sub, e_tan]
  have hHvec : TauCeti.meanCurvatureVector σ p =
      ∑ i : Fin 2, TauCeti.secondFundamentalForm ℝ σ p (z⁻¹ • w i) (z⁻¹ • w i) :=
    TauCeti.meanCurvatureVector_eq_sum hinj b_range fun i ↦ by
      change (fderiv ℝ σ p (z⁻¹ • w i) : ℝ³) = (b_range i : ℝ³)
      exact (hb_range i).symm
  have hterm (i : Fin 2) :
      inner ℝ (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ φ (p + r • w i)) 0)
          (hypUnitNormal φ p) =
        z * inner ℝ (ParametricSurface.unitNormal σ p)
            (TauCeti.secondFundamentalForm ℝ σ p (z⁻¹ • w i) (z⁻¹ • w i)) +
          ParametricSurface.unitNormal σ p 2 := by
    have hline_cd : ContMDiffAt 𝓘(ℝ, ℝ) J₃ 2 (fun r : ℝ ↦ φ (p + r • w i)) 0 := by
      have harg : ContDiffAt ℝ 2 (fun r : ℝ ↦ p + r • w i) 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
      exact ContMDiffAt.comp (0 : ℝ) (by simpa only [zero_smul, add_zero] using hφ)
        (contMDiffAt_iff_contDiffAt.mpr harg)
    have hacc := tangentSpaceCastModel_acceleration hline_cd
    dsimp only at hacc
    set c : ℝ → P₃ := fun r ↦ (φ (p + r • w i) : P₃)
    have hc0 : hypModelToFin3 (deriv c 0) = fderiv ℝ σ p (w i) := by
      have hc_diff : DifferentiableAt ℝ c 0 := by
        have hcomp := (contMDiff_coe.of_le le_top (φ (p + (0 : ℝ) • w i))).comp (0 : ℝ) hline_cd
        exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by norm_num)
      have hfd_eq : hypModelToFin3 (deriv c 0) = deriv (fun r : ℝ ↦ σ (p + r • w i)) 0 :=
        ((hypModelToFin3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          hc_diff.hasDerivAt).deriv).symm
      rw [hfd_eq, (deriv_deriv_euclideanParam_line hσ).1]
    have hc00 : hypModelToFin3 (deriv (deriv c) 0) = fderiv ℝ (fderiv ℝ σ) p (w i) (w i) := by
      have hc_cd2 : ContDiffAt ℝ 2 c 0 := by
        have hcomp := (contMDiff_coe.of_le le_top (φ (p + (0 : ℝ) • w i))).comp (0 : ℝ) hline_cd
        exact contMDiffAt_iff_contDiffAt.mp hcomp
      have hder_diff : DifferentiableAt ℝ (deriv c) 0 :=
        (hc_cd2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
      have hev : (fun r : ℝ ↦ deriv (fun s : ℝ ↦ σ (p + s • w i)) r) =ᶠ[𝓝 (0 : ℝ)]
          fun r : ℝ ↦ hypModelToFin3 (deriv c r) := by
        filter_upwards [hc_cd2.eventually (by simp)] with r hr
        exact (hypModelToFin3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
          (hr.differentiableAt (by norm_num)).hasDerivAt).deriv
      have hcomp2 : hypModelToFin3 (deriv (deriv c) 0) =
          deriv (deriv (fun s : ℝ ↦ σ (p + s • w i))) 0 :=
        (((hypModelToFin3.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          hder_diff.hasDerivAt).congr_of_eventuallyEq hev).deriv).symm
      rw [hcomp2, (deriv_deriv_euclideanParam_line hσ).2]
    have hnorm_c : ‖deriv c 0‖ = z := by
      rw [← hypModelToFin3.norm_map, hc0, ← hypModelToFin3_tangentSpaceCastModel_mfderiv hφ_md,
        hypModelToFin3.norm_map]
      have hnorm1 := hw.1 i
      rw [norm_def] at hnorm1
      exact (div_eq_one_iff_eq hz.ne').mp hnorm1
    have hbase : (fun r : ℝ ↦ φ (p + r • w i)) 0 = φ p := by simp
    have hacc_fin3 :
        hypModelToFin3 (tangentSpaceCastModel J₃ (φ (p + (0 : ℝ) • w i))
          (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ φ (p + r • w i)) 0)) =
        fderiv ℝ (fderiv ℝ σ) p (w i) (w i) +
          z⁻¹ • (z ^ 2 • EuclideanSpace.single (2 : Fin 3) 1 -
            (2 * (deriv c 0).snd) • fderiv ℝ σ p (w i)) := by
      have hcast := congrArg hypModelToFin3 hacc
      have hz0 : height (φ (p + (0 : ℝ) • w i)) = z := by simp [z]
      rw [hcast, hz0, map_add, map_smul, map_sub, map_smul, map_smul, hypModelToFin3_toLp_zero_one,
        hc0, hc00, hnorm_c]
    have hinner_eq :
        inner ℝ (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ φ (p + r • w i)) 0)
            (hypUnitNormal φ p) =
          inner ℝ
              (hypModelToFin3 (tangentSpaceCastModel J₃ (φ (p + (0 : ℝ) • w i))
                (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ φ (p + r • w i)) 0)))
              (hypModelToFin3 (tangentSpaceCastModel J₃ (φ p) (hypUnitNormal φ p))) /
            z ^ 2 := by
      have hp0 : (p + (0 : ℝ) • w i) = p := by simp
      have hinner_id :
          ∀ (q : ℝ²) (hq : q = p)
            (a : TangentSpace J₃ (φ q)) (b : TangentSpace J₃ (φ p)),
            inner ℝ a (by rw [hq]; exact b) =
              inner ℝ (hypModelToFin3 (tangentSpaceCastModel J₃ (φ q) a))
                (hypModelToFin3 (tangentSpaceCastModel J₃ (φ p) b)) / height (φ p) ^ 2 := by
        rintro q rfl a b
        exact hypModelToFin3_inner_tangentSpaceCastModel (φ q) a b
      exact hinner_id (p + (0 : ℝ) • w i) hp0 _ (hypUnitNormal φ p)
    rw [hinner_eq, hypModelToFin3_tangentSpaceCastModel_hypUnitNormal, hacc_fin3]
    have horth_w : inner ℝ (fderiv ℝ σ p (w i)) (ParametricSurface.unitNormal σ p) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp
        (ParametricSurface.unitNormal_mem_orthogonal_range_fderiv σ p) _ ⟨w i, rfl⟩
    have h2 : inner ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (ParametricSurface.unitNormal σ p) = ParametricSurface.unitNormal σ p 2 := by
      simp [EuclideanSpace.inner_single_left]
    have hsff_eq :
        inner ℝ (fderiv ℝ (fderiv ℝ σ) p (w i) (w i)) (ParametricSurface.unitNormal σ p) =
          z ^ 2 * inner ℝ (ParametricSurface.unitNormal σ p)
            (TauCeti.secondFundamentalForm ℝ σ p (z⁻¹ • w i) (z⁻¹ • w i)) := by
      have hw_smul : w i = z • (z⁻¹ • w i) := by rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
      have h2smul : fderiv ℝ (fderiv ℝ σ) p (w i) (w i) =
          z ^ 2 • fderiv ℝ (fderiv ℝ σ) p (z⁻¹ • w i) (z⁻¹ • w i) := by
        have h1 : fderiv ℝ (fderiv ℝ σ) p (z • (z⁻¹ • w i)) =
            z • fderiv ℝ (fderiv ℝ σ) p (z⁻¹ • w i) := map_smul _ z _
        have h2 : fderiv ℝ (fderiv ℝ σ) p (z • (z⁻¹ • w i)) (z • (z⁻¹ • w i)) =
            z ^ 2 • fderiv ℝ (fderiv ℝ σ) p (z⁻¹ • w i) (z⁻¹ • w i) := by
          rw [h1, smul_apply, map_smul, smul_smul, sq]
        simpa only [← hw_smul] using h2
      rw [h2smul, real_inner_smul_left, real_inner_comm,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal
          (ParametricSurface.unitNormal_mem_orthogonal_range_fderiv σ p)]
    have heu_eq : euclideanParam φ = σ := rfl
    have hz_eq : height (φ p) = z := rfl
    rw [real_inner_smul_right, heu_eq, hz_eq, inner_add_left, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, horth_w, h2, hsff_eq]
    have halg (A B C : ℝ) :
        (z * (z ^ 2 * A + z⁻¹ * (z ^ 2 * B - C * 0))) / z ^ 2 = z * A + B := by
      field_simp [hz.ne']
      ring
    exact halg _ _ _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, ← hHvec, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, hypParamMeanCurvature_def,
    ParametricSurface.meanCurvature_eq_half_inner_meanCurvatureVector hσ]
  ring

private lemma inner_acc_localParam_eq_sff
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [I_M.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {φ : M → H³} (hφ : IsIsometricImmersion I_M J₃ 2 φ)
    {u : ℝ² → M} {p : ℝ²} (hu : ContMDiffAt 𝓘(ℝ, ℝ²) I_M 2 u p)
    {w : ℝ²} {b_i : TangentSpace I_M (u p)}
    (hw : mfderiv 𝓘(ℝ, ℝ²) I_M u p w = b_i)
    {ν : TangentSpace J₃ (φ (u p))}
    (hν_orth : ν ∈ (LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap)ᗮ) :
    inner ℝ (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ (φ ∘ u) (p + r • w)) 0)
        (by simp only [Function.comp_apply, zero_smul, add_zero]; exact ν) =
      inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) b_i b_i) ν := by
  let γ : ℝ → M := fun r ↦ u (p + r • w)
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u p := hu.mdifferentiableAt (by norm_num)
  have hγ_cd : ContMDiffAt 𝓘(ℝ, ℝ) I_M 2 γ 0 := by
    have harg : ContDiffAt ℝ 2 (fun r : ℝ ↦ p + r • w) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    exact ContMDiffAt.comp (0 : ℝ) (by simpa only [zero_smul, add_zero] using hu)
      (contMDiffAt_iff_contDiffAt.mpr harg)
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 := hγ_cd.mdifferentiableAt (by norm_num)
  have hγ0 : γ 0 = u p := by simp [γ]
  have hvel : HEq (TauCeti.Manifold.curveVelocity I_M γ 0) b_i := by
    rw [TauCeti.Manifold.curveVelocity_apply]
    have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) (fun r : ℝ ↦ p + r • w) (0 : ℝ) :=
      (hasDerivAt_line (p := p) (w := w) 0).differentiableAt.mdifferentiableAt
    have hp0 : p + (0 : ℝ) • w = p := by simp
    have hu_md0 : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u (p + (0 : ℝ) • w) := by rwa [hp0]
    have hcomp := mfderiv_comp_apply (0 : ℝ) hu_md0 hline_md (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    have hfd : HasFDerivAt (fun r : ℝ ↦ p + r • w)
        (ContinuousLinearMap.toSpanSingleton ℝ w) 0 :=
      (hasDerivAt_line (p := p) (w := w) 0).hasFDerivAt
    have hline_val :
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) (fun r : ℝ ↦ p + r • w) (0 : ℝ)
            (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p + (0 : ℝ) • w)).symm w := by
      have hone : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ))
          (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = (1 : ℝ) := rfl
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hone, hfd.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have h_u0 : ∀ (q : ℝ²) (hq : q = p),
        mfderiv 𝓘(ℝ, ℝ²) I_M u q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm w) = b_i := by
      rintro q rfl
      simpa only [NormedSpace.fromTangentSpace_symm_apply] using hw
    change HEq (mfderiv 𝓘(ℝ, ℝ) I_M (u ∘ fun r : ℝ ↦ p + r • w) (0 : ℝ)
      (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) b_i
    rw [hcomp, hline_val, h_u0 _ hp0]
    exact HEq.rfl
  obtain ⟨U, hU_at, hU_open, htU⟩ :=
    _root_.eventually_nhds_iff.mp ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hγ_cd)
  have hγ_on : ContMDiffOn 𝓘(ℝ, ℝ) I_M 2 γ U := fun r hr ↦ (hU_at r hr).contMDiffWithinAt
  have hW_diff : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E_M) γ (TauCeti.Manifold.curveVelocity I_M γ) (γ 0)) 0 :=
    differentiableAt_sectionCoord_curveVelocity γ hγ_on hU_open htU
  have hφ_at0 : ContMDiffAt I_M J₃ 2 φ (γ 0) := hφ.contMDiff (γ 0)
  have hvel_ev : TauCeti.Manifold.curveVelocity J₃ (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      fun r ↦ mfderiv I_M J₃ φ (γ r) (TauCeti.Manifold.curveVelocity I_M γ r) := by
    have hγ_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I_M 2 γ r :=
      Filter.eventually_of_mem (hU_open.mem_nhds htU) hU_at
    filter_upwards [hγ_nhds] with r hr
    have hrd : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ r := hr.mdifferentiableAt (by norm_num)
    rw [TauCeti.Manifold.curveVelocity_apply, TauCeti.Manifold.curveVelocity_apply]
    exact mfderiv_comp_apply r ((hφ.contMDiff (γ r)).mdifferentiableAt (by norm_num)) hrd (1 : ℝ)
  have hacc_eq : acceleration (leviCivitaConnection J₃ H³) (φ ∘ γ) 0 =
      alongCurve (leviCivitaConnection J₃ H³) (φ ∘ γ)
        (fun r ↦ mfderiv I_M J₃ φ (γ r) (TauCeti.Manifold.curveVelocity I_M γ r)) 0 := by
    rw [acceleration_def]
    exact alongCurve_congr (leviCivitaConnection J₃ H³) (φ ∘ γ) _ hvel_ev
  have hstar := starProjection_alongCurve_mfderiv_eq_secondFundamentalForm hφ_at0 hγ_md hW_diff
  rw [← hacc_eq] at hstar
  have hcast : ∀ (y : M) (hy : y = u p) (v : TangentSpace I_M y) (hv : HEq v b_i)
      (a : TangentSpace J₃ (φ y)),
      (LinearMap.range (mfderiv I_M J₃ φ y).toLinearMap)ᗮ.starProjection a =
        manifoldSecondFundamentalForm I_M J₃ φ y v v →
      inner ℝ a (by rw [hy]; exact ν) =
        inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) b_i b_i) ν := by
    rintro y rfl v hv a h
    rcases heq_iff_eq.mp hv with rfl
    let K := (LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap)ᗮ
    calc inner ℝ a ν
        = inner ℝ a (K.starProjection ν) := by rw [K.starProjection_eq_self_iff.mpr hν_orth]
      _ = inner ℝ (K.starProjection a) ν := (K.inner_starProjection_left_eq_right a _).symm
      _ = inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) v v) ν := by rw [h]
  exact hcast (γ 0) hγ0 (TauCeti.Manifold.curveVelocity I_M γ 0) hvel _ hstar

/-- **Intrinsic-to-parametric mean curvature bridge on `H³`.** If `φ : M → H³` is a `C²` isometric
immersion of a 2-dimensional Riemannian manifold `M` and `u : ℝ² → M` is a `C²` local
parametrization at `p` with `normalCross (euclideanParam (φ ∘ u)) p ≠ 0`, then
`normalizedMeanCurvature I_M J₃ φ (u p) (hypUnitNormal (φ ∘ u) p)` equals
`hypParamMeanCurvature (φ ∘ u) p`. -/
theorem normalizedMeanCurvature_comp_localParam_eq_hypParamMeanCurvature
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [I_M.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (hdim : Module.finrank ℝ E_M = 2)
    {φ : M → H³} (hφ : IsIsometricImmersion I_M J₃ 2 φ)
    {u : ℝ² → M} {p : ℝ²} (hu : ContMDiffAt 𝓘(ℝ, ℝ²) I_M 2 u p)
    (hnc : ParametricSurface.normalCross (euclideanParam (φ ∘ u)) p ≠ 0) :
    normalizedMeanCurvature I_M J₃ φ (u p) (hypUnitNormal (φ ∘ u) p) =
      hypParamMeanCurvature (φ ∘ u) p := by
  have hφ2 : ContMDiffAt I_M J₃ 2 φ (u p) := hφ.contMDiff (u p)
  have hφu : ContMDiffAt 𝓘(ℝ, ℝ²) J₃ 2 (φ ∘ u) p := hφ2.comp p hu
  have hφu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p := hφu.mdifferentiableAt (by norm_num)
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℝ²) I_M u p := hu.mdifferentiableAt (by norm_num)
  have hφ_md : MDifferentiableAt I_M J₃ φ (u p) := hφ2.mdifferentiableAt (by norm_num)
  have hcomp_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p) := fun v₁ v₂ hv ↦ by
    have hinj_e := (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero
      (euclideanParam (φ ∘ u)) p).mpr hnc
    apply hinj_e
    rw [← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₁,
      ← hypModelToFin3_tangentSpaceCastModel_mfderiv hφu_md v₂, hv]
  have hu_inj : Injective (mfderiv 𝓘(ℝ, ℝ²) I_M u p) := fun v₁ v₂ hv ↦ by
    apply hcomp_inj
    rw [mfderiv_comp p hφ_md hu_md, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hv]
  have hfin_tan : Module.finrank ℝ (TangentSpace I_M (u p)) = Module.finrank ℝ ℝ² := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, hdim]
  have hu_bij : Bijective (mfderiv 𝓘(ℝ, ℝ²) I_M u p) :=
    ⟨hu_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_tan.symm).mp hu_inj⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M (u p))
  let e : Fin 2 ≃ Fin (Module.finrank ℝ (TangentSpace I_M (u p))) :=
    finCongr (by rw [TauCeti.finrank_tangentSpace, hdim])
  have hw_ex (i : Fin 2) : ∃ w : ℝ², mfderiv 𝓘(ℝ, ℝ²) I_M u p w = b (e i) := hu_bij.2 _
  choose w hw using hw_ex
  have hw_comp (i : Fin 2) :
      mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p (w i) = mfderiv I_M J₃ φ (u p) (b (e i)) := by
    have hcomp := mfderiv_comp_apply p hφ_md hu_md (w i : TangentSpace 𝓘(ℝ, ℝ²) p)
    exact hcomp.trans (by rw [hw i])
  have hw_on : Orthonormal ℝ (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p (w i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hw_comp i, hw_comp j, hφ.inner_mfderiv]
    simpa [e.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (e i) (e j)
  have hparam := hypParamMeanCurvature_eq_half_sum_orthonormal hφu hnc hw_on
  have hrange_eq : LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap =
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) J₃ (φ ∘ u) p).toLinearMap := by
    ext z
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun ⟨v, hv⟩ ↦ let ⟨q, hq⟩ := hu_bij.2 v; ⟨q, ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨mfderiv 𝓘(ℝ, ℝ²) I_M u p q, ?_⟩⟩
    · rw [mfderiv_comp_apply p hφ_md hu_md, hq, hv]
    · rw [← mfderiv_comp_apply p hφ_md hu_md, hq]
  have hν_orth : hypUnitNormal (φ ∘ u) p ∈
      (LinearMap.range (mfderiv I_M J₃ φ (u p)).toLinearMap)ᗮ := by
    rw [hrange_eq]; exact hypUnitNormal_mem_orthogonal hφu_md
  have hacc_term (i : Fin 2) :
      inner ℝ (acceleration (leviCivitaConnection J₃ H³) (fun r ↦ (φ ∘ u) (p + r • w i)) 0)
          (hypUnitNormal (φ ∘ u) p) =
        inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) (b (e i)) (b (e i)))
          (hypUnitNormal (φ ∘ u) p) :=
    inner_acc_localParam_eq_sff hφ hu (hw i) hν_orth
  rw [hparam]
  simp_rw [hacc_term]
  rw [TauCeti.Manifold.normalizedMeanCurvature_eq_neg_div_scalarMeanCurvature hφ2,
    scalarMeanCurvature_def]
  simp only [scalarSecondFundamentalForm_def, Finset.sum_neg_distrib, neg_neg, hdim, Nat.cast_ofNat]
  have hsum : (∑ i : Fin 2, inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p)
        (b (e i)) (b (e i))) (hypUnitNormal (φ ∘ u) p)) =
      ∑ j : Fin (Module.finrank ℝ (TangentSpace I_M (u p))),
        inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) (b j) (b j))
          (hypUnitNormal (φ ∘ u) p) :=
    Equiv.sum_comp e fun j ↦
      inner ℝ (manifoldSecondFundamentalForm I_M J₃ φ (u p) (b j) (b j))
        (hypUnitNormal (φ ∘ u) p)
  rw [← hsum]
  ring

end ConformalMeanCurvature

/-! ### 5. Concrete Horosphere and Vertical Plane Witnesses -/

section Witnesses

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "H³" => UpperHalfSpace ℝ²

private lemma paramTangent_coordPlane (p : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p i =
      if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1 := by
  let L : ℝ² →L[ℝ] ℝ³ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
        (EuclideanSpace.single (0 : Fin 3) 1) +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
        (EuclideanSpace.single (1 : Fin 3) 1)
  have heq : (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) = L := by
    funext q; ext k; fin_cases k <;> simp [L]
  rw [ParametricSurface.paramTangent_def, heq, L.hasFDerivAt.fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;> simp [L]

/-- **Horosphere witness:** the horizontal horosphere `q ↦ (q 0, q 1, z₀)` (`z₀ > 0`) has
unit upward Euclidean normal `e₂` and constant hyperbolic mean curvature `H = 1`. -/
theorem horosphere_hypParamMeanCurvature {z₀ : ℝ} (hz₀ : 0 < z₀) (p : ℝ²) :
    let σ_hyp : ℝ² → H³ := fun q ↦ mk (toLp 2 (q, z₀)) (by simpa using hz₀)
    ParametricSurface.normalCross (euclideanParam σ_hyp) p ≠ 0 ∧
      hypParamMeanCurvature σ_hyp p = 1 := by
  intro σ_hyp
  have heu : euclideanParam σ_hyp =
      fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0] + EuclideanSpace.single (2 : Fin 3) z₀ := by
    funext q; ext k; fin_cases k <;> simp [euclideanParam_def, σ_hyp, EuclideanSpace.single]
  have hnc0 :
      ParametricSurface.normalCross (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) p =
        EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [ParametricSurface.normalCross_def, paramTangent_coordPlane, paramTangent_coordPlane]
    ext k; fin_cases k <;> simp [cross_apply]
  have hnc : ParametricSurface.normalCross (euclideanParam σ_hyp) p =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [heu, ParametricSurface.normalCross_add_const, hnc0]
  have hun : ParametricSurface.unitNormal (euclideanParam σ_hyp) p =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [ParametricSurface.unitNormal_def, hnc]
    simp [EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · rw [hnc]
    intro h
    have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
    simp [EuclideanSpace.single] at h2
  · rw [hypParamMeanCurvature_def, heu, ParametricSurface.meanCurvature_add_const,
      ParametricSurface.meanCurvature_plane, ← heu, hun]
    simp [EuclideanSpace.single]

/-- **Vertical plane witness:** the vertical coordinate plane `q ↦ (x₀, q 0, exp (q 1))` has
horizontal unit normal and constant hyperbolic mean curvature `H = 0`. -/
theorem verticalPlane_hypParamMeanCurvature (x₀ : ℝ) (p : ℝ²) :
    let σ_hyp : ℝ² → H³ := fun q ↦
      mk (toLp 2 (toLp 2 ![x₀, q 0], Real.exp (q 1))) (by simpa using Real.exp_pos (q 1))
    ParametricSurface.normalCross (euclideanParam σ_hyp) p ≠ 0 ∧
      hypParamMeanCurvature σ_hyp p = 0 := by
  intro σ_hyp
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have heu : euclideanParam σ_hyp = fun q ↦ x₀ • e0 + P0 q • e1 + Real.exp (P1 q) • e2 := by
    funext q; ext k; fin_cases k <;> simp [euclideanParam_def, σ_hyp, P0, P1, e0, e1, e2]
  have htan (q : ℝ²) (i : Fin 2) :
      ParametricSurface.paramTangent (euclideanParam σ_hyp) q i =
        if i = 0 then e1 else Real.exp (q 1) • e2 := by
    have h0 := (hasFDerivAt_const (x₀ • e0) q).add ((P0.hasFDerivAt (x := q)).smul_const e1)
    have h1 := ((Real.hasDerivAt_exp (P1 q)).comp_hasFDerivAt q
      (P1.hasFDerivAt (x := q))).smul_const e2
    have hsum : HasFDerivAt (fun y ↦ x₀ • e0 + P0 y • e1 + Real.exp (P1 y) • e2)
        ((0 + P0.smulRight e1) + (Real.exp (P1 q) • P1).smulRight e2) q :=
      h0.fun_add h1
    rw [ParametricSurface.paramTangent_def, heu, hsum.fderiv]
    fin_cases i <;> ext k <;> fin_cases k <;> simp [P0, P1, e1, e2]
  have hnc (q : ℝ²) :
      ParametricSurface.normalCross (euclideanParam σ_hyp) q = Real.exp (q 1) • e0 := by
    rw [ParametricSurface.normalCross_def, htan, htan]
    ext k; fin_cases k <;> simp [cross_apply, e0, e1, e2]
  have hun (q : ℝ²) : ParametricSurface.unitNormal (euclideanParam σ_hyp) q = e0 := by
    rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    rw [he0_norm, mul_one, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  have hsd (i j : Fin 2) :
      inner ℝ (ParametricSurface.paramSecondDeriv (euclideanParam σ_hyp) p i j)
        (ParametricSurface.unitNormal (euclideanParam σ_hyp) p) = 0 := by
    rw [ParametricSurface.paramSecondDeriv_def, hun]
    fin_cases j <;> dsimp
    · have hfun : (fun q ↦ ParametricSurface.paramTangent (euclideanParam σ_hyp) q 0) =
          fun _ ↦ e1 := funext fun q ↦ by simp [htan]
      rw [hfun, fderiv_const_apply]; simp
    · have hfun : (fun q ↦ ParametricSurface.paramTangent (euclideanParam σ_hyp) q 1) =
          fun q ↦ Real.exp (P1 q) • e2 := funext fun q ↦ by simp [htan, P1]
      have h1 : HasFDerivAt (fun y ↦ Real.exp (P1 y) • e2)
          ((Real.exp (P1 p) • P1).smulRight e2) p :=
        ((Real.hasDerivAt_exp (P1 p)).comp_hasFDerivAt p (P1.hasFDerivAt (x := p))).smul_const e2
      rw [hfun, h1.fderiv, ContinuousLinearMap.smulRight_apply, real_inner_smul_left]
      have he20 : inner ℝ e2 e0 = 0 := by
        dsimp only [e0, e2]; rw [EuclideanSpace.inner_single_left]; simp
      rw [he20, mul_zero]
  have hII : ParametricSurface.secondFundFormMat (euclideanParam σ_hyp) p = 0 := by
    ext i j; rw [ParametricSurface.secondFundFormMat_apply]; exact hsd i j
  have hHe : ParametricSurface.meanCurvature (euclideanParam σ_hyp) p = 0 := by
    simp [ParametricSurface.meanCurvature_def, ParametricSurface.weingartenMatrix_def, hII]
  refine ⟨?_, ?_⟩
  · rw [hnc p]
    intro h
    have h0 := congrArg (fun v : ℝ³ ↦ v 0) h
    simp [e0, (Real.exp_pos (p 1)).ne'] at h0
  · rw [hypParamMeanCurvature_def, hHe, hun, mul_zero, zero_add]
    simp [e0, EuclideanSpace.single]

end Witnesses

end TauCeti.UpperHalfSpace
