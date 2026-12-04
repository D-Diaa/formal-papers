module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Map

/-!
# Calculus and Differential Operators on Scaled Euclidean Spheres

This module develops geometry, uniform measure, tangent projections, geodesic distance, ambient and
spherical gradients, Hessians, Laplacians, higher-order spherical covariant derivatives, and
spherical Sobolev norms on the `√N`-scaled sphere `Metric.sphere 0 (Real.sqrt N)` in
`EuclideanSpace ℝ (Fin N)`.

## Main declarations

- `Metric.scaledSphere`, `Metric.ScaledSphere`, `Metric.scaledSphere_def`,
  `Metric.mem_scaledSphere_iff`, `Metric.norm_sq_eq_of_mem_scaledSphere`,
  `Metric.mem_scaledSphere_iff_norm_sq`, `Metric.neg_mem_scaledSphere`,
  `Metric.orth_mulVec_mem_scaledSphere`.
- `Metric.uniformScaledSphereMeasure`, `Metric.uniformScaledSphereMeasure_def`,
  `Metric.uniformScaledSphereMeasure_apply`,
  `Metric.isProbabilityMeasure_uniformScaledSphereMeasure`,
  `Metric.ae_mem_scaledSphere_uniformScaledSphereMeasure`,
  `Metric.map_linearIsometryEquiv_uniformScaledSphereMeasure`,
  `Metric.map_neg_uniformScaledSphereMeasure`,
  `Metric.integral_odd_uniformScaledSphereMeasure`,
  `Metric.integral_id_uniformScaledSphereMeasure`.
- `Metric.kappaDim`, `Metric.kappaDim_def`, `Metric.kappaDim_eq_one_sub`,
  `Metric.two_thirds_le_kappaDim`, `Metric.kappaDim_lt_one`, `Metric.kappaDim_pos`.
- `Metric.tangentProjCLM`, `Metric.tangentProjCLM_def`, `Metric.tangentProjCLM_apply`,
  `Metric.tangentProj`, `Metric.tangentProj_def`, `Metric.tangentProj_apply`,
  `Metric.tangentProj_toEuclideanLin_eq`, `Metric.tangentProj_transpose`,
  `Metric.tangentProjCLM_self`, `Metric.inner_self_tangentProjCLM`,
  `Metric.tangentProjCLM_idem`, `Metric.tangentProj_mul_self`,
  `Metric.inner_tangentProjCLM_left`, `Metric.norm_tangentProjCLM_apply_le`,
  `Metric.trace_tangentProj`, `Metric.tangentProjCLM_smul`,
  `Metric.tangentProjCLM_linearIsometryEquiv`.
- `Metric.scaledSphereDist`, `Metric.scaledSphereDist_def`, `Metric.scaledSphereDist_nonneg`,
  `Metric.scaledSphereDist_comm`, `Metric.scaledSphereDist_self`,
  `Metric.norm_sub_sq_eq_of_mem_scaledSphere`.
- `Metric.ambientGrad`, `Metric.ambientHess`, `Metric.sphericalGrad`, `Metric.sphericalHess`,
  `Metric.sphericalLaplacian`, `Metric.sphericalCovDeriv`, `Metric.sphericalCovDerivOpNorm`,
  `Metric.sphericalSobolevNorm`, and their unfolding and calculus identities.
- Concrete `N = 3` positive and negative witnesses on `Metric.scaledSphere 3`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti.Probability
open scoped InnerProductSpace Matrix Topology

namespace Metric

/-! ### Section 1: Scaled sphere set and subtype -/

/-- The sphere of radius `√N` centered at the origin in `EuclideanSpace ℝ (Fin N)`. -/
def scaledSphere (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.sphere 0 (Real.sqrt N)

/-- The subtype of points on the `√N`-scaled sphere in `EuclideanSpace ℝ (Fin N)`. -/
abbrev ScaledSphere (N : ℕ) : Type :=
  scaledSphere N

/-- Definitional unfolding of `Metric.scaledSphere`. -/
theorem scaledSphere_def (N : ℕ) :
    scaledSphere N = Metric.sphere 0 (Real.sqrt N) := by
  rw [scaledSphere]

/-- Membership in `Metric.scaledSphere N` characterized by Euclidean norm. -/
@[simp, grind =]
theorem mem_scaledSphere_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ scaledSphere N ↔ ‖x‖ = Real.sqrt N := by
  rw [scaledSphere_def, mem_sphere_zero_iff_norm]

/-- Every point on `Metric.scaledSphere N` has squared Euclidean norm equal to `N`. -/
theorem norm_sq_eq_of_mem_scaledSphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) :
    ‖x‖ ^ 2 = (N : ℝ) := by
  rw [mem_scaledSphere_iff.mp hx, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Membership in `Metric.scaledSphere N` characterized by squared Euclidean norm. -/
theorem mem_scaledSphere_iff_norm_sq {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ scaledSphere N ↔ ‖x‖ ^ 2 = (N : ℝ) := by
  rw [mem_scaledSphere_iff]
  constructor
  · intro h
    rw [h, Real.sq_sqrt (Nat.cast_nonneg N)]
  · intro h
    rw [← Real.sqrt_sq (norm_nonneg x), h]

/-- Antipodal invariance of `Metric.scaledSphere N`. -/
theorem neg_mem_scaledSphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) :
    -x ∈ scaledSphere N := by
  simpa [mem_scaledSphere_iff] using hx

/-- Orthogonal invariance of `Metric.scaledSphere N` under linear isometric equivalences. -/
theorem orth_mulVec_mem_scaledSphere {N : ℕ}
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ scaledSphere N) :
    U x ∈ scaledSphere N := by
  simpa [mem_scaledSphere_iff, U.norm_map] using hx

private lemma ne_zero_of_mem_scaledSphere {N : ℕ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ scaledSphere N) :
    x ≠ 0 := by
  intro h0
  rw [h0, mem_scaledSphere_iff, norm_zero] at hx
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne hx

/-! ### Section 2: Uniform probability measure on the scaled sphere -/

private def scaleSphereMap (N : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → EuclideanSpace ℝ (Fin N) :=
  fun x ↦ Real.sqrt N • (x : EuclideanSpace ℝ (Fin N))

private lemma continuous_scaleSphereMap (N : ℕ) : Continuous (scaleSphereMap N) := by
  unfold scaleSphereMap
  fun_prop

private lemma measurable_scaleSphereMap (N : ℕ) : Measurable (scaleSphereMap N) :=
  (continuous_scaleSphereMap N).measurable

/-- The uniform probability measure on the `√N`-scaled sphere, obtained as the radial pushforward
of `TauCeti.Probability.uniformSphereMeasure` by `√N`. -/
def uniformScaledSphereMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).map (scaleSphereMap N)

/-- Definitional unfolding of `Metric.uniformScaledSphereMeasure`. -/
theorem uniformScaledSphereMeasure_def (N : ℕ) :
    uniformScaledSphereMeasure N =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).map
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          Real.sqrt N • (x : EuclideanSpace ℝ (Fin N))) := by
  rw [uniformScaledSphereMeasure]
  rfl

/-- Measure of a measurable set under `Metric.uniformScaledSphereMeasure N`. -/
theorem uniformScaledSphereMeasure_apply (N : ℕ) {s : Set (EuclideanSpace ℝ (Fin N))}
    (hs : MeasurableSet s) :
    uniformScaledSphereMeasure N s =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
        ((fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
          Real.sqrt N • (x : EuclideanSpace ℝ (Fin N))) ⁻¹' s) := by
  rw [uniformScaledSphereMeasure_def]
  exact Measure.map_apply (measurable_scaleSphereMap N) hs

/-- `Metric.uniformScaledSphereMeasure N` is a finite measure in every dimension. -/
instance isFiniteMeasure_uniformScaledSphereMeasure (N : ℕ) :
    IsFiniteMeasure (uniformScaledSphereMeasure N) := by
  rw [uniformScaledSphereMeasure]
  exact Measure.isFiniteMeasure_map _ _

/-- `Metric.uniformScaledSphereMeasure N` is a probability measure in every positive dimension. -/
instance isProbabilityMeasure_uniformScaledSphereMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformScaledSphereMeasure N) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    obtain ⟨i⟩ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
    exact ⟨⟨EuclideanSpace.single i 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) h
      simp at this⟩⟩
  rw [uniformScaledSphereMeasure,
    Measure.isProbabilityMeasure_map_iff (measurable_scaleSphereMap N).aemeasurable]
  infer_instance

/-- `Metric.uniformScaledSphereMeasure N` is a probability measure when `0 < N`. -/
theorem isProbabilityMeasure_uniformScaledSphereMeasure_of_pos {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (uniformScaledSphereMeasure N) := by
  have : NeZero N := ⟨hN.ne'⟩
  exact isProbabilityMeasure_uniformScaledSphereMeasure N

/-- Points distributed according to `Metric.uniformScaledSphereMeasure N` lie on
`Metric.scaledSphere N` almost everywhere. -/
theorem ae_mem_scaledSphere_uniformScaledSphereMeasure (N : ℕ) :
    ∀ᵐ x ∂uniformScaledSphereMeasure N, x ∈ scaledSphere N := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | x ∈ scaledSphere N} := by
    rw [Set.ofPred_mem_eq, scaledSphere_def]
    exact isClosed_sphere.measurableSet
  rw [uniformScaledSphereMeasure, ae_map_iff (measurable_scaleSphereMap N).aemeasurable hs]
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Set.mem_ofPred_eq]
  exact mem_scaledSphere_iff.mpr (by
    rw [scaleSphereMap, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg N),
      norm_eq_of_mem_sphere x, mul_one])

/-- Orthogonal invariance of `Metric.uniformScaledSphereMeasure N` under linear isometric
equivalences. -/
theorem map_linearIsometryEquiv_uniformScaledSphereMeasure {N : ℕ}
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    (uniformScaledSphereMeasure N).map U = uniformScaledSphereMeasure N := by
  rw [uniformScaledSphereMeasure,
    Measure.map_map U.continuous.measurable (measurable_scaleSphereMap N)]
  let U_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hU_sph : Measurable U_sph := U.continuous.measurable.subtype_map _
  have hcomp : (⇑U ∘ scaleSphereMap N) = (scaleSphereMap N ∘ U_sph) := by
    ext x
    simp [scaleSphereMap, U_sph, U.map_smul]
  rw [hcomp, ← Measure.map_map (measurable_scaleSphereMap N) hU_sph, U.map_uniformSphereMeasure]

/-- Antipodal invariance of `Metric.uniformScaledSphereMeasure N`. -/
theorem map_neg_uniformScaledSphereMeasure (N : ℕ) :
    (uniformScaledSphereMeasure N).map (- ·) = uniformScaledSphereMeasure N :=
  map_linearIsometryEquiv_uniformScaledSphereMeasure (LinearIsometryEquiv.neg ℝ)

/-- Every odd function has zero Bochner integral against `Metric.uniformScaledSphereMeasure N`. -/
theorem integral_odd_uniformScaledSphereMeasure {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin N) → F}
    (hf : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂uniformScaledSphereMeasure N = 0 := by
  by_cases hfm : AEStronglyMeasurable f (uniformScaledSphereMeasure N)
  · have hmap : ∫ x, f x ∂uniformScaledSphereMeasure N =
        ∫ x, f (-x) ∂uniformScaledSphereMeasure N := by
      conv_lhs => rw [← map_neg_uniformScaledSphereMeasure N]
      exact integral_map continuous_neg.measurable.aemeasurable
        (by rwa [map_neg_uniformScaledSphereMeasure])
    simp_rw [hf, integral_neg] at hmap
    have h2 : (2 : ℝ) • ∫ x, f x ∂uniformScaledSphereMeasure N = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hmap]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · exact integral_undef (fun hi ↦ hfm hi.aestronglyMeasurable)

/-- The identity map has zero mean under `Metric.uniformScaledSphereMeasure N`. -/
theorem integral_id_uniformScaledSphereMeasure (N : ℕ) :
    ∫ x, x ∂uniformScaledSphereMeasure N = 0 :=
  integral_odd_uniformScaledSphereMeasure (fun _ ↦ rfl)

/-! ### Section 3: Dimensional curvature factor `kappaDim` -/

/-- The dimensional curvature factor `(N - 1) / N` on the `√N`-scaled sphere. -/
def kappaDim (N : ℕ) : ℝ :=
  ((N : ℝ) - 1) / (N : ℝ)

/-- Definitional unfolding of `Metric.kappaDim`. -/
theorem kappaDim_def (N : ℕ) :
    kappaDim N = ((N : ℝ) - 1) / (N : ℝ) := by
  rw [kappaDim]

@[simp]
theorem kappaDim_zero : kappaDim 0 = 0 := by
  simp [kappaDim_def]

@[simp]
theorem kappaDim_one : kappaDim 1 = 0 := by
  simp [kappaDim_def]

/-- Expression of `Metric.kappaDim N` as `1 - 1 / N` for `N ≠ 0`. -/
theorem kappaDim_eq_one_sub {N : ℕ} (hN : N ≠ 0) :
    kappaDim N = 1 - 1 / (N : ℝ) := by
  rw [kappaDim_def]
  field_simp [Nat.cast_ne_zero.mpr hN]

/-- Lower bound `2 / 3 ≤ kappaDim N` for all dimensions `3 ≤ N`. -/
theorem two_thirds_le_kappaDim {N : ℕ} (hN : 3 ≤ N) :
    (2 : ℝ) / 3 ≤ kappaDim N := by
  rw [kappaDim_def]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Strict upper bound `kappaDim N < 1` for all positive dimensions `0 < N`. -/
theorem kappaDim_lt_one {N : ℕ} (hN : 0 < N) :
    kappaDim N < 1 := by
  rw [kappaDim_def, div_lt_one (Nat.cast_pos.mpr hN)]
  linarith

/-- Positivity `0 < kappaDim N` for all dimensions `2 ≤ N`. -/
theorem kappaDim_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < kappaDim N := by
  rw [kappaDim_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by linarith) (by linarith)

/-- Nonnegativity `0 ≤ kappaDim N` for all dimensions `1 ≤ N`. -/
theorem kappaDim_nonneg {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ kappaDim N := by
  rw [kappaDim_def]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_nonneg (by linarith) (by linarith)

/-! ### Section 4: Orthogonal tangent projection -/

/-- The orthogonal projection onto the tangent hyperplane `xᗮ` as a continuous linear map
`v ↦ v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x`. When `x = 0`, division by `0` yields the identity map. -/
def tangentProjCLM {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
    (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight x

/-- Definitional unfolding of `Metric.tangentProjCLM`. -/
theorem tangentProjCLM_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tangentProjCLM x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
        (‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight x := by
  rw [tangentProjCLM]

/-- Pointwise evaluation of `Metric.tangentProjCLM`. -/
@[simp]
theorem tangentProjCLM_apply {N : ℕ} (x v : EuclideanSpace ℝ (Fin N)) :
    tangentProjCLM x v = v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x := by
  rw [tangentProjCLM_def]
  simp [div_eq_inv_mul, smul_smul]

/-- At `x = 0`, `Metric.tangentProjCLM 0` is the identity map. -/
@[simp]
theorem tangentProjCLM_zero (N : ℕ) :
    tangentProjCLM (0 : EuclideanSpace ℝ (Fin N)) = ContinuousLinearMap.id ℝ _ := by
  ext v
  simp

/-- The matrix representation of the orthogonal tangent projection `I - (x xᵀ) / ‖x‖ ^ 2`. -/
def tangentProj {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (x.ofLp i * x.ofLp j) / ‖x‖ ^ 2

/-- Definitional unfolding of `Metric.tangentProj`. -/
theorem tangentProj_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tangentProj x =
      Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - (x.ofLp i * x.ofLp j) / ‖x‖ ^ 2 := by
  rw [tangentProj]

/-- Entrywise evaluation of `Metric.tangentProj`. -/
@[simp]
theorem tangentProj_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    tangentProj x i j = (if i = j then (1 : ℝ) else 0) - (x.ofLp i * x.ofLp j) / ‖x‖ ^ 2 := by
  rw [tangentProj_def, Matrix.of_apply]

/-- At `x = 0`, `Metric.tangentProj 0` is the identity matrix. -/
@[simp]
theorem tangentProj_zero (N : ℕ) :
    tangentProj (0 : EuclideanSpace ℝ (Fin N)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Compatibility between `Metric.tangentProj` and `Metric.tangentProjCLM` via
`Matrix.toEuclideanLin`. -/
theorem tangentProj_toEuclideanLin_eq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (tangentProj x).toEuclideanLin =
      (tangentProjCLM x : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) := by
  ext v i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe,
    tangentProjCLM_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [tangentProj_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsum : (∑ j : Fin N, x.ofLp i * x.ofLp j / ‖x‖ ^ 2 * v.ofLp j) =
      ⟪x, v⟫_ℝ / ‖x‖ ^ 2 * x.ofLp i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]

/-- Coordinatewise action of `Metric.tangentProjCLM x` via `Metric.tangentProj x`. -/
theorem tangentProjCLM_apply_ofLp {N : ℕ} (x v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (tangentProjCLM x v).ofLp i = (tangentProj x *ᵥ v.ofLp) i := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) ↦
    (L v).ofLp i) (tangentProj_toEuclideanLin_eq x)
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h.symm

/-- Symmetry of the tangent projection matrix `(tangentProj x)ᵀ = tangentProj x`. -/
theorem tangentProj_transpose {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (tangentProj x)ᵀ = tangentProj x := by
  ext i j
  simp [eq_comm, mul_comm]

/-- `Metric.tangentProjCLM x` annihilates `x` whenever `x ≠ 0`. -/
theorem tangentProjCLM_self {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    tangentProjCLM x x = 0 := by
  rw [tangentProjCLM_apply, real_inner_self_eq_norm_sq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), one_smul, sub_self]

/-- `Metric.tangentProjCLM x v` is orthogonal to `x` whenever `x ≠ 0`. -/
theorem inner_self_tangentProjCLM {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin N)) :
    ⟪x, tangentProjCLM x v⟫_ℝ = 0 := by
  rw [tangentProjCLM_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), sub_self]

/-- `Metric.tangentProjCLM x v` is orthogonal to `x` on the right whenever `x ≠ 0`. -/
theorem inner_tangentProjCLM_self {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0)
    (v : EuclideanSpace ℝ (Fin N)) :
    ⟪tangentProjCLM x v, x⟫_ℝ = 0 :=
  (real_inner_comm _ _).trans (inner_self_tangentProjCLM hx v)

/-- Idempotence of `Metric.tangentProjCLM`. -/
theorem tangentProjCLM_idem {N : ℕ} (x v : EuclideanSpace ℝ (Fin N)) :
    tangentProjCLM x (tangentProjCLM x v) = tangentProjCLM x v := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · conv_lhs =>
      rw [tangentProjCLM_apply, inner_self_tangentProjCLM hx v, zero_div, zero_smul, sub_zero]

/-- Idempotence of `Metric.tangentProj`: `tangentProj x * tangentProj x = tangentProj x`. -/
theorem tangentProj_mul_self {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    tangentProj x * tangentProj x = tangentProj x := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hmul : ((tangentProj x * tangentProj x).toEuclideanLin v).ofLp i =
      ((tangentProj x).toEuclideanLin ((tangentProj x).toEuclideanLin v)).ofLp i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, tangentProj_toEuclideanLin_eq]
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp i) (tangentProjCLM_idem x v)

/-- Self-adjointness of `Metric.tangentProjCLM` with respect to the Euclidean inner product. -/
theorem inner_tangentProjCLM_left {N : ℕ} (x u v : EuclideanSpace ℝ (Fin N)) :
    ⟪tangentProjCLM x u, v⟫_ℝ = ⟪u, tangentProjCLM x v⟫_ℝ := by
  simp only [tangentProjCLM_apply, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm x u]
  ring

/-- Non-expansiveness of `Metric.tangentProjCLM`: `‖tangentProjCLM x v‖ ≤ ‖v‖`. -/
theorem norm_tangentProjCLM_apply_le {N : ℕ} (x v : EuclideanSpace ℝ (Fin N)) :
    ‖tangentProjCLM x v‖ ≤ ‖v‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hdecomp : v = tangentProjCLM x v + (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x := by
      rw [tangentProjCLM_apply, sub_add_cancel]
    have horth : ⟪tangentProjCLM x v, (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x⟫_ℝ = 0 := by
      have h1 : ⟪tangentProjCLM x v, x⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (inner_self_tangentProjCLM hx v)
      rw [inner_smul_right, h1, mul_zero]
    have hsq : ‖tangentProjCLM x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      conv_rhs => rw [hdecomp]
      rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    nlinarith [norm_nonneg (tangentProjCLM x v), norm_nonneg v]

/-- Operator norm bound `‖tangentProjCLM x‖ ≤ 1`. -/
theorem norm_tangentProjCLM_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖tangentProjCLM x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using norm_tangentProjCLM_apply_le x v

/-- Trace of `Metric.tangentProj x` equals `N - 1` whenever `x ≠ 0`. -/
theorem trace_tangentProj {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    Matrix.trace (tangentProj x) = (N : ℝ) - 1 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, tangentProj_apply, ite_true, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hnorm : ∑ i : Fin N, x.ofLp i * x.ofLp i = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  rw [hnorm, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- Scale invariance of `Metric.tangentProjCLM` under nonzero scalar multiplication. -/
theorem tangentProjCLM_smul {N : ℕ} {c : ℝ} (hc : c ≠ 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    tangentProjCLM (c • x) = tangentProjCLM x := by
  ext v
  simp only [tangentProjCLM_apply, inner_smul_left, RCLike.conj_to_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  have hcoeff : (c * ⟪x, v⟫_ℝ) / (c ^ 2 * ‖x‖ ^ 2) * c = ⟪x, v⟫_ℝ / ‖x‖ ^ 2 := by
    field_simp [hc]
  rw [hcoeff]

/-- Equivariance of `Metric.tangentProjCLM` under linear isometric equivalences. -/
theorem tangentProjCLM_linearIsometryEquiv {N : ℕ}
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x v : EuclideanSpace ℝ (Fin N)) :
    U (tangentProjCLM x v) = tangentProjCLM (U x) (U v) := by
  simp only [tangentProjCLM_apply, map_sub, map_smul, U.inner_map_map, U.norm_map]

/-- Evaluation of `Metric.tangentProjCLM x` on points of `Metric.scaledSphere N`. -/
theorem tangentProjCLM_apply_of_mem_scaledSphere {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) (v : EuclideanSpace ℝ (Fin N)) :
    tangentProjCLM x v = v - (⟪x, v⟫_ℝ / (N : ℝ)) • x := by
  rw [tangentProjCLM_apply, norm_sq_eq_of_mem_scaledSphere hx]

/-! ### Section 5: Geodesic distance on the scaled sphere -/

/-- Intrinsic geodesic distance `√N * arccos (⟪x, y⟫_ℝ / N)` on `Metric.scaledSphere N`. -/
def scaledSphereDist {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt N * Real.arccos (⟪x, y⟫_ℝ / (N : ℝ))

/-- Definitional unfolding of `Metric.scaledSphereDist`. -/
theorem scaledSphereDist_def {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    scaledSphereDist x y = Real.sqrt N * Real.arccos (⟪x, y⟫_ℝ / (N : ℝ)) := by
  rw [scaledSphereDist]

/-- Nonnegativity of `Metric.scaledSphereDist`. -/
theorem scaledSphereDist_nonneg {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ scaledSphereDist x y :=
  mul_nonneg (Real.sqrt_nonneg N) (Real.arccos_nonneg _)

/-- Symmetry of `Metric.scaledSphereDist`. -/
theorem scaledSphereDist_comm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    scaledSphereDist x y = scaledSphereDist y x := by
  rw [scaledSphereDist_def, scaledSphereDist_def, real_inner_comm]

/-- Zero self-distance on `Metric.scaledSphere N` for positive `N`. -/
theorem scaledSphereDist_self {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) (hN : 0 < N) :
    scaledSphereDist x x = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [scaledSphereDist_def, real_inner_self_eq_norm_sq, norm_sq_eq_of_mem_scaledSphere hx,
    div_self hN0, Real.arccos_one, mul_zero]

/-- Chord-to-inner-product identity on `Metric.scaledSphere N`:
`‖x - y‖ ^ 2 = 2 * (N - ⟪x, y⟫_ℝ)`. -/
theorem norm_sub_sq_eq_of_mem_scaledSphere {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) (hy : y ∈ scaledSphere N) :
    ‖x - y‖ ^ 2 = 2 * ((N : ℝ) - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, norm_sq_eq_of_mem_scaledSphere hx, norm_sq_eq_of_mem_scaledSphere hy]
  ring

/-! ### Section 6: Ambient and spherical differential operators -/

/-- The ambient Euclidean gradient of `f : EuclideanSpace ℝ (Fin N) → ℝ` at `x`. -/
def ambientGrad {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ f x)

/-- Definitional unfolding of `Metric.ambientGrad`. -/
theorem ambientGrad_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ambientGrad f x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ f x) := by
  rw [ambientGrad]

/-- Agreement of `Metric.ambientGrad` with Mathlib's `gradient`. -/
theorem ambientGrad_eq_gradient {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ambientGrad f x = gradient f x := by
  rw [ambientGrad_def, gradient]

/-- Coordinate expression of `Metric.ambientGrad`. -/
@[simp]
theorem ambientGrad_ofLp {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    (ambientGrad f x).ofLp j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rw [ambientGrad_def,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N)),
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- Ambient gradient of a constant function vanishes. -/
@[simp]
theorem ambientGrad_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ambientGrad (fun _ ↦ c) x = 0 := by
  rw [ambientGrad_def, fderiv_const_apply, map_zero]

/-- The ambient Euclidean Hessian matrix of `f : EuclideanSpace ℝ (Fin N) → ℝ` at `x`. -/
def ambientHess {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ (ambientGrad f y).ofLp j) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `Metric.ambientHess`. -/
theorem ambientHess_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ambientHess f x =
      Matrix.of fun i j ↦
        fderiv ℝ (fun y ↦ (ambientGrad f y).ofLp j) x (EuclideanSpace.single i 1) := by
  rw [ambientHess]

/-- Entrywise evaluation of `Metric.ambientHess`. -/
@[simp]
theorem ambientHess_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    ambientHess f x i j =
      fderiv ℝ (fun y ↦ (ambientGrad f y).ofLp j) x (EuclideanSpace.single i 1) := by
  rw [ambientHess_def, Matrix.of_apply]

/-- Ambient Hessian of a constant function vanishes. -/
@[simp]
theorem ambientHess_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ambientHess (fun _ ↦ c) x = 0 := by
  ext i j
  simp [fderiv_const_apply]

/-- The spherical gradient `Q_x (∇ f(x))` of `f : EuclideanSpace ℝ (Fin N) → ℝ` at `x`. -/
def sphericalGrad {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  tangentProjCLM x (ambientGrad f x)

/-- Definitional unfolding of `Metric.sphericalGrad`. -/
theorem sphericalGrad_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad f x = tangentProjCLM x (ambientGrad f x) := by
  rw [sphericalGrad]

/-- Spherical gradient of a constant function vanishes. -/
@[simp]
theorem sphericalGrad_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun _ ↦ c) x = 0 := by
  rw [sphericalGrad_def, ambientGrad_const, map_zero]

/-- Linearity of `Metric.sphericalGrad` under addition. -/
theorem sphericalGrad_add {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    sphericalGrad (fun y ↦ f y + g y) x = sphericalGrad f x + sphericalGrad g x := by
  rw [sphericalGrad_def, ambientGrad_def, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add hf hg, map_add, map_add, ← ambientGrad_def, ← ambientGrad_def,
    ← sphericalGrad_def, ← sphericalGrad_def]

/-- Linearity of `Metric.sphericalGrad` under negation. -/
@[simp]
theorem sphericalGrad_neg {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y ↦ -f y) x = -sphericalGrad f x := by
  rw [sphericalGrad_def, ambientGrad_def, show (fun y ↦ -f y) = -f from rfl,
    fderiv_neg, map_neg, map_neg, ← ambientGrad_def, ← sphericalGrad_def]

/-- Linearity of `Metric.sphericalGrad` under subtraction. -/
theorem sphericalGrad_sub {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    sphericalGrad (fun y ↦ f y - g y) x = sphericalGrad f x - sphericalGrad g x := by
  rw [sphericalGrad_def, ambientGrad_def, show (fun y ↦ f y - g y) = f - g from rfl,
    fderiv_sub hf hg, map_sub, map_sub, ← ambientGrad_def, ← ambientGrad_def,
    ← sphericalGrad_def, ← sphericalGrad_def]

private lemma fderiv_const_mul_uncond {N : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [fderiv_const_apply]
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro h
        have h1 : DifferentiableAt ℝ (fun y ↦ c⁻¹ * (c * f y)) x := h.const_mul c⁻¹
        have h2 : (fun y ↦ c⁻¹ * (c * f y)) = f := by
          ext y
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        rw [h2] at h1
        exact hf h1
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

/-- Linearity of `Metric.sphericalGrad` under constant scalar multiplication. -/
theorem sphericalGrad_smul {N : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y ↦ c * f y) x = c • sphericalGrad f x := by
  rw [sphericalGrad_def, ambientGrad_def, fderiv_const_mul_uncond, map_smul, map_smul,
    ← ambientGrad_def, ← sphericalGrad_def]

/-- Product rule for `Metric.sphericalGrad`. -/
theorem sphericalGrad_mul {N : ℕ} {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    sphericalGrad (fun y ↦ f y * g y) x =
      f x • sphericalGrad g x + g x • sphericalGrad f x := by
  rw [sphericalGrad_def, ambientGrad_def, show (fun y ↦ f y * g y) = f * g from rfl,
    fderiv_mul hf hg, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    ← ambientGrad_def, ← ambientGrad_def, ← sphericalGrad_def, ← sphericalGrad_def]

/-- Spherical gradient of the linear functional `y ↦ ⟪w, y⟫_ℝ` equals `tangentProjCLM x w`. -/
@[simp]
theorem sphericalGrad_inner {N : ℕ} (w x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y ↦ ⟪w, y⟫_ℝ) x = tangentProjCLM x w := by
  rw [sphericalGrad_def, ambientGrad_def]
  have hf : (fun y ↦ ⟪w, y⟫_ℝ) = (innerSL ℝ w : EuclideanSpace ℝ (Fin N) → ℝ) := rfl
  rw [hf, (innerSL ℝ w).fderiv]
  congr 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v
  simp

/-- Spherical gradient of the `i`-th coordinate function `y ↦ y.ofLp i` equals
`tangentProjCLM x (EuclideanSpace.single i 1)`. -/
@[simp]
theorem sphericalGrad_coord {N : ℕ} (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y ↦ y.ofLp i) x = tangentProjCLM x (EuclideanSpace.single i 1) := by
  have hcoord : (fun y : EuclideanSpace ℝ (Fin N) ↦ y.ofLp i) =
      fun y ↦ ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ := by
    ext y
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
  rw [hcoord]
  exact sphericalGrad_inner (EuclideanSpace.single i 1) x

/-- Spherical gradient of `y ↦ ⟪y, w⟫_ℝ` equals `tangentProjCLM x w`. -/
@[simp]
theorem sphericalGrad_inner_right {N : ℕ} (w x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y ↦ ⟪y, w⟫_ℝ) x = tangentProjCLM x w := by
  have hcomm : (fun y ↦ ⟪y, w⟫_ℝ) = fun y ↦ ⟪w, y⟫_ℝ := by
    ext y
    exact real_inner_comm w y
  rw [hcomm]
  exact sphericalGrad_inner w x

/-- `Metric.sphericalGrad f x` is orthogonal to `x` whenever `x ≠ 0`. -/
theorem inner_self_sphericalGrad {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ⟪x, sphericalGrad f x⟫_ℝ = 0 := by
  rw [sphericalGrad_def]
  exact inner_self_tangentProjCLM hx (ambientGrad f x)

/-- The spherical Hessian matrix `Q_x (∇² f(x)) Q_x - (⟪∇ f(x), x⟫_ℝ / N) Q_x`. -/
def sphericalHess {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  tangentProj x * ambientHess f x * tangentProj x -
    (⟪ambientGrad f x, x⟫_ℝ / (N : ℝ)) • tangentProj x

/-- Definitional unfolding of `Metric.sphericalHess`. -/
theorem sphericalHess_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHess f x =
      tangentProj x * ambientHess f x * tangentProj x -
        (⟪ambientGrad f x, x⟫_ℝ / (N : ℝ)) • tangentProj x := by
  rw [sphericalHess]

/-- Entrywise evaluation of `Metric.sphericalHess`. -/
theorem sphericalHess_apply {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    sphericalHess f x i j =
      (tangentProj x * ambientHess f x * tangentProj x) i j -
        (⟪ambientGrad f x, x⟫_ℝ / (N : ℝ)) * tangentProj x i j := by
  rw [sphericalHess_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- Spherical Hessian of a constant function vanishes. -/
@[simp]
theorem sphericalHess_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalHess (fun _ ↦ c) x = 0 := by
  rw [sphericalHess_def, ambientHess_const, ambientGrad_const, inner_zero_left, zero_div,
    zero_smul, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- The spherical Laplacian `trace (sphericalHess f x)`. -/
def sphericalLaplacian {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Matrix.trace (sphericalHess f x)

/-- Definitional unfolding of `Metric.sphericalLaplacian`. -/
theorem sphericalLaplacian_def {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLaplacian f x = Matrix.trace (sphericalHess f x) := by
  rw [sphericalLaplacian]

/-- Spherical Laplacian of a constant function vanishes. -/
@[simp]
theorem sphericalLaplacian_const {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalLaplacian (fun _ ↦ c) x = 0 := by
  rw [sphericalLaplacian_def, sphericalHess_const, Matrix.trace_zero]

/-- Eigenfunction identity `Δ_{S_N} x_i = -kappaDim N * x_i` on `Metric.scaledSphere N`. -/
theorem sphericalLaplacian_coord {N : ℕ} (i : Fin N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ scaledSphere N) :
    sphericalLaplacian (fun y ↦ y.ofLp i) x = -kappaDim N * x.ofLp i := by
  have hN : 0 < N := Fin.pos i
  have hx0 : x ≠ 0 := ne_zero_of_mem_scaledSphere hN hx
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin N),
      ambientGrad (fun z ↦ z.ofLp i) y = EuclideanSpace.single i 1 := by
    intro y
    rw [ambientGrad_def]
    have hcoord : (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp i) =
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ) := by
      ext z
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hcoord, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).fderiv]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    simp
  have hhess : ambientHess (fun y ↦ y.ofLp i) x = 0 := by
    ext a b
    rw [ambientHess_apply]
    simp_rw [hgrad]
    rw [fderiv_const_apply]
    rfl
  rw [sphericalLaplacian_def, sphericalHess_def, hhess, Matrix.mul_zero, Matrix.zero_mul,
    zero_sub, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, trace_tangentProj hx0, hgrad x,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, kappaDim_def]
  ring

/-- Higher-order spherical covariant derivative of order `ℓ` along tangent projections of `v`. -/
def sphericalCovDeriv {N : ℕ} :
    ∀ (ℓ : ℕ), (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) →
      (Fin ℓ → EuclideanSpace ℝ (Fin N)) → ℝ
  | 0, f, x, _ => f x
  | ℓ + 1, f, x, v =>
    fderiv ℝ (fun y ↦ sphericalCovDeriv ℓ f y (fun i ↦ tangentProjCLM x (v i.succ))) x
      (tangentProjCLM x (v 0))

/-- Order-zero evaluation of `Metric.sphericalCovDeriv`. -/
@[simp]
theorem sphericalCovDeriv_zero {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (v : Fin 0 → EuclideanSpace ℝ (Fin N)) :
    sphericalCovDeriv 0 f x v = f x := by
  rw [sphericalCovDeriv]

/-- Recursive unfolding of `Metric.sphericalCovDeriv` at order `ℓ + 1`. -/
@[simp]
theorem sphericalCovDeriv_succ {N : ℕ} (ℓ : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (v : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin N)) :
    sphericalCovDeriv (ℓ + 1) f x v =
      fderiv ℝ (fun y ↦ sphericalCovDeriv ℓ f y (fun i ↦ tangentProjCLM x (v i.succ))) x
        (tangentProjCLM x (v 0)) := by
  rw [sphericalCovDeriv]

/-- First-order spherical covariant derivative equals the inner product with `sphericalGrad f x`. -/
theorem sphericalCovDeriv_one {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (v : Fin 1 → EuclideanSpace ℝ (Fin N)) :
    sphericalCovDeriv 1 f x v = ⟪sphericalGrad f x, v 0⟫_ℝ := by
  rw [sphericalCovDeriv_succ, sphericalGrad_def, inner_tangentProjCLM_left, ambientGrad_def]
  change fderiv ℝ f x (tangentProjCLM x (v 0)) =
    ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ f x),
      tangentProjCLM x (v 0)⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply]

/-- Pointwise operator norm of the `ℓ`-th spherical covariant derivative at `x`. -/
def sphericalCovDerivOpNorm {N : ℕ} :
    ℕ → (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ
  | 0, f, x => |f x|
  | ℓ + 1, f, x =>
    sSup ((fun v : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin N) ↦
      |sphericalCovDeriv (ℓ + 1) f x v|) '' {v | ∀ i, ‖v i‖ = 1})

/-- Order-zero evaluation of `Metric.sphericalCovDerivOpNorm`. -/
@[simp]
theorem sphericalCovDerivOpNorm_zero {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCovDerivOpNorm 0 f x = |f x| := by
  rw [sphericalCovDerivOpNorm]

/-- Recursive unfolding of `Metric.sphericalCovDerivOpNorm` at order `ℓ + 1`. -/
theorem sphericalCovDerivOpNorm_succ {N : ℕ} (ℓ : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCovDerivOpNorm (ℓ + 1) f x =
      sSup ((fun v : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin N) ↦
        |sphericalCovDeriv (ℓ + 1) f x v|) '' {v | ∀ i, ‖v i‖ = 1}) := by
  rw [sphericalCovDerivOpNorm]

/-- Nonnegativity of `Metric.sphericalCovDerivOpNorm`. -/
theorem sphericalCovDerivOpNorm_nonneg {N : ℕ} (ℓ : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ sphericalCovDerivOpNorm ℓ f x := by
  cases ℓ with
  | zero => exact abs_nonneg _
  | succ ℓ =>
    rw [sphericalCovDerivOpNorm_succ]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨v, _, rfl⟩
    exact abs_nonneg _

/-- First-order spherical covariant derivative operator norm equals `‖sphericalGrad f x‖`. -/
theorem sphericalCovDerivOpNorm_one {N : ℕ} (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    sphericalCovDerivOpNorm 1 f x = ‖sphericalGrad f x‖ := by
  rw [sphericalCovDerivOpNorm_succ]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : ({v : Fin 1 → EuclideanSpace ℝ (Fin 0) | ∀ i, ‖v i‖ = 1}) = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨0, ?_⟩
      have hv0 : v 0 = 0 := Subsingleton.elim _ _
      rw [hv0, norm_zero]
      exact zero_ne_one
    have hgrad0 : sphericalGrad f x = 0 := Subsingleton.elim _ _
    rw [hemp, Set.image_empty, Real.sSup_empty, hgrad0, norm_zero]
  · set S : Set ℝ := (fun v : Fin 1 → EuclideanSpace ℝ (Fin N) ↦
        |sphericalCovDeriv 1 f x v|) '' {v | ∀ i, ‖v i‖ = 1}
    have hne : S.Nonempty := by
      refine ⟨|sphericalCovDeriv 1 f x (fun _ ↦ EuclideanSpace.single ⟨0, hN⟩ 1)|,
        ⟨fun _ ↦ EuclideanSpace.single ⟨0, hN⟩ 1, fun _ ↦ ?_, rfl⟩⟩
      simp
    have hle : ∀ y ∈ S, y ≤ ‖sphericalGrad f x‖ := by
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [sphericalCovDeriv_one]
      calc |⟪sphericalGrad f x, v 0⟫_ℝ|
          ≤ ‖sphericalGrad f x‖ * ‖v 0‖ := abs_real_inner_le_norm _ _
        _ = ‖sphericalGrad f x‖ := by rw [hv 0, mul_one]
    have hbdd : BddAbove S := ⟨‖sphericalGrad f x‖, hle⟩
    apply le_antisymm (csSup_le hne hle)
    rcases eq_or_ne (sphericalGrad f x) 0 with h0 | hg
    · rw [h0, norm_zero]
      exact Real.sSup_nonneg (by rintro _ ⟨v, _, rfl⟩; exact abs_nonneg _)
    · set g := sphericalGrad f x
      set u : EuclideanSpace ℝ (Fin N) := ‖g‖⁻¹ • g
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
      have hmem : ‖g‖ ∈ S := by
        refine ⟨fun _ ↦ u, fun _ ↦ hu, ?_⟩
        dsimp only
        rw [sphericalCovDeriv_one, inner_smul_right, real_inner_self_eq_norm_sq]
        change |‖g‖⁻¹ * ‖g‖ ^ 2| = ‖g‖
        rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul, abs_norm]
      exact le_csSup hbdd hmem

/-- The `W^{n, ∞}` spherical Sobolev norm on `Metric.scaledSphere N`. -/
def sphericalSobolevNorm (N n : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1),
    (N : ℝ) ^ ((l : ℝ) / 2) * sSup ((fun x ↦ sphericalCovDerivOpNorm l f x) '' scaledSphere N)

/-- Definitional unfolding of `Metric.sphericalSobolevNorm`. -/
theorem sphericalSobolevNorm_def (N n : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    sphericalSobolevNorm N n f =
      ∑ l ∈ Finset.range (n + 1),
        (N : ℝ) ^ ((l : ℝ) / 2) *
          sSup ((fun x ↦ sphericalCovDerivOpNorm l f x) '' scaledSphere N) := by
  rw [sphericalSobolevNorm]

/-- Order-zero `W^{0, ∞}` spherical Sobolev norm equals the supremum of `|f|` on
`Metric.scaledSphere N`. -/
@[simp]
theorem sphericalSobolevNorm_zero (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    sphericalSobolevNorm N 0 f = sSup ((fun x ↦ |f x|) '' scaledSphere N) := by
  simp [sphericalSobolevNorm_def]

/-- Nonnegativity of `Metric.sphericalSobolevNorm`. -/
theorem sphericalSobolevNorm_nonneg (N n : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ sphericalSobolevNorm N n f := by
  rw [sphericalSobolevNorm_def]
  refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) ?_
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact sphericalCovDerivOpNorm_nonneg l f x

/-! ### Section 7: Positive and negative carrier witnesses (`N = 3`) -/

/-- Positive witness: `√3 • e₀` lies on `Metric.scaledSphere 3`. -/
theorem sqrt_three_smul_single_mem_scaledSphere :
    Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ scaledSphere 3 := by
  rw [mem_scaledSphere_iff, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 3),
    PiLp.norm_single, norm_one, mul_one, Nat.cast_ofNat]

/-- Positive witness: `kappaDim 3 = 2 / 3`. -/
theorem kappaDim_three : kappaDim 3 = 2 / 3 := by
  rw [kappaDim_def]
  norm_num

/-- Positive witness: trace of `tangentProj (√3 • e₀)` in `ℝ³` equals `2`. -/
theorem trace_tangentProj_sqrt_three_smul_single :
    Matrix.trace (tangentProj (Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = 2 := by
  have hx : Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 :=
    ne_zero_of_mem_scaledSphere (by norm_num) sqrt_three_smul_single_mem_scaledSphere
  rw [trace_tangentProj hx]
  norm_num

/-- Positive witness: `sphericalGrad (fun y ↦ y.ofLp 1) (√3 • e₀) = e₁` in `ℝ³`. -/
theorem sphericalGrad_coord_one_sqrt_three_smul_single :
    sphericalGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 1)
      (Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  rw [sphericalGrad_coord, tangentProjCLM_apply, inner_smul_left,
    EuclideanSpace.inner_single_left, conj_trivial]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [h01]

/-- Positive witness: `sphericalLaplacian (fun y ↦ y.ofLp 0) (√3 • e₀) = -(2 / 3) * √3` in `ℝ³`. -/
theorem sphericalLaplacian_coord_zero_sqrt_three_smul_single :
    sphericalLaplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0)
      (Real.sqrt 3 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      -(2 / 3) * Real.sqrt 3 := by
  rw [sphericalLaplacian_coord 0 sqrt_three_smul_single_mem_scaledSphere, kappaDim_three]
  simp

/-- Negative witness: the origin `0` does not lie on `Metric.scaledSphere 3`. -/
theorem zero_notMem_scaledSphere_three :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ scaledSphere 3 := by
  rw [mem_scaledSphere_iff, norm_zero]
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne

/-- Negative witness: the unit vector `e₀` does not lie on `Metric.scaledSphere 3`. -/
theorem single_zero_notMem_scaledSphere_three :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∉ scaledSphere 3 := by
  rw [mem_scaledSphere_iff, PiLp.norm_single, norm_one]
  intro h
  have hsq := congrArg (· ^ 2) h
  norm_num at hsq

end Metric

end

end
