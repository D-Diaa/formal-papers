/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.ConformalPFunction
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Sphere.Connected

/-!
# Closed-Ball Boundary Geometry, Volume Bridges, and Trace Sobolev Quotients

Reusable infrastructure under standard Lean axioms on `FlatClosedBall m` (`(m + 1)`-dimensional
closed Euclidean unit ball) and general Riemannian manifolds:

1. **Boundary diffeomorphism, connectedness, and Riemannian isometry**:
   `sphereDiffeomorphBoundaryFlatClosedBall m`, `instConnectedSpaceBoundaryFlatClosedBall`
   (`1 ≤ m`), and `sphereBoundaryFlatClosedBallIsometry m : sphere 0 1 ≃ᵢₘ ∂(FlatClosedBall m)`.
2. **Boundary and interior volume bridges**:
   exact `MeasurePreserving` identification of `riemannianVolume (𝓡 m) ∂(FlatClosedBall m)` with
   `riemannianVolume (𝓡 m) (sphere 0 1)` (`= (volume).toSphere`) and Hausdorff surface measure
   `μHE[m].restrict (sphere 0 1)` with total mass `TauCeti.roundSphereVolume m`, together with the
   interior volume bridge `(riemannianVolume (FlatClosedBall m)).map (flatClosedBallVal m) =
   volume.restrict (Metric.ball 0 1)`.
3. **Closed conformal gradients & continuous vanishing**:
   `isClosedConformalGradient_flatClosedBallHalfNormSq`,
   `isClosedConformalGradient_flatClosedBallHalfNormSq_add`, and
   `eq_zero_of_integral_eq_zero_of_nonneg`.
4. **Ball trace Sobolev quotient & infimum**:
   `ballTraceSobolevQuotient` and `ballTraceSobolevInf` (strictly restricted to functions with
   positive boundary `L^{q+1}` integral so division by zero cannot collapse the infimum), with
   constant-function and nonnegativity lemmas.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function MeasureTheory Metric Module
  PaperLib.Geometry.Riemannian Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace

namespace TauCeti.Manifold

/-! ### 1. Continuous Nonnegative Integral Vanishing & Closed Conformal Gradients -/

section ContinuousVanishing

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

/-- If `f : N → ℝ` is continuous, nonnegative, and integrable with `∫ f dV = 0` on a Lindelöf `C¹`
Riemannian manifold with continuous metric, then `f` vanishes identically. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg {f : N → ℝ} (hf : Continuous f)
    (hf_nonneg : ∀ x : N, 0 ≤ f x) (hint : Integrable f (TauCeti.riemannianVolume I N))
    (h0 : ∫ x : N, f x ∂TauCeti.riemannianVolume I N = 0) (x : N) : f x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg hf_nonneg hint).mp h0
  by_contra hne
  have hx_pos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hne)
  exact ((isOpen_lt continuous_const hf).measure_pos (TauCeti.riemannianVolume I N)
    ⟨x, hx_pos⟩).ne' (measure_mono_null (fun _ (hz : 0 < f _) ↦ hz.ne') (ae_iff.mp hae))

/-- Compact specialization of `eq_zero_of_integral_eq_zero_of_nonneg`. -/
theorem eq_zero_of_integral_eq_zero_of_nonneg_of_compactSpace [CompactSpace N] {f : N → ℝ}
    (hf : Continuous f) (hf_nonneg : ∀ x : N, 0 ≤ f x)
    (h0 : ∫ x : N, f x ∂TauCeti.riemannianVolume I N = 0) (x : N) : f x = 0 :=
  eq_zero_of_integral_eq_zero_of_nonneg hf hf_nonneg
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h0 x

end ContinuousVanishing

section ConformalHalfNormSq

/-- On `FlatClosedBall m`, the Hessian of `flatClosedBallHalfNormSq m` equals the Riemannian inner
product everywhere. -/
theorem hessian_flatClosedBallHalfNormSq_eq_inner (m : ℕ) (x : FlatClosedBall m)
    (v w : TangentSpace (𝓡∂ (m + 1)) x) :
    hessian (𝓡∂ (m + 1)) (flatClosedBallHalfNormSq m) x v w = inner ℝ v w := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let U : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hU_cd : ContDiff ℝ 2 U := (contDiff_norm_sq ℝ).div_const 2
  have hfd1 (z : E) : HasFDerivAt U (innerSL ℝ z) z := by
    have h0 := ((hasFDerivAt_id z).norm_sq).const_smul ((2 : ℝ)⁻¹)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [U, div_eq_inv_mul, smul_eq_mul]) |>.congr_fderiv ?_
    ext q; simp [smul_eq_mul]
  have hgradU : gradient U = id := by
    ext z : 1; exact ext_inner_right ℝ fun q ↦ by
      rw [inner_gradient_left, (hfd1 z).fderiv, innerSL_apply_apply]; rfl
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal m
  have hfun : flatClosedBallHalfNormSq m = U ∘ flatClosedBallVal m := by
    ext z; simp only [Function.comp_apply, flatClosedBallHalfNormSq_apply, U]
  rw [hfun, hiso.hessian_comp hU_cd.contMDiff.contMDiffAt,
    hessian_eq_iteratedFDeriv_model_space (by rw [hgradU]; exact differentiableAt_id),
    iteratedFDeriv_two_apply,
    show fderiv ℝ U = fun z ↦ innerSL ℝ z from funext fun z ↦ (hfd1 z).fderiv,
    (innerSL ℝ).hasFDerivAt.fderiv]
  change inner ℝ (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal m) x v))
    (NormedSpace.fromTangentSpace _ (mfderiv _ _ (flatClosedBallVal m) x w)) = _
  rw [← inner_tangentSpace_vectorSpace, hiso.inner_mfderiv]

/-- `flatClosedBallHalfNormSq m` has closed conformal gradient on `FlatClosedBall m`. -/
theorem isClosedConformalGradient_flatClosedBallHalfNormSq (m : ℕ) :
    IsClosedConformalGradient (𝓡∂ (m + 1)) (flatClosedBallHalfNormSq m) := by
  rw [isClosedConformalGradient_iff_exists_hessian_eq_mul_inner]
  exact ⟨contMDiff_flatClosedBallHalfNormSq m, fun _ ↦ 1, fun x X Y ↦ by
    rw [hessian_flatClosedBallHalfNormSq_eq_inner m x X Y, one_mul]⟩

/-- Any constant shift `x ↦ ‖x‖² / 2 + c` has closed conformal gradient on `FlatClosedBall m`. -/
theorem isClosedConformalGradient_flatClosedBallHalfNormSq_add (m : ℕ) (c : ℝ) :
    IsClosedConformalGradient (𝓡∂ (m + 1)) (fun x ↦ flatClosedBallHalfNormSq m x + c) :=
  (isClosedConformalGradient_flatClosedBallHalfNormSq m).add
    (isClosedConformalGradient_const (𝓡∂ (m + 1)) c)

end ConformalHalfNormSq

/-! ### 2. Boundary Diffeomorphism, Connectedness, and Riemannian Isometry -/

section BoundarySphereBridge

private local instance {m : ℕ} :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma mem_boundary_ofWithMetric_iff {m : ℕ} (x : FlatClosedBall m) :
    x ∈ (𝓡∂ (m + 1)).boundary (FlatClosedBall m) ↔
      x.ofWithMetric ∈ (𝓡∂ (m + 1)).boundary (Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  simp only [ModelWithCorners.boundary, Set.mem_ofPred_eq,
    ModelWithCorners.isBoundaryPoint_iff, WithMetric.extChartAt_apply]

/-- Smooth diffeomorphism between the round unit sphere `S^m` and `∂(FlatClosedBall m)`. -/
def sphereDiffeomorphBoundaryFlatClosedBall (m : ℕ) :
    Diffeomorph (𝓡 m) (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ∞ where
  toEquiv :=
    { toFun := fun x ↦
        ⟨WithMetric.toWithMetric (flatClosedBallMetric m)
            ((TauCeti.sphereDiffeomorphBoundaryClosedBall (n := m) x).1),
          by rw [mem_boundary_ofWithMetric_iff, WithMetric.ofWithMetric_toWithMetric]
             exact (TauCeti.sphereDiffeomorphBoundaryClosedBall (n := m) x).2⟩
      invFun := fun y ↦
        ⟨flatClosedBallVal m y.1,
          mem_sphere_zero_iff_norm.mpr ((mem_boundary_flatClosedBall_iff m y.1).mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (by simp [flatClosedBallVal_toWithMetric])
      right_inv := fun y ↦ Subtype.ext (flatClosedBallVal_injective m (by
        simp [flatClosedBallVal_toWithMetric])) }
  contMDiff_toFun := by
    let _ : IsManifold (𝓡∂ (m + 1)) ∞ (Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := IsManifold.of_le (n := ω) (by simp)
    refine (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (n := m)
      (M := FlatClosedBall m)).mpr ?_
    change ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞
      (WithMetric.toWithMetric (flatClosedBallMetric m) ∘ Subtype.val ∘
        TauCeti.sphereDiffeomorphBoundaryClosedBall (n := m))
    refine (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric m) (k := ∞)).comp ?_
    refine (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := m) (k := ∞)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).contMDiff.comp ?_
    exact (TauCeti.sphereDiffeomorphBoundaryClosedBall (n := m)).contMDiff.of_le le_top
  contMDiff_invFun :=
    ((contMDiff_flatClosedBallVal m).comp
      (contMDiff_boundaryInclusion (by simp))).codRestrict_sphere _

@[simp]
theorem flatClosedBallVal_sphereDiffeomorphBoundaryFlatClosedBall_apply (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    flatClosedBallVal m (sphereDiffeomorphBoundaryFlatClosedBall m x).1 = x.1 := by
  dsimp [sphereDiffeomorphBoundaryFlatClosedBall]
  rw [flatClosedBallVal_toWithMetric]
  exact TauCeti.sphereDiffeomorphBoundaryClosedBall_apply_coe x

@[simp]
theorem sphereDiffeomorphBoundaryFlatClosedBall_symm_apply_val (m : ℕ)
    (y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) :
    ((sphereDiffeomorphBoundaryFlatClosedBall m).symm y).1 = flatClosedBallVal m y.1 := by
  rw [sphereDiffeomorphBoundaryFlatClosedBall]
  rfl

/-- For `1 ≤ m`, the boundary `∂(FlatClosedBall m)` is connected. -/
instance instConnectedSpaceBoundaryFlatClosedBall (m : ℕ) [NeZero m] :
    ConnectedSpace ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
    TauCeti.connectedSpace_sphere (n := m)
  (sphereDiffeomorphBoundaryFlatClosedBall m).toHomeomorph.surjective.connectedSpace
    (sphereDiffeomorphBoundaryFlatClosedBall m).continuous

/-- Connectedness of `∂(FlatClosedBall m)` from explicit hypothesis `1 ≤ m`. -/
theorem connectedSpace_boundary_flatClosedBall {m : ℕ} (hm : 1 ≤ m) :
    ConnectedSpace ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
  have : NeZero m := ⟨by omega⟩
  inferInstance

/-- Canonical Riemannian isometry `S^m ≃ᵢₘ ∂(FlatClosedBall m)`. -/
@[expose] def sphereBoundaryFlatClosedBallIsometry (m : ℕ) :
    TauCeti.RiemannianIsometry (𝓡 m) (𝓡 m)
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) where
  toDiffeomorph := sphereDiffeomorphBoundaryFlatClosedBall m
  inner_mfderiv' x v w := by
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let Φ := sphereDiffeomorphBoundaryFlatClosedBall m
    let ι : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) → FlatClosedBall m := boundaryInclusion
    let ψ : FlatClosedBall m → E := flatClosedBallVal m
    let _ : IsManifold (𝓡∂ (m + 1)) 1 (FlatClosedBall m) := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold (𝓡 m) 1 ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) :=
      IsManifold.of_le (n := ∞) (by simp)
    have hΦ_md : MDifferentiableAt (𝓡 m) (𝓡 m) Φ x :=
      (Φ.contMDiff.mdifferentiable (by simp)) x
    have hι_md : MDifferentiableAt (𝓡 m) (𝓡∂ (m + 1)) ι (Φ x) :=
      ((contMDiff_boundaryInclusion (n := m) (M := FlatClosedBall m) (r := 1)
        one_ne_zero).mdifferentiable one_ne_zero) (Φ x)
    have hψ_md : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, E) ψ (Φ x).1 :=
      ((contMDiff_flatClosedBallVal m (k := 1)).mdifferentiable one_ne_zero) (Φ x).1
    have hcomp_fn : ψ ∘ ι ∘ Φ = ((↑) : sphere (0 : E) 1 → E) := funext fun z ↦
      flatClosedBallVal_sphereDiffeomorphBoundaryFlatClosedBall_apply m z
    have hdiff (u : TangentSpace (𝓡 m) x) :
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) ψ (ι (Φ x))
          (mfderiv (𝓡 m) (𝓡∂ (m + 1)) ι (Φ x) (mfderiv (𝓡 m) (𝓡 m) Φ x u)) =
        mvfderiv (𝓡 m) ((↑) : sphere (0 : E) 1 → E) x u := by
      have h1 := mfderiv_comp x hψ_md (hι_md.comp x hΦ_md)
      have h2 := mfderiv_comp x hι_md hΦ_md
      have h3 : mfderiv (𝓡 m) 𝓘(ℝ, E) (ψ ∘ ι ∘ Φ) x u =
          mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) ψ (ι (Φ x))
            (mfderiv (𝓡 m) (𝓡∂ (m + 1)) ι (Φ x) (mfderiv (𝓡 m) (𝓡 m) Φ x u)) := by
        rw [h1, ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.comp_apply]; rfl
      rw [← h3]
      change mfderiv (𝓡 m) 𝓘(ℝ, E) (ψ ∘ ι ∘ Φ) x u = _
      rw [hcomp_fn, mvfderiv_apply_eq_mfderiv_apply]
    rw [inner_tangentSpace_boundary (Φ x),
      ← (isLocalRiemannianIsometry_flatClosedBallVal m).inner_mfderiv (Φ x).1,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ
        (NormedSpace.fromTangentSpace (ψ (ι (Φ x)))
          (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) ψ (ι (Φ x))
            (mfderiv (𝓡 m) (𝓡∂ (m + 1)) ι (Φ x) (mfderiv (𝓡 m) (𝓡 m) Φ x v))))
        (NormedSpace.fromTangentSpace (ψ (ι (Φ x)))
          (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) ψ (ι (Φ x))
            (mfderiv (𝓡 m) (𝓡∂ (m + 1)) ι (Φ x) (mfderiv (𝓡 m) (𝓡 m) Φ x w)))) = inner ℝ v w
    rw [hdiff v, hdiff w]
    exact (TauCeti.inner_tangentSpace_sphere x v w).symm

theorem coe_sphereBoundaryFlatClosedBallIsometry (m : ℕ) :
    (sphereBoundaryFlatClosedBallIsometry m).toDiffeomorph =
      sphereDiffeomorphBoundaryFlatClosedBall m := rfl

/-- Measure-preserving bridge from `riemannianVolume (𝓡 m) (sphere 0 1)` to
`riemannianVolume (𝓡 m) ∂(FlatClosedBall m)`. -/
theorem measurePreserving_sphereBoundaryFlatClosedBall (m : ℕ) :
    MeasurePreserving (sphereBoundaryFlatClosedBallIsometry m)
      (TauCeti.riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))
      (TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) :=
  (sphereBoundaryFlatClosedBallIsometry m).measurePreserving_riemannianVolume

/-- The total surface area of `∂(FlatClosedBall m)` equals `TauCeti.roundSphereVolume m`. -/
theorem riemannianTotalVolume_boundary_flatClosedBall (m : ℕ) :
    TauCeti.riemannianTotalVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      TauCeti.roundSphereVolume m := by
  rw [← (sphereBoundaryFlatClosedBallIsometry m).riemannianTotalVolume_eq,
    TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume]

/-- Extended-real boundary volume of `∂(FlatClosedBall m)` equals
`ENNReal.ofReal (TauCeti.roundSphereVolume m)`. -/
theorem riemannianVolume_boundary_flatClosedBall_univ (m : ℕ) :
    TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume m) := by
  rw [← TauCeti.ofReal_riemannianTotalVolume, riemannianTotalVolume_boundary_flatClosedBall]

/-- Pushforward of `riemannianVolume` on `∂(FlatClosedBall m)` along `y ↦ flatClosedBallVal m y.1`
equals normalized `m`-dimensional Euclidean Hausdorff measure restricted to `sphere 0 1`. -/
theorem map_riemannianVolume_boundary_flatClosedBall (m : ℕ) :
    (TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))).map
        (fun y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ↦ flatClosedBallVal m y.1) =
      (μHE[m] : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
        (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  let Φ := sphereBoundaryFlatClosedBallIsometry m
  have hΦ_meas : Measurable Φ := (sphereDiffeomorphBoundaryFlatClosedBall m).continuous.measurable
  have hval_meas : Measurable (fun y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ↦
      flatClosedBallVal m y.1) :=
    (contMDiff_flatClosedBallVal m (k := 0)).continuous.comp continuous_subtype_val |>.measurable
  have hmp := measurePreserving_sphereBoundaryFlatClosedBall m
  rw [← hmp.map_eq, Measure.map_map hval_meas hΦ_meas]
  have hcomp : (fun y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ↦
      flatClosedBallVal m y.1) ∘ Φ = ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) := funext fun x ↦ by
    simp only [Function.comp_def, Φ]
    exact flatClosedBallVal_sphereDiffeomorphBoundaryFlatClosedBall_apply m x
  rw [hcomp, TauCeti.riemannianVolume_sphere_eq_toSphere,
    ← TauCeti.euclideanHausdorffMeasure_restrict_sphere]
  congr 1; simp

/-- Pushing forward an integral on `∂(FlatClosedBall m)` to `sphere 0 1` under `μHE[m]`. -/
theorem integral_boundary_flatClosedBall_eq_setIntegral_sphere {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) → F) :
    ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), f (flatClosedBallVal m y.1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ z in sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f z ∂μHE[m] := by
  have hemb : MeasurableEmbedding (((↑) : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      EuclideanSpace ℝ (Fin (m + 1)))) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hΦ_emb : MeasurableEmbedding (sphereBoundaryFlatClosedBallIsometry m) :=
    (sphereDiffeomorphBoundaryFlatClosedBall m).toHomeomorph.measurableEmbedding
  have hmp := measurePreserving_sphereBoundaryFlatClosedBall m
  have h1 : ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), f (flatClosedBallVal m y.1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f (x : EuclideanSpace ℝ (Fin (m + 1)))
        ∂TauCeti.riemannianVolume (𝓡 m) (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
    rw [← hmp.integral_comp hΦ_emb (fun y ↦ f (flatClosedBallVal m y.1))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change f (flatClosedBallVal m (sphereDiffeomorphBoundaryFlatClosedBall m x).1) = f x.1
    rw [flatClosedBallVal_sphereDiffeomorphBoundaryFlatClosedBall_apply]
  rw [h1, TauCeti.riemannianVolume_sphere_eq_toSphere,
    TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure, finrank_euclideanSpace_fin,
    Nat.add_sub_cancel, ← hemb.integral_map, hemb.map_comap, Subtype.range_coe]

end BoundarySphereBridge

/-! ### 3. Interior Volume Bridge on `FlatClosedBall m` -/

section InteriorVolumeBridge

private noncomputable def toFlatClosedBall' {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    FlatClosedBall m :=
  if hy : ‖y‖ ≤ 1 then
    WithMetric.toWithMetric (flatClosedBallMetric m) ⟨y, mem_closedBall_zero_iff.mpr hy⟩
  else WithMetric.toWithMetric (flatClosedBallMetric m) ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma flatClosedBallVal_toFlatClosedBall' {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : ‖y‖ ≤ 1) :
    flatClosedBallVal m (toFlatClosedBall' y) = y := by
  simp only [toFlatClosedBall', hy, ↓reduceDIte, flatClosedBallVal_toWithMetric]

private lemma toFlatClosedBall'_flatClosedBallVal {m : ℕ} (x : FlatClosedBall m) :
    toFlatClosedBall' (flatClosedBallVal m x) = x := by
  simp only [toFlatClosedBall', norm_flatClosedBallVal_le m x, ↓reduceDIte]
  exact flatClosedBallVal_injective m (flatClosedBallVal_toWithMetric m _)

private lemma contMDiffAt_toFlatClosedBall' {m : ℕ}
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : ‖y‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞
      (toFlatClosedBall' (m := m)) y := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let g₀ : E → Metric.closedBall (0 : E) 1 := fun z ↦
    if hz : ‖z‖ ≤ 1 then ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    else ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hsub : (Subtype.val ∘ g₀) =ᶠ[𝓝 y] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
    simp [g₀, (mem_ball_zero_iff.mp hz).le]
  rw [show toFlatClosedBall' (m := m) =
      WithMetric.toWithMetric (flatClosedBallMetric m) ∘ g₀ from by
    ext z; by_cases hz : ‖z‖ ≤ 1 <;> simp [toFlatClosedBall', g₀, hz]]
  exact (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric m) (k := ∞)).contMDiffAt.comp
    y ((TauCeti.contMDiffAt_iff_comp_subtypeVal_closedBall (n := m + 1)).mpr
      (contMDiffAt_id.congr_of_eventuallyEq hsub))

/-- Pushforward of `riemannianVolume` on `FlatClosedBall m` under `flatClosedBallVal m` equals
Lebesgue measure restricted to the open unit ball `Metric.ball 0 1`. -/
theorem map_flatClosedBallVal_riemannianVolume (m : ℕ) :
    (TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)).map (flatClosedBallVal m) =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let _ : IsManifold (𝓡∂ (m + 1)) 1 (FlatClosedBall m) := IsManifold.of_le (n := ∞) (by simp)
  have hval_meas : Measurable (flatClosedBallVal m) :=
    (contMDiff_flatClosedBallVal m (k := 0)).continuous.measurable
  ext t ht
  have ht_ball : MeasurableSet (t ∩ Metric.ball (0 : E) 1) :=
    ht.inter Metric.isOpen_ball.measurableSet
  have hpre_eq : flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1) =
      toFlatClosedBall' '' (t ∩ Metric.ball (0 : E) 1) := by
    ext x; refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
    · refine ⟨flatClosedBallVal m x, ⟨hx1, hx2⟩, toFlatClosedBall'_flatClosedBallVal x⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      simp only [mem_preimage]
      rw [flatClosedBallVal_toFlatClosedBall' (mem_ball_zero_iff.mp hy2).le]
      exact ⟨hy1, hy2⟩
  have hbd_null : TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
      ((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) = 0 :=
    riemannianVolume_boundary_eq_zero (n := m) (M := FlatClosedBall m)
  have hpre_diff : flatClosedBallVal m ⁻¹' t \
      flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1) ⊆
      (𝓡∂ (m + 1)).boundary (FlatClosedBall m) := by
    intro x ⟨_, hnot⟩
    rw [mem_boundary_flatClosedBall_iff]
    by_contra hne
    have hlt : ‖flatClosedBallVal m x‖ < 1 :=
      lt_of_le_of_ne (norm_flatClosedBallVal_le m x) hne
    exact hnot ⟨‹_›, mem_ball_zero_iff.mpr hlt⟩
  have hvol_eq : TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
      (flatClosedBallVal m ⁻¹' t) =
      TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
        (toFlatClosedBall' '' (t ∩ Metric.ball (0 : E) 1)) := by
    rw [← hpre_eq]
    have hsub : flatClosedBallVal m ⁻¹' t ⊆
        flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1) ∪
          (flatClosedBallVal m ⁻¹' t \ flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) :=
      fun x hx ↦ by
        by_cases hx2 : x ∈ flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)
        · exact Or.inl hx2
        · exact Or.inr ⟨hx, hx2⟩
    have hs0 : TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
        (flatClosedBallVal m ⁻¹' t \ flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) = 0 :=
      measure_mono_null hpre_diff hbd_null
    have hle : TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
        (flatClosedBallVal m ⁻¹' t) ≤
        TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
          (flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) := by
      calc TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) (flatClosedBallVal m ⁻¹' t)
          ≤ TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
              (flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1) ∪
                (flatClosedBallVal m ⁻¹' t \
                  flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1))) :=
            measure_mono hsub
        _ ≤ TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
              (flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) +
            TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
              (flatClosedBallVal m ⁻¹' t \
                flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) :=
            measure_union_le _ _
        _ = TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
              (flatClosedBallVal m ⁻¹' (t ∩ Metric.ball (0 : E) 1)) := by rw [hs0, add_zero]
    exact le_antisymm hle (measure_mono (preimage_mono inter_subset_left))
  have hinj : InjOn (toFlatClosedBall' (m := m)) (t ∩ Metric.ball (0 : E) 1) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 := congrArg (flatClosedBallVal m) heq
    rwa [flatClosedBallVal_toFlatClosedBall' (mem_ball_zero_iff.mp hy₁.2).le,
      flatClosedBallVal_toFlatClosedBall' (mem_ball_zero_iff.mp hy₂.2).le] at h1
  have hmd : ∀ y ∈ t ∩ Metric.ball (0 : E) 1,
      MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ (m + 1)) (toFlatClosedBall' (m := m)) y := fun y hy ↦
    ((contMDiffAt_toFlatClosedBall' (mem_ball_zero_iff.mp hy.2)).of_le (by simp)).mdifferentiableAt
      one_ne_zero
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  have hjac : ∀ y ∈ t ∩ Metric.ball (0 : E) 1,
      TauCeti.riemannianJacobian (I := 𝓡∂ (m + 1)) b (toFlatClosedBall' (m := m)) y = 1 := by
    intro y hy
    have hid_ev : (flatClosedBallVal m ∘ toFlatClosedBall' (m := m)) =ᶠ[𝓝 y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy.2] with z hz
      exact flatClosedBallVal_toFlatClosedBall' (mem_ball_zero_iff.mp hz).le
    have hgram : Matrix.gram ℝ (fun i : Fin (m + 1) ↦
        mfderiv 𝓘(ℝ, E) (𝓡∂ (m + 1)) (toFlatClosedBall' (m := m)) y (b i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply]
      have hiso := isLocalRiemannianIsometry_flatClosedBallVal m
      rw [← hiso.inner_mfderiv (toFlatClosedBall' y), inner_tangentSpace_vectorSpace]
      have hcomp (k : Fin (m + 1)) :
          NormedSpace.fromTangentSpace (flatClosedBallVal m (toFlatClosedBall' y))
            (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) (flatClosedBallVal m) (toFlatClosedBall' y)
              (mfderiv 𝓘(ℝ, E) (𝓡∂ (m + 1)) (toFlatClosedBall' (m := m)) y (b k))) = b k := by
        have hcomp0 := mfderiv_comp (I' := 𝓡∂ (m + 1)) (I'' := 𝓘(ℝ, E)) y
          (hiso.mdifferentiableAt (toFlatClosedBall' y)) (hmd y hy)
        have h0 := congrArg (fun L ↦ L (b k)) hcomp0
        have h_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flatClosedBallVal m ∘ toFlatClosedBall' (m := m)) y)
            (b k) = mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) (flatClosedBallVal m) (toFlatClosedBall' y)
              (mfderiv 𝓘(ℝ, E) (𝓡∂ (m + 1)) (toFlatClosedBall' (m := m)) y (b k)) := h0
        rw [← h_eq, mfderiv_eq_fderiv, hid_ev.fderiv_eq, fderiv_id]
        rfl
      change inner ℝ (NormedSpace.fromTangentSpace _ _) (NormedSpace.fromTangentSpace _ _) = _
      rw [hcomp i, hcomp j]
      exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal i j
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram, Matrix.det_one, Real.sqrt_one]
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (by rw [finrank_euclideanSpace_fin]) ht_ball hinj hmd (fun _ ↦ 1)
  have hlint : ∫⁻ y in toFlatClosedBall' '' (t ∩ Metric.ball (0 : E) 1), (1 : ℝ≥0∞)
        ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) =
      TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m)
        (toFlatClosedBall' '' (t ∩ Metric.ball (0 : E) 1)) := by
    rw [setLIntegral_one]
  rw [Measure.map_apply hval_meas ht, Measure.restrict_apply ht, hvol_eq, ← hlint, hcov]
  rw [setLIntegral_congr_fun ht_ball fun y hy ↦ by rw [hjac y hy, ENNReal.ofReal_one, mul_one],
    setLIntegral_one, (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).addHaar_eq_volume]

/-- Integrating `f ∘ flatClosedBallVal m` over `FlatClosedBall m` against `riemannianVolume`
equals integrating `f` over `Metric.ball 0 1` against Lebesgue `volume`. -/
theorem integral_comp_flatClosedBallVal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : EuclideanSpace ℝ (Fin (m + 1)) → F) :
    ∫ x : FlatClosedBall m, f (flatClosedBallVal m x)
        ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, f y ∂volume := by
  have hemb : MeasurableEmbedding (flatClosedBallVal m) :=
    ((contMDiff_flatClosedBallVal m (k := 0)).continuous.isClosedEmbedding
      (flatClosedBallVal_injective m)).measurableEmbedding
  rw [← map_flatClosedBallVal_riemannianVolume m, hemb.integral_map]

end InteriorVolumeBridge

/-! ### 4. Ball Trace Sobolev Quotient and Infimum -/

section BallTraceSobolev

/-- The ball trace Sobolev quotient
`Q_{lam, q}(u) = (∫_B ‖∇u‖² + lam ∫_{∂B} u²) / (∫_{∂B} |u|^{q+1})^{2/(q+1)}`. -/
@[expose] def ballTraceSobolevQuotient (m : ℕ) (q lam : ℝ) (u : FlatClosedBall m → ℝ) : ℝ :=
  (∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) u x‖ ^ 2
      ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) +
    lam * ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (u y.1) ^ 2
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) /
    (∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) ^
        (2 / (q + 1))

theorem ballTraceSobolevQuotient_def (m : ℕ) (q lam : ℝ) (u : FlatClosedBall m → ℝ) :
    ballTraceSobolevQuotient m q lam u =
      (∫ x : FlatClosedBall m, ‖mgradient (𝓡∂ (m + 1)) u x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (FlatClosedBall m) +
        lam * ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), (u y.1) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) /
        (∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) ^
            (2 / (q + 1)) := rfl

/-- The infimum `S_{lam, q}` of `ballTraceSobolevQuotient m q lam` over smooth
`u : FlatClosedBall m → ℝ` with strictly positive boundary `L^{q+1}` integral
`0 < ∫_{∂B} |u|^{q+1}`. -/
@[expose] def ballTraceSobolevInf (m : ℕ) (q lam : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : FlatClosedBall m → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ u ∧
    0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ∧
    r = ballTraceSobolevQuotient m q lam u }

theorem ballTraceSobolevInf_def (m : ℕ) (q lam : ℝ) :
    ballTraceSobolevInf m q lam =
      sInf { r : ℝ | ∃ u : FlatClosedBall m → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ u ∧
        0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
          ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ∧
        r = ballTraceSobolevQuotient m q lam u } := rfl

/-- Nonnegativity of `ballTraceSobolevQuotient` for `0 ≤ lam`. -/
theorem ballTraceSobolevQuotient_nonneg (m : ℕ) (q : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : FlatClosedBall m → ℝ) : 0 ≤ ballTraceSobolevQuotient m q lam u := by
  rw [ballTraceSobolevQuotient_def]
  refine div_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _)))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- For `0 ≤ lam`, the admissible set for `ballTraceSobolevInf` is bounded below by `0`. -/
theorem bddBelow_ballTraceSobolevSet (m : ℕ) (q : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow { r : ℝ | ∃ u : FlatClosedBall m → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ u ∧
      0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ∧
      r = ballTraceSobolevQuotient m q lam u } :=
  ⟨0, by rintro r ⟨u, _, _, rfl⟩; exact ballTraceSobolevQuotient_nonneg m q hlam u⟩

/-- Nonnegativity of `ballTraceSobolevInf m q lam` when `0 ≤ lam`. -/
theorem ballTraceSobolevInf_nonneg (m : ℕ) (q : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ ballTraceSobolevInf m q lam := by
  by_cases hne : ({ r : ℝ | ∃ u : FlatClosedBall m → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ u ∧
      0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
        ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) ∧
      r = ballTraceSobolevQuotient m q lam u } : Set ℝ).Nonempty
  · exact le_csInf hne fun r ⟨u, _, _, hr⟩ ↦ hr ▸ ballTraceSobolevQuotient_nonneg m q hlam u
  · rw [ballTraceSobolevInf_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Evaluating `ballTraceSobolevQuotient m q lam` on a nonzero constant `c ≠ 0`. -/
theorem ballTraceSobolevQuotient_const (m : ℕ) {q : ℝ} (hq : -1 < q) (lam : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    ballTraceSobolevQuotient m q lam (fun _ ↦ c) =
      lam * (TauCeti.roundSphereVolume m) ^ ((q - 1) / (q + 1)) := by
  have hq1 : 0 < q + 1 := by linarith
  have hS_pos : 0 < TauCeti.roundSphereVolume m := TauCeti.roundSphereVolume_pos m
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hgrad0 : ∀ x : FlatClosedBall m,
      mgradient (𝓡∂ (m + 1)) (fun _ : FlatClosedBall m ↦ c) x = 0 := fun x ↦
    ext_inner_right ℝ fun v ↦ by rw [inner_mgradient, mvfderiv_const, zero_apply, inner_zero_left]
  have hvol_bd : (TauCeti.riemannianVolume (𝓡 m)
      ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))).real univ = TauCeti.roundSphereVolume m := by
    rw [← TauCeti.riemannianTotalVolume_def, riemannianTotalVolume_boundary_flatClosedBall]
  rw [ballTraceSobolevQuotient_def]
  simp only [hgrad0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add, integral_const, smul_eq_mul, hvol_bd]
  have hpow1 : (TauCeti.roundSphereVolume m * |c| ^ (q + 1)) ^ (2 / (q + 1)) =
      (TauCeti.roundSphereVolume m) ^ (2 / (q + 1)) * |c| ^ 2 := by
    rw [Real.mul_rpow hS_pos.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
      show (q + 1) * (2 / (q + 1)) = (2 : ℝ) by field_simp [hq1.ne'], Real.rpow_two]
  rw [hpow1, sq_abs, show lam * (TauCeti.roundSphereVolume m * c ^ 2) /
      ((TauCeti.roundSphereVolume m) ^ (2 / (q + 1)) * c ^ 2) =
      lam * (TauCeti.roundSphereVolume m / (TauCeti.roundSphereVolume m) ^ (2 / (q + 1))) by
        field_simp [hc]]
  have hrpow_div : TauCeti.roundSphereVolume m / (TauCeti.roundSphereVolume m) ^ (2 / (q + 1)) =
      (TauCeti.roundSphereVolume m) ^ (1 - 2 / (q + 1)) := by
    rw [Real.rpow_sub hS_pos 1 (2 / (q + 1)), Real.rpow_one]
  rw [hrpow_div]; congr 2; field_simp [hq1.ne']; ring

/-- Positive boundary `L^{q+1}` integral of any nonzero constant on `∂(FlatClosedBall m)`. -/
theorem integral_boundary_const_rpow_pos (m : ℕ) (q : ℝ) {c : ℝ} (hc : c ≠ 0) :
    0 < ∫ _ : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |c| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)) := by
  have hvol_bd : (TauCeti.riemannianVolume (𝓡 m)
      ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))).real univ = TauCeti.roundSphereVolume m := by
    rw [← TauCeti.riemannianTotalVolume_def, riemannianTotalVolume_boundary_flatClosedBall]
  rw [integral_const, smul_eq_mul, hvol_bd]
  exact mul_pos (TauCeti.roundSphereVolume_pos m) (Real.rpow_pos_of_pos (abs_pos.mpr hc) _)

/-- Upper bound `ballTraceSobolevInf m q lam ≤ ballTraceSobolevQuotient m q lam u` for any
smooth `u` with positive boundary `L^{q+1}` integral (`0 ≤ lam`). -/
theorem ballTraceSobolevInf_le (m : ℕ) (q : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : FlatClosedBall m → ℝ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ u)
    (hu_bd : 0 < ∫ y : ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m)), |u y.1| ^ (q + 1)
      ∂TauCeti.riemannianVolume (𝓡 m) ↥((𝓡∂ (m + 1)).boundary (FlatClosedBall m))) :
    ballTraceSobolevInf m q lam ≤ ballTraceSobolevQuotient m q lam u :=
  csInf_le (bddBelow_ballTraceSobolevSet m q hlam) ⟨u, hu, hu_bd, rfl⟩

/-- Constant-function upper bound `S_{lam, q} ≤ lam * |S^m|^((q-1)/(q+1))` (`-1 < q`, `0 ≤ lam`). -/
theorem ballTraceSobolevInf_le_mul_roundSphereVolume (m : ℕ) {q lam : ℝ} (hq : -1 < q)
    (hlam : 0 ≤ lam) :
    ballTraceSobolevInf m q lam ≤ lam * (TauCeti.roundSphereVolume m) ^ ((q - 1) / (q + 1)) := by
  calc ballTraceSobolevInf m q lam
      ≤ ballTraceSobolevQuotient m q lam (fun _ ↦ 1) :=
        ballTraceSobolevInf_le m q hlam contMDiff_const
          (integral_boundary_const_rpow_pos m q one_ne_zero)
    _ = lam * (TauCeti.roundSphereVolume m) ^ ((q - 1) / (q + 1)) :=
        ballTraceSobolevQuotient_const m hq lam one_ne_zero

end BallTraceSobolev

end TauCeti.Manifold

end
