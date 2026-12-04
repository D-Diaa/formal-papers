/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.BundleSmoothness
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.CliffordCurvature
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.NormalCoordComm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Synchronous Connection 1-Form, Curvature Structure Equation, and Clifford Filtration

Constructs the synchronous-gauge conjugated curvature `synchronousConjugatedCurvature` and the
synchronous connection 1-form `Γ_i(x₀, e; y) : V x₀ →L[ℝ] V x₀` associated to radial parallel
transport along geodesic rays from `x₀`, establishes the covariant derivative pullback formula
`τ⁻¹(∇_{∂_i} σ) = ∂_i s + Γ_i s`, `C^∞` regularity on normal balls, the radial gauge identity
`∑ i, y i • Γ_i(y) = 0`, the Cartan curvature structure equation
`∂_p Γ_i - ∂_i Γ_p + [Γ_p, Γ_i] = τ⁻¹ R^∇(∂_p, ∂_i) τ`, the origin 1-jet Taylor formula
`Γ_i(0) = 0` and `∂_p Γ_i(0) = (1/2) R^∇_{x₀}(e_p, e_i)`, exact ray-integral reconstruction from
curvature, degree-2 Clifford filtration membership, `O(n)` equivariance, and non-vacuity witnesses
on flat Euclidean 2-space and the curved round 2-sphere.

## Main declarations

- `TauCeti.synchronousConjugatedCurvature`, `TauCeti.synchronousConjugatedCurvature_apply`,
  `TauCeti.synchronousConjugatedCurvature_zero`: radial-parallel-transport conjugate of
  `cov.curvatureTensor` along `normalMap`.
- `TauCeti.synchronousConnForm`, `TauCeti.synchronousConnForm_def`,
  `TauCeti.synchronousConnForm_apply`, `TauCeti.synchronousConnForm_of_not_mem`,
  `TauCeti.synchronousConnForm_congr_radius`, `TauCeti.inner_synchronousConnForm_skew`,
  `TauCeti.synchronousConnForm_changeBasis`: synchronous connection 1-form, skew-adjointness, and
  `O(n)` change-of-basis transformation law.
- `TauCeti.cov_synchronousSection_eq`, `TauCeti.synchronousConnForm_cov_pullback`: covariant
  derivative pushforward and pullback formulas `τ⁻¹ (∇_{∂_i} σ) = ∂_i s + Γ_i s`.
- `TauCeti.contDiffOn_synchronousConnForm`, `TauCeti.sum_smul_synchronousConnForm_eq_zero`:
  `C^∞` regularity on normal balls and exact radial gauge `∑ i, y i • Γ_i(y) = 0`.
- `TauCeti.synchronousConnForm_curvature_eq`, `TauCeti.synchronousConnForm_zero`,
  `TauCeti.fderiv_synchronousConnForm_zero`, `TauCeti.synchronous_connection_taylor`,
  `TauCeti.synchronous_connection_integral_ray`: Cartan structure equation, origin 1-jet Taylor
  formula, and ray-integral reconstruction from conjugated curvature.
- `TauCeti.synchronousConnForm_mem_cliffordFiltration_two`: exact degree-2 Clifford filtration
  membership `Γ_i(x₀, e; y) ∈ cliffordFiltration (c x₀) 2` on the entire normal ball.
- `TauCeti.norm_iteratedFDeriv_synchronousConnForm_changeBasis_le`: `O(n)` equivariance bound for
  iterated Fréchet derivatives.
- `TauCeti.synchronousGauge_euclidean_witness`, `TauCeti.synchronousGauge_sphere_origin_witness`:
  non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` (with `Quaternion ℝ`) and the curved round
  2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset Module Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti

/-! ### 0. Internal helpers for normal coordinates and bundle transport casts -/

section Helpers

private lemma smul_mem_ball_of_Icc {n : ℕ} {r : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball 0 r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • y ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right] at hy ⊢
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy

private lemma fderiv_apply_clm_eq {P B C : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {g : P → (B →L[ℝ] C)} {y v : P}
    (hg : DifferentiableAt ℝ g y) (w : B) :
    fderiv ℝ (fun z ↦ g z w) y v = (fderiv ℝ g y v) w := by
  let ev : (B →L[ℝ] C) →L[ℝ] C := ContinuousLinearMap.apply ℝ C w
  exact congrArg (· v) (ev.hasFDerivAt.comp y hg.hasFDerivAt).fderiv

private lemma totalSpace_mk_sum_smul {M F : Type*} {V : M → Type*}
    [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
    {ι : Type*} (S : Finset ι) (c : ι → ℝ) {x y : M} (hxy : x = y)
    (f : ι → V x) (g : ι → V y)
    (h : ∀ a ∈ S, TotalSpace.mk' F x (f a) = TotalSpace.mk' F y (g a)) :
    TotalSpace.mk' F x (∑ a ∈ S, c a • f a) = TotalSpace.mk' F y (∑ a ∈ S, c a • g a) := by
  subst hxy; exact congrArg _ (Finset.sum_congr rfl fun a ha ↦
    congrArg (c a • ·) (eq_of_heq (Bundle.TotalSpace.ext_iff.mp (h a ha)).2))

private lemma totalSpace_mk_curvatureTensor_congr {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {q₁ q₂ : M} (hq : q₁ = q₂)
    {X₁ : TangentSpace I q₁} {X₂ : TangentSpace I q₂} (hX : HEq X₁ X₂)
    {Y₁ : TangentSpace I q₁} {Y₂ : TangentSpace I q₂} (hY : HEq Y₁ Y₂)
    {z₁ : V q₁} {z₂ : V q₂} (hz : HEq z₁ z₂) :
    TotalSpace.mk' F q₁ (cov.curvatureTensor q₁ X₁ Y₁ z₁) =
      TotalSpace.mk' F q₂ (cov.curvatureTensor q₂ X₂ Y₂ z₂) := by
  subst hq; cases eq_of_heq hX; cases eq_of_heq hY; cases eq_of_heq hz; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma repr_symm_mem_ball_of_mem {n : ℕ} {x₀ : M} {r : ℝ}
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    e.repr.symm y ∈ Metric.ball (0 : TangentSpace I x₀) r := by
  simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy

private lemma logE_normalMap_of_mem [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    e.repr (riemannianLog I M x₀ (Metric.ball 0 r) (normalMap I M x₀ e y)) = y := by
  rw [normalMap_eq_riemannianExp_repr_symm, riemannianLog_def,
    h.injOn.leftInvOn_invFunOn (repr_symm_mem_ball_of_mem e hy),
    LinearIsometryEquiv.apply_symm_apply]

private lemma normalMap_logE_of_mem [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ}
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r) :
    normalMap I M x₀ e (e.repr (riemannianLog I M x₀ (Metric.ball 0 r) q)) = q := by
  rw [normalMap_eq_riemannianExp_repr_symm, LinearIsometryEquiv.symm_apply_apply,
    riemannianLog_def, Function.invFunOn_eq hq]

private lemma logE_mapsTo [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ}
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    Set.MapsTo (fun q ↦ e.repr (riemannianLog I M x₀ (Metric.ball 0 r) q))
      (riemannianExp I M x₀ '' Metric.ball 0 r) (Metric.ball 0 r) := fun _ hq ↦ by
  simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using
    riemannianLog_mem hq

private lemma contMDiffOn_logE [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun q ↦ e.repr (riemannianLog I M x₀ (Metric.ball 0 r) q))
      (riemannianExp I M x₀ '' Metric.ball 0 r) :=
  e.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog

end Helpers

/-! ### 1. Conjugated curvature, synchronous 1-form, skew-adjointness, and `O(n)` equivariance -/

section DefinitionAndAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Synchronous-gauge conjugated curvature** `τ(y)⁻¹ ∘L R^∇_{normalMap x₀ e y}(X, Y) ∘L τ(y)`
as a continuous linear endomorphism of `V x₀`, where
`τ(y) := radialParallelBundle cov hcov x₀ (∑ j, y j • e j)`. -/
def synchronousConjugatedCurvature {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n))
    (X Y : TangentSpace I (normalMap I M x₀ e y)) : V x₀ →L[ℝ] V x₀ :=
  let v : TangentSpace I x₀ := ∑ j : Fin n, y j • e j
  let q : M := riemannianExp I M x₀ v
  have : FiniteDimensional ℝ (V q) := VectorBundle.finiteDimensional ℝ F V q
  let τ := radialParallelBundle cov hcov x₀ v
  τ.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((cov.curvatureTensorCLM q X Y).comp τ.toLinearIsometry.toContinuousLinearMap)

/-- Evaluation of `TauCeti.synchronousConjugatedCurvature` on `w : V x₀`. -/
@[simp]
theorem synchronousConjugatedCurvature_apply {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n))
    (X Y : TangentSpace I (normalMap I M x₀ e y)) (w : V x₀) :
    synchronousConjugatedCurvature cov hcov x₀ e y X Y w =
      (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
        (cov.curvatureTensor (normalMap I M x₀ e y) X Y
          (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)) := by
  dsimp only [synchronousConjugatedCurvature]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  exact congrArg (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
    (CovariantDerivative.curvatureTensorCLM_apply cov _ _ _ _)

/-- Additivity of `TauCeti.synchronousConjugatedCurvature` in its first tangent argument. -/
theorem synchronousConjugatedCurvature_add_first {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n))
    (X₁ X₂ Y : TangentSpace I (normalMap I M x₀ e y)) :
    synchronousConjugatedCurvature cov hcov x₀ e y (X₁ + X₂) Y =
      synchronousConjugatedCurvature cov hcov x₀ e y X₁ Y +
        synchronousConjugatedCurvature cov hcov x₀ e y X₂ Y := by
  ext w; simp only [synchronousConjugatedCurvature_apply, add_apply]
  have hgen : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q)
      (X₁' X₂' Y' : TangentSpace I q) (z : V q), (radialParallelBundle cov hcov x₀ _).symm
          (hq ▸ cov.curvatureTensor q (X₁' + X₂') Y' z) =
        (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X₁' Y' z) +
          (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X₂' Y' z) :=
    fun q hq X₁' X₂' Y' z ↦ by
      subst hq; dsimp only; rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
  exact hgen _ rfl X₁ X₂ Y (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)

/-- Scalar homogeneity of `TauCeti.synchronousConjugatedCurvature` in its first tangent
argument. -/
theorem synchronousConjugatedCurvature_smul_first {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (X Y : TangentSpace I (normalMap I M x₀ e y)) :
    synchronousConjugatedCurvature cov hcov x₀ e y (c • X) Y =
      c • synchronousConjugatedCurvature cov hcov x₀ e y X Y := by
  ext w; simp only [synchronousConjugatedCurvature_apply, smul_apply]
  have hgen : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q)
      (X' Y' : TangentSpace I q) (z : V q), (radialParallelBundle cov hcov x₀ _).symm
          (hq ▸ cov.curvatureTensor q (c • X') Y' z) =
        c • (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X' Y' z) :=
    fun q hq X' Y' z ↦ by
      subst hq; dsimp only; rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  exact hgen _ rfl X Y (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)

/-- Additivity of `TauCeti.synchronousConjugatedCurvature` in its second tangent argument. -/
theorem synchronousConjugatedCurvature_add_second {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n))
    (X Y₁ Y₂ : TangentSpace I (normalMap I M x₀ e y)) :
    synchronousConjugatedCurvature cov hcov x₀ e y X (Y₁ + Y₂) =
      synchronousConjugatedCurvature cov hcov x₀ e y X Y₁ +
        synchronousConjugatedCurvature cov hcov x₀ e y X Y₂ := by
  ext w; simp only [synchronousConjugatedCurvature_apply, add_apply]
  have hgen : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q)
      (X' Y₁' Y₂' : TangentSpace I q) (z : V q), (radialParallelBundle cov hcov x₀ _).symm
          (hq ▸ cov.curvatureTensor q X' (Y₁' + Y₂') z) =
        (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X' Y₁' z) +
          (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X' Y₂' z) :=
    fun q hq X' Y₁' Y₂' z ↦ by
      subst hq; dsimp only; rw [map_add, LinearMap.add_apply, map_add]
  exact hgen _ rfl X Y₁ Y₂ (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)

/-- Scalar homogeneity of `TauCeti.synchronousConjugatedCurvature` in its second tangent
argument. -/
theorem synchronousConjugatedCurvature_smul_second {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (X Y : TangentSpace I (normalMap I M x₀ e y)) :
    synchronousConjugatedCurvature cov hcov x₀ e y X (c • Y) =
      c • synchronousConjugatedCurvature cov hcov x₀ e y X Y := by
  ext w; simp only [synchronousConjugatedCurvature_apply, smul_apply]
  have hgen : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q)
      (X' Y' : TangentSpace I q) (z : V q), (radialParallelBundle cov hcov x₀ _).symm
          (hq ▸ cov.curvatureTensor q X' (c • Y') z) =
        c • (radialParallelBundle cov hcov x₀ _).symm (hq ▸ cov.curvatureTensor q X' Y' z) :=
    fun q hq X' Y' z ↦ by subst hq; dsimp only; rw [map_smul, LinearMap.smul_apply, map_smul]
  exact hgen _ rfl X Y (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)

private lemma radialParallelBundle_zero_symm_eq_of_mk
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (u : V x₀) {z : V (riemannianExp I M x₀ 0)}
    (hz : TotalSpace.mk' F (riemannianExp I M x₀ 0) z = TotalSpace.mk' F x₀ u) :
    (radialParallelBundle cov hcov x₀ 0).symm z = u := by
  have hzeq : z = radialParallelBundle cov hcov x₀ 0 u :=
    eq_of_heq (Bundle.TotalSpace.ext_iff.mp
      (hz.trans (radialParallelBundle_zero_totalSpace cov hcov x₀ u).symm)).2
  rw [hzeq, LinearIsometryEquiv.symm_apply_apply]

/-- At `y = 0`, `synchronousConjugatedCurvature` reduces to `cov.curvatureTensorCLM x₀` when
the tangent arguments match `X', Y' : TangentSpace I x₀` modulo `normalMap_zero`. -/
theorem synchronousConjugatedCurvature_zero {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (X : TangentSpace I (normalMap I M x₀ e 0)) (Y : TangentSpace I (normalMap I M x₀ e 0))
    (X' Y' : TangentSpace I x₀) (hX : HEq X X') (hY : HEq Y Y') :
    synchronousConjugatedCurvature cov hcov x₀ e 0 X Y = cov.curvatureTensorCLM x₀ X' Y' := by
  ext w
  rw [synchronousConjugatedCurvature_apply, CovariantDerivative.curvatureTensorCLM_apply]
  have hgen : ∀ (v : TangentSpace I x₀) (hv : v = 0)
      (U V' : TangentSpace I (riemannianExp I M x₀ v)) (hU : HEq U X') (hV : HEq V' Y'),
      (radialParallelBundle cov hcov x₀ v).symm
        (cov.curvatureTensor (riemannianExp I M x₀ v) U V'
          (radialParallelBundle cov hcov x₀ v w)) =
      cov.curvatureTensor x₀ X' Y' w := by
    intro v hv U V' hU hV; subst hv
    exact radialParallelBundle_zero_symm_eq_of_mk cov hcov x₀ _
      (totalSpace_mk_curvatureTensor_congr cov (riemannianExp_zero x₀) hU hV
        (Bundle.TotalSpace.ext_iff.mp (radialParallelBundle_zero_totalSpace cov hcov x₀ w)).2)
  exact hgen (∑ j : Fin n, (0 : EuclideanSpace ℝ (Fin n)) j • e j) (by simp) X Y hX hY

private lemma radialParallelSection_add_eventuallyEq
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r)) (w₁ w₂ : V x₀)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r) :
    ∀ᶠ p in 𝓝 q, radialParallelSection cov hcov r (w₁ + w₂) p =
      (radialParallelSection cov hcov r w₁ + radialParallelSection cov hcov r w₂) p := by
  filter_upwards [h.isOpen_image.mem_nhds hq] with p hp
  rcases hp with ⟨v, hv, rfl⟩
  simp only [Pi.add_apply, radialParallelSection_riemannianExp cov hcov h _ hv, map_add]

private lemma radialParallelSection_smul_eventuallyEq
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r)) (c : ℝ) (w : V x₀)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r) :
    ∀ᶠ p in 𝓝 q, radialParallelSection cov hcov r (c • w) p =
      ((fun _ : M ↦ c) • radialParallelSection cov hcov r w) p := by
  filter_upwards [h.isOpen_image.mem_nhds hq] with p hp
  rcases hp with ⟨v, hv, rfl⟩
  change radialParallelSection cov hcov r (c • w) (riemannianExp I M x₀ v) =
    c • radialParallelSection cov hcov r w (riemannianExp I M x₀ v)
  rw [radialParallelSection_riemannianExp cov hcov h _ hv,
    radialParallelSection_riemannianExp cov hcov h _ hv, map_smul]

private lemma cov_radialParallelSection_linear_map_add
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r)
    (X : TangentSpace I q) (w₁ w₂ : V x₀) :
    cov (radialParallelSection cov hcov r (w₁ + w₂)) q X =
      cov (radialParallelSection cov hcov r w₁) q X +
        cov (radialParallelSection cov hcov r w₂) q X := by
  have hmd : ∀ w : V x₀, MDiffAt (T% (radialParallelSection cov hcov r w)) q := fun w ↦
    ((contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w).contMDiffAt
      (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hmd _) (mdifferentiableAt_add_section
        (hmd w₁) (hmd w₂)) Filter.univ_mem
      (radialParallelSection_add_eventuallyEq cov hcov h w₁ w₂ hq),
    cov.isCovariantDerivativeOnUniv.add (hmd w₁) (hmd w₂), add_apply]

private lemma cov_radialParallelSection_linear_map_smul
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    {q : M} (hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r)
    (X : TangentSpace I q) (c : ℝ) (w : V x₀) :
    cov (radialParallelSection cov hcov r (c • w)) q X =
      c • cov (radialParallelSection cov hcov r w) q X := by
  have hmd : ∀ z : V x₀, MDiffAt (T% (radialParallelSection cov hcov r z)) q := fun z ↦
    ((contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball z).contMDiffAt
      (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hc_md : MDiffAt (fun _ : M ↦ c) q := mdifferentiableAt_const
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hmd _) (hc_md.smul_section (hmd w))
      Filter.univ_mem (radialParallelSection_smul_eventuallyEq cov hcov h c w hq),
    cov.isCovariantDerivativeOnUniv.leibniz (hmd w) hc_md, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, mvfderiv_const, zero_apply, zero_smul, add_zero]

/-- The **synchronous gauge connection 1-form** `Γ_i(x₀, e; y) : V x₀ →L[ℝ] V x₀` on a normal ball
`Metric.ball 0 r` around `x₀` in the orthonormal tangent frame `e`. On valid normal balls covered by
radial frames it pulls back `∇_{∂_i}` applied to radial parallel sections via `τ(y)⁻¹`, and defaults
to `0` outside the valid ball. -/
def synchronousConnForm {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (r : ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : V x₀ →L[ℝ] V x₀ := by
  classical
  exact if hcond : IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v) ∧
      y ∈ Metric.ball 0 r then
    have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
    let v : TangentSpace I x₀ := ∑ j, y j • e j
    let q : M := riemannianExp I M x₀ v
    let X : TangentSpace I q := normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) q
    have hv : v ∈ Metric.ball (0 : TangentSpace I x₀) r := by
      rw [show v = e.repr.symm y from e.sum_repr_symm y]
      exact repr_symm_mem_ball_of_mem e hcond.2.2
    have hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r := ⟨v, hv, rfl⟩
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦
          (radialParallelBundle cov hcov x₀ v).symm (cov (radialParallelSection cov hcov r w) q X)
        map_add' := fun w₁ w₂ ↦ by
          rw [cov_radialParallelSection_linear_map_add cov hcov hcond.1 hcond.2.1 hq X w₁ w₂,
            map_add]
        map_smul' := fun c w ↦ by
          rw [cov_radialParallelSection_linear_map_smul cov hcov hcond.1 hcond.2.1 hq X c w,
            map_smul, RingHom.id_apply] }
  else 0

/-- Definitional unfolding of `TauCeti.synchronousConnForm` on a valid normal ball. -/
theorem synchronousConnForm_def {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (w : V x₀) :
    synchronousConnForm cov hcov x₀ r e i y w =
      (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
        (cov (radialParallelSection cov hcov r w) (normalMap I M x₀ e y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
            (normalMap I M x₀ e y))) := by
  classical
  have hcond : IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v) ∧
      y ∈ Metric.ball 0 r := ⟨h, hcov_ball, hy⟩
  rw [synchronousConnForm]; split_ifs with hc
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [normalMap_def]; rfl
  · exact absurd hcond hc

/-- Pointwise evaluation of `TauCeti.synchronousConnForm`, matching `synchronousConnForm_def`. -/
@[simp]
theorem synchronousConnForm_apply {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (w : V x₀) :
    synchronousConnForm cov hcov x₀ r e i y w =
      (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
        (cov (radialParallelSection cov hcov r w) (normalMap I M x₀ e y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y))) :=
  synchronousConnForm_def cov hcov h hcov_ball e i hy w

/-- Outside the ball `Metric.ball 0 r`, `synchronousConnForm` evaluates to `0`. -/
theorem synchronousConnForm_of_not_mem {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (r : ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ Metric.ball 0 r) :
    synchronousConnForm cov hcov x₀ r e i y = 0 := by
  classical
  rw [synchronousConnForm]; split_ifs with hc
  · exact absurd hc.2.2 hy
  · rfl

/-- Radius independence of `synchronousConnForm`: if `r₁ ≤ r₂` and both `Metric.ball 0 r₁` and
`Metric.ball 0 r₂` are valid normal balls covered by radial frames, then `Γ_i` agrees on
`Metric.ball 0 r₁`. -/
theorem synchronousConnForm_congr_radius {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (h₁ : IsNormalDomain I M x₀ (Metric.ball 0 r₁))
    (h₂ : IsNormalDomain I M x₀ (Metric.ball 0 r₂))
    (hcov₂ : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r₂, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r₁) :
    synchronousConnForm cov hcov x₀ r₁ e i y = synchronousConnForm cov hcov x₀ r₂ e i y := by
  have hcov₁ : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r₁, HasRadialFrameCover I F V x₀ v :=
    fun v hv ↦ hcov₂ v (Metric.ball_subset_ball hr hv)
  have hy₂ : y ∈ Metric.ball 0 r₂ := Metric.ball_subset_ball hr hy
  ext w
  rw [synchronousConnForm_apply cov hcov h₁ hcov₁ e i hy w,
    synchronousConnForm_apply cov hcov h₂ hcov₂ e i hy₂ w]
  let q := normalMap I M x₀ e y
  have hq₁ : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r₁ := ⟨e.repr.symm y,
    repr_symm_mem_ball_of_mem e hy, (normalMap_eq_riemannianExp_repr_symm x₀ e y).symm⟩
  have hq₂ : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r₂ := ⟨e.repr.symm y,
    repr_symm_mem_ball_of_mem e hy₂, (normalMap_eq_riemannianExp_repr_symm x₀ e y).symm⟩
  have hmd₁ : MDiffAt (T% (radialParallelSection cov hcov r₁ w)) q :=
    ((contMDiffOn_radialParallelBundle_section cov hcov h₁ hcov₁ w).contMDiffAt
      (h₁.isOpen_image.mem_nhds hq₁)).mdifferentiableAt (by simp)
  have hmd₂ : MDiffAt (T% (radialParallelSection cov hcov r₂ w)) q :=
    ((contMDiffOn_radialParallelBundle_section cov hcov h₂ hcov₂ w).contMDiffAt
      (h₂.isOpen_image.mem_nhds hq₂)).mdifferentiableAt (by simp)
  have hev : ∀ p ∈ riemannianExp I M x₀ '' Metric.ball 0 r₁,
      radialParallelSection cov hcov r₁ w p = radialParallelSection cov hcov r₂ w p :=
    fun _ ⟨v, hv, hp⟩ ↦ hp ▸ (radialParallelSection_riemannianExp cov hcov h₁ w hv).trans
      (radialParallelSection_riemannianExp cov hcov h₂ w (Metric.ball_subset_ball hr hv)).symm
  have hfield : normalCoordinateField I M x₀ (Metric.ball 0 r₁) (e i) q =
      normalCoordinateField I M x₀ (Metric.ball 0 r₂) (e i) q :=
    (normalCoordinateField_normalMap h₁ e hy i).trans
      (normalCoordinateField_normalMap h₂ e hy₂ i).symm
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hmd₁ hmd₂ Filter.univ_mem
    (Filter.eventually_of_mem (h₁.isOpen_image.mem_nhds hq₁) hev), hfield]

/-- Skew-adjointness of `synchronousConnForm` with respect to the fibre inner product on `V x₀`:
`⟪Γ_i(y) w₁, w₂⟫ + ⟪w₁, Γ_i(y) w₂⟫ = 0`. -/
theorem inner_synchronousConnForm_skew {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M) (r : ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) (w₁ w₂ : V x₀) :
    ⟪synchronousConnForm cov hcov x₀ r e i y w₁, w₂⟫_ℝ +
      ⟪w₁, synchronousConnForm cov hcov x₀ r e i y w₂⟫_ℝ = 0 := by
  by_cases hcond : IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v) ∧
      y ∈ Metric.ball 0 r
  · rcases hcond with ⟨h, hcov_ball, hy⟩
    let v : TangentSpace I x₀ := ∑ j, y j • e j
    let q := riemannianExp I M x₀ v
    let X := normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) q
    have hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r :=
      ⟨e.repr.symm y, repr_symm_mem_ball_of_mem e hy, by
        rw [← normalMap_eq_riemannianExp_repr_symm, normalMap_def]⟩
    have hmd : ∀ w : V x₀, MDiffAt (T% (radialParallelSection cov hcov r w)) q := fun w ↦
      ((contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w).contMDiffAt
        (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
    have hmet := hcov.mvfderiv_inner_eq (fun _ ↦ X) (hmd w₁) (hmd w₂)
    have hconst : (fun p : M ↦ ⟪radialParallelSection cov hcov r w₁ p,
          radialParallelSection cov hcov r w₂ p⟫_ℝ) =ᶠ[𝓝 q] fun _ ↦ ⟪w₁, w₂⟫_ℝ :=
      Filter.eventually_of_mem (h.isOpen_image.mem_nhds hq) fun p hp ↦
        inner_radialParallelSection cov hcov w₁ w₂ hp
    rw [show mvfderiv I (fun p : M ↦ ⟪radialParallelSection cov hcov r w₁ p,
          radialParallelSection cov hcov r w₂ p⟫_ℝ) q X = 0 by
      rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply]] at hmet
    rw [synchronousConnForm_apply cov hcov h hcov_ball e i hy w₁,
      synchronousConnForm_apply cov hcov h hcov_ball e i hy w₂]
    have hi₁ := inner_radialParallelBundle_symm_frame cov hcov x₀ v
      (cov (radialParallelSection cov hcov r w₁) q X) w₂
    have hi₂ := inner_radialParallelBundle_symm_frame cov hcov x₀ v
      (cov (radialParallelSection cov hcov r w₂) q X) w₁
    change ⟪(radialParallelBundle cov hcov x₀ v).symm
          (cov (radialParallelSection cov hcov r w₁) q X), w₂⟫_ℝ +
        ⟪w₁, (radialParallelBundle cov hcov x₀ v).symm
          (cov (radialParallelSection cov hcov r w₂) q X)⟫_ℝ = 0
    rw [hi₁, real_inner_comm _ w₁, hi₂,
      real_inner_comm (radialParallelBundle cov hcov x₀ v w₁)]
    have heq₁ : radialParallelBundle cov hcov x₀ v w₂ = radialParallelSection cov hcov r w₂ q :=
      by simpa only [v, q, normalMap_def] using
        (radialParallelSection_normalMap cov hcov h e w₂ hy).symm
    have heq₂ : radialParallelBundle cov hcov x₀ v w₁ = radialParallelSection cov hcov r w₁ q :=
      by simpa only [v, q, normalMap_def] using
        (radialParallelSection_normalMap cov hcov h e w₁ hy).symm
    rw [heq₁, heq₂]; exact hmet.symm
  · classical
    rw [synchronousConnForm]; split_ifs with hc
    · exact absurd hc hcond
    · simp

/-- `O(n)` change-of-basis transformation law for `synchronousConnForm` under rotating the
orthonormal frame `e ↦ e'` at `x₀`. -/
theorem synchronousConnForm_changeBasis {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    synchronousConnForm cov hcov x₀ r e i y =
      ∑ j : Fin n, ⟪e i, e' j⟫_ℝ •
        synchronousConnForm cov hcov x₀ r e' j (e'.repr (e.repr.symm y)) := by
  let y' : EuclideanSpace ℝ (Fin n) := e'.repr (e.repr.symm y)
  have hy' : y' ∈ Metric.ball 0 r := by
    simpa only [y', Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  let v : TangentSpace I x₀ := ∑ j, y j • e j
  let v' : TangentSpace I x₀ := ∑ j, y' j • e' j
  have hsum_v : v = v' := by
    rw [show v = e.repr.symm y from e.sum_repr_symm y,
      show v' = e'.repr.symm y' from e'.sum_repr_symm y']
    exact (LinearIsometryEquiv.symm_apply_apply e'.repr (e.repr.symm y)).symm
  have hei : e i = ∑ j : Fin n, ⟪e' j, e i⟫_ℝ • e' j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (e'.sum_repr (e i)).symm
  have hv_mem : v' ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [← hsum_v, show v = e.repr.symm y from e.sum_repr_symm y]
    exact repr_symm_mem_ball_of_mem e hy
  ext w; rw [synchronousConnForm_apply cov hcov h hcov_ball e i hy w, sum_apply]
  simp only [smul_apply]
  have hlin' : normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (riemannianExp I M x₀ v') =
      ∑ j : Fin n, ⟪e i, e' j⟫_ℝ •
        normalCoordinateField I M x₀ (Metric.ball 0 r) (e' j) (riemannianExp I M x₀ v') := by
    rw [h.normalCoordinateField_riemannianExp hv_mem (e i)]
    let L : TangentSpace I x₀ →L[ℝ] TangentSpace I (riemannianExp I M x₀ v') :=
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v'
    have hlin_v : L (e i) = ∑ j : Fin n, ⟪e i, e' j⟫_ℝ • L (e' j) := by
      nth_rw 1 [hei]; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_comm (e i) (e' j)]
    exact hlin_v.trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [h.normalCoordinateField_riemannianExp hv_mem (e' j)]; rfl)
  have hcov_lin :
      TotalSpace.mk' F (riemannianExp I M x₀ v)
          (cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
            (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (riemannianExp I M x₀ v))) =
        TotalSpace.mk' F (riemannianExp I M x₀ v')
          (∑ j : Fin n, ⟪e i, e' j⟫_ℝ •
            cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v')
              (normalCoordinateField I M x₀ (Metric.ball 0 r) (e' j)
                (riemannianExp I M x₀ v'))) := by
    have hcast_eq : ∀ (q₁ q₂ : M) (hq : q₁ = q₂) (X₁ : TangentSpace I q₁) (X₂ : TangentSpace I q₂),
        HEq X₁ X₂ → TotalSpace.mk' F q₁ (cov (radialParallelSection cov hcov r w) q₁ X₁) =
          TotalSpace.mk' F q₂ (cov (radialParallelSection cov hcov r w) q₂ X₂) :=
      fun q₁ q₂ hq X₁ X₂ hX ↦ by subst hq; cases eq_of_heq hX; rfl
    have hnm' : riemannianExp I M x₀ v = riemannianExp I M x₀ v' := by rw [hsum_v]
    refine (hcast_eq _ _ hnm' _ _ (by rw [hnm'])).trans
      (congrArg (TotalSpace.mk' F (riemannianExp I M x₀ v')) ?_)
    rw [hlin', map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have haux : ∀ (v₁ v₂ : TangentSpace I x₀) (hv : v₁ = v₂) (z₁ : V (riemannianExp I M x₀ v₁))
      (z₂ : V (riemannianExp I M x₀ v₂)), TotalSpace.mk' F _ z₁ = TotalSpace.mk' F _ z₂ →
      (radialParallelBundle cov hcov x₀ v₁).symm z₁ =
        (radialParallelBundle cov hcov x₀ v₂).symm z₂ :=
    fun _ _ hv _ _ hz ↦ by subst hv; cases eq_of_heq (Bundle.TotalSpace.ext_iff.mp hz).2; rfl
  change (radialParallelBundle cov hcov x₀ v).symm (cov (radialParallelSection cov hcov r w)
    (riemannianExp I M x₀ v) (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) _)) = _
  rw [haux v v' hsum_v _ _ hcov_lin, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, synchronousConnForm_apply cov hcov h hcov_ball e' j hy' w]; rfl

end DefinitionAndAPI

/-! ### 2. Covariant derivative pushforward and pullback formulas -/

section PullbackFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Covariant derivative of a synchronous-gauge section**: if `s : ℝⁿ → V x₀` is differentiable
at `y ∈ Metric.ball 0 r` and `σ : Π x, V x` satisfies `σ (normalMap x₀ e z) = τ(z) (s z)` for all
`z ∈ Metric.ball 0 r`, then
`τ(y)⁻¹ (∇_{∂_i} σ)(normalMap x₀ e y) = ∂_i s(y) + Γ_i(x₀, e; y) (s y)`. -/
theorem cov_synchronousSection_eq {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {s : EuclideanSpace ℝ (Fin n) → V x₀} {σ : ∀ x : M, V x}
    (hσ_eq : ∀ z ∈ Metric.ball 0 r,
      σ (normalMap I M x₀ e z) = radialParallelBundle cov hcov x₀ (∑ j, z j • e j) (s z))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (hs_diff : DifferentiableAt ℝ s y) (i : Fin n) :
    (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
        (cov σ (normalMap I M x₀ e y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y))) =
      fderiv ℝ s y (EuclideanSpace.single i (1 : ℝ)) +
        synchronousConnForm cov hcov x₀ r e i y (s y) := by
  have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
  let b₀ := stdOrthonormalBasis ℝ (V x₀)
  let d := Module.finrank ℝ (V x₀)
  let W := riemannianExp I M x₀ '' Metric.ball 0 r
  simp only [normalMap_def]
  let q₀ := riemannianExp I M x₀ (∑ j, y j • e j)
  let X₀ := normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) q₀
  have hq₀ : q₀ ∈ W := ⟨∑ j, y j • e j,
    by simpa only [← e.sum_repr_symm y] using repr_symm_mem_ball_of_mem e hy, rfl⟩
  have hq₀_nhds : W ∈ 𝓝 q₀ := h.isOpen_image.mem_nhds hq₀
  let logE : M → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ e.repr (riemannianLog I M x₀ (Metric.ball 0 r) q)
  let c : Fin d → EuclideanSpace ℝ (Fin n) → ℝ := fun a z ↦ ⟪b₀ a, s z⟫_ℝ
  let f : Fin d → M → ℝ := fun a q ↦ c a (logE q)
  have hc_diff : ∀ a : Fin d, DifferentiableAt ℝ (c a) y := fun a ↦
    (innerSL ℝ (b₀ a)).differentiableAt.comp y hs_diff
  have hlogE_md : MDiffAt logE q₀ :=
    ((contMDiffOn_logE h e).contMDiffAt hq₀_nhds).mdifferentiableAt (by simp)
  have hlog_q₀ : logE q₀ = y := by
    simpa only [q₀, normalMap_def] using logE_normalMap_of_mem h e hy
  have hf_md : ∀ a : Fin d, MDiffAt (f a) q₀ := fun a ↦
    (by rw [hlog_q₀]; exact (hc_diff a).mdifferentiableAt : MDiffAt (c a) (logE q₀)).comp q₀
      hlogE_md
  have hsec_md : ∀ a : Fin d, MDiffAt (T% (radialParallelSection cov hcov r (b₀ a))) q₀ := fun a ↦
    ((contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball (b₀ a)).contMDiffAt
      hq₀_nhds).mdifferentiableAt (by simp)
  have hterm_md : ∀ a, MDiffAt (T% (f a • radialParallelSection cov hcov r (b₀ a))) q₀ :=
    fun a ↦ (hf_md a).smul_section (hsec_md a)
  have hsum_md : MDiffAt (T% (∑ a : Fin d, f a • radialParallelSection cov hcov r (b₀ a))) q₀ := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (s := Finset.univ) (t := fun a ↦ f a • radialParallelSection cov hcov r (b₀ a)) fun a _ ↦
        hterm_md a
  have hsum_eq : ∀ q ∈ W, σ q = (∑ a : Fin d, f a • radialParallelSection cov hcov r (b₀ a)) q :=
    fun q hq ↦ by
      simp only [Finset.sum_apply]
      have hlogq : logE q ∈ Metric.ball 0 r := logE_mapsTo e hq
      let vq : TangentSpace I x₀ := ∑ j, (logE q) j • e j
      have hexp : riemannianExp I M x₀ vq = q :=
        (normalMap_def I M x₀ e (logE q)).symm.trans (normalMap_logE_of_mem e hq)
      have hσ_vq : σ (riemannianExp I M x₀ vq) = radialParallelBundle cov hcov x₀ vq (s (logE q)) :=
        by simpa only [vq, normalMap_def] using hσ_eq (logE q) hlogq
      have hmk : TotalSpace.mk' F q (σ q) = TotalSpace.mk' F (riemannianExp I M x₀ vq)
          (radialParallelBundle cov hcov x₀ vq (s (logE q))) := by
        rw [congrArg (fun p ↦ TotalSpace.mk' F p (σ p)) hexp.symm, hσ_vq]
      have hrep : s (logE q) = ∑ a : Fin d, c a (logE q) • b₀ a := by
        simpa only [c, OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr (s (logE q))).symm
      have hmk' : TotalSpace.mk' F q (σ q) = TotalSpace.mk' F q
          (∑ a : Fin d, c a (logE q) • radialParallelSection cov hcov r (b₀ a) q) := by
        refine hmk.trans ?_; rw [hrep, map_sum]; simp_rw [map_smul]
        refine totalSpace_mk_sum_smul Finset.univ (fun a ↦ c a (logE q)) hexp _ _ fun a _ ↦ ?_
        have hrp : radialParallelSection cov hcov r (b₀ a) (riemannianExp I M x₀ vq) =
            radialParallelBundle cov hcov x₀ vq (b₀ a) := by
          simpa only [vq, normalMap_def] using
            radialParallelSection_normalMap cov hcov h e (b₀ a) hlogq
        rw [← hrp]
        exact congrArg (fun p ↦ TotalSpace.mk' F p (radialParallelSection cov hcov r (b₀ a) p)) hexp
      exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hmk').2
  have hσ_md : MDiffAt (T% σ) q₀ :=
    hsum_md.congr_of_eventuallyEq (Filter.eventually_of_mem hq₀_nhds
      fun q hq ↦ congrArg (TotalSpace.mk' F q) (hsum_eq q hq))
  have hcov_eq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ_md hsum_md
    Filter.univ_mem (Filter.eventually_of_mem hq₀_nhds hsum_eq)
  have hcov_sum := TauCeti.Manifold.covariantDerivative_sum
    (s := (Finset.univ : Finset (Fin d))) cov.isCovariantDerivativeOnUniv
    (Set.mem_univ q₀) (fun a _ ↦ hterm_md a)
  have hdf_eq : ∀ a : Fin d,
      mvfderiv I (f a) q₀ X₀ = fderiv ℝ (c a) y (EuclideanSpace.single i (1 : ℝ)) := fun a ↦ by
    have hq_eq : normalMap I M x₀ e y = q₀ := normalMap_def I M x₀ e y
    have hgen : ∀ (q : M) (hq : normalMap I M x₀ e y = q) (X : TangentSpace I q),
        HEq X (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y)) →
        MDiffAt (f a) q →
        mvfderiv I (f a) q X = fderiv ℝ (c a) y (EuclideanSpace.single i (1 : ℝ)) := by
      intro q hq X hX hmd; subst hq; cases eq_of_heq hX
      rw [mvfderiv_normalCoordinateField_normalMap_real h e hy hmd i]
      have hev : (f a ∘ normalMap I M x₀ e) =ᶠ[𝓝 y] c a :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ by
          simp only [Function.comp_apply, f, logE, logE_normalMap_of_mem h e hz]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single i (1 : ℝ))) hev.fderiv_eq
    exact hgen q₀ hq_eq X₀ (by rw [hq_eq]) (hf_md a)
  have hterm_pull : ∀ a : Fin d,
      (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
          (cov (f a • radialParallelSection cov hcov r (b₀ a)) q₀ X₀) =
        fderiv ℝ (c a) y (EuclideanSpace.single i (1 : ℝ)) • b₀ a +
          c a y • synchronousConnForm cov hcov x₀ r e i y (b₀ a) := fun a ↦ by
    rw [cov.isCovariantDerivativeOnUniv.leibniz (hsec_md a) (hf_md a),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_smul,
      show f a q₀ = c a y by simp only [f, hlog_q₀], hdf_eq a, add_comm]
    congr 1
    · have hrp : radialParallelSection cov hcov r (b₀ a) q₀ =
          radialParallelBundle cov hcov x₀ (∑ j, y j • e j) (b₀ a) := by
        simpa only [q₀, normalMap_def] using radialParallelSection_normalMap cov hcov h e (b₀ a) hy
      rw [hrp, LinearIsometryEquiv.symm_apply_apply]
    · have hsc := synchronousConnForm_apply cov hcov h hcov_ball e i hy (b₀ a)
      simp only [normalMap_def] at hsc; exact congrArg (c a y • ·) hsc.symm
  change (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm (cov σ q₀ X₀) = _
  rw [hcov_eq, hcov_sum, sum_apply, map_sum]
  simp_rw [hterm_pull, Finset.sum_add_distrib]
  congr 1
  · have hs_sum : s = fun z ↦ ∑ a : Fin d, c a z • b₀ a := by
      funext z; simpa only [c, OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr (s z)).symm
    have hfd_sum : HasFDerivAt (fun z ↦ ∑ a : Fin d, c a z • b₀ a)
        (∑ a : Fin d, (fderiv ℝ (c a) y).smulRight (b₀ a)) y :=
      HasFDerivAt.fun_sum fun a _ ↦ (hc_diff a).hasFDerivAt.smul_const (b₀ a)
    rw [hs_sum, hfd_sum.fderiv, sum_apply]; rfl
  · simp_rw [← map_smul, ← map_sum]; congr 1
    simpa only [c, OrthonormalBasis.repr_apply_apply] using b₀.sum_repr (s y)

/-- **Covariant derivative pullback formula**: if `σ` is `C^∞` on the normal ball
`exp_{x₀} '' Metric.ball 0 r` and `s(y) = τ_{x₀, y}⁻¹ (σ (normalMap x₀ e y))` is its
synchronous-gauge trivialization, then for every `y ∈ Metric.ball 0 r` and `i : Fin n`,
`τ_{x₀, y}⁻¹ (∇_{∂_i} σ)(normalMap x₀ e y) = ∂_i s(y) + Γ_i(x₀, e; y) (s y)`. -/
theorem synchronousConnForm_cov_pullback {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {σ : ∀ x : M, V x} (hσ : CMDiff[riemannianExp I M x₀ '' Metric.ball 0 r] ∞ (T% σ))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    let s : EuclideanSpace ℝ (Fin n) → V x₀ := fun z ↦
      (radialParallelBundle cov hcov x₀ (∑ j, z j • e j)).symm (σ (normalMap I M x₀ e z))
    (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
        (cov σ (normalMap I M x₀ e y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y))) =
      fderiv ℝ s y (EuclideanSpace.single i (1 : ℝ)) +
        synchronousConnForm cov hcov x₀ r e i y (s y) := by
  intro s
  have hs_cd : ContDiffOn ℝ ∞ s (Metric.ball 0 r) :=
    contDiffOn_radialParallelBundle_symm_comp cov hcov x₀ e
      (fun z hz ↦ hcov_ball _ (repr_symm_mem_ball_of_mem e hz)) hσ (by rw [normalMap_image_ball])
  have hs_eq : ∀ z ∈ Metric.ball 0 r,
      σ (normalMap I M x₀ e z) = radialParallelBundle cov hcov x₀ (∑ j, z j • e j) (s z) :=
    fun z _ ↦ ((radialParallelBundle cov hcov x₀ (∑ j, z j • e j)).apply_symm_apply
      (σ (normalMap I M x₀ e z))).symm
  exact cov_synchronousSection_eq cov hcov h hcov_ball e hs_eq hy
    ((hs_cd.differentiableOn (by simp) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)) i

end PullbackFormula

/-! ### 3. `C^∞` smoothness and radial gauge vanishing -/

section SmoothnessAndRadialGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

private lemma contDiffOn_synchronousConnForm_entry {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n) (w₁ w₂ : V x₀) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ⟪w₁, synchronousConnForm cov hcov x₀ r e i y w₂⟫_ℝ)
      (Metric.ball 0 r) := by
  let W := riemannianExp I M x₀ '' Metric.ball 0 r
  have heq : Set.EqOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪w₁, synchronousConnForm cov hcov x₀ r e i y w₂⟫_ℝ)
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ⟪radialParallelSection cov hcov r w₁ (normalMap I M x₀ e y),
          cov (radialParallelSection cov hcov r w₂) (normalMap I M x₀ e y)
            (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
              (normalMap I M x₀ e y))⟫_ℝ)
      (Metric.ball 0 r) := fun y hy ↦ by
    dsimp only; rw [synchronousConnForm_apply cov hcov h hcov_ball e i hy w₂]
    have hinner : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q) (s rsw₁ : V q),
        TotalSpace.mk' F q rsw₁ = TotalSpace.mk' F (riemannianExp I M x₀ (∑ j, y j • e j))
            (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w₁) →
        ⟪w₁, (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm (hq ▸ s)⟫_ℝ =
          ⟪rsw₁, s⟫_ℝ := by
      intro q hq s rsw₁ hmk; subst hq; dsimp only
      have hr : rsw₁ = radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w₁ :=
        eq_of_heq (Bundle.TotalSpace.ext_iff.mp hmk).2
      rw [hr, real_inner_comm _ w₁, inner_radialParallelBundle_symm_frame,
        real_inner_comm (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w₁)]
    exact hinner (normalMap I M x₀ e y) rfl _ _
      (by rw [radialParallelSection_normalMap cov hcov h e w₁ hy]; rfl)
  refine ContDiffOn.congr ?_ heq; rw [← contMDiffOn_iff_contDiffOn]
  have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (F := F)
    (n := (⊤ : ℕ∞)) cov h.isOpen_image
  have hsec₁ := contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w₁
  have hsec₂ : CMDiff[W] ((⊤ : ℕ∞) + 1) (T% (radialParallelSection cov hcov r w₂)) := by
    simpa using contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w₂
  have hcov_sec₂ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun q : M ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun q : M ↦ TangentSpace I q →L[ℝ] V q) q
        (cov (radialParallelSection cov hcov r w₂) q)) W := by
    simpa using hcovOn.contMDiff hsec₂
  exact (ContMDiffOn.inner_bundle hsec₁
      (hcov_sec₂.clm_bundle_apply (h.contMDiffOn_normalCoordinateField (e i)))).comp
    (contMDiffOn_normalMap h e) fun y hy ↦ ⟨e.repr.symm y, repr_symm_mem_ball_of_mem e hy,
      (normalMap_eq_riemannianExp_repr_symm x₀ e y).symm⟩

/-- **Smoothness of the synchronous connection 1-form**: `y ↦ Γ_i(x₀, e; y)` is `C^∞` on
`Metric.ball 0 r`. -/
theorem contDiffOn_synchronousConnForm {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ synchronousConnForm cov hcov x₀ r e i y) (Metric.ball 0 r) := by
  have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
  let b₀ := stdOrthonormalBasis ℝ (V x₀)
  let d := Module.finrank ℝ (V x₀)
  have hexp : (fun y : EuclideanSpace ℝ (Fin n) ↦ synchronousConnForm cov hcov x₀ r e i y) =
      fun y ↦ ∑ a : Fin d, ∑ b : Fin d,
        ⟪b₀ b, synchronousConnForm cov hcov x₀ r e i y (b₀ a)⟫_ℝ •
          ((innerSL ℝ (b₀ a)).smulRight (b₀ b) : V x₀ →L[ℝ] V x₀) := by
    funext y; ext w; rw [sum_apply]
    simp_rw [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hswap : (∑ a : Fin d, ∑ b : Fin d,
          ⟪b₀ b, synchronousConnForm cov hcov x₀ r e i y (b₀ a)⟫_ℝ • (⟪b₀ a, w⟫_ℝ • b₀ b)) =
        ∑ a : Fin d, ⟪b₀ a, w⟫_ℝ •
          ∑ b : Fin d, ⟪b₀ b, synchronousConnForm cov hcov x₀ r e i y (b₀ a)⟫_ℝ • b₀ b :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _
    have hb : ∀ a : Fin d,
        (∑ b : Fin d, ⟪b₀ b, synchronousConnForm cov hcov x₀ r e i y (b₀ a)⟫_ℝ • b₀ b) =
          synchronousConnForm cov hcov x₀ r e i y (b₀ a) := fun a ↦ by
      simpa only [OrthonormalBasis.repr_apply_apply] using
        b₀.sum_repr (synchronousConnForm cov hcov x₀ r e i y (b₀ a))
    rw [hswap]; simp_rw [hb, ← map_smul, ← map_sum]; congr 1
    simpa only [OrthonormalBasis.repr_apply_apply] using (b₀.sum_repr w).symm
  rw [hexp]
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (contDiffOn_synchronousConnForm_entry cov hcov h hcov_ball e i (b₀ b) (b₀ a)).smul
      contDiffOn_const

/-- **Exact radial gauge identity**: `∑ i, y i • Γ_i(x₀, e; y) = 0` for all `y ∈ Metric.ball 0 r`.
-/
theorem sum_smul_synchronousConnForm_eq_zero {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    ∑ i : Fin n, y i • synchronousConnForm cov hcov x₀ r e i y = 0 := by
  ext w; rw [sum_apply]
  simp_rw [smul_apply, synchronousConnForm_apply cov hcov h hcov_ball e _ hy w]
  let v : TangentSpace I x₀ := ∑ j, y j • e j
  have hv : v ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [show v = e.repr.symm y from e.sum_repr_symm y]; exact repr_symm_mem_ball_of_mem e hy
  change (∑ i : Fin n, y i • (radialParallelBundle cov hcov x₀ v).symm
      (cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) _))) = (0 : V x₀)
  rw [show (∑ i : Fin n, y i • (radialParallelBundle cov hcov x₀ v).symm
      (cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) _))) =
      (radialParallelBundle cov hcov x₀ v).symm (∑ i : Fin n, y i •
        cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) _)) from by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm]
  have hv_ray : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ Metric.ball (0 : TangentSpace I x₀) r :=
    fun t ht ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1] using
        (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (by simpa using hv)
  have hcov0 := cov_eq_zero_of_radialParallelBundle cov hcov x₀ v (hcov_ball v hv)
    h.isOpen_image (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t • v, hv_ray t ht, rfl⟩)
    ((contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w).of_le (by simp)) w
    (fun t ht ↦ radialParallelSection_riemannianExp cov hcov h w (hv_ray t ht))
    (1 : ℝ) ⟨zero_le_one, le_rfl⟩
  have hcov0' : cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v) = 0 :=
    (by rintro u hu; subst hu; exact hcov0 : ∀ u : TangentSpace I x₀, u = (1 : ℝ) • v →
      cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ u)
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) u v) = 0)
      v (one_smul ℝ v).symm
  have htan : (∑ i : Fin n, y i •
        normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (riemannianExp I M x₀ v)) =
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v := by
    let L : TangentSpace I x₀ →L[ℝ] TangentSpace I (riemannianExp I M x₀ v) :=
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v
    have hlin : (∑ i : Fin n, y i •
          normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (riemannianExp I M x₀ v)) =
        ∑ i : Fin n, y i • L (e i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [h.normalCoordinateField_riemannianExp hv (e i)]; rfl
    have hv_eq : v = ∑ i, y i • e i := rfl
    have hL : L v = ∑ i : Fin n, y i • L (e i) := by
      rw [hv_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul L (y i) (e i)
    exact hlin.trans hL.symm
  have hsum_cov : (∑ i : Fin n, y i • cov (radialParallelSection cov hcov r w)
        (riemannianExp I M x₀ v) (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
          (riemannianExp I M x₀ v))) =
      cov (radialParallelSection cov hcov r w) (riemannianExp I M x₀ v)
        (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) v v) := by
    rw [← htan, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rw [hsum_cov, hcov0', map_zero]

end SmoothnessAndRadialGauge

/-! ### 4. Cartan structure equation, origin 1-jet, and ray-integral reconstruction -/

section CurvatureAndRayIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Cartan structure equation in synchronous gauge**: for every `y ∈ Metric.ball 0 r` and
`p, i : Fin n`,
`∂_p Γ_i(y) - ∂_i Γ_p(y) + [Γ_p(y), Γ_i(y)] = synchronousConjugatedCurvature ... ∂_p ∂_i`. -/
theorem synchronousConnForm_curvature_eq {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (p i : Fin n) :
    fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y (EuclideanSpace.single p 1) -
        fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e p z) y (EuclideanSpace.single i 1) +
        (synchronousConnForm cov hcov x₀ r e p y * synchronousConnForm cov hcov x₀ r e i y -
          synchronousConnForm cov hcov x₀ r e i y * synchronousConnForm cov hcov x₀ r e p y) =
      synchronousConjugatedCurvature cov hcov x₀ e y
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e y))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y)) := by
  let q := riemannianExp I M x₀ (∑ j, y j • e j)
  let τ := radialParallelBundle cov hcov x₀ (∑ j, y j • e j)
  let W := riemannianExp I M x₀ '' Metric.ball 0 r
  have hq : q ∈ W := ⟨e.repr.symm y, repr_symm_mem_ball_of_mem e hy,
    by rw [← normalMap_eq_riemannianExp_repr_symm, normalMap_def]⟩
  have hcovOn := CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (F := F)
    (n := (⊤ : ℕ∞)) cov h.isOpen_image
  have hΓ_diff : ∀ j, DifferentiableAt ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e j z) y :=
    fun j ↦ ((contDiffOn_synchronousConnForm cov hcov h hcov_ball e j).differentiableOn
      (by simp) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  ext w
  let σ := radialParallelSection cov hcov r w
  have hσ_cd' := contMDiffOn_radialParallelBundle_section cov hcov h hcov_ball w
  have hσ_cd : CMDiff[W] ((⊤ : ℕ∞) + 1) (T% σ) := by simpa using hσ_cd'
  have hcov_sec : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] V x) x (cov σ x)) W := by
    simpa using hcovOn.contMDiff hσ_cd
  have hρ_cd : ∀ j : Fin n,
      CMDiff[W] ∞
        (T% (fun x : M ↦ cov σ x (normalCoordinateField I M x₀ (Metric.ball 0 r) (e j) x))) :=
    fun j ↦ hcov_sec.clm_bundle_apply (h.contMDiffOn_normalCoordinateField (e j))
  have hpull : ∀ a b : Fin n,
      τ.symm (cov (fun x ↦ cov σ x (normalCoordinateField I M x₀ (Metric.ball 0 r) (e b) x)) q
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e a) q)) =
        fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e b z) y (EuclideanSpace.single a 1) w +
          synchronousConnForm cov hcov x₀ r e a y (synchronousConnForm cov hcov x₀ r e b y w) :=
    fun a b ↦ by
      have hp := synchronousConnForm_cov_pullback cov hcov h hcov_ball e (hρ_cd b) hy a
      dsimp only at hp
      have hs_eq : (fun z : EuclideanSpace ℝ (Fin n) ↦
            (radialParallelBundle cov hcov x₀ (∑ j, z j • e j)).symm
              (cov σ (normalMap I M x₀ e z)
                (normalCoordinateField I M x₀ (Metric.ball 0 r) (e b)
                  (normalMap I M x₀ e z)))) =ᶠ[𝓝 y]
          fun z ↦ synchronousConnForm cov hcov x₀ r e b z w :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
          (synchronousConnForm_apply cov hcov h hcov_ball e b hz w).symm
      rw [hs_eq.fderiv_eq, fderiv_apply_clm_eq (hΓ_diff b) w,
        ← synchronousConnForm_apply cov hcov h hcov_ball e b hy w] at hp
      exact hp
  have hcurv := curvatureTensor_normalCoordinateField_eq_of_mem cov h (e p) (e i) hσ_cd' hq
  have hτσ : τ w = σ q := by
    simpa only [q, τ, σ, normalMap_def] using
      (radialParallelSection_normalMap cov hcov h e w hy).symm
  simp only [add_apply, sub_apply, mul_apply_eq_comp, synchronousConjugatedCurvature_apply]
  change ((fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y)
      (EuclideanSpace.single p 1)) w -
    ((fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e p z) y)
      (EuclideanSpace.single i 1)) w +
    ((synchronousConnForm cov hcov x₀ r e p y) ((synchronousConnForm cov hcov x₀ r e i y) w) -
      (synchronousConnForm cov hcov x₀ r e i y) ((synchronousConnForm cov hcov x₀ r e p y) w)) =
    τ.symm (cov.curvatureTensor q (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) q)
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) q) (τ w))
  rw [hτσ, hcurv, map_sub, hpull p i, hpull i p]; abel

/-- **Vanishing at the origin**: `Γ_i(x₀, e; 0) = 0`. -/
@[simp]
theorem synchronousConnForm_zero {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n) :
    synchronousConnForm cov hcov x₀ r e i (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  exact radialGauge_zero (Γ := fun z j ↦ synchronousConnForm cov hcov x₀ r e j z) hr i
    ((contDiffOn_synchronousConnForm cov hcov h hcov_ball e i).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
    fun _ hz ↦ sum_smul_synchronousConnForm_eq_zero cov hcov h hcov_ball e hz

/-- **Origin 1-jet formula**:
`∂_p Γ_i(x₀, e; 0) = (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e p) (e i)`. -/
theorem fderiv_synchronousConnForm_zero {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i p : Fin n) :
    fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) 0 (EuclideanSpace.single p 1) =
      (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e p) (e i) := by
  have hr : 0 < r := by simpa only [Metric.mem_ball, dist_self] using h.zero_mem
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hdiff : ∀ j, DifferentiableAt ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e j z) 0 :=
    fun j ↦ ((contDiffOn_synchronousConnForm cov hcov h hcov_ball e j).differentiableOn
      (by simp) 0 h0).differentiableAt (Metric.isOpen_ball.mem_nhds h0)
  have hcartan := synchronousConnForm_curvature_eq cov hcov h hcov_ball e h0 p i
  simp only [synchronousConnForm_zero cov hcov h hcov_ball e, mul_zero, sub_self,
    add_zero] at hcartan
  have hnm0 := normalMap_zero (I := I) (M := M) x₀ e
  have hep : HEq (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p)
      (normalMap I M x₀ e 0)) (e p) := by
    rw [hnm0, h.normalCoordinateField_self (e p)]
  have hei : HEq (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
      (normalMap I M x₀ e 0)) (e i) := by
    rw [hnm0, h.normalCoordinateField_self (e i)]
  rw [synchronousConjugatedCurvature_zero cov hcov x₀ e _ _ (e p) (e i) hep hei] at hcartan
  exact radialGauge_fderiv_eq_half_of_antisymm hr hdiff
    (fun z hz ↦ sum_smul_synchronousConnForm_eq_zero cov hcov h hcov_ball e hz) i p hcartan

/-- **Origin 1-jet Taylor expansion** for `synchronousConnForm`: combines `Γ_i(0) = 0` and
`∂_p Γ_i(0) = (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e p) (e i)`. -/
theorem synchronous_connection_taylor {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n) :
    synchronousConnForm cov hcov x₀ r e i (0 : EuclideanSpace ℝ (Fin n)) = 0 ∧
      ∀ p : Fin n,
        fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) 0 (EuclideanSpace.single p 1) =
          (1 / 2 : ℝ) • cov.curvatureTensorCLM x₀ (e p) (e i) :=
  ⟨synchronousConnForm_zero cov hcov h hcov_ball e i,
    fun p ↦ fderiv_synchronousConnForm_zero cov hcov h hcov_ball e i p⟩

/-- **Ray-integral reconstruction (coordinate sum form)**: for every `y ∈ Metric.ball 0 r`,
`Γ_i(x₀, e; y) = ∫ t in 0..1, ∑ p, (t * y p) • synchronousConjugatedCurvature ... ∂_p ∂_i`. -/
theorem synchronousConnForm_eq_intervalIntegral_sum {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    synchronousConnForm cov hcov x₀ r e i y =
      ∫ t in (0 : ℝ)..1, ∑ p : Fin n, (t * y p) •
        synchronousConjugatedCurvature cov hcov x₀ e (t • y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)))
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e (t • y))) := by
  have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
  have hΓ_cd : ∀ j : Fin n,
      ContDiffOn ℝ 1 (fun z ↦ synchronousConnForm cov hcov x₀ r e j z) (Metric.ball 0 r) :=
    fun j ↦ (contDiffOn_synchronousConnForm cov hcov h hcov_ball e j).of_le (by simp)
  refine (radialGauge_eq_intervalIntegral_of_commutator
      (Γ := fun z j ↦ synchronousConnForm cov hcov x₀ r e j z)
      hΓ_cd (fun z hz ↦ sum_smul_synchronousConnForm_eq_zero cov hcov h hcov_ball e hz) hy i
    ).trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  exact Finset.sum_congr rfl fun p _ ↦ by rw [synchronousConnForm_curvature_eq cov hcov h hcov_ball
    e (smul_mem_ball_of_Icc hy ht') p i]

private lemma synchronousConjugatedCurvature_sum_first {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) {ι : Type*} (S : Finset ι)
    (X : ι → TangentSpace I (normalMap I M x₀ e y))
    (Y : TangentSpace I (normalMap I M x₀ e y)) :
    synchronousConjugatedCurvature cov hcov x₀ e y (∑ p ∈ S, X p) Y =
      ∑ p ∈ S, synchronousConjugatedCurvature cov hcov x₀ e y (X p) Y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext w; simp only [Finset.sum_empty, zero_apply, synchronousConjugatedCurvature_apply]
    have hgen : ∀ (q : M) (hq : riemannianExp I M x₀ (∑ j, y j • e j) = q)
        (Y' : TangentSpace I q) (z : V q),
        (radialParallelBundle cov hcov x₀ (∑ j, y j • e j)).symm
          (hq ▸ cov.curvatureTensor q 0 Y' z) = 0 := by
      intro q hq Y' z; subst hq; dsimp only; simp
    exact hgen (normalMap I M x₀ e y) rfl Y (radialParallelBundle cov hcov x₀ (∑ j, y j • e j) w)
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, synchronousConjugatedCurvature_add_first, ih, Finset.sum_insert ha]

/-- **Ray-integral reconstruction from curvature**: for every `y ∈ Metric.ball 0 r` and `i : Fin n`,
`Γ_i(x₀, e; y) = ∫ t in 0..1, t • synchronousConjugatedCurvature ... (d(normalMap)_{t y}(y)) ∂_i`.
-/
theorem synchronous_connection_integral_ray {n : ℕ} (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    synchronousConnForm cov hcov x₀ r e i y =
      ∫ t in (0 : ℝ)..1, t •
        synchronousConjugatedCurvature cov hcov x₀ e (t • y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) (t • y) y)
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
            (normalMap I M x₀ e (t • y))) := by
  rw [synchronousConnForm_eq_intervalIntegral_sum cov hcov h hcov_ball e hy i]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  have hty : t • y ∈ Metric.ball 0 r := smul_mem_ball_of_Icc hy ht'
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (normalMap I M x₀ e (t • y)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) (t • y)
  have hy_sum : y = ∑ p : Fin n, y p • EuclideanSpace.single p (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have htan : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) (t • y) y =
      ∑ p : Fin n, y p •
        normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)) := by
    have hL := congrArg L hy_sum
    rw [map_sum] at hL
    refine hL.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [map_smul]; exact congrArg (y p • ·) (normalCoordinateField_normalMap h e hty p).symm
  rw [htan, synchronousConjugatedCurvature_sum_first, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [synchronousConjugatedCurvature_smul_first, smul_smul]

end CurvatureAndRayIntegral

/-! ### 5. Degree-2 Clifford filtration membership and `O(n)` derivative equivariance -/

section CliffordAndEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Degree-2 Clifford filtration membership of the synchronous connection 1-form**: if `V` carries
a smooth Clifford action `c` satisfying the covariant Leibniz rule with respect to the Levi-Civita
connection and both `TM` and `V` admit radial frame covers on `Metric.ball 0 r`, then
`synchronousConnForm cov hcov x₀ r e i y` lies in `cliffordFiltration (c x₀) 2` for every
`y ∈ Metric.ball 0 r` and `i : Fin n`. -/
theorem synchronousConnForm_mem_cliffordFiltration_two {n : ℕ}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] Module.End ℝ (V x))
    (hc_cliff : ∀ x : M, IsCliffordAction (c x))
    (hc_smooth : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → CMDiff[W] ∞ (T% (fun x ↦ c x (Y x) (σ x))))
    (hc_leibniz : ∀ (W : Set M), IsOpen W → ∀ (Y : Π x, TangentSpace I x) (σ : Π x, V x),
      CMDiff[W] ∞ (fun x ↦ (TotalSpace.mk' E x (Y x) : TangentBundle I M)) →
      CMDiff[W] ∞ (T% σ) → ∀ x ∈ W, ∀ X : TangentSpace I x,
        cov (fun y ↦ c y (Y y) (σ y)) x X =
          c x (leviCivitaConnection I M Y x X) (σ x) + c x (Y x) (cov σ x X))
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_TM : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r,
      HasRadialFrameCover I E (fun x : M ↦ TangentSpace I x) x₀ v)
    (hcov_V : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    (synchronousConnForm cov hcov x₀ r e i y).toLinearMap ∈ cliffordFiltration (c x₀) 2 := by
  have : FiniteDimensional ℝ (V x₀) := VectorBundle.finiteDimensional ℝ F V x₀
  rw [synchronousConnForm_eq_intervalIntegral_sum cov hcov h hcov_V e hy i]
  let integrand : ℝ → (V x₀ →L[ℝ] V x₀) := fun t ↦ ∑ p : Fin n, (t * y p) •
    synchronousConjugatedCurvature cov hcov x₀ e (t • y)
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)))
      (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e (t • y)))
  have hΓ_cd : ∀ j : Fin n,
      ContDiffOn ℝ 1 (fun z ↦ synchronousConnForm cov hcov x₀ r e j z) (Metric.ball 0 r) :=
    fun j ↦ (contDiffOn_synchronousConnForm cov hcov h hcov_V e j).of_le (by simp)
  have hline := ((continuous_id : Continuous (fun t : ℝ ↦ t)).smul
    (continuous_const : Continuous (fun _ : ℝ ↦ y))).continuousOn (s := Set.Icc (0 : ℝ) 1)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t • y) (Set.Icc (0 : ℝ) 1) (Metric.ball 0 r) :=
    fun _ ht ↦ smul_mem_ball_of_Icc hy ht
  have hcont : ContinuousOn integrand (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_finsetSum _ fun p _ ↦ ?_).congr fun t ht ↦
      Finset.sum_congr rfl fun p _ ↦ congrArg ((t * y p) • ·)
        (synchronousConnForm_curvature_eq cov hcov h hcov_V e (hmaps ht) p i).symm
    have hfd_i := (((hΓ_cd i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp
      hline hmaps).clm_apply (continuousOn_const (c := EuclideanSpace.single p (1 : ℝ)))
    have hfd_p := (((hΓ_cd p).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp
      hline hmaps).clm_apply (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))
    have hg_i := (hΓ_cd i).continuousOn.comp hline hmaps
    have hg_p := (hΓ_cd p).continuousOn.comp hline hmaps
    exact (continuousOn_id.mul (continuousOn_const (c := y p))).smul
      ((hfd_i.sub hfd_p).add ((hg_p.mul hg_i).sub (hg_i.mul hg_p)))
  refine intervalIntegral_mem_cliffordFiltration
    (hcont.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  have hty : t • y ∈ Metric.ball 0 r := smul_mem_ball_of_Icc hy ht'
  have hv_mem : ∑ j : Fin n, (t • y) j • e j ∈ Metric.ball (0 : TangentSpace I x₀) r := by
    rw [e.sum_repr_symm]; exact repr_symm_mem_ball_of_mem e hty
  change (integrand t).toLinearMap ∈ cliffordFiltration (c x₀) 2
  rw [show (integrand t).toLinearMap = ∑ p : Fin n, (t * y p) •
      (synchronousConjugatedCurvature cov hcov x₀ e (t • y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
          (normalMap I M x₀ e (t • y)))).toLinearMap from by ext w; simp [integrand]]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
  have hconj := conj_curvatureTensor_mem_cliffordFiltration_two cov hcov c hc_cliff
    hc_smooth hc_leibniz x₀ (∑ j, (t • y) j • e j)
    (hcov_TM _ hv_mem) (hcov_V _ hv_mem)
    (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)))
    (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e (t • y)))
  have hconj_eq : (synchronousConjugatedCurvature cov hcov x₀ e (t • y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e p) (normalMap I M x₀ e (t • y)))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
          (normalMap I M x₀ e (t • y)))).toLinearMap =
      (radialParallelBundle cov hcov x₀ (∑ j, (t • y) j • e j)).symm.toLinearMap.comp
        ((cov.curvatureTensor _ _ _).comp (radialParallelBundle cov hcov x₀ _).toLinearMap) :=
    LinearMap.ext fun w ↦ by
      simp only [ContinuousLinearMap.coe_coe, synchronousConjugatedCurvature_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      simp_rw [normalMap_def]; rfl
  rw [hconj_eq]; exact hconj

/-- `O(n)` equivariance bound for iterated Fréchet derivatives of `synchronousConnForm` under
change of orthonormal tangent frame at `x₀`. -/
theorem norm_iteratedFDeriv_synchronousConnForm_changeBasis_le {n : ℕ}
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible) {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (hcov_ball : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) r, HasRadialFrameCover I F V x₀ v)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) y‖ ≤
      ∑ j : Fin n, ‖iteratedFDeriv ℝ l (fun z ↦ synchronousConnForm cov hcov x₀ r e' j z)
        (e'.repr (e.repr.symm y))‖ := by
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := e.repr.symm.trans e'.repr
  have hev : (fun z ↦ synchronousConnForm cov hcov x₀ r e i z) =ᶠ[𝓝 y]
      fun z ↦ ∑ j : Fin n, ⟪e i, e' j⟫_ℝ • synchronousConnForm cov hcov x₀ r e' j (Q z) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
      synchronousConnForm_changeBasis cov hcov h hcov_ball e e' i hz
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
  have hQy : Q y ∈ Metric.ball 0 r := by
    simpa only [Q, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
  have hcomp_cd : ∀ j, ContDiffAt ℝ ∞ (fun z ↦ synchronousConnForm cov hcov x₀ r e' j (Q z)) y :=
    fun j ↦ ((contDiffOn_synchronousConnForm cov hcov h hcov_ball e' j).contDiffAt
      (Metric.isOpen_ball.mem_nhds hQy)).comp y Q.toContinuousLinearEquiv.contDiff.contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (n := l) fun j _ ↦
    ((hcomp_cd j).const_smul ⟪e i, e' j⟫_ℝ).of_le (by simp)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [show (fun z ↦ ⟪e i, e' j⟫_ℝ • synchronousConnForm cov hcov x₀ r e' j (Q z)) =
      ⟪e i, e' j⟫_ℝ • (fun z ↦ synchronousConnForm cov hcov x₀ r e' j (Q z)) from rfl,
    iteratedFDeriv_const_smul_apply ((hcomp_cd j).of_le (by simp)), norm_smul, Real.norm_eq_abs,
    show (fun z ↦ synchronousConnForm cov hcov x₀ r e' j (Q z)) =
      (fun z ↦ synchronousConnForm cov hcov x₀ r e' j z) ∘ Q from rfl,
    Q.norm_iteratedFDeriv_comp_right]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (by simpa only [e.orthonormal.1 i, e'.orthonormal.1 j, mul_one] using
      abs_real_inner_le_norm (e i) (e' j))

end CliffordAndEquivariance

/-! ### 6. Non-vacuity witnesses on Euclidean space and the round 2-sphere -/

section Witnesses

private lemma trivial_euclidean_isMetricCompatible (n : ℕ) :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (M := EuclideanSpace ℝ (Fin n)) (Quaternion ℝ)).IsMetricCompatible := by
  rw [_root_.CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hσ' : DifferentiableAt ℝ (σ : EuclideanSpace ℝ (Fin n) → Quaternion ℝ) x :=
    mdifferentiableAt_iff_differentiableAt.mp (by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hσ)
  have hτ' : DifferentiableAt ℝ (τ : EuclideanSpace ℝ (Fin n) → Quaternion ℝ) x :=
    mdifferentiableAt_iff_differentiableAt.mp (by
      simpa only [mdifferentiableAt_section, Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.trivialization_apply] using hτ)
  have hcomp := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (NormedSpace.fromTangentSpace x (X x))) (hσ'.hasFDerivAt.inner ℝ hτ'.hasFDerivAt).fderiv
  simp only [CovariantDerivative.trivial_apply, mvfderiv_eq_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, real_inner_comm (σ x), add_comm]
    using hcomp

private lemma trivial_euclidean_curvatureTensor_eq_zero (n : ℕ) (q : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    (CovariantDerivative.trivial (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      (M := EuclideanSpace ℝ (Fin n)) (Quaternion ℝ)).curvatureTensor q u v = 0 := by
  let E := EuclideanSpace ℝ (Fin n); let I := 𝓘(ℝ, E)
  let cov := CovariantDerivative.trivial (I := I) (M := E) (Quaternion ℝ)
  apply LinearMap.ext; intro w
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨σ, hσ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I (Quaternion ℝ) ∞ w
  rw [cov.curvatureTensor_apply q hX hY hσ, curvatureOperator_apply, LinearMap.zero_apply]
  have hσ_cd : ContMDiff I 𝓘(ℝ, Quaternion ℝ) ∞ (σ : E → Quaternion ℝ) := fun x ↦ by
    simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply] using hσ x
  have hcomm := mvfderiv_mlieBracket (hσ_cd q) (by simp)
    ((hX q).mdifferentiableAt (by simp)) ((hY q).mdifferentiableAt (by simp))
  dsimp only [cov]; simp only [CovariantDerivative.trivial_apply]
  exact sub_eq_zero.mpr hcomm.symm

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the trivial bundle `Quaternion ℝ` and
`quaternionCliffordAction`, showing `Nontrivial`, degree-2 Clifford filtration membership, and
vanishing synchronous connection 1-form. -/
theorem synchronousGauge_euclidean_witness (x₀ : EuclideanSpace ℝ (Fin 2))
    (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x₀))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.ball 0 1) (i : Fin 2) :
    let E := EuclideanSpace ℝ (Fin 2)
    let I := 𝓘(ℝ, E)
    let cov := CovariantDerivative.trivial (I := I) (M := E) (Quaternion ℝ)
    let c : ∀ x : E, TangentSpace I x →ₗ[ℝ] Module.End ℝ (Bundle.Trivial E (Quaternion ℝ) x) :=
      fun _ ↦ quaternionCliffordAction
    Nontrivial E ∧
      ∃ hcov : cov.IsMetricCompatible,
        (synchronousConnForm cov hcov x₀ 1 e i y).toLinearMap ∈ cliffordFiltration (c x₀) 2 ∧
          synchronousConnForm cov hcov x₀ 1 e i y = 0 := by
  intro E I cov c; have hcov := trivial_euclidean_isMetricCompatible 2
  have hdom := isNormalDomain_ball_model_space x₀ one_pos
  have hcov_V : ∀ v ∈ Metric.ball (0 : TangentSpace I x₀) 1,
      HasRadialFrameCover I (Quaternion ℝ) (Bundle.Trivial E (Quaternion ℝ)) x₀ v := fun _ _ ↦ by
    let b := stdOrthonormalBasis ℝ (Quaternion ℝ)
    rw [hasRadialFrameCover_def]
    refine ⟨Set.univ, fun a _ ↦ b a, isOpen_univ,
      ⟨fun _ ↦ b.toBasis.linearIndependent, fun _ ↦ by
          change ⊤ ≤ Submodule.span ℝ (Set.range (b : _ → Quaternion ℝ))
          rw [← b.coe_toBasis, b.toBasis.span_eq],
        fun a x _ ↦ by
          change ContMDiffWithinAt I (I.prod 𝓘(ℝ, Quaternion ℝ)) ∞
            (fun y ↦ TotalSpace.mk' (Quaternion ℝ) y (b a)) Set.univ x
          simpa only [contMDiffWithinAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
            Bundle.Trivial.trivialization_apply] using
            (contMDiffWithinAt_const : ContMDiffWithinAt I 𝓘(ℝ, Quaternion ℝ) ∞
              (fun _ : E ↦ b a) Set.univ x)⟩,
      fun _ _ ↦ b.orthonormal,
      fun _ _ ↦ ⟨by rw [expDomain_model_space]; exact Set.mem_univ _, Set.mem_univ _⟩⟩
  have hzero : synchronousConnForm cov hcov x₀ 1 e i y = 0 := by
    rw [synchronous_connection_integral_ray cov hcov hdom hcov_V e hy i]
    have hconj0 : ∀ t : ℝ, synchronousConjugatedCurvature cov hcov x₀ e (t • y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (normalMap I E x₀ e) (t • y) y)
          (normalCoordinateField I E x₀ (Metric.ball 0 1) (e i) (normalMap I E x₀ e (t • y))) =
        0 := fun t ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [synchronousConjugatedCurvature_apply, trivial_euclidean_curvatureTensor_eq_zero,
        LinearMap.zero_apply, map_zero, zero_apply]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : _ →L[ℝ] _))
      (fun t _ ↦ by rw [hconj0 t]; exact ContinuousLinearMap.ext fun _ ↦ by simp),
      intervalIntegral.integral_zero]
  refine ⟨inferInstance, hcov, by rw [hzero]; exact Submodule.zero_mem _, hzero⟩

private lemma sphere_fin2_nontrivial :
    Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  refine ⟨⟨⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩,
    ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩, fun h ↦ ?_⟩⟩
  exact absurd (congrArg (fun x : S ↦ x.1.ofLp 0) h) (by norm_num)

/-- Curved non-vacuity witness on the round 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3))
1`: the synchronous gauge connection 1-form of the Levi-Civita connection is genuinely active and
has non-vanishing derivative at the origin `∂_0 Γ_1(0) = (1/2) R^{S²}(e_0, e_1) ≠ 0`. -/
theorem synchronousGauge_sphere_origin_witness :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]⟩
    let _ : IsManifold (𝓡 2) ∞ S := IsManifold.of_le (n := ω) (by simp)
    let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    let cov := leviCivitaConnection (𝓡 2) S
    let hcov := isMetricCompatible_leviCivitaConnection (𝓡 2) (M := S)
    Nontrivial S ∧
      ∃ (x₀ : S) (r : ℝ) (e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀)),
        0 < r ∧ IsNormalDomain (𝓡 2) S x₀ (Metric.ball 0 r) ∧
        (∀ v ∈ Metric.ball (0 : TangentSpace (𝓡 2) x₀) r,
          HasRadialFrameCover (𝓡 2) (EuclideanSpace ℝ (Fin 2))
            (fun x : S ↦ TangentSpace (𝓡 2) x) x₀ v) ∧
        synchronousConnForm cov hcov x₀ r e 1 0 = 0 ∧
        fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e 1 z) 0
          (EuclideanSpace.single 0 1) ≠ 0 := by
  intro S _ _ _ cov hcov
  let x₀ : S := ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
  obtain ⟨r, hr, hnorm, hcov_ball⟩ := exists_uniform_radialFrameCover (𝓡 2) S
    (EuclideanSpace ℝ (Fin 2)) (fun x : S ↦ TangentSpace (𝓡 2) x)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) x₀) = 2 := by
    rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x₀)).reindex (finCongr hdim)
  have hcov_x₀ : ∀ v ∈ Metric.ball (0 : TangentSpace (𝓡 2) x₀) r,
      HasRadialFrameCover (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        (fun x : S ↦ TangentSpace (𝓡 2) x) x₀ v := fun v hv ↦ (hcov_ball x₀ v hv).2
  have hfd := fderiv_synchronousConnForm_zero cov hcov (hnorm x₀) hcov_x₀ e 1 0
  have hne : fderiv ℝ (fun z ↦ synchronousConnForm cov hcov x₀ r e 1 z) 0
      (EuclideanSpace.single 0 1) ≠ 0 := by
    intro heq
    have happly := congrArg (fun L : TangentSpace (𝓡 2) x₀ →L[ℝ] TangentSpace (𝓡 2) x₀ ↦
      L (e 0)) (heq.symm.trans hfd)
    rw [zero_apply, smul_apply, CovariantDerivative.curvatureTensorCLM_apply] at happly
    have hsphere := curvatureTensor_sphere (p := x₀) (e 0) (e 1) (e 0)
    have hcurv : ((leviCivitaConnection (𝓡 2) S).curvatureTensor x₀ (e 0) (e 1)) (e 0) = - e 1 :=
      by simpa only [e.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), zero_smul, zero_sub,
        real_inner_self_eq_norm_sq, e.orthonormal.1 0, one_pow, one_smul] using hsphere
    dsimp only [cov] at happly
    have hcurv' : ((1 / 2 : ℝ) • ((cov.curvatureTensor x₀ (e 0) (e 1)) (e 0))) =
        (1 / 2 : ℝ) • (-e 1) := congrArg ((1 / 2 : ℝ) • ·) hcurv
    rw [← happly, smul_neg, eq_comm, neg_eq_zero] at hcurv'
    have h0 := congrArg norm hcurv'; simp [norm_smul, e.orthonormal.1 1] at h0
  exact ⟨sphere_fin2_nontrivial, x₀, r, e, hr, hnorm x₀, hcov_x₀,
    synchronousConnForm_zero cov hcov (hnorm x₀) hcov_x₀ e 1, hne⟩

end Witnesses

end TauCeti

end
