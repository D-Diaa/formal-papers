/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Submanifolds: Normal Curvature, Ricci Equation, Mean Curvature Trace, and Sphere Witness

Submanifold Riemannian geometry complementing `PaperLib.Geometry.Riemannian.BiharmonicMap` and
`PaperLib.Geometry.Riemannian.SecondFundamentalForm` under standard Lean axioms: normal
connection calculus and Codazzi tensoriality, normal curvature and the Ricci normal-bundle
equation, trace-of-shape-operator mean curvature, the consolidated
Weingarten–Gauss–Codazzi–Ricci theorem, and the round-sphere immersion `S^n ↪ ℝ^{n+1}`.

## Main definitions

* `PaperLib.RiemannianGeometry.normalCurvature`: normal curvature tensor `R^⊥(X, Y) ξ` along
  a smooth map `φ : M → N`.
* `PaperLib.RiemannianGeometry.sphereInclusionMap`,
  `PaperLib.RiemannianGeometry.sphereOutwardNormal`: smooth inclusion `S^n ↪ ℝ^{n+1}` and its
  outward unit normal vector field.

## Main results

* `PaperLib.RiemannianGeometry.normalCovDeriv_smul_section`,
  `PaperLib.RiemannianGeometry.mvfderiv_inner_eq_normalCovDeriv`: Leibniz rule and metric
  compatibility for the normal connection `∇^⊥`.
* `PaperLib.RiemannianGeometry.covDerivSecondFundamentalForm_symm`,
  `PaperLib.RiemannianGeometry.covDerivSecondFundamentalForm_eq_of_eq`: symmetry and
  three-slot pointwise tensoriality of `∇^⊥ II`.
* Ricci equation (`inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator`) and
  pointwise tensoriality of `R^⊥` (`PaperLib.RiemannianGeometry.normalCurvature_eq_of_eq`).
* Trace characterizations of the tension field and mean curvature vector
  (`inner_tensionField_eq_trace_immersionShapeOperator`,
  `finrank_mul_inner_meanCurvatureVector_eq_trace_immersionShapeOperator`,
  `inner_meanCurvatureVector_eq_inv_finrank_mul_trace`).
* `PaperLib.RiemannianGeometry.weingarten_gauss_codazzi_ricci`: consolidated
  Weingarten–Gauss–Codazzi–Ricci system.
* `PaperLib.RiemannianGeometry.immersionShapeOperator_sphereOutwardNormal`,
  `PaperLib.RiemannianGeometry.manifoldSecondFundamentalForm_sphere`,
  `PaperLib.RiemannianGeometry.tensionField_sphere`,
  `PaperLib.RiemannianGeometry.meanCurvatureVector_sphere`,
  `PaperLib.RiemannianGeometry.covDerivSecondFundamentalForm_sphere_eq_zero`,
  `PaperLib.RiemannianGeometry.normalCurvature_sphere_eq_zero`: round-sphere submanifold
  identities on `S^n ↪ ℝ^{n+1}`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, `doi:10.1007/978-1-4757-2201-7`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018,
  `doi:10.1007/978-3-319-91755-9`.
* B.-Y. Chen, *Relations between Ricci curvature and shape operator for submanifolds with
  arbitrary codimensions*, Glasgow Math. J. 41 (1999), 33–41,
  `doi:10.1017/s0017089599970271`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.RiemannianGeometry

/-! ### 1. Normal connection calculus and Codazzi tensoriality -/

section NormalConnectionAPI

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Leibniz rule for the normal connection**: `∇^⊥_u (f ξ) = f(x) ∇^⊥_u ξ + df_x(u) ξ(x)`. -/
theorem normalCovDeriv_smul_section (φ : C^∞⟮I, M; J, N⟯) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) x)
    (hξx : ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) (u : TangentSpace I x) :
    normalCovDeriv I J φ (f • ξ) x u =
      f x • normalCovDeriv I J φ ξ x u + mvfderiv I f x u • ξ x := by
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let cov := (leviCivitaConnection J N).pullback I φ
  let ξ' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := ξ
  have hleib : pullbackCovDeriv I J φ (f • ξ) x u =
      f x • pullbackCovDeriv I J φ ξ x u + mvfderiv I f x u • ξ x := by
    have h := congrArg (fun L ↦ (L u : TangentSpace J (φ x)))
      (cov.isCovariantDerivativeOnUniv.leibniz (σ := ξ') hξ hf)
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    exact h.trans (by simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rfl)
  rw [normalCovDeriv_def, hleib, map_add, map_smul, map_smul,
    Submodule.starProjection_eq_self_iff.mpr hξx, ← normalCovDeriv_def]

/-- **Metric compatibility of `∇^⊥`**: `u ⟪ξ, η⟫ = ⟪∇^⊥_u ξ, η(x)⟫ + ⟪ξ(x), ∇^⊥_u η⟫`. -/
theorem mvfderiv_inner_eq_normalCovDeriv (φ : C^∞⟮I, M; J, N⟯) {x : M}
    {ξ η : Π y : M, TangentSpace J (φ y)}
    (hξ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) x)
    (hη : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (η y)) x)
    (hξx : ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ)
    (hηx : η x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (ξ y) (η y)) x u =
      inner ℝ (normalCovDeriv I J φ ξ x u) (η x) +
        inner ℝ (ξ x) (normalCovDeriv I J φ η x u) := by
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmet : mvfderiv I (fun y ↦ inner ℝ (ξ y) (η y)) x u =
      inner ℝ (pullbackCovDeriv I J φ ξ x u) (η x) +
        inner ℝ (ξ x) (pullbackCovDeriv I J φ η x u) := by
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    exact ((isMetricCompatible_leviCivitaConnection J).pullback φ
      (φ.contMDiff.mdifferentiable (by simp))).mvfderiv_inner_eq (fun _ ↦ u) hξ hη
  have h1 : inner ℝ (normalCovDeriv I J φ ξ x u) (η x) =
      inner ℝ (pullbackCovDeriv I J φ ξ x u) (η x) := by
    rw [normalCovDeriv_def, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hηx]
  have h2 : inner ℝ (ξ x) (normalCovDeriv I J φ η x u) =
      inner ℝ (ξ x) (pullbackCovDeriv I J φ η x u) := by
    rw [normalCovDeriv_def, real_inner_comm _ (ξ x), Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hξx, real_inner_comm]
  rw [hmet, h1, h2]

section CodazziTensoriality

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetry of `covDerivSecondFundamentalForm` in its last two tangent arguments. -/
theorem covDerivSecondFundamentalForm_symm {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) (X Y Z : Π y : M, TangentSpace I y) (x : M) :
    covDerivSecondFundamentalForm I J φ X Y Z x =
      covDerivSecondFundamentalForm I J φ X Z Y x := by
  have hφ2 : ContMDiff I J 2 φ := hφ.contMDiff.of_le (by simp)
  have hII : (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (Z y)) =
      fun y ↦ manifoldSecondFundamentalForm I J φ y (Z y) (Y y) :=
    funext fun y ↦ manifoldSecondFundamentalForm_symm (hφ2 y) (Y y) (Z y)
  rw [covDerivSecondFundamentalForm_def, covDerivSecondFundamentalForm_def, hII,
    manifoldSecondFundamentalForm_symm (hφ2 x) (leviCivitaConnection I M Y x (X x)) (Z x),
    manifoldSecondFundamentalForm_symm (hφ2 x) (Y x) (leviCivitaConnection I M Z x (X x))]
  abel

/-- **Three-slot pointwise tensoriality of `covDerivSecondFundamentalForm`**: `(∇^⊥_X II)(Y, Z)(x)`
depends only on `(X x, Y x, Z x)` when `Y, Z, Y', Z'` are smooth near `x`. -/
theorem covDerivSecondFundamentalForm_eq_of_eq [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y Z X' Y' Z' : Π y : M, TangentSpace I y}
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z))
    (hY' : CMDiff[U] ∞ (T% Y')) (hZ' : CMDiff[U] ∞ (T% Z'))
    (hXx : X x = X' x) (hYx : Y x = Y' x) (hZx : Z x = Z' x) :
    covDerivSecondFundamentalForm I J φ X Y Z x =
      covDerivSecondFundamentalForm I J φ X' Y' Z' x := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨X₀, hX₀_diff, hX₀_eq⟩ := exists_contMDiff_section_eq I E ∞ (X x)
  have hX₀ : CMDiff[U] ∞ (T% X₀) := hX₀_diff.contMDiffOn
  have h1 (A A' B C : Π y : M, TangentSpace I y) (hA : A x = A' x) :
      covDerivSecondFundamentalForm I J φ A B C x =
        covDerivSecondFundamentalForm I J φ A' B C x := by
    simp only [covDerivSecondFundamentalForm_def, hA]
  have h2 (A B B' C : Π y : M, TangentSpace I y) (hA : CMDiff[U] ∞ (T% A))
      (hB : CMDiff[U] ∞ (T% B)) (hB' : CMDiff[U] ∞ (T% B')) (hC : CMDiff[U] ∞ (T% C))
      (hBx : B x = B' x) :
      covDerivSecondFundamentalForm I J φ A B C x =
        covDerivSecondFundamentalForm I J φ A B' C x := by
    have hc := (codazzi_equation hφ hU hx hA hB hC).symm.trans
      (by simpa only [hBx] using codazzi_equation hφ hU hx hA hB' hC)
    rw [h1 B B' A C hBx] at hc; exact sub_left_inj.mp hc
  calc covDerivSecondFundamentalForm I J φ X Y Z x
      = covDerivSecondFundamentalForm I J φ X₀ Y Z x := h1 X X₀ Y Z hX₀_eq.symm
    _ = covDerivSecondFundamentalForm I J φ X₀ Y' Z x := h2 X₀ Y Y' Z hX₀ hY hY' hZ hYx
    _ = covDerivSecondFundamentalForm I J φ X₀ Z Y' x :=
        covDerivSecondFundamentalForm_symm hφ X₀ Y' Z x
    _ = covDerivSecondFundamentalForm I J φ X₀ Z' Y' x := h2 X₀ Z Z' Y' hX₀ hZ hZ' hY' hZx
    _ = covDerivSecondFundamentalForm I J φ X₀ Y' Z' x :=
        covDerivSecondFundamentalForm_symm hφ X₀ Z' Y' x
    _ = covDerivSecondFundamentalForm I J φ X' Y' Z' x :=
        h1 X₀ X' Y' Z' (hX₀_eq.trans hXx)

end CodazziTensoriality

end NormalConnectionAPI

/-! ### 2. Normal curvature tensor and Ricci normal-bundle equation -/

section NormalCurvatureAndRicci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The **normal curvature tensor** `R^⊥(X, Y) ξ` of `∇^⊥` along `φ : M → N`. -/
def normalCurvature {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (X Y : Π y : M, TangentSpace I y) (ξ : Π y : M, TangentSpace J (φ y)) (x : M) :
    TangentSpace J (φ x) :=
  normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ ξ y (Y y)) x (X x) -
    normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ ξ y (X y)) x (Y x) -
    normalCovDeriv I J φ ξ x (mlieBracket I X Y x)

variable {I J}

/-- Unfolding formula for `normalCurvature`. -/
theorem normalCurvature_def {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (X Y : Π y : M, TangentSpace I y) (ξ : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvature I J φ X Y ξ x =
      normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ ξ y (Y y)) x (X x) -
        normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ ξ y (X y)) x (Y x) -
        normalCovDeriv I J φ ξ x (mlieBracket I X Y x) := by rfl

/-- Values of `normalCurvature` lie in the normal space `(dφ_x(T_x M))ᗮ`. -/
theorem normalCurvature_mem_orthogonal {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) (X Y : Π y : M, TangentSpace I y) (ξ : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvature I J φ X Y ξ x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (normalCovDeriv_mem_orthogonal _ _ _ _)
    (normalCovDeriv_mem_orthogonal _ _ _ _)) (normalCovDeriv_mem_orthogonal _ _ _ _)

/-- Antisymmetry of `normalCurvature` in its two vector-field arguments. -/
theorem normalCurvature_antisymm {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (X Y : Π y : M, TangentSpace I y) (ξ : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvature I J φ X Y ξ x = -normalCurvature I J φ Y X ξ x := by
  rw [normalCurvature_def, normalCurvature_def, mlieBracket_swap_apply (V := X) (W := Y),
    ← neg_one_smul ℝ (mlieBracket I Y X x), normalCovDeriv_smul_dir, neg_one_smul]; abel

/-- `normalCurvature` vanishes when its two vector-field arguments coincide. -/
@[simp]
theorem normalCurvature_self {K : Type*} [FunLike K M N] [ContinuousMapClass K M N] (φ : K)
    (X : Π y : M, TangentSpace I y) (ξ : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvature I J φ X X ξ x = 0 := by simp [normalCurvature_def]

section RicciEquation

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma contMDiffOn_mk_pullback_tangentMap_local (φ : C^∞⟮I, M; J, N⟯)
    {U : Set M} (hU : IsOpen U) {W : Π y : M, TangentSpace I y} (hW : CMDiff[U] ∞ (T% W)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (mfderiv I J φ y (W y))) U := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have htan := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hW
  exact fun y hy ↦ ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, (htan y hy).contMDiffAt (hU.mem_nhds hy)⟩).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
private lemma contMDiffOn_mlieBracket_local {U : Set M} (hU : IsOpen U)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (mlieBracket I X Y)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  exact fun y hy ↦ ((hX y hy).contMDiffAt (hU.mem_nhds hy) |>.mlieBracket_vectorField
    ((hY y hy).contMDiffAt (hU.mem_nhds hy))
    (by rw [minSmoothness_of_isRCLikeNormedField]; simp)).contMDiffWithinAt

/-- Smoothness of `y ↦ R^⊥(X, Y) ξ(y)` on an open set `U`. -/
theorem contMDiffOn_normalCurvature {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U)
    (hξ_norm : ∀ y ∈ U, ξ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (normalCurvature I J φ X Y ξ y)) U :=
  (((contMDiffOn_normalCovDeriv_apply hφ hU (contMDiffOn_normalCovDeriv_apply hφ hU hξ hξ_norm hY)
      (fun y _ ↦ normalCovDeriv_mem_orthogonal φ ξ y (Y y)) hX).sub_section
    (contMDiffOn_normalCovDeriv_apply hφ hU (contMDiffOn_normalCovDeriv_apply hφ hU hξ hξ_norm hX)
      (fun y _ ↦ normalCovDeriv_mem_orthogonal φ ξ y (X y)) hY)).sub_section
    (contMDiffOn_normalCovDeriv_apply hφ hU hξ hξ_norm
      (contMDiffOn_mlieBracket_local hU hX hY))).congr fun _ _ ↦ rfl

/-- **Ricci normal-bundle equation**:
`⟪R^N(dφ X, dφ Y)ξ, η⟫ = ⟪R^⊥(X, Y)ξ, η⟫ - ⟪(A_ξ A_η - A_η A_ξ) X, Y⟫`. -/
theorem inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    {ξ : Π y : M, TangentSpace J (φ y)}
    (hξ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U)
    (hξ_norm : ∀ y ∈ U, ξ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {η : TangentSpace J (φ x)}
    (hη : η ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (ξ x)) η =
      inner ℝ (normalCurvature I J φ X Y ξ x) η -
        inner ℝ ((immersionShapeOperator I J φ x (ξ x))
            (immersionShapeOperator I J φ x η (X x)) -
          (immersionShapeOperator I J φ x η)
            (immersionShapeOperator I J φ x (ξ x) (X x))) (Y x) := by
  -- Step 1: Set up the pullback Levi-Civita connection and smooth bundle instances.
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold I (∞ + 2) M := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsContMDiffRiemannianBundle I (∞ + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  let cov := (leviCivitaConnection J N).pullback I φ
  let ξ' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := ξ
  have hcovPb := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := (⊤ : ℕ∞)) hU
  have hpb (W : Π y : M, TangentSpace I y) : (fun y ↦ pullbackCovDeriv I J φ ξ y (W y)) =
      fun y ↦ (cov ξ' y (W y) : TangentSpace J (φ y)) := funext fun y ↦ pullbackCovDeriv_def _ _ _ _
  -- Step 2: Differentiate the Weingarten splitting along `A` and pair with `η`.
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff[U] ∞ (T% B)) :
      inner ℝ (pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ ξ y (B y)) x (A x)) η =
        inner ℝ (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ ξ y (B y)) x (A x)) η -
          inner ℝ (immersionShapeOperator I J φ x η (A x))
            (immersionShapeOperator I J φ x (ξ x) (B x)) := by
    let s1p : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J φ y (immersionShapeOperator I J φ y (ξ y) (B y))
    let s2 : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ normalCovDeriv I J φ ξ y (B y)
    have hAB := contMDiffOn_immersionShapeOperator_apply hφ hU hξ hB
    have hs1p := contMDiffOn_mk_pullback_tangentMap_local φ hU hAB
    have hs1 : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
        (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y ((-s1p) y)) U :=
      (hs1p.const_smul_section (a := (-1 : ℝ))).congr fun y _ ↦
        congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
          (neg_one_smul ℝ (s1p y)).symm
    have hs2 := contMDiffOn_normalCovDeriv_apply hφ hU hξ hξ_norm hB
    have hcovB := (hcovPb.contMDiff (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hξ))
      |>.clm_bundle_apply hB
    have hev : ∀ᶠ y in 𝓝 x, (cov ξ' y (B y) : TangentSpace J (φ y)) = (-s1p + s2) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← pullbackCovDeriv_def]
      exact pullback_leviCivitaConnection_normal_eq_weingarten hφ
        (((hξ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hU.mem_nhds hy) hξ_norm) (B y)
    have md {s : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y}
        (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
          (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s y)) U) :=
      ((hs x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have h12 : pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ ξ y (B y)) x (A x) =
        -pullbackCovDeriv I J φ s1p x (A x) + pullbackCovDeriv I J φ s2 x (A x) := by
      rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def, hpb B]
      have hsum := (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (md hcovB)
        (md (hs1.add_section hs2)) Filter.univ_mem hev).trans
        (cov.isCovariantDerivativeOnUniv.add (md hs1) (md hs2))
      have hneg := cov.isCovariantDerivativeOnUniv.neg (md hs1p)
      rw [hsum, hneg]; rfl
    have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (hφ.of_le (by simp))
      (((hAB x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (A x)
    have htan0 : inner ℝ (mfderiv I J φ x (leviCivitaConnection I M
        (fun y ↦ immersionShapeOperator I J φ y (ξ y) (B y)) x (A x))) η = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hη
    have hs2_in : inner ℝ (pullbackCovDeriv I J φ s2 x (A x)) η =
        inner ℝ (normalCovDeriv I J φ s2 x (A x)) η := by
      rw [normalCovDeriv_def, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hη, pullbackCovDeriv_def]
    rw [h12, hgauss, inner_add_left, inner_neg_left, inner_add_left, htan0, zero_add, hs2_in,
      ← inner_immersionShapeOperator_apply hφ2x η (A x), add_comm, sub_eq_add_neg]
  -- Step 3: Expand the ambient curvature tensor via the pullback curvature operator.
  have hcurv : (leviCivitaConnection J N).curvatureTensor (φ x)
      (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (ξ x) =
      pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ ξ y (Y y)) x (X x) -
        pullbackCovDeriv I J φ (fun y ↦ pullbackCovDeriv I J φ ξ y (X y)) x (Y x) -
        pullbackCovDeriv I J φ ξ x (mlieBracket I X Y x) := by
    rw [← curvatureTensor_pullback_apply (leviCivitaConnection J N) φ x (X x) (Y x) (ξ' x),
      cov.curvatureTensor_apply_of_contMDiffOn x hU hx hX hY hξ,
      cov.curvatureOperator_apply X Y ξ' x, pullbackCovDeriv_def, pullbackCovDeriv_def,
      pullbackCovDeriv_def, hpb Y, hpb X]; rfl
  -- Step 4: Antisymmetrize and rewrite the shape-operator commutator via self-adjointness.
  have hbr : inner ℝ (pullbackCovDeriv I J φ ξ x (mlieBracket I X Y x)) η =
      inner ℝ (normalCovDeriv I J φ ξ x (mlieBracket I X Y x)) η := by
    rw [normalCovDeriv_def, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hη, pullbackCovDeriv_def]
  have hc1 : inner ℝ (immersionShapeOperator I J φ x η (X x))
      (immersionShapeOperator I J φ x (ξ x) (Y x)) =
      inner ℝ (immersionShapeOperator I J φ x (ξ x)
        (immersionShapeOperator I J φ x η (X x))) (Y x) := by
    rw [real_inner_comm, inner_immersionShapeOperator_comm hφ2x, real_inner_comm]
  have hc2 : inner ℝ (immersionShapeOperator I J φ x η (Y x))
      (immersionShapeOperator I J φ x (ξ x) (X x)) =
      inner ℝ (immersionShapeOperator I J φ x η
        (immersionShapeOperator I J φ x (ξ x) (X x))) (Y x) := by
    rw [inner_immersionShapeOperator_comm hφ2x, real_inner_comm]
  rw [hcurv, inner_sub_left, inner_sub_left, hstep X Y hY, hstep Y X hX, hbr, hc1, hc2,
    normalCurvature_def, inner_sub_left, inner_sub_left, inner_sub_left]; ring

/-- **Pointwise tensoriality of `normalCurvature`**: `normalCurvature I J φ X Y ξ x` depends
only on `(X x, Y x, ξ x)`. -/
theorem normalCurvature_eq_of_eq [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y X' Y' : Π y : M, TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (hX' : CMDiff[U] ∞ (T% X')) (hY' : CMDiff[U] ∞ (T% Y'))
    {ξ ξ' : Π y : M, TangentSpace J (φ y)}
    (hξ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U)
    (hξ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ' y)) U)
    (hξ_norm : ∀ y ∈ U, ξ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (hξ'_norm : ∀ y ∈ U, ξ' y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (hXx : X x = X' x) (hYx : Y x = Y' x) (hξx : ξ x = ξ' x) :
    normalCurvature I J φ X Y ξ x = normalCurvature I J φ X' Y' ξ' x := by
  let Δ := normalCurvature I J φ X Y ξ x - normalCurvature I J φ X' Y' ξ' x
  have hΔ : Δ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
    Submodule.sub_mem _ (normalCurvature_mem_orthogonal φ X Y ξ x)
      (normalCurvature_mem_orthogonal φ X' Y' ξ' x)
  have h1 := inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator
    hφ hU hx hX hY hξ hξ_norm hΔ
  have h2 := inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator
    hφ hU hx hX' hY' hξ' hξ'_norm hΔ
  rw [← hXx, ← hYx, ← hξx] at h2
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by
    change inner ℝ (normalCurvature I J φ X Y ξ x - normalCurvature I J φ X' Y' ξ' x) Δ = 0
    rw [inner_sub_left]; linarith))

end RicciEquation

end NormalCurvatureAndRicci

/-! ### 3. Trace-shape-operator mean curvature and Weingarten–Gauss–Codazzi–Ricci -/

section TraceAndWGCR

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Trace characterization of the tension field**: `⟪τ(φ)(x), η⟫ = tr(A_η)`. -/
theorem inner_tensionField_eq_trace_immersionShapeOperator [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) (η : TangentSpace J (φ x)) :
    inner ℝ (tensionField I J φ x) η =
      LinearMap.trace ℝ _ (immersionShapeOperator I J φ x η) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [tensionField_eq_sum_secondFundamentalForm hφ x b, sum_inner,
    LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_immersionShapeOperator_apply (hφ.contMDiff.contMDiffAt.of_le (by simp)) η
    (b i) (b i), real_inner_comm]

/-- **Trace characterization of the mean curvature vector**:
`(dim E) ⟪H(x), η⟫ = tr(A_η)`. -/
theorem finrank_mul_inner_meanCurvatureVector_eq_trace_immersionShapeOperator [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) (η : TangentSpace J (φ x)) :
    (Module.finrank ℝ E : ℝ) * inner ℝ (meanCurvatureVector I J φ x) η =
      LinearMap.trace ℝ _ (immersionShapeOperator I J φ x η) := by
  by_cases hm : Module.finrank ℝ E = 0
  · have : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hm])
    simp [hm, Subsingleton.elim (immersionShapeOperator I J φ x η) 0]
  · rw [Manifold.meanCurvatureVector_def, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm), one_mul]
    exact inner_tensionField_eq_trace_immersionShapeOperator I J hφ x η

/-- Inverse-dimension trace formula for the mean curvature vector. -/
theorem inner_meanCurvatureVector_eq_inv_finrank_mul_trace [J.Boundaryless]
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) (x : M) (η : TangentSpace J (φ x)) :
    inner ℝ (meanCurvatureVector I J φ x) η =
      (Module.finrank ℝ E : ℝ)⁻¹ * LinearMap.trace ℝ _ (immersionShapeOperator I J φ x η) := by
  rw [Manifold.meanCurvatureVector_def, real_inner_smul_left,
    inner_tensionField_eq_trace_immersionShapeOperator I J hφ x η]

/-- **Consolidated Weingarten–Gauss–Codazzi–Ricci theorem** for a `C^∞` isometric immersion
`φ : M → N` between smooth Hausdorff Riemannian manifolds (with `M` boundaryless). -/
theorem weingarten_gauss_codazzi_ricci [T2Space N]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) :
    (∀ (x : M) (V : Π y : M, TangentSpace J (φ y)),
      MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
        (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x →
      (∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
      ∀ (u : TangentSpace I x), pullbackCovDeriv I J φ V x u =
        -mfderiv I J φ x (immersionShapeOperator I J φ x (V x) u) +
          normalCovDeriv I J φ V x u) ∧
    (∀ (x : M) (u v w z : TangentSpace I x),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) z =
        inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
              (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w))
            (mfderiv I J φ x z) +
          inner ℝ (manifoldSecondFundamentalForm I J φ x v w)
            (manifoldSecondFundamentalForm I J φ x u z) -
          inner ℝ (manifoldSecondFundamentalForm I J φ x u w)
            (manifoldSecondFundamentalForm I J φ x v z)) ∧
    (∀ (U : Set M), IsOpen U → ∀ x ∈ U, ∀ (X Y Z : Π y : M, TangentSpace I y),
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) → CMDiff[U] ∞ (T% Z) →
      ∀ (ν : TangentSpace J (φ x)), ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
        inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
              (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (mfderiv I J φ x (Z x))) ν =
          inner ℝ (covDerivSecondFundamentalForm I J φ X Y Z x -
            covDerivSecondFundamentalForm I J φ Y X Z x) ν) ∧
    (∀ (U : Set M), IsOpen U → ∀ x ∈ U, ∀ (X Y : Π y : M, TangentSpace I y),
      CMDiff[U] ∞ (T% X) → CMDiff[U] ∞ (T% Y) →
      ∀ (ξ : Π y : M, TangentSpace J (φ y)), ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F
          (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (ξ y)) U →
      (∀ y ∈ U, ξ y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
      ∀ (η : TangentSpace J (φ x)), η ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
        inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
              (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (ξ x)) η =
          inner ℝ (normalCurvature I J φ X Y ξ x) η -
            inner ℝ ((immersionShapeOperator I J φ x (ξ x))
                (immersionShapeOperator I J φ x η (X x)) -
              (immersionShapeOperator I J φ x η)
                (immersionShapeOperator I J φ x (ξ x) (X x))) (Y x)) :=
  ⟨fun _ _ hV hV_norm u ↦ pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hV_norm u,
   fun x u v w z ↦ inner_curvatureTensor_eq_ambient_add_secondFundamentalForm
     (hφ.of_le (by norm_num)) x u v w z,
   fun _ hU _ hx _ _ _ hX hY hZ _ hν ↦
     inner_curvatureTensor_eq_inner_codazzi hφ hU hx hX hY hZ hν,
   fun _ hU _ hx _ _ hX hY _ hξ hξ_norm _ hη ↦
     inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator
       hφ hU hx hX hY hξ hξ_norm hη⟩

end TraceAndWGCR

/-! ### 4. Concrete non-degenerate witness: round sphere `S^n ↪ ℝ^{n+1}` -/

private lemma mem_orthogonal_eq_smul_of_finrank_eq_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} (hdim : Module.finrank ℝ Kᗮ = 1)
    {ν : V} (hν : ν ∈ Kᗮ) (hν1 : ‖ν‖ = 1) {w : V} (hw : w ∈ Kᗮ) :
    w = inner ℝ ν w • ν := by
  obtain ⟨η, _, hη1, hspan⟩ := exists_smul_eq_of_finrank_orthogonal_eq_one hdim
  have h1 := hspan ν hν; have h2 := hspan w hw
  have hc : inner ℝ η ν ^ 2 = 1 := by
    have hn := congrArg norm h1
    rw [hν1, norm_smul, Real.norm_eq_abs, hη1, mul_one] at hn; nlinarith [sq_abs (inner ℝ η ν)]
  rw [h2, h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hη1, one_pow, mul_one, smul_smul]
  congr 1; calc inner ℝ η w = inner ℝ η ν ^ 2 * inner ℝ η w := by rw [hc, one_mul]
    _ = _ := by ring

private abbrev EAmb (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

private abbrev SUnit (n : ℕ) := Metric.sphere (0 : EAmb n) 1

private abbrev IAmb (n : ℕ) := 𝓘(ℝ, EAmb n)

section SphereWitness

private lemma instFactFinrankEuclideanSuccSGC (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] instFactFinrankEuclideanSuccSGC

/-- Smooth inclusion map `S^n ↪ ℝ^{n+1}`. -/
@[expose] def sphereInclusionMap (n : ℕ) :
    C^∞⟮𝓡 n, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯ :=
  ⟨Subtype.val, by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_coe_sphere.of_le le_top⟩

/-- Canonical outward unit normal field `ν(p) = p` along `S^n ↪ ℝ^{n+1}`. -/
@[expose] def sphereOutwardNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n p) :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) p.1).symm p.1

/-- The outward normal `sphereOutwardNormal n p` is orthogonal to `dι_p(T_p S^n)`. -/
theorem sphereOutwardNormal_mem_orthogonal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereOutwardNormal n p ∈ (LinearMap.range (mfderiv (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n) p).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
  change inner ℝ (mvfderiv (𝓡 n) Subtype.val p w) (p : EAmb n) = 0
  rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (n := n) p w

/-- The outward normal `sphereOutwardNormal n p` has unit norm `1`. -/
theorem norm_sphereOutwardNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖sphereOutwardNormal n p‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_tangentSpace_vectorSpace]
  change Real.sqrt (inner ℝ (p : EAmb n) p.1) = 1
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow, Real.sqrt_one]

/-- Smoothness of `sphereOutwardNormal n` as a pullback section along `S^n ↪ ℝ^{n+1}`. -/
theorem contMDiff_sphereOutwardNormal (n : ℕ) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (sphereInclusionMap n : _ → _) *ᵖ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) : _ → Type _)) y
        (sphereOutwardNormal n y)) := by
  refine (Bundle.Pullback.contMDiff_iff (sphereInclusionMap n)
    (sphereInclusionMap n).contMDiff).mpr ⟨contMDiff_id, ?_⟩
  let s : Π z : EAmb n, TangentSpace (IAmb n) z :=
    fun z ↦ (tangentSpaceCastModel (IAmb n) z).symm z
  exact ((contMDiff_vectorSpace_iff_contDiff (V := s)).2 contDiff_id).comp
    (sphereInclusionMap n).contMDiff

private lemma pullbackCovDeriv_sphereOutwardNormal (n : ℕ) (p : SUnit n)
    (u : TangentSpace (𝓡 n) p) :
    pullbackCovDeriv (𝓡 n) (IAmb n) (sphereInclusionMap n) (sphereOutwardNormal n) p u =
      mfderiv (𝓡 n) (IAmb n) (sphereInclusionMap n) p u := by
  let s : Π z : EAmb n, TangentSpace (IAmb n) z :=
    fun z ↦ (tangentSpaceCastModel (IAmb n) z).symm z
  have hs_md : MDifferentiableAt (IAmb n) (IAmb n).tangent
      (fun z ↦ TotalSpace.mk' (EAmb n) z (s z)) (sphereInclusionMap n p) :=
    ((contMDiff_vectorSpace_iff_contDiff (n := 1) (V := s)).2 contDiff_id).mdifferentiable
      one_ne_zero _
  have hpb := CovariantDerivative.pullback_comp_apply (leviCivitaConnection (IAmb n) (EAmb n))
    (sphereInclusionMap n) ((sphereInclusionMap n).contMDiff.mdifferentiable (by simp) p) hs_md u
  have hvs := leviCivitaConnection_eq_fderiv_model_space (F := EAmb n) (V := s)
    (differentiableAt_id (x := (sphereInclusionMap n p : EAmb n)))
    (tangentSpaceCastModel (IAmb n) (sphereInclusionMap n p)
      (mfderiv (𝓡 n) (IAmb n) (sphereInclusionMap n) p u))
  change _ = (fderiv ℝ (fun z : EAmb n ↦ z) (sphereInclusionMap n p)) _ at hvs
  rw [ContinuousLinearEquiv.symm_apply_apply, fderiv_fun_id, ContinuousLinearMap.id_apply] at hvs
  rw [pullbackCovDeriv_def]
  exact hpb.trans ((tangentSpaceCastModel (IAmb n) (sphereInclusionMap n p)).injective hvs)

/-- The normal covariant derivative of `sphereOutwardNormal n` vanishes identically. -/
theorem normalCovDeriv_sphereOutwardNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u : TangentSpace (𝓡 n) p) :
    normalCovDeriv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n)
      (sphereOutwardNormal n) p u = 0 := by
  rw [normalCovDeriv_def, pullbackCovDeriv_sphereOutwardNormal n p u]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ u)

/-- **Shape operator of `S^n ↪ ℝ^{n+1}`**: `immersionShapeOperator = -LinearMap.id`. -/
theorem immersionShapeOperator_sphereOutwardNormal (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    immersionShapeOperator (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereInclusionMap n) p (sphereOutwardNormal n p) = -LinearMap.id := by
  have hiso : IsIsometricImmersion (𝓡 n) (IAmb n) ∞ (sphereInclusionMap n) :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace n).isIsometricImmersion.of_le le_top
  ext u
  have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hiso
    ((contMDiff_sphereOutwardNormal n).mdifferentiable (by simp) p)
    (Filter.Eventually.of_forall (sphereOutwardNormal_mem_orthogonal n)) u
  rw [pullbackCovDeriv_sphereOutwardNormal n p u, normalCovDeriv_sphereOutwardNormal n p u,
    add_zero] at hwein
  refine hiso.mfderiv_injective p ?_
  rw [LinearMap.neg_apply, LinearMap.id_apply, map_neg]; exact (neg_eq_iff_eq_neg.mpr hwein).symm

private lemma codim_one_sphere_normal_eq (n : ℕ) (p : SUnit n)
    {w : TangentSpace (IAmb n) (sphereInclusionMap n p)}
    (hw : w ∈ (LinearMap.range (mfderiv (𝓡 n) (IAmb n)
      (sphereInclusionMap n) p).toLinearMap)ᗮ) :
    w = inner ℝ (sphereOutwardNormal n p) w • sphereOutwardNormal n p := by
  have hiso : IsIsometricImmersion (𝓡 n) (IAmb n) ∞ (sphereInclusionMap n) :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace n).isIsometricImmersion.of_le le_top
  let K := LinearMap.range (mfderiv (𝓡 n) (IAmb n) (sphereInclusionMap n) p).toLinearMap
  have hdim : Module.finrank ℝ Kᗮ = 1 := by
    have hsum := K.finrank_add_finrank_orthogonal
    have hK : Module.finrank ℝ K = n := by
      dsimp only [K]
      rw [LinearMap.finrank_range_of_inj (hiso.mfderiv_injective p),
        TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    have hT : Module.finrank ℝ (TangentSpace (IAmb n) (sphereInclusionMap n p)) = n + 1 := by
      rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
    rw [hK, hT] at hsum
    omega
  exact mem_orthogonal_eq_smul_of_finrank_eq_one hdim
    (sphereOutwardNormal_mem_orthogonal n p) (norm_sphereOutwardNormal n p) hw

/-- **Second fundamental form of `S^n ↪ ℝ^{n+1}`**: `II(u, v) = -⟪u, v⟫ ν(p)`. -/
theorem manifoldSecondFundamentalForm_sphere (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (u v : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereInclusionMap n) p u v = -inner ℝ u v • sphereOutwardNormal n p := by
  have hφ2 : ContMDiffAt (𝓡 n) (IAmb n) 2 (sphereInclusionMap n) p :=
    (sphereInclusionMap n).contMDiff.contMDiffAt.of_le (by simp)
  rw [codim_one_sphere_normal_eq n p
      (Manifold.manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _),
    real_inner_comm, ← inner_immersionShapeOperator_apply hφ2,
    immersionShapeOperator_sphereOutwardNormal, LinearMap.neg_apply, LinearMap.id_apply,
    inner_neg_left, neg_smul]

/-- **Tension field of `S^n ↪ ℝ^{n+1}`**: `τ(ι)(p) = -n • ν(p)`. -/
theorem tensionField_sphere (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    tensionField (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n) p =
      -(n : ℝ) • sphereOutwardNormal n p := by
  have hiso : IsIsometricImmersion (𝓡 n) (IAmb n) ∞ (sphereInclusionMap n) :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace n).isIsometricImmersion.of_le le_top
  rw [codim_one_sphere_normal_eq n p (tensionField_mem_orthogonal (hiso.of_le (by simp)) p),
    real_inner_comm,
    inner_tensionField_eq_trace_immersionShapeOperator (𝓡 n) (IAmb n) (hiso.of_le (by simp)) p,
    immersionShapeOperator_sphereOutwardNormal, map_neg, LinearMap.trace_id,
    TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin, neg_smul]

/-- **Mean curvature vector of `S^n ↪ ℝ^{n+1}`** (`n ≥ 1`): `H(p) = -ν(p)`. -/
theorem meanCurvatureVector_sphere {n : ℕ} (hn : 1 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    meanCurvatureVector (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n) p =
      -sphereOutwardNormal n p := by
  rw [Manifold.meanCurvatureVector_def, tensionField_sphere,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n from finrank_euclideanSpace_fin,
    smul_smul, mul_neg, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), neg_one_smul]

/-- **Parallel second fundamental form on `S^n ↪ ℝ^{n+1}`**: `(∇^⊥_X II)(Y, Z) = 0`. -/
theorem covDerivSecondFundamentalForm_sphere_eq_zero (n : ℕ)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hU : IsOpen U) (hp : p ∈ U)
    (X : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, TangentSpace (𝓡 n) y)
    {Y Z : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, TangentSpace (𝓡 n) y}
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 n) _)) U)
    (hZ : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 n) _)) U) :
    covDerivSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereInclusionMap n) X Y Z p = 0 := by
  have hY_d := ((hY p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hZ_d := ((hZ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hν_d := (contMDiff_sphereOutwardNormal n).mdifferentiable (by simp) p
  have hfun : (fun y ↦ manifoldSecondFundamentalForm (𝓡 n) (IAmb n)
      (sphereInclusionMap n) y (Y y) (Z y)) =
      (fun y ↦ -inner ℝ (Y y) (Z y)) • sphereOutwardNormal n := by
    ext y; simp [manifoldSecondFundamentalForm_sphere, neg_smul]
  have hneg : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (fun y ↦ -inner ℝ (Y y) (Z y)) p :=
    (mdifferentiableAt_inner hY_d hZ_d).neg
  rw [covDerivSecondFundamentalForm_def, hfun,
    normalCovDeriv_smul_section (sphereInclusionMap n) hneg hν_d
      (sphereOutwardNormal_mem_orthogonal n p) (X p),
    normalCovDeriv_sphereOutwardNormal n p (X p), smul_zero, zero_add, mvfderiv_fun_neg,
    neg_apply, (isMetricCompatible_leviCivitaConnection (𝓡 n)).mvfderiv_inner_eq (fun _ ↦ X p)
      hY_d hZ_d, manifoldSecondFundamentalForm_sphere, manifoldSecondFundamentalForm_sphere]
  simp only [neg_add_rev, add_smul, neg_smul]; abel

/-- **Flat normal bundle of `S^n ↪ ℝ^{n+1}`**: `R^⊥(X, Y) ξ = 0`. -/
theorem normalCurvature_sphere_eq_zero (n : ℕ)
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hU : IsOpen U) (hp : p ∈ U)
    {X Y : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, TangentSpace (𝓡 n) y}
    (hX : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle (𝓡 n) _)) U)
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 n) _)) U)
    {ξ : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n y)}
    (hξ : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) ∞
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)))
        (E := (sphereInclusionMap n : _ → _) *ᵖ
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) : _ → Type _)) y (ξ y)) U)
    (hξ_norm : ∀ y ∈ U, ξ y ∈ (LinearMap.range (mfderiv (𝓡 n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereInclusionMap n) y).toLinearMap)ᗮ) :
    normalCurvature (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (sphereInclusionMap n) X Y ξ p = 0 := by
  have hiso : IsIsometricImmersion (𝓡 n) (IAmb n) ∞ (sphereInclusionMap n) :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace n).isIsometricImmersion.of_le le_top
  let Rnorm := normalCurvature (𝓡 n) (IAmb n) (sphereInclusionMap n) X Y ξ p
  have hR_orth := normalCurvature_mem_orthogonal (sphereInclusionMap n) X Y ξ p
  have hric := inner_curvatureTensor_normal_eq_inner_normalCurvature_sub_shapeOperator
    hiso hU hp hX hY hξ hξ_norm hR_orth
  rw [codim_one_sphere_normal_eq n p (hξ_norm p hp), codim_one_sphere_normal_eq n p hR_orth,
    immersionShapeOperator_smul, immersionShapeOperator_smul,
    immersionShapeOperator_sphereOutwardNormal] at hric
  simp only [curvatureTensor_leviCivitaConnection_model_space, LinearMap.zero_apply,
    inner_zero_left, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply, smul_neg,
    sub_neg_eq_add] at hric
  have hcomm : - -(inner ℝ (sphereOutwardNormal n p) (ξ p) •
      (inner ℝ (sphereOutwardNormal n p) Rnorm • X p)) +
      -(inner ℝ (sphereOutwardNormal n p) Rnorm •
      (inner ℝ (sphereOutwardNormal n p) (ξ p) • X p)) = 0 := by module
  rw [hcomm, inner_zero_left, sub_zero] at hric
  exact inner_self_eq_zero.mp (by
    rw [← codim_one_sphere_normal_eq n p hR_orth] at hric; exact hric.symm)

/-- **Complete round-sphere WGCR witness (`n ≥ 2`)**: packages shape operator, mean curvature
vector, constant sectional curvature `1`, parallel second fundamental form, and flat normal
bundle for `S^n ↪ ℝ^{n+1}`. -/
private theorem sphereSubmanifold_gauss_codazzi_ricci_witness {n : ℕ} (hn : 2 ≤ n)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    immersionShapeOperator (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereInclusionMap n) p (sphereOutwardNormal n p) = -LinearMap.id ∧
      meanCurvatureVector (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (sphereInclusionMap n) p = -sphereOutwardNormal n p ∧
      ((leviCivitaConnection (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
        |>.HasConstantSectionalCurvature (isMetricCompatible_leviCivitaConnection (𝓡 n)) 1) ∧
      (∀ (X Y Z : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          TangentSpace (𝓡 n) y),
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 n) _)) →
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Z y⟩ : TangentBundle (𝓡 n) _)) →
        covDerivSecondFundamentalForm (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (sphereInclusionMap n) X Y Z p = 0) ∧
      (∀ (X Y : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          TangentSpace (𝓡 n) y),
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle (𝓡 n) _)) →
        ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 n) _)) →
        normalCurvature (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (sphereInclusionMap n) X Y (sphereOutwardNormal n) p = 0) :=
  ⟨immersionShapeOperator_sphereOutwardNormal n p, meanCurvatureVector_sphere (by omega) p,
   TauCeti.hasConstantSectionalCurvature_sphere,
   fun X _ _ hY hZ ↦ covDerivSecondFundamentalForm_sphere_eq_zero n isOpen_univ (mem_univ p) X
     hY.contMDiffOn hZ.contMDiffOn,
   fun _ _ hX hY ↦ normalCurvature_sphere_eq_zero n isOpen_univ (mem_univ p) hX.contMDiffOn
     hY.contMDiffOn (contMDiff_sphereOutwardNormal n).contMDiffOn
     fun y _ ↦ sphereOutwardNormal_mem_orthogonal n y⟩

end SphereWitness

end PaperLib.RiemannianGeometry

end
