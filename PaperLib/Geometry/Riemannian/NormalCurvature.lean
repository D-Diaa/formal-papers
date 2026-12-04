/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Normal Curvature Operator, the Submanifold Ricci Equation, and Conformal Invariance

Riemannian submanifold theory for the normal curvature operator of $\nabla^\perp$ along smooth maps
and isometric immersions $\varphi : M \to N$, normal projection of ambient curvature and the Ricci
equation, skew-adjointness, flat normal connections (including automatic flatness in codimension at
most one), conformal invariance under $(g_M, g_N) \mapsto ((s \circ \varphi) g_M, s g_N)$, and the
round unit circle witness $S^1 \hookrightarrow \mathbb{R}^2$.

## Main declarations

- `TauCeti.Manifold.normalCurvatureOperator`, `TauCeti.Manifold.normalCurvatureOperator_def`,
  `TauCeti.Manifold.normalCurvatureOperator_mem_orthogonal`,
  `TauCeti.Manifold.normalCurvatureOperator_swap`, `TauCeti.Manifold.normalCurvatureOperator_self`
- `TauCeti.Manifold.starProjection_curvatureTensor_normal_eq`,
  `TauCeti.Manifold.inner_curvatureTensor_normal_eq_ricci`, `TauCeti.Manifold.ricci_equation`
- `TauCeti.Manifold.inner_normalCurvatureOperator_swap`,
  `TauCeti.Manifold.inner_normalCurvatureOperator_self`,
  `TauCeti.Manifold.IsFlatNormalConnection`, `TauCeti.Manifold.isFlatNormalConnection_def`,
  `TauCeti.Manifold.isFlatNormalConnection_iff`,
  `TauCeti.Manifold.isFlatNormalConnection_iff_inner_eq_zero`,
  `TauCeti.Manifold.isFlatNormalConnection_of_codim_le_one`
- `TauCeti.Manifold.domainRescaleMetric`, `TauCeti.Manifold.codomainRescaleMetric`,
  `TauCeti.Manifold.withMetricRescaleMap`, `TauCeti.Manifold.withMetricRescaleMap_def`,
  `TauCeti.Manifold.toWithMetricRescaleTangent`, `TauCeti.Manifold.withMetricRescaleSection`,
  `TauCeti.Manifold.isIsometricImmersion_withMetric_rescale`,
  `TauCeti.Manifold.normalCovDeriv_withMetric_rescale`,
  `TauCeti.Manifold.normalCurvatureOperator_withMetric_rescale`,
  `TauCeti.Manifold.isFlatNormalConnection_withMetric_rescale_iff`
- `TauCeti.Manifold.unitCircleInclusion`, `TauCeti.Manifold.unitCircleInclusion_def`,
  `TauCeti.Manifold.isIsometricImmersion_unitCircleInclusion`,
  `TauCeti.Manifold.isFlatNormalConnection_unitCircleInclusion`,
  `TauCeti.Manifold.isFlatNormalConnection_unitCircleInclusion_rescale`
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Normal curvature operator, Ricci equation, and flat normal connections -/

section NormalCurvatureAndRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The **normal curvature operator** $R^\perp(X, Y) V(x) = \nabla^\perp_{X_x}(\nabla^\perp_Y V) -
\nabla^\perp_{Y_x}(\nabla^\perp_X V) - \nabla^\perp_{[X, Y]_x} V$ along $\varphi : M \to N$. -/
def normalCurvatureOperator (φ : C^∞⟮I, M; J, N⟯) (X Y : Π y : M, TangentSpace I y)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) : TangentSpace J (φ x) :=
  normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y y)) x (X x) -
    normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (X y)) x (Y x) -
    normalCovDeriv I J φ V x (mlieBracket I X Y x)

variable {I J}

/-- Definitional unfolding of `normalCurvatureOperator`. -/
theorem normalCurvatureOperator_def (φ : C^∞⟮I, M; J, N⟯) (X Y : Π y : M, TangentSpace I y)
    (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvatureOperator I J φ X Y V x =
      normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (Y y)) x (X x) -
        normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (X y)) x (Y x) -
        normalCovDeriv I J φ V x (mlieBracket I X Y x) := by rfl

/-- The normal curvature operator takes values in $(d\varphi_x(T_x M))^\perp$. -/
theorem normalCurvatureOperator_mem_orthogonal (φ : C^∞⟮I, M; J, N⟯)
    (X Y : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvatureOperator I J φ X Y V x ∈
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
  Submodule.sub_mem _ (Submodule.sub_mem _ (normalCovDeriv_mem_orthogonal _ _ _ _)
    (normalCovDeriv_mem_orthogonal _ _ _ _)) (normalCovDeriv_mem_orthogonal _ _ _ _)

@[simp]
theorem inner_normalCurvatureOperator_mfderiv_eq_zero (φ : C^∞⟮I, M; J, N⟯)
    (X Y : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (φ y)) (x : M)
    (w : TangentSpace I x) :
    inner ℝ (normalCurvatureOperator I J φ X Y V x) (mfderiv I J φ x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (normalCurvatureOperator_mem_orthogonal φ X Y V x)

/-- Skew-symmetry of `normalCurvatureOperator` in $(X, Y)$. -/
theorem normalCurvatureOperator_swap (φ : C^∞⟮I, M; J, N⟯)
    (X Y : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvatureOperator I J φ X Y V x = -normalCurvatureOperator I J φ Y X V x := by
  have hneg (u : TangentSpace I x) :
      normalCovDeriv I J φ V x (-u) = -normalCovDeriv I J φ V x u := by
    rw [← neg_one_smul ℝ u, normalCovDeriv_smul_dir, neg_one_smul]
  rw [normalCurvatureOperator_def, normalCurvatureOperator_def,
    mlieBracket_swap_apply (V := X) (W := Y), hneg]; abel

/-- `normalCurvatureOperator` vanishes when its two tangent vector-field arguments coincide. -/
@[simp]
theorem normalCurvatureOperator_self (φ : C^∞⟮I, M; J, N⟯)
    (X : Π y : M, TangentSpace I y) (V : Π y : M, TangentSpace J (φ y)) (x : M) :
    normalCurvatureOperator I J φ X X V x = 0 := by
  rw [normalCurvatureOperator_def]; simp

variable (I J) [IsManifold I ∞ M]

/-- A smooth map $\varphi : M \to N$ has **flat normal connection** if $R^\perp(X, Y) V \equiv 0$
on all smooth vector fields $X, Y$ on $M$ and all smooth normal sections $V$ of $\varphi^* TN$. -/
def IsFlatNormalConnection (φ : C^∞⟮I, M; J, N⟯) : Prop :=
  ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ∀ ⦃V : Π y : M, TangentSpace J (φ y)⦄,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) →
      (∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
      ∀ x : M, normalCurvatureOperator I J φ X Y V x = 0

variable {I J}

/-- Definitional unfolding of `IsFlatNormalConnection`. -/
theorem isFlatNormalConnection_def (φ : C^∞⟮I, M; J, N⟯) :
    IsFlatNormalConnection I J φ ↔
      ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        ∀ ⦃V : Π y : M, TangentSpace J (φ y)⦄,
          ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
            (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
              (V y)) →
          (∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
          ∀ x : M, normalCurvatureOperator I J φ X Y V x = 0 := by rfl

@[simp, grind =]
theorem isFlatNormalConnection_iff {φ : C^∞⟮I, M; J, N⟯} :
    IsFlatNormalConnection I J φ ↔
      ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        ∀ ⦃V : Π y : M, TangentSpace J (φ y)⦄,
          ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
            (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
              (V y)) →
          (∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
          ∀ x : M, normalCurvatureOperator I J φ X Y V x = 0 := by rfl

/-- Inner-product characterization of a flat normal connection against normal vectors. -/
theorem isFlatNormalConnection_iff_inner_eq_zero {φ : C^∞⟮I, M; J, N⟯} :
    IsFlatNormalConnection I J φ ↔
      ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        ∀ ⦃V : Π y : M, TangentSpace J (φ y)⦄,
          ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
            (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
              (V y)) →
          (∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) →
          ∀ (x : M) ⦃w : TangentSpace J (φ x)⦄,
            w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
            inner ℝ (normalCurvatureOperator I J φ X Y V x) w = 0 :=
  ⟨fun h _ _ hX hY _ hV hVn x _ _ ↦ by rw [h hX hY hV hVn x, inner_zero_left],
    fun h _ _ hX hY _ hV hVn x ↦ inner_self_eq_zero.mp
      (h hX hY hV hVn x (normalCurvatureOperator_mem_orthogonal φ _ _ _ x))⟩

variable [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space N]

/-- **Normal projection of ambient curvature on a smooth normal section**:
$(R^N_{\varphi(x)}(d\varphi_x X_x, d\varphi_x Y_x) V_x)^\perp = R^\perp(X, Y) V(x) -
(\mathrm{II}_\varphi(x)(X_x, A_{V_x} Y_x) - \mathrm{II}_\varphi(x)(Y_x, A_{V_x} X_x))$. -/
theorem starProjection_curvatureTensor_normal_eq
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) :
    (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
        ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x)) =
      normalCurvatureOperator I J φ X Y V x -
        (manifoldSecondFundamentalForm I J φ x (X x) (immersionShapeOperator I J φ x (V x) (Y x)) -
          manifoldSecondFundamentalForm I J φ x (Y x)
            (immersionShapeOperator I J φ x (V x) (X x))) := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  let cov := (leviCivitaConnection J N).pullback I φ
  let V' : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  let Kx := (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ
  have htor_free : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero I)
  have hcurv : (leviCivitaConnection J N).curvatureTensor (φ x)
        (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x) =
      pullbackSecondCovDeriv I J φ V x (X x) (Y x) -
        pullbackSecondCovDeriv I J φ V x (Y x) (X x) := by
    rw [← curvatureTensor_pullback_apply (leviCivitaConnection J N) φ x (X x) (Y x) (V' x),
      ← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree (leviCivitaConnection I M)
        htor_free hV x (X x) (Y x), pullbackSecondCovDeriv_def, pullbackSecondCovDeriv_def]; rfl
  have hproj (A B : Π y : M, TangentSpace I y) (hB : CMDiff[U] ∞ (T% B)) :
      Kx.starProjection (pullbackSecondCovDeriv I J φ V x (A x) (B x)) =
        (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (B y)) x (A x) -
            normalCovDeriv I J φ V x (leviCivitaConnection I M B x (A x))) -
          manifoldSecondFundamentalForm I J φ x (A x)
            (immersionShapeOperator I J φ x (V x) (B x)) := by
    have hraw := congrArg Kx.starProjection
      (secondCovariantDerivative_normal_eq_tangential_add_normal hφ hV hV_norm hU hx hB (A x))
    have htan0 : Kx.starProjection (mfderiv I J φ x
        ((leviCivitaConnection I M (fun y ↦ immersionShapeOperator I J φ y (V y) (B y)) x (A x) -
            immersionShapeOperator I J φ x (V x) (leviCivitaConnection I M B x (A x))) +
          immersionShapeOperator I J φ x (normalCovDeriv I J φ V x (B x)) (A x))) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
    rw [map_add, map_neg, htan0, neg_zero, zero_add, map_sub, map_sub,
      Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _),
      Submodule.starProjection_eq_self_iff.mpr (normalCovDeriv_mem_orthogonal _ _ _ _),
      Submodule.starProjection_eq_self_iff.mpr
        (manifoldSecondFundamentalForm_mem_orthogonal _ _ _ _)] at hraw
    exact hraw
  have htor : mlieBracket I X Y x =
      leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) :=
    (((torsion_eq_zero_iff _).mp (torsion_leviCivitaConnection_eq_zero I))
      (((hX x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))).symm
  have hbr : normalCovDeriv I J φ V x (mlieBracket I X Y x) =
      normalCovDeriv I J φ V x (leviCivitaConnection I M Y x (X x)) -
        normalCovDeriv I J φ V x (leviCivitaConnection I M X x (Y x)) := by
    rw [htor, sub_eq_add_neg, normalCovDeriv_add_dir,
      ← neg_one_smul ℝ (leviCivitaConnection I M X x (Y x)), normalCovDeriv_smul_dir,
      neg_one_smul, sub_eq_add_neg]
  change Kx.starProjection _ = _
  rw [hcurv, map_sub, hproj X Y hY, hproj Y X hX, normalCurvatureOperator_def, hbr]; abel

/-- **Local inner-product form of the submanifold Ricci equation**. -/
theorem inner_curvatureTensor_normal_eq_ricci
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) {X Y : Π y : M, TangentSpace I y} (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    {w : TangentSpace J (φ x)} (hw : w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x)) w =
      inner ℝ (normalCurvatureOperator I J φ X Y V x) w -
        inner ℝ (immersionShapeOperator I J φ x (V x) (immersionShapeOperator I J φ x w (X x)) -
          immersionShapeOperator I J φ x w (immersionShapeOperator I J φ x (V x) (X x))) (Y x) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  rw [← Submodule.starProjection_eq_self_iff.mpr hw,
    ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw,
    starProjection_curvatureTensor_normal_eq hφ hU hx hX hY hV hV_norm, inner_sub_left,
    inner_sub_left, ← inner_immersionShapeOperator_apply hφ2x w (X x) _,
    ← inner_immersionShapeOperator_comm hφ2x (V x) _ (Y x),
    manifoldSecondFundamentalForm_symm hφ2x (Y x) _,
    ← inner_immersionShapeOperator_apply hφ2x w _ (Y x), ← inner_sub_left]

/-- **Submanifold Ricci equation** for globally smooth tangent vector fields $X, Y$ and a smooth
normal section $V$ along a $C^\infty$ isometric immersion $\varphi : M \to N$. -/
theorem ricci_equation
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (x : M) {w : TangentSpace J (φ x)}
    (hw : w ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x)) w =
      inner ℝ (normalCurvatureOperator I J φ X Y V x) w -
        inner ℝ (immersionShapeOperator I J φ x (V x) (immersionShapeOperator I J φ x w (X x)) -
          immersionShapeOperator I J φ x w (immersionShapeOperator I J φ x (V x) (X x))) (Y x) :=
  inner_curvatureTensor_normal_eq_ricci hφ isOpen_univ (Set.mem_univ x) hX.contMDiffOn
    hY.contMDiffOn hV hV_norm hw

/-- **Skew-adjointness of the normal curvature operator** on smooth normal sections $V, W$. -/
theorem inner_normalCurvatureOperator_swap
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {V W : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)))
    (hW_norm : ∀ y, W y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) (x : M) :
    inner ℝ (normalCurvatureOperator I J φ X Y V x) (W x) =
      -inner ℝ (V x) (normalCurvatureOperator I J φ X Y W x) := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hVW := ricci_equation hφ hX hY hV hV_norm x (hW_norm x)
  have hWV := ricci_equation hφ hX hY hW hW_norm x (hV_norm x)
  have hskew := (isMetricCompatible_leviCivitaConnection J).inner_curvatureTensor_eq_neg (φ x)
    (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x) (W x)
  rw [real_inner_comm ((leviCivitaConnection J N).curvatureTensor _ _ _ _) (V x)] at hskew
  rw [real_inner_comm (normalCurvatureOperator I J φ X Y W x) (V x)]
  simp only [inner_sub_left] at hVW hWV; linarith

/-- Self-orthogonality $\langle R^\perp(X, Y) V(x), V(x) \rangle = 0$ on smooth normal sections. -/
theorem inner_normalCurvatureOperator_self
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) (x : M) :
    inner ℝ (normalCurvatureOperator I J φ X Y V x) (V x) = 0 := by
  have h := inner_normalCurvatureOperator_swap hφ hX hY hV hV_norm hV hV_norm x
  rw [real_inner_comm (normalCurvatureOperator I J φ X Y V x) (V x)] at h; linarith

/-- **Automatic flatness of the normal connection in codimension at most one**. -/
theorem isFlatNormalConnection_of_codim_le_one
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    (hcodim : Module.finrank ℝ F ≤ Module.finrank ℝ E + 1) : IsFlatNormalConnection I J φ := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [isFlatNormalConnection_iff_inner_eq_zero]
  intro X Y hX hY V hV hV_norm x w hw
  let Kx := LinearMap.range (mfderiv I J φ x).toLinearMap
  have hdim_tan : Module.finrank ℝ Kx = Module.finrank ℝ E := by
    rw [LinearMap.finrank_range_of_inj (hφ.mfderiv_injective x)]
    exact VectorBundle.finrank_eq ℝ E (TangentSpace I) x
  have hdim_amb := VectorBundle.finrank_eq ℝ F (TangentSpace J) (φ x)
  have hdim_orth : Module.finrank ℝ Kxᗮ ≤ 1 := by
    have := Submodule.finrank_add_finrank_orthogonal Kx; omega
  have hric := ricci_equation hφ hX hY hV hV_norm x hw
  by_cases hVx : V x = 0
  · rw [hVx, map_zero, inner_zero_left, immersionShapeOperator_zero] at hric
    simpa only [LinearMap.zero_apply, map_zero, sub_self, inner_zero_left, sub_zero] using hric.symm
  · have hVx_ne : (⟨V x, hV_norm x⟩ : Kxᗮ) ≠ 0 := fun h ↦ hVx (congrArg Subtype.val h)
    have htop : (ℝ ∙ (⟨V x, hV_norm x⟩ : Kxᗮ)) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have h1 : Module.finrank ℝ (ℝ ∙ (⟨V x, hV_norm x⟩ : Kxᗮ)) = 1 :=
        finrank_span_singleton hVx_ne
      have := Submodule.finrank_le (ℝ ∙ (⟨V x, hV_norm x⟩ : Kxᗮ)); omega
    obtain ⟨c, hc⟩ :=
      Submodule.mem_span_singleton.mp (show (⟨w, hw⟩ : Kxᗮ) ∈ _ by rw [htop]; trivial)
    have hcw : w = c • V x := (congrArg Subtype.val hc).symm
    have hskew := (isMetricCompatible_leviCivitaConnection J).inner_curvatureTensor_eq_neg (φ x)
      (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x) (V x)
    rw [real_inner_comm ((leviCivitaConnection J N).curvatureTensor _ _ _ _) (V x)] at hskew
    have hcurv0 : inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
        (mfderiv I J φ x (X x)) (mfderiv I J φ x (Y x)) (V x)) (V x) = 0 := by linarith
    rw [hcw, inner_smul_right, hcurv0, mul_zero, immersionShapeOperator_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, sub_self, inner_zero_left, sub_zero] at hric
    rw [hcw]; exact hric.symm

end NormalCurvatureAndRicci

/-! ### 2. Conformal invariance of normal curvature -/

section ConformalTransportAux

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private lemma isLocalRiemannianIsometry_ofWithMetric
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) :
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
    IsLocalRiemannianIsometry J J (WithMetric.ofWithMetric : WithMetric g → N) := by
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  refine ⟨WithMetric.contMDiff_ofWithMetric, fun y ↦ ?_,
    fun y a b ↦ (WithMetric.inner_def y a b).symm⟩
  rw [WithMetric.mfderiv_ofWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

private lemma isLocalRiemannianIsometry_toWithMetric
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y)) :
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
    IsLocalRiemannianIsometry J J (WithMetric.toWithMetric g : N → WithMetric g) := by
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  refine ⟨WithMetric.contMDiff_toWithMetric, fun y ↦ ?_, fun y a b ↦ ?_⟩
  · rw [WithMetric.mfderiv_toWithMetric]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl

private lemma leviCivitaConnection_withMetric_of_metric
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    {σ : Π z : N, TangentSpace J z} {z : N} (hσ : MDiffAt (T% σ) z) (w : TangentSpace J z) :
    leviCivitaConnection J (WithMetric g)
        (fun y' ↦ mfderiv J J (WithMetric.toWithMetric g) y'.ofWithMetric (σ y'.ofWithMetric))
        (WithMetric.toWithMetric g z) (mfderiv J J (WithMetric.toWithMetric g) z w) =
      mfderiv J J (WithMetric.toWithMetric g) z
        (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
            (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
          leviCivitaConnection J N σ z w) := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
  have hiso := isLocalRiemannianIsometry_ofWithMetric g
  have hmp : VectorField.mpullback J J (WithMetric.ofWithMetric : WithMetric g → N) σ =
      fun y' ↦ mfderiv J J (WithMetric.toWithMetric g) y'.ofWithMetric (σ y'.ofWithMetric) :=
    funext fun y' ↦ (hiso.mpullback_apply_eq_iff σ _).mpr
      (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric y'.ofWithMetric _).symm
  apply hiso.mfderiv_injective (WithMetric.toWithMetric g z)
  rw [← hmp, hiso.mfderiv_leviCivitaConnection_mpullback hσ,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

omit [IsManifold J ∞ N] in
private lemma lc_add_conformal_congr [IsManifold J 2 N] {s : N → ℝ}
    {σ : Π z : N, TangentSpace J z} {z : N} (w : TangentSpace J z)
    (r₁ r₂ : RiemannianBundle (fun y : N ↦ TangentSpace J y)) (hr : r₁ = r₂)
    (h₁ : let _ := r₁; IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y))
    (h₂ : let _ := r₂; IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)) :
    (let _ := r₁; let _ := h₁;
      leviCivitaConnection J N σ z w + conformalConnectionTensor J s z (σ z) w) =
    (let _ := r₂; let _ := h₂;
      leviCivitaConnection J N σ z w + conformalConnectionTensor J s z (σ z) w) := by
  subst hr; rfl

private lemma leviCivitaConnection_withMetric_rescale_of_bundle
    [hRB : RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    {σ : Π z : N, TangentSpace J z} {z : N} (hσ : MDiffAt (T% σ) z) (w : TangentSpace J z) :
    let gN' := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)).rescale s hs hs_pos;
    have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp);
    have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
    leviCivitaConnection J (WithMetric gN')
        (fun y' ↦ mfderiv J J (WithMetric.toWithMetric gN') y'.ofWithMetric (σ y'.ofWithMetric))
        (WithMetric.toWithMetric gN' z) (mfderiv J J (WithMetric.toWithMetric gN') z w) =
      mfderiv J J (WithMetric.toWithMetric gN') z
        (leviCivitaConnection J N σ z w + conformalConnectionTensor J s z (σ z) w) := by
  let gN := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
  intro gN'
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have hCRB1 : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgN : ({ g := gN.toRiemannianMetric } : RiemannianBundle (fun y : N ↦ TangentSpace J y)) =
      hRB := by
    have hin : ∀ y a b, gN.toRiemannianMetric.inner y a b = hRB.g.inner y a b := fun y a b ↦
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner (IB := J) (n := ∞)
        (F := F) (V := fun y : N ↦ TangentSpace J y) y a b
    cases hRB with | mk g0 =>
    cases g0; cases g1 : gN.toRiemannianMetric
    congr 1; congr 1; funext y; ext a b; have h := hin y a b; rwa [g1] at h
  refine (leviCivitaConnection_withMetric_of_metric gN' hσ w).trans
    (congrArg (mfderiv J J (WithMetric.toWithMetric gN') z) ?_)
  exact (gN.leviCivitaConnection_rescale_apply (by simp) hs hs_pos hσ w).trans
    (lc_add_conformal_congr w { g := gN.toRiemannianMetric } hRB hgN
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := { g := gN.toRiemannianMetric };
        (Bundle.instIsContMDiffRiemannianBundle gN).of_le (by simp)) hCRB1)

end ConformalTransportAux

section PullbackSumAux

variable {E H M F G N ι : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J]

private lemma pullback_apply_eq_sum (cov : CovariantDerivative J F (TangentSpace J : N → Type _))
    (φ : C^∞⟮I, M; J, N⟯) {V : Π y : M, TangentSpace J (φ y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    {c : ι → M → ℝ} (hc : ∀ i, MDifferentiableAt I 𝓘(ℝ) (c i) x)
    {σ : ι → Π z : N, TangentSpace J z}
    (hσ : ∀ i, MDifferentiableAt J J.tangent (T% (σ i)) (φ x))
    (hev : ∀ᶠ y in 𝓝 x, V y = ∑ i, c i y • σ i (φ y)) (u : TangentSpace I x) :
    cov.pullback I φ V x u =
      ∑ i, (c i x • cov (σ i) (φ x) (mfderiv I J φ x u) + mvfderiv I (c i) x u • σ i (φ x)) := by
  have hφ_md : MDifferentiableAt I J φ x := φ.contMDiff.mdifferentiableAt (by simp)
  let fr (i) : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := fun y ↦ σ i (φ y)
  have hfr (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (fr i y)) x :=
    (mdifferentiableAt_section (IB := I) (F := F) (s := fr i)).mpr
      (((mdifferentiableAt_section (IB := J) (F := F) (s := σ i)).mp (hσ i)).comp x hφ_md)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y ((∑ i, c i • fr i) y)) x := by
    simpa [Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • fr i) (s := Finset.univ) (fun i _ ↦ (hc i).smul_section (hfr i))
  refine (congrArg (fun L ↦ (L u : TangentSpace J (φ x)))
    (((cov.pullback I φ).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV hsum Filter.univ_mem
        (hev.mono fun y hy ↦ by rw [Finset.sum_apply]; exact hy)).trans
      ((covariantDerivative_sum (cov.pullback I φ).isCovariantDerivativeOnUniv (Set.mem_univ x)
        fun i _ ↦ (hc i).smul_section (hfr i)).trans
        (Finset.sum_congr rfl fun i _ ↦
          (cov.pullback I φ).isCovariantDerivativeOnUniv.leibniz (hfr i) (hc i))))).trans ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : (cov.pullback I φ (fr i) x u : TangentSpace J (φ x)) =
      cov (σ i) (φ x) (mfderiv I J φ x u) := pullback_comp_apply cov φ hφ_md (hσ i) u
  exact congrArg (· + mvfderiv I (c i) x u • σ i (φ x)) (congrArg (c i x • ·) hcomp)

end PullbackSumAux

section ConformalInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Conformally rescaled metric $(s \circ \varphi) g_M$ on the domain manifold $M$. -/
abbrev domainRescaleMetric (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).rescale
    (s ∘ φ) (hs.comp φ.contMDiff) (fun x ↦ hs_pos (φ x))

/-- Conformally rescaled metric $s g_N$ on the target manifold $N$. -/
abbrev codomainRescaleMetric (s : N → ℝ) (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)).rescale s hs hs_pos

/-- The smooth map between conformally rescaled metric-indexed copies induced by $\varphi : M \to N$
and $s : N \to (0, \infty)$, carrying $(s \circ \varphi) g_M$ and $s g_N$. -/
def withMetricRescaleMap (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    C^∞⟮I, WithMetric (domainRescaleMetric I J φ s hs hs_pos);
      J, WithMetric (codomainRescaleMetric J s hs hs_pos)⟯ :=
  ⟨fun x ↦ WithMetric.toWithMetric _ (φ x.ofWithMetric),
    WithMetric.contMDiff_toWithMetric.comp (φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric)⟩

/-- Transport a tangent vector in $T_{\varphi(x)} N$ to the fiber over `withMetricRescaleMap`. -/
def toWithMetricRescaleTangent (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M) (v : TangentSpace J (φ x)) :
    TangentSpace J (withMetricRescaleMap I J φ s hs hs_pos
      (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x)) :=
  mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos)) (φ x) v

/-- Transport a section $V$ of $\varphi^* TN$ along `withMetricRescaleMap`. -/
def withMetricRescaleSection (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (V : Π y : M, TangentSpace J (φ y))
    (y' : WithMetric (domainRescaleMetric I J φ s hs hs_pos)) :
    TangentSpace J (withMetricRescaleMap I J φ s hs hs_pos y') :=
  toWithMetricRescaleTangent I J φ s hs hs_pos y'.ofWithMetric (V y'.ofWithMetric)

variable {I J}

/-- Definitional unfolding of `withMetricRescaleMap`. -/
theorem withMetricRescaleMap_def (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    withMetricRescaleMap I J φ s hs hs_pos =
      ⟨fun x ↦ WithMetric.toWithMetric _ (φ x.ofWithMetric),
        WithMetric.contMDiff_toWithMetric.comp
          (φ.contMDiff.comp WithMetric.contMDiff_ofWithMetric)⟩ := by rfl

@[simp, grind =]
theorem withMetricRescaleMap_apply (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    (x : WithMetric (domainRescaleMetric I J φ s hs hs_pos)) :
    withMetricRescaleMap I J φ s hs hs_pos x =
      WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ x.ofWithMetric) := by rfl

/-- Definitional unfolding of `withMetricRescaleSection`. -/
theorem withMetricRescaleSection_def (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (V : Π y : M, TangentSpace J (φ y))
    (y' : WithMetric (domainRescaleMetric I J φ s hs hs_pos)) :
    withMetricRescaleSection I J φ s hs hs_pos V y' =
      toWithMetricRescaleTangent I J φ s hs hs_pos y'.ofWithMetric (V y'.ofWithMetric) := by rfl

/-- Definitional characterization of `toWithMetricRescaleTangent` via `toWithMetric`. -/
theorem toWithMetricRescaleTangent_def (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M) (v : TangentSpace J (φ x)) :
    (withMetricRescaleMap_apply φ s hs hs_pos _).symm ▸
        mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos)) (φ x) v =
      toWithMetricRescaleTangent I J φ s hs hs_pos x v := by rfl

private lemma toWithMetricRescaleTangent_sub (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M) (v w : TangentSpace J (φ x)) :
    toWithMetricRescaleTangent I J φ s hs hs_pos x (v - w) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x v -
        toWithMetricRescaleTangent I J φ s hs hs_pos x w :=
  map_sub (mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos)) (φ x)) v w

private lemma toWithMetricRescaleTangent_zero (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M) :
    toWithMetricRescaleTangent I J φ s hs hs_pos x 0 = 0 :=
  map_zero (mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos)) (φ x))

private lemma toWithMetricRescaleTangent_injective (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M) :
    Function.Injective (toWithMetricRescaleTangent I J φ s hs hs_pos x) := fun v w hvw ↦ by
  have h := congrArg (mfderiv J J WithMetric.ofWithMetric
    (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ x))) hvw
  change mfderiv J J WithMetric.ofWithMetric _ (mfderiv J J (WithMetric.toWithMetric _) (φ x) v) =
    mfderiv J J WithMetric.ofWithMetric _ (mfderiv J J (WithMetric.toWithMetric _) (φ x) w) at h
  rwa [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at h

private lemma mfderiv_withMetricRescaleMap_apply (φ : C^∞⟮I, M; J, N⟯) (s : N → ℝ)
    (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    (x : WithMetric (domainRescaleMetric I J φ s hs hs_pos)) (u : TangentSpace I x) :
    mfderiv I J (withMetricRescaleMap I J φ s hs hs_pos) x u =
      toWithMetricRescaleTangent I J φ s hs hs_pos x.ofWithMetric
        (mfderiv I J φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x u)) := by
  change mfderiv I J ((WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) ∘ φ) ∘
      WithMetric.ofWithMetric) x u =
    mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos)) (φ x.ofWithMetric)
      (mfderiv I J φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x u))
  rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
    mfderiv_comp x.ofWithMetric
      (WithMetric.hasMFDerivAt_toWithMetric
        (g := codomainRescaleMetric J s hs hs_pos) _).mdifferentiableAt
      (φ.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]

private lemma mdifferentiableAt_withMetricRescaleSection (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    {V : Π y : M, TangentSpace J (φ y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y' ↦ TotalSpace.mk' F
        (E := (withMetricRescaleMap I J φ s hs hs_pos : _ → _) *ᵖ (TangentSpace J : _ → Type _)) y'
        (withMetricRescaleSection I J φ s hs hs_pos V y'))
      (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x) := by
  let x' := WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x
  let V' : Π y' : WithMetric (domainRescaleMetric I J φ s hs hs_pos),
      ((withMetricRescaleMap I J φ s hs hs_pos : _ → _) *ᵖ (TangentSpace J : _ → Type _)) y' :=
    withMetricRescaleSection I J φ s hs hs_pos V
  rw [mdifferentiableAt_section (IB := I) (F := F) (s := V')]
  refine (((mdifferentiableAt_section (IB := I) (F := F)
    (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := V)).mp hV).comp x'
      (WithMetric.hasMFDerivAt_ofWithMetric x').mdifferentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ ?_)
  change (trivializationAt F (TangentSpace J)
      (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ x))
      ⟨WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ y'.ofWithMetric),
        mfderiv J J (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos))
          (φ y'.ofWithMetric) (V y'.ofWithMetric)⟩).2 =
    (trivializationAt F (TangentSpace J) (φ x) ⟨φ y'.ofWithMetric, V y'.ofWithMetric⟩).2
  rw [WithMetric.mfderiv_toWithMetric_apply]; exact WithMetric.trivializationAt_apply_snd _ _ _

private lemma contMDiff_withMetricRescaleSection_iff (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    (V : Π y : M, TangentSpace J (φ y)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y' ↦ TotalSpace.mk' F
          (E := (withMetricRescaleMap I J φ s hs hs_pos : _ → _) *ᵖ (TangentSpace J : _ → Type _))
          y' (withMetricRescaleSection I J φ s hs hs_pos V y')) ↔
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) := by
  let gM' := domainRescaleMetric I J φ s hs hs_pos
  let gN' := codomainRescaleMetric J s hs hs_pos
  let φ' := withMetricRescaleMap I J φ s hs hs_pos
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  let V' : Π y' : WithMetric gM', ((φ' : _ → _) *ᵖ (TangentSpace J : _ → Type _)) y' :=
    withMetricRescaleSection I J φ s hs hs_pos V
  let V₀ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
  refine (Bundle.Pullback.contMDiff_iff φ' φ'.contMDiff (q := fun y' ↦ TotalSpace.mk' F y' (V' y'))
    ).trans ((and_iff_right contMDiff_id).trans ((Iff.intro ?_ ?_).trans
      ((and_iff_right contMDiff_id).symm.trans
        (Bundle.Pullback.contMDiff_iff φ φ.contMDiff
          (q := fun y ↦ TotalSpace.mk' F y (V₀ y))).symm)))
  · intro h
    refine (((WithMetric.contMDiff_ofWithMetric (g := gN') (k := ∞ + 1)).contMDiff_tangentMap
      le_rfl).comp (h.comp (WithMetric.contMDiff_toWithMetric (g := gM')))).congr fun y ↦ ?_
    exact (congrArg (TotalSpace.mk' F (E := TangentSpace J) (φ y))
      (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (φ y) (V y))).symm
  · exact fun h ↦
      ((WithMetric.contMDiff_toWithMetric (g := gN') (k := ∞ + 1)).contMDiff_tangentMap
        le_rfl).comp (h.comp (WithMetric.contMDiff_ofWithMetric (g := gM')))

variable [FiniteDimensional ℝ F]

private lemma inner_toWithMetricRescaleTangent (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M)
    (v w : TangentSpace J (φ x)) :
    inner ℝ (toWithMetricRescaleTangent I J φ s hs hs_pos x v)
        (toWithMetricRescaleTangent I J φ s hs hs_pos x w) = s (φ x) * inner ℝ v w := by
  rw [WithMetric.inner_def]
  change (codomainRescaleMetric J s hs hs_pos).inner (φ x)
    (mfderiv J J WithMetric.ofWithMetric _ (mfderiv J J (WithMetric.toWithMetric _) (φ x) v))
    (mfderiv J J WithMetric.ofWithMetric _ (mfderiv J J (WithMetric.toWithMetric _) (φ x) w)) = _
  rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  simp only [ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

private lemma toWithMetricRescaleTangent_mem_orthogonal_iff (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M)
    (v : TangentSpace J (φ x)) :
    toWithMetricRescaleTangent I J φ s hs hs_pos x v ∈
        (LinearMap.range (mfderiv I J (withMetricRescaleMap I J φ s hs hs_pos)
          (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x)).toLinearMap)ᗮ ↔
      v ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ := by
  let x' := WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hu := hv (mfderiv I J (withMetricRescaleMap I J φ s hs hs_pos) x'
      (mfderiv I I (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos)) x u)) ⟨_, rfl⟩
    rw [mfderiv_withMetricRescaleMap_apply, WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      inner_toWithMetricRescaleTangent] at hu
    exact (mul_eq_zero.mp hu).resolve_left (hs_pos (φ x)).ne'
  · rintro _ ⟨u', rfl⟩
    change inner ℝ (mfderiv I J (withMetricRescaleMap I J φ s hs hs_pos) x' u')
      (toWithMetricRescaleTangent I J φ s hs hs_pos x v) = 0
    have hv0 : inner ℝ (mfderiv I J φ x (mfderiv I I WithMetric.ofWithMetric x' u')) v = 0 :=
      hv _ ⟨_, rfl⟩
    rw [mfderiv_withMetricRescaleMap_apply, WithMetric.ofWithMetric_toWithMetric,
      inner_toWithMetricRescaleTangent, hv0, mul_zero]

private lemma starProjection_orthogonal_withMetricRescaleMap (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) (x : M)
    (v : TangentSpace J (φ x)) :
    (LinearMap.range
        (mfderiv I J (withMetricRescaleMap I J φ s hs hs_pos)
          (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x)).toLinearMap
      )ᗮ.starProjection (toWithMetricRescaleTangent I J φ s hs hs_pos x v) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x
        ((LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection v) := by
  let Kx := LinearMap.range (mfderiv I J φ x).toLinearMap
  let p := Kxᗮ.starProjection v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w' hw' ↦ ?_
  · rw [toWithMetricRescaleTangent_mem_orthogonal_iff]
    exact Submodule.starProjection_apply_mem Kxᗮ v
  · let w : TangentSpace J (φ x) := mfderiv J J WithMetric.ofWithMetric
      (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ x)) w'
    have hw'eq : w' = toWithMetricRescaleTangent I J φ s hs hs_pos x w :=
      (WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric
        (withMetricRescaleMap I J φ s hs hs_pos _) w').symm
    have hw := (toWithMetricRescaleTangent_mem_orthogonal_iff φ hs hs_pos x w).mp (hw'eq ▸ hw')
    have hvp : v - p ∈ Kx := by
      rw [show v - p = Kx.starProjection v from
        (eq_sub_of_add_eq (Kx.starProjection_add_starProjection_orthogonal v)).symm]
      exact Submodule.starProjection_apply_mem Kx v
    rw [← toWithMetricRescaleTangent_sub, hw'eq, inner_toWithMetricRescaleTangent]
    exact mul_eq_zero_of_right (s (φ x)) (Submodule.inner_right_of_mem_orthogonal hvp hw)

private lemma pullbackCovDeriv_withMetric_rescale (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    {V : Π y : M, TangentSpace J (φ y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I J (withMetricRescaleMap I J φ s hs hs_pos)
        (withMetricRescaleSection I J φ s hs hs_pos V)
        (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x)
        (mfderiv I I (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos)) x u) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x
        (pullbackCovDeriv I J φ V x u +
          conformalConnectionTensor J s (φ x) (V x) (mfderiv I J φ x u)) := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by norm_cast)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let gM' := domainRescaleMetric I J φ s hs hs_pos
  let gN' := codomainRescaleMetric J s hs hs_pos
  let φ' := withMetricRescaleMap I J φ s hs hs_pos
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 F (TangentSpace J : WithMetric gN' → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let x' := WithMetric.toWithMetric gM' x
  let u' := mfderiv I I (WithMetric.toWithMetric gM') x u
  let e := trivializationAt F (TangentSpace J) (φ x)
  let b := Module.finBasis ℝ F
  have hxN : φ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (φ x)
  have hV_coord : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ e.continuousLinearMapAt ℝ (φ y) (V y)) x := by
    refine ((mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := V)).mp hV).congr_of_eventuallyEq ?_
    filter_upwards [φ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxN)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (V y)
  let c (i : Fin (Module.finrank ℝ F)) (y : M) : ℝ :=
    b.coord i (e.continuousLinearMapAt ℝ (φ y) (V y))
  have hc (i) : MDifferentiableAt I 𝓘(ℝ) (c i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hV_coord
  have hc' (i) : MDifferentiableAt I 𝓘(ℝ) (c i ∘ (WithMetric.ofWithMetric : WithMetric gM' → M))
      x' := (hc i).comp x' (WithMetric.hasMFDerivAt_ofWithMetric x').mdifferentiableAt
  let σ (i) : Π z : N, TangentSpace J z := e.localFrame b i
  have hσ (i) : MDifferentiableAt J J.tangent (T% (σ i)) (φ x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxN)
  let σ' (i) : Π z' : WithMetric gN', TangentSpace J z' :=
    fun z' ↦ mfderiv J J (WithMetric.toWithMetric gN') z'.ofWithMetric (σ i z'.ofWithMetric)
  have hσ' (i) : MDifferentiableAt J J.tangent (T% (σ' i)) (φ' x') := by
    have hiso := isLocalRiemannianIsometry_ofWithMetric gN'
    have hmp : VectorField.mpullback J J (WithMetric.ofWithMetric : WithMetric gN' → N) (σ i) =
        σ' i := by
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN'.toRiemannianMetric⟩
      exact funext fun y' ↦ (hiso.mpullback_apply_eq_iff (σ i) _).mpr
        (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric y'.ofWithMetric _).symm
    rw [← hmp]; let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨gN'.toRiemannianMetric⟩
    exact hiso.mdifferentiableAt_mpullback (hσ i)
  have hev : ∀ᶠ y in 𝓝 x, V y = ∑ i, c i y • σ i (φ y) := by
    filter_upwards [φ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxN)] with y hy
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (V y)
  have hev' : ∀ᶠ y' in 𝓝 x', withMetricRescaleSection I J φ s hs hs_pos V y' =
      ∑ i, (c i ∘ (WithMetric.ofWithMetric : WithMetric gM' → M)) y' • σ' i (φ' y') := by
    filter_upwards [WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds hev]
      with y' hy'
    change mfderiv J J (WithMetric.toWithMetric gN') (φ y'.ofWithMetric) (V y'.ofWithMetric) = _
    rw [hy', map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul
      (mfderiv J J (WithMetric.toWithMetric gN') (φ y'.ofWithMetric)) _ _
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def,
    pullback_apply_eq_sum (leviCivitaConnection J (WithMetric gN')) φ'
      (mdifferentiableAt_withMetricRescaleSection φ hs hs_pos hV) hc' hσ' hev' u',
    pullback_apply_eq_sum (leviCivitaConnection J N) φ hV hc hσ hev u]
  have hA : conformalConnectionTensor J s (φ x) (V x) (mfderiv I J φ x u) =
      ∑ i, c i x • conformalConnectionTensor J s (φ x) (σ i (φ x)) (mfderiv I J φ x u) := by
    conv_lhs => rw [hev.self_of_nhds, map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply]
  change ∑ i, _ = mfderiv J J (WithMetric.toWithMetric gN') (φ x) _
  rw [hA, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmf : mfderiv I J φ' x' u' =
      mfderiv J J (WithMetric.toWithMetric gN') (φ x) (mfderiv I J φ x u) := by
    rw [mfderiv_withMetricRescaleMap_apply, WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]; rfl
  have hlc := leviCivitaConnection_withMetric_rescale_of_bundle hs hs_pos (hσ i)
    (mfderiv I J φ x u)
  have hmvf : mvfderiv I (c i ∘ (WithMetric.ofWithMetric : WithMetric gM' → M)) x' u' =
      mvfderiv I (c i) x u := by
    rw [WithMetric.mvfderiv_comp_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
  change c i x • leviCivitaConnection J (WithMetric gN') (σ' i)
        (WithMetric.toWithMetric gN' (φ x)) (mfderiv I J φ' x' u') +
      mvfderiv I (c i ∘ (WithMetric.ofWithMetric : WithMetric gM' → M)) x' u' •
        mfderiv J J (WithMetric.toWithMetric gN') (φ x) (σ i (φ x)) = _
  rw [hmvf, hmf, hlc, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add]; abel

variable [FiniteDimensional ℝ E]

/-- **Conformal rescaling preserves isometric immersions**. -/
theorem isIsometricImmersion_withMetric_rescale
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    IsIsometricImmersion I J ∞ (withMetricRescaleMap I J φ s hs hs_pos) := by
  have himm : IsImmersion I J ∞ (withMetricRescaleMap I J φ s hs hs_pos) := by
    have h1 := TauCeti.isImmersion_comp_diffeomorph
      (WithMetric.diffeomorph (domainRescaleMetric I J φ s hs hs_pos) ∞) hφ.isImmersion
    have hfn : ((WithMetric.diffeomorph (codomainRescaleMetric J s hs hs_pos) ∞).symm ∘
        (φ ∘ WithMetric.diffeomorph (domainRescaleMetric I J φ s hs hs_pos) ∞)) =
        (withMetricRescaleMap I J φ s hs hs_pos : _ → _) := funext fun x ↦ by simp
    exact hfn ▸
      h1.comp_diffeomorph (WithMetric.diffeomorph (codomainRescaleMetric J s hs hs_pos) ∞).symm
  refine isIsometricImmersion_iff.mpr ⟨himm, fun x v w ↦ ?_⟩
  rw [mfderiv_withMetricRescaleMap_apply, mfderiv_withMetricRescaleMap_apply,
    inner_toWithMetricRescaleTangent, hφ.inner_mfderiv, WithMetric.inner_def]
  simp only [ContMDiffRiemannianMetric.rescale_inner, Function.comp_apply,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

/-- **Conformal transformation of the normal covariant derivative**: on a section $V$ differentiable
and normal at $x$, rescaling by $s > 0$ adds $\frac{ds(d\varphi_x u)}{2 s(\varphi(x))} V_x$. -/
theorem normalCovDeriv_withMetric_rescale (φ : C^∞⟮I, M; J, N⟯)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    {V : Π y : M, TangentSpace J (φ y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hV_norm : V x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) (u : TangentSpace I x) :
    normalCovDeriv I J (withMetricRescaleMap I J φ s hs hs_pos)
        (withMetricRescaleSection I J φ s hs hs_pos V)
        (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x)
        (mfderiv I I (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos)) x u) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x
        (normalCovDeriv I J φ V x u +
          ((2 * s (φ x))⁻¹ * mvfderiv J s (φ x) (mfderiv I J φ x u)) • V x) := by
  have horth0 : inner ℝ (V x) (mfderiv I J φ x u) = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) hV_norm
  have htan0 : (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (mfderiv I J φ x u) = 0 := Submodule.starProjection_orthogonal_apply_eq_zero ⟨u, rfl⟩
  rw [normalCovDeriv_def, pullbackCovDeriv_withMetric_rescale φ hs hs_pos hV u,
    starProjection_orthogonal_withMetricRescaleMap φ hs hs_pos x, map_add, ← normalCovDeriv_def,
    conformalConnectionTensor_apply, horth0, zero_smul, sub_zero, map_smul, map_add, map_smul,
    map_smul, htan0, smul_zero, add_zero, Submodule.starProjection_eq_self_iff.mpr hV_norm,
    smul_smul]

omit [FiniteDimensional ℝ F] in
private lemma contMDiff_starProjection_orthogonal_pullback
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {Z : Π y : M, TangentSpace J (φ y)}
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Z y))) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        ((LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ.starProjection (Z y))) := by
  classical
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀
  let bM := Module.finBasis ℝ E
  let E_fr (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hdφE (i) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (mfderiv I J φ y (E_fr i y))) eM.baseSet := by
    have htan := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
      (eM.contMDiffOn_orthonormalBasis bM i)
    exact fun y hy ↦ ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
      ⟨contMDiffAt_id, (htan y hy).contMDiffAt (eM.open_baseSet.mem_nhds hy)⟩).contMDiffWithinAt
  have hcoeff (i) : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y)) eM.baseSet :=
    ContMDiffOn.inner_bundle (IB := J) (n := ∞) (F := F) (E := fun y : N ↦ TangentSpace J y)
      ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn (hdφE i))
      ((Bundle.Pullback.contMDiff_lift φ φ.contMDiff).comp_contMDiffOn hZ.contMDiffOn)
  have hnhds := eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  refine ((hZ.contMDiffOn.sub_section (ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦
    (hcoeff i).smul_section (hdφE i))).contMDiffAt hnhds).congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  apply congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
  let Ky := LinearMap.range (mfderiv I J φ y).toLinearMap
  let b := eM.orthonormalBasis bM ⟨y, hy⟩
  have hKproj : Ky.starProjection (Z y) =
      ∑ i, inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y) • mfderiv I J φ y (E_fr i y) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ⟨E_fr i y, rfl⟩) ?_
    rintro _ ⟨w, rfl⟩
    have h1 : ∑ i ∈ Finset.univ, inner ℝ (inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y) •
        mfderiv I J φ y (E_fr i y)) (mfderiv I J φ y w) = inner ℝ (Z y) (mfderiv I J φ y w) := by
      have hterm (i) : inner ℝ (inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y) •
          mfderiv I J φ y (E_fr i y)) (mfderiv I J φ y w) =
          inner ℝ (Z y) (mfderiv I J φ y (inner ℝ (b i) w • b i)) := by
        have hEi : E_fr i y = b i := by simp only [E_fr, hy, ↓reduceDIte, b]
        rw [hEi, real_inner_smul_left, hφ.inner_mfderiv, map_smul, inner_smul_right,
          real_inner_comm (mfderiv I J φ y (b i)) (Z y), mul_comm]
      simp_rw [hterm]; rw [← inner_sum, ← map_sum (mfderiv I J φ y), ← (b.sum_repr' w).symm]
    rw [inner_sub_left, sum_inner]
    change inner ℝ (Z y) (mfderiv I J φ y w) -
      ∑ i, inner ℝ (inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y) •
        mfderiv I J φ y (E_fr i y)) (mfderiv I J φ y w) = 0
    rw [h1, sub_self]
  change Kyᗮ.starProjection (Z y) =
    Z y - ∑ i, inner ℝ (mfderiv I J φ y (E_fr i y)) (Z y) • mfderiv I J φ y (E_fr i y)
  rw [← hKproj]; exact eq_sub_of_add_eq' (Ky.starProjection_add_starProjection_orthogonal (Z y))

private lemma contMDiff_normalCovDeriv_apply_univ
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (normalCovDeriv I J φ V y (W y))) := by
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  refine (contMDiff_starProjection_orthogonal_pullback hφ
    (((leviCivitaConnection J N).pullback I φ).contMDiff_apply hW hV)).congr fun y ↦ ?_
  rw [normalCovDeriv_def, pullbackCovDeriv_def]

/-- **Exact conformal invariance of the normal curvature operator** under
$(g_M', g_N') = ((s \circ \varphi) g_M, s g_N)$ for $s > 0$. -/
theorem normalCurvatureOperator_withMetric_rescale
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ) (x : M) :
    normalCurvatureOperator I J (withMetricRescaleMap I J φ s hs hs_pos)
        (VectorField.mpullback I I WithMetric.ofWithMetric X)
        (VectorField.mpullback I I WithMetric.ofWithMetric Y)
        (withMetricRescaleSection I J φ s hs hs_pos V)
        (WithMetric.toWithMetric (domainRescaleMetric I J φ s hs hs_pos) x) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x (normalCurvatureOperator I J φ X Y V x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let gM' := domainRescaleMetric I J φ s hs hs_pos
  let φ' := withMetricRescaleMap I J φ s hs hs_pos
  let V' := withMetricRescaleSection I J φ s hs hs_pos V
  have hmp_eq (Z : Π y : M, TangentSpace I y) (y' : WithMetric gM') :
      VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) Z y' =
        mfderiv I I (WithMetric.toWithMetric gM') y'.ofWithMetric (Z y'.ofWithMetric) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
    exact ((isLocalRiemannianIsometry_ofWithMetric gM').mpullback_apply_eq_iff Z _).mpr
      (WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric y'.ofWithMetric _).symm
  let f : M → ℝ := s ∘ φ
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hs.comp φ.contMDiff
  have hf_ne (y : M) : f y ≠ 0 := (hs_pos (φ y)).ne'
  let α (Z : Π y : M, TangentSpace I y) (y : M) : ℝ := (2 * f y)⁻¹ * mvfderiv I f y (Z y)
  have hα_eq (Z : Π y : M, TangentSpace I y) (y : M) :
      (2 * s (φ y))⁻¹ * mvfderiv J s (φ y) (mfderiv I J φ y (Z y)) = α Z y := by
    rw [← mvfderiv_comp_apply y (hs.mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp)) (Z y)]; rfl
  have hα_smooth {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
      ContMDiff I 𝓘(ℝ) ∞ (α Z) :=
    ((contMDiff_const.mul hf).inv₀ fun y ↦ mul_ne_zero two_ne_zero (hf_ne y)).mul
      (hf.mvfderiv hZ (by simp))
  have hstep {A B : Π y : M, TangentSpace I y} (hB : CMDiff ∞ (T% B)) :
      normalCovDeriv I J φ'
          (fun y' ↦ normalCovDeriv I J φ' V' y'
            (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) B y'))
          (WithMetric.toWithMetric gM' x) (mfderiv I I (WithMetric.toWithMetric gM') x (A x)) =
        toWithMetricRescaleTangent I J φ s hs hs_pos x
          (normalCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (B y)) x (A x) +
            α B x • normalCovDeriv I J φ V x (A x) + α A x • normalCovDeriv I J φ V x (B x) +
            (mvfderiv I (α B) x (A x) + α A x * α B x) • V x) := by
    let W_B (y : M) : TangentSpace J (φ y) := normalCovDeriv I J φ V y (B y) + α B y • V y
    have hinner_eq : (fun y' : WithMetric gM' ↦ normalCovDeriv I J φ' V' y'
          (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) B y')) =
        withMetricRescaleSection I J φ s hs hs_pos W_B := by
      funext y'; rw [hmp_eq B y', withMetricRescaleSection_def]
      simpa only [WithMetric.toWithMetric_ofWithMetric, hα_eq B y'.ofWithMetric] using
        normalCovDeriv_withMetric_rescale φ hs hs_pos
          (hV.mdifferentiable (by simp) y'.ofWithMetric) (hV_norm y'.ofWithMetric)
          (B y'.ofWithMetric)
    have hNV_B := contMDiff_normalCovDeriv_apply_univ hφ hV hB
    have hWB_md : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (W_B y)) x := (hNV_B.add_section ((hα_smooth hB).smul_section hV)).mdifferentiable
      (by simp) x
    have hWB_norm : W_B x ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
      Submodule.add_mem _ (normalCovDeriv_mem_orthogonal _ _ _ _)
        (Submodule.smul_mem _ _ (hV_norm x))
    rw [hinner_eq, normalCovDeriv_withMetric_rescale φ hs hs_pos hWB_md hWB_norm (A x), hα_eq A x]
    let cov := (leviCivitaConnection J N).pullback I φ
    let s₁ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ normalCovDeriv I J φ V y (B y)
    let s₂ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := V
    have hclm : cov (s₁ + α B • s₂) x =
        cov s₁ x + (α B x • cov s₂ x + (mvfderiv I (α B) x).smulRight (s₂ x)) :=
      (cov.isCovariantDerivativeOnUniv.add (hNV_B.mdifferentiable (by simp) x)
        (((hα_smooth hB).mdifferentiable (by simp) x).smul_section
          (hV.mdifferentiable (by simp) x))).trans
        (congrArg (cov s₁ x + ·) (cov.isCovariantDerivativeOnUniv.leibniz
          (hV.mdifferentiable (by simp) x) ((hα_smooth hB).mdifferentiable (by simp) x)))
    have hcov_add : pullbackCovDeriv I J φ W_B x (A x) =
        pullbackCovDeriv I J φ (fun y ↦ normalCovDeriv I J φ V y (B y)) x (A x) +
          (α B x • pullbackCovDeriv I J φ V x (A x) + mvfderiv I (α B) x (A x) • V x) := by
      simp only [pullbackCovDeriv_def]
      exact congrArg (fun L ↦ (L (A x) : TangentSpace J (φ x))) hclm
    rw [normalCovDeriv_def, hcov_add, map_add, map_add, map_smul, map_smul,
      Submodule.starProjection_eq_self_iff.mpr (hV_norm x), ← normalCovDeriv_def,
      ← normalCovDeriv_def, smul_add]; congr 1; module
  have hXd := hX.mdifferentiable (by simp)
  have hYd := hY.mdifferentiable (by simp)
  have hbr_term : normalCovDeriv I J φ' V' (WithMetric.toWithMetric gM' x)
        (mlieBracket I (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) X)
          (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) Y)
          (WithMetric.toWithMetric gM' x)) =
      toWithMetricRescaleTangent I J φ s hs hs_pos x
        (normalCovDeriv I J φ V x (mlieBracket I X Y x) + α (mlieBracket I X Y) x • V x) := by
    rw [← mpullback_mlieBracket (hXd _) (hYd _)
        (WithMetric.contMDiff_ofWithMetric (g := gM') (k := ∞)).contMDiffAt (by simp),
      hmp_eq (mlieBracket I X Y), WithMetric.ofWithMetric_toWithMetric,
      normalCovDeriv_withMetric_rescale φ hs hs_pos (hV.mdifferentiable (by simp) x)
        (hV_norm x) (mlieBracket I X Y x), hα_eq (mlieBracket I X Y) x]
  have hα_div (Z : Π y : M, TangentSpace I y) :
      α Z = fun y ↦ (2 : ℝ)⁻¹ • (mvfderiv I f y (Z y) / f y) := by
    funext y; simp only [α, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]; ring
  have hclosed : mvfderiv I (α Y) x (X x) =
      mvfderiv I (α X) x (Y x) + α (mlieBracket I X Y) x := by
    have hdivY : MDiffAt (fun y ↦ mvfderiv I f y (Y y) / f y) x :=
      (TauCeti.mdifferentiableAt_mvfderiv_apply hf.contMDiffAt (by simp) (hYd x)).div
        (hf.mdifferentiableAt (by simp)) (hf_ne x)
    have hdivX : MDiffAt (fun y ↦ mvfderiv I f y (X y) / f y) x :=
      (TauCeti.mdifferentiableAt_mvfderiv_apply hf.contMDiffAt (by simp) (hXd x)).div
        (hf.mdifferentiableAt (by simp)) (hf_ne x)
    have hlog := TauCeti.mvfderiv_div_mvfderiv_sub_eq_mlieBracket hf.contMDiffAt (by simp)
      (hXd x) (hYd x) (hf_ne x)
    rw [hα_div Y, hα_div X, mvfderiv_const_smul (c := (2 : ℝ)⁻¹) hdivY,
      mvfderiv_const_smul (c := (2 : ℝ)⁻¹) hdivX]
    simp only [smul_apply, smul_eq_mul, α, div_eq_mul_inv, mul_inv_rev] at hlog ⊢; linarith
  rw [normalCurvatureOperator_def, normalCurvatureOperator_def, hmp_eq X, hmp_eq Y,
    WithMetric.ofWithMetric_toWithMetric, hstep hY, hstep hX, hbr_term,
    ← toWithMetricRescaleTangent_sub, ← toWithMetricRescaleTangent_sub]
  congr 1; rw [hclosed]; module

/-- **Conformal invariance of flat normal connections**: for a $C^\infty$ isometric immersion
$\varphi : (M, g_M) \to (N, g_N)$ and $s > 0$, $\varphi'$ has flat normal connection iff $\varphi$
does. -/
theorem isFlatNormalConnection_withMetric_rescale_iff
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {s : N → ℝ} (hs : ContMDiff J 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    IsFlatNormalConnection I J (withMetricRescaleMap I J φ s hs hs_pos) ↔
      IsFlatNormalConnection I J φ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let gM' := domainRescaleMetric I J φ s hs hs_pos
  let φ' := withMetricRescaleMap I J φ s hs hs_pos
  constructor
  · intro hflat' X Y hX hY V hV hV_norm x
    have hX' : ContMDiff I I.tangent ∞
        (T% (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) X)) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
      exact (isLocalRiemannianIsometry_ofWithMetric gM').contMDiff_mpullback hX
    have hY' : ContMDiff I I.tangent ∞
        (T% (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M) Y)) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
      exact (isLocalRiemannianIsometry_ofWithMetric gM').contMDiff_mpullback hY
    have hV' := (contMDiff_withMetricRescaleSection_iff φ hs hs_pos V).mpr hV
    have hV'_norm (y' : WithMetric gM') :
        withMetricRescaleSection I J φ s hs hs_pos V y' ∈
          (LinearMap.range (mfderiv I J φ' y').toLinearMap)ᗮ :=
      (toWithMetricRescaleTangent_mem_orthogonal_iff φ hs hs_pos y'.ofWithMetric _).mpr
        (hV_norm y'.ofWithMetric)
    exact toWithMetricRescaleTangent_injective φ s hs hs_pos x <|
      (normalCurvatureOperator_withMetric_rescale hφ hs hs_pos hX hY hV hV_norm x).symm.trans <|
        (hflat' hX' hY' hV' hV'_norm (WithMetric.toWithMetric gM' x)).trans
          (toWithMetricRescaleTangent_zero φ s hs hs_pos x).symm
  · intro hflat X' Y' hX' hY' V' hV' hV'_norm x'
    have hiso_symm := isLocalRiemannianIsometry_toWithMetric gM'
    let X := VectorField.mpullback I I (WithMetric.toWithMetric gM' : M → WithMetric gM') X'
    let Y := VectorField.mpullback I I (WithMetric.toWithMetric gM' : M → WithMetric gM') Y'
    have hX : ContMDiff I I.tangent ∞ (T% X) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
      exact hiso_symm.contMDiff_mpullback hX'
    have hY : ContMDiff I I.tangent ∞ (T% Y) := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
      exact hiso_symm.contMDiff_mpullback hY'
    have hmp_inv (Z' : Π y' : WithMetric gM', TangentSpace I y') :
        VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric gM' → M)
          (VectorField.mpullback I I (WithMetric.toWithMetric gM' : M → WithMetric gM') Z') =
            Z' := by
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM'.toRiemannianMetric⟩
      funext y'; rw [(isLocalRiemannianIsometry_ofWithMetric gM').mpullback_apply_eq_iff]
      exact (hiso_symm.mpullback_apply_eq_iff Z' _).mpr
        (WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric y' (Z' y')).symm
    let V (y : M) : TangentSpace J (φ y) := mfderiv J J WithMetric.ofWithMetric
      (WithMetric.toWithMetric (codomainRescaleMetric J s hs hs_pos) (φ y))
      (V' (WithMetric.toWithMetric gM' y))
    have hVV' : withMetricRescaleSection I J φ s hs hs_pos V = V' :=
      funext fun y' ↦ WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric (φ' y') (V' y')
    have hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) := by
      rw [← contMDiff_withMetricRescaleSection_iff φ hs hs_pos V, hVV']; exact hV'
    have hV_norm (y : M) : V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ := by
      rw [← toWithMetricRescaleTangent_mem_orthogonal_iff φ hs hs_pos y]
      change withMetricRescaleSection I J φ s hs hs_pos V (WithMetric.toWithMetric gM' y) ∈ _
      rw [hVV']; exact hV'_norm _
    have heq := normalCurvatureOperator_withMetric_rescale hφ hs hs_pos hX hY hV hV_norm
      x'.ofWithMetric
    rw [hmp_inv X', hmp_inv Y', hVV', WithMetric.toWithMetric_ofWithMetric,
      hflat hX hY hV hV_norm x'.ofWithMetric, toWithMetricRescaleTangent_zero] at heq
    exact heq

end ConformalInvariance

/-! ### 3. Concrete non-vacuity witnesses on the unit circle $S^1 \hookrightarrow \mathbb{R}^2$ -/

section Witnesses

local instance instFactFinrankEuclideanTwo :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instIsContMDiffRiemannianBundleSphereOne :
    IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

local instance instIsContMDiffRiemannianBundleEuclideanTwo :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

/-- The canonical smooth inclusion $S^1 \hookrightarrow \mathbb{R}^2$ of the round unit circle. -/
def unitCircleInclusion :
    C^∞⟮𝓡 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2)⟯ :=
  ⟨Subtype.val, (isIsometricEmbedding_coe_sphere_euclideanSpace 1).contMDiff.of_le le_top⟩

/-- Definitional unfolding of `unitCircleInclusion`. -/
theorem unitCircleInclusion_def :
    unitCircleInclusion =
      ⟨Subtype.val,
        (isIsometricEmbedding_coe_sphere_euclideanSpace 1).contMDiff.of_le le_top⟩ := by
  rfl

@[simp, grind =]
theorem unitCircleInclusion_apply (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    unitCircleInclusion x = (x : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- The inclusion $S^1 \hookrightarrow \mathbb{R}^2$ is a $C^\infty$ isometric immersion. -/
theorem isIsometricImmersion_unitCircleInclusion :
    IsIsometricImmersion (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ unitCircleInclusion :=
  (isIsometricEmbedding_coe_sphere_euclideanSpace 1).isIsometricImmersion.of_le le_top

/-- **Round unit circle witness**: $S^1 \hookrightarrow \mathbb{R}^2$ has flat normal connection. -/
theorem isFlatNormalConnection_unitCircleInclusion :
    IsFlatNormalConnection (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) unitCircleInclusion := by
  refine isFlatNormalConnection_of_codim_le_one isIsometricImmersion_unitCircleInclusion ?_
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

/-- **Conformally rescaled round circle witness**: for smooth $s : \mathbb{R}^2 \to (0, \infty)$,
the conformally rescaled inclusion of $S^1$ into $(\mathbb{R}^2, s g_{\mathbb{R}^2})$ has flat
normal connection. -/
theorem isFlatNormalConnection_unitCircleInclusion_rescale
    {s : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ s) (hs_pos : ∀ y, 0 < s y) :
    IsFlatNormalConnection (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (withMetricRescaleMap (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        unitCircleInclusion s hs hs_pos) :=
  (isFlatNormalConnection_withMetric_rescale_iff isIsometricImmersion_unitCircleInclusion
    hs hs_pos).mpr isFlatNormalConnection_unitCircleInclusion

end Witnesses

end TauCeti.Manifold
