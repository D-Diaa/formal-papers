/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SurfacePrincipalFrame
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Euclidean Surface Classification Predicates, Umbilic Rigidity, and Cylinder/Cone Models

Canonical extrinsic Euclidean surface classes (planes, spheres, circular cylinders, ruled
cylindrical surfaces, and conical surfaces), planar and totally umbilic rigidity theorems for
hypersurface immersions into Euclidean space, and concrete non-degenerate circular cylinder and
right circular cone manifold witnesses in `ℝ³` equipped with their induced Riemannian metrics.

## Main declarations

* `RiemannianSurface.IsPlanarSurfaceWithNormalOn`, `RiemannianSurface.IsPlanarSurfaceOn`,
  `RiemannianSurface.IsSphericalSurfaceCenteredAt`, `RiemannianSurface.IsSphericalSurfaceOn`,
  `RiemannianSurface.IsCircularCylinderWith`, `RiemannianSurface.IsCircularCylinderOn`,
  `RiemannianSurface.IsCylindricalSurfaceWith`, `RiemannianSurface.IsCylindricalSurfaceOn`,
  `RiemannianSurface.IsConicalSurfaceWith`, `RiemannianSurface.IsConicalSurfaceOn`:
  canonical Euclidean surface predicates with `@[simp]` `_iff` characterizations and `.mono`
  monotonicity lemmas.
* `RiemannianSurface.isPlanarSurfaceWithNormalOn_of_surfaceShapeOp_eq_zero`,
  `RiemannianSurface.isPlanarSurfaceOn_of_surfaceShapeOp_eq_zero`,
  `RiemannianSurface.totally_umbilic_const_principalCurvature`,
  `RiemannianSurface.totally_umbilic_rigidity`: planar and totally umbilic rigidity theorems via
  the Weingarten and Codazzi equations.
* `RiemannianSurface.CircularCylinder`, `RiemannianSurface.cylinderImmersion`,
  `RiemannianSurface.cylinderNormal`, `RiemannianSurface.surfaceMeanCurvature_circularCylinder`,
  `RiemannianSurface.surfaceGaussCurvature_circularCylinder`,
  `RiemannianSurface.isCircularCylinderWith_circularCylinder`,
  `RiemannianSurface.isCylindricalSurfaceWith_circularCylinder`,
  `RiemannianSurface.not_isPlanarSurfaceOn_circularCylinder`,
  `RiemannianSurface.not_isSphericalSurfaceOn_circularCylinder`: concrete circular cylinder witness.
* `RiemannianSurface.coneDomain`, `RiemannianSurface.RightCircularCone`,
  `RiemannianSurface.coneImmersion`, `RiemannianSurface.coneNormal`,
  `RiemannianSurface.surfaceGaussCurvature_rightCircularCone`,
  `RiemannianSurface.surfaceMeanCurvature_rightCircularCone`,
  `RiemannianSurface.isConicalSurfaceWith_rightCircularCone`,
  `RiemannianSurface.not_isPlanarSurfaceOn_rightCircularCone`,
  `RiemannianSurface.not_isSphericalSurfaceOn_rightCircularCone`,
  `RiemannianSurface.not_isCylindricalSurfaceOn_rightCircularCone`: concrete right circular cone
  witness.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace Isoparametric
open PaperLib.Geometry.Riemannian
open Manifold Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace RiemannianSurface

/-! ### 1. Canonical Euclidean surface predicates -/

section Predicates

section MetricPredicates

variable {M F : Type*} [NormedAddCommGroup F]

/-- `Φ : M → F` lies on an affine hyperplane in `F` with unit normal `n₀` over `U`. -/
def IsPlanarSurfaceWithNormalOn [InnerProductSpace ℝ F] (Φ : M → F) (U : Set M)
    (n₀ : F) : Prop :=
  ‖n₀‖ = 1 ∧ ∃ p₀ : F, ∀ y ∈ U, inner ℝ (Φ y - p₀) n₀ = 0

/-- `Φ : M → F` maps `U` into some affine hyperplane of `F`. -/
def IsPlanarSurfaceOn [InnerProductSpace ℝ F] (Φ : M → F) (U : Set M) : Prop :=
  ∃ n₀ : F, IsPlanarSurfaceWithNormalOn Φ U n₀

/-- `Φ : M → F` maps `U` into the sphere of radius `r > 0` centered at `c`. -/
def IsSphericalSurfaceCenteredAt (Φ : M → F) (U : Set M) (c : F) (r : ℝ) : Prop :=
  0 < r ∧ ∀ y ∈ U, ‖Φ y - c‖ = r

/-- `Φ : M → F` maps `U` into some sphere of positive radius in `F`. -/
def IsSphericalSurfaceOn (Φ : M → F) (U : Set M) : Prop :=
  ∃ c : F, ∃ r > 0, IsSphericalSurfaceCenteredAt Φ U c r

/-- `Φ : M → F` maps `U` into the circular cylinder of radius `r > 0` with axis through `p₀` in
unit direction `v`. -/
def IsCircularCylinderWith [InnerProductSpace ℝ F] (Φ : M → F) (U : Set M)
    (p₀ v : F) (r : ℝ) : Prop :=
  ‖v‖ = 1 ∧ 0 < r ∧ ∀ y ∈ U, ‖(Φ y - p₀) - inner ℝ (Φ y - p₀) v • v‖ = r

/-- `Φ : M → F` maps `U` into some circular cylinder of positive radius in `F`. -/
def IsCircularCylinderOn [InnerProductSpace ℝ F] (Φ : M → F) (U : Set M) : Prop :=
  ∃ p₀ v : F, ∃ r > 0, IsCircularCylinderWith Φ U p₀ v r

@[simp] theorem isPlanarSurfaceWithNormalOn_iff [InnerProductSpace ℝ F] {Φ : M → F} {U : Set M}
    {n₀ : F} : IsPlanarSurfaceWithNormalOn Φ U n₀ ↔
      ‖n₀‖ = 1 ∧ ∃ p₀ : F, ∀ y ∈ U, inner ℝ (Φ y - p₀) n₀ = 0 := by rfl

theorem IsPlanarSurfaceWithNormalOn.mono [InnerProductSpace ℝ F] {Φ : M → F} {U V : Set M}
    {n₀ : F} (h : IsPlanarSurfaceWithNormalOn Φ V n₀) (hUV : U ⊆ V) :
    IsPlanarSurfaceWithNormalOn Φ U n₀ := ⟨h.1, h.2.imp fun _ hp y hy ↦ hp y (hUV hy)⟩

theorem IsPlanarSurfaceWithNormalOn.neg [InnerProductSpace ℝ F] {Φ : M → F} {U : Set M}
    {n₀ : F} (h : IsPlanarSurfaceWithNormalOn Φ U n₀) :
    IsPlanarSurfaceWithNormalOn Φ U (-n₀) :=
  ⟨by simpa using h.1, h.2.imp fun _ hp y hy ↦ by simp [inner_neg_right, hp y hy]⟩

theorem IsPlanarSurfaceWithNormalOn.isPlanarSurfaceOn [InnerProductSpace ℝ F] {Φ : M → F}
    {U : Set M} {n₀ : F} (h : IsPlanarSurfaceWithNormalOn Φ U n₀) :
    IsPlanarSurfaceOn Φ U := ⟨n₀, h⟩

@[simp] theorem isPlanarSurfaceOn_iff [InnerProductSpace ℝ F] {Φ : M → F} {U : Set M} :
    IsPlanarSurfaceOn Φ U ↔ ∃ n₀ : F, IsPlanarSurfaceWithNormalOn Φ U n₀ := by rfl

theorem IsPlanarSurfaceOn.mono [InnerProductSpace ℝ F] {Φ : M → F} {U V : Set M}
    (h : IsPlanarSurfaceOn Φ V) (hUV : U ⊆ V) : IsPlanarSurfaceOn Φ U :=
  h.imp fun _ hn ↦ hn.mono hUV

@[simp] theorem isSphericalSurfaceCenteredAt_iff {Φ : M → F} {U : Set M} {c : F} {r : ℝ} :
    IsSphericalSurfaceCenteredAt Φ U c r ↔ 0 < r ∧ ∀ y ∈ U, ‖Φ y - c‖ = r := by rfl

theorem IsSphericalSurfaceCenteredAt.mono {Φ : M → F} {U V : Set M} {c : F} {r : ℝ}
    (h : IsSphericalSurfaceCenteredAt Φ V c r) (hUV : U ⊆ V) :
    IsSphericalSurfaceCenteredAt Φ U c r := ⟨h.1, fun y hy ↦ h.2 y (hUV hy)⟩

theorem IsSphericalSurfaceCenteredAt.isSphericalSurfaceOn {Φ : M → F} {U : Set M} {c : F}
    {r : ℝ} (h : IsSphericalSurfaceCenteredAt Φ U c r) : IsSphericalSurfaceOn Φ U :=
  ⟨c, r, h.1, h⟩

@[simp] theorem isSphericalSurfaceOn_iff {Φ : M → F} {U : Set M} :
    IsSphericalSurfaceOn Φ U ↔ ∃ c : F, ∃ r > 0, IsSphericalSurfaceCenteredAt Φ U c r := by rfl

theorem IsSphericalSurfaceOn.mono {Φ : M → F} {U V : Set M}
    (h : IsSphericalSurfaceOn Φ V) (hUV : U ⊆ V) : IsSphericalSurfaceOn Φ U :=
  let ⟨c, r, hr, hc⟩ := h; ⟨c, r, hr, hc.mono hUV⟩

@[simp] theorem isCircularCylinderWith_iff [InnerProductSpace ℝ F] {Φ : M → F} {U : Set M}
    {p₀ v : F} {r : ℝ} : IsCircularCylinderWith Φ U p₀ v r ↔
      ‖v‖ = 1 ∧ 0 < r ∧ ∀ y ∈ U, ‖(Φ y - p₀) - inner ℝ (Φ y - p₀) v • v‖ = r := by rfl

theorem IsCircularCylinderWith.mono [InnerProductSpace ℝ F] {Φ : M → F} {U V : Set M}
    {p₀ v : F} {r : ℝ} (h : IsCircularCylinderWith Φ V p₀ v r) (hUV : U ⊆ V) :
    IsCircularCylinderWith Φ U p₀ v r := ⟨h.1, h.2.1, fun y hy ↦ h.2.2 y (hUV hy)⟩

theorem IsCircularCylinderWith.isCircularCylinderOn [InnerProductSpace ℝ F] {Φ : M → F}
    {U : Set M} {p₀ v : F} {r : ℝ} (h : IsCircularCylinderWith Φ U p₀ v r) :
    IsCircularCylinderOn Φ U := ⟨p₀, v, r, h.2.1, h⟩

@[simp] theorem isCircularCylinderOn_iff [InnerProductSpace ℝ F] {Φ : M → F} {U : Set M} :
    IsCircularCylinderOn Φ U ↔
      ∃ p₀ v : F, ∃ r > 0, IsCircularCylinderWith Φ U p₀ v r := by rfl

theorem IsCircularCylinderOn.mono [InnerProductSpace ℝ F] {Φ : M → F} {U V : Set M}
    (h : IsCircularCylinderOn Φ V) (hUV : U ⊆ V) : IsCircularCylinderOn Φ U :=
  let ⟨p₀, v, r, hr, hc⟩ := h; ⟨p₀, v, r, hr, hc.mono hUV⟩

end MetricPredicates

section DifferentialPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Φ : M → F` is a **cylindrical surface** on `U` with unit ruling direction `v` if some
smooth tangent vector field `e` on `U` satisfies `dΦ_y(e(y)) = v` on `U`. -/
def IsCylindricalSurfaceWith (Φ : M → F) (U : Set M) (v : F) : Prop :=
  ‖v‖ = 1 ∧ ∃ e : Π y : M, TangentSpace I y,
    CMDiff[U] ∞ (T% e) ∧ ∀ y ∈ U, mvfderiv I Φ y (e y) = v

/-- `Φ : M → F` is a **cylindrical surface** on `U` for some unit ruling direction. -/
def IsCylindricalSurfaceOn (Φ : M → F) (U : Set M) : Prop :=
  ∃ v : F, IsCylindricalSurfaceWith I Φ U v

/-- `Φ : M → F` is a **conical surface** on `U` with vertex `q` if `Φ(y) ≠ q` on `U` and some
smooth tangent vector field `e` on `U` satisfies `dΦ_y(e(y)) = (Φ(y) - q) / ‖Φ(y) - q‖`. -/
def IsConicalSurfaceWith (Φ : M → F) (U : Set M) (q : F) : Prop :=
  (∀ y ∈ U, Φ y ≠ q) ∧ ∃ e : Π y : M, TangentSpace I y,
    CMDiff[U] ∞ (T% e) ∧ ∀ y ∈ U, mvfderiv I Φ y (e y) = (‖Φ y - q‖)⁻¹ • (Φ y - q)

/-- `Φ : M → F` is a **conical surface** on `U` with some vertex `q : F`. -/
def IsConicalSurfaceOn (Φ : M → F) (U : Set M) : Prop :=
  ∃ q : F, IsConicalSurfaceWith I Φ U q

variable {I}

@[simp] theorem isCylindricalSurfaceWith_iff {Φ : M → F} {U : Set M} {v : F} :
    IsCylindricalSurfaceWith I Φ U v ↔ ‖v‖ = 1 ∧ ∃ e : Π y : M, TangentSpace I y,
      CMDiff[U] ∞ (T% e) ∧ ∀ y ∈ U, mvfderiv I Φ y (e y) = v := by rfl

theorem IsCylindricalSurfaceWith.mono {Φ : M → F} {U V : Set M} {v : F}
    (h : IsCylindricalSurfaceWith I Φ V v) (hUV : U ⊆ V) :
    IsCylindricalSurfaceWith I Φ U v :=
  let ⟨hv, e, he, hmv⟩ := h; ⟨hv, e, he.mono hUV, fun y hy ↦ hmv y (hUV hy)⟩

theorem IsCylindricalSurfaceWith.isCylindricalSurfaceOn {Φ : M → F} {U : Set M} {v : F}
    (h : IsCylindricalSurfaceWith I Φ U v) : IsCylindricalSurfaceOn I Φ U := ⟨v, h⟩

@[simp] theorem isCylindricalSurfaceOn_iff {Φ : M → F} {U : Set M} :
    IsCylindricalSurfaceOn I Φ U ↔ ∃ v : F, IsCylindricalSurfaceWith I Φ U v := by rfl

theorem IsCylindricalSurfaceOn.mono {Φ : M → F} {U V : Set M}
    (h : IsCylindricalSurfaceOn I Φ V) (hUV : U ⊆ V) : IsCylindricalSurfaceOn I Φ U :=
  h.imp fun _ hv ↦ hv.mono hUV

@[simp] theorem isConicalSurfaceWith_iff {Φ : M → F} {U : Set M} {q : F} :
    IsConicalSurfaceWith I Φ U q ↔ (∀ y ∈ U, Φ y ≠ q) ∧ ∃ e : Π y : M, TangentSpace I y,
      CMDiff[U] ∞ (T% e) ∧ ∀ y ∈ U, mvfderiv I Φ y (e y) = (‖Φ y - q‖)⁻¹ • (Φ y - q) := by rfl

theorem IsConicalSurfaceWith.mono {Φ : M → F} {U V : Set M} {q : F}
    (h : IsConicalSurfaceWith I Φ V q) (hUV : U ⊆ V) :
    IsConicalSurfaceWith I Φ U q :=
  let ⟨hne, e, he, hmv⟩ := h; ⟨fun y hy ↦ hne y (hUV hy), e, he.mono hUV, fun y hy ↦ hmv y (hUV hy)⟩

theorem IsConicalSurfaceWith.isConicalSurfaceOn {Φ : M → F} {U : Set M} {q : F}
    (h : IsConicalSurfaceWith I Φ U q) : IsConicalSurfaceOn I Φ U := ⟨q, h⟩

@[simp] theorem isConicalSurfaceOn_iff {Φ : M → F} {U : Set M} :
    IsConicalSurfaceOn I Φ U ↔ ∃ q : F, IsConicalSurfaceWith I Φ U q := by rfl

theorem IsConicalSurfaceOn.mono {Φ : M → F} {U V : Set M}
    (h : IsConicalSurfaceOn I Φ V) (hUV : U ⊆ V) : IsConicalSurfaceOn I Φ U :=
  h.imp fun _ hq ↦ hq.mono hUV

end DifferentialPredicates

end Predicates

/-! ### 2. Planar and totally umbilic rigidity -/

section ConstancyHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma eqOn_const_of_mfderiv_eq_zero {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {f : M → F'} {U : Set M} (hU : IsOpen U) (hUp : IsPreconnected U)
    (hf : MDifferentiableOn I 𝓘(ℝ, F') f U)
    (hzero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F') f y = 0) {y₀ y : M} (hy₀ : y₀ ∈ U) (hy : y ∈ U) :
    f y = f y₀ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hloc : IsLocallyConstant (fun z : U ↦ f z) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
      continuousAt_subtype_val.eventually (hf.eventuallyEq_const_of_mfderiv_eq_zero hU hzero z.2)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUp
  exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y₀, hy₀⟩

end ConstancyHelper

section RigidityHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma unitNormal_ambient_norm_eq_one {Φ N : M → F}
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) (y : M) : ‖N y‖ = 1 :=
  (norm_tangentSpace_vectorSpace (x := Φ y) (v := _)).symm.trans (hN.norm_eq_one y)

private lemma mvfderiv_inner_sub_const_eq_zero {Φ : M → F}
    (hΦ : ContMDiff I 𝓘(ℝ, F) ∞ Φ) (p₀ n₀ : F) (y : M) (u : TangentSpace I y) :
    mvfderiv I (fun z ↦ inner ℝ (Φ z - p₀) n₀) y u = inner ℝ (mvfderiv I Φ y u) n₀ := by
  let L : F →L[ℝ] ℝ := (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).flip n₀
  have hΦ_sub : MDiffAt (fun z ↦ Φ z - p₀) y :=
    ((hΦ y).sub contMDiffAt_const).mdifferentiableAt (by simp)
  have hsub : mvfderiv I (fun z ↦ Φ z - p₀) y u = mvfderiv I Φ y u := by
    have hdiff : mvfderiv I (fun z ↦ Φ z - p₀) y =
        mvfderiv I Φ y - mvfderiv I (fun _ : M ↦ p₀) y :=
      mvfderiv_sub ((hΦ y).mdifferentiableAt (by simp)) mdifferentiableAt_const
    rw [hdiff, mvfderiv_const, sub_zero]
  rw [show (fun z ↦ inner ℝ (Φ z - p₀) n₀) = L ∘ (fun z ↦ Φ z - p₀) from rfl,
    L.mvfderiv_comp_apply hΦ_sub u, hsub]
  rfl

end RigidityHelpers

section Rigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Planar rigidity**: if `Φ : M → F` is a hypersurface immersion with smooth unit normal `N`
whose shape operator vanishes on an open preconnected set `U` containing `y₀`, then `N` is
constant on `U` and `Φ(U)` lies in the affine hyperplane through `Φ(y₀)` normal to `N(y₀)`. -/
theorem isPlanarSurfaceWithNormalOn_of_surfaceShapeOp_eq_zero {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) (hUp : IsPreconnected U) {y₀ : M} (hy₀ : y₀ ∈ U)
    (hS : ∀ y ∈ U, surfaceShapeOp I Φ N y = 0) :
    (∀ y ∈ U, N y = N y₀) ∧ IsPlanarSurfaceWithNormalOn Φ U (N y₀) := by
  have hΦc := hΦ.isIsometricImmersion.contMDiff
  have hNc : ContMDiff I 𝓘(ℝ, F) ∞ N := IsUnitNormalField.contMDiff_ambient hN hΦc.continuous
  have hN_zero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F) N y = 0 := fun y hy ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext u
    rw [mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN y u, hS y hy,
      LinearMap.zero_apply, map_zero, neg_zero, zero_apply]
  have hN_const : ∀ y ∈ U, N y = N y₀ := fun y hy ↦
    eqOn_const_of_mfderiv_eq_zero hU hUp (hNc.mdifferentiable (by simp)).mdifferentiableOn
      hN_zero hy₀ hy
  refine ⟨hN_const, unitNormal_ambient_norm_eq_one hN y₀, Φ y₀, fun y hy ↦ ?_⟩
  let g : M → ℝ := fun z ↦ inner ℝ (Φ z - Φ y₀) (N y₀)
  have hg_smooth : ContMDiff I 𝓘(ℝ) ∞ g :=
    ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).flip (N y₀)).contMDiff.comp (hΦc.sub contMDiff_const)
  have hg_zero : ∀ z ∈ U, mfderiv I 𝓘(ℝ) g z = 0 := fun z hz ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext u
    change mvfderiv I g z u = 0
    rw [mvfderiv_inner_sub_const_eq_zero hΦc (Φ y₀) (N y₀) z u, ← hN_const z hz,
      real_inner_comm, inner_unitNormal_mvfderiv_eq_zero hN z u]
  simpa [g] using eqOn_const_of_mfderiv_eq_zero hU hUp
    (hg_smooth.mdifferentiable (by simp)).mdifferentiableOn hg_zero hy₀ hy

/-- Corollary of `isPlanarSurfaceWithNormalOn_of_surfaceShapeOp_eq_zero`: vanishing of the shape
operator on an open preconnected set `U` implies `IsPlanarSurfaceOn Φ U`. -/
theorem isPlanarSurfaceOn_of_surfaceShapeOp_eq_zero {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {U : Set M} (hU : IsOpen U) (hUp : IsPreconnected U)
    (hS : ∀ y ∈ U, surfaceShapeOp I Φ N y = 0) : IsPlanarSurfaceOn Φ U := by
  by_cases hUne : U.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hUne
    exact (isPlanarSurfaceWithNormalOn_of_surfaceShapeOp_eq_zero hΦ hN hU hUp hy₀ hS).2
      |>.isPlanarSurfaceOn
  · have hpos : 0 < Module.finrank ℝ F := by rw [hΦ.finrank_eq_succ]; omega
    let b := stdOrthonormalBasis ℝ F
    exact ⟨b ⟨0, hpos⟩, b.orthonormal.1 ⟨0, hpos⟩, 0, fun y hy ↦ absurd ⟨y, hy⟩ hUne⟩

private lemma orthonormal_two_of_ne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) : Orthonormal ℝ ![a, b] :=
  ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hab | exact (real_inner_comm a b).trans hab⟩

private noncomputable def orthonormalBasisOfPair {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) : OrthonormalBasis (Fin 2) ℝ V :=
  (basisOfOrthonormalOfCardEqFinrank huv (by rw [Fintype.card_fin, hdim])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact huv)

private lemma repr_of_orthonormal_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hdim : Module.finrank ℝ V = 2)
    {u v : V} (huv : Orthonormal ℝ ![u, v]) (w : V) :
    w = inner ℝ w u • u + inner ℝ w v • v := by
  let b := orthonormalBasisOfPair hdim huv
  have h01 : b 0 = u ∧ b 1 = v := by simp [b, orthonormalBasisOfPair]
  conv_lhs => rw [← b.sum_repr' w, Fin.sum_univ_two]
  rw [h01.1, h01.2, real_inner_comm w u, real_inner_comm w v]

private lemma umbilic_factor_eq_half_meanCurvature (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} {y : M} {r : ℝ} (hr : surfaceShapeOp I Φ N y = r • LinearMap.id) :
    r = surfaceMeanCurvature I Φ N y / 2 := by
  have htr : surfaceMeanCurvature I Φ N y = r * 2 := by
    rw [surfaceMeanCurvature_def, hr, map_smul, LinearMap.trace_id,
      TauCeti.finrank_tangentSpace, hdim, smul_eq_mul]
    norm_num
  linarith

private lemma codazzi_umbilic_smul_sub {Φ N : M → F}
    (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ) (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N)
    {W : Set M} (hW : IsOpen W) {z : M} (hz : z ∈ W)
    {κ₀ : M → ℝ} (hκ₀ : ContMDiff I 𝓘(ℝ) ∞ κ₀)
    (hS : ∀ w ∈ W, surfaceShapeOp I Φ N w = κ₀ w • LinearMap.id)
    {A : Π w : M, TangentSpace I w} (hA : CMDiff[W] ∞ (T% A)) (v : TangentSpace I z) :
    leviCivitaConnection I M (fun w ↦ surfaceShapeOp I Φ N w (A w)) z v -
        surfaceShapeOp I Φ N z (leviCivitaConnection I M A z v) =
      mvfderiv I κ₀ z v • A z := by
  let Φm : C^∞⟮I, M; 𝓘(ℝ, F), F⟯ := ⟨Φ, hΦ.isIsometricImmersion.contMDiff⟩
  have hSA_cmd : CMDiff[W] ∞ (T% (fun w ↦ surfaceShapeOp I Φ N w (A w))) :=
    (contMDiffOn_immersionShapeOperator_apply hΦ.isIsometricImmersion hW
      (hN.contMDiff (φ := Φm)).contMDiffOn hA).congr fun w _ ↦ by
      simp only [surfaceShapeOp_def]; rfl
  have hSA_md : MDiffAt (T% (fun w ↦ surfaceShapeOp I Φ N w (A w))) z :=
    ((hSA_cmd z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  have hA_md : MDiffAt (T% A) z :=
    ((hA z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  have hκ₀_md : MDiffAt κ₀ z := (hκ₀ z).mdifferentiableAt (by simp)
  have heq : (fun w ↦ surfaceShapeOp I Φ N w (A w)) =ᶠ[𝓝 z] (κ₀ • A) := by
    filter_upwards [hW.mem_nhds hz] with w hw
    rw [hS w hw, LinearMap.smul_apply, LinearMap.id_apply]; rfl
  have hcongr := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hSA_md (hκ₀_md.smul_section hA_md) Filter.univ_mem heq
  have hleib := (leviCivitaConnection I M).covariantDerivative_smul_section_apply hκ₀_md hA_md v
  have hSz : surfaceShapeOp I Φ N z (leviCivitaConnection I M A z v) =
      κ₀ z • leviCivitaConnection I M A z v := by
    rw [hS z hz, LinearMap.smul_apply, LinearMap.id_apply]
  rw [DFunLike.congr_fun hcongr v, hleib, hSz, add_sub_cancel_left]

/-- **Constancy of the umbilic principal curvature**: on a `2`-dimensional hypersurface immersed
into Euclidean space, if `S_y = κ(y) Id` on an open preconnected set `U`, then `κ` is constant on
`U`. -/
theorem totally_umbilic_const_principalCurvature (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U)
    (hUp : IsPreconnected U) (κ : M → ℝ)
    (hκ : ∀ y ∈ U, surfaceShapeOp I Φ N y = κ y • LinearMap.id) :
    ∀ x ∈ U, ∀ y ∈ U, κ x = κ y := by
  let κ₀ : M → ℝ := fun z ↦ surfaceMeanCurvature I Φ N z / 2
  have hκ_eq : ∀ z ∈ U, κ z = κ₀ z := fun z hz ↦
    umbilic_factor_eq_half_meanCurvature hdim (hκ z hz)
  have hκ₀_smooth : ContMDiff I 𝓘(ℝ) ∞ κ₀ :=
    (contMDiff_surfaceMeanCurvature hdim hΦ hN).div_const 2
  have hκ₀_zero : ∀ z ∈ U, mfderiv I 𝓘(ℝ) κ₀ z = 0 := fun z hz ↦ by
    have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    obtain ⟨V, hV, hzV, u, huf, huo⟩ := TauCeti.exists_isLocalFrameOn_orthonormal (I := I)
      (F := E) (V := fun w : M ↦ TangentSpace I w) (n := ∞) z
    let W := U ∩ V
    have hW : IsOpen W := hU.inter hV
    have hzW : z ∈ W := ⟨hz, hzV⟩
    let idx := finCongr hdim.symm
    let X := u (idx 0)
    let Y := u (idx 1)
    have hX : CMDiff[W] ∞ (T% X) := (huf.contMDiffOn (idx 0)).mono Set.inter_subset_right
    have hY : CMDiff[W] ∞ (T% Y) := (huf.contMDiffOn (idx 1)).mono Set.inter_subset_right
    have hSW : ∀ w ∈ W, surfaceShapeOp I Φ N w = κ₀ w • LinearMap.id := fun w hw ↦ by
      rw [hκ w hw.1, hκ_eq w hw.1]
    have hcod := euclidean_codazzi_equation hΦ hN hW hzW hX hY
    rw [codazzi_umbilic_smul_sub hΦ hN hW hzW hκ₀_smooth hSW hY (X z),
      codazzi_umbilic_smul_sub hΦ hN hW hzW hκ₀_smooth hSW hX (Y z)] at hcod
    have hXnorm : ‖X z‖ = 1 := by simpa using (huo z hzV).1 (idx 0)
    have hYnorm : ‖Y z‖ = 1 := by simpa using (huo z hzV).1 (idx 1)
    have hXY : inner ℝ (X z) (Y z) = 0 :=
      (huo z hzV).2 (idx.injective.ne (by decide : (0 : Fin 2) ≠ 1))
    have hYX : inner ℝ (Y z) (X z) = 0 := (real_inner_comm _ _).trans hXY
    have hXz : mvfderiv I κ₀ z (X z) = 0 := by
      have hi := congrArg (fun w ↦ inner ℝ w (Y z)) hcod
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hYnorm,
        one_pow, mul_one, hXY, mul_zero] at hi
      exact hi
    have hYz : mvfderiv I κ₀ z (Y z) = 0 := by
      have hi := congrArg (fun w ↦ inner ℝ w (X z)) hcod
      rw [real_inner_smul_left, real_inner_smul_left, hYX, mul_zero,
        real_inner_self_eq_norm_sq, hXnorm, one_pow, mul_one] at hi
      exact hi.symm
    have horth := orthonormal_two_of_ne hXnorm hYnorm hXY
    rw [← TauCeti.mvfderiv_eq_zero_iff]; ext v
    rw [zero_apply, repr_of_orthonormal_two (by rw [TauCeti.finrank_tangentSpace, hdim]) horth v,
      map_add, map_smul, map_smul, hXz, hYz, smul_zero, smul_zero, add_zero]
  intro x hx y hy
  rw [hκ_eq x hx, hκ_eq y hy]
  exact eqOn_const_of_mfderiv_eq_zero hU hUp
    (hκ₀_smooth.mdifferentiable (by simp)).mdifferentiableOn hκ₀_zero hy hx

/-- **Totally umbilic surface rigidity**: on an open preconnected subset `U` of a `2`-dimensional
surface immersed in `F`, if every point of `U` is umbilic, then either `S ≡ 0` on `U` and `Φ(U)`
is planar, or `S ≡ κ₀ Id` (`κ₀ ≠ 0`) on `U` and `Φ(U)` lies on a sphere of radius `|κ₀|⁻¹`
centered at `c = Φ(y) + κ₀⁻¹ N(y)`. -/
theorem totally_umbilic_rigidity (hdim : Module.finrank ℝ E = 2)
    {Φ N : M → F} (hΦ : IsHypersurfaceImmersion I 𝓘(ℝ, F) Φ)
    (hN : IsUnitNormalField I 𝓘(ℝ, F) Φ N) {U : Set M} (hU : IsOpen U)
    (hUp : IsPreconnected U) (humb : ∀ y ∈ U, IsSurfaceUmbilicAt I Φ N y) :
    ((∀ y ∈ U, surfaceShapeOp I Φ N y = 0) ∧ IsPlanarSurfaceOn Φ U) ∨
      (∃ κ₀ ≠ 0, ∃ c : F, IsSphericalSurfaceCenteredAt Φ U c |κ₀|⁻¹ ∧
        (∀ y ∈ U, Φ y + κ₀⁻¹ • N y = c) ∧
        (∀ y ∈ U, surfaceShapeOp I Φ N y = κ₀ • LinearMap.id)) := by
  by_cases hUne : U.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hUne
    let κ : M → ℝ := fun y ↦ surfaceMeanCurvature I Φ N y / 2
    have hκ : ∀ y ∈ U, surfaceShapeOp I Φ N y = κ y • LinearMap.id := fun y hy ↦ by
      obtain ⟨r, hr⟩ := isSurfaceUmbilicAt_iff.mp (humb y hy)
      dsimp only [κ]; rwa [← umbilic_factor_eq_half_meanCurvature hdim hr]
    have hconst := totally_umbilic_const_principalCurvature hdim hΦ hN hU hUp κ hκ
    let κ₀ := κ y₀
    by_cases hκ₀ : κ₀ = 0
    · have hS0 : ∀ y ∈ U, surfaceShapeOp I Φ N y = 0 := fun y hy ↦ by
        rw [hκ y hy, hconst y hy y₀ hy₀, show κ y₀ = 0 from hκ₀, zero_smul]
      exact Or.inl ⟨hS0, isPlanarSurfaceOn_of_surfaceShapeOp_eq_zero hΦ hN hU hUp hS0⟩
    · have hΦc := hΦ.isIsometricImmersion.contMDiff
      have hNc := IsUnitNormalField.contMDiff_ambient hN hΦc.continuous
      have hNc_smul : ContMDiff I 𝓘(ℝ, F) ∞ (κ₀⁻¹ • N) :=
        (contMDiff_const (I' := 𝓘(ℝ)) (c := κ₀⁻¹)).smul hNc
      let g : M → F := fun y ↦ Φ y + κ₀⁻¹ • N y
      have hg_smooth : ContMDiff I 𝓘(ℝ, F) ∞ g := hΦc.add hNc_smul
      have hg_zero : ∀ y ∈ U, mfderiv I 𝓘(ℝ, F) g y = 0 := fun y hy ↦ by
        rw [← TauCeti.mvfderiv_eq_zero_iff]; ext u
        have hmvf : mvfderiv I g y = mvfderiv I Φ y + mvfderiv I (κ₀⁻¹ • N) y :=
          mvfderiv_add ((hΦc y).mdifferentiableAt (by simp))
            ((hNc_smul y).mdifferentiableAt (by simp))
        change (mvfderiv I g y) u = 0
        rw [hmvf, add_apply, TauCeti.mvfderiv_const_smul_field, smul_apply,
          mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN y u, hκ y hy, hconst y hy y₀ hy₀,
          LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_neg, smul_smul,
          inv_mul_cancel₀ hκ₀, one_smul, add_neg_cancel]
      have hg_const : ∀ y ∈ U, Φ y + κ₀⁻¹ • N y = Φ y₀ + κ₀⁻¹ • N y₀ := fun y hy ↦
        eqOn_const_of_mfderiv_eq_zero hU hUp
          (hg_smooth.mdifferentiable (by simp)).mdifferentiableOn hg_zero hy₀ hy
      refine Or.inr ⟨κ₀, hκ₀, Φ y₀ + κ₀⁻¹ • N y₀, ⟨inv_pos.mpr (abs_pos.mpr hκ₀), fun y hy ↦ ?_⟩,
        hg_const, fun y hy ↦ by rw [hκ y hy, hconst y hy y₀ hy₀]⟩
      have hsub : Φ y - (Φ y₀ + κ₀⁻¹ • N y₀) = -(κ₀⁻¹ • N y) := by
        rw [← hg_const y hy]; module
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        unitNormal_ambient_norm_eq_one hN y, mul_one]
  · refine Or.inl ⟨fun y hy ↦ absurd ⟨y, hy⟩ hUne, ?_⟩
    have hpos : 0 < Module.finrank ℝ F := by rw [hΦ.finrank_eq_succ, hdim]; decide
    let b := stdOrthonormalBasis ℝ F
    exact ⟨b ⟨0, hpos⟩, b.orthonormal.1 ⟨0, hpos⟩, 0, fun y hy ↦ absurd ⟨y, hy⟩ hUne⟩

end Rigidity

/-! ### 3. Concrete circular cylinder and right circular cone witnesses in `ℝ³` -/

section ConcreteModels

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

private lemma contMDiff_euc3 {f₀ f₁ f₂ : Euc[2] → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞
      (fun q : Euc[2] ↦ (!₂[f₀ q, f₁ q, f₂ q] : Euc[3])) := by
  rw [contMDiff_iff_contDiff]
  exact contDiff_piLp' 2 fun i ↦ by fin_cases i <;> assumption

private lemma mvfderiv_euc3 {f₀ f₁ f₂ : Euc[2] → ℝ} {p : Euc[2]}
    {df₀ df₁ df₂ : Euc[2] →L[ℝ] ℝ}
    (h₀ : HasFDerivAt f₀ df₀ p) (h₁ : HasFDerivAt f₁ df₁ p) (h₂ : HasFDerivAt f₂ df₂ p)
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (fun q : Euc[2] ↦ (!₂[f₀ q, f₁ q, f₂ q] : Euc[3])) p v =
      !₂[df₀ (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v),
        df₁ (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v),
        df₂ (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v)] := by
  have hpi : HasFDerivAt (fun q : Euc[2] ↦ ![f₀ q, f₁ q, f₂ q])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | ⟨0, _⟩ => df₀ | ⟨1, _⟩ => df₁ | ⟨2, _⟩ => df₂) p :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hfd := (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp p hpi
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  change fderiv ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
      fun q : Euc[2] ↦ ![f₀ q, f₁ q, f₂ q]) p
    (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) = _
  rw [hfd.fderiv]; ext i; fin_cases i <;> rfl

private lemma isUnitNormalField_of_euc_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Φ N : M → Euc[3]}
    (hΦc : ContMDiff I 𝓘(ℝ, Euc[3]) ∞ Φ) (hNc : ContMDiff I 𝓘(ℝ, Euc[3]) ∞ N)
    (hnorm : ∀ x, ‖N x‖ = 1)
    (horth : ∀ x (u : TangentSpace I x), inner ℝ (mvfderiv I Φ x u) (N x) = 0) :
    IsUnitNormalField I 𝓘(ℝ, Euc[3]) Φ N := by
  let Φm : C^∞⟮I, M; 𝓘(ℝ, Euc[3]), Euc[3]⟯ := ⟨Φ, hΦc⟩
  refine (isUnitNormalField_iff (φ := Φm)).mpr ⟨fun x ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · refine (contMDiffAt_section_iff (IB := I) (F := Euc[3])
      (E := (Φm : M → Euc[3]) *ᵖ (TangentSpace 𝓘(ℝ, Euc[3]) : Euc[3] → Type _))
      (s := fun y ↦ (NormedSpace.fromTangentSpace (Φm y)).symm (N y)) x).mpr ?_
    exact (hNc x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [trivializationAt, FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply]
      rfl)
  · change ‖(NormedSpace.fromTangentSpace (Φm x)).symm (N x)‖ = 1
    rw [norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]; exact hnorm x
  · change (NormedSpace.fromTangentSpace (Φm x)).symm (N x) ∈
      (LinearMap.range (mfderiv I 𝓘(ℝ, Euc[3]) Φm x).toLinearMap)ᗮ
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    change inner ℝ (mfderiv I 𝓘(ℝ, Euc[3]) Φm x u)
      ((NormedSpace.fromTangentSpace (Φm x)).symm (N x)) = 0
    rw [inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
      ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; exact horth x u

private lemma contMDiff_const_section_withMetric_euc
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace Euc[2] M₀] [IsManifold 𝓘(ℝ, Euc[2]) 1 M₀]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Euc[2]) ∞ Euc[2]
      (fun p : M₀ ↦ TangentSpace 𝓘(ℝ, Euc[2]) p))
    (htriv : ∀ α : M₀, ∀ᶠ y in 𝓝 α, ∀ v : Euc[2],
      (trivializationAt Euc[2] (TangentSpace 𝓘(ℝ, Euc[2])) α
        ⟨y, (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).symm v⟩).2 = v)
    (v₀ : Euc[2]) :
    ContMDiffOn 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[2]).tangent ∞
      (fun y : TauCeti.WithMetric g ↦
        TotalSpace.mk' Euc[2] y ((tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).symm v₀))
      Set.univ := by
  intro x _
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_section_iff (IB := 𝓘(ℝ, Euc[2])) (F := Euc[2])
    (E := TangentSpace 𝓘(ℝ, Euc[2]))
    (s := fun y : TauCeti.WithMetric g ↦
      (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).symm v₀) x).mpr ?_
  refine (contMDiffAt_const (c := v₀)).congr_of_eventuallyEq ?_
  filter_upwards [(WithMetric.continuous_ofWithMetric (g := g)).continuousAt.eventually
    (htriv x.ofWithMetric)] with y hy
  rw [WithMetric.trivializationAt_apply_snd x y]
  exact hy v₀

private lemma isIsometricImmersion_of_withMetric_induced
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace Euc[2] M₀] [IsManifold 𝓘(ℝ, Euc[2]) ∞ M₀]
    (f : M₀ → Euc[3]) (hf : ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ f)
    (hinj : ∀ p, Function.Injective (mvfderiv 𝓘(ℝ, Euc[2]) f p)) :
    let g := TauCeti.inducedRiemannianMetric (n := ∞) f (hf.of_le (by simp)) hinj
    IsIsometricImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞
      (f ∘ (WithMetric.ofWithMetric : TauCeti.WithMetric g → M₀)) := by
  intro g
  rw [PaperLib.Geometry.Riemannian.isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)]
  refine ⟨hf.comp WithMetric.contMDiff_ofWithMetric, fun p v w ↦ ?_⟩
  rw [PaperLib.Geometry.Riemannian.inner_mfderiv_eq_inner_mvfderiv, WithMetric.inner_def]
  dsimp only [g]
  rw [TauCeti.inducedRiemannianMetric_inner, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mvfderiv_comp_ofWithMetric_apply]

private lemma orthonormal_tangent_of_isIsometricImmersion {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc[2] M] [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ, Euc[2]) p)]
    {Φ : M → Euc[3]} (hΦ : IsIsometricImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ Φ)
    (p : M) {u v : TangentSpace 𝓘(ℝ, Euc[2]) p}
    (hu : ‖mvfderiv 𝓘(ℝ, Euc[2]) Φ p u‖ = 1) (hv : ‖mvfderiv 𝓘(ℝ, Euc[2]) Φ p v‖ = 1)
    (huv : inner ℝ (mvfderiv 𝓘(ℝ, Euc[2]) Φ p u) (mvfderiv 𝓘(ℝ, Euc[2]) Φ p v) = 0) :
    Orthonormal ℝ ![u, v] := by
  have hnorm (w : TangentSpace 𝓘(ℝ, Euc[2]) p) : ‖w‖ = ‖mvfderiv 𝓘(ℝ, Euc[2]) Φ p w‖ :=
    (hΦ.norm_mfderiv p w).symm.trans (norm_mfderiv_eq_norm_mvfderiv Φ p w)
  have hip : inner ℝ u v = 0 :=
    ((hΦ.inner_mfderiv p u v).symm.trans (inner_mfderiv_eq_inner_mvfderiv Φ p u v)).trans
      huv
  exact orthonormal_two_of_ne ((hnorm u).trans hu) ((hnorm v).trans hv) hip

private lemma surfaceShapeOp_apply_eq_of_mvfderiv_normal {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc[2] M] [T2Space M] [IsManifold 𝓘(ℝ, Euc[2]) ∞ M]
    [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ, Euc[2]) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Euc[2]) ∞ Euc[2] (fun p : M ↦ TangentSpace 𝓘(ℝ, Euc[2]) p)]
    {Φ N : M → Euc[3]} (hΦ : IsHypersurfaceImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) Φ)
    (hN : IsUnitNormalField 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) Φ N)
    {p : M} {u w : TangentSpace 𝓘(ℝ, Euc[2]) p}
    (hw : mvfderiv 𝓘(ℝ, Euc[2]) N p u = -mvfderiv 𝓘(ℝ, Euc[2]) Φ p w) :
    surfaceShapeOp 𝓘(ℝ, Euc[2]) Φ N p u = w := by
  have hwein := mvfderiv_unitNormal_eq_neg_surfaceShapeOp hΦ hN p u
  rw [hw, neg_inj, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hwein
  exact hΦ.isIsometricImmersion.mfderiv_injective p hwein.symm

/-! #### 3a. Circular cylinder of radius `r > 0` -/

section CircularCylinder

/-- Standard circular cylinder parametrization `p ↦ (r cos(p₀), r sin(p₀), p₁)` in `ℝ³`. -/
def cylinderParam (r : ℝ) (p : Euc[2]) : Euc[3] :=
  !₂[r * Real.cos (p 0), r * Real.sin (p 0), p 1]

theorem cylinderParam_def (r : ℝ) (p : Euc[2]) :
    cylinderParam r p = !₂[r * Real.cos (p 0), r * Real.sin (p 0), p 1] := by rfl

/-- The cylinder parametrization `cylinderParam r` is `C^∞`. -/
theorem contMDiff_cylinderParam (r : ℝ) :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ (cylinderParam r) :=
  contMDiff_euc3
    (contDiff_const.mul (Real.contDiff_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma mvfderiv_cylinderParam (r : ℝ) (p : Euc[2])
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (cylinderParam r) p v =
      !₂[(-r * Real.sin (p 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        (r * Real.cos (p 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1] := by
  have h := mvfderiv_euc3
    (((Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul r)
    (((Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul r)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt v
  change mvfderiv 𝓘(ℝ, Euc[2]) (cylinderParam r) p v = _ at h
  rw [h]; ext i; fin_cases i <;> simp <;> ring

/-- For `r > 0`, `cylinderParam r` is an immersion at every point of `Euc[2]`. -/
theorem injective_mvfderiv_cylinderParam {r : ℝ} (hr : 0 < r) (p : Euc[2]) :
    Function.Injective (mvfderiv 𝓘(ℝ, Euc[2]) (cylinderParam r) p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  let w := tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v
  have h0 := congrArg (fun u : Euc[3] ↦ u 0) hv
  have h1 := congrArg (fun u : Euc[3] ↦ u 1) hv
  have h2 := congrArg (fun u : Euc[3] ↦ u 2) hv
  rw [mvfderiv_cylinderParam] at h0 h1 h2
  simp only [Fin.isValue, Matrix.cons_val, PiLp.zero_apply] at h0 h1 h2
  have hv0 : w 0 = 0 := by
    have hsq : ((-r * Real.sin (p 0)) * w 0) ^ 2 + ((r * Real.cos (p 0)) * w 0) ^ 2 = 0 := by
      rw [h0, h1]; ring
    have hfac : (r * w 0) ^ 2 * (Real.sin (p 0) ^ 2 + Real.cos (p 0) ^ 2) = 0 := by linarith
    rw [Real.sin_sq_add_cos_sq, mul_one, sq_eq_zero_iff, mul_eq_zero] at hfac
    exact hfac.resolve_left hr.ne'
  refine (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).injective ?_
  ext i; fin_cases i
  · exact hv0
  · exact h2

/-- Induced Riemannian metric on `Euc[2]` from the circular cylinder parametrization of radius
`r > 0`. -/
def cylinderMetric {r : ℝ} (hr : 0 < r) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Euc[2]) ∞ Euc[2]
      (fun p : Euc[2] ↦ TangentSpace 𝓘(ℝ, Euc[2]) p) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (cylinderParam r)
    ((contMDiff_cylinderParam r).of_le (by simp)) (injective_mvfderiv_cylinderParam hr)

theorem cylinderMetric_def {r : ℝ} (hr : 0 < r) :
    cylinderMetric hr = TauCeti.inducedRiemannianMetric (n := ∞) (cylinderParam r)
      ((contMDiff_cylinderParam r).of_le (by simp)) (injective_mvfderiv_cylinderParam hr) := by
  rfl

/-- The Riemannian circular cylinder of radius `r > 0` in `ℝ³`, realized as `Euc[2]` with the
induced metric `cylinderMetric hr`. -/
abbrev CircularCylinder {r : ℝ} (hr : 0 < r) : Type := TauCeti.WithMetric (cylinderMetric hr)

/-- Every `CircularCylinder hr` is Hausdorff. -/
instance instT2SpaceCircularCylinder {r : ℝ} (hr : 0 < r) : T2Space (CircularCylinder hr) :=
  (WithMetric.homeomorph (cylinderMetric hr)).symm.t2Space

/-- Every `CircularCylinder hr` is nonempty. -/
instance instNonemptyCircularCylinder {r : ℝ} (hr : 0 < r) : Nonempty (CircularCylinder hr) :=
  ⟨WithMetric.toWithMetric (cylinderMetric hr) 0⟩

/-- Isometric cylinder immersion `CircularCylinder hr → Euc[3]`. -/
def cylinderImmersion {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) : Euc[3] :=
  cylinderParam r p.ofWithMetric

theorem cylinderImmersion_def {r : ℝ} (hr : 0 < r) :
    (cylinderImmersion hr) = cylinderParam r ∘ WithMetric.ofWithMetric := by rfl

@[simp] theorem cylinderImmersion_toWithMetric {r : ℝ} (hr : 0 < r) (p : Euc[2]) :
    cylinderImmersion hr (WithMetric.toWithMetric (cylinderMetric hr) p) =
      cylinderParam r p := by rfl

private def cylinderAmbientNormal (p : Euc[2]) : Euc[3] :=
  !₂[Real.cos (p 0), Real.sin (p 0), 0]

private lemma contMDiff_cylinderAmbientNormal :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ cylinderAmbientNormal :=
  contMDiff_euc3
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    contDiff_const

private lemma mvfderiv_cylinderAmbientNormal (p : Euc[2])
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) cylinderAmbientNormal p v =
      !₂[(-Real.sin (p 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        Real.cos (p 0) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0, 0] := by
  have h := mvfderiv_euc3
    ((Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
    ((Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt)
    (hasFDerivAt_const 0 p) v
  change mvfderiv 𝓘(ℝ, Euc[2]) cylinderAmbientNormal p v = _ at h
  rw [h]; ext i; fin_cases i <;> simp

/-- Outward radial unit normal field along `cylinderImmersion hr`. -/
def cylinderNormal {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) : Euc[3] :=
  !₂[Real.cos (p.ofWithMetric 0), Real.sin (p.ofWithMetric 0), 0]

theorem cylinderNormal_def {r : ℝ} (hr : 0 < r) : (cylinderNormal hr) = fun p ↦
    !₂[Real.cos (p.ofWithMetric 0), Real.sin (p.ofWithMetric 0), 0] := by rfl

@[simp] theorem cylinderNormal_toWithMetric {r : ℝ} (hr : 0 < r) (p : Euc[2]) :
    cylinderNormal hr (WithMetric.toWithMetric (cylinderMetric hr) p) =
      !₂[Real.cos (p 0), Real.sin (p 0), 0] := by rfl

/-- Unit circumferential tangent vector `r⁻¹ • ∂_θ` on `CircularCylinder hr`. -/
def cylinderThetaVec {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    TangentSpace 𝓘(ℝ, Euc[2]) p :=
  (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[r⁻¹, 0]

theorem cylinderThetaVec_def {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    cylinderThetaVec hr p = (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[r⁻¹, 0] := by rfl

/-- Unit axial tangent vector `∂_z` on `CircularCylinder hr`. -/
def cylinderZVec {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    TangentSpace 𝓘(ℝ, Euc[2]) p :=
  (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[0, 1]

theorem cylinderZVec_def {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    cylinderZVec hr p = (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[0, 1] := by rfl

private lemma mvfderiv_cylinderImmersion_apply {r : ℝ} (hr : 0 < r)
    (p : CircularCylinder hr) (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) p v =
      !₂[(-r * Real.sin (p.ofWithMetric 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        (r * Real.cos (p.ofWithMetric 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1] := by
  rw [cylinderImmersion_def, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_cylinderParam,
    WithMetric.mfderiv_ofWithMetric_apply]; rfl

private lemma mvfderiv_cylinderNormal_apply {r : ℝ} (hr : 0 < r)
    (p : CircularCylinder hr) (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (cylinderNormal hr) p v =
      !₂[(-Real.sin (p.ofWithMetric 0)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0,
        Real.cos (p.ofWithMetric 0) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0, 0] := by
  have hN : cylinderNormal hr = cylinderAmbientNormal ∘ WithMetric.ofWithMetric := rfl
  rw [hN, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_cylinderAmbientNormal,
    WithMetric.mfderiv_ofWithMetric_apply]; rfl

/-- `cylinderImmersion hr` is a hypersurface immersion `CircularCylinder hr → Euc[3]`. -/
theorem isHypersurfaceImmersion_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsHypersurfaceImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) (cylinderImmersion hr) :=
  isHypersurfaceImmersion_iff.mpr
    ⟨isIsometricImmersion_of_withMetric_induced (cylinderParam r) (contMDiff_cylinderParam r)
      (injective_mvfderiv_cylinderParam hr), by simp⟩

/-- `cylinderNormal hr` is a smooth unit normal field along `cylinderImmersion hr`. -/
theorem isUnitNormalField_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsUnitNormalField 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) (cylinderImmersion hr) (cylinderNormal hr) := by
  have hN : cylinderNormal hr = cylinderAmbientNormal ∘ WithMetric.ofWithMetric := rfl
  refine isUnitNormalField_of_euc_smooth
    (isHypersurfaceImmersion_circularCylinder hr).isIsometricImmersion.contMDiff
    (hN ▸ contMDiff_cylinderAmbientNormal.comp WithMetric.contMDiff_ofWithMetric)
    (fun p ↦ ?_) (fun p u ↦ ?_)
  · rw [cylinderNormal_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Fin.isValue, Matrix.cons_val, Real.cos_sq_add_sin_sq]
  · rw [mvfderiv_cylinderImmersion_apply, cylinderNormal_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val, star_trivial]; ring

/-- `(cylinderThetaVec hr p, cylinderZVec hr p)` is an orthonormal tangent frame at `p`. -/
theorem orthonormal_circularCylinder_frame {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    Orthonormal ℝ ![cylinderThetaVec hr p, cylinderZVec hr p] := by
  refine orthonormal_tangent_of_isIsometricImmersion
    (isHypersurfaceImmersion_circularCylinder hr).isIsometricImmersion p ?_ ?_ ?_
  · rw [mvfderiv_cylinderImmersion_apply, cylinderThetaVec_def,
      ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show (-r * Real.sin (p.ofWithMetric 0)) * r⁻¹ = -Real.sin (p.ofWithMetric 0) by
        field_simp [hr.ne'],
      show (r * Real.cos (p.ofWithMetric 0)) * r⁻¹ = Real.cos (p.ofWithMetric 0) by
        field_simp [hr.ne'],
      neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · rw [mvfderiv_cylinderImmersion_apply, cylinderZVec_def,
      ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Fin.isValue, Matrix.cons_val]
  · rw [mvfderiv_cylinderImmersion_apply, mvfderiv_cylinderImmersion_apply, cylinderThetaVec_def,
      cylinderZVec_def, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp [Fin.isValue, Matrix.cons_val]

/-- `cylinderThetaVec hr p` is a principal eigenvector with eigenvalue `-1 / r`. -/
theorem surfaceShapeOp_circularCylinder_thetaVec {r : ℝ} (hr : 0 < r)
    (p : CircularCylinder hr) :
    surfaceShapeOp 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) (cylinderNormal hr) p
        (cylinderThetaVec hr p) =
      (-1 / r) • cylinderThetaVec hr p := by
  refine surfaceShapeOp_apply_eq_of_mvfderiv_normal
    (isHypersurfaceImmersion_circularCylinder hr) (isUnitNormalField_circularCylinder hr) ?_
  rw [mvfderiv_cylinderNormal_apply, map_smul, mvfderiv_cylinderImmersion_apply,
    cylinderThetaVec_def, ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [Fin.isValue, Matrix.cons_val] <;> field_simp [hr.ne']

/-- `cylinderZVec hr p` is a principal eigenvector with eigenvalue `0`. -/
theorem surfaceShapeOp_circularCylinder_zVec {r : ℝ} (hr : 0 < r) (p : CircularCylinder hr) :
    surfaceShapeOp 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) (cylinderNormal hr) p
        (cylinderZVec hr p) = 0 := by
  refine surfaceShapeOp_apply_eq_of_mvfderiv_normal
    (isHypersurfaceImmersion_circularCylinder hr) (isUnitNormalField_circularCylinder hr) ?_
  rw [mvfderiv_cylinderNormal_apply, map_zero, cylinderZVec_def,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [Fin.isValue, Matrix.cons_val]

/-- The circular cylinder of radius `r > 0` has constant mean curvature `-1 / r`. -/
theorem surfaceMeanCurvature_circularCylinder {r : ℝ} (hr : 0 < r)
    (p : CircularCylinder hr) :
    surfaceMeanCurvature 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) (cylinderNormal hr) p = -1 / r := by
  have horth := orthonormal_circularCylinder_frame hr p
  rw [surfaceMeanCurvature_eq_add_of_orthonormal (by simp) _ _ p horth,
    surfaceShapeOp_circularCylinder_thetaVec hr p, surfaceShapeOp_circularCylinder_zVec hr p,
    real_inner_smul_left, real_inner_self_eq_norm_sq,
    show ‖cylinderThetaVec hr p‖ = 1 by simpa using horth.1 0, inner_zero_left]
  ring

/-- The circular cylinder of radius `r > 0` has vanishing Gauss curvature. -/
theorem surfaceGaussCurvature_circularCylinder {r : ℝ} (hr : 0 < r)
    (p : CircularCylinder hr) :
    surfaceGaussCurvature 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) (cylinderNormal hr) p = 0 := by
  have horth := orthonormal_circularCylinder_frame hr p
  rw [surfaceGaussCurvature_eq_of_orthonormal (by simp) _ _ p horth,
    surfaceShapeOp_circularCylinder_zVec hr p, inner_zero_left, mul_zero, zero_sub,
    surfaceShapeOp_circularCylinder_thetaVec hr p, real_inner_smul_left,
    show inner ℝ (cylinderThetaVec hr p) (cylinderZVec hr p) = 0 by
      simpa using horth.2 (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- `cylinderImmersion hr` realizes a circular cylinder around the `z`-axis of radius `r`. -/
theorem isCircularCylinderWith_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsCircularCylinderWith (cylinderImmersion hr) Set.univ 0 !₂[0, 0, 1] r := by
  refine ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num, hr, fun p _ ↦ ?_⟩
  have hip : inner ℝ (cylinderImmersion hr p - 0) !₂[0, 0, 1] = p.ofWithMetric 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [cylinderImmersion_def, cylinderParam_def, Fin.isValue, Matrix.cons_val]
  have hvec : (cylinderImmersion hr p - 0) -
      inner ℝ (cylinderImmersion hr p - 0) !₂[0, 0, 1] • !₂[0, 0, 1] =
      !₂[r * Real.cos (p.ofWithMetric 0), r * Real.sin (p.ofWithMetric 0), 0] := by
    rw [hip]; ext i; fin_cases i <;>
      simp [cylinderImmersion_def, cylinderParam_def, Fin.isValue, Matrix.cons_val]
  rw [hvec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [show (r * Real.cos (p.ofWithMetric 0)) ^ 2 + (r * Real.sin (p.ofWithMetric 0)) ^ 2 =
      r ^ 2 * (Real.cos (p.ofWithMetric 0) ^ 2 + Real.sin (p.ofWithMetric 0) ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]

theorem isCircularCylinderOn_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsCircularCylinderOn (cylinderImmersion hr) Set.univ :=
  (isCircularCylinderWith_circularCylinder hr).isCircularCylinderOn

/-- `cylinderImmersion hr` is a cylindrical surface with ruling direction `!₂[0, 0, 1]`. -/
theorem isCylindricalSurfaceWith_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsCylindricalSurfaceWith 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) Set.univ !₂[0, 0, 1] := by
  refine ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num,
    cylinderZVec hr, ?_, fun p _ ↦ ?_⟩
  · refine contMDiff_const_section_withMetric_euc (cylinderMetric hr) (fun α ↦ ?_) !₂[0, 1]
    exact Eventually.of_forall fun y v ↦ by rw [trivializationAt_model_space_apply]; rfl
  · rw [mvfderiv_cylinderImmersion_apply, cylinderZVec_def, ContinuousLinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> simp [Fin.isValue, Matrix.cons_val]

theorem isCylindricalSurfaceOn_circularCylinder {r : ℝ} (hr : 0 < r) :
    IsCylindricalSurfaceOn 𝓘(ℝ, Euc[2]) (cylinderImmersion hr) Set.univ :=
  (isCylindricalSurfaceWith_circularCylinder hr).isCylindricalSurfaceOn

/-- The circular cylinder of radius `r > 0` is not planar on `Set.univ`. -/
theorem not_isPlanarSurfaceOn_circularCylinder {r : ℝ} (hr : 0 < r) :
    ¬ IsPlanarSurfaceOn (cylinderImmersion hr) Set.univ := by
  rintro ⟨n₀, hn₀, p₀, hp₀⟩
  let pt (θ z : ℝ) := WithMetric.toWithMetric (cylinderMetric hr) !₂[θ, z]
  have hdiff (θ₁ z₁ θ₂ z₂ : ℝ) :
      inner ℝ (cylinderImmersion hr (pt θ₁ z₁) - cylinderImmersion hr (pt θ₂ z₂)) n₀ = 0 := by
    rw [show cylinderImmersion hr (pt θ₁ z₁) - cylinderImmersion hr (pt θ₂ z₂) =
        (cylinderImmersion hr (pt θ₁ z₁) - p₀) - (cylinderImmersion hr (pt θ₂ z₂) - p₀) by abel,
      inner_sub_left, hp₀ _ (Set.mem_univ _), hp₀ _ (Set.mem_univ _), sub_self]
  have hd12 := hdiff 0 0 Real.pi 0
  have hd32 := hdiff (Real.pi / 2) 0 Real.pi 0
  have hd41 := hdiff 0 1 0 0
  simp only [pt, cylinderImmersion_toWithMetric, cylinderParam_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val, PiLp.sub_apply, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, mul_neg, sub_zero,
    sub_neg_eq_add, star_trivial, sub_self, zero_add, add_zero] at hd12 hd32 hd41
  have hn0 : n₀ 0 = 0 :=
    (mul_eq_zero.mp (by linarith [hd12] : (r + r) * n₀ 0 = 0)).resolve_left (by linarith)
  have hn1 : n₀ 1 = 0 :=
    (mul_eq_zero.mp (by linarith [hd32, hn0] : r * n₀ 1 = 0)).resolve_left hr.ne'
  have hn2 : n₀ 2 = 0 := by linarith [hd41]
  have hnorm : ‖n₀‖ ^ 2 = 0 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hn0, hn1, hn2]; norm_num
  rw [hn₀, one_pow] at hnorm; norm_num at hnorm

/-- The circular cylinder of radius `r > 0` is not spherical on `Set.univ`. -/
theorem not_isSphericalSurfaceOn_circularCylinder {r : ℝ} (hr : 0 < r) :
    ¬ IsSphericalSurfaceOn (cylinderImmersion hr) Set.univ := by
  rintro ⟨c, R, _, _, hsph⟩
  let q := WithMetric.toWithMetric (cylinderMetric hr) !₂[0, c 2 + R + 1]
  have hsq : ‖cylinderImmersion hr q - c‖ ^ 2 = R ^ 2 := by rw [hsph q (Set.mem_univ _)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  have hz : (cylinderImmersion hr q - c) 2 = R + 1 := by
    simp [q, cylinderImmersion_toWithMetric, cylinderParam_def, Fin.isValue, Matrix.cons_val]; ring
  rw [hz] at hsq
  nlinarith [sq_nonneg ((cylinderImmersion hr q - c) 0),
    sq_nonneg ((cylinderImmersion hr q - c) 1)]

end CircularCylinder

/-! #### 3b. Right circular cone of half-angle `φ ∈ (0, π / 2)` -/

section RightCircularCone

/-- Open parameter half-plane `{p : Euc[2] | 0 < p 0}` for the right circular cone. -/
def coneDomain : TopologicalSpace.Opens Euc[2] :=
  ⟨{p : Euc[2] | 0 < p 0}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩

theorem coneDomain_def : coneDomain = ⟨{p : Euc[2] | 0 < p 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩ := by rfl

@[simp] theorem mem_coneDomain_iff (p : Euc[2]) : p ∈ coneDomain ↔ 0 < p 0 := by rfl

/-- Ambient Euclidean cone map `(s, θ) ↦ (s sin φ cos θ, s sin φ sin θ, s cos φ)` on `Euc[2]`. -/
def coneAmbientParam (φ : ℝ) (p : Euc[2]) : Euc[3] :=
  !₂[p 0 * Real.sin φ * Real.cos (p 1), p 0 * Real.sin φ * Real.sin (p 1), p 0 * Real.cos φ]

theorem coneAmbientParam_def (φ : ℝ) (p : Euc[2]) : coneAmbientParam φ p =
    !₂[p 0 * Real.sin φ * Real.cos (p 1), p 0 * Real.sin φ * Real.sin (p 1),
      p 0 * Real.cos φ] := by rfl

/-- Right circular cone parametrization restricted to `coneDomain`. -/
def coneParam (φ : ℝ) (p : coneDomain) : Euc[3] := coneAmbientParam φ p.1

theorem coneParam_def (φ : ℝ) : (coneParam φ) = coneAmbientParam φ ∘ Subtype.val := by rfl

private lemma contMDiff_coneAmbientParam (φ : ℝ) :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ (coneAmbientParam φ) :=
  contMDiff_euc3
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul contDiff_const).mul
      (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul contDiff_const).mul
      (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul contDiff_const)

/-- The cone parametrization `coneParam φ` is `C^∞`. -/
theorem contMDiff_coneParam (φ : ℝ) :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ (coneParam φ) :=
  (contMDiff_coneAmbientParam φ).comp contMDiff_subtype_val

private lemma mvfderiv_coneAmbientParam (φ : ℝ) (p : Euc[2])
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientParam φ) p v =
      !₂[(tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * (Real.sin φ * Real.cos (p 1)) +
          p 0 * Real.sin φ * (-Real.sin (p 1)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * (Real.sin φ * Real.sin (p 1)) +
          p 0 * Real.sin φ * Real.cos (p 1) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * Real.cos φ] := by
  let p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have h := mvfderiv_euc3
    ((p₀.mul_const (Real.sin φ)).mul ((Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p p₁))
    ((p₀.mul_const (Real.sin φ)).mul ((Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p p₁))
    (p₀.mul_const (Real.cos φ)) v
  change mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientParam φ) p v = _ at h
  rw [h]; ext i; fin_cases i <;> simp <;> ring

private lemma mvfderiv_coneParam (φ : ℝ) (p : coneDomain)
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (coneParam φ) p v =
      !₂[(tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * (Real.sin φ * Real.cos (p.1 1)) +
          p.1 0 * Real.sin φ * (-Real.sin (p.1 1)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * (Real.sin φ * Real.sin (p.1 1)) +
          p.1 0 * Real.sin φ * Real.cos (p.1 1) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * Real.cos φ] := by
  have h1 : mvfderiv 𝓘(ℝ, Euc[2]) (coneParam φ) p v =
      mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientParam φ) p.1
        (mfderiv 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[2]) Subtype.val p v) := by
    rw [coneParam_def, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp p ((contMDiff_coneAmbientParam φ p.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
  have hw : tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p.1
      (mfderiv 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[2]) Subtype.val p v) =
      tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v := by
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  rw [h1, mvfderiv_coneAmbientParam, hw]

private lemma sin_pos_of_half_angle {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])

private lemma cos_pos_of_half_angle {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφπ⟩

/-- For `φ ∈ (0, π / 2)`, `coneParam φ` is an immersion at every point of `coneDomain`. -/
theorem injective_mvfderiv_coneParam {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : coneDomain) :
    Function.Injective (mvfderiv 𝓘(ℝ, Euc[2]) (coneParam φ) p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  let w := tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v
  have h0 := congrArg (fun u : Euc[3] ↦ u 0) hv
  have h1 := congrArg (fun u : Euc[3] ↦ u 1) hv
  have h2 := congrArg (fun u : Euc[3] ↦ u 2) hv
  rw [mvfderiv_coneParam] at h0 h1 h2
  simp only [Fin.isValue, Matrix.cons_val, PiLp.zero_apply] at h0 h1 h2
  have hcos := cos_pos_of_half_angle hφ₀ hφπ
  have hsin := sin_pos_of_half_angle hφ₀ hφπ
  have hp0 : 0 < (p : Euc[2]) 0 := p.2
  have hv0 : w 0 = 0 := (mul_eq_zero.mp h2).resolve_right hcos.ne'
  rw [hv0, zero_mul, zero_add] at h0 h1
  have hsq : ((p : Euc[2]) 0 * Real.sin φ * (-Real.sin ((p : Euc[2]) 1)) * w 1) ^ 2 +
      ((p : Euc[2]) 0 * Real.sin φ * Real.cos ((p : Euc[2]) 1) * w 1) ^ 2 = 0 := by
    rw [h0, h1]; ring
  have hfac : ((p : Euc[2]) 0 * Real.sin φ * w 1) ^ 2 *
      (Real.sin ((p : Euc[2]) 1) ^ 2 + Real.cos ((p : Euc[2]) 1) ^ 2) = 0 := by linarith
  rw [Real.sin_sq_add_cos_sq, mul_one, sq_eq_zero_iff, mul_eq_zero] at hfac
  have hv1 : w 1 = 0 := hfac.resolve_left (mul_ne_zero hp0.ne' hsin.ne')
  refine (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).injective ?_
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- Induced Riemannian metric on `coneDomain` for the right circular cone of half-angle `φ`. -/
def coneMetric {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    ContMDiffRiemannianMetric 𝓘(ℝ, Euc[2]) ∞ Euc[2]
      (fun p : coneDomain ↦ TangentSpace 𝓘(ℝ, Euc[2]) p) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (coneParam φ)
    ((contMDiff_coneParam φ).of_le (by simp)) (injective_mvfderiv_coneParam hφ₀ hφπ)

theorem coneMetric_def {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    coneMetric hφ₀ hφπ = TauCeti.inducedRiemannianMetric (n := ∞) (coneParam φ)
      ((contMDiff_coneParam φ).of_le (by simp)) (injective_mvfderiv_coneParam hφ₀ hφπ) := by rfl

/-- The Riemannian right circular cone of half-angle `φ ∈ (0, π / 2)` in `ℝ³`. -/
abbrev RightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) : Type :=
  TauCeti.WithMetric (coneMetric hφ₀ hφπ)

/-- Every `RightCircularCone hφ₀ hφπ` is Hausdorff. -/
instance instT2SpaceRightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    T2Space (RightCircularCone hφ₀ hφπ) :=
  (WithMetric.homeomorph (coneMetric hφ₀ hφπ)).symm.t2Space

/-- Every `RightCircularCone hφ₀ hφπ` is nonempty. -/
instance instNonemptyRightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    Nonempty (RightCircularCone hφ₀ hφπ) :=
  ⟨WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[1, 0], by simp⟩⟩

/-- Isometric cone immersion `RightCircularCone hφ₀ hφπ → Euc[3]`. -/
def coneImmersion {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) : Euc[3] := coneParam φ p.ofWithMetric

theorem coneImmersion_def {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    (coneImmersion hφ₀ hφπ) = coneParam φ ∘ WithMetric.ofWithMetric := by rfl

@[simp] theorem coneImmersion_toWithMetric {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : coneDomain) :
    coneImmersion hφ₀ hφπ (WithMetric.toWithMetric (coneMetric hφ₀ hφπ) p) =
      coneParam φ p := by rfl

private def coneAmbientNormal (φ : ℝ) (p : Euc[2]) : Euc[3] :=
  !₂[-Real.cos φ * Real.cos (p 1), -Real.cos φ * Real.sin (p 1), Real.sin φ]

private lemma contMDiff_coneAmbientNormal (φ : ℝ) :
    ContMDiff 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) ∞ (coneAmbientNormal φ) :=
  contMDiff_euc3
    (contDiff_const.mul (Real.contDiff_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    (contDiff_const.mul (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    contDiff_const

private lemma mvfderiv_coneAmbientNormal (φ : ℝ) (p : Euc[2])
    (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientNormal φ) p v =
      !₂[(Real.cos φ * Real.sin (p 1)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (-Real.cos φ * Real.cos (p 1)) * (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1, 0] := by
  let p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have h := mvfderiv_euc3
    (((Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p p₁).const_mul (-Real.cos φ))
    (((Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p p₁).const_mul (-Real.cos φ))
    (hasFDerivAt_const (Real.sin φ) p) v
  change mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientNormal φ) p v = _ at h
  rw [h]; ext i; fin_cases i <;> simp <;> ring

/-- Smooth unit normal field along `coneImmersion hφ₀ hφπ`. -/
def coneNormal {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) : Euc[3] :=
  !₂[-Real.cos φ * Real.cos (p.ofWithMetric.1 1),
    -Real.cos φ * Real.sin (p.ofWithMetric.1 1), Real.sin φ]

theorem coneNormal_def {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    (coneNormal hφ₀ hφπ) = fun p : RightCircularCone hφ₀ hφπ ↦
      !₂[-Real.cos φ * Real.cos (p.ofWithMetric.1 1),
        -Real.cos φ * Real.sin (p.ofWithMetric.1 1), Real.sin φ] := by rfl

@[simp] theorem coneNormal_toWithMetric {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : coneDomain) : coneNormal hφ₀ hφπ (WithMetric.toWithMetric (coneMetric hφ₀ hφπ) p) =
      !₂[-Real.cos φ * Real.cos (p.1 1), -Real.cos φ * Real.sin (p.1 1), Real.sin φ] := by rfl

/-- Radial unit ruling vector `∂_s` on `RightCircularCone hφ₀ hφπ`. -/
def coneRadialVec {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) : TangentSpace 𝓘(ℝ, Euc[2]) p :=
  (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[1, 0]

theorem coneRadialVec_def {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) :
    coneRadialVec hφ₀ hφπ p = (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[1, 0] := by rfl

/-- Unit circumferential tangent vector `(s sin φ)⁻¹ ∂_θ` on `RightCircularCone hφ₀ hφπ`. -/
def coneAngularVec {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) : TangentSpace 𝓘(ℝ, Euc[2]) p :=
  (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm !₂[0, (p.ofWithMetric.1.1 0 * Real.sin φ)⁻¹]

theorem coneAngularVec_def {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) : coneAngularVec hφ₀ hφπ p =
      (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p).symm
        !₂[0, (p.ofWithMetric.1.1 0 * Real.sin φ)⁻¹] := by rfl

private lemma mvfderiv_coneImmersion_apply {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) p v =
      !₂[(tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 *
            (Real.sin φ * Real.cos (p.ofWithMetric.1.1 1)) +
          p.ofWithMetric.1.1 0 * Real.sin φ * (-Real.sin (p.ofWithMetric.1.1 1)) *
            (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 *
            (Real.sin φ * Real.sin (p.ofWithMetric.1.1 1)) +
          p.ofWithMetric.1.1 0 * Real.sin φ * Real.cos (p.ofWithMetric.1.1 1) *
            (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 0 * Real.cos φ] := by
  rw [coneImmersion_def, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_coneParam,
    WithMetric.mfderiv_ofWithMetric_apply]; rfl

private lemma mvfderiv_coneNormal_apply {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) (v : TangentSpace 𝓘(ℝ, Euc[2]) p) :
    mvfderiv 𝓘(ℝ, Euc[2]) (coneNormal hφ₀ hφπ) p v =
      !₂[(Real.cos φ * Real.sin (p.ofWithMetric.1.1 1)) *
            (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1,
        (-Real.cos φ * Real.cos (p.ofWithMetric.1.1 1)) *
            (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p v) 1, 0] := by
  have hN : coneNormal hφ₀ hφπ =
      (coneAmbientNormal φ ∘ Subtype.val) ∘ WithMetric.ofWithMetric := rfl
  have h1 : mvfderiv 𝓘(ℝ, Euc[2]) (coneNormal hφ₀ hφπ) p v =
      mvfderiv 𝓘(ℝ, Euc[2]) (coneAmbientNormal φ) p.ofWithMetric.1
        (mfderiv 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[2]) Subtype.val p.ofWithMetric
          (mfderiv 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[2]) WithMetric.ofWithMetric p v)) := by
    rw [hN, WithMetric.mvfderiv_comp_ofWithMetric_apply, mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp p.ofWithMetric
        ((contMDiff_coneAmbientNormal φ p.ofWithMetric.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
  rw [h1, mvfderiv_coneAmbientNormal, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, WithMetric.mfderiv_ofWithMetric_apply]; rfl

/-- `coneImmersion hφ₀ hφπ` is a hypersurface immersion `RightCircularCone hφ₀ hφπ → Euc[3]`. -/
theorem isHypersurfaceImmersion_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) :
    IsHypersurfaceImmersion 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3]) (coneImmersion hφ₀ hφπ) :=
  isHypersurfaceImmersion_iff.mpr
    ⟨isIsometricImmersion_of_withMetric_induced (coneParam φ) (contMDiff_coneParam φ)
      (injective_mvfderiv_coneParam hφ₀ hφπ), by simp⟩

/-- `coneNormal hφ₀ hφπ` is a smooth unit normal field along `coneImmersion hφ₀ hφπ`. -/
theorem isUnitNormalField_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    IsUnitNormalField 𝓘(ℝ, Euc[2]) 𝓘(ℝ, Euc[3])
      (coneImmersion hφ₀ hφπ) (coneNormal hφ₀ hφπ) := by
  have hN : coneNormal hφ₀ hφπ =
      (coneAmbientNormal φ ∘ Subtype.val) ∘ WithMetric.ofWithMetric := rfl
  refine isUnitNormalField_of_euc_smooth
    (isHypersurfaceImmersion_rightCircularCone hφ₀ hφπ).isIsometricImmersion.contMDiff
    (hN ▸ (((contMDiff_coneAmbientNormal φ).comp contMDiff_subtype_val).comp
      WithMetric.contMDiff_ofWithMetric))
    (fun p ↦ ?_) (fun p u ↦ ?_)
  · rw [coneNormal_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hsq : Real.cos φ ^ 2 * Real.cos (p.ofWithMetric.1 1) ^ 2 +
        Real.cos φ ^ 2 * Real.sin (p.ofWithMetric.1 1) ^ 2 + Real.sin φ ^ 2 = 1 := by
      rw [show Real.cos φ ^ 2 * Real.cos (p.ofWithMetric.1 1) ^ 2 +
            Real.cos φ ^ 2 * Real.sin (p.ofWithMetric.1 1) ^ 2 + Real.sin φ ^ 2 =
          Real.cos φ ^ 2 * (Real.cos (p.ofWithMetric.1 1) ^ 2 +
            Real.sin (p.ofWithMetric.1 1) ^ 2) + Real.sin φ ^ 2 by ring,
        Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
    simpa [Fin.isValue, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  · rw [mvfderiv_coneImmersion_apply, coneNormal_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val, star_trivial]
    have htrig : Real.cos (p.ofWithMetric.1 1) ^ 2 + Real.sin (p.ofWithMetric.1 1) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    linear_combination -(Real.cos φ *
      (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) p u) 0 * Real.sin φ) * htrig

/-- `(coneRadialVec hφ₀ hφπ p, coneAngularVec hφ₀ hφπ p)` is an orthonormal tangent frame at
`p`. -/
theorem orthonormal_rightCircularCone_frame {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) :
    Orthonormal ℝ ![coneRadialVec hφ₀ hφπ p, coneAngularVec hφ₀ hφπ p] := by
  have hsin := sin_pos_of_half_angle hφ₀ hφπ
  have hp0 : 0 < p.ofWithMetric.1.1 0 := (mem_coneDomain_iff _).mp p.ofWithMetric.2
  refine orthonormal_tangent_of_isIsometricImmersion
    (isHypersurfaceImmersion_rightCircularCone hφ₀ hφπ).isIsometricImmersion p ?_ ?_ ?_
  · rw [mvfderiv_coneImmersion_apply, coneRadialVec_def, ContinuousLinearEquiv.apply_symm_apply,
      EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hsq : Real.sin φ ^ 2 * Real.cos (p.ofWithMetric.1.1 1) ^ 2 +
        Real.sin φ ^ 2 * Real.sin (p.ofWithMetric.1.1 1) ^ 2 + Real.cos φ ^ 2 = 1 := by
      rw [show Real.sin φ ^ 2 * Real.cos (p.ofWithMetric.1.1 1) ^ 2 +
            Real.sin φ ^ 2 * Real.sin (p.ofWithMetric.1.1 1) ^ 2 + Real.cos φ ^ 2 =
          Real.sin φ ^ 2 * (Real.cos (p.ofWithMetric.1.1 1) ^ 2 +
            Real.sin (p.ofWithMetric.1.1 1) ^ 2) + Real.cos φ ^ 2 by ring,
        Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
    simpa [Fin.isValue, Matrix.cons_val, Real.norm_eq_abs, sq_abs, mul_pow] using hsq
  · rw [mvfderiv_coneImmersion_apply, coneAngularVec_def, ContinuousLinearEquiv.apply_symm_apply,
      EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val, zero_mul, zero_add, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [show p.ofWithMetric.1.1 0 * Real.sin φ * (-Real.sin (p.ofWithMetric.1.1 1)) *
          (p.ofWithMetric.1.1 0 * Real.sin φ)⁻¹ = -Real.sin (p.ofWithMetric.1.1 1) by
        field_simp [hp0.ne', hsin.ne'],
      show p.ofWithMetric.1.1 0 * Real.sin φ * Real.cos (p.ofWithMetric.1.1 1) *
          (p.ofWithMetric.1.1 0 * Real.sin φ)⁻¹ = Real.cos (p.ofWithMetric.1.1 1) by
        field_simp [hp0.ne', hsin.ne'],
      neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · rw [mvfderiv_coneImmersion_apply, mvfderiv_coneImmersion_apply, coneRadialVec_def,
      coneAngularVec_def, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val, star_trivial]; ring

/-- The radial ruling vector `coneRadialVec hφ₀ hφπ p` is a principal vector of eigenvalue `0`. -/
theorem surfaceShapeOp_rightCircularCone_radialVec {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) (p : RightCircularCone hφ₀ hφπ) :
    surfaceShapeOp 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) (coneNormal hφ₀ hφπ) p
        (coneRadialVec hφ₀ hφπ p) = 0 := by
  refine surfaceShapeOp_apply_eq_of_mvfderiv_normal
    (isHypersurfaceImmersion_rightCircularCone hφ₀ hφπ)
    (isUnitNormalField_rightCircularCone hφ₀ hφπ) ?_
  rw [mvfderiv_coneNormal_apply, map_zero, coneRadialVec_def,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [Fin.isValue, Matrix.cons_val]

/-- The angular unit vector `coneAngularVec hφ₀ hφπ p` is a principal vector of eigenvalue
`(cos φ / sin φ) / p.ofWithMetric.1.1 0`. -/
theorem surfaceShapeOp_rightCircularCone_angularVec {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) (p : RightCircularCone hφ₀ hφπ) :
    surfaceShapeOp 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) (coneNormal hφ₀ hφπ) p
        (coneAngularVec hφ₀ hφπ p) =
      ((Real.cos φ / Real.sin φ) / p.ofWithMetric.1.1 0) • coneAngularVec hφ₀ hφπ p := by
  have hsin := sin_pos_of_half_angle hφ₀ hφπ
  have hp0 : 0 < p.ofWithMetric.1.1 0 := p.ofWithMetric.2
  refine surfaceShapeOp_apply_eq_of_mvfderiv_normal
    (isHypersurfaceImmersion_rightCircularCone hφ₀ hφπ)
    (isUnitNormalField_rightCircularCone hφ₀ hφπ) ?_
  rw [mvfderiv_coneNormal_apply, map_smul, mvfderiv_coneImmersion_apply, coneAngularVec_def,
    ContinuousLinearEquiv.apply_symm_apply]
  ext i; fin_cases i <;>
    simp [Fin.isValue, Matrix.cons_val] <;> field_simp [hp0.ne', hsin.ne']

/-- The right circular cone has vanishing Gauss curvature. -/
theorem surfaceGaussCurvature_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) :
    surfaceGaussCurvature 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) (coneNormal hφ₀ hφπ) p = 0 := by
  have horth := orthonormal_rightCircularCone_frame hφ₀ hφπ p
  rw [surfaceGaussCurvature_eq_of_orthonormal (by simp) _ _ p horth,
    surfaceShapeOp_rightCircularCone_radialVec hφ₀ hφπ p]
  simp

/-- The right circular cone has mean curvature `(cos φ / sin φ) / p.ofWithMetric.1.1 0`. -/
theorem surfaceMeanCurvature_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) :
    surfaceMeanCurvature 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) (coneNormal hφ₀ hφπ) p =
      (Real.cos φ / Real.sin φ) / p.ofWithMetric.1.1 0 := by
  have horth := orthonormal_rightCircularCone_frame hφ₀ hφπ p
  rw [surfaceMeanCurvature_eq_add_of_orthonormal (by simp) _ _ p horth,
    surfaceShapeOp_rightCircularCone_radialVec hφ₀ hφπ p, inner_zero_left, zero_add,
    surfaceShapeOp_rightCircularCone_angularVec hφ₀ hφπ p, real_inner_smul_left,
    real_inner_self_eq_norm_sq,
    show ‖coneAngularVec hφ₀ hφπ p‖ = 1 by simpa using horth.1 1, one_pow, mul_one]

private lemma norm_coneImmersion_eq {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2)
    (p : RightCircularCone hφ₀ hφπ) :
    ‖coneImmersion hφ₀ hφπ p‖ = p.ofWithMetric.1.1 0 := by
  have hp0 : 0 < p.ofWithMetric.1.1 0 := p.ofWithMetric.2
  rw [coneImmersion_def, Function.comp_apply, coneParam_def, Function.comp_apply,
    coneAmbientParam_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  rw [show (p.ofWithMetric.1.1 0 * Real.sin φ * Real.cos (p.ofWithMetric.1.1 1)) ^ 2 +
        (p.ofWithMetric.1.1 0 * Real.sin φ * Real.sin (p.ofWithMetric.1.1 1)) ^ 2 +
        (p.ofWithMetric.1.1 0 * Real.cos φ) ^ 2 =
      (p.ofWithMetric.1.1 0) ^ 2 * (Real.sin φ ^ 2 *
        (Real.cos (p.ofWithMetric.1.1 1) ^ 2 + Real.sin (p.ofWithMetric.1.1 1) ^ 2) +
        Real.cos φ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hp0.le]

/-- `coneImmersion hφ₀ hφπ` is a conical surface with apex at `0`. -/
theorem isConicalSurfaceWith_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    IsConicalSurfaceWith 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) Set.univ 0 := by
  refine ⟨fun p _ ↦ ?_, coneRadialVec hφ₀ hφπ, ?_, fun p _ ↦ ?_⟩
  · rw [← norm_ne_zero_iff, norm_coneImmersion_eq hφ₀ hφπ p]
    exact p.ofWithMetric.2.ne'
  · refine contMDiff_const_section_withMetric_euc (coneMetric hφ₀ hφπ) (fun α ↦ ?_) !₂[1, 0]
    let tU := trivializationAt Euc[2] (TangentSpace 𝓘(ℝ, Euc[2]) : coneDomain → Type _) α
    filter_upwards [tU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ α),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, Euc[2])) α] with y hy heq v
    have h1 : tU.symmL ℝ y v = (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).symm v := by
      have h0 : (trivializationAt Euc[2] (TangentSpace 𝓘(ℝ, Euc[2])) (α : Euc[2])).symmL ℝ
          (y : Euc[2]) v = (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) (y : Euc[2])).symm v := by
        rw [TangentBundle.symmL_model_space]; rfl
      have h2 := (TauCeti.Manifold.tangentSpaceOpenEquiv_apply
        (I := 𝓘(ℝ, Euc[2])) y (tU.symmL ℝ y v)).symm.trans ((heq v).trans h0)
      refine (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) y).injective ?_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (congrArg (tangentSpaceCastModel 𝓘(ℝ, Euc[2]) (y : Euc[2])) h2).trans
        (ContinuousLinearEquiv.apply_symm_apply _ v)
    rw [← h1, ← tU.continuousLinearMapAt_apply_of_mem ℝ hy, tU.continuousLinearMapAt_symmL hy]
  · have hp0 : 0 < p.ofWithMetric.1.1 0 := p.ofWithMetric.2
    rw [sub_zero, norm_coneImmersion_eq hφ₀ hφπ p, mvfderiv_coneImmersion_apply,
      coneRadialVec_def, ContinuousLinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;>
      simp [coneImmersion_def, coneParam_def, coneAmbientParam_def, Fin.isValue,
        Matrix.cons_val] <;>
      field_simp [hp0.ne']

theorem isConicalSurfaceOn_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ) (hφπ : φ < Real.pi / 2) :
    IsConicalSurfaceOn 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) Set.univ :=
  (isConicalSurfaceWith_rightCircularCone hφ₀ hφπ).isConicalSurfaceOn

/-- The right circular cone is not planar on `Set.univ`. -/
theorem not_isPlanarSurfaceOn_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) :
    ¬ IsPlanarSurfaceOn (coneImmersion hφ₀ hφπ) Set.univ := by
  rintro ⟨n₀, hn₀, p₀, hp₀⟩
  have hsin := sin_pos_of_half_angle hφ₀ hφπ
  have hcos := cos_pos_of_half_angle hφ₀ hφπ
  let pt (s θ : ℝ) (hs : 0 < s) :=
    WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[s, θ], by simp [hs]⟩
  have hdiff (s₁ s₂ θ : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
      inner ℝ (coneImmersion hφ₀ hφπ (pt s₂ θ hs₂) -
        coneImmersion hφ₀ hφπ (pt s₁ θ hs₁)) n₀ = 0 := by
    rw [show coneImmersion hφ₀ hφπ (pt s₂ θ hs₂) - coneImmersion hφ₀ hφπ (pt s₁ θ hs₁) =
        (coneImmersion hφ₀ hφπ (pt s₂ θ hs₂) - p₀) -
          (coneImmersion hφ₀ hφπ (pt s₁ θ hs₁) - p₀) by abel,
      inner_sub_left, hp₀ _ (Set.mem_univ _), hp₀ _ (Set.mem_univ _), sub_self]
  have hd0 := hdiff 1 2 0 zero_lt_one zero_lt_two
  have hdπ := hdiff 1 2 Real.pi zero_lt_one zero_lt_two
  have hd2 := hdiff 1 2 (Real.pi / 2) zero_lt_one zero_lt_two
  simp only [pt, coneImmersion_toWithMetric, coneParam_def, Function.comp_apply,
    coneAmbientParam_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val, PiLp.sub_apply, Real.cos_zero, Real.sin_zero, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, mul_neg,
    star_trivial] at hd0 hdπ hd2
  have hn2 : n₀ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 * Real.cos φ) * n₀ 2 = 0)).resolve_left (by linarith)
  have hn0 : n₀ 0 = 0 :=
    (mul_eq_zero.mp (by linarith : Real.sin φ * n₀ 0 = 0)).resolve_left hsin.ne'
  have hn1 : n₀ 1 = 0 :=
    (mul_eq_zero.mp (by linarith : Real.sin φ * n₀ 1 = 0)).resolve_left hsin.ne'
  have hnorm : ‖n₀‖ ^ 2 = 0 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hn0, hn1, hn2]; norm_num
  rw [hn₀, one_pow] at hnorm; norm_num at hnorm

/-- The right circular cone is not spherical on `Set.univ`. -/
theorem not_isSphericalSurfaceOn_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) :
    ¬ IsSphericalSurfaceOn (coneImmersion hφ₀ hφπ) Set.univ := by
  rintro ⟨c, R, hR, _, hsph⟩
  let s : ℝ := R + ‖c‖ + 1
  have hs : 0 < s := by positivity
  let p := WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[s, 0], by simp [hs]⟩
  have htri : ‖coneImmersion hφ₀ hφπ p‖ ≤ ‖coneImmersion hφ₀ hφπ p - c‖ + ‖c‖ := by
    simpa [sub_add_cancel] using norm_add_le (coneImmersion hφ₀ hφπ p - c) c
  rw [norm_coneImmersion_eq hφ₀ hφπ p, hsph p (Set.mem_univ _)] at htri
  simp only [p, Fin.isValue, Matrix.cons_val] at htri
  linarith

/-- The right circular cone is not a cylindrical surface on `Set.univ`. -/
theorem not_isCylindricalSurfaceOn_rightCircularCone {φ : ℝ} (hφ₀ : 0 < φ)
    (hφπ : φ < Real.pi / 2) :
    ¬ IsCylindricalSurfaceOn 𝓘(ℝ, Euc[2]) (coneImmersion hφ₀ hφπ) Set.univ := by
  rintro ⟨v, hv, e, _, he⟩
  have hsin := sin_pos_of_half_angle hφ₀ hφπ
  have hcos := cos_pos_of_half_angle hφ₀ hφπ
  have horth (p : RightCircularCone hφ₀ hφπ) : inner ℝ (coneNormal hφ₀ hφπ p) v = 0 := by
    rw [← he p (Set.mem_univ _)]
    exact inner_unitNormal_mvfderiv_eq_zero
      (isUnitNormalField_rightCircularCone hφ₀ hφπ) p (e p)
  have h0 := horth (WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[1, 0], by simp⟩)
  have hpi2 := horth (WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[1, Real.pi / 2], by simp⟩)
  have hpi := horth (WithMetric.toWithMetric (coneMetric hφ₀ hφπ) ⟨!₂[1, Real.pi], by simp⟩)
  simp only [coneNormal_toWithMetric, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, mul_one, mul_zero,
    star_trivial, add_zero, zero_add] at h0 hpi2 hpi
  have hv2 : v 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 * Real.sin φ) * v 2 = 0)).resolve_left (by linarith)
  have hv0 : v 0 = 0 :=
    (mul_eq_zero.mp (by linarith : Real.cos φ * v 0 = 0)).resolve_left hcos.ne'
  have hv1 : v 1 = 0 :=
    (mul_eq_zero.mp (by linarith : Real.cos φ * v 1 = 0)).resolve_left hcos.ne'
  have hnorm : ‖v‖ ^ 2 = 0 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hv0, hv1, hv2]; norm_num
  rw [hv, one_pow] at hnorm; norm_num at hnorm

end RightCircularCone

end ConcreteModels

end RiemannianSurface

end
