/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpecialHolonomy.ManifoldForm
public import TauCeti.Geometry.Manifold.Boundary.Restriction
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Riemannian.Induced

/-!
# Smooth $\mathrm{Spin}(7)$ $4$-Forms and Boundary Extension to $G_2$ $3$-Forms

Canonical smooth $\mathrm{Spin}(7)$ $4$-form predicates (`IsSpin7FourForm`,
`IsSpin7MetricCompatible`, `IsTorsionFreeSpin7`), self-duality (`⋆Ψ = Ψ`), boundary unit-normal
contraction (`boundaryNormalContract`), boundary extension compatibility (`ExtendsG2Form`) relating
$\mathrm{Spin}(7)$ $4$-forms on $8$-manifolds with boundary to coclosed $G_2$ $3$-forms on
$7$-manifolds, and concrete positive and negative witnesses on `EuclideanSpace ℝ (Fin 8)` and
`EuclideanHalfSpace 8`.

## Main declarations

- `SpecialHolonomy.IsSpin7FourForm`, `SpecialHolonomy.IsSpin7MetricCompatible`,
  `SpecialHolonomy.IsSpin7MetricCompatible.hodgeStar_eq_self`,
  `SpecialHolonomy.IsTorsionFreeSpin7`: pointwise $\mathrm{Spin}(7)$ $4$-form, oriented metric
  compatibility, self-duality, and torsion-free predicates on smooth $8$-manifolds.
- `SpecialHolonomy.boundaryNormalContract`, `SpecialHolonomy.ExtendsG2Form`,
  `SpecialHolonomy.ExtendsG2Form.isCoclosedG2_of_isTorsionFreeSpin7`,
  `SpecialHolonomy.not_extendsG2Form_zero`: boundary normal contraction, boundary extension
  compatibility with a $G_2$ $3$-form, induced coclosedness under torsion-free $\mathrm{Spin}(7)$
  extension, and zero-form impossibility on manifolds with nonempty boundary.
- Positive and negative witnesses: `SpecialHolonomy.constCayleyForm`,
  `SpecialHolonomy.stdManifoldOrientation8`, `SpecialHolonomy.isTorsionFreeSpin7_constCayleyForm`,
  `SpecialHolonomy.not_isSpin7FourForm_zero`, `SpecialHolonomy.halfSpaceEuclideanMetric`,
  `SpecialHolonomy.halfSpaceBoundaryDiffeomorph`, `SpecialHolonomy.halfSpaceCayleyForm`,
  `SpecialHolonomy.halfSpaceCayleyForm_extendsG2Form`,
  `SpecialHolonomy.not_halfSpaceCayleyForm_extendsG2Form_zero`.
-/

public section

noncomputable section

open Bundle Filter Module TauCeti Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace SpecialHolonomy

/-! ### 1. $\mathrm{Spin}(7)$ 4-forms on smooth 8-manifolds -/

section Spin7Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth $4$-form `Ψ` on an $8$-manifold `M` is a *$\mathrm{Spin}(7)$ $4$-form* if at every
point `x : M` there is a linear isomorphism `L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8)`
pulling `stdCayleyForm` back to `Ψ.1 x`. -/
@[expose] def IsSpin7FourForm [IsManifold I 1 M] (Ψ : SmoothForm I M ℝ 4) : Prop :=
  ∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8),
    stdCayleyForm.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap = Ψ.1 x

theorem isSpin7FourForm_def [IsManifold I 1 M] (Ψ : SmoothForm I M ℝ 4) :
    IsSpin7FourForm Ψ =
      (∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8),
        stdCayleyForm.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
          Ψ.1 x) :=
  rfl

@[simp, grind =]
theorem isSpin7FourForm_iff [IsManifold I 1 M] (Ψ : SmoothForm I M ℝ 4) :
    IsSpin7FourForm Ψ ↔
      ∀ x : M, ∃ L : TangentSpace I x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8),
        stdCayleyForm.compContinuousLinearMap L.toContinuousLinearEquiv.toContinuousLinearMap =
          Ψ.1 x :=
  Iff.rfl

/-- A $\mathrm{Spin}(7)$ $4$-form is nonzero at every point of `M`. -/
theorem IsSpin7FourForm.apply_ne_zero [IsManifold I 1 M] {Ψ : SmoothForm I M ℝ 4}
    (hΨ : IsSpin7FourForm Ψ) (x : M) : Ψ.1 x ≠ 0 := by
  obtain ⟨L, hL⟩ := hΨ x
  intro hz
  apply stdCayleyForm_ne_zero
  rw [← compContinuousLinearMap_symm_eq_of_eq L hL, hz]
  ext v; simp

/-- Pullback along a diffeomorphism preserves `IsSpin7FourForm`. -/
theorem IsSpin7FourForm.mpullback [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] (f : N ≃ₘ⟮J, I⟯ M) {Ψ : SmoothForm I M ℝ 4}
    (hΨ : IsSpin7FourForm Ψ) :
    IsSpin7FourForm (SmoothForm.mpullback f f.contMDiff Ψ) := by
  intro y
  obtain ⟨L, hL⟩ := hΨ (f y)
  obtain ⟨df, hdf⟩ := f.isInvertible_mfderiv (n := ∞) (by simp) (x := y)
  refine ⟨df.toLinearEquiv.trans L, ?_⟩
  ext v
  rw [SmoothForm.mpullback_apply, ← hL]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, ← hdf]
  rfl

/-- A smooth $4$-form `Ψ` on an oriented Riemannian $8$-manifold `(M, g, o)` is
*$\mathrm{Spin}(7)$-metric-compatible* if at every point `x : M` there is an orientation-preserving
linear isometry `L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)` pulling `stdCayleyForm`
back to `Ψ.1 x`. -/
@[expose] def IsSpin7MetricCompatible [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (Ψ : SmoothForm I M ℝ 4) (o : Manifold.Orientation I M (Fin 8)) : Prop :=
  ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8),
    stdCayleyForm.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ψ.1 x ∧
      _root_.Orientation.map (Fin 8) L.symm.toLinearEquiv spin7Orientation = o.orientationAt x

theorem isSpin7MetricCompatible_def [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (Ψ : SmoothForm I M ℝ 4) (o : Manifold.Orientation I M (Fin 8)) :
    IsSpin7MetricCompatible Ψ o =
      (∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8),
        stdCayleyForm.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ψ.1 x ∧
          _root_.Orientation.map (Fin 8) L.symm.toLinearEquiv spin7Orientation =
            o.orientationAt x) :=
  rfl

@[simp, grind =]
theorem isSpin7MetricCompatible_iff [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (Ψ : SmoothForm I M ℝ 4) (o : Manifold.Orientation I M (Fin 8)) :
    IsSpin7MetricCompatible Ψ o ↔
      ∀ x : M, ∃ L : TangentSpace I x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8),
        stdCayleyForm.compContinuousLinearMap L.toLinearIsometry.toContinuousLinearMap = Ψ.1 x ∧
          _root_.Orientation.map (Fin 8) L.symm.toLinearEquiv spin7Orientation =
            o.orientationAt x :=
  Iff.rfl

/-- A metric-compatible $\mathrm{Spin}(7)$ $4$-form is in particular a $\mathrm{Spin}(7)$
$4$-form. -/
theorem IsSpin7MetricCompatible.isSpin7FourForm [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {Ψ : SmoothForm I M ℝ 4} {o : Manifold.Orientation I M (Fin 8)}
    (hΨ : IsSpin7MetricCompatible Ψ o) : IsSpin7FourForm Ψ := fun x ↦ by
  obtain ⟨L, hL, -⟩ := hΨ x
  refine ⟨L.toLinearEquiv, ?_⟩
  ext v; exact DFunLike.congr_fun hL v

/-- Every metric-compatible $\mathrm{Spin}(7)$ $4$-form is self-dual: `⋆Ψ = Ψ`. -/
theorem IsSpin7MetricCompatible.hodgeStar_eq_self [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Ψ : SmoothForm I M ℝ 4} {o : Manifold.Orientation I M (Fin 8)}
    (hΨ : IsSpin7MetricCompatible Ψ o) :
    SmoothForm.hodgeStar o (by decide : 4 + 4 = 8) Ψ = Ψ := by
  ext x v
  obtain ⟨L, hL, ho⟩ := hΨ x
  have hfact := o.fact_finrank_tangentSpace x
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8) := ⟨finrank_euclideanSpace_fin⟩
  rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, ← hL,
    formHodgeStar_compContinuousLinearMap_of_linearIsometryEquiv
      (hV := (by decide : 4 + 4 = 8).trans hfact.out.symm)
      (hW := by simp) L (o.orientationAt x) spin7Orientation ho
      stdCayleyForm,
    formHodgeStar_stdCayleyForm]

omit [FiniteDimensional ℝ E] in
/-- A smooth $4$-form `Ψ` on an $8$-manifold `M` is *torsion-free* (as a $\mathrm{Spin}(7)$
$4$-form) if `dΨ = 0`. -/
@[expose] def IsTorsionFreeSpin7 [IsManifold I 2 M] (Ψ : SmoothForm I M ℝ 4) : Prop :=
  mextDerivₗ I 4 Ψ = 0

omit [FiniteDimensional ℝ E] in
theorem isTorsionFreeSpin7_def [IsManifold I 2 M] (Ψ : SmoothForm I M ℝ 4) :
    IsTorsionFreeSpin7 Ψ = (mextDerivₗ I 4 Ψ = 0) :=
  rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem isTorsionFreeSpin7_iff [IsManifold I 2 M] (Ψ : SmoothForm I M ℝ 4) :
    IsTorsionFreeSpin7 Ψ ↔ mextDerivₗ I 4 Ψ = 0 :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Pullback along a smooth map preserves closedness of $4$-forms. -/
theorem IsTorsionFreeSpin7.mpullback [IsManifold I 2 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 2 N] (f : N → M) (hf : ContMDiff J I ∞ f) {Ψ : SmoothForm I M ℝ 4}
    (hΨ : IsTorsionFreeSpin7 Ψ) :
    IsTorsionFreeSpin7 (SmoothForm.mpullback f hf Ψ) := by
  rw [isTorsionFreeSpin7_iff, SmoothForm.mextDerivₗ_mpullback, hΨ, map_zero]

end Spin7Manifold

/-! ### 2. Boundary normal contraction and extension compatibility (`ExtendsG2Form`) -/

section BoundaryExtension

/-- Contract a rough `(k + 1)`-form on a manifold with boundary `W` with a vector field
`ν` defined along `∂W`, and pull back to the boundary manifold `(𝓡∂ (n + 1)).boundary W`. -/
def boundaryNormalContract {n k : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) 1 W]
    (ν : (y : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡∂ (n + 1)) (y : W))
    (Ψ : RoughForm (𝓡∂ (n + 1)) W ℝ (k + 1)) :
    RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary W) ℝ k :=
  fun y ↦ (ContinuousAlternatingMap.curryLeftTopological (Ψ (y : W)) (ν y)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) Subtype.val y)

@[simp, grind =]
theorem boundaryNormalContract_apply {n k : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) 1 W]
    (ν : (y : (𝓡∂ (n + 1)).boundary W) → TangentSpace (𝓡∂ (n + 1)) (y : W))
    (Ψ : RoughForm (𝓡∂ (n + 1)) W ℝ (k + 1))
    (y : (𝓡∂ (n + 1)).boundary W)
    (v : Fin k → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y) :
    boundaryNormalContract ν Ψ y v =
      Ψ (y : W) (Matrix.vecCons (ν y)
        (fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) Subtype.val y (v i))) := by
  rw [boundaryNormalContract, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeftTopological_apply_apply]
  rfl

/-- Contracting along a global vector field `V` on `W` and restricting to `∂W` coincides with
`boundaryNormalContract` along the boundary restriction of `V`. -/
theorem boundaryNormalContract_eq_boundaryRestriction_interior {n k : ℕ} {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
    [IsManifold (𝓡∂ (n + 1)) 1 W]
    (V : (x : W) → TangentSpace (𝓡∂ (n + 1)) x)
    (Ψ : RoughForm (𝓡∂ (n + 1)) W ℝ (k + 1)) :
    boundaryNormalContract (fun y ↦ V (y : W)) Ψ =
      TauCeti.boundaryRestriction (RoughForm.interior V Ψ) := by
  ext y v; simp [TauCeti.boundaryRestriction_apply]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 8) W]
  [IsManifold (𝓡∂ 8) ∞ W] [RiemannianBundle (fun x : W ↦ TangentSpace (𝓡∂ 8) x)]
  {E_Y H_Y Y : Type*} [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y] [FiniteDimensional ℝ E_Y]
  [TopologicalSpace H_Y] {I_Y : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y] [IsManifold I_Y ∞ Y]
  [RiemannianBundle (fun y : Y ↦ TangentSpace I_Y y)]
  [IsContMDiffRiemannianBundle I_Y ∞ E_Y (fun y : Y ↦ TangentSpace I_Y y)]

/-- Boundary extension compatibility between a $\mathrm{Spin}(7)$ $4$-form `Ψ` on an $8$-manifold
with boundary `W` and a $G_2$ $3$-form `φ` on an oriented Riemannian $7$-manifold `(Y, oY)` via a
diffeomorphism `e : Y ≃ₘ ∂W`: `Ψ` is a $\mathrm{Spin}(7)$ $4$-form, and there exists a unit normal
field `ν` along `∂W` such that `e^* ((ι_ν Ψ)|_{∂W}) = φ` and `e^* (Ψ|_{∂W}) = ⋆₇ φ`. -/
@[expose] def ExtendsG2Form (oY : Manifold.Orientation I_Y Y (Fin 7))
    (Ψ : SmoothForm (𝓡∂ 8) W ℝ 4)
    (e : Y ≃ₘ⟮I_Y, 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))⟯ ((𝓡∂ 8).boundary W))
    (φ : SmoothForm I_Y Y ℝ 3) : Prop :=
  IsSpin7FourForm Ψ ∧
    ∃ ν : (y : (𝓡∂ 8).boundary W) → TangentSpace (𝓡∂ 8) (y : W),
      (∀ y, ‖ν y‖ = 1) ∧
      (∀ y (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y),
        ⟪ν y, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (𝓡∂ 8) Subtype.val y v⟫_ℝ = 0) ∧
      mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e (boundaryNormalContract ν Ψ.1) = φ.1 ∧
      mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e (TauCeti.boundaryRestriction Ψ.1) =
        (SmoothForm.hodgeStar oY (by decide : 3 + 4 = 7) φ).1

theorem extendsG2Form_def (oY : Manifold.Orientation I_Y Y (Fin 7))
    (Ψ : SmoothForm (𝓡∂ 8) W ℝ 4)
    (e : Y ≃ₘ⟮I_Y, 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))⟯ ((𝓡∂ 8).boundary W))
    (φ : SmoothForm I_Y Y ℝ 3) :
    ExtendsG2Form oY Ψ e φ =
      (IsSpin7FourForm Ψ ∧
        ∃ ν : (y : (𝓡∂ 8).boundary W) → TangentSpace (𝓡∂ 8) (y : W),
          (∀ y, ‖ν y‖ = 1) ∧
          (∀ y (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y),
            ⟪ν y, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (𝓡∂ 8) Subtype.val y v⟫_ℝ = 0) ∧
          mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e
            (boundaryNormalContract ν Ψ.1) = φ.1 ∧
          mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e (TauCeti.boundaryRestriction Ψ.1) =
            (SmoothForm.hodgeStar oY (by decide : 3 + 4 = 7) φ).1) :=
  rfl

@[simp, grind =]
theorem extendsG2Form_iff (oY : Manifold.Orientation I_Y Y (Fin 7))
    (Ψ : SmoothForm (𝓡∂ 8) W ℝ 4)
    (e : Y ≃ₘ⟮I_Y, 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))⟯ ((𝓡∂ 8).boundary W))
    (φ : SmoothForm I_Y Y ℝ 3) :
    ExtendsG2Form oY Ψ e φ ↔
      IsSpin7FourForm Ψ ∧
        ∃ ν : (y : (𝓡∂ 8).boundary W) → TangentSpace (𝓡∂ 8) (y : W),
          (∀ y, ‖ν y‖ = 1) ∧
          (∀ y (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y),
            ⟪ν y, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (𝓡∂ 8) Subtype.val y v⟫_ℝ = 0) ∧
          mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e
            (boundaryNormalContract ν Ψ.1) = φ.1 ∧
          mpullback I_Y 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) e (TauCeti.boundaryRestriction Ψ.1) =
            (SmoothForm.hodgeStar oY (by decide : 3 + 4 = 7) φ).1 :=
  Iff.rfl

/-- If a torsion-free $\mathrm{Spin}(7)$ $4$-form `Ψ` on `W` extends `(Y, φ)`, then `φ` is
coclosed (`IsCoclosedG2 oY φ`). -/
theorem ExtendsG2Form.isCoclosedG2_of_isTorsionFreeSpin7
    {oY : Manifold.Orientation I_Y Y (Fin 7)} {Ψ : SmoothForm (𝓡∂ 8) W ℝ 4}
    {e : Y ≃ₘ⟮I_Y, 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))⟯ ((𝓡∂ 8).boundary W)}
    {φ : SmoothForm I_Y Y ℝ 3}
    (hext : ExtendsG2Form oY Ψ e φ) (htf : IsTorsionFreeSpin7 Ψ) :
    IsCoclosedG2 oY φ := by
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) ∞ ((𝓡∂ 8).boundary W) :=
    TauCeti.isManifold_boundary (n := 7) (k := ∞) W
  obtain ⟨-, -, -, -, -, hstar⟩ := hext
  rw [isCoclosedG2_iff]
  apply Subtype.ext
  rw [mextDerivₗ_apply, ← hstar]
  have hsm : IsSmoothBundleForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))) (F := ℝ)
      (V := Bundle.Trivial ((𝓡∂ 8).boundary W) ℝ) 1 (TauCeti.boundaryRestriction Ψ.1) :=
    (isSmoothBundleForm_def 1 _).mpr
      ((Ψ.isSmoothForm.boundaryRestriction).contMDiff.of_le (by simp))
  rw [← TauCeti.mpullback_mextDeriv (e.contMDiff.of_le (by simp)) hsm,
    ← TauCeti.boundaryRestriction_mextDeriv (Ψ.isSmoothForm.of_le (by simp))]
  have hdΨ : mextDeriv Ψ.1 = 0 := by rw [← mextDerivₗ_apply, htf]; rfl
  rw [hdΨ, TauCeti.boundaryRestriction_zero, TauCeti.mpullback_zero]; rfl

/-- Negative boundary witness: whenever `∂W` is nonempty, no `Ψ` can satisfy `ExtendsG2Form`
with the zero $3$-form `0`. -/
theorem not_extendsG2Form_zero [Nonempty ((𝓡∂ 8).boundary W)]
    (oY : Manifold.Orientation I_Y Y (Fin 7)) (Ψ : SmoothForm (𝓡∂ 8) W ℝ 4)
    (e : Y ≃ₘ⟮I_Y, 𝓘(ℝ, EuclideanSpace ℝ (Fin 7))⟯ ((𝓡∂ 8).boundary W)) :
    ¬ ExtendsG2Form oY Ψ e 0 := by
  rintro ⟨hΨ, ν, hnorm, horth, hcontract, hrest⟩
  obtain ⟨y₀⟩ := ‹Nonempty ((𝓡∂ 8).boundary W)›
  have hstar0 :
      (SmoothForm.hodgeStar oY (by decide : 3 + 4 = 7) (0 : SmoothForm I_Y Y ℝ 3)).1 = 0 := by
    rw [map_zero]; rfl
  rw [hstar0] at hrest
  have hcon_y : boundaryNormalContract ν Ψ.1 y₀ = 0 := by
    have h1 := congrFun (TauCeti.mpullback_symm_mpullback (n := ∞) (by simp) e
      (boundaryNormalContract ν Ψ.1)) y₀
    rw [hcontract, Submodule.coe_zero, TauCeti.mpullback_zero] at h1
    exact h1.symm
  have hrest_y : TauCeti.boundaryRestriction Ψ.1 y₀ = 0 := by
    have h1 := congrFun (TauCeti.mpullback_symm_mpullback (n := ∞) (by simp) e
      (TauCeti.boundaryRestriction Ψ.1)) y₀
    rw [hrest, TauCeti.mpullback_zero] at h1
    exact h1.symm
  let df := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) (𝓡∂ 8)
    (Subtype.val : (𝓡∂ 8).boundary W → W) y₀
  have hdf_inj : Function.Injective df :=
    (TauCeti.isImmersion_subtypeVal_boundary (n := 7) (k := ∞) W).mfderiv_injective
      (by simp) y₀
  let bB : Basis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y₀) := stdBasis7.toBasis
  let fam : Fin 8 → TangentSpace (𝓡∂ 8) (y₀ : W) := Fin.cons (ν y₀) (fun i ↦ df (bB i))
  have hfam_li : LinearIndependent ℝ fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 = 0 := by
      have hinner := congrArg (inner ℝ (ν y₀)) hc
      rw [inner_zero_right, inner_sum, Fin.sum_univ_succ] at hinner
      have hν_self : ⟪ν y₀, ν y₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm y₀, one_pow]
      have hrest_sum : ∑ i : Fin 7, ⟪ν y₀, c i.succ • fam i.succ⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_right, show fam i.succ = df (bB i) from rfl, horth y₀ (bB i),
            mul_zero]
      rwa [real_inner_smul_right, show fam 0 = ν y₀ from rfl, hν_self, mul_one, hrest_sum,
        add_zero] at hinner
    have hc_tail : df (∑ i : Fin 7, c i.succ • bB i) = 0 := by
      rw [Fin.sum_univ_succ, h0, zero_smul, zero_add] at hc
      simpa only [fam, Fin.cons_succ, map_sum, map_smul] using hc
    have htail := hdf_inj (hc_tail.trans (map_zero df).symm)
    exact Fin.cases h0 fun i ↦
      (Fintype.linearIndependent_iff.mp bB.linearIndependent) (fun i ↦ c i.succ) htail i
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 8) (y₀ : W)) = 8 := by
    simp [TauCeti.finrank_tangentSpace]
  let bT : Basis (Fin 8) ℝ (TangentSpace (𝓡∂ 8) (y₀ : W)) :=
    basisOfLinearIndependentOfCardEqFinrank' fam hfam_li (by simp [hfin])
  have hzero : Ψ.1 (y₀ : W) = 0 := by
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine bT.ext_alternating fun f _ ↦ ?_
    change Ψ.1 (y₀ : W) (bT ∘ f) = 0
    by_cases hex : ∃ r : Fin 4, f r = 0
    · obtain ⟨r, hr⟩ := hex
      by_cases hex2 : ∃ r' : Fin 4, r' ≠ r ∧ f r' = 0
      · obtain ⟨r', hrr', hr'⟩ := hex2
        exact (Ψ.1 (y₀ : W)).map_eq_zero_of_eq (bT ∘ f)
          (by simp only [Function.comp_apply, hr, hr']) hrr'
      · push Not at hex2
        let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 r
        have hswap := (Ψ.1 (y₀ : W)).toAlternatingMap.map_perm (bT ∘ f) σ
        have hne_succ : ∀ i : Fin 3, σ i.succ ≠ r := fun i h ↦ by
          have h1 := congrArg σ h
          simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
          exact Fin.succ_ne_zero i h1
        have hnz : ∀ i : Fin 3, f (σ i.succ) ≠ 0 := fun i hj0 ↦
          hex2 (σ i.succ) (hne_succ i) hj0
        let g : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y₀ := fun i ↦
          bB ((f (σ i.succ)).pred (hnz i))
        have hvec : (bT ∘ f) ∘ σ = Matrix.vecCons (ν y₀) (fun i ↦ df (g i)) := by
          funext a
          refine Fin.cases (by simp [σ, hr, bT, fam]) (fun i ↦ ?_) a
          simp only [Function.comp_apply, Matrix.cons_val_succ]
          change bT (f (σ i.succ)) = df (bB ((f (σ i.succ)).pred (hnz i)))
          rw [coe_basisOfLinearIndependentOfCardEqFinrank']
          conv_lhs => rw [← Fin.succ_pred (f (σ i.succ)) (hnz i)]
          rfl
        have hcon_eval := DFunLike.congr_fun hcon_y g
        simp only [boundaryNormalContract_apply, ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply] at hcon_eval
        rw [← hvec] at hcon_eval
        change (Ψ.1 (y₀ : W)).toAlternatingMap ((bT ∘ f) ∘ σ) = 0 at hcon_eval
        rw [hswap] at hcon_eval
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · simpa [hs] using hcon_eval
        · simpa [hs] using hcon_eval
    · push Not at hex
      let g : Fin 4 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 7)) y₀ :=
        fun r ↦ bB ((f r).pred (hex r))
      have hvec : bT ∘ f = fun r ↦ df (g r) := funext fun r ↦ by
        change bT (f r) = df (bB ((f r).pred (hex r)))
        rw [coe_basisOfLinearIndependentOfCardEqFinrank']
        conv_lhs => rw [← Fin.succ_pred (f r) (hex r)]
        exact Fin.cons_succ (α := fun _ ↦ TangentSpace (𝓡∂ 8) (y₀ : W))
          (ν y₀) (fun i ↦ df (bB i)) ((f r).pred (hex r))
      rw [hvec]
      simpa only [TauCeti.boundaryRestriction_apply, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply] using DFunLike.congr_fun hrest_y g
  exact hΨ.apply_ne_zero (y₀ : W) hzero

end BoundaryExtension

/-! ### 3. Concrete $\mathrm{Spin}(7)$ and half-space boundary witnesses -/

section Spin7Witnesses

/-- Constant standard Cayley $4$-form on `EuclideanSpace ℝ (Fin 8)`. -/
def constCayleyForm :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) (EuclideanSpace ℝ (Fin 8)) ℝ 4 :=
  SmoothForm.const stdCayleyForm

@[simp]
theorem constCayleyForm_apply (x : EuclideanSpace ℝ (Fin 8))
    (v : Fin 4 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) x) :
    constCayleyForm.1 x v = stdCayleyForm (fun i ↦ NormedSpace.fromTangentSpace x (v i)) :=
  SmoothForm.const_apply stdCayleyForm x v

/-- The standard constant model orientation on `EuclideanSpace ℝ (Fin 8)`. -/
def stdManifoldOrientation8 :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) (EuclideanSpace ℝ (Fin 8)) (Fin 8) :=
  Manifold.Orientation.model spin7Orientation (by simp)

@[simp]
theorem orientationAt_stdManifoldOrientation8 (x : EuclideanSpace ℝ (Fin 8)) :
    stdManifoldOrientation8.orientationAt x = spin7Orientation :=
  Manifold.Orientation.orientationAt_model spin7Orientation _ x

private def tangentSpaceV8Isometry (x : EuclideanSpace ℝ (Fin 8)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
  { (NormedSpace.fromTangentSpace x).toLinearEquiv with
    norm_map' := fun v ↦ (norm_tangentSpace_vectorSpace (v := v)).symm }

/-- Positive witness: `constCayleyForm` on `EuclideanSpace ℝ (Fin 8)` is an `IsSpin7FourForm`. -/
theorem isSpin7FourForm_constCayleyForm : IsSpin7FourForm constCayleyForm := fun x ↦ by
  refine ⟨(NormedSpace.fromTangentSpace x).toLinearEquiv, ?_⟩
  ext v; rw [constCayleyForm_apply]; rfl

/-- Positive witness: `constCayleyForm` is metric-compatible with the Euclidean metric and
`stdManifoldOrientation8`. -/
theorem isSpin7MetricCompatible_constCayleyForm :
    IsSpin7MetricCompatible constCayleyForm stdManifoldOrientation8 := fun x ↦ by
  refine ⟨tangentSpaceV8Isometry x, ?_, ?_⟩
  · ext v; rw [constCayleyForm_apply]; rfl
  · rw [orientationAt_stdManifoldOrientation8]
    exact congrArg (fun e ↦ e spin7Orientation) (_root_.Orientation.map_refl (Fin 8))

/-- Positive witness: `constCayleyForm` on `EuclideanSpace ℝ (Fin 8)` is torsion-free
(`IsTorsionFreeSpin7`). -/
theorem isTorsionFreeSpin7_constCayleyForm : IsTorsionFreeSpin7 constCayleyForm := by
  rw [isTorsionFreeSpin7_iff]; apply Subtype.ext; rw [mextDerivₗ_apply]
  rw [show constCayleyForm.1 = (fun _ ↦ stdCayleyForm) from by
    ext x v; rw [constCayleyForm_apply]; rfl]
  exact TauCeti.mextDeriv_const stdCayleyForm

/-- Negative witness: the zero $4$-form on any nonempty $8$-manifold fails `IsSpin7FourForm`. -/
theorem not_isSpin7FourForm_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Nonempty M] :
    ¬ IsSpin7FourForm (0 : SmoothForm I M ℝ 4) := fun h ↦
  h.apply_ne_zero (Classical.arbitrary M) rfl

private lemma hasMFDerivAt_modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n]
    (x : EuclideanHalfSpace n) :
    HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨(𝓡∂ n).continuous.continuousAt, ?_⟩
  have hwrite : writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x (𝓡∂ n) =ᶠ[
      𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [writtenInExtChartAt, Function.comp_def, id_eq, extChartAt,
      OpenPartialHomeomorph.extend_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
    exact (𝓡∂ n).right_inv hz
  exact (hasFDerivAt_id _).hasFDerivWithinAt.congr_of_eventuallyEq hwrite
    ((𝓡∂ n).right_inv (mem_range_self x))

/-- Standard Euclidean Riemannian metric on the half-space `EuclideanHalfSpace (n + 1)`. -/
def halfSpaceEuclideanMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : EuclideanHalfSpace (n + 1) ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  TauCeti.inducedRiemannianMetric (I := 𝓡∂ (n + 1)) (M := EuclideanHalfSpace (n + 1)) (n := ∞)
    (𝓡∂ (n + 1) : EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (𝓡∂ (n + 1)).contMDiff
    (fun x ↦ by
      have hmf : mvfderiv (𝓡∂ (n + 1))
          (𝓡∂ (n + 1) : EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) x =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
        ext v
        rw [mvfderiv_apply_eq_mfderiv_apply,
          (hasMFDerivAt_modelWithCornersEuclideanHalfSpace (n + 1) x).mfderiv]
        rfl
      rw [hmf]; exact fun _ _ h ↦ h)

@[simp]
theorem halfSpaceEuclideanMetric_inner (n : ℕ) (x : EuclideanHalfSpace (n + 1))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (halfSpaceEuclideanMetric n).inner x v w =
      ⟪tangentSpaceCastModel (𝓡∂ (n + 1)) x v,
        tangentSpaceCastModel (𝓡∂ (n + 1)) x w⟫_ℝ := by
  rw [halfSpaceEuclideanMetric, TauCeti.inducedRiemannianMetric_inner]
  have hmf : ∀ u : TangentSpace (𝓡∂ (n + 1)) x,
      mvfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) x u = tangentSpaceCastModel (𝓡∂ (n + 1)) x u := fun u ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply,
      (hasMFDerivAt_modelWithCornersEuclideanHalfSpace (n + 1) x).mfderiv]; rfl
  rw [hmf v, hmf w]

/-- Canonical diffeomorphism between `EuclideanSpace ℝ (Fin n)` and the boundary
`(𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))`. -/
def halfSpaceBoundaryDiffeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ ((𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) where
  toFun y := ⟨TauCeti.EuclideanHalfSpace.boundaryParam n y, by
    rw [TauCeti.boundary_euclideanHalfSpace]; simp⟩
  invFun p := TauCeti.EuclideanHalfSpace.boundaryProj n p.1
  left_inv y := TauCeti.EuclideanHalfSpace.boundaryProj_boundaryParam y
  right_inv p := by
    apply Subtype.ext
    simpa only [TauCeti.EuclideanHalfSpace.boundaryProj_coe] using
      TauCeti.EuclideanHalfSpace.boundaryParam_boundaryProj
        (by simpa [TauCeti.boundary_euclideanHalfSpace] using p.2)
  contMDiff_toFun := by
    refine (TauCeti.contMDiff_iff_comp_subtypeVal_boundary (n := n) (k := ∞)).mpr ?_
    change ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.EuclideanHalfSpace.boundaryParam n y)
    rw [contMDiff_iff]
    refine ⟨TauCeti.EuclideanHalfSpace.continuous_boundaryParam, fun x y ↦ ?_⟩
    have hcoord : ((𝓡∂ (n + 1)) ∘ fun y ↦ TauCeti.EuclideanHalfSpace.boundaryParam n y) =
        TauCeti.euclideanHalfSpaceBoundaryParam n := by
      funext z
      change (TauCeti.EuclideanHalfSpace.boundaryParam n z).1 = _
      exact TauCeti.EuclideanHalfSpace.boundaryParam_coe z
    simpa [extChartAt, chartAt_self_eq, hcoord] using
      (TauCeti.euclideanHalfSpaceBoundaryParam n).contDiff.contDiffOn
  contMDiff_invFun := by
    intro p
    rw [contMDiffAt_iff_source]
    have hchart :
        (fun q : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) ↦
          TauCeti.EuclideanHalfSpace.boundaryProj n q.1) ∘
          (extChartAt (𝓡 n) p).symm =ᶠ[𝓝 (extChartAt (𝓡 n) p p)] id := by
      have ht := (chartAt (EuclideanSpace ℝ (Fin n)) p).open_target.mem_nhds
        ((chartAt (EuclideanSpace ℝ (Fin n)) p).map_source (mem_chart_source _ p))
      filter_upwards [ht] with z hz
      have hz' : TauCeti.EuclideanHalfSpace.boundaryParam n z ∈
          (chartAt (EuclideanHalfSpace (n + 1)) (p : EuclideanHalfSpace (n + 1))).target := by
        rwa [TauCeti.boundaryChartedSpace_chartAt_target _ p] at hz
      have hsymm := TauCeti.boundaryChartedSpace_chartAt_symm_apply
        (EuclideanHalfSpace (n + 1)) p hz'
      simp only [Function.comp_apply, id_eq, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe_symm] at hsymm ⊢
      rw [hsymm, chartAt_self_eq]
      exact TauCeti.EuclideanHalfSpace.boundaryProj_boundaryParam z
    rw [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact contDiffAt_id.congr_of_eventuallyEq hchart

private lemma mfderiv_halfSpaceBoundaryDiffeomorph (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (halfSpaceBoundaryDiffeomorph n) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hwrite :
      writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        x (halfSpaceBoundaryDiffeomorph n) = id := by
    funext z
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_def, id_eq]
    change chartAt (EuclideanSpace ℝ (Fin n)) ((halfSpaceBoundaryDiffeomorph n) x)
      ((halfSpaceBoundaryDiffeomorph n) z) = z
    rw [TauCeti.boundaryChartedSpace_chartAt_apply]
    change TauCeti.EuclideanHalfSpace.boundaryProj n
      (chartAt (EuclideanHalfSpace (n + 1)) _
        (TauCeti.EuclideanHalfSpace.boundaryParam n z)) = z
    rw [chartAt_self_eq]
    exact TauCeti.EuclideanHalfSpace.boundaryProj_boundaryParam z
  refine HasMFDerivAt.mfderiv ⟨(halfSpaceBoundaryDiffeomorph n).continuous.continuousAt, ?_⟩
  change HasFDerivWithinAt
    (writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      x (halfSpaceBoundaryDiffeomorph n))
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (range 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x x)
  rw [hwrite]
  exact (hasFDerivAt_id _).hasFDerivWithinAt

/-- Constant Cayley $4$-form on the Euclidean half-space `EuclideanHalfSpace 8`. -/
def halfSpaceCayleyForm : SmoothForm (𝓡∂ 8) (EuclideanHalfSpace 8) ℝ 4 :=
  SmoothForm.mpullback (M := EuclideanHalfSpace 8)
    (𝓡∂ 8 : EuclideanHalfSpace 8 → EuclideanSpace ℝ (Fin 8)) (𝓡∂ 8).contMDiff constCayleyForm

@[simp]
theorem halfSpaceCayleyForm_apply (x : EuclideanHalfSpace 8)
    (v : Fin 4 → TangentSpace (𝓡∂ 8) x) :
    halfSpaceCayleyForm.1 x v =
      stdCayleyForm (fun i ↦ tangentSpaceCastModel (𝓡∂ 8) x (v i)) := by
  rw [halfSpaceCayleyForm, SmoothForm.mpullback_apply, constCayleyForm_apply]
  congr 1; funext i
  rw [(hasMFDerivAt_modelWithCornersEuclideanHalfSpace 8 x).mfderiv]; rfl

/-- Positive witness: `halfSpaceCayleyForm` on `EuclideanHalfSpace 8` is an `IsSpin7FourForm`. -/
theorem isSpin7FourForm_halfSpaceCayleyForm : IsSpin7FourForm halfSpaceCayleyForm := fun x ↦ by
  refine ⟨(tangentSpaceCastModel (𝓡∂ 8) x).toLinearEquiv, ?_⟩
  ext v; simp; rfl

/-- Positive witness: `halfSpaceCayleyForm` on `EuclideanHalfSpace 8` is torsion-free
(`IsTorsionFreeSpin7`). -/
theorem isTorsionFreeSpin7_halfSpaceCayleyForm : IsTorsionFreeSpin7 halfSpaceCayleyForm := by
  rw [isTorsionFreeSpin7_iff, halfSpaceCayleyForm, SmoothForm.mextDerivₗ_mpullback]
  have htf : mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 8)) 4 constCayleyForm = 0 :=
    isTorsionFreeSpin7_constCayleyForm
  rw [htf, map_zero]

private lemma stdCayleyForm_curryLeft_e0 :
    stdCayleyForm.curryLeft (EuclideanSpace.basisFun (Fin 8) ℝ 0) =
      stdG2Form.compContinuousLinearMap spin7Proj := by
  rw [stdCayleyForm_def, cayleyG2Form_eq_stdG2Form]
  ext v
  rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h1 : (spin7Eta.wedge (stdG2Form.compContinuousLinearMap spin7Proj))
      (Matrix.vecCons (EuclideanSpace.basisFun (Fin 8) ℝ 0) v) =
      stdG2Form (fun i ↦ spin7Proj (v i)) := by
    let α : EuclideanSpace ℝ (Fin 8) [⋀^Fin (0 + 1)]→L[ℝ] ℝ := spin7Eta
    let β : EuclideanSpace ℝ (Fin 8) [⋀^Fin (2 + 1)]→L[ℝ] ℝ :=
      stdG2Form.compContinuousLinearMap spin7Proj
    have hcu := ContinuousAlternatingMap.curryLeftTopological_pairedWedge
      (E := EuclideanSpace ℝ (Fin 8)) (k := 0) (l := 2) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β
      (EuclideanSpace.basisFun (Fin 8) ℝ 0) v
    have hη : ContinuousAlternatingMap.curryLeftTopological α
        (EuclideanSpace.basisFun (Fin 8) ℝ 0) =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 8)) (Fin 0) 1 := by
      ext w
      simp [α, ContinuousAlternatingMap.curryLeftTopological_apply_apply, spin7Eta_apply,
        EuclideanSpace.basisFun_apply]
    have hφ : ContinuousAlternatingMap.curryLeftTopological β
        (EuclideanSpace.basisFun (Fin 8) ℝ 0) = 0 := by
      ext w
      simp only [β, ContinuousAlternatingMap.curryLeftTopological_apply_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      apply stdG2Form.map_coord_zero 0
      ext k; simp [EuclideanSpace.basisFun_apply]
    rw [ContinuousAlternatingMap.wedge_def,
      ← ContinuousAlternatingMap.curryLeftTopological_apply_apply (n := 0 + 1 + 2)]
    change ContinuousAlternatingMap.curryLeftTopological (n := 0 + 1 + 2)
        (ContinuousAlternatingMap.pairedWedge (k := 0 + 1) (l := 2 + 1)
          (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ α β)
        (EuclideanSpace.basisFun (Fin 8) ℝ 0) v = _
    rw [hcu, hη, hφ, ContinuousAlternatingMap.pairedWedge_zero_right,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left]
    simp [β]; rfl
  have h2 : ((spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form).compContinuousLinearMap
      spin7Proj) (Matrix.vecCons (EuclideanSpace.basisFun (Fin 8) ℝ 0) v) = 0 := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    apply (spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form).map_coord_zero 0
    ext k; simp [EuclideanSpace.basisFun_apply]
  change (spin7Eta.wedge (stdG2Form.compContinuousLinearMap spin7Proj))
      (Matrix.vecCons (EuclideanSpace.basisFun (Fin 8) ℝ 0) v) +
      ((spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form).compContinuousLinearMap spin7Proj)
        (Matrix.vecCons (EuclideanSpace.basisFun (Fin 8) ℝ 0) v) = _
  rw [h1, h2, add_zero]; rfl

private lemma stdCayleyForm_comp_boundaryParam :
    stdCayleyForm.compContinuousLinearMap (TauCeti.euclideanHalfSpaceBoundaryParam 7) =
      stdG2DualForm := by
  rw [stdCayleyForm_def, cayleyG2Form_eq_stdG2Form, ← spin7BaseHodgeStar_stdG2Form]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply]
  have h1 : (spin7Eta.wedge (stdG2Form.compContinuousLinearMap spin7Proj))
      (TauCeti.euclideanHalfSpaceBoundaryParam 7 ∘ v) = 0 := by
    change ((spin7Eta.wedge (stdG2Form.compContinuousLinearMap spin7Proj)).compContinuousLinearMap
      (TauCeti.euclideanHalfSpaceBoundaryParam 7)) v = 0
    rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
    have hη : spin7Eta.compContinuousLinearMap (TauCeti.euclideanHalfSpaceBoundaryParam 7) = 0 := by
      ext w; simp
    rw [hη, ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_zero_left]; rfl
  have h2 : ((spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form).compContinuousLinearMap
      spin7Proj) (TauCeti.euclideanHalfSpaceBoundaryParam 7 ∘ v) =
      spin7BaseHodgeStar (by omega : 3 + 4 = 7) stdG2Form v := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; ext k; simp
  rw [h1, h2, zero_add]

/-- Positive boundary witness: on `ℝ_≥0 × ℝ^7` (`EuclideanHalfSpace 8`), `halfSpaceCayleyForm`
extends `constG2Form` via `halfSpaceBoundaryDiffeomorph 7`. -/
theorem halfSpaceCayleyForm_extendsG2Form :
    let _ : RiemannianBundle (fun x : EuclideanHalfSpace 8 ↦ TangentSpace (𝓡∂ 8) x) :=
      ⟨(halfSpaceEuclideanMetric 7).toRiemannianMetric⟩
    ExtendsG2Form stdManifoldOrientation7 halfSpaceCayleyForm
      (halfSpaceBoundaryDiffeomorph 7) constG2Form := by
  let _ : RiemannianBundle (fun x : EuclideanHalfSpace 8 ↦ TangentSpace (𝓡∂ 8) x) :=
    ⟨(halfSpaceEuclideanMetric 7).toRiemannianMetric⟩
  refine ⟨isSpin7FourForm_halfSpaceCayleyForm,
    fun y ↦ (tangentSpaceCastModel (𝓡∂ 8) (y : EuclideanHalfSpace 8)).symm
      (EuclideanSpace.basisFun (Fin 8) ℝ 0),
    ?_, ?_, ?_, ?_⟩
  · intro y
    rw [norm_eq_sqrt_real_inner]
    change √((halfSpaceEuclideanMetric 7).inner (y : EuclideanHalfSpace 8) _ _) = 1
    rw [halfSpaceEuclideanMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 8) ℝ).orthonormal.1]; simp
  · intro y v
    change (halfSpaceEuclideanMetric 7).inner (y : EuclideanHalfSpace 8) _ _ = 0
    rw [halfSpaceEuclideanMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.mfderiv_subtypeVal_boundary, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_succ]
    simp only [EuclideanSpace.basisFun_apply, star_trivial, PiLp.single_apply,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
    exact TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero _
  · ext x v
    rw [TauCeti.mpullback_apply, boundaryNormalContract_apply, halfSpaceCayleyForm_apply,
      constG2Form_apply, mfderiv_halfSpaceBoundaryDiffeomorph, TauCeti.mfderiv_subtypeVal_boundary]
    have heval := DFunLike.congr_fun stdCayleyForm_curryLeft_e0
      (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryParam 7 (NormedSpace.fromTangentSpace x (v i)))
    simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] at heval
    have hp : (fun i ↦ spin7Proj (TauCeti.euclideanHalfSpaceBoundaryParam 7
        (NormedSpace.fromTangentSpace x (v i)))) =
        fun i ↦ NormedSpace.fromTangentSpace x (v i) := by funext i; ext k; simp
    rw [hp] at heval
    change stdCayleyForm (Matrix.vecCons (EuclideanSpace.basisFun (Fin 8) ℝ 0)
        (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryParam 7
          (NormedSpace.fromTangentSpace x (v i)))) =
      stdG2Form (fun i ↦ NormedSpace.fromTangentSpace x (v i))
    exact heval
  · ext x v
    rw [TauCeti.mpullback_apply, TauCeti.boundaryRestriction_apply, halfSpaceCayleyForm_apply,
      mfderiv_halfSpaceBoundaryDiffeomorph, TauCeti.mfderiv_subtypeVal_boundary,
      hodgeStar_constG2Form, SmoothForm.const_apply]
    exact DFunLike.congr_fun stdCayleyForm_comp_boundaryParam
      (fun i ↦ NormedSpace.fromTangentSpace x (v i))

/-- Negative boundary witness on `EuclideanHalfSpace 8`: `halfSpaceCayleyForm` does not extend
the zero $3$-form. -/
theorem not_halfSpaceCayleyForm_extendsG2Form_zero :
    let _ : RiemannianBundle (fun x : EuclideanHalfSpace 8 ↦ TangentSpace (𝓡∂ 8) x) :=
      ⟨(halfSpaceEuclideanMetric 7).toRiemannianMetric⟩
    ¬ ExtendsG2Form stdManifoldOrientation7 halfSpaceCayleyForm
      (halfSpaceBoundaryDiffeomorph 7) 0 := by
  let _ : RiemannianBundle (fun x : EuclideanHalfSpace 8 ↦ TangentSpace (𝓡∂ 8) x) :=
    ⟨(halfSpaceEuclideanMetric 7).toRiemannianMetric⟩
  have : Nonempty ((𝓡∂ 8).boundary (EuclideanHalfSpace 8)) :=
    ⟨⟨0, by rw [TauCeti.boundary_euclideanHalfSpace]; rfl⟩⟩
  exact not_extendsG2Form_zero stdManifoldOrientation7 halfSpaceCayleyForm
    (halfSpaceBoundaryDiffeomorph 7)

end Spin7Witnesses

end SpecialHolonomy
end
