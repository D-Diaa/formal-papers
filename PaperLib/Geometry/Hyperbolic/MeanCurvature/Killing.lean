/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Hyperbolic.MeanCurvature.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Killing Pushforward and Canonical Killing and Conformal Vector Fields on $\mathbb{H}^3$

Pushforward of Killing vector fields along Riemannian isometries (`TauCeti.Manifold.isomPushforward`
and `TauCeti.Manifold.IsKillingField.isomPushforward`), together with the canonical Killing and
conformal vector fields on the upper half-space model `TauCeti.UpperHalfSpace`:

* horizontal parabolic translations `constantHorizField` ($v \mapsto (v, 0)$),
* radial homotheties `homothetyField` ($x \partial_x + y \partial_y + z \partial_z$),
* vertical-axis rotations `verticalRotationField` ($-y \partial_x + x \partial_y$), and
* the vertical conformal coordinate field `conformalVerticalField` ($\partial_z$), with its exact
  covariant derivative $\nabla_u \partial_z = -z^{-1} u$ and gradient identities
  $\nabla(\mp z^{-1}) = \pm \partial_z$.

## Main declarations

* `TauCeti.Manifold.isomPushforward`, `TauCeti.Manifold.isomPushforward_apply`,
  `TauCeti.Manifold.contMDiff_isomPushforward`, `TauCeti.Manifold.IsKillingField.isomPushforward`.
* `TauCeti.UpperHalfSpace.constantHorizField`,
  `TauCeti.UpperHalfSpace.isKillingField_constantHorizField`.
* `TauCeti.UpperHalfSpace.homothetyField`, `TauCeti.UpperHalfSpace.contMDiff_homothetyField`,
  `TauCeti.UpperHalfSpace.isKillingField_homothetyField`.
* `TauCeti.UpperHalfSpace.verticalRotationField`,
  `TauCeti.UpperHalfSpace.contMDiff_verticalRotationField`,
  `TauCeti.UpperHalfSpace.isKillingField_verticalRotationField`.
* `TauCeti.UpperHalfSpace.conformalVerticalField`,
  `TauCeti.UpperHalfSpace.contMDiff_conformalVerticalField`,
  `TauCeti.UpperHalfSpace.leviCivitaConnection_conformalVerticalField`,
  `TauCeti.UpperHalfSpace.mgradient_neg_inv_height`,
  `TauCeti.UpperHalfSpace.mgradient_inv_height`.
-/

@[expose] public section

open Bundle CovariantDerivative Function Manifold Metric Set VectorField WithLp
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Isometry Pushforward of Smooth Vector Fields and Killing Fields -/

section KillingPushforward

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pushforward of a vector field `X` along a Riemannian isometry `Φ : Isom I M`. -/
def isomPushforward (Φ : Isom I M)
    (X : Π x : M, TangentSpace I x) (y : M) : TangentSpace I y :=
  mfderiv I I Φ (Φ.symm y) (X (Φ.symm y))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Unfolding formula for `TauCeti.Manifold.isomPushforward`. -/
@[simp]
theorem isomPushforward_apply (Φ : Isom I M)
    (X : Π x : M, TangentSpace I x) (y : M) :
    isomPushforward Φ X y = mfderiv I I Φ (Φ.symm y) (X (Φ.symm y)) := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem isomPushforward_eq_mpullback_symm (Φ : Isom I M)
    (X : Π x : M, TangentSpace I x) :
    isomPushforward Φ X = mpullback I I Φ.symm X := by
  funext y
  rw [isomPushforward_apply, mpullback_apply, ← Φ.coe_toDiffeomorph, Φ.coe_symm]
  have hR_inv : (mfderiv I I (Φ.toDiffeomorph.symm : M → M) y).IsInvertible :=
    Φ.toDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := y)
  refine (hR_inv.inverse_apply_self _).symm.trans (congrArg _ ?_)
  have hh := Φ.toDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp)
    (Φ.toDiffeomorph.symm y) (X (Φ.toDiffeomorph.symm y))
  rw [Φ.toDiffeomorph.apply_symm_apply] at hh
  exact hh

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mpullback_isomPushforward (Φ : Isom I M) (X : Π x : M, TangentSpace I x) :
    mpullback I I Φ (isomPushforward Φ X) = X := by
  funext w
  rw [mpullback_apply, isomPushforward_apply, Φ.symm_apply_apply]
  have hinv : (mfderiv I I (Φ : M → M) w).IsInvertible := by
    rw [← Φ.coe_toDiffeomorph]; exact Φ.toDiffeomorph.isInvertible_mfderiv (by simp) (x := w)
  exact hinv.inverse_apply_self _

/-- The pushforward of a smooth vector field by a Riemannian isometry is smooth. -/
theorem contMDiff_isomPushforward (Φ : Isom I M) {X : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) : CMDiff ∞ (T% (isomPushforward Φ X)) := by
  rw [isomPushforward_eq_mpullback_symm]
  have hc : ContMDiff I I ∞ (Φ.symm : M → M) := by
    rw [Φ.coe_symm]; exact Φ.toDiffeomorph.symm.contMDiff
  have hi : ∀ w : M, (mfderiv I I (Φ.symm : M → M) w).IsInvertible := fun w ↦ by
    rw [Φ.coe_symm]; exact Φ.toDiffeomorph.symm.isInvertible_mfderiv (by simp) (x := w)
  exact hX.mpullback_vectorField hc hi (by simp)

/-- A Riemannian isometry pushes forward a Killing field to a Killing field. -/
theorem IsKillingField.isomPushforward
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Φ : Isom I M) {X : Π x : M, TangentSpace I x}
    (hX : IsKillingField I X) : IsKillingField I (TauCeti.Manifold.isomPushforward Φ X) := by
  refine ⟨contMDiff_isomPushforward Φ hX.contMDiff, fun Y Z hY hZ y ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : M, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  let Y' := mpullback I I Φ Y
  let Z' := mpullback I I Φ Z
  have hΦ_cd : ContMDiff I I ∞ (Φ : M → M) := by
    rw [← Φ.coe_toDiffeomorph]; exact Φ.toDiffeomorph.contMDiff
  have hΦ_inv : ∀ w : M, (mfderiv I I (Φ : M → M) w).IsInvertible := fun w ↦ by
    rw [← Φ.coe_toDiffeomorph]; exact Φ.toDiffeomorph.isInvertible_mfderiv (by simp) (x := w)
  have hY' : CMDiff ∞ (T% Y') := hY.mpullback_vectorField hΦ_cd hΦ_inv (by simp)
  have hZ' : CMDiff ∞ (T% Z') := hZ.mpullback_vectorField hΦ_cd hΦ_inv (by simp)
  have hYw (w : M) : mfderiv I I Φ w (Y' w) = Y (Φ w) := (hΦ_inv w).self_apply_inverse _
  have hZw (w : M) : mfderiv I I Φ w (Z' w) = Z (Φ w) := (hΦ_inv w).self_apply_inverse _
  have hinner_fn : (fun w ↦ inner ℝ (Y' w) (Z' w)) = (fun z ↦ inner ℝ (Y z) (Z z)) ∘ Φ := by
    funext w
    rw [Function.comp_apply, ← Φ.inner_mfderiv w (Y' w) (Z' w), hYw w, hZw w]
  have hLHS := hX.mvfderiv_inner hY' hZ' x
  rw [hinner_fn, mvfderiv_comp_apply x (mdifferentiableAt_inner
      (hY.mdifferentiable (by simp) (Φ x)) (hZ.mdifferentiable (by simp) (Φ x)))
      (Φ.mdifferentiableAt x)] at hLHS
  have hXx : mfderiv I I Φ x (X x) = TauCeti.Manifold.isomPushforward Φ X (Φ x) := by
    rw [isomPushforward_apply, Φ.symm_apply_apply]
  have hbr (W : Π z : M, TangentSpace I z) (hW : CMDiff ∞ (T% W)) :
      mfderiv I I Φ x (mlieBracket I X (mpullback I I Φ W) x) =
        mlieBracket I (TauCeti.Manifold.isomPushforward Φ X) W (Φ x) := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    have h1 := mpullback_mlieBracket (I := I) (I' := I) (f := Φ) (n := ∞)
      ((contMDiff_isomPushforward Φ hX.contMDiff).mdifferentiable (by simp) (Φ x))
      (hW.mdifferentiable (by simp) (Φ x)) (hΦ_cd x)
      (by simp [minSmoothness_of_isRCLikeNormedField])
    rw [mpullback_isomPushforward] at h1
    rw [← h1, mpullback_apply, (hΦ_inv x).self_apply_inverse _]
  have hbrY := hbr Y hY
  have hbrZ := hbr Z hZ
  have hRHS1 : inner ℝ (mlieBracket I X Y' x) (Z' x) =
      inner ℝ (mlieBracket I (TauCeti.Manifold.isomPushforward Φ X) Y (Φ x)) (Z (Φ x)) := by
    rw [← Φ.inner_mfderiv x, hbrY, hZw x]
  have hRHS2 : inner ℝ (Y' x) (mlieBracket I X Z' x) =
      inner ℝ (Y (Φ x)) (mlieBracket I (TauCeti.Manifold.isomPushforward Φ X) Z (Φ x)) := by
    rw [← Φ.inner_mfderiv x, hYw x, hbrZ]
  rw [hXx, hRHS1, hRHS2] at hLHS
  exact hLHS

end KillingPushforward

end TauCeti.Manifold

namespace TauCeti.UpperHalfSpace

open TauCeti.Manifold

/-! ### 2. Canonical Killing and Conformal Vector Fields on Upper Half-Space -/

section KillingAndConformalFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- Constant horizontal parabolic Killing vector field `x ↦ (v, 0)` on `UpperHalfSpace E`.
For `E = ℝ²` and `v = (a, b)`, this is `ξ = a ∂_x + b ∂_y`. -/
def constantHorizField (v : E) (x : UpperHalfSpace E) : TangentSpace J x :=
  constantField (toLp 2 (v, (0 : ℝ))) x

omit [FiniteDimensional ℝ E] in
theorem constantHorizField_def (v : E) (x : UpperHalfSpace E) :
    constantHorizField v x = constantField (toLp 2 (v, (0 : ℝ))) x := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tangentSpaceCastModel_constantHorizField (v : E) (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (constantHorizField v x) = toLp 2 (v, (0 : ℝ)) := by
  simp [constantHorizField_def, constantField_apply]

/-- Every constant horizontal field `v ↦ (v, 0)` on `UpperHalfSpace E` is a Killing field. -/
theorem isKillingField_constantHorizField (v : E) :
    TauCeti.Manifold.IsKillingField J (constantHorizField v) := by
  refine ((isMetricCompatible_leviCivitaConnection J).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero J)).mpr ⟨contMDiff_constantField _, fun x u ↦ ?_⟩
  rw [inner_def]
  have hcon := tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt x
    (fun y ↦ tangentSpaceCastModel_constantHorizField v y)
    (hasFDerivAt_const (toLp 2 (v, (0 : ℝ))) (x : P)) u
  rw [hcon, zero_apply, zero_add, real_inner_smul_left, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : inner ℝ (toLp 2 ((0 : E), (1 : ℝ)) : P) (tangentSpaceCastModel J x u) =
      (tangentSpaceCastModel J x u).snd := by simp
  have hz : (toLp 2 (v, (0 : ℝ)) : P).snd = 0 := rfl
  rw [h1, hz, real_inner_comm (tangentSpaceCastModel J x u)]
  field_simp [(height_pos x).ne']
  ring

/-- Radial homothety Killing vector field `x ↦ x` (`∑ xᵢ ∂ᵢ + z ∂_z`) on `UpperHalfSpace E`,
generating hyperbolic translations `(x, z) ↦ e^t (x, z)`. -/
def homothetyField (x : UpperHalfSpace E) : TangentSpace J x :=
  (tangentSpaceCastModel J x).symm (x : P)

omit [FiniteDimensional ℝ E] in
theorem homothetyField_def (x : UpperHalfSpace E) :
    homothetyField x = (tangentSpaceCastModel J x).symm (x : P) := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tangentSpaceCastModel_homothetyField (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (homothetyField x) = (x : P) := rfl

/-- `homothetyField` is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_homothetyField : ContMDiff J (J).tangent ∞ (T% (homothetyField (E := E))) := by
  let b := Module.finBasis ℝ P
  have hsum : (homothetyField (E := E)) =
      fun y : UpperHalfSpace E ↦ ∑ i, (b.repr (y : P) i) • constantField (b i) y := by
    funext y
    apply (tangentSpaceCastModel J y).injective
    rw [tangentSpaceCastModel_homothetyField]
    simp only [map_sum, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (b.sum_repr (y : P)).symm
  rw [hsum]
  have hterm (i : Fin (Module.finrank ℝ P)) :
      ContMDiff J (J).tangent ∞
        (T% ((fun y : UpperHalfSpace E ↦ b.repr (y : P) i) • constantField (b i))) := by
    have hc : ContMDiff J 𝓘(ℝ) ∞ (fun y : UpperHalfSpace E ↦ b.repr (y : P) i) :=
      ((b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_coe.of_le le_top))
    exact hc.smul_section (contMDiff_constantField (b i))
  exact ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ hterm i

/-- The radial homothety vector field `x ∂_x + y ∂_y + z ∂_z` on `UpperHalfSpace E` is Killing. -/
theorem isKillingField_homothetyField :
    TauCeti.Manifold.IsKillingField J (homothetyField (E := E)) := by
  refine ((isMetricCompatible_leviCivitaConnection J).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero J)).mpr ⟨contMDiff_homothetyField, fun x u ↦ ?_⟩
  rw [inner_def]
  have hcon := tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt x
    (fun y ↦ tangentSpaceCastModel_homothetyField y)
    ((ContinuousLinearMap.id ℝ P).hasFDerivAt (x := (x : P))) u
  rw [hcon, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    inner_add_left, real_inner_smul_left, inner_sub_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : inner ℝ (toLp 2 ((0 : E), (1 : ℝ)) : P) (tangentSpaceCastModel J x u) =
      (tangentSpaceCastModel J x u).snd := by simp
  have h2 : (x : P).snd = height x := by simp
  rw [h1, h2, real_inner_comm (tangentSpaceCastModel J x u) (x : P)]
  have hne : height x ≠ 0 := (height_pos x).ne'
  field_simp [hne]
  ring

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "P₃" => WithLp 2 (ℝ² × ℝ)
local notation "J₃" => 𝓘(ℝ, P₃)

private def rotLinMap : P₃ →L[ℝ] P₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toLp 2 (toLp 2 ![-v.fst 1, v.fst 0], (0 : ℝ))
      map_add' := fun u v ↦ by
        apply (WithLp.ext_iff 2).mpr
        refine Prod.ext ?_ (by simp)
        ext k; fin_cases k <;> simp ; ring
      map_smul' := fun c v ↦ by
        apply (WithLp.ext_iff 2).mpr
        refine Prod.ext ?_ (by simp)
        ext k; fin_cases k <;> simp }

/-- Vertical-axis rotation Killing vector field `-y ∂_x + x ∂_y` on `UpperHalfSpace ℝ²`. -/
def verticalRotationField (x : UpperHalfSpace ℝ²) : TangentSpace J₃ x :=
  (tangentSpaceCastModel J₃ x).symm (toLp 2 (toLp 2 ![-(x : P₃).fst 1, (x : P₃).fst 0], (0 : ℝ)))

theorem verticalRotationField_def (x : UpperHalfSpace ℝ²) :
    verticalRotationField x =
      (tangentSpaceCastModel J₃ x).symm
        (toLp 2 (toLp 2 ![-(x : P₃).fst 1, (x : P₃).fst 0], (0 : ℝ))) := rfl

@[simp]
theorem tangentSpaceCastModel_verticalRotationField (x : UpperHalfSpace ℝ²) :
    tangentSpaceCastModel J₃ x (verticalRotationField x) =
      toLp 2 (toLp 2 ![-(x : P₃).fst 1, (x : P₃).fst 0], (0 : ℝ)) := rfl

/-- `verticalRotationField` is smooth on `UpperHalfSpace ℝ²`. -/
theorem contMDiff_verticalRotationField :
    ContMDiff J₃ (J₃).tangent ∞ (T% verticalRotationField) := by
  let b := Module.finBasis ℝ P₃
  have hsum : verticalRotationField =
      fun y : UpperHalfSpace ℝ² ↦ ∑ i, (b.repr (rotLinMap (y : P₃)) i) • constantField (b i) y := by
    funext y
    apply (tangentSpaceCastModel J₃ y).injective
    rw [tangentSpaceCastModel_verticalRotationField]
    simp only [map_sum, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (b.sum_repr (rotLinMap (y : P₃))).symm
  rw [hsum]
  have hterm (i : Fin (Module.finrank ℝ P₃)) :
      ContMDiff J₃ (J₃).tangent ∞
        (T% ((fun y : UpperHalfSpace ℝ² ↦ b.repr (rotLinMap (y : P₃)) i) •
          constantField (b i))) := by
    have hc : ContMDiff J₃ 𝓘(ℝ) ∞ (fun y : UpperHalfSpace ℝ² ↦ b.repr (rotLinMap (y : P₃)) i) :=
      (((b.coord i).toContinuousLinearMap.comp rotLinMap).contDiff.contMDiff.comp
        (contMDiff_coe.of_le le_top))
    exact hc.smul_section (contMDiff_constantField (b i))
  exact ContMDiff.sum_section (s := Finset.univ) fun i _ ↦ hterm i

/-- The vertical-axis rotation field `-y ∂_x + x ∂_y` on `UpperHalfSpace ℝ²` is Killing. -/
theorem isKillingField_verticalRotationField :
    TauCeti.Manifold.IsKillingField J₃ verticalRotationField := by
  refine ((isMetricCompatible_leviCivitaConnection J₃).isKillingField_iff_inner_self
    (torsion_leviCivitaConnection_eq_zero J₃)).mpr ⟨contMDiff_verticalRotationField, fun x u ↦ ?_⟩
  rw [inner_def]
  have hcon := tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt x
    (fun y ↦ tangentSpaceCastModel_verticalRotationField y)
    (rotLinMap.hasFDerivAt (x := (x : P₃))) u
  have hskew : inner ℝ (rotLinMap (tangentSpaceCastModel J₃ x u))
      (tangentSpaceCastModel J₃ x u) = 0 := by
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [rotLinMap]; ring
  have h1 : inner ℝ (toLp 2 ((0 : ℝ²), (1 : ℝ)) : P₃) (tangentSpaceCastModel J₃ x u) =
      (tangentSpaceCastModel J₃ x u).snd := by simp
  have h2 : (rotLinMap (x : P₃)).snd = 0 := rfl
  rw [hcon, inner_add_left, hskew, zero_add, real_inner_smul_left, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, h1, h2,
    real_inner_comm (tangentSpaceCastModel J₃ x u) (rotLinMap (x : P₃))]
  field_simp [(height_pos x).ne']
  ring

/-- Vertical conformal coordinate vector field `∂_z` on `UpperHalfSpace E`. -/
def conformalVerticalField (x : UpperHalfSpace E) : TangentSpace J x :=
  constantField (toLp 2 ((0 : E), (1 : ℝ))) x

omit [FiniteDimensional ℝ E] in
theorem conformalVerticalField_def (x : UpperHalfSpace E) :
    conformalVerticalField x = constantField (toLp 2 ((0 : E), (1 : ℝ))) x := rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem tangentSpaceCastModel_conformalVerticalField (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (conformalVerticalField x) = toLp 2 ((0 : E), (1 : ℝ)) := by
  simp [conformalVerticalField_def, constantField_apply]

/-- `conformalVerticalField` (`∂_z`) is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_conformalVerticalField :
    ContMDiff J (J).tangent ∞ (T% (conformalVerticalField (E := E))) :=
  contMDiff_constantField _

/-- `∇_u (∂_z) = -(height x)⁻¹ • u` on `UpperHalfSpace E`. -/
theorem leviCivitaConnection_conformalVerticalField (x : UpperHalfSpace E)
    (u : TangentSpace J x) :
    leviCivitaConnection J (UpperHalfSpace E) conformalVerticalField x u =
      (-(height x)⁻¹) • u := by
  apply (tangentSpaceCastModel J x).injective
  have hcon := tangentSpaceCastModel_leviCivitaConnection_of_hasFDerivAt x
    (fun y ↦ tangentSpaceCastModel_conformalVerticalField y)
    (hasFDerivAt_const (toLp 2 ((0 : E), (1 : ℝ))) (x : P)) u
  rw [hcon, zero_apply, zero_add, map_smul, neg_smul]
  have h1 : inner ℝ (tangentSpaceCastModel J x u) (toLp 2 ((0 : E), (1 : ℝ)) : P) =
      (tangentSpaceCastModel J x u).snd := by simp
  have hz : (toLp 2 ((0 : E), (1 : ℝ)) : P).snd = 1 := rfl
  rw [h1, hz, one_smul]
  module

private lemma mgradient_mul_inv_height (c : ℝ) (x : UpperHalfSpace E) :
    TauCeti.Manifold.mgradient J (fun y : UpperHalfSpace E ↦ c * (height y)⁻¹) x =
      (-c) • conformalVerticalField x := by
  refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
  have hi : HasDerivAt (fun t : ℝ ↦ c * t⁻¹) (-(c * (height x ^ 2)⁻¹))
      ((WithLp.sndL 2 ℝ E ℝ) (coe x)) := by
    simpa [inv_pow, mul_neg] using (hasDerivAt_inv (height_pos x).ne').const_mul c
  have hs : HasFDerivAt (fun p : P ↦ c * (p.snd)⁻¹)
      (-(c * (height x ^ 2)⁻¹) • WithLp.sndL 2 ℝ E ℝ) (coe x) := by
    simpa only [Function.comp_def, WithLp.sndL_apply] using
      hi.comp_hasFDerivAt (coe x) (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
  have heq : (fun y : UpperHalfSpace E ↦ c * (height y)⁻¹) = (fun p : P ↦ c * (p.snd)⁻¹) ∘ coe :=
    funext fun y ↦ by simp only [Function.comp_apply, snd_coe]
  rw [heq, mvfderiv_coe_comp_apply x hs v]
  simp only [smul_apply, WithLp.sndL_apply, smul_eq_mul, real_inner_smul_left, inner_def,
    tangentSpaceCastModel_conformalVerticalField]
  have hinner : inner ℝ (toLp 2 ((0 : E), (1 : ℝ)) : P) (tangentSpaceCastModel J x v) =
      (tangentSpaceCastModel J x v).snd := by simp
  rw [hinner]
  ring_nf

/-- On `UpperHalfSpace E`, `grad(-1 / z) = ∂_z`. -/
theorem mgradient_neg_inv_height (x : UpperHalfSpace E) :
    TauCeti.Manifold.mgradient J (fun y : UpperHalfSpace E ↦ -(height y)⁻¹) x =
      conformalVerticalField x := by
  have heq : (fun y : UpperHalfSpace E ↦ -(height y)⁻¹) =
      fun y : UpperHalfSpace E ↦ (-1 : ℝ) * (height y)⁻¹ := funext fun y ↦ by ring
  rw [heq, mgradient_mul_inv_height (-1) x]
  simp

/-- On `UpperHalfSpace E`, `grad(1 / z) = -∂_z`. -/
theorem mgradient_inv_height (x : UpperHalfSpace E) :
    TauCeti.Manifold.mgradient J (fun y : UpperHalfSpace E ↦ (height y)⁻¹) x =
      -conformalVerticalField x := by
  have heq : (fun y : UpperHalfSpace E ↦ (height y)⁻¹) =
      fun y : UpperHalfSpace E ↦ (1 : ℝ) * (height y)⁻¹ := funext fun y ↦ (one_mul _).symm
  rw [heq, mgradient_mul_inv_height 1 x]
  simp

end KillingAndConformalFields

end TauCeti.UpperHalfSpace
