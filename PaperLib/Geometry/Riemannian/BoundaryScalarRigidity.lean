/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Boundary Collar Interfaces and the `FlatClosedBall` Global Orthonormal Frame

Textbook Riemannian geometry interfaces for inward normal geodesic collars, strict boundary
convexity, and constant-curvature space-form targets, together with the canonical smooth global
orthonormal frame on the flat closed unit ball `FlatClosedBall d`, formalized under standard Lean
axioms.

## Main definitions

* `HasInwardNormalCollar`: existence of inward unit-speed normal geodesics along `∂M` disjoint from
  `∂M` on `(0, l]`, together with minimal inward normal geodesic representatives for points within
  distance `δ` of `∂M`.
* `IsStrictlyConvexBoundary`: positivity of the boundary second fundamental form on nonzero
  tangential vectors at every boundary point.
* `HasSpaceFormInwardCollar`: isometric embedding of `M` into a complete space form of constant
  sectional curvature `K`, combined with `HasInwardNormalCollar` and strict boundary convexity when
  `K ≤ 0`.
* `flatClosedBallGlobalFrame`: the smooth global orthonormal frame on `FlatClosedBall d` formed by
  the Riemannian gradients of the ambient Euclidean coordinate functions.

## Main results

* `flatClosedBallGlobalFrame_apply`: evaluation of `flatClosedBallGlobalFrame` as the Riemannian
  gradient of the `i`-th ambient coordinate function.
* `contMDiff_flatClosedBallGlobalFrame`: smoothness (`C^∞`) of each frame vector field in
  `flatClosedBallGlobalFrame`.
* `exists_continuous_globalFrame_of_diffeomorph_flatClosedBall`: pullback existence of a
  continuous global tangent frame on any smooth manifold with boundary diffeomorphic to
  `FlatClosedBall d`.

## References

* John M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018.
  DOI: `10.1007/978-3-319-91755-9`.
* Arthur L. Besse, *Einstein Manifolds*, Springer, 1987. DOI: `10.1007/978-3-540-74311-8`.
* Misha Gromov, *Dirac and Plateau billiards in domains with corners*, Central European Journal of
  Mathematics, 2014. DOI: `10.2478/s11533-013-0399-1`.
* Misha Gromov, *Metric Inequalities with Scalar Curvature*, Geometric and Functional Analysis,
  2018. DOI: `10.1007/s00039-018-0453-z`.
* John Lott, *Index theory for scalar curvature on manifolds with boundary*, Proceedings of the
  American Mathematical Society, 2021. DOI: `10.1090/proc/15551`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
  TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti

namespace PaperLib.Geometry.Riemannian

/-! ### 1. Inward Normal Collars, Strict Boundary Convexity, and Space-Form Targets -/

section BoundaryCollarInterfaces

/-- **Inward normal-geodesic collar condition**: every `x ∈ ∂M` admits an inward unit-speed normal
geodesic of length `l > 0` disjoint from `∂M` on `(0, l]`, and every point within `δ > 0` of `∂M`
is joined to `∂M` by such a minimal geodesic. -/
@[expose]
def HasInwardNormalCollar (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    [IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)] : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∃ δ l : ℝ, 0 < δ ∧ 0 < l ∧ ∀ (x : M) (hx : x ∈ (𝓡∂ (d + 1)).boundary M),
    (∃ γ : ℝ → M, IsGeodesicCurveOnFrom (𝓡∂ (d + 1)) γ (Ico 0 l) x (-unitOutwardNormal hx) ∧
      ∀ t ∈ Ioc 0 l, γ t ∉ (𝓡∂ (d + 1)).boundary M) ∧
    ∀ y : M, riemannianEDist (𝓡∂ (d + 1)) y x < ENNReal.ofReal δ →
      ∃ (x₀ : M) (hx₀ : x₀ ∈ (𝓡∂ (d + 1)).boundary M) (t₀ : ℝ), t₀ ∈ Ico 0 l ∧ ∃ γ₀ : ℝ → M,
        IsGeodesicCurveOnFrom (𝓡∂ (d + 1)) γ₀ (Ico 0 l) x₀ (-unitOutwardNormal hx₀) ∧
        γ₀ t₀ = y ∧ riemannianEDist (𝓡∂ (d + 1)) y x₀ = ENNReal.ofReal t₀

/-- **Strict boundary convexity**: at every boundary point `x ∈ ∂M` and every nonzero tangential
vector `v ∈ T_x(∂M)` (`⟪v, ν_out⟫ = 0`), the canonical boundary second fundamental form is strictly
positive: `0 < II_x(v, v)`. -/
@[expose]
def IsStrictlyConvexBoundary (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    [IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)] : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∀ (x : M) (hx : x ∈ (𝓡∂ (d + 1)).boundary M) (v : TangentSpace (𝓡∂ (d + 1)) x),
    v ≠ 0 → inner ℝ v (unitOutwardNormal hx) = 0 → 0 < boundarySecondFundamentalForm hx v v

/-- **Constant-curvature space-form target with inward normal collar**: `M` embeds isometrically
into a complete `(d + 1)`-space form of curvature `K`, satisfies `HasInwardNormalCollar d M`,
and has strictly convex boundary when `K ≤ 0`. -/
@[expose]
def HasSpaceFormInwardCollar.{u} (d : ℕ) (K : ℝ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)]
    [IsContMDiffRiemannianBundle (𝓡∂ (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun y : M ↦ TangentSpace (𝓡∂ (d + 1)) y)] : Prop :=
  (∃ (F_S : Type) (_ : NormedAddCommGroup F_S) (_ : NormedSpace ℝ F_S) (_ : FiniteDimensional ℝ F_S)
      (_ : Fact (Module.finrank ℝ F_S = d + 1)) (S : Type u) (_ : MetricSpace S)
      (_ : CompleteSpace S) (_ : ChartedSpace F_S S) (_ : IsManifold 𝓘(ℝ, F_S) ∞ S)
      (_ : RiemannianBundle (fun y : S ↦ TangentSpace 𝓘(ℝ, F_S) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F_S) ∞ F_S (fun y : S ↦ TangentSpace 𝓘(ℝ, F_S) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F_S) S),
      (leviCivitaConnection 𝓘(ℝ, F_S) S).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F_S)) K ∧
      ∃ ι_M : M → S, IsIsometricEmbedding (𝓡∂ (d + 1)) 𝓘(ℝ, F_S) ∞ ι_M) ∧
  HasInwardNormalCollar d M ∧
  (K ≤ 0 → IsStrictlyConvexBoundary d M)

end BoundaryCollarInterfaces

/-! ### 2. Global Orthonormal Frame on `FlatClosedBall d` -/

section FlatClosedBallGlobalFrame

private lemma flatClosedBall_gradCoord_mfderiv (d : ℕ) (i : Fin (d + 1)) (y : FlatClosedBall d) :
    NormedSpace.fromTangentSpace (flatClosedBallVal d y)
      (mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (flatClosedBallVal d) y
        (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y)) =
      EuclideanSpace.single i 1 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let _ : Fact (Module.finrank ℝ E = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  let u : FlatClosedBall d → ℝ := fun z ↦ flatClosedBallVal d z i
  let g := mgradient (𝓡∂ (d + 1)) u y
  have hu_eq : u = (fun z : E ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) ∘
      flatClosedBallVal d := by ext z; simp [u, EuclideanSpace.inner_single_left, one_mul]
  have hu_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
      (fun z : E ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) (flatClosedBallVal d y) :=
    ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contMDiff.mdifferentiable
      one_ne_zero) _
  have hiso := isLocalRiemannianIsometry_flatClosedBallVal d
  have hmg : mfderiv (𝓡∂ (d + 1)) 𝓘(ℝ, E) (flatClosedBallVal d) y g =
      mgradient 𝓘(ℝ, E) (fun z : E ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) z)
        (flatClosedBallVal d y) := by
    rw [show g = mgradient (𝓡∂ (d + 1)) ((fun z : E ↦
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) ∘ flatClosedBallVal d) y from by rw [← hu_eq]]
    exact hiso.mfderiv_mgradient_comp hu_md
  rw [hmg]
  apply ext_inner_right ℝ
  intro w
  let w' : TangentSpace 𝓘(ℝ, E) (flatClosedBallVal d y) :=
    (NormedSpace.fromTangentSpace (flatClosedBallVal d y)).symm w
  have hw' : NormedSpace.fromTangentSpace (flatClosedBallVal d y) w' = w :=
    (NormedSpace.fromTangentSpace (flatClosedBallVal d y)).apply_symm_apply w
  rw [← hw', ← inner_tangentSpace_vectorSpace, inner_mgradient, mvfderiv_eq_fderiv]
  have hf := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt (x := flatClosedBallVal d y)
  have hfeq : (fun z : E ↦ inner ℝ (EuclideanSpace.single i (1 : ℝ)) z) =
      ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := rfl
  rw [hfeq, hf.fderiv]; simp [hw']

private lemma flatClosedBallGlobalFrame_orthonormal (d : ℕ) (y : FlatClosedBall d) :
    Orthonormal ℝ
      (fun i : Fin (d + 1) ↦ mgradient (𝓡∂ (d + 1))
        (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hiso := (isLocalRiemannianIsometry_flatClosedBallVal d).inner_mfderiv y
      (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y)
      (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y)
    rw [norm_eq_sqrt_real_inner, ← hiso, inner_tangentSpace_vectorSpace,
      flatClosedBall_gradCoord_mfderiv, real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one,
      one_pow, Real.sqrt_one]
  · change inner ℝ
        (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y)
        (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z j) y) = 0
    rw [← (isLocalRiemannianIsometry_flatClosedBallVal d).inner_mfderiv y,
      inner_tangentSpace_vectorSpace, flatClosedBall_gradCoord_mfderiv,
      flatClosedBall_gradCoord_mfderiv, EuclideanSpace.inner_single_left]
    simp [hij]

/-- **Canonical smooth global orthonormal frame on `FlatClosedBall d`** formed by the Riemannian
gradients of the ambient Euclidean coordinate functions `y ↦ (flatClosedBallVal d y) i`. -/
def flatClosedBallGlobalFrame (d : ℕ) (y : FlatClosedBall d) :
    OrthonormalBasis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) y) :=
  let hon := flatClosedBallGlobalFrame_orthonormal d y
  have hcard : Fintype.card (Fin (d + 1)) = Module.finrank ℝ (TangentSpace (𝓡∂ (d + 1)) y) := by
    rw [Fintype.card_fin, _root_.TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]
  (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])

@[simp]
theorem flatClosedBallGlobalFrame_apply (d : ℕ) (y : FlatClosedBall d) (i : Fin (d + 1)) :
    flatClosedBallGlobalFrame d y i =
      mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) y := by
  simp only [flatClosedBallGlobalFrame, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

/-- Each vector field in `flatClosedBallGlobalFrame d` is `C^∞` (and in particular continuous) on
`FlatClosedBall d`. -/
theorem contMDiff_flatClosedBallGlobalFrame (d : ℕ) (i : Fin (d + 1)) :
    ContMDiff (𝓡∂ (d + 1)) (𝓡∂ (d + 1)).tangent (∞ : ℕ∞ω)
      (T% fun y : FlatClosedBall d ↦ flatClosedBallGlobalFrame d y i) := by
  have hf : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) ((∞ : ℕ∞ω) + 1)
      (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i) :=
    contMDiff_comp_flatClosedBallVal
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).contDiff
  have heq : (T% fun y : FlatClosedBall d ↦ flatClosedBallGlobalFrame d y i) =
      T% (mgradient (𝓡∂ (d + 1)) (fun z : FlatClosedBall d ↦ flatClosedBallVal d z i)) := by
    funext y; dsimp only; rw [flatClosedBallGlobalFrame_apply]
  rw [heq]
  exact contMDiff_mgradient (I := 𝓡∂ (d + 1)) (n := (∞ : ℕ∞ω)) hf

/-- Any smooth manifold-with-boundary diffeomorphic to `FlatClosedBall d` admits a continuous
global tangent frame obtained by pulling back `flatClosedBallGlobalFrame d`. -/
theorem exists_continuous_globalFrame_of_diffeomorph_flatClosedBall
    {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
    [IsManifold (𝓡∂ (d + 1)) ∞ N]
    (Φ : Diffeomorph (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) N (FlatClosedBall d) ∞) :
    ∃ frame : (x : N) → Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) x),
      ∀ i : Fin (d + 1), Continuous (fun x : N ↦
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) x (frame x i)) := by
  let e : ∀ x : N, TangentSpace (𝓡∂ (d + 1)) (Φ x) ≃ₗ[ℝ] TangentSpace (𝓡∂ (d + 1)) x :=
    fun x ↦
      { toLinearMap := (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) Φ.symm (Φ x)).toLinearMap
        invFun := mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) Φ x
        left_inv := fun v ↦ by
          have hev : (Φ ∘ Φ.symm) =ᶠ[𝓝 (Φ x)] id := Filter.Eventually.of_forall Φ.apply_symm_apply
          have hcomp := (mfderiv_comp (Φ x)
            (Φ.contMDiff.mdifferentiableAt (by simp) (x := Φ.symm (Φ x)))
            (Φ.symm.contMDiff.mdifferentiableAt (by simp) (x := Φ x))).symm.trans
            (hev.mfderiv_eq.trans mfderiv_id)
          rw [Φ.symm_apply_apply x] at hcomp; exact DFunLike.congr_fun hcomp v
        right_inv := fun v ↦ by
          have hev : (Φ.symm ∘ Φ) =ᶠ[𝓝 x] id := Filter.Eventually.of_forall Φ.symm_apply_apply
          have hcomp := (mfderiv_comp x
            (Φ.symm.contMDiff.mdifferentiableAt (by simp) (x := Φ x))
            (Φ.contMDiff.mdifferentiableAt (by simp) (x := x))).symm.trans
            (hev.mfderiv_eq.trans mfderiv_id)
          exact DFunLike.congr_fun hcomp v }
  let frame : (x : N) → Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) x) :=
    fun x ↦ (flatClosedBallGlobalFrame d (Φ x)).toBasis.map (e x)
  refine ⟨frame, fun i ↦ ?_⟩
  have hcomp := (Φ.symm.contMDiff.continuous_tangentMap (by simp)).comp
    (((contMDiff_flatClosedBallGlobalFrame d i).continuous).comp Φ.continuous)
  refine hcomp.congr fun x ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  refine Bundle.TotalSpace.ext (Φ.symm_apply_apply x) (heq_of_eq ?_)
  dsimp only [frame, e]; simp only [Module.Basis.map_apply]
  rfl

end FlatClosedBallGlobalFrame

end PaperLib.Geometry.Riemannian

end
