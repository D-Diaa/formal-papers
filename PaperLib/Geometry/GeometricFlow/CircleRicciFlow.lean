/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Circle.Arc

/-!
# Flat One-Dimensional Manifolds, Circle Volume, and Collapsing Ricci Flows

This module establishes curvature vanishing for one-dimensional Riemannian manifolds and develops
concrete flat stationary and collapsing Ricci flow families on the unit circle `Circle` under
standard Lean axioms:

1. Every smooth covariant derivative on a smooth vector bundle over a one-dimensional manifold has
   identically vanishing curvature tensor (`curvatureTensor_eq_zero_of_oneDim`).
2. Every smooth Riemannian metric on `Circle` defines a stationary smooth Ricci flow on `ℝ` with
   identically vanishing Riemann curvature tensor, Ricci tensor, and scalar curvature
   (`circle_metric_flat_ricciFlow`).
3. The canonical unit round metric `circleUnitMetric` on `Circle` has total Riemannian volume
   `2 * Real.pi` (`circleUnitMetric_totalVolume`), and its constant rescaling by `c ^ 2` (`c > 0`)
   has total volume `c * (2 * Real.pi)` (`circleUnitMetric_rescale_totalVolume`) and intrinsic
   diameter at most `2 * Real.pi` for `c ≤ 1` (`circle_diam_le_two_pi_of_inner_eq`).
4. The collapsing stationary flat circle family `(Circle, (i + 1)⁻² • circleUnitMetric)` solves
   the Ricci flow equation with identically vanishing curvature and uniform diameter bound
   `diam ≤ 2 * Real.pi`, yet its total volume tends to `0`, proving that volume non-collapsing
   cannot be omitted from compactness theorems for Ricci flow
   (`circle_collapsing_ricciFlow_volume_tendsto_zero`).

## Main definitions

* `PaperLib.Geometry.GeometricFlow.circleUnitMetric`: canonical smooth unit round Riemannian metric
  on `Circle` induced from `ℂ`.

## Main results

* `PaperLib.Geometry.GeometricFlow.curvatureTensor_eq_zero_of_oneDim`
* `PaperLib.Geometry.GeometricFlow.circleUnitMetric_inner`
* `PaperLib.Geometry.GeometricFlow.circle_metric_flat_ricciFlow`
* `PaperLib.Geometry.GeometricFlow.circle_diam_le_two_pi_of_inner_eq`
* `PaperLib.Geometry.GeometricFlow.circleUnitMetric_totalVolume`
* `PaperLib.Geometry.GeometricFlow.circleUnitMetric_rescale_totalVolume`
* `PaperLib.Geometry.GeometricFlow.circle_collapsing_ricciFlow_volume_tendsto_zero`

## References

* B. Chow, P. Lu, and L. Ni, *Hamilton's Ricci Flow*, Graduate Studies in Mathematics, vol. 77,
  American Mathematical Society, Providence, RI, 2006.
* R. S. Hamilton, *A compactness property for solutions of the Ricci flow*, Amer. J. Math. **117**
  (1995), no. 3, 545–572.
* P. Topping, *Lectures on the Ricci Flow*, London Mathematical Society Lecture Note Series,
  vol. 325, Cambridge University Press, Cambridge, 2006.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlow

attribute [local instance] finrank_real_complex_fact'

/-- On any smooth one-dimensional manifold, the curvature tensor of any smooth covariant derivative
vanishes identically. -/
theorem curvatureTensor_eq_zero_of_oneDim {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [T2Space M] [IsManifold (𝓡 1) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 1)]
    (cov : CovariantDerivative (𝓡 1) F V) [cov.ContMDiffCovariantDerivative ∞]
    (x : M) (u w : TangentSpace (𝓡 1) x) (z : V x) :
    cov.curvatureTensor x u w z = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (𝓡 1) x)
    (by rw [finrank_tangentSpace, finrank_euclideanSpace_fin])
  have hu : u = b.repr u 0 • b 0 := by simpa [Fin.sum_univ_one] using (b.sum_repr u).symm
  have hw : w = b.repr w 0 • b 0 := by simpa [Fin.sum_univ_one] using (b.sum_repr w).symm
  rw [hu, hw, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, curvatureTensor_self]
  simp

/-- The canonical smooth unit round Riemannian metric on `Circle` of order `∞`, obtained from
`TauCeti.sphereRoundMetric` on `ℂ`. -/
@[expose] def circleUnitMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type) :=
  (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top

/-- The unit metric on `Circle` pairs tangent vectors by the ambient inner product of their
derivatives under the inclusion `Circle → ℂ`. -/
@[simp]
theorem circleUnitMetric_inner (x : Circle) (v w : TangentSpace (𝓡 1) x) :
    circleUnitMetric.inner x v w =
      inner ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x v)
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) x w) := by
  unfold circleUnitMetric
  rw [ContMDiffRiemannianMetric.ofLE_inner, ← mvfderiv_apply_eq_mfderiv_apply,
    ← mvfderiv_apply_eq_mfderiv_apply]
  exact TauCeti.sphereRoundMetric_inner (E := ℂ) (n := 1) x v w

/-- Every smooth Riemannian metric on `Circle` yields a stationary smooth Ricci flow on `ℝ` with
identically vanishing Riemann curvature tensor, Ricci tensor, and scalar curvature. -/
theorem circle_metric_flat_ricciFlow
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type)) :
    let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    ContMDiff (𝓘(ℝ).prod (𝓡 1))
      ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) ∞
      (fun q : ℝ × Circle ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (E := fun x : Circle ↦ TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ)
        q.2 (g.inner q.2)) ∧
    (∀ (t : ℝ) (x : Circle) (v w : TangentSpace (𝓡 1) x),
      HasDerivAt (fun _ : ℝ ↦ g.inner x v w)
        (-2 * (leviCivitaConnection (𝓡 1) (WithMetric g)).ricciTensor
          (WithMetric.toWithMetric g x)
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric g) x v)
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric g) x w)) t) ∧
    (∀ x : WithMetric g, (leviCivitaConnection (𝓡 1) (WithMetric g)).riemannCurvatureTensor x = 0) ∧
    (∀ x : WithMetric g, (leviCivitaConnection (𝓡 1) (WithMetric g)).ricciTensor x = 0) ∧
    (∀ x : WithMetric g, (leviCivitaConnection (𝓡 1) (WithMetric g)).scalarCurvature x = 0) := by
  intro _
  let cov := leviCivitaConnection (𝓡 1) (WithMetric g)
  have hcurv (x : WithMetric g) : cov.curvatureTensor x = 0 := by
    ext u w z
    exact curvatureTensor_eq_zero_of_oneDim cov x u w z
  have hric (x : WithMetric g) : cov.ricciTensor x = 0 :=
    cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x (hcurv x)
  refine ⟨g.contMDiff.comp contMDiff_snd, ?_, ?_, hric, ?_⟩
  · intro t x v w
    have h0 : cov.ricciTensor
        (WithMetric.toWithMetric g x)
        (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric g) x v)
        (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric g) x w) = 0 := by
      rw [hric]
      rfl
    rw [h0, mul_zero]
    exact hasDerivAt_const t (g.inner x v w)
  · intro x
    ext u w z a
    rw [cov.riemannCurvatureTensor_apply, hcurv x]
    simp
  · intro x
    exact cov.scalarCurvature_eq_zero_of_ricciTensor_eq_zero x (hric x)

private lemma norm_curveVelocity_circleExp_affine (a δ t : ℝ) :
    let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      ⟨circleUnitMetric.toRiemannianMetric⟩
    ‖curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t‖ = |δ| := by
  let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    ⟨circleUnitMetric.toRiemannianMetric⟩
  have h1 : ‖curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t‖ ^ 2 =
      inner ℝ
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (a + t * δ))
          (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t))
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (a + t * δ))
          (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t)) := by
    rw [← real_inner_self_eq_norm_sq]
    change circleUnitMetric.inner _ _ _ = _
    exact circleUnitMetric_inner (Circle.exp (a + t * δ)) _ _
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ))
      (Circle.exp (a + t * δ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 (fun s : ℝ ↦ Circle.exp (a + s * δ)) :=
    contMDiff_circleExp.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hv : curveVelocity 𝓘(ℝ, ℂ)
      ((fun z : Circle ↦ (z : ℂ)) ∘ fun s : ℝ ↦ Circle.exp (a + s * δ)) t =
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (a + t * δ))
        (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t) := by
    simpa only [curveVelocityWithin_univ] using
      curveVelocityWithin_map (f := fun z : Circle ↦ (z : ℂ))
        (γ := fun s : ℝ ↦ Circle.exp (a + s * δ)) (s := Set.univ) hc uniqueDiffWithinAt_univ
        ((hγ.mdifferentiable one_ne_zero t).mdifferentiableWithinAt)
  have hd_exp (u : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
      (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) u := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).cexp
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s * δ) δ t := by
    simpa using ((hasDerivAt_id t).mul_const δ).const_add a
  have hd := (hd_exp (a + t * δ)).scomp t hlin
  have hnorm_calc :
      inner ℝ (δ • (Complex.exp (((a + t * δ : ℝ) : ℂ) * Complex.I) * Complex.I))
        (δ • (Complex.exp (((a + t * δ : ℝ) : ℂ) * Complex.I) * Complex.I)) = |δ| ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hcomp_deriv :
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) (Circle.exp (a + t * δ))
        (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t) =
        δ • (Complex.exp (((a + t * δ : ℝ) : ℂ) * Complex.I) * Complex.I) := by
    rw [← hv, curveVelocity_eq_deriv]
    have hfun : ((fun z : Circle ↦ (z : ℂ)) ∘ fun s : ℝ ↦ Circle.exp (a + s * δ)) =
        (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘ (fun s : ℝ ↦ a + s * δ) := by
      ext s
      simp only [Function.comp_apply, Circle.coe_exp]
    rw [hfun, hd.deriv]
  have hsq : ‖curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t‖ ^ 2 = |δ| ^ 2 := by
    rw [h1, hcomp_deriv]
    exact hnorm_calc
  nlinarith [norm_nonneg (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (a + s * δ)) t), abs_nonneg δ]

/-- Any smooth Riemannian metric on `Circle` obtained by scaling `circleUnitMetric` by `c ^ 2`
with `0 < c ≤ 1` has intrinsic Riemannian diameter at most `2 * Real.pi`. -/
theorem circle_diam_le_two_pi_of_inner_eq {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type))
    (hg : ∀ (z : Circle) (v w : TangentSpace (𝓡 1) z),
      g.inner z v w = c ^ 2 * circleUnitMetric.inner z v w) :
    let _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
    let _ : PreconnectedSpace (WithMetric g) :=
      preconnectedSpace_iff_univ.mpr <| by
        rw [← (WithMetric.homeomorph g).symm.surjective.range_eq, ← Set.image_univ]
        exact isPreconnected_univ.image _ (WithMetric.homeomorph g).symm.continuous.continuousOn
    @Metric.diam (WithMetric g)
      (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g)).toPseudoMetricSpace
      Set.univ ≤ 2 * Real.pi := by
  intro _ _
  let _ := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric g)
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
  rw [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist (𝓡 1) x y]
  set θ₁ := Complex.arg (x.ofWithMetric : ℂ)
  set θ₂ := Complex.arg (y.ofWithMetric : ℂ)
  let γ : ℝ → WithMetric g :=
    WithMetric.toWithMetric g ∘ fun s ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))
  have hγ_cont : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) 1 γ (Icc 0 1) :=
    (WithMetric.contMDiff_toWithMetric.comp (contMDiff_circleExp.comp
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff)).contMDiffOn
  have hγ0 : γ 0 = x := by
    simp [γ, θ₁, Circle.exp_arg]
  have hγ1 : γ 1 = y := by
    simp [γ, θ₂, Circle.exp_arg]
  have hvel : ∀ t ∈ Ioo (0 : ℝ) 1, ‖curveVelocity (𝓡 1) γ t‖ = c * |θ₂ - θ₁| := by
    intro t _
    have hc0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 (fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) :=
      contMDiff_circleExp.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
    have hmap : curveVelocity (𝓡 1) γ t =
        mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric g) (Circle.exp (θ₁ + t * (θ₂ - θ₁)))
          (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) t) := by
      simpa only [curveVelocityWithin_univ] using
        curveVelocityWithin_map (f := WithMetric.toWithMetric g)
          (γ := fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) (s := Set.univ)
          ((WithMetric.contMDiff_toWithMetric (k := 1)).mdifferentiableAt one_ne_zero)
          uniqueDiffWithinAt_univ ((hc0.mdifferentiable one_ne_zero t).mdifferentiableWithinAt)
    have hsq : ‖curveVelocity (𝓡 1) γ t‖ ^ 2 = (c * |θ₂ - θ₁|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hmap, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
      change g.inner (Circle.exp (θ₁ + t * (θ₂ - θ₁))) _ _ = _
      rw [hg]
      have hnorm := norm_curveVelocity_circleExp_affine θ₁ (θ₂ - θ₁) t
      have hunit : circleUnitMetric.inner (Circle.exp (θ₁ + t * (θ₂ - θ₁)))
          (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) t)
          (curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) t) =
          |θ₂ - θ₁| ^ 2 := by
        let _ : RiemannianBundle (fun z : Circle ↦ TangentSpace (𝓡 1) z) :=
          ⟨circleUnitMetric.toRiemannianMetric⟩
        calc circleUnitMetric.inner _ _ _
            = ‖curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (θ₁ + s * (θ₂ - θ₁))) t‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]; rfl
          _ = |θ₂ - θ₁| ^ 2 := by rw [hnorm]
      rw [hunit]; ring
    nlinarith [norm_nonneg (curveVelocity (𝓡 1) γ t), mul_nonneg hc.le (abs_nonneg (θ₂ - θ₁))]
  have hlen : Manifold.pathELength (𝓡 1) γ 0 1 = ENNReal.ofReal (c * |θ₂ - θ₁|) := by
    simpa [sub_zero, ENNReal.ofReal_one, mul_one] using
      pathELength_eq_of_norm_curveVelocity_eq hvel
  have hed_le := Manifold.riemannianEDist_le_pathELength hγ_cont hγ0 hγ1 zero_le_one
  rw [hlen] at hed_le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (abs_nonneg (θ₂ - θ₁)))] at hreal
  have hθ₁ := Complex.neg_pi_lt_arg (x.ofWithMetric : ℂ)
  have hθ₁' := Complex.arg_le_pi (x.ofWithMetric : ℂ)
  have hθ₂ := Complex.neg_pi_lt_arg (y.ofWithMetric : ℂ)
  have hθ₂' := Complex.arg_le_pi (y.ofWithMetric : ℂ)
  have habs : |θ₂ - θ₁| ≤ 2 * Real.pi := abs_le.2 ⟨by linarith, by linarith⟩
  calc (Manifold.riemannianEDist (𝓡 1) x y).toReal
      ≤ c * |θ₂ - θ₁| := hreal
    _ ≤ 1 * (2 * Real.pi) :=
        mul_le_mul hc1 habs (abs_nonneg _) zero_le_one
    _ = 2 * Real.pi := one_mul _

/-- The total Riemannian volume of `Circle` equipped with `circleUnitMetric` equals `2 * Real.pi`.
-/
theorem circleUnitMetric_totalVolume :
    TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric circleUnitMetric) = 2 * Real.pi := by
  let _ : MeasurableSpace Circle := borel Circle
  let _ : BorelSpace Circle := ⟨rfl⟩
  let _ : RiemannianBundle (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    ⟨circleUnitMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    Bundle.instIsContinuousRiemannianBundle circleUnitMetric.toContinuousRiemannianMetric
  have hmap : Measure.map (WithMetric.ofWithMetric : WithMetric circleUnitMetric → Circle)
      (TauCeti.riemannianVolume (𝓡 1) (WithMetric circleUnitMetric)) =
      TauCeti.riemannianVolume (𝓡 1) Circle :=
    (TauCeti.WithMetric.measurePreserving_ofWithMetric circleUnitMetric).map_eq
  have hvol_eq : TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric circleUnitMetric) =
      TauCeti.riemannianTotalVolume (𝓡 1) Circle := by
    rw [TauCeti.riemannianTotalVolume_def, TauCeti.riemannianTotalVolume_def, ← hmap,
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      Measure.map_apply (WithMetric.contMDiff_ofWithMetric (k := 1)).continuous.measurable
        MeasurableSet.univ,
      Set.preimage_univ]
  rw [hvol_eq, TauCeti.riemannianTotalVolume_def, MeasureTheory.measureReal_def]
  have hsingleton : TauCeti.riemannianVolume (𝓡 1) Circle {(-1 : Circle)} = 0 := by
    refine (TauCeti.riemannianVolume_eq_zero_iff_image_of_subset (I := 𝓡 1) (α := (-1 : Circle))
      (by simp) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).addHaar).mpr ?_
    rw [Set.image_singleton]
    exact measure_singleton _
  have huniv : TauCeti.riemannianVolume (𝓡 1) Circle Set.univ =
      TauCeti.riemannianVolume (𝓡 1) Circle ({(-1 : Circle)}ᶜ) := by
    have hdisj : Disjoint ({(-1 : Circle)} : Set Circle) ({(-1 : Circle)}ᶜ) :=
      disjoint_compl_right
    have hu : ({(-1 : Circle)} : Set Circle) ∪ ({(-1 : Circle)}ᶜ) = Set.univ :=
      Set.union_compl_self _
    rw [← hu, measure_union hdisj (isOpen_compl_singleton.measurableSet), hsingleton, zero_add]
  rw [huniv]
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let f : EuclideanSpace ℝ (Fin 1) → Circle := fun z ↦ Circle.exp (z 0)
  let s : Set (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo (-Real.pi) Real.pi
  have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := fun t ↦
    ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t), rfl⟩
  have hexp_neg_pi : Circle.exp (-Real.pi) = (-1 : Circle) := by
    ext
    simp [Circle.coe_exp, Complex.exp_mul_I]
  have himage : f '' s = ({(-1 : Circle)}ᶜ) := by
    have h := TauCeti.compl_circleExp_image_Icc (-Real.pi) (-Real.pi)
    rw [Set.Icc_self, Set.image_singleton, show -Real.pi + 2 * Real.pi = Real.pi by ring,
      hexp_neg_pi] at h
    rw [h, show f = Circle.exp ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) from rfl,
      Set.image_comp, Set.image_preimage_eq _ hsurj]
  have hcov : ∫⁻ _ in ({(-1 : Circle)}ᶜ : Set Circle), (1 : ℝ≥0∞)
      ∂TauCeti.riemannianVolume (𝓡 1) Circle =
      ∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓡 1) b f x) * 1 ∂b.addHaar := by
    rw [← himage]
    refine b.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 1) rfl
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable)
      ?_ ?_ (fun _ ↦ 1)
    · intro x hx y hy hxy
      have h := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
        (Set.Ioo_subset_Ioc_self hx) (Set.Ioo_subset_Ioc_self hy) hxy
      ext j
      rw [Subsingleton.elim j 0]
      exact h
    · intro x _
      exact (contMDiff_circleExp.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff).mdifferentiable
        one_ne_zero x
  have hjac : ∀ x : EuclideanSpace ℝ (Fin 1),
      TauCeti.riemannianJacobian (I := 𝓡 1) b f x = 1 := fun x ↦ by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, Matrix.det_fin_one, Matrix.gram_apply]
    have hnorm : ‖mfderiv (𝓡 1) (𝓡 1) f x (b 0)‖ = 1 := by
      let γ₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ x + s • b 0
      have hγ₀_deriv : HasDerivAt γ₀ (b 0) 0 := by
        simpa [γ₀] using ((hasDerivAt_id (0 : ℝ)).smul_const (b 0)).const_add x
      have hγ₀_vel : curveVelocity (𝓡 1) γ₀ 0 = b 0 := by
        rw [curveVelocity_eq_deriv]
        exact hγ₀_deriv.deriv
      have hf_at : MDifferentiableAt (𝓡 1) (𝓡 1) f x :=
        (contMDiff_circleExp.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff).mdifferentiable
          one_ne_zero x
      have hγ₀_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) γ₀ 0 :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.mdifferentiable
          one_ne_zero 0
      have hγ₀_zero : γ₀ 0 = x := by simp [γ₀]
      have hmap_vel : curveVelocity (𝓡 1) (f ∘ γ₀) 0 = mfderiv (𝓡 1) (𝓡 1) f (γ₀ 0) (b 0) := by
        rw [← hγ₀_vel]
        simpa only [curveVelocityWithin_univ] using
          curveVelocityWithin_map (f := f) (γ := γ₀) (s := Set.univ)
            (hγ₀_zero ▸ hf_at) uniqueDiffWithinAt_univ hγ₀_md.mdifferentiableWithinAt
      have hcomp_eq : f ∘ γ₀ = fun s : ℝ ↦ Circle.exp (x 0 + s * 1) := by
        ext s
        simp [f, γ₀, b]
      have h1 : ∀ y : EuclideanSpace ℝ (Fin 1), y = γ₀ 0 →
          ‖mfderiv (𝓡 1) (𝓡 1) f y (b 0)‖ = ‖mfderiv (𝓡 1) (𝓡 1) f (γ₀ 0) (b 0)‖ :=
        fun y hy ↦ by subst hy; rfl
      have h2 : ∀ η : ℝ → Circle, η = (fun s : ℝ ↦ Circle.exp (x 0 + s * 1)) →
          ‖curveVelocity (𝓡 1) η 0‖ =
            ‖curveVelocity (𝓡 1) (fun s : ℝ ↦ Circle.exp (x 0 + s * 1)) 0‖ :=
        fun η hη ↦ by subst hη; rfl
      rw [h1 x hγ₀_zero.symm, ← hmap_vel, h2 (f ∘ γ₀) hcomp_eq]
      simpa using norm_curveVelocity_circleExp_affine (x 0) 1 0
    have hinner : ⟪mfderiv (𝓡 1) (𝓡 1) f x (b 0), mfderiv (𝓡 1) (𝓡 1) f x (b 0)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    rw [hinner, Real.sqrt_one]
  simp only [setLIntegral_one] at hcov
  rw [hcov]
  have h1 : (∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓡 1) b f x) * 1
      ∂b.addHaar) = b.addHaar s := by
    calc (∫⁻ x in s, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓡 1) b f x) * 1
        ∂b.addHaar)
        = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂b.addHaar :=
          lintegral_congr fun x ↦ by rw [hjac x]; simp
      _ = b.addHaar s := setLIntegral_one s
  rw [h1]
  have hhaar : b.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
    simpa [b] using (EuclideanSpace.basisFun (Fin 1) ℝ).addHaar_eq_volume
  rw [hhaar,
    (TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) 0).measure_preimage
      measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  simp [Real.pi_pos.le]

/-- Constant rescaling of `circleUnitMetric` by `c ^ 2` (`c > 0`) scales the total Riemannian
volume of `Circle` linearly by `c`. -/
theorem circleUnitMetric_rescale_totalVolume {c : ℝ} (hc : 0 < c) :
    TauCeti.riemannianTotalVolume (𝓡 1)
      (WithMetric (circleUnitMetric.rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos hc))) =
      c * (2 * Real.pi) := by
  rw [TauCeti.WithMetric.riemannianTotalVolume_rescale]
  have hpow : (c ^ 2) ^ ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2) = c := by
    rw [finrank_euclideanSpace_fin, Nat.cast_one, ← Real.rpow_natCast c 2,
      ← Real.rpow_mul hc.le]
    norm_num
  simp only [hpow, integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def,
    circleUnitMetric_totalVolume]
  ring

/-- The stationary collapsing flat circles `(Circle, ((i + 1 : ℝ)⁻¹ ^ 2) • circleUnitMetric)` solve
Hamilton's Ricci flow on `ℝ` with identically vanishing Riemann curvature tensor, Ricci tensor, and
scalar curvature, and satisfy the uniform diameter bound `diam ≤ 2 * Real.pi`, yet
`Vol_{g_i}(Circle) = (i + 1)⁻¹ * (2π) → 0`. Consequently, no uniform volume lower bound `v₀ > 0`
holds and no subsequence can have volumes converging to that of any compact nonempty smooth
`1`-manifold `(XLim, gLim)`. -/
theorem circle_collapsing_ricciFlow_volume_tendsto_zero :
    let g : ℕ → ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡 1) : Circle → Type) :=
      fun i ↦ circleUnitMetric.rescale (fun _ ↦ ((i + 1 : ℝ)⁻¹) ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos (by positivity))
    (∀ i,
      let _ : T2Space (WithMetric (g i)) := (WithMetric.homeomorph (g i)).symm.t2Space
      (∀ (t : ℝ) (x : Circle) (v w : TangentSpace (𝓡 1) x),
        HasDerivAt (fun _ : ℝ ↦ (g i).inner x v w)
          (-2 * (leviCivitaConnection (𝓡 1) (WithMetric (g i))).ricciTensor
            (WithMetric.toWithMetric (g i) x)
            (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric (g i)) x v)
            (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric (g i)) x w)) t) ∧
      (∀ x : WithMetric (g i),
        (leviCivitaConnection (𝓡 1) (WithMetric (g i))).riemannCurvatureTensor x = 0) ∧
      (∀ x : WithMetric (g i),
        (leviCivitaConnection (𝓡 1) (WithMetric (g i))).scalarCurvature x = 0)) ∧
    (∀ i,
      let _ : T2Space (WithMetric (g i)) := (WithMetric.homeomorph (g i)).symm.t2Space
      let _ : PreconnectedSpace (WithMetric (g i)) :=
        preconnectedSpace_iff_univ.mpr <| by
          rw [← (WithMetric.homeomorph (g i)).symm.surjective.range_eq, ← Set.image_univ]
          exact isPreconnected_univ.image _
            (WithMetric.homeomorph (g i)).symm.continuous.continuousOn
      @Metric.diam (WithMetric (g i))
        (TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (WithMetric (g i))).toPseudoMetricSpace
        Set.univ ≤ 2 * Real.pi) ∧
    Tendsto (fun i ↦ TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g i))) atTop (𝓝 0) ∧
    (¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ i, v₀ ≤ TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g i))) ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (XLim : Type*) [TopologicalSpace XLim] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) XLim]
        [CompactSpace XLim] [Nonempty XLim] [IsManifold (𝓡 1) ∞ XLim]
        (gLim : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
          (TangentSpace (𝓡 1) : XLim → Type _)),
        ¬ Tendsto (fun k ↦ TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g (φ k))))
          atTop (𝓝 (TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric gLim)))) := by
  intro g
  have hflat (i : ℕ) := circle_metric_flat_ricciFlow (g i)
  have hvol_eq (i : ℕ) :
      TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g i)) = (i + 1 : ℝ)⁻¹ * (2 * Real.pi) :=
    circleUnitMetric_rescale_totalVolume (by positivity)
  have hlim :
      Tendsto (fun i ↦ TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g i))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun i : ℕ ↦ (i + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [hvol_eq, zero_mul] using hinv.mul_const (2 * Real.pi)
  refine ⟨fun i ↦ ⟨(hflat i).2.1, (hflat i).2.2.1, (hflat i).2.2.2.2⟩, fun i ↦ ?_, hlim, ?_, ?_⟩
  · refine circle_diam_le_two_pi_of_inner_eq (c := (i + 1 : ℝ)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]))
      (g i) fun z v w ↦ ?_
    simp [g, ContMDiffRiemannianMetric.rescale_inner]
  · rintro ⟨v₀, hv₀, hge⟩
    have hle : v₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
    linarith
  · intro φ hφ XLim _ _ _ _ _ gLim hconv
    have hsub :
        Tendsto (fun k ↦ TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric (g (φ k))))
          atTop (𝓝 0) :=
      hlim.comp hφ.tendsto_atTop
    have hpos : 0 < TauCeti.riemannianTotalVolume (𝓡 1) (WithMetric gLim) :=
      TauCeti.riemannianTotalVolume_pos
    have heq := tendsto_nhds_unique hsub hconv
    linarith

end PaperLib.Geometry.GeometricFlow
