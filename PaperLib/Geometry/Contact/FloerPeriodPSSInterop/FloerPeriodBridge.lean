/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.ArnoldCorollaries
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Examples.DensePeriod
public import TauCeti.Geometry.Symplectic.Floer.Examples.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction
public import TauCeti.Geometry.Symplectic.Manifold.KodairaThurston
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order
import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Spherical
import TauCeti.AlgebraicTopology.UniversalCover.KodairaThurston
import TauCeti.AlgebraicTopology.UniversalCover.Torus.EilenbergMacLane
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Symplectic.Floer.Grading
import TauCeti.Geometry.Symplectic.Floer.Laurent
import TauCeti.Geometry.Symplectic.Floer.NovikovRing
import TauCeti.Geometry.Symplectic.Floer.PeriodGroup
import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Homotopy.HomotopyGroup.TopologicalVectorSpace

/-!
# Floer Period Group, Monotonicity, and PSS Plane Interoperability Bridge

This module bridges three areas of symplectic Floer theory under standard Lean axioms:

1. **Aspherical vanishing of Floer period groups, Kodaira--Thurston, and $2n$-tori**:
   - Defines `unitSphereTwoOrientation`, `symplecticSphereArea`, and `IsSymplecticallyAspherical`
     directly over canonical `TauCeti` types (`Manifold.Orientation`, `integralTopForm`,
     `SmoothTwoForm`) inside `Geometry.FloerKodairaKahlerInterop` (kept self-contained on `TauCeti`
     and `ArnoldCorollaries` because `GromovCompactness` and `GromovRigidity` under
     `PaperLib.Geometry.SymplecticFloer` do not build under current `BeurlingBootstrap`).
   - The Kodaira--Thurston manifold is aspherical (`isAspherical_kodairaThurston`) and
     symplectically aspherical (`isSymplecticallyAspherical_kodairaThurston`), and every standard
     $2n$-torus $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$ is aspherical
     (`isAspherical_torusN`) and symplectically aspherical
     (`isSymplecticallyAspherical_torusSymplecticFormN`), with general smooth pullback
     functoriality (`isSymplecticallyAspherical_mpullback`) and covering transport
     (`isSymplecticallyAspherical_mpullback_iff_of_isCoveringMap`).
   - On any aspherical space, `TauCeti.Floer.SphericalPeriodGroup ω c` is trivial for every pair of
     homomorphisms `ω : H₂(X; ℤ) →+ ℝ` and `c : H₂(X; ℤ) →+ ℤ`
     (`floerPeriodGroup_aspherical_trivial`), specializing directly to `KodairaThurston` and
     `torusN n`, while every smooth two-sphere in `KodairaThurston` or `torusN n` has vanishing
     symplectic area (`symplecticSphereArea_kodairaThurston_eq_zero`,
     `symplecticSphereArea_torusSymplecticFormN_eq_zero`).
   - By contrast, the two-sphere `(S², sphereAreaForm)` is not symplectically aspherical
     (`sphereAreaForm_not_isSymplecticallyAspherical`) and its spherical period group is infinite
     cyclic whenever `ω [S²] ≠ 0` or `c [S²] ≠ 0`, witnessed concretely by
     `spherePeriodGroup_concrete_witness`.

2. **Monotonicity equivalence, discreteness, and Laurent reduction**:
   - For any additive group `S` and homomorphisms `ω : S →+ ℝ`, `c : S →+ ℤ`, spherical
     monotonicity `∃ τ : ℝ, ∀ s, ω s = τ * c s` is unconditionally equivalent to
     `c.ker ≤ ω.ker`, to injectivity of `PeriodGroup.chern ω c`, to injectivity of
     `PeriodGroup.degree ω c`, and to triviality of the Chern-zero area subgroup
     `(PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) = ⊥`
     (`floerMonotone_areaProportional_chern`).
   - Monotonicity implies cyclicity of `PeriodGroup ω c`, discreteness of both the full area period
     group and the Chern-zero area subgroup, minimal Chern number positivity, Laurent series ring
     reduction `NovikovRing R ω c ≃+* R⸨X⸩` when `0 < τ` and `c ≠ 0`, and graded Novikov module
     finiteness, witnessed non-vacuously by `floerMonotone_int_witness`.
   - Sharp separation witnesses from `TauCeti.Floer.DensePeriodExample` distinguish monotone,
     non-monotone discrete-kernel (`S² × S²` with areas `1` and `√2`), and dense-kernel
     (`c₁ = 0` with areas `a + √2 b`) period regimes.

3. **PSS plane sign/coordinate algebra, action bounds, and capping independence**:
   - An algebraic and cylindrical-end compatibility package for `TauCeti.Floer.PSSPlane`
     (`pssPlane_endSign_cylindricalCompat_simp`, witnessed by `pssPlane_sin_witness`), together
     with positive-end and negative-end capped action bounds on nondegenerate closed symplectic
     manifolds.
   - Cap-independence of `TauCeti.cappedLoopAction` under weak exactness (including the constant
     symplectic form on `KodairaThurston.Cover`), and monotone recapping laws for action, Maslov
     grading, cochain parity, and Novikov module finiteness.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Filter HomotopyGroup Manifold MeasureTheory Metric Real Set
open TauCeti TauCeti.Floer
open scoped LaurentSeries Manifold Topology

namespace Geometry.FloerKodairaKahlerInterop

/-! ### Local positivity and dimension instances -/

local instance instFactZeroLtOneUnitCircle : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

/-! ### Part 1: Symplectic Sphere Area, Asphericity, and Floer Period Vanishing -/

section AsphericityAndSymplecticAsphericity

open scoped ContDiff

/-- The standard outward-normal orientation on the unit two-sphere $S^2 \subset \mathbb{R}^3$. -/
def unitSphereTwoOrientation :
    Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

/-- Definitional unfolding of `unitSphereTwoOrientation`. -/
theorem unitSphereTwoOrientation_def :
    unitSphereTwoOrientation =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation :=
  (rfl)

/-- The symplectic area $\int_{S^2} v^* \sigma$ of a smooth map $v \colon S^2 \to M$ into a smooth
manifold equipped with a smooth two-form $\sigma$, integrated against the standard outward-normal
orientation on $S^2 \subset \mathbb{R}^3$. -/
def symplecticSphereArea {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hv : ContMDiff (𝓡 2) I' ∞ v) : ℝ :=
  integralTopForm unitSphereTwoOrientation (SmoothForm.mpullback v hv σ).1

/-- Definitional unfolding of `symplecticSphereArea`. -/
theorem symplecticSphereArea_def {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M)
    (hv : ContMDiff (𝓡 2) I' ∞ v) :
    symplecticSphereArea σ v hv =
      integralTopForm unitSphereTwoOrientation (SmoothForm.mpullback v hv σ).1 :=
  (rfl)

/-- A smooth two-form $\sigma$ on a smooth manifold $M$ is **symplectically aspherical** if its
integral $\int_{S^2} v^* \sigma$ vanishes on every smooth map $v \colon S^2 \to M$. -/
def IsSymplecticallyAspherical {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) : Prop :=
  ∀ (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
    symplecticSphereArea σ v hv = 0

/-- Definitional unfolding of `IsSymplecticallyAspherical`. -/
theorem isSymplecticallyAspherical_def {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) :
    IsSymplecticallyAspherical σ =
      ∀ (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        symplecticSphereArea σ v hv = 0 :=
  (rfl)

/-- Characterization of symplectic asphericity via vanishing of `symplecticSphereArea`. -/
theorem isSymplecticallyAspherical_iff {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    (σ : SmoothTwoForm I' M) :
    IsSymplecticallyAspherical σ ↔
      ∀ (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        symplecticSphereArea σ v hv = 0 :=
  by rfl

/-- Symplectic asphericity is preserved under pullback along any smooth map `f : M₁ → M₂`. -/
theorem isSymplecticallyAspherical_mpullback {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {f : M₁ → M₂} (hf : ContMDiff I₁ I₂ ∞ f) {σ : SmoothTwoForm I₂ M₂}
    (hσ : IsSymplecticallyAspherical σ) :
    IsSymplecticallyAspherical (SmoothForm.mpullback f hf σ) := by
  intro v hv
  rw [symplecticSphereArea_def, SmoothForm.mpullback_mpullback, ← symplecticSphereArea_def]
  exact hσ (f ∘ v) (hf.comp hv)

/-- **Covering transport of symplectic asphericity.** Along a surjective smooth covering map and
local diffeomorphism `p : M₁ → M₂`, a smooth two-form `σ` on `M₂` is symplectically aspherical if
and only if its pullback `p^* σ` on `M₁` is symplectically aspherical. -/
theorem isSymplecticallyAspherical_mpullback_iff_of_isCoveringMap
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {p : M₁ → M₂} (hp_cov : IsCoveringMap p) (hp_surj : Function.Surjective p)
    (hp_diffeo : IsLocalDiffeomorph I₁ I₂ ∞ p) (σ : SmoothTwoForm I₂ M₂) :
    IsSymplecticallyAspherical (SmoothForm.mpullback p hp_diffeo.contMDiff σ) ↔
      IsSymplecticallyAspherical σ := by
  refine ⟨fun hpull v hv ↦ ?_,
    fun hσ ↦ isSymplecticallyAspherical_mpullback hp_diffeo.contMDiff hσ⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (𝓡 2).locallyPathConnectedSpace_of_chartedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z₀, hz₀⟩ := hp_surj (v x₀)
  obtain ⟨v_tilde, ⟨-, hcomp⟩, -⟩ :=
    hp_cov.existsUnique_continuousMap_lifts ⟨v, hv.continuous⟩ x₀ z₀ hz₀
  have hcomp_eq : v = p ∘ (v_tilde : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M₁) := hcomp.symm
  have hv_tilde :
      ContMDiff (𝓡 2) I₁ ∞ (v_tilde : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M₁) :=
    ContMDiff.of_comp_isLocalDiffeomorph hp_diffeo v_tilde.continuous (hcomp_eq ▸ hv)
  subst hcomp_eq
  have hpull_eq :
      SmoothForm.mpullback (p ∘ (v_tilde : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M₁)) hv σ =
        SmoothForm.mpullback (v_tilde : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M₁) hv_tilde
          (SmoothForm.mpullback p hp_diffeo.contMDiff σ) := by
    rw [SmoothForm.mpullback_mpullback]
  rw [symplecticSphereArea_def, hpull_eq, ← symplecticSphereArea_def]
  exact hpull v_tilde hv_tilde

/-- **Exact two-forms are symplectically aspherical.** If $\sigma = d\alpha$ for a smooth one-form
$\alpha$, then $\int_{S^2} v^* \sigma = \int_{S^2} d(v^* \alpha) = 0$ by boundaryless Stokes's
theorem on the compact two-sphere $S^2$. -/
theorem isSymplecticallyAspherical_of_eq_mextDeriv {E' H' M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    {σ : SmoothTwoForm I' M} {α : SmoothForm I' M ℝ 1} (hσα : σ.1 = mextDeriv α.1) :
    IsSymplecticallyAspherical σ := by
  intro v hv
  have hpull : (SmoothForm.mpullback v hv σ).1 = mextDeriv (SmoothForm.mpullback v hv α).1 := by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hσα]
    exact mpullback_mextDeriv (hv.of_le (by simp))
      ((isSmoothBundleForm_def 1 α.1).mpr (α.contMDiff.of_le (by simp)))
  rw [symplecticSphereArea_def, hpull]
  exact integralTopForm_mextDeriv_eq_zero unitSphereTwoOrientation
    ((SmoothForm.mpullback v hv α).isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

/-- Every constant linear symplectic form `Ω.constSmooth` on a finite-dimensional real vector space
is symplectically aspherical, via its radial Liouville primitive. -/
theorem isSymplecticallyAspherical_constSmooth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Ω : SymplecticForm V) :
    IsSymplecticallyAspherical Ω.constSmooth :=
  isSymplecticallyAspherical_of_eq_mextDeriv Ω.mextDeriv_radialPrimitive.symm

/-- **Symplectic asphericity from an exact covering pullback.** If $p \colon M_1 \to M_2$ is a
surjective smooth covering map and local diffeomorphism such that $p^* \sigma = d\alpha$ is exact
on $M_1$, then $(M_2, \sigma)$ is symplectically aspherical: every smooth map $v \colon S^2 \to M_2$
lifts smoothly to $M_1$ by simple connectedness of $S^2$, so $\int_{S^2} v^* \sigma = 0$. -/
theorem isSymplecticallyAspherical_of_isCoveringMap_exact
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {σ : SmoothTwoForm I₂ M₂} {p : M₁ → M₂}
    (hp_cov : IsCoveringMap p) (hp_surj : Function.Surjective p)
    (hp_diffeo : IsLocalDiffeomorph I₁ I₂ ∞ p)
    {α : SmoothForm I₁ M₁ ℝ 1}
    (hσα : (SmoothForm.mpullback p hp_diffeo.contMDiff σ).1 = mextDeriv α.1) :
    IsSymplecticallyAspherical σ :=
  (isSymplecticallyAspherical_mpullback_iff_of_isCoveringMap hp_cov hp_surj hp_diffeo σ).mp
    (isSymplecticallyAspherical_of_eq_mextDeriv hσα)

/-- The Kodaira--Thurston manifold is aspherical at every basepoint: its universal cover
`KodairaThurston.Cover` is a real normed vector space, so all higher homotopy groups vanish. -/
theorem isAspherical_kodairaThurston (x : KodairaThurston) :
    IsAspherical KodairaThurston x := by
  obtain ⟨p, rfl⟩ := KodairaThurston.mk_surjective x
  exact KodairaThurston.isCoveringMap_mk.isAspherical_of_subsingleton_homotopyGroup
    KodairaThurston.mk_surjective rfl fun _ ↦ inferInstance

/-- The Kodaira--Thurston symplectic form is symplectically aspherical: its pullback along the
universal covering `KodairaThurston.mk` is the constant symplectic form on `Cover`, which is the
exterior derivative of its radial primitive. -/
theorem isSymplecticallyAspherical_kodairaThurston :
    IsSymplecticallyAspherical KodairaThurston.symplecticForm :=
  isSymplecticallyAspherical_of_isCoveringMap_exact
    KodairaThurston.isCoveringMap_mk
    KodairaThurston.mk_surjective
    KodairaThurston.isLocalDiffeomorph_mk
    (α := KodairaThurston.Cover.symplecticForm.radialPrimitive)
    (by
      rw [KodairaThurston.mpullback_mk_symplecticForm]
      exact KodairaThurston.Cover.symplecticForm.mextDeriv_radialPrimitive.symm)

/-- The $2n$-dimensional standard torus $\mathbb{T}^{2n} = (\mathbb{R}/\mathbb{Z})^{2n}$ is
aspherical at every basepoint. -/
theorem isAspherical_torusN (n : ℕ) (x : torusN n) :
    IsAspherical (torusN n) x :=
  AddCircle.isAspherical_pi (fun _ : Fin (2 * n) ↦ (1 : ℝ)) x

private theorem isCoveringMap_coe_fin :
    ∀ k : ℕ, IsCoveringMap (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ (t i : AddCircle (1 : ℝ)))
  | 0 => by
    let e : (Fin 0 → ℝ) ≃ₜ (Fin 0 → AddCircle (1 : ℝ)) :=
      { toFun := fun t i ↦ (t i : AddCircle (1 : ℝ))
        invFun := fun _ ↦ Fin.elim0
        left_inv := fun t ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ funext fun i ↦ Fin.elim0 i
        continuous_toFun := continuous_pi fun i ↦ Fin.elim0 i
        continuous_invFun := continuous_const }
    exact e.isCoveringMap
  | k + 1 => by
    have hprod :
        IsCoveringMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ))
          (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ (t i : AddCircle (1 : ℝ)))) :=
      (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (isCoveringMap_coe_fin k)
    let e₁ : (Fin (k + 1) → ℝ) ≃ₜ ℝ × (Fin k → ℝ) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    let e₂ :
        (Fin (k + 1) → AddCircle (1 : ℝ)) ≃ₜ AddCircle (1 : ℝ) × (Fin k → AddCircle (1 : ℝ)) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    have hcomp :
        (fun t : Fin (k + 1) → ℝ ↦ fun i : Fin (k + 1) ↦ (t i : AddCircle (1 : ℝ))) =
          (e₂.symm ∘
            Prod.map ((↑) : ℝ → AddCircle (1 : ℝ))
              (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ (t i : AddCircle (1 : ℝ)))) ∘
            e₁ := by
      funext t
      apply e₂.injective
      ext
      · rfl
      · rfl
    rw [hcomp]
    exact (hprod.homeomorph_comp e₂.symm).comp_homeomorph e₁

private theorem surjective_coe_fin (k : ℕ) :
    Function.Surjective (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ (t i : AddCircle (1 : ℝ))) := by
  intro x
  refine ⟨fun i ↦ (QuotientAddGroup.mk_surjective (x i)).choose, funext fun i ↦ ?_⟩
  exact (QuotientAddGroup.mk_surjective (x i)).choose_spec

private theorem isLocalDiffeomorph_coe_fin (k : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin k → ℝ) (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) ∞
      (fun t : Fin k → ℝ ↦ fun i : Fin k ↦ (t i : AddCircle (1 : ℝ))) :=
  isLocalDiffeomorph_of_mfderiv_eq (AddCircle.contMDiff_coe_pi (1 : ℝ) ∞) (by simp) fun t ↦
    ⟨ContinuousLinearEquiv.refl ℝ (Fin k → ℝ),
      ContinuousLinearMap.ext fun v ↦ funext fun i ↦
        (congrFun (congrArg (· v) (AddCircle.hasMFDerivAt_coe_pi (1 : ℝ) t).mfderiv) i).symm⟩

private def stdPiBilinForm (n : ℕ) : LinearMap.BilinForm ℝ (Fin (2 * n) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ ∑ i : Fin n,
      (v ⟨2 * i.1, by omega⟩ * w ⟨2 * i.1 + 1, by omega⟩ -
        w ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩))
    (fun v₁ v₂ w ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
    (fun c v w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
    (fun v w₁ w₂ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)
    (fun c v w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring)

private theorem stdPiBilinForm_apply (n : ℕ) (v w : Fin (2 * n) → ℝ) :
    stdPiBilinForm n v w =
      ∑ i : Fin n,
        (v ⟨2 * i.1, by omega⟩ * w ⟨2 * i.1 + 1, by omega⟩ -
          w ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩) :=
  rfl

private theorem stdPiBilinForm_isAlt (n : ℕ) : (stdPiBilinForm n).IsAlt := fun v ↦ by
  rw [stdPiBilinForm_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ring

private def stdPiSymplecticForm (n : ℕ) : SymplecticForm (Fin (2 * n) → ℝ) where
  toBilinForm := stdPiBilinForm n
  isAlt := stdPiBilinForm_isAlt n
  nondegenerate := by
    refine (stdPiBilinForm_isAlt n).isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ ?_
    funext j
    let i : Fin n := ⟨j.1 / 2, by omega⟩
    by_cases hpar : j.1 % 2 = 0
    · have hj : j = ⟨2 * i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      let w : Fin (2 * n) → ℝ := Pi.single ⟨2 * i.1 + 1, by omega⟩ (1 : ℝ)
      have h0 := hv w
      rw [stdPiBilinForm_apply] at h0
      have hsum :
          (∑ k : Fin n,
            (v ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ -
              w ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩)) =
            v ⟨2 * i.1, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, hne]
        · intro k _ hki
          have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; apply hki; exact Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
          have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, h1, h2]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hj, ← hsum]
      exact h0
    · have hj : j = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      let w : Fin (2 * n) → ℝ := Pi.single ⟨2 * i.1, by omega⟩ (1 : ℝ)
      have h0 := hv w
      rw [stdPiBilinForm_apply] at h0
      have hsum :
          (∑ k : Fin n,
            (v ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩ -
              w ⟨2 * k.1, by omega⟩ * v ⟨2 * k.1 + 1, by omega⟩)) =
            -v ⟨2 * i.1 + 1, by omega⟩ := by
        rw [Finset.sum_eq_single i]
        · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          simp [w, hne]
        · intro k _ hki
          have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; simp only [Fin.mk.injEq] at h; omega
          have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1, by omega⟩ := by
            intro h; apply hki; exact Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
          simp [w, h1, h2]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hj]
      change v ⟨2 * i.1 + 1, by omega⟩ = 0
      linarith

private theorem mpullback_coe_torusSymplecticFormN (n : ℕ) :
    SmoothForm.mpullback
        (fun t : Fin (2 * n) → ℝ ↦ fun i : Fin (2 * n) ↦ (t i : AddCircle (1 : ℝ)))
        (isLocalDiffeomorph_coe_fin (2 * n)).contMDiff
        (torusSymplecticFormN n) =
      (stdPiSymplecticForm n).constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun t v w ↦ ?_
  let v' : Fin (2 * n) → ℝ := v
  let w' : Fin (2 * n) → ℝ := w
  rw [SmoothForm.eval₂_mpullback, eval₂_torusSymplecticFormN, AddCircle.mfderiv_coe_pi]
  change ∑ i : Fin n,
      (((ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)) v') ⟨2 * i.1, by omega⟩ *
        ((ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)) w') ⟨2 * i.1 + 1, by omega⟩ -
      ((ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)) w') ⟨2 * i.1, by omega⟩ *
        ((ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)) v') ⟨2 * i.1 + 1, by omega⟩) =
    SmoothBundleForm.eval₂ (stdPiSymplecticForm n).constSmooth t v' w'
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    SymplecticForm.constSmooth_apply]
  rfl

/-- Every standard $2n$-torus $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$ is symplectically
aspherical (including $n = 0$): pulling `torusSymplecticFormN n` back along the universal cover
$\mathbb{R}^{2n} \to \mathbb{T}^{2n}$ yields the constant linear symplectic form, which is the
exterior derivative of its radial primitive. -/
theorem isSymplecticallyAspherical_torusSymplecticFormN (n : ℕ) :
    IsSymplecticallyAspherical (torusSymplecticFormN n) :=
  isSymplecticallyAspherical_of_isCoveringMap_exact
    (isCoveringMap_coe_fin (2 * n))
    (surjective_coe_fin (2 * n))
    (isLocalDiffeomorph_coe_fin (2 * n))
    (α := (stdPiSymplecticForm n).radialPrimitive)
    (by
      rw [mpullback_coe_torusSymplecticFormN]
      exact (stdPiSymplecticForm n).mextDeriv_radialPrimitive.symm)

/-! ### Vanishing of spherical symplectic areas on Kodaira--Thurston and $2n$-tori -/

/-- Every smooth two-sphere in the Kodaira--Thurston manifold has zero symplectic area with respect
to `KodairaThurston.symplecticForm`. -/
theorem symplecticSphereArea_kodairaThurston_eq_zero
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → KodairaThurston)
    (hv : ContMDiff (𝓡 2) 𝓘(ℝ, KodairaThurston.Cover) ∞ v) :
    symplecticSphereArea KodairaThurston.symplecticForm v hv = 0 :=
  isSymplecticallyAspherical_kodairaThurston v hv

/-- Every smooth two-sphere in the standard $2n$-torus $(\mathbb{T}^{2n}, \omega_{\mathrm{std}})$
has zero symplectic area with respect to `torusSymplecticFormN n`. -/
theorem symplecticSphereArea_torusSymplecticFormN_eq_zero (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → torusN n)
    (hv : ContMDiff (𝓡 2) (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) ∞ v) :
    symplecticSphereArea (torusSymplecticFormN n) v hv = 0 :=
  isSymplecticallyAspherical_torusSymplecticFormN n v hv

/-! ### Contrast witness on the two-sphere `S²` -/

/-- The identity map on the unit two-sphere $S^2$ has strictly positive symplectic area with respect
to `TauCeti.sphereAreaForm`. -/
theorem symplecticSphereArea_sphereAreaForm_id_pos :
    0 < symplecticSphereArea sphereAreaForm id contMDiff_id := by
  have hpull : (SmoothForm.mpullback id contMDiff_id sphereAreaForm).1 = sphereAreaForm.1 := by
    rw [SmoothForm.mpullback_id]
    rfl
  rw [symplecticSphereArea_def, hpull]
  have hpos_basis :
      ∀ (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = unitSphereTwoOrientation.orientationAt x → 0 < sphereAreaForm.1 x b := by
    intro x b hb
    rw [unitSphereTwoOrientation_def,
      Orientation.orientation_eq_orientationAt_sphereOrientation_iff] at hb
    have hcons :
        (Fin.cons (x : EuclideanSpace ℝ (Fin 3)) fun i : Fin 2 ↦
            mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
              EuclideanSpace ℝ (Fin 3)) x (b i)) =
          ![(x : EuclideanSpace ℝ (Fin 3)),
            mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
              EuclideanSpace ℝ (Fin 3)) x (b 0),
            mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
              EuclideanSpace ℝ (Fin 3)) x (b 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcons, EuclideanSpace.volumeForm_basisFun_orientation_three, ← eval₂_sphereAreaForm,
      SmoothBundleForm.eval₂_apply] at hb
    have hbeq : ![b 0, b 1] = ⇑b := by
      funext i
      fin_cases i <;> rfl
    rwa [hbeq] at hb
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) x₀) := by simp
  let b₀ : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x₀) :=
    (unitSphereTwoOrientation.orientationAt x₀).someBasis hcard
  have hb₀ : b₀.orientation = unitSphereTwoOrientation.orientationAt x₀ :=
    (unitSphereTwoOrientation.orientationAt x₀).someBasis_orientation hcard
  exact integralTopForm_pos unitSphereTwoOrientation
    (sphereAreaForm.isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    (fun x b hb ↦ (hpos_basis x b hb).le)
    ⟨x₀, b₀, hb₀, hpos_basis x₀ b₀ hb₀⟩

/-- The area form on the two-sphere is not symplectically aspherical, witnessed by the identity
sphere having strictly positive symplectic area. -/
theorem sphereAreaForm_not_isSymplecticallyAspherical :
    ¬ IsSymplecticallyAspherical sphereAreaForm ∧
      0 < symplecticSphereArea sphereAreaForm id contMDiff_id :=
  ⟨fun h ↦ symplecticSphereArea_sphereAreaForm_id_pos.ne' (h id contMDiff_id),
    symplecticSphereArea_sphereAreaForm_id_pos⟩

end AsphericityAndSymplecticAsphericity

/-! ### Period group vanishing on aspherical spaces -/

section PeriodGroupVanishing

/-- **Headline theorem (Aspherical Vanishing of Floer Periods).** On any aspherical space `(X, x)`
and for arbitrary homomorphisms `ω : H₂(X; ℤ) →+ ℝ` and `c : H₂(X; ℤ) →+ ℤ`, the spherical period
group `SphericalPeriodGroup ω c` is trivial: every class `γ` equals `0` and has vanishing area,
first Chern number, degree, and joint period, and both `ω` and `c` vanish on every spherical
Hurewicz class at every basepoint. -/
theorem floerPeriodGroup_aspherical_trivial {X : Type} [TopologicalSpace X] {x : X}
    (h : IsAspherical X x)
    (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) →+ ℤ) :
    Subsingleton (SphericalPeriodGroup ω c) ∧
      (∀ γ : SphericalPeriodGroup ω c,
        γ = 0 ∧
        PeriodGroup.area _ _ γ = 0 ∧
        PeriodGroup.chern _ _ γ = 0 ∧
        PeriodGroup.degree _ _ γ = 0 ∧
        PeriodGroup.periods _ _ γ = 0) ∧
      (∀ (y : X) (a : Additive (HomotopyGroup (Fin 2) X y)),
        ω (hurewiczIntHom X y 1 a) = 0 ∧ c (hurewiczIntHom X y 1 a) = 0) := by
  have hsub : Subsingleton (SphericalPeriodGroup ω c) :=
    SphericalPeriodGroup.subsingleton_of_isAspherical h
  refine ⟨hsub, fun γ ↦ ?_, SphericalPeriodGroup.subsingleton_iff.mp hsub⟩
  have hγ : γ = 0 := Subsingleton.elim γ 0
  subst hγ
  exact ⟨rfl, map_zero _, map_zero _, map_zero _, map_zero _⟩

/-- On the Kodaira--Thurston manifold, every spherical period group is trivial for arbitrary area
and first Chern homomorphisms on $H_2(\mathrm{KT}; \mathbb{Z})$. -/
theorem floerPeriodGroup_kodairaThurston_trivial
    (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of KodairaThurston) →+ ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of KodairaThurston) →+ ℤ) :
    Subsingleton (SphericalPeriodGroup ω c) ∧
      (∀ γ : SphericalPeriodGroup ω c,
        γ = 0 ∧
        PeriodGroup.area _ _ γ = 0 ∧
        PeriodGroup.chern _ _ γ = 0 ∧
        PeriodGroup.degree _ _ γ = 0 ∧
        PeriodGroup.periods _ _ γ = 0) ∧
      (∀ (y : KodairaThurston) (a : Additive (HomotopyGroup (Fin 2) KodairaThurston y)),
        ω (hurewiczIntHom KodairaThurston y 1 a) = 0 ∧
          c (hurewiczIntHom KodairaThurston y 1 a) = 0) :=
  floerPeriodGroup_aspherical_trivial (isAspherical_kodairaThurston (KodairaThurston.mk 0)) ω c

/-- On the standard $2n$-torus $\mathbb{T}^{2n}$, every spherical period group is trivial for
arbitrary area and first Chern homomorphisms on $H_2(\mathbb{T}^{2n}; \mathbb{Z})$. -/
theorem floerPeriodGroup_torusN_trivial (n : ℕ)
    (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (torusN n)) →+ ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (torusN n)) →+ ℤ) :
    Subsingleton (SphericalPeriodGroup ω c) ∧
      (∀ γ : SphericalPeriodGroup ω c,
        γ = 0 ∧
        PeriodGroup.area _ _ γ = 0 ∧
        PeriodGroup.chern _ _ γ = 0 ∧
        PeriodGroup.degree _ _ γ = 0 ∧
        PeriodGroup.periods _ _ γ = 0) ∧
      (∀ (y : torusN n) (a : Additive (HomotopyGroup (Fin 2) (torusN n) y)),
        ω (hurewiczIntHom (torusN n) y 1 a) = 0 ∧ c (hurewiczIntHom (torusN n) y 1 a) = 0) :=
  floerPeriodGroup_aspherical_trivial (isAspherical_torusN n 0) ω c

/-- Explicit additive group isomorphism `ℤ ≃+ SphericalPeriodGroup ω c` on the two-sphere
whenever the sphere generator has nonzero area or nonzero first Chern number. -/
def spherePeriodGroupEquivInt
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℤ}
    (h : PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0 ∨
      PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0) :
    ℤ ≃+ SphericalPeriodGroup ω c :=
  AddEquiv.ofBijective
    ({ toFun := fun k ↦ k • SphericalPeriodGroup.sphereGenerator ω c
       map_zero' := zero_zsmul _
       map_add' := fun a b ↦ add_zsmul _ a b } : ℤ →+ SphericalPeriodGroup ω c)
    ⟨SphericalPeriodGroup.zsmul_sphereGenerator_injective h,
      fun γ ↦ SphericalPeriodGroup.exists_zsmul_sphereGenerator_eq γ⟩

/-- Evaluation of `spherePeriodGroupEquivInt` on an integer `k` is `k • sphereGenerator`. -/
@[simp]
theorem spherePeriodGroupEquivInt_apply
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℤ}
    (h : PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0 ∨
      PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0)
    (k : ℤ) :
    spherePeriodGroupEquivInt h k = k • SphericalPeriodGroup.sphereGenerator ω c := by
  simp only [spherePeriodGroupEquivInt]
  rfl

/-- Contrast witness on `S²`: whenever the area or first Chern number of the sphere generator is
nonzero, `SphericalPeriodGroup ω c` is nontrivial and isomorphic to `ℤ` via `sphereGenerator`. -/
theorem sphere_sphericalPeriodGroup_nontrivial_and_iso_int
    {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℤ}
    (h : PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0 ∨
      PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω c) ≠ 0) :
    ¬ Subsingleton (SphericalPeriodGroup ω c) ∧
      Function.Bijective (fun k : ℤ ↦ k • SphericalPeriodGroup.sphereGenerator ω c) ∧
      Nonempty (SphericalPeriodGroup ω c ≃+ ℤ) := by
  refine ⟨?_, ⟨SphericalPeriodGroup.zsmul_sphereGenerator_injective h,
      fun γ ↦ SphericalPeriodGroup.exists_zsmul_sphereGenerator_eq γ⟩,
    ⟨(spherePeriodGroupEquivInt h).symm⟩⟩
  intro hsub
  obtain ⟨ha, hc⟩ := SphericalPeriodGroup.subsingleton_sphere_iff.mp hsub
  exact h.elim (fun h1 ↦ h1 ha) (fun h2 ↦ h2 hc)

/-- Concrete non-vacuity witness on `S²`: using the inverse of the Hurewicz isomorphism
`ℤ ≅ H₂(S²; ℤ)`, construct explicit homomorphisms `(ω₀, c₀)` assigning area `1` and first Chern
number `2` to `[S²]`, realizing `SphericalPeriodGroup ω₀ c₀ ≃+ ℤ`. -/
theorem spherePeriodGroup_concrete_witness :
    let invHur :
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →+ ℤ :=
      (CategoryTheory.inv
        (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 2))).hom.toAddMonoidHom
    let ω₀ := (Int.castAddHom ℝ).comp invHur
    let c₀ := (2 : ℤ) • invHur
    PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) = 1 ∧
      PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) = 2 ∧
      ¬ Subsingleton (SphericalPeriodGroup ω₀ c₀) ∧
      Nonempty (SphericalPeriodGroup ω₀ c₀ ≃+ ℤ) := by
  intro invHur ω₀ c₀
  have hgen :
      invHur ((GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 2)).hom 1) = 1 := by
    have hcomp := CategoryTheory.IsIso.hom_inv_id
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop 2))
    exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ f.hom (1 : ℤ)) hcomp
  have ha : PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) = 1 := by
    rw [SphericalPeriodGroup.area_sphereGenerator]
    simp [ω₀, hgen]
  have hc : PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) = 2 := by
    rw [SphericalPeriodGroup.chern_sphereGenerator]
    simp [c₀, hgen]
  have hne : PeriodGroup.area _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) ≠ 0 ∨
      PeriodGroup.chern _ _ (SphericalPeriodGroup.sphereGenerator ω₀ c₀) ≠ 0 :=
    Or.inl (by rw [ha]; norm_num)
  have hmain := sphere_sphericalPeriodGroup_nontrivial_and_iso_int hne
  exact ⟨ha, hc, hmain.1, hmain.2.2⟩

end PeriodGroupVanishing

/-! ### Part 2: Monotonicity Equivalence, Discreteness, and Laurent Reduction -/

section MonotonicityAndLaurent

variable {S : Type*} [AddGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}

/-- **Proportionality equivalence for spherical monotonicity.** Because `ℤ` is a principal ideal
domain, `ω` is a real scalar multiple of `c` if and only if `c.ker ≤ ω.ker`. -/
theorem exists_area_eq_mul_chern_iff_ker_le :
    (∃ τ : ℝ, ∀ s : S, ω s = τ * (c s : ℝ)) ↔ c.ker ≤ ω.ker := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact PeriodGroup.ker_le_ker_of_area_eq_mul_chern hτ
  · intro hker
    by_cases hc : c = 0
    · refine ⟨0, fun s ↦ ?_⟩
      have hs : s ∈ c.ker := by simp [hc]
      have hωs : ω s = 0 := hker hs
      simp [hc, hωs]
    · set e : PeriodGroup ω c ≃+ ℤ := PeriodGroup.chernEquivInt hker hc
      set γ₀ : PeriodGroup ω c := e.symm 1
      have hNpos : 0 < PeriodGroup.chern ω c γ₀ :=
        PeriodGroup.chern_chernEquivInt_symm_pos hker hc
      have hNne : (PeriodGroup.chern ω c γ₀ : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      refine ⟨PeriodGroup.area ω c γ₀ / (PeriodGroup.chern ω c γ₀ : ℝ), fun s ↦ ?_⟩
      have hsγ : (s : PeriodGroup ω c) = e (s : PeriodGroup ω c) • γ₀ := by
        apply e.injective
        simp [γ₀]
      have harea : ω s = (e (s : PeriodGroup ω c) : ℝ) * PeriodGroup.area ω c γ₀ := by
        have := congrArg (PeriodGroup.area ω c) hsγ
        simpa only [PeriodGroup.area_mk, map_zsmul, zsmul_eq_mul] using this
      have hchern :
          (c s : ℝ) = (e (s : PeriodGroup ω c) : ℝ) * (PeriodGroup.chern ω c γ₀ : ℝ) := by
        have hch := PeriodGroup.chern_eq_mul_chernEquivInt hker hc (s : PeriodGroup ω c)
        simp only [PeriodGroup.chern_mk] at hch
        exact_mod_cast hch
      rw [harea, hchern]
      field_simp

/-- The Chern-zero area subgroup `(PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c)` is
trivial if and only if `c.ker ≤ ω.ker`. -/
theorem map_area_ker_chern_eq_bot_iff_ker_le :
    (PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) = ⊥ ↔ c.ker ≤ ω.ker := by
  constructor
  · intro hbot s hs
    have hmem : (s : PeriodGroup ω c) ∈ (PeriodGroup.chern ω c).ker := by
      simpa [AddMonoidHom.mem_ker] using hs
    have hmap : ω s ∈ (PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) :=
      ⟨(s : PeriodGroup ω c), hmem, PeriodGroup.area_mk ω c s⟩
    rw [hbot, AddSubgroup.mem_bot] at hmap
    exact hmap
  · intro hker
    have hinj : Function.Injective (PeriodGroup.chern ω c) :=
      PeriodGroup.chern_injective_iff.mpr hker
    rw [(AddMonoidHom.ker_eq_bot_iff _).mpr hinj, AddSubgroup.map_bot]

/-- **Headline theorem (Five-Way Monotonicity Equivalence).** For any additive group `S` and
homomorphisms `ω : S →+ ℝ`, `c : S →+ ℤ`, spherical monotonicity (`∃ τ, ∀ s, ω s = τ * c s`),
kernel inclusion (`c.ker ≤ ω.ker`), injectivity of `PeriodGroup.chern ω c`, injectivity of
`PeriodGroup.degree ω c`, and vanishing of the Chern-zero area subgroup are all unconditionally
equivalent. -/
theorem floerMonotone_areaProportional_chern :
    ((∃ τ : ℝ, ∀ s : S, ω s = τ * (c s : ℝ)) ↔ c.ker ≤ ω.ker) ∧
      (c.ker ≤ ω.ker ↔ Function.Injective (PeriodGroup.chern ω c)) ∧
      (Function.Injective (PeriodGroup.chern ω c) ↔ Function.Injective (PeriodGroup.degree ω c)) ∧
      ((PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) = ⊥ ↔ c.ker ≤ ω.ker) :=
  ⟨exists_area_eq_mul_chern_iff_ker_le,
    PeriodGroup.chern_injective_iff.symm,
    PeriodGroup.degree_injective_iff.symm,
    map_area_ker_chern_eq_bot_iff_ker_le⟩

/-- In the monotone regime `ω = τ c`, the area periods lie inside `AddSubgroup.zmultiples τ`. -/
theorem range_area_le_zmultiples_of_monotone {τ : ℝ} (h : ∀ s : S, ω s = τ * (c s : ℝ)) :
    (PeriodGroup.area ω c).range ≤ AddSubgroup.zmultiples τ := by
  rintro x ⟨γ, rfl⟩
  rw [PeriodGroup.area_eq_mul_chern h γ, AddSubgroup.mem_zmultiples_iff]
  exact ⟨PeriodGroup.chern ω c γ, by rw [zsmul_eq_mul, mul_comm]⟩

/-- In the monotone regime, the full area period subgroup `(PeriodGroup.area ω c).range` has
discrete subspace topology in `ℝ`. -/
theorem discreteTopology_range_area_of_monotone (h : ∃ τ : ℝ, ∀ s : S, ω s = τ * (c s : ℝ)) :
    DiscreteTopology (PeriodGroup.area ω c).range := by
  rcases h with ⟨τ, hτ⟩
  have hle : (PeriodGroup.area ω c).range ≤ AddSubgroup.zmultiples τ :=
    range_area_le_zmultiples_of_monotone hτ
  have hcont : Continuous (AddSubgroup.inclusion hle) :=
    continuous_subtype_val.subtype_mk _
  exact DiscreteTopology.of_continuous_injective hcont (AddSubgroup.inclusion_injective hle)

/-- In the monotone regime, the Chern-zero area subgroup is trivial and hence discrete. -/
theorem discreteTopology_map_area_ker_chern_of_monotone
    (h : ∃ τ : ℝ, ∀ s : S, ω s = τ * (c s : ℝ)) :
    DiscreteTopology ((PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c)) := by
  have hbot : (PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c) = ⊥ :=
    map_area_ker_chern_eq_bot_iff_ker_le.mpr (exists_area_eq_mul_chern_iff_ker_le.mp h)
  rw [hbot]
  infer_instance

/-- Monotone structural consequences: cyclicity of the period group, confinement of area periods
to `ℤ · τ`, and discreteness of both the full area period subgroup and the Chern-zero area
subgroup. -/
theorem floerMonotone_structure_and_discreteness {τ : ℝ} (h : ∀ s : S, ω s = τ * (c s : ℝ)) :
    IsAddCyclic (PeriodGroup ω c) ∧
      (PeriodGroup.area ω c).range ≤ AddSubgroup.zmultiples τ ∧
      DiscreteTopology (PeriodGroup.area ω c).range ∧
      DiscreteTopology ((PeriodGroup.chern ω c).ker.map (PeriodGroup.area ω c)) :=
  ⟨PeriodGroup.isAddCyclic_of_area_eq_mul_chern h,
    range_area_le_zmultiples_of_monotone h,
    discreteTopology_range_area_of_monotone ⟨τ, h⟩,
    discreteTopology_map_area_ker_chern_of_monotone ⟨τ, h⟩⟩

/-- When `ω = τ c` and `c ≠ 0`, the positive-Chern generator has strictly positive minimal Chern
number, `laurentExponent` reverses `chernEquivInt`, and for `0 < τ` the Floer Novikov ring is
canonically isomorphic to the formal Laurent series ring `R⸨X⸩`. -/
theorem floerMonotone_laurent_reduction {R : Type*} [Semiring R] {τ : ℝ}
    (h : ∀ s : S, ω s = τ * (c s : ℝ)) (hc : c ≠ 0) (hτ : 0 < τ) :
    0 < PeriodGroup.chern ω c
        ((PeriodGroup.chernEquivInt (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hc).symm 1) ∧
      (∀ γ : PeriodGroup ω c,
        PeriodGroup.laurentExponent (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hc γ =
          -PeriodGroup.chernEquivInt (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hc γ) ∧
      (∀ (γ : PeriodGroup ω c) (r : R),
        NovikovRing.toLaurentSeries h hc hτ (NovikovSeries.single γ r) =
          HahnSeries.single
            (PeriodGroup.laurentExponent (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hc γ) r) :=
  ⟨PeriodGroup.chern_chernEquivInt_symm_pos _ hc,
    fun γ ↦ PeriodGroup.laurentExponent_apply _ hc γ,
    fun γ r ↦ NovikovRing.toLaurentSeries_single h hc hτ γ r⟩

/-- Monotone graded compactness of Floer product kernels: when `ω = τ c`, every product kernel of
raw degree `-n` over finitely many orbits has completed rows in `NovikovModule R F₀`. -/
theorem floerMonotone_novikovModule_finiteness {τ : ℝ} (h : ∀ s : S, ω s = τ * (c s : ℝ))
    {ι₀ : Type*} [Finite ι₀] {P₀ : ι₀ → Type*} [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
    {μ₀ : (Σ k, P₀ k) → ℤ}
    (hμ₀ : ∀ k γ (D : P₀ k), μ₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₀ ⟨k, D⟩)
    {n : ℤ} {R S₁ S₂ : Type*} [Semiring R] {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ}
    {κ : S₁ → S₂ → (Σ k, P₀ k) → R}
    (hμ : ∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n)
    (F₀ : (Σ k, P₀ k) → ℝ) (p₁ : S₁) (p₂ : S₂) :
    κ p₁ p₂ ∈ NovikovModule R F₀ :=
  mem_novikovModule_of_ker_le (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hμ₀ hμ F₀ p₁ p₂

/-- **Positive monotone witness.** On `S = ℤ` with `ω(k) = 2k` and `c(k) = k`, spherical
monotonicity holds with constant `τ = 2 > 0` and `c ≠ 0`: `PeriodGroup ω c` is nontrivial,
`PeriodGroup.chern ω c` is injective, the area period subgroup is discrete, and
`NovikovRing ℤ ω c ≃+* ℤ⸨X⸩`. -/
theorem floerMonotone_int_witness :
    let ω : ℤ →+ ℝ :=
      { toFun := fun k ↦ 2 * (k : ℝ)
        map_zero' := by simp
        map_add' := fun a b ↦ by push_cast; ring }
    let c : ℤ →+ ℤ := AddMonoidHom.id ℤ
    (∀ s : ℤ, ω s = 2 * (c s : ℝ)) ∧ (0 : ℝ) < 2 ∧ c ≠ 0 ∧
      c.ker ≤ ω.ker ∧ Function.Injective (PeriodGroup.chern ω c) ∧
      ¬ Subsingleton (PeriodGroup ω c) ∧
      DiscreteTopology (PeriodGroup.area ω c).range ∧
      Nonempty (NovikovRing ℤ ω c ≃+* ℤ⸨X⸩) := by
  intro ω c
  have hω : ∀ s : ℤ, ω s = 2 * (c s : ℝ) := fun s ↦ rfl
  have hc : c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : ℤ →+ ℤ ↦ f 1) h0
    simp [c] at h1
  have hker : c.ker ≤ ω.ker := PeriodGroup.ker_le_ker_of_area_eq_mul_chern hω
  have hinj : Function.Injective (PeriodGroup.chern ω c) :=
    PeriodGroup.chern_injective_of_area_eq_mul_chern hω
  have hnsub : ¬ Subsingleton (PeriodGroup ω c) := by
    rw [PeriodGroup.subsingleton_iff]
    push Not
    exact ⟨1, fun _ ↦ by simp [c]⟩
  exact ⟨hω, by norm_num, hc, hker, hinj, hnsub,
    discreteTopology_range_area_of_monotone ⟨2, hω⟩,
    ⟨NovikovRing.toLaurentSeries hω hc (by norm_num)⟩⟩

/-! ### Sharpness and separation witnesses from `DensePeriodExample` -/

private theorem not_discreteTopology_of_dense_addSubgroup {H : AddSubgroup ℝ}
    (hd : Dense (H : Set ℝ)) : ¬ DiscreteTopology H := by
  intro hdisc
  have hopen : IsOpen ({(0 : H)} : Set H) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUopen, hUeq⟩ := hopen
  have h0U : (0 : ℝ) ∈ U := by
    have h0mem : (0 : H) ∈ Subtype.val ⁻¹' U := by
      rw [hUeq]
      exact Set.mem_singleton _
    exact h0mem
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  have hne : (Set.Ioo (0 : ℝ) ε).Nonempty := ⟨ε / 2, by constructor <;> linarith⟩
  obtain ⟨x, hxIoo, hxH⟩ := hd.inter_open_nonempty (Set.Ioo (0 : ℝ) ε) isOpen_Ioo hne
  have hxU : x ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxIoo.1]
    exact hxIoo.2)
  have hx0 : (⟨x, hxH⟩ : H) = 0 := by
    have : (⟨x, hxH⟩ : H) ∈ ({(0 : H)} : Set H) := by
      rw [← hUeq]
      exact hxU
    exact Set.mem_singleton_iff.mp this
  have : x = 0 := congrArg Subtype.val hx0
  linarith [hxIoo.1]

/-- **Sharpness witness 1 (Non-monotone discrete-kernel regime on `S² × S²`).** With area
`a + √2 b` and Chern number `2 a + 2 b`, the Chern-zero area subgroup is `ℤ · (1 - √2)` and hence
discrete, yet monotonicity fails (`¬ ∃ τ, ∀ s, area s = τ * chern s`) and the full area period
subgroup is dense in `ℝ` (hence non-discrete). -/
theorem sphereProduct_nonmonotone_discreteKernel_separation :
    (PeriodGroup.chern DensePeriodExample.area DensePeriodExample.chernSphereProduct).ker.map
        (PeriodGroup.area DensePeriodExample.area DensePeriodExample.chernSphereProduct) =
      AddSubgroup.zmultiples (1 - √2) ∧
      DiscreteTopology
        ((PeriodGroup.chern DensePeriodExample.area DensePeriodExample.chernSphereProduct).ker.map
          (PeriodGroup.area DensePeriodExample.area DensePeriodExample.chernSphereProduct)) ∧
      ¬ (∃ τ : ℝ, ∀ s : ℤ × ℤ,
        DensePeriodExample.area s = τ * (DensePeriodExample.chernSphereProduct s : ℝ)) ∧
      Dense (Set.range
        (PeriodGroup.area DensePeriodExample.area DensePeriodExample.chernSphereProduct)) ∧
      ¬ DiscreteTopology
        (PeriodGroup.area DensePeriodExample.area DensePeriodExample.chernSphereProduct).range := by
  have hdense :
      Dense (Set.range
        (PeriodGroup.area DensePeriodExample.area DensePeriodExample.chernSphereProduct)) :=
    DensePeriodExample.dense_range_area_sphereProduct
  refine ⟨DensePeriodExample.map_area_ker_chern_sphereProduct,
    DensePeriodExample.discreteTopology_map_area_ker_chern_sphereProduct,
    fun h ↦ DensePeriodExample.not_ker_chern_le_ker_area
      (exists_area_eq_mul_chern_iff_ker_le.mp h),
    hdense, ?_⟩
  refine not_discreteTopology_of_dense_addSubgroup ?_
  simpa only [AddMonoidHom.coe_range] using hdense

/-- **Sharpness witness 2 (Zero-Chern dense-kernel regime).** With area `a + √2 b` and vanishing
Chern number `c = 0`, the Chern-zero area subgroup is dense in `ℝ`, fails to be discrete, and
meets every nonempty open interval infinitely often. -/
theorem chernZero_denseKernel_not_discreteTopology :
    Dense (((PeriodGroup.chern DensePeriodExample.area 0).ker.map
        (PeriodGroup.area DensePeriodExample.area 0) : AddSubgroup ℝ) : Set ℝ) ∧
      ¬ DiscreteTopology ((PeriodGroup.chern DensePeriodExample.area 0).ker.map
        (PeriodGroup.area DensePeriodExample.area 0)) ∧
      ∀ {a b : ℝ}, a < b →
        {γ : PeriodGroup DensePeriodExample.area 0 |
          PeriodGroup.area DensePeriodExample.area 0 γ ∈ Set.Ioo a b}.Infinite :=
  ⟨DensePeriodExample.dense_map_area_ker_chern_chernZero,
    not_discreteTopology_of_dense_addSubgroup
      DensePeriodExample.dense_map_area_ker_chern_chernZero,
    fun hab ↦ DensePeriodExample.infinite_setOf_area_mem_Ioo hab⟩

end MonotonicityAndLaurent

/-! ### Part 3: PSS Plane Sign/Coordinate Algebra, Action Bounds & Capping Independence -/

section PSSPlaneBridge

/-- **Headline theorem (PSS Plane Sign and Cylindrical-End Compatibility Package).** Combines the
sign algebra, reflection law between positive and negative planes, coordinate lift/inverse laws,
angular pullback, polar end-disc parameterization, and asymptotic Hamiltonian perturbation laws
for any `p : PSSPlane` and any period-one Hamiltonian `H`. -/
theorem pssPlane_endSign_cylindricalCompat_simp {M : Type*} (p : PSSPlane) {H : ℝ → M → ℝ}
    (hH : Function.Periodic H 1) :
    (p.endSign * p.endSign = 1 ∧ |p.endSign| = 1 ∧ p.endSign ≠ 0 ∧
      ∀ z : ℂ, PSSPlane.negative.cylindricalEndLift z =
        PSSPlane.positive.cylindricalEndLift (-z)) ∧
    ((∀ z : ℂ, (p.endCoord (p.cylindricalEndLift z)).re = z.re) ∧
      (∀ w : ℂ, w ≠ 0 → p.cylindricalEndLift (p.endCoord w) = w) ∧
      (∀ z v : ℂ,
        p.endAngularForm (p.cylindricalEndLift z) (deriv p.cylindricalEndLift z * v) = v.im) ∧
      (∀ (z : ℂ), 2 ≤ p.endSign * z.re → ∀ (x : M) (v : ℂ),
        p.perturbation H (p.cylindricalEndLift z) x (deriv p.cylindricalEndLift z * v) =
          v.im * H z.im x) ∧
      (∀ v : ℂ, p.endComponent H v =
        fun z x ↦ v.im * (smoothTransition (p.endSign * z.1 - 1) * H z.2 x)) ∧
      (∀ (R : ℝ) (z : ℝ × ℝ),
        p.endDisc R z =
          polarCoord.symm (Real.exp (2 * π * R) * z.1, 2 * π * p.endSign * z.2))) :=
  ⟨⟨p.endSign_mul_endSign, p.abs_endSign, p.endSign_ne_zero, PSSPlane.cylindricalEndLift_negative⟩,
    ⟨p.re_endCoord_cylindricalEndLift,
      fun _ hw ↦ p.cylindricalEndLift_endCoord hw,
      p.endAngularForm_cylindricalEndLift,
      fun _ hz x v ↦ PSSPlane.perturbation_cylindricalEndLift_of_two_le hH hz x v,
      fun v ↦ PSSPlane.endComponent_eq hH v,
      p.endDisc_eq_polarCoord_symm⟩⟩

/-- Concrete nontrivial `1`-periodic Hamiltonian witness for
`pssPlane_endSign_cylindricalCompat_simp` given by `H t x = sin (2 * π * t)`. -/
theorem pssPlane_sin_witness (p : PSSPlane) :
    let H : ℝ → ℝ → ℝ := fun t _ ↦ Real.sin (2 * π * t)
    Function.Periodic H 1 ∧
      (∀ (z : ℂ), 2 ≤ p.endSign * z.re → ∀ (x : ℝ) (v : ℂ),
        p.perturbation H (p.cylindricalEndLift z) x (deriv p.cylindricalEndLift z * v) =
          v.im * H z.im x) := by
  intro H
  have hH : Function.Periodic H 1 := fun t ↦ by
    dsimp [H]
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  exact ⟨hH, (pssPlane_endSign_cylindricalCompat_simp p hH).2.2.2.2.1⟩

/-! #### Action monotonicity on PSS planes in nondegenerate manifolds -/

section ActionMonotonicity

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ⊤ M]

/-- **PSS plane finite-radius capped action monotonicity**, together with explicit positive-end
(`ε = 1`: `-B ≤ A_H`) and negative-end (`ε = -1`: `A_H ≤ B`) specializations. -/
theorem pssPlane_cappedLoopAction_bound {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    {p : PSSPlane} {H : ℝ → M → ℝ} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry H))
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {R : ℝ} (hR : 2 ≤ R)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -B ≤ p.endSign * cappedLoopAction ω.1 H (fun t ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R) ∧
      (p = .positive → -B ≤ cappedLoopAction ω.1 H (fun t ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R)) ∧
      (p = .negative → cappedLoopAction ω.1 H (fun t ↦ u (Complex.equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R) ≤ B) := by
  have hmain := hω.neg_le_endSign_mul_cappedLoopAction_pssPlanePerturbation
    (p := p) hH hHs hB hu hR hJ hfloer
  refine ⟨hmain, ?_, ?_⟩
  · rintro rfl
    simpa only [PSSPlane.endSign_positive, one_mul] using hmain
  · rintro rfl
    simp only [PSSPlane.endSign_negative, neg_one_mul] at hmain ⊢
    linarith

/-- **PSS plane limiting capped action monotonicity**, together with explicit positive-end
(`-B ≤ a`) and negative-end (`a ≤ B`) bounds as `R → ∞`. -/
theorem pssPlane_tendsto_cappedLoopAction_bound {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    {p : PSSPlane} {H : ℝ → M → ℝ} (hH : Function.Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (Function.uncurry H))
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    {a : ℝ} (ha : Tendsto (fun R ↦ cappedLoopAction ω.1 H (fun t ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R)) atTop
        (𝓝 a)) :
    -B ≤ p.endSign * a ∧ (p = .positive → -B ≤ a) ∧ (p = .negative → a ≤ B) := by
  have hmain := hω.neg_le_endSign_mul_of_tendsto_cappedLoopAction_pssPlanePerturbation
    (p := p) hH hHs hB hu hJ hfloer ha
  refine ⟨hmain, ?_, ?_⟩
  · rintro rfl
    simpa only [PSSPlane.endSign_positive, one_mul] using hmain
  · rintro rfl
    simp only [PSSPlane.endSign_negative, neg_one_mul] at hmain
    linarith

end ActionMonotonicity

/-! #### Capping independence under weak exactness and monotone recapping bridge -/

section CappingAndRecapping

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- For a weakly exact smooth two-form `ω`, the capped action equals `-contractibleLoopAction`
and is independent of the choice of capping disc. -/
theorem cappedLoopAction_independent_of_cap_of_isWeaklyExact [IsManifold I ⊤ M]
    {ω : SmoothTwoForm I M} (hw : IsWeaklyExact ω.1) (H : ℝ → M → ℝ)
    {D D' : ℝ × ℝ → M} {γ : ℝ → M} {x x' : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) γ) (hD' : IsLoopCylinder I D' (fun _ ↦ x') γ) :
    cappedLoopAction ω.1 H γ D = -contractibleLoopAction ω.1 H γ ∧
      cappedLoopAction ω.1 H γ D = cappedLoopAction ω.1 H γ D' := by
  have hω : IsSmoothForm I 0 ω.1 := ω.isSmoothForm.of_le (by simp)
  have h1 := hw.cappedLoopAction_eq_neg_contractibleLoopAction hω H hD
  have h2 := hw.cappedLoopAction_eq_neg_contractibleLoopAction hω H hD'
  exact ⟨h1, h1.trans h2.symm⟩

/-- The constant linear symplectic form `KodairaThurston.Cover.symplecticForm.constSmooth` on the
universal cover `KodairaThurston.Cover` is weakly exact, and its capped loop action is
cap-independent and equals `-contractibleLoopAction`. -/
theorem isWeaklyExact_kodairaThurstonCover_symplecticForm :
    IsWeaklyExact KodairaThurston.Cover.symplecticForm.constSmooth.1 ∧
      ∀ (H : ℝ → KodairaThurston.Cover → ℝ)
        {D D' : ℝ × ℝ → KodairaThurston.Cover} {γ : ℝ → KodairaThurston.Cover}
        {x x' : KodairaThurston.Cover},
        IsLoopCylinder 𝓘(ℝ, KodairaThurston.Cover) D (fun _ ↦ x) γ →
        IsLoopCylinder 𝓘(ℝ, KodairaThurston.Cover) D' (fun _ ↦ x') γ →
        cappedLoopAction KodairaThurston.Cover.symplecticForm.constSmooth.1 H γ D =
            -contractibleLoopAction KodairaThurston.Cover.symplecticForm.constSmooth.1 H γ ∧
          cappedLoopAction KodairaThurston.Cover.symplecticForm.constSmooth.1 H γ D =
            cappedLoopAction KodairaThurston.Cover.symplecticForm.constSmooth.1 H γ D' := by
  have hw : IsWeaklyExact KodairaThurston.Cover.symplecticForm.constSmooth.1 := by
    rw [← KodairaThurston.Cover.symplecticForm.mextDeriv_radialPrimitive]
    exact isWeaklyExact_mextDeriv
      (KodairaThurston.Cover.symplecticForm.radialPrimitive.isSmoothForm.of_le (by simp))
  exact ⟨hw, fun H _ _ _ _ _ hD hD' ↦
    cappedLoopAction_independent_of_cap_of_isWeaklyExact hw H hD hD'⟩

/-- **Monotone recapping package.** When `ω = τ c` on spherical classes, recapping a capped
generator by `γ ∈ PeriodGroup ω c` shifts area by `τ * c₁(γ)` and grading by `2 * c₁(γ)`, leaves
the residue of the cochain degree modulo `2 c₁(Γ)` invariant, shifts the cochain degree by an even
integer, and yields completed rows in `NovikovModule` for every product kernel of raw degree
`-n`. -/
theorem monotone_recapping_action_grading_finiteness {S : Type*} [AddGroup S]
    {ω : S →+ ℝ} {c : S →+ ℤ} {τ : ℝ} (h : ∀ s : S, ω s = τ * (c s : ℝ))
    {ι₀ : Type*} [Finite ι₀] {P₀ : ι₀ → Type*} [∀ k, AddTorsor (PeriodGroup ω c) (P₀ k)]
    {μ₀ : (Σ k, P₀ k) → ℤ}
    (hμ₀ : ∀ k γ (D : P₀ k), μ₀ ⟨k, γ +ᵥ D⟩ = PeriodGroup.degree ω c γ + μ₀ ⟨k, D⟩)
    (n : ℤ) :
    (∀ γ : PeriodGroup ω c,
      PeriodGroup.area ω c γ = τ * PeriodGroup.chern ω c γ ∧
      PeriodGroup.degree ω c γ = 2 * PeriodGroup.chern ω c γ) ∧
    (∀ (k : ι₀) (γ : PeriodGroup ω c) (D : P₀ k),
      ((n - μ₀ ⟨k, γ +ᵥ D⟩ : ℤ) : ℤ ⧸ (PeriodGroup.degree ω c).range) =
        ((n - μ₀ ⟨k, D⟩ : ℤ) : ℤ ⧸ (PeriodGroup.degree ω c).range) ∧
      Even (n - μ₀ ⟨k, γ +ᵥ D⟩ - (n - μ₀ ⟨k, D⟩))) ∧
    (∀ {R S₁ S₂ : Type*} [Semiring R] {μ₁ : S₁ → ℤ} {μ₂ : S₂ → ℤ}
      {κ : S₁ → S₂ → (Σ k, P₀ k) → R},
      (∀ p₁ p₂ p₀, κ p₁ p₂ p₀ ≠ 0 → μ₀ p₀ = μ₁ p₁ + μ₂ p₂ - n) →
      ∀ (F₀ : (Σ k, P₀ k) → ℝ) (p₁ : S₁) (p₂ : S₂), κ p₁ p₂ ∈ NovikovModule R F₀) :=
  ⟨fun γ ↦ ⟨PeriodGroup.area_eq_mul_chern h γ, PeriodGroup.degree_apply ω c γ⟩,
    fun k γ D ↦ ⟨quotientMk_sub_vadd hμ₀ n k γ D, even_cochain_vadd_sub hμ₀ n k γ D⟩,
    fun hμ F₀ p₁ p₂ ↦
      mem_novikovModule_of_ker_le (PeriodGroup.ker_le_ker_of_area_eq_mul_chern h) hμ₀ hμ F₀ p₁ p₂⟩

end CappingAndRecapping

end PSSPlaneBridge

end Geometry.FloerKodairaKahlerInterop
