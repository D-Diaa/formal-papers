module

public import PaperLib.Dynamics.Torus.CircleSmoothSpace
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Self-Consistent Transfer Operators, Mean-Field Observables, and Strong-to-Weak Calculus

This module develops general dynamical and functional-analytic infrastructure for globally
coupled circle maps, their mean-field self-consistent transfer operators on `UnitAddCircle`,
strong-to-weak Fréchet and Gâteaux differentiability on nested normed spaces, symmetric
mean-field observables on `UnitAddTorus (Fin N)`, and local basins of attraction on
`UnitAddCircle.CircleCk 1`.

## Main definitions and results

* `Dynamics.IsWeaklyBounded`, `Dynamics.HasStrongToWeakFDerivAt`,
  `Dynamics.HasWeakGateauxDerivAt`, `Dynamics.HasDistributionalGateauxDerivAt`: strong-to-weak
  Fréchet, weak Gâteaux, and distributional Gâteaux differentiability on nested normed spaces
  and smooth circle spaces, together with the implications
  `HasStrongToWeakFDerivAt.hasWeakGateauxDerivAt` and
  `HasWeakGateauxDerivAt.hasDistributionalGateauxDerivAt`.
* `Dynamics.globallyCoupledMap`, `Dynamics.meanFieldMap`, `Dynamics.meanFieldMapDensity`,
  `Dynamics.selfConsistentTransferOp`, `Dynamics.meanFieldOrbit`, `Dynamics.meanFieldComp`:
  globally coupled torus dynamics, mean-field circle maps, self-consistent transfer operators,
  iterated self-consistent orbits (`meanFieldOrbit_eq_map_meanFieldComp`), and persistence of
  uniform expansion under small coupling (`circleMapDeriv_meanFieldMap`,
  `uniformExpansion_meanFieldMap`, `uniformExpansion_meanFieldMap_of_prodCkNorm`).
* `Dynamics.IsMeanFieldObservableSymm`, `Dynamics.HasMeanFieldScaling`,
  `Dynamics.effectiveOneCoordObservable`, `Dynamics.effectiveOneCoordObservable₀`,
  `Dynamics.HasLimitingOneCoordFluctuation`, `Dynamics.empiricalObservable`: symmetric
  mean-field observables on `UnitAddTorus (Fin N)`, coordinate independence under permutation
  symmetry (`effectiveOneCoordObservable_eq_of_symm`), and full verification for empirical
  average observables (`isMeanFieldObservableSymm_empiricalObservable`,
  `hasMeanFieldScaling_empiricalObservable`,
  `effectiveOneCoordObservable_empiricalObservable_sub_mean`,
  `hasLimitingOneCoordFluctuation_empiricalObservable`).
* `Dynamics.HasLocalBasinOfAttraction`: exponential local basins of attraction on
  `UnitAddCircle.CircleCk 1`, convergence of iterates (`HasLocalBasinOfAttraction.tendsto_iterate`),
  fixed-point characterization (`HasLocalBasinOfAttraction.fixedPoint`), and explicit
  contracting affine and constant operator witnesses.

All results are proved under standard Lean axioms.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter

public section

noncomputable section

namespace Dynamics

/-! ### Strong-to-Weak Fréchet, Weak Gâteaux, and Distributional Differentiability -/

section NestedDifferentiability

variable {E_s E_w : Type*}
  [NormedAddCommGroup E_s] [NormedSpace ℝ E_s]
  [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]

/-- A linear endomorphism `D : V →ₗ[ℝ] V` on a submodule `V` of a strong normed space `E_s` is
weakly bounded with respect to `ι : E_s →L[ℝ] E_w` if `‖ι (D ν)‖ ≤ C * ‖ν‖` for some constant
`C : ℝ` and all `ν : V`. -/
def IsWeaklyBounded (ι : E_s →L[ℝ] E_w) {V : Submodule ℝ E_s} (D : V →ₗ[ℝ] V) : Prop :=
  ∃ C : ℝ, ∀ ν : V, ‖ι (D ν : E_s)‖ ≤ C * ‖(ν : E_s)‖

/-- Definitional characterization of `Dynamics.IsWeaklyBounded`. -/
theorem isWeaklyBounded_def (ι : E_s →L[ℝ] E_w) {V : Submodule ℝ E_s} (D : V →ₗ[ℝ] V) :
    IsWeaklyBounded ι D ↔ ∃ C : ℝ, ∀ ν : V, ‖ι (D ν : E_s)‖ ≤ C * ‖(ν : E_s)‖ := by rfl

/-- Every continuous linear endomorphism `D : V →L[ℝ] V` is weakly bounded with respect to any
continuous linear embedding `ι : E_s →L[ℝ] E_w`. -/
theorem isWeaklyBounded_of_continuousLinearMap (ι : E_s →L[ℝ] E_w) {V : Submodule ℝ E_s}
    (D : V →L[ℝ] V) : IsWeaklyBounded ι D.toLinearMap := by
  refine ⟨‖ι‖ * ‖D‖, fun ν ↦ ?_⟩
  calc
    ‖ι (D ν : E_s)‖ ≤ ‖ι‖ * ‖(D ν : E_s)‖ := ι.le_opNorm _
    _ = ‖ι‖ * ‖D ν‖ := rfl
    _ ≤ ‖ι‖ * (‖D‖ * ‖ν‖) := mul_le_mul_of_nonneg_left (D.le_opNorm ν) (norm_nonneg ι)
    _ = (‖ι‖ * ‖D‖) * ‖(ν : E_s)‖ := by rw [mul_assoc]; rfl

/-- Strong-to-weak Fréchet differentiability of `ℱ : E_s → E_s` at `μStar` along perturbations
in `V` staying within `P`, with derivative `D : V →ₗ[ℝ] V`. -/
def HasStrongToWeakFDerivAt (ι : E_s →L[ℝ] E_w) (ℱ : E_s → E_s) (P : Set E_s)
    (V : Submodule ℝ E_s) (μStar : E_s) (D : V →ₗ[ℝ] V) : Prop :=
  IsWeaklyBounded ι D ∧
    Tendsto
      (fun ν : V ↦ ‖ι (ℱ (μStar + (ν : E_s)) - ℱ μStar - (D ν : E_s))‖ / ‖(ν : E_s)‖)
      (𝓝[{ν : V | (ν : E_s) ≠ 0 ∧ μStar + (ν : E_s) ∈ P}] (0 : V))
      (𝓝 0)

/-- Definitional characterization of `Dynamics.HasStrongToWeakFDerivAt`. -/
theorem hasStrongToWeakFDerivAt_def (ι : E_s →L[ℝ] E_w) (ℱ : E_s → E_s) (P : Set E_s)
    (V : Submodule ℝ E_s) (μStar : E_s) (D : V →ₗ[ℝ] V) :
    HasStrongToWeakFDerivAt ι ℱ P V μStar D ↔
      IsWeaklyBounded ι D ∧
        Tendsto
          (fun ν : V ↦ ‖ι (ℱ (μStar + (ν : E_s)) - ℱ μStar - (D ν : E_s))‖ / ‖(ν : E_s)‖)
          (𝓝[{ν : V | (ν : E_s) ≠ 0 ∧ μStar + (ν : E_s) ∈ P}] (0 : V))
          (𝓝 0) := by rfl

/-- Weak Gâteaux differentiability of `ℱ : E_s → E_s` at `μStar` along admissible directions
in `V` with respect to `ι : E_s →L[ℝ] E_w`. -/
def HasWeakGateauxDerivAt (ι : E_s →L[ℝ] E_w) (ℱ : E_s → E_s) (P : Set E_s)
    (V : Submodule ℝ E_s) (μStar : E_s) (D : V →ₗ[ℝ] V) : Prop :=
  IsWeaklyBounded ι D ∧
    ∀ ν : V,
      (∀ᶠ ε : ℝ in 𝓝[≠] 0, μStar + ε • (ν : E_s) ∈ P) →
      Tendsto
        (fun ε : ℝ ↦ ε⁻¹ • ι (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar))
        (𝓝[≠] 0)
        (𝓝 (ι (D ν : E_s)))

/-- Definitional characterization of `Dynamics.HasWeakGateauxDerivAt`. -/
theorem hasWeakGateauxDerivAt_def (ι : E_s →L[ℝ] E_w) (ℱ : E_s → E_s) (P : Set E_s)
    (V : Submodule ℝ E_s) (μStar : E_s) (D : V →ₗ[ℝ] V) :
    HasWeakGateauxDerivAt ι ℱ P V μStar D ↔
      IsWeaklyBounded ι D ∧
        ∀ ν : V,
          (∀ᶠ ε : ℝ in 𝓝[≠] 0, μStar + ε • (ν : E_s) ∈ P) →
          Tendsto
            (fun ε : ℝ ↦ ε⁻¹ • ι (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar))
            (𝓝[≠] 0)
            (𝓝 (ι (D ν : E_s))) := by rfl

/-- Strong-to-weak Fréchet differentiability implies weak Gâteaux differentiability along every
admissible direction in `V`. -/
theorem HasStrongToWeakFDerivAt.hasWeakGateauxDerivAt {ι : E_s →L[ℝ] E_w} {ℱ : E_s → E_s}
    {P : Set E_s} {V : Submodule ℝ E_s} {μStar : E_s} {D : V →ₗ[ℝ] V}
    (hF : HasStrongToWeakFDerivAt ι ℱ P V μStar D) :
    HasWeakGateauxDerivAt ι ℱ P V μStar D := by
  refine ⟨hF.1, fun ν hP ↦ ?_⟩
  by_cases hν : (ν : E_s) = 0
  · have hν0 : ν = 0 := Subtype.ext hν
    subst hν0
    simp only [Submodule.coe_zero, smul_zero, add_zero, sub_self, map_zero]
    exact tendsto_const_nhds
  · have hg_tendsto :
        Tendsto (fun ε : ℝ ↦ ε • ν) (𝓝[≠] 0)
          (𝓝[{w : V | (w : E_s) ≠ 0 ∧ μStar + (w : E_s) ∈ P}] (0 : V)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ ε • ν) := continuous_id.smul continuous_const
        have h0 : Tendsto (fun ε : ℝ ↦ ε • ν) (𝓝 0) (𝓝 (0 : V)) := by
          simpa using hcont.tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, hP] with ε hε hεP
        exact ⟨smul_ne_zero hε hν, hεP⟩
    have hrem : Tendsto
        (fun ε : ℝ ↦
          (‖ι (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar - (D (ε • ν) : E_s))‖ /
            ‖ε • (ν : E_s)‖) * ‖(ν : E_s)‖)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hF.2.comp hg_tendsto).mul_const ‖(ν : E_s)‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hrem.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    have hnorm_ν : ‖(ν : E_s)‖ ≠ 0 := norm_ne_zero_iff.mpr hν
    have hdiff :
        ε⁻¹ • ι (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar) - ι (D ν : E_s) =
          ε⁻¹ • ι (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar - (D (ε • ν) : E_s)) := by
      rw [map_sub (f := ι) (ℱ (μStar + ε • (ν : E_s)) - ℱ μStar), smul_sub, D.map_smul,
        Submodule.coe_smul_of_tower, ι.map_smul, inv_smul_smul₀ hε']
    rw [hdiff, norm_smul, norm_smul, norm_inv, Real.norm_eq_abs]
    field_simp [abs_ne_zero.mpr hε', hnorm_ν]

/-- An affine map `x ↦ x₀ + L x` built from a continuous linear endomorphism `L : E_s →L[ℝ] E_s`
leaving `V` invariant is strong-to-weak Fréchet differentiable at every point. -/
theorem hasStrongToWeakFDerivAt_affine (ι : E_s →L[ℝ] E_w) (x₀ : E_s) (L : E_s →L[ℝ] E_s)
    (P : Set E_s) (V : Submodule ℝ E_s) (hV : ∀ ν ∈ V, L ν ∈ V) (μStar : E_s) :
    HasStrongToWeakFDerivAt ι (fun x ↦ x₀ + L x) P V μStar (L.toLinearMap.restrict hV) := by
  refine ⟨?_, ?_⟩
  · refine ⟨‖ι‖ * ‖L‖, fun ν ↦ ?_⟩
    calc
      ‖ι ((L.toLinearMap.restrict hV ν : V) : E_s)‖ = ‖ι (L (ν : E_s))‖ := rfl
      _ ≤ ‖ι‖ * ‖L (ν : E_s)‖ := ι.le_opNorm _
      _ ≤ ‖ι‖ * (‖L‖ * ‖(ν : E_s)‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg ι)
      _ = (‖ι‖ * ‖L‖) * ‖(ν : E_s)‖ := by rw [mul_assoc]
  · have hzero : (fun ν : V ↦
        ‖ι ((x₀ + L (μStar + (ν : E_s))) - (x₀ + L μStar) -
          ((L.toLinearMap.restrict hV ν : V) : E_s))‖ / ‖(ν : E_s)‖) = fun _ ↦ 0 := by
      ext ν
      have hsub : (x₀ + L (μStar + (ν : E_s))) - (x₀ + L μStar) -
          ((L.toLinearMap.restrict hV ν : V) : E_s) = 0 := by
        change (x₀ + L (μStar + (ν : E_s))) - (x₀ + L μStar) - L (ν : E_s) = 0
        rw [map_add]
        abel
      rw [hsub]
      simp
    rw [hzero]
    exact tendsto_const_nhds

end NestedDifferentiability

/-- Distributional (test-function) Gâteaux differentiability of an operator on
`UnitAddCircle.CircleCk k` at `μStar` along admissible zero-mean perturbations. -/
def HasDistributionalGateauxDerivAt {k : ℕ}
    (ℱ : UnitAddCircle.CircleCk k → UnitAddCircle.CircleCk k)
    (P : Set (UnitAddCircle.CircleCk k))
    (μStar : UnitAddCircle.CircleCk k)
    (D : UnitAddCircle.CircleCk.zeroMeanSubmodule k →ₗ[ℝ]
      UnitAddCircle.CircleCk.zeroMeanSubmodule k) : Prop :=
  ∀ ν : UnitAddCircle.CircleCk.zeroMeanSubmodule k,
    (∀ᶠ ε : ℝ in 𝓝[≠] 0, μStar + ε • (ν : UnitAddCircle.CircleCk k) ∈ P) →
    ∀ φ : UnitAddCircle → ℝ, Continuous φ →
      Tendsto
        (fun ε : ℝ ↦
          ε⁻¹ * ∫ x, φ x *
            (ℱ (μStar + ε • (ν : UnitAddCircle.CircleCk k)) x - ℱ μStar x)
            ∂AddCircle.haarAddCircle)
        (𝓝[≠] 0)
        (𝓝 (∫ x, φ x * (D ν : UnitAddCircle.CircleCk k) x ∂AddCircle.haarAddCircle))

/-- Definitional characterization of `Dynamics.HasDistributionalGateauxDerivAt`. -/
theorem hasDistributionalGateauxDerivAt_def {k : ℕ}
    (ℱ : UnitAddCircle.CircleCk k → UnitAddCircle.CircleCk k)
    (P : Set (UnitAddCircle.CircleCk k))
    (μStar : UnitAddCircle.CircleCk k)
    (D : UnitAddCircle.CircleCk.zeroMeanSubmodule k →ₗ[ℝ]
      UnitAddCircle.CircleCk.zeroMeanSubmodule k) :
    HasDistributionalGateauxDerivAt ℱ P μStar D ↔
      ∀ ν : UnitAddCircle.CircleCk.zeroMeanSubmodule k,
        (∀ᶠ ε : ℝ in 𝓝[≠] 0, μStar + ε • (ν : UnitAddCircle.CircleCk k) ∈ P) →
        ∀ φ : UnitAddCircle → ℝ, Continuous φ →
          Tendsto
            (fun ε : ℝ ↦
              ε⁻¹ * ∫ x, φ x *
                (ℱ (μStar + ε • (ν : UnitAddCircle.CircleCk k)) x - ℱ μStar x)
                ∂AddCircle.haarAddCircle)
            (𝓝[≠] 0)
            (𝓝 (∫ x, φ x * (D ν : UnitAddCircle.CircleCk k) x ∂AddCircle.haarAddCircle)) := by
  rfl

/-- Weak Gâteaux differentiability into `UnitAddCircle.CircleCk 0` implies distributional
Gâteaux differentiability against every continuous test function on `UnitAddCircle`. -/
theorem HasWeakGateauxDerivAt.hasDistributionalGateauxDerivAt {k : ℕ}
    {ℱ : UnitAddCircle.CircleCk k → UnitAddCircle.CircleCk k}
    {P : Set (UnitAddCircle.CircleCk k)}
    {μStar : UnitAddCircle.CircleCk k}
    {D : UnitAddCircle.CircleCk.zeroMeanSubmodule k →ₗ[ℝ]
      UnitAddCircle.CircleCk.zeroMeanSubmodule k}
    (hG : HasWeakGateauxDerivAt (UnitAddCircle.CircleCk.embed (Nat.zero_le k))
      ℱ P (UnitAddCircle.CircleCk.zeroMeanSubmodule k) μStar D) :
    HasDistributionalGateauxDerivAt ℱ P μStar D := by
  intro ν hP φ hφ
  have hlim := UnitAddCircle.CircleCk.tendsto_integral_mul_of_tendsto_norm (hG.2 ν hP) hφ
  have hfun :
      (fun ε : ℝ ↦
        ∫ x, φ x *
          (ε⁻¹ • UnitAddCircle.CircleCk.embed (Nat.zero_le k)
            (ℱ (μStar + ε • (ν : UnitAddCircle.CircleCk k)) - ℱ μStar)) x
          ∂AddCircle.haarAddCircle) =
      (fun ε : ℝ ↦
        ε⁻¹ * ∫ x, φ x *
          (ℱ (μStar + ε • (ν : UnitAddCircle.CircleCk k)) x - ℱ μStar x)
          ∂AddCircle.haarAddCircle) := by
    ext ε
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    ext x
    simp only [UnitAddCircle.CircleCk.coe_smul, Pi.smul_apply, smul_eq_mul,
      UnitAddCircle.CircleCk.embed_apply, UnitAddCircle.CircleCk.coe_sub, Pi.sub_apply]
    ring
  have htarget :
      (∫ x, φ x *
        UnitAddCircle.CircleCk.embed (Nat.zero_le k) (D ν : UnitAddCircle.CircleCk k) x
        ∂AddCircle.haarAddCircle) =
      (∫ x, φ x * (D ν : UnitAddCircle.CircleCk k) x ∂AddCircle.haarAddCircle) := by
    congr 1
    ext x
    rw [UnitAddCircle.CircleCk.embed_apply]
  rw [hfun, htarget] at hlim
  exact hlim

/-- Strong-to-weak Fréchet differentiability into `UnitAddCircle.CircleCk 0` implies
distributional Gâteaux differentiability against every continuous test function. -/
theorem HasStrongToWeakFDerivAt.hasDistributionalGateauxDerivAt {k : ℕ}
    {ℱ : UnitAddCircle.CircleCk k → UnitAddCircle.CircleCk k}
    {P : Set (UnitAddCircle.CircleCk k)}
    {μStar : UnitAddCircle.CircleCk k}
    {D : UnitAddCircle.CircleCk.zeroMeanSubmodule k →ₗ[ℝ]
      UnitAddCircle.CircleCk.zeroMeanSubmodule k}
    (hF : HasStrongToWeakFDerivAt (UnitAddCircle.CircleCk.embed (Nat.zero_le k))
      ℱ P (UnitAddCircle.CircleCk.zeroMeanSubmodule k) μStar D) :
    HasDistributionalGateauxDerivAt ℱ P μStar D :=
  hF.hasWeakGateauxDerivAt.hasDistributionalGateauxDerivAt

/-! ### Globally Coupled Maps, Mean-Field Map, and Self-Consistent Transfer Operator -/

/-- The `N`-particle globally coupled circle map on `UnitAddTorus (Fin N)` with uncoupled map
`f : UnitAddCircle → UnitAddCircle` and pairwise coupling `h : UnitAddCircle × UnitAddCircle → ℝ`.
-/
def globallyCoupledMap (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (N : ℕ)
    (x : UnitAddTorus (Fin N)) : UnitAddTorus (Fin N) :=
  fun k ↦ f (x k) + ((((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, h (x k, x j)) : ℝ) : UnitAddCircle)

/-- Definitional unfolding lemma for `Dynamics.globallyCoupledMap`. -/
theorem globallyCoupledMap_def (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (N : ℕ) :
    globallyCoupledMap f h N = fun x k ↦
      f (x k) +
        ((((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, h (x k, x j)) : ℝ) : UnitAddCircle) := by
  rfl

/-- Coordinatewise formula for `Dynamics.globallyCoupledMap`. -/
@[simp]
theorem globallyCoupledMap_apply (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (N : ℕ)
    (x : UnitAddTorus (Fin N)) (k : Fin N) :
    globallyCoupledMap f h N x k =
      f (x k) +
        ((((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase k, h (x k, x j)) : ℝ) : UnitAddCircle) := by
  rfl

/-- The mean-field circle map `f_μ(x) = f(x) + ∫ h(x, y) dμ(y) (mod 1)` induced by a measure
`μ` on `UnitAddCircle`. -/
def meanFieldMap (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ : Measure UnitAddCircle)
    (x : UnitAddCircle) : UnitAddCircle :=
  f x + (((∫ y, h (x, y) ∂μ) : ℝ) : UnitAddCircle)

/-- Definitional unfolding lemma for `Dynamics.meanFieldMap`. -/
theorem meanFieldMap_def (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ : Measure UnitAddCircle) :
    meanFieldMap f h μ = fun x ↦ f x + (((∫ y, h (x, y) ∂μ) : ℝ) : UnitAddCircle) := by
  rfl

/-- Pointwise formula for `Dynamics.meanFieldMap`. -/
@[simp]
theorem meanFieldMap_apply (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ : Measure UnitAddCircle)
    (x : UnitAddCircle) :
    meanFieldMap f h μ x = f x + (((∫ y, h (x, y) ∂μ) : ℝ) : UnitAddCircle) := by
  rfl

/-- The density-parametrized mean-field circle map `x ↦ f(x) + ∫ h(x, y) ρ(y) dy (mod 1)`
with respect to Haar measure on `UnitAddCircle`. -/
def meanFieldMapDensity (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (ρ : UnitAddCircle → ℝ)
    (x : UnitAddCircle) : UnitAddCircle :=
  f x + (((∫ y, h (x, y) * ρ y ∂AddCircle.haarAddCircle) : ℝ) : UnitAddCircle)

/-- Definitional unfolding lemma for `Dynamics.meanFieldMapDensity`. -/
theorem meanFieldMapDensity_def (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (ρ : UnitAddCircle → ℝ) :
    meanFieldMapDensity f h ρ =
      fun x ↦ f x + (((∫ y, h (x, y) * ρ y ∂AddCircle.haarAddCircle) : ℝ) : UnitAddCircle) := by
  rfl

/-- Pointwise formula for `Dynamics.meanFieldMapDensity`. -/
@[simp]
theorem meanFieldMapDensity_apply (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (ρ : UnitAddCircle → ℝ)
    (x : UnitAddCircle) :
    meanFieldMapDensity f h ρ x =
      f x + (((∫ y, h (x, y) * ρ y ∂AddCircle.haarAddCircle) : ℝ) : UnitAddCircle) := by
  rfl

/-- For a smooth probability density `g ∈ CircleCk.probDensities k`, the density-parametrized
mean-field map agrees with the measure-parametrized mean-field map for `g.toMeasure`. -/
theorem meanFieldMapDensity_eq_meanFieldMap {k : ℕ} (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) {g : UnitAddCircle.CircleCk k}
    (hg : g ∈ UnitAddCircle.CircleCk.probDensities k) :
    meanFieldMapDensity f h g = meanFieldMap f h g.toMeasure := by
  funext x
  simp only [meanFieldMapDensity_apply, meanFieldMap_apply]
  congr 2
  rw [UnitAddCircle.CircleCk.toMeasure_def]
  have hmeas : Measurable (fun y : UnitAddCircle ↦ ENNReal.ofReal (g y)) :=
    ENNReal.measurable_ofReal.comp g.continuous.measurable
  have hfin : ∀ᵐ y ∂AddCircle.haarAddCircle, ENNReal.ofReal (g y) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  congr 1
  ext y
  have hnonneg : 0 ≤ g y := (UnitAddCircle.CircleCk.mem_probDensities_iff.mp hg).1 y
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul, mul_comm]

/-- The mean-field shift `x ↦ ∫ y, h (x, y) ∂μ` is continuous whenever `h` is continuous and
`μ` is a finite measure on `UnitAddCircle`. -/
theorem continuous_meanFieldShift {h : UnitAddCircle × UnitAddCircle → ℝ} (hh : Continuous h)
    (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Continuous (fun x : UnitAddCircle ↦ ∫ y, h (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · intro x
    exact (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun y ↦ hM (x, y) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun y ↦
      hh.comp (continuous_id.prodMk continuous_const)

/-- The mean-field map `meanFieldMap f h μ` is continuous whenever `f` and `h` are continuous
and `μ` is a finite measure. -/
theorem continuous_meanFieldMap {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} (hf : Continuous f) (hh : Continuous h)
    (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Continuous (meanFieldMap f h μ) :=
  hf.add (QuotientAddGroup.continuous_mk.comp (continuous_meanFieldShift hh μ))

/-- The self-consistent transfer operator `ℱ(μ) = (f_μ)_* μ` pushing forward a measure `μ`
under its own mean-field map `meanFieldMap f h μ`. -/
def selfConsistentTransferOp (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ : Measure UnitAddCircle) :
    Measure UnitAddCircle :=
  μ.map (meanFieldMap f h μ)

/-- Definitional unfolding lemma for `Dynamics.selfConsistentTransferOp`. -/
theorem selfConsistentTransferOp_def (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ : Measure UnitAddCircle) :
    selfConsistentTransferOp f h μ = μ.map (meanFieldMap f h μ) := by
  rfl

/-- The `l`-th iterate of the self-consistent transfer operator starting from `μ₀`. -/
def meanFieldOrbit (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) (l : ℕ) :
    Measure UnitAddCircle :=
  (selfConsistentTransferOp f h)^[l] μ₀

/-- Definitional unfolding lemma for `Dynamics.meanFieldOrbit`. -/
theorem meanFieldOrbit_def (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) (l : ℕ) :
    meanFieldOrbit f h μ₀ l = (selfConsistentTransferOp f h)^[l] μ₀ := by
  rfl

/-- Base case `l = 0` of `Dynamics.meanFieldOrbit`. -/
@[simp]
theorem meanFieldOrbit_zero (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) :
    meanFieldOrbit f h μ₀ 0 = μ₀ := by
  rfl

/-- Recursive step of `Dynamics.meanFieldOrbit`. -/
@[simp]
theorem meanFieldOrbit_succ (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) (l : ℕ) :
    meanFieldOrbit f h μ₀ (l + 1) = selfConsistentTransferOp f h (meanFieldOrbit f h μ₀ l) :=
  Function.iterate_succ_apply' (selfConsistentTransferOp f h) l μ₀

/-- Nonautonomous `l`-step composition `f_{μ_{l-1}} ∘ ⋯ ∘ f_{μ_0}` along the self-consistent
orbit `μ_j = meanFieldOrbit f h μ₀ j`. -/
def meanFieldComp (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) :
    ℕ → UnitAddCircle → UnitAddCircle
  | 0 => id
  | l + 1 => meanFieldMap f h (meanFieldOrbit f h μ₀ l) ∘ meanFieldComp f h μ₀ l

/-- Base case `l = 0` of `Dynamics.meanFieldComp`. -/
@[simp]
theorem meanFieldComp_zero (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) :
    meanFieldComp f h μ₀ 0 = id := by
  rfl

/-- Recursive step of `Dynamics.meanFieldComp`. -/
@[simp]
theorem meanFieldComp_succ (f : UnitAddCircle → UnitAddCircle)
    (h : UnitAddCircle × UnitAddCircle → ℝ) (μ₀ : Measure UnitAddCircle) (l : ℕ) :
    meanFieldComp f h μ₀ (l + 1) =
      meanFieldMap f h (meanFieldOrbit f h μ₀ l) ∘ meanFieldComp f h μ₀ l := by
  rfl

/-- Every iterate of the self-consistent orbit starting from a probability measure is a
probability measure when `f` and `h` are continuous. -/
theorem isProbabilityMeasure_meanFieldOrbit {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} (hf : Continuous f) (hh : Continuous h)
    (μ₀ : Measure UnitAddCircle) [IsProbabilityMeasure μ₀] (l : ℕ) :
    IsProbabilityMeasure (meanFieldOrbit f h μ₀ l) := by
  induction l with
  | zero => simpa using (inferInstance : IsProbabilityMeasure μ₀)
  | succ l ih =>
    rw [meanFieldOrbit_succ, selfConsistentTransferOp_def]
    have := ih
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_meanFieldMap hf hh _).aemeasurable).mpr ih

/-- Every nonautonomous composition `meanFieldComp f h μ₀ l` is continuous when `f` and `h` are
continuous and `μ₀` is a probability measure. -/
theorem continuous_meanFieldComp {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} (hf : Continuous f) (hh : Continuous h)
    (μ₀ : Measure UnitAddCircle) [IsProbabilityMeasure μ₀] (l : ℕ) :
    Continuous (meanFieldComp f h μ₀ l) := by
  induction l with
  | zero => exact continuous_id
  | succ l ih =>
    rw [meanFieldComp_succ]
    have := isProbabilityMeasure_meanFieldOrbit hf hh μ₀ l
    exact (continuous_meanFieldMap hf hh (meanFieldOrbit f h μ₀ l)).comp ih

/-- The `l`-th iterate of the self-consistent transfer operator equals the pushforward of `μ₀`
by the `l`-step nonautonomous composition `meanFieldComp f h μ₀ l`. -/
theorem meanFieldOrbit_eq_map_meanFieldComp {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} (hf : Continuous f) (hh : Continuous h)
    (μ₀ : Measure UnitAddCircle) [IsProbabilityMeasure μ₀] (l : ℕ) :
    IsProbabilityMeasure (meanFieldOrbit f h μ₀ l) ∧
      meanFieldOrbit f h μ₀ l = μ₀.map (meanFieldComp f h μ₀ l) := by
  refine ⟨isProbabilityMeasure_meanFieldOrbit hf hh μ₀ l, ?_⟩
  induction l with
  | zero => simp
  | succ l ih =>
    rw [meanFieldOrbit_succ, selfConsistentTransferOp_def, meanFieldComp_succ]
    have := isProbabilityMeasure_meanFieldOrbit hf hh μ₀ l
    have hcont_step : Continuous (meanFieldMap f h (meanFieldOrbit f h μ₀ l)) :=
      continuous_meanFieldMap hf hh (meanFieldOrbit f h μ₀ l)
    have hcont_prev : Continuous (meanFieldComp f h μ₀ l) :=
      continuous_meanFieldComp hf hh μ₀ l
    calc
      (meanFieldOrbit f h μ₀ l).map (meanFieldMap f h (meanFieldOrbit f h μ₀ l))
          = (μ₀.map (meanFieldComp f h μ₀ l)).map (meanFieldMap f h (meanFieldOrbit f h μ₀ l)) := by
            rw [← ih]
      _ = μ₀.map (meanFieldMap f h (meanFieldOrbit f h μ₀ l) ∘ meanFieldComp f h μ₀ l) :=
            Measure.map_map hcont_step.measurable hcont_prev.measurable

/-! ### Differentiation of the Mean-Field Map and Persistence of Uniform Expansion -/

private theorem hasMFDerivAt_add_circle (a b : UnitAddCircle) :
    HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) (a, b)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  let add : UnitAddCircle × UnitAddCircle → UnitAddCircle := fun p ↦ p.1 + p.2
  let π₂ : ℝ × ℝ → UnitAddCircle × UnitAddCircle :=
    Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
  have hadd_diff : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) add (π₂ (s, t)) :=
    (contMDiff_add (I := 𝓘(ℝ)) (G := UnitAddCircle) (n := 1)).mdifferentiable one_ne_zero _
  have hcomp_lift : add ∘ π₂ = ((↑) : ℝ → UnitAddCircle) ∘ (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
    ext z
    simp [add, π₂, QuotientAddGroup.mk_add]
  have hsum : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun z : ℝ × ℝ ↦ z.1 + z.2) (s, t)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (hasFDerivAt_fst.add hasFDerivAt_snd).hasMFDerivAt
  have hcomp1 := (AddCircle.hasMFDerivAt_coe (1 : ℝ) (s + t)).comp (s, t) hsum
  rw [← hcomp_lift] at hcomp1
  have hcomp2 := hadd_diff.hasMFDerivAt.comp (s, t)
    (AddCircle.hasMFDerivAt_prodMap_coe (1 : ℝ) (1 : ℝ) (s, t))
  have heq : mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) add (π₂ (s, t)) =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext v
    exact DFunLike.congr_fun (hcomp2.mfderiv.symm.trans hcomp1.mfderiv) v
  rw [← heq]
  exact hadd_diff.hasMFDerivAt

private theorem hasDerivAt_h_comp_coe {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 h) (y : UnitAddCircle) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ h ((s : UnitAddCircle), y))
      (UnitAddCircle.prodPartial₁ h ((u : UnitAddCircle), y)) u := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  let H : ℝ × ℝ → ℝ := h ∘ Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
  have hH_cd : ContDiff ℝ 1 H := by
    have hiff :=
      (AddCircle.isLocalDiffeomorph_prodMap_coe (1 : ℝ) (1 : ℝ) (1 : ℕ∞ω)).contMDiff_comp_iff
        (g := h) (I' := 𝓘(ℝ)) (AddCircle.prodMap_coe_surjective (1 : ℝ) (1 : ℝ)) le_rfl
    rw [← contMDiff_iff_contDiff]
    exact hiff.mpr hh
  have hH_diff : DifferentiableAt ℝ H (u, r) :=
    (hH_cd.differentiable one_ne_zero).differentiableAt
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, r)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u r)
  have hcomp : HasDerivAt (fun s : ℝ ↦ H (s, r)) (fderiv ℝ H (u, r) (1, 0)) u :=
    hH_diff.hasFDerivAt.comp_hasDerivAt u hpair
  have hval : UnitAddCircle.prodPartial₁ h ((u : UnitAddCircle), (r : UnitAddCircle)) =
      fderiv ℝ H (u, r) (1, 0) :=
    UnitAddCircle.prodPartial₁_coe h (u, r)
  rw [hval]
  exact hcomp

private theorem hasDerivAt_meanFieldShift_comp_coe {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 h) (μ : Measure UnitAddCircle)
    [IsFiniteMeasure μ] (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ y, h ((s : UnitAddCircle), y) ∂μ)
      (∫ y, UnitAddCircle.prodPartial₁ h ((t : UnitAddCircle), y) ∂μ) t := by
  have hcont_h : Continuous h := hh.continuous
  have hcont_p1 : Continuous (UnitAddCircle.prodPartial₁ h) :=
    (UnitAddCircle.contMDiff_prodPartial₁ (k := 0) (by simpa using hh)).continuous
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_p1.continuousOn
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t 1) (Metric.ball_mem_nhds t zero_lt_one)
    (F := fun (s : ℝ) y ↦ h ((s : UnitAddCircle), y))
    (F' := fun (s : ℝ) y ↦ UnitAddCircle.prodPartial₁ h ((s : UnitAddCircle), y))
    (bound := fun _ ↦ B)
    (Filter.Eventually.of_forall fun s ↦
      (hcont_h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hcont_h.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hcont_p1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y s _ ↦ hB ((s : UnitAddCircle), y) (Set.mem_univ _))
    (integrable_const (μ := μ) B)
    (Filter.Eventually.of_forall fun y s _ ↦ hasDerivAt_h_comp_coe hh y s)
  exact hres.2

/-- The circle map derivative of the mean-field map `meanFieldMap f h μ` splits as the sum of
the derivative of `f` and the `μ`-average of `prodPartial₁ h`. -/
theorem circleMapDeriv_meanFieldMap {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 h)
    (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] (x : UnitAddCircle) :
    UnitAddCircle.circleMapDeriv (meanFieldMap f h μ) x =
      UnitAddCircle.circleMapDeriv f x + ∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  let Φ : UnitAddCircle → ℝ := fun u ↦ ∫ y, h (u, y) ∂μ
  have hΦ_deriv : HasDerivAt (fun s : ℝ ↦ Φ (s : UnitAddCircle))
      (∫ y, UnitAddCircle.prodPartial₁ h ((t : UnitAddCircle), y) ∂μ) t :=
    hasDerivAt_meanFieldShift_comp_coe hh μ t
  have hΦ_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) Φ (t : UnitAddCircle) :=
    ((AddCircle.isLocalDiffeomorph_coe (1 : ℝ) 1 t).mdifferentiableAt_comp_iff
      one_ne_zero).mp (hΦ_deriv.differentiableAt.mdifferentiableAt)
  have hf_mdiff : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f (t : UnitAddCircle) :=
    (hf.mdifferentiable one_ne_zero) _
  have hcoeΦ := (AddCircle.hasMFDerivAt_coe (1 : ℝ) (Φ (t : UnitAddCircle))).comp
    (t : UnitAddCircle) hΦ_mdiff.hasMFDerivAt
  have hpair := hf_mdiff.hasMFDerivAt.prodMk hcoeΦ
  have hcomp := (hasMFDerivAt_add_circle (f (t : UnitAddCircle))
    ((Φ (t : UnitAddCircle) : ℝ) : UnitAddCircle)).comp (t : UnitAddCircle) hpair
  have heval : UnitAddCircle.circleMapDeriv (meanFieldMap f h μ) (t : UnitAddCircle) =
      UnitAddCircle.circleMapDeriv f (t : UnitAddCircle) +
        UnitAddCircle.circleDeriv Φ (t : UnitAddCircle) := by
    rw [UnitAddCircle.circleMapDeriv_apply, UnitAddCircle.circleMapDeriv_apply,
      UnitAddCircle.circleDeriv_apply]
    exact DFunLike.congr_fun hcomp.mfderiv (1 : ℝ)
  rw [heval, UnitAddCircle.circleDeriv_coe, hΦ_deriv.deriv]

/-- Persistence of uniform expansion under small mean-field coupling: if `|f'(x)| ≥ lam` and
`M_h := sup |∂₁ h| < lam - 1`, then for every probability measure `μ`, the mean-field map
`meanFieldMap f h μ` remains uniformly expanding with lower bound `lam - M_h > 1`. -/
theorem uniformExpansion_meanFieldMap {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} {lam : ℝ}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 h)
    (hexp : ∀ x, lam ≤ |UnitAddCircle.circleMapDeriv f x|)
    (hsmall : (⨆ p : UnitAddCircle × UnitAddCircle, |UnitAddCircle.prodPartial₁ h p|) < lam - 1)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    1 < lam - (⨆ p : UnitAddCircle × UnitAddCircle, |UnitAddCircle.prodPartial₁ h p|) ∧
      ∀ x, lam - (⨆ p : UnitAddCircle × UnitAddCircle, |UnitAddCircle.prodPartial₁ h p|) ≤
        |UnitAddCircle.circleMapDeriv (meanFieldMap f h μ) x| := by
  set M_h := ⨆ p : UnitAddCircle × UnitAddCircle, |UnitAddCircle.prodPartial₁ h p|
  refine ⟨by linarith, fun x ↦ ?_⟩
  have hcont_p1 : Continuous (UnitAddCircle.prodPartial₁ h) :=
    (UnitAddCircle.contMDiff_prodPartial₁ (k := 0) (by simpa using hh)).continuous
  have hbdd : BddAbove (Set.range fun p : UnitAddCircle × UnitAddCircle ↦
      |UnitAddCircle.prodPartial₁ h p|) :=
    (isCompact_univ.image (continuous_abs.comp hcont_p1)).bddAbove.mono (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p, Set.mem_univ p, rfl⟩)
  have hint_abs : Integrable (fun y ↦ |UnitAddCircle.prodPartial₁ h (x, y)|) μ :=
    (continuous_abs.comp
      (hcont_p1.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_bound : |∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ| ≤ M_h := by
    calc
      |∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ|
          ≤ ∫ y, |UnitAddCircle.prodPartial₁ h (x, y)| ∂μ :=
            MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _y : UnitAddCircle, M_h ∂μ :=
            MeasureTheory.integral_mono hint_abs (integrable_const M_h) fun y ↦
              le_ciSup hbdd (x, y)
      _ = M_h := by simp [MeasureTheory.integral_const]
  rw [circleMapDeriv_meanFieldMap hf hh μ x]
  have htri : |UnitAddCircle.circleMapDeriv f x| -
      |∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ| ≤
      |UnitAddCircle.circleMapDeriv f x + ∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ| := by
    have := abs_sub_abs_le_abs_add (UnitAddCircle.circleMapDeriv f x)
      (∫ y, UnitAddCircle.prodPartial₁ h (x, y) ∂μ)
    linarith
  have hfx := hexp x
  linarith

/-- Corollary of `uniformExpansion_meanFieldMap` phrased in terms of `UnitAddCircle.prodCkNorm 1`.
-/
theorem uniformExpansion_meanFieldMap_of_prodCkNorm {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle × UnitAddCircle → ℝ} {lam : ℝ}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) (hh : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) 1 h)
    (hexp : ∀ x, lam ≤ |UnitAddCircle.circleMapDeriv f x|)
    (hsmall : UnitAddCircle.prodCkNorm 1 h < lam - 1)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    1 < lam - UnitAddCircle.prodCkNorm 1 h ∧
      ∀ x, lam - UnitAddCircle.prodCkNorm 1 h ≤
        |UnitAddCircle.circleMapDeriv (meanFieldMap f h μ) x| := by
  have hM_le : (⨆ p : UnitAddCircle × UnitAddCircle, |UnitAddCircle.prodPartial₁ h p|) ≤
      UnitAddCircle.prodCkNorm 1 h :=
    ciSup_le fun p ↦ UnitAddCircle.abs_prodPartial₁_le_prodCkNorm le_rfl hh p
  have hunif := uniformExpansion_meanFieldMap hf hh hexp (lt_of_le_of_lt hM_le hsmall) μ
  refine ⟨by linarith, fun x ↦ le_trans (by linarith) (hunif.2 x)⟩

/-! ### Symmetric Mean-Field Observables and Empirical Average Verification -/

/-- A sequence of observables `ψ N : UnitAddTorus (Fin N) → ℝ` is symmetric and `C^2` if every
`ψ N` is `C^2` on the `N`-torus and invariant under all coordinate permutations. -/
def IsMeanFieldObservableSymm (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) : Prop :=
  ∀ N : ℕ,
    ContMDiff (UnitAddTorus.torusModel N) 𝓘(ℝ) 2 (ψ N) ∧
    ∀ (σ : Equiv.Perm (Fin N)) (x : UnitAddTorus (Fin N)), ψ N (x ∘ σ) = ψ N x

/-- Definitional characterization of `Dynamics.IsMeanFieldObservableSymm`. -/
theorem isMeanFieldObservableSymm_def (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) :
    IsMeanFieldObservableSymm ψ ↔
      ∀ N : ℕ,
        ContMDiff (UnitAddTorus.torusModel N) 𝓘(ℝ) 2 (ψ N) ∧
        ∀ (σ : Equiv.Perm (Fin N)) (x : UnitAddTorus (Fin N)), ψ N (x ∘ σ) = ψ N x := by
  rfl

/-- Mean-field derivative scaling for a sequence of torus observables `ψ N`: first partial
derivatives and diagonal second partial derivatives are `O(N⁻¹)`, while off-diagonal mixed
second partial derivatives are `O(N⁻²)`. -/
def HasMeanFieldScaling (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) : Prop :=
  ∃ C > 0, ∀ (N : ℕ) (k l : Fin N) (x : UnitAddTorus (Fin N)),
    |UnitAddTorus.torusCoordDeriv k (ψ N) x| ≤ C / N ∧
    |UnitAddTorus.torusCoordDeriv k (UnitAddTorus.torusCoordDeriv k (ψ N)) x| ≤ C / N ∧
    (l ≠ k →
      |UnitAddTorus.torusCoordDeriv l (UnitAddTorus.torusCoordDeriv k (ψ N)) x| ≤
        C / (N : ℝ) ^ 2)

/-- Definitional characterization of `Dynamics.HasMeanFieldScaling`. -/
theorem hasMeanFieldScaling_def (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) :
    HasMeanFieldScaling ψ ↔
      ∃ C > 0, ∀ (N : ℕ) (k l : Fin N) (x : UnitAddTorus (Fin N)),
        |UnitAddTorus.torusCoordDeriv k (ψ N) x| ≤ C / N ∧
        |UnitAddTorus.torusCoordDeriv k (UnitAddTorus.torusCoordDeriv k (ψ N)) x| ≤ C / N ∧
        (l ≠ k →
          |UnitAddTorus.torusCoordDeriv l (UnitAddTorus.torusCoordDeriv k (ψ N)) x| ≤
            C / (N : ℝ) ^ 2) := by
  rfl

/-- The effective one-coordinate observable obtained by pinning coordinate `k` to `s` and
integrating all other coordinates against the product measure `μ^{⊗ N}`. -/
def effectiveOneCoordObservable (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ)
    (N : ℕ) (k : Fin N) (μ : Measure UnitAddCircle) (s : UnitAddCircle) : ℝ :=
  ∫ x : UnitAddTorus (Fin N), ψ N (Function.update x k s) ∂(Measure.pi fun _ : Fin N ↦ μ)

/-- Definitional unfolding lemma for `Dynamics.effectiveOneCoordObservable`. -/
theorem effectiveOneCoordObservable_def (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ)
    (N : ℕ) (k : Fin N) (μ : Measure UnitAddCircle) (s : UnitAddCircle) :
    effectiveOneCoordObservable ψ N k μ s =
      ∫ x : UnitAddTorus (Fin N), ψ N (Function.update x k s) ∂(Measure.pi fun _ : Fin N ↦ μ) := by
  rfl

/-- The canonical (zeroth-coordinate) effective one-coordinate observable, equal to `0` when
`N = 0`. -/
def effectiveOneCoordObservable₀ (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ)
    (N : ℕ) (μ : Measure UnitAddCircle) (s : UnitAddCircle) : ℝ :=
  if hN : 0 < N then effectiveOneCoordObservable ψ N ⟨0, hN⟩ μ s else 0

/-- Definitional unfolding lemma for `Dynamics.effectiveOneCoordObservable₀`. -/
theorem effectiveOneCoordObservable₀_def (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ)
    (N : ℕ) (μ : Measure UnitAddCircle) (s : UnitAddCircle) :
    effectiveOneCoordObservable₀ ψ N μ s =
      if hN : 0 < N then effectiveOneCoordObservable ψ N ⟨0, hN⟩ μ s else 0 := by
  rfl

/-- For `0 < N`, `effectiveOneCoordObservable₀` evaluates `effectiveOneCoordObservable` at
coordinate `0`. -/
@[simp]
theorem effectiveOneCoordObservable₀_of_pos (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ)
    {N : ℕ} (hN : 0 < N) (μ : Measure UnitAddCircle) (s : UnitAddCircle) :
    effectiveOneCoordObservable₀ ψ N μ s = effectiveOneCoordObservable ψ N ⟨0, hN⟩ μ s := by
  simp [effectiveOneCoordObservable₀_def, hN]

/-- For a permutation-invariant observable `ψ N` and a probability measure `μ`, the effective
one-coordinate observable is independent of the chosen coordinate `k : Fin N`. -/
theorem effectiveOneCoordObservable_eq_of_symm {ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ} {N : ℕ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin N)) (x : UnitAddTorus (Fin N)), ψ N (x ∘ σ) = ψ N x)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (k j : Fin N) (s : UnitAddCircle) :
    effectiveOneCoordObservable ψ N k μ s = effectiveOneCoordObservable ψ N j μ s := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap k j
  let e : UnitAddTorus (Fin N) ≃ᵐ UnitAddTorus (Fin N) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ UnitAddCircle) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin N ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ.symm
  have he_apply : ∀ x : UnitAddTorus (Fin N), e x = x ∘ σ := by
    intro x
    ext i
    change Equiv.piCongrLeft (fun _ : Fin N ↦ UnitAddCircle) σ.symm x i = x (σ i)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [effectiveOneCoordObservable_def, effectiveOneCoordObservable_def,
    ← hmp.integral_comp' (g := fun x ↦ ψ N (Function.update x j s))]
  congr 1
  ext x
  rw [he_apply]
  have hupd : Function.update (x ∘ σ) j s = (Function.update x k s) ∘ σ := by
    ext i
    simp only [Function.comp_apply, Function.update]
    by_cases hij : i = j
    · subst hij
      simp [σ]
    · have hne : σ i ≠ k := by
        intro hEq
        apply hij
        have := congrArg σ hEq
        simpa [σ] using this
      simp [hij, hne]
  rw [hupd, hsymm σ (Function.update x k s)]

/-- Under permutation symmetry, `effectiveOneCoordObservable` at any coordinate `k : Fin N`
equals `effectiveOneCoordObservable₀`. -/
theorem effectiveOneCoordObservable_eq_zero_of_symm {ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ}
    {N : ℕ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin N)) (x : UnitAddTorus (Fin N)), ψ N (x ∘ σ) = ψ N x)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (k : Fin N) (s : UnitAddCircle) :
    effectiveOneCoordObservable ψ N k μ s = effectiveOneCoordObservable₀ ψ N μ s := by
  have hN : 0 < N := Fin.pos k
  rw [effectiveOneCoordObservable₀_of_pos _ hN]
  exact effectiveOneCoordObservable_eq_of_symm hsymm μ k ⟨0, hN⟩ s

/-- Existence of a uniform limiting one-coordinate fluctuation `u : UnitAddCircle → ℝ` for
the rescaled centered effective one-coordinate observables as `N → ∞`. -/
def HasLimitingOneCoordFluctuation (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) : Prop :=
  ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
    ∃ u : UnitAddCircle → ℝ,
      TendstoUniformly
        (fun (N : ℕ) (s : UnitAddCircle) ↦
          (N : ℝ) * (effectiveOneCoordObservable₀ ψ N μ s -
            ∫ r, effectiveOneCoordObservable₀ ψ N μ r ∂μ))
        u atTop

/-- Definitional characterization of `Dynamics.HasLimitingOneCoordFluctuation`. -/
theorem hasLimitingOneCoordFluctuation_def (ψ : ∀ N : ℕ, UnitAddTorus (Fin N) → ℝ) :
    HasLimitingOneCoordFluctuation ψ ↔
      ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
        ∃ u : UnitAddCircle → ℝ,
          TendstoUniformly
            (fun (N : ℕ) (s : UnitAddCircle) ↦
              (N : ℝ) * (effectiveOneCoordObservable₀ ψ N μ s -
                ∫ r, effectiveOneCoordObservable₀ ψ N μ r ∂μ))
            u atTop := by
  rfl

/-- The empirical average observable `ψ^{(N)}(x) = N⁻¹ ∑_{k=1}^N φ(x_k)` associated to a
one-particle observable `φ : UnitAddCircle → ℝ`. -/
def empiricalObservable (φ : UnitAddCircle → ℝ) (N : ℕ) (x : UnitAddTorus (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x k)

/-- Definitional unfolding lemma for `Dynamics.empiricalObservable`. -/
theorem empiricalObservable_def (φ : UnitAddCircle → ℝ) (N : ℕ) :
    empiricalObservable φ N =
      fun x : UnitAddTorus (Fin N) ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x k) := by
  rfl

/-- Pointwise formula for `Dynamics.empiricalObservable`. -/
@[simp]
theorem empiricalObservable_apply (φ : UnitAddCircle → ℝ) (N : ℕ) (x : UnitAddTorus (Fin N)) :
    empiricalObservable φ N x = (N : ℝ)⁻¹ * ∑ k : Fin N, φ (x k) := by
  rfl

/-- The empirical average observable of a `C^2` circle function is `C^2` and permutation
invariant on every `N`-torus. -/
theorem isMeanFieldObservableSymm_empiricalObservable {φ : UnitAddCircle → ℝ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 φ) :
    IsMeanFieldObservableSymm (empiricalObservable φ) := by
  intro N
  refine ⟨?_, ?_⟩
  · have hsum : ContMDiff (UnitAddTorus.torusModel N) 𝓘(ℝ) 2
        (fun x : UnitAddTorus (Fin N) ↦ ∑ k : Fin N, φ (x k)) := by
      refine ContMDiff.sum fun k _ ↦ ?_
      exact hφ.comp (contMDiff_pi_iff.mp contMDiff_id k)
    have hconst : ContMDiff (UnitAddTorus.torusModel N) 𝓘(ℝ) 2
        (fun _ : UnitAddTorus (Fin N) ↦ (N : ℝ)⁻¹) := contMDiff_const
    convert hconst.smul hsum using 1
    ext x
    simp [empiricalObservable_apply]
  · intro σ x
    simp only [empiricalObservable_apply, Function.comp_apply]
    congr 1
    exact Equiv.sum_comp σ (fun i ↦ φ (x i))

private theorem torusCoordDeriv_single_coord {N : ℕ} (j k : Fin N) (c : ℝ)
    {g : UnitAddCircle → ℝ} (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 g) (x : UnitAddTorus (Fin N)) :
    UnitAddTorus.torusCoordDeriv k (fun y : UnitAddTorus (Fin N) ↦ c * g (y j)) x =
      if k = j then c * UnitAddCircle.circleDeriv g (x j) else 0 := by
  have hsurj : ∀ i : Fin N, ∃ t : ℝ, (t : UnitAddCircle) = x i := fun i ↦
    QuotientAddGroup.mk_surjective (x i)
  choose y hy using hsurj
  have hx : (fun i ↦ (y i : UnitAddCircle)) = x := funext hy
  rw [← hx, UnitAddTorus.torusCoordDeriv_comp_coe]
  let gLift : ℝ → ℝ := fun s ↦ g (s : UnitAddCircle)
  have hgLift : ContDiff ℝ 1 gLift := UnitAddCircle.contMDiff_iff_contDiff_comp_coe.mp hg
  have hdiff : HasDerivAt gLift (deriv gLift (y j)) (y j) :=
    (hgLift.differentiable one_ne_zero (y j)).hasDerivAt
  have h1 : HasFDerivAt (fun z : Fin N → ℝ ↦ gLift (z j))
      (deriv gLift (y j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) y := by
    exact hdiff.comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Fin N → ℝ ↦ c * gLift (z j))
      (c • (deriv gLift (y j) • ContinuousLinearMap.proj (R := ℝ) j)) y :=
    h1.const_mul c
  rw [hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, Pi.single_eq_same, mul_one]
    rw [← UnitAddCircle.circleDeriv_coe]
  · simp [hkj]

/-- First coordinate partial derivative of an empirical average observable. -/
theorem torusCoordDeriv_empiricalObservable {φ : UnitAddCircle → ℝ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ) (N : ℕ) (k : Fin N) (x : UnitAddTorus (Fin N)) :
    UnitAddTorus.torusCoordDeriv k (empiricalObservable φ N) x =
      (N : ℝ)⁻¹ * UnitAddCircle.circleDeriv φ (x k) := by
  have hsurj : ∀ i : Fin N, ∃ t : ℝ, (t : UnitAddCircle) = x i := fun i ↦
    QuotientAddGroup.mk_surjective (x i)
  choose y hy using hsurj
  have hx : (fun i ↦ (y i : UnitAddCircle)) = x := funext hy
  rw [← hx, UnitAddTorus.torusCoordDeriv_comp_coe]
  let gLift : ℝ → ℝ := fun s ↦ φ (s : UnitAddCircle)
  have hgLift : ContDiff ℝ 1 gLift := UnitAddCircle.contMDiff_iff_contDiff_comp_coe.mp hφ
  have hterm : ∀ i : Fin N, HasFDerivAt (fun z : Fin N → ℝ ↦ gLift (z i))
      (deriv gLift (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) y := by
    intro i
    have hd : HasDerivAt gLift (deriv gLift (y i)) (y i) :=
      (hgLift.differentiable one_ne_zero (y i)).hasDerivAt
    exact hd.comp_hasFDerivAt y (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt
  have hsum : HasFDerivAt (fun z : Fin N → ℝ ↦ ∑ i : Fin N, gLift (z i))
      (∑ i : Fin N,
        deriv gLift (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) y :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hmul : HasFDerivAt (fun z : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, gLift (z i))
      ((N : ℝ)⁻¹ • ∑ i : Fin N,
        deriv gLift (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) y :=
    hsum.const_mul (N : ℝ)⁻¹
  change fderiv ℝ (fun z : Fin N → ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, gLift (z i)) y (Pi.single k 1) =
    (N : ℝ)⁻¹ * UnitAddCircle.circleDeriv φ (y k : UnitAddCircle)
  rw [hmul.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [UnitAddCircle.circleDeriv_coe, gLift]
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Diagonal second coordinate partial derivative of an empirical average observable. -/
theorem torusCoordDeriv_torusCoordDeriv_empiricalObservable_self {φ : UnitAddCircle → ℝ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 φ) (N : ℕ) (k : Fin N) (x : UnitAddTorus (Fin N)) :
    UnitAddTorus.torusCoordDeriv k
        (UnitAddTorus.torusCoordDeriv k (empiricalObservable φ N)) x =
      (N : ℝ)⁻¹ * UnitAddCircle.iteratedCircleDeriv 2 φ (x k) := by
  have hφ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ := hφ.of_le (by norm_num)
  have hfun : UnitAddTorus.torusCoordDeriv k (empiricalObservable φ N) =
      fun y : UnitAddTorus (Fin N) ↦ (N : ℝ)⁻¹ * UnitAddCircle.circleDeriv φ (y k) := by
    ext y
    exact torusCoordDeriv_empiricalObservable hφ1 N k y
  rw [hfun]
  have hd1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (UnitAddCircle.circleDeriv φ) :=
    UnitAddCircle.contMDiff_circleDeriv (k := 1) (by simpa using hφ)
  simpa [UnitAddCircle.iteratedCircleDeriv_succ] using
    torusCoordDeriv_single_coord k k (N : ℝ)⁻¹ hd1 x

/-- Off-diagonal mixed second coordinate partial derivatives of an empirical average observable
vanish identically. -/
theorem torusCoordDeriv_torusCoordDeriv_empiricalObservable_ne {φ : UnitAddCircle → ℝ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 φ) (N : ℕ) {k l : Fin N} (hlk : l ≠ k)
    (x : UnitAddTorus (Fin N)) :
    UnitAddTorus.torusCoordDeriv l
        (UnitAddTorus.torusCoordDeriv k (empiricalObservable φ N)) x = 0 := by
  have hφ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ := hφ.of_le (by norm_num)
  have hfun : UnitAddTorus.torusCoordDeriv k (empiricalObservable φ N) =
      fun y : UnitAddTorus (Fin N) ↦ (N : ℝ)⁻¹ * UnitAddCircle.circleDeriv φ (y k) := by
    ext y
    exact torusCoordDeriv_empiricalObservable hφ1 N k y
  rw [hfun]
  have hd1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (UnitAddCircle.circleDeriv φ) :=
    UnitAddCircle.contMDiff_circleDeriv (k := 1) (by simpa using hφ)
  simpa [hlk] using torusCoordDeriv_single_coord k l (N : ℝ)⁻¹ hd1 x

/-- Every empirical average observable of a `C^2` circle function satisfies the mean-field
derivative scaling bounds. -/
theorem hasMeanFieldScaling_empiricalObservable {φ : UnitAddCircle → ℝ}
    (hφ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 φ) :
    HasMeanFieldScaling (empiricalObservable φ) := by
  let φCk : UnitAddCircle.CircleCk 2 := ⟨φ, hφ⟩
  refine ⟨‖φCk‖ + 1, by linarith [norm_nonneg φCk], fun N k l x ↦ ?_⟩
  have hφ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 φ := hφ.of_le (by norm_num)
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨?_, ?_, fun hlk ↦ ?_⟩
  · rw [torusCoordDeriv_empiricalObservable hφ1 N k x, abs_mul, abs_inv, abs_of_nonneg hN_nonneg,
      inv_mul_eq_div]
    have hle : |UnitAddCircle.circleDeriv φ (x k)| ≤ ‖φCk‖ := by
      simpa [φCk] using UnitAddCircle.CircleCk.abs_iteratedCircleDeriv_le_norm (k := 2) (j := 1)
        (by decide) φCk (x k)
    exact div_le_div_of_nonneg_right (by linarith) hN_nonneg
  · rw [torusCoordDeriv_torusCoordDeriv_empiricalObservable_self hφ N k x, abs_mul, abs_inv,
      abs_of_nonneg hN_nonneg, inv_mul_eq_div]
    have hle : |UnitAddCircle.iteratedCircleDeriv 2 φ (x k)| ≤ ‖φCk‖ := by
      simpa [φCk] using UnitAddCircle.CircleCk.abs_iteratedCircleDeriv_le_norm (k := 2) (j := 2)
        (by decide) φCk (x k)
    exact div_le_div_of_nonneg_right (by linarith) hN_nonneg
  · rw [torusCoordDeriv_torusCoordDeriv_empiricalObservable_ne hφ N hlk x, abs_zero]
    exact div_nonneg (by linarith [norm_nonneg φCk]) (sq_nonneg (N : ℝ))

/-- Explicit formula for the effective one-coordinate observable of an empirical average
observable. -/
theorem effectiveOneCoordObservable_empiricalObservable {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) (N : ℕ) (k : Fin N) (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] (s : UnitAddCircle) :
    effectiveOneCoordObservable (empiricalObservable φ) N k μ s =
      (N : ℝ)⁻¹ * (φ s + ((N : ℝ) - 1) * ∫ r, φ r ∂μ) := by
  let πμ : Measure (UnitAddTorus (Fin N)) := Measure.pi fun _ : Fin N ↦ μ
  rw [effectiveOneCoordObservable_def]
  change ∫ x : UnitAddTorus (Fin N),
      (N : ℝ)⁻¹ * ∑ j : Fin N, φ (Function.update x k s j) ∂πμ = _
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have hint : ∀ j : Fin N, Integrable (fun x : UnitAddTorus (Fin N) ↦
      φ (Function.update x k s j)) πμ := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self]
      exact integrable_const (φ s)
    · have hfun : (fun x : UnitAddTorus (Fin N) ↦ φ (Function.update x k s j)) =
          fun x ↦ φ (x j) := by
        ext x
        simp [Function.update_of_ne hjk]
      rw [hfun]
      exact (hφ.comp (continuous_apply j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · simp [MeasureTheory.integral_const, πμ]
  · have hterm : ∀ j ∈ Finset.univ.erase k,
        (∫ x : UnitAddTorus (Fin N), φ (Function.update x k s j) ∂πμ) = ∫ r, φ r ∂μ := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hfun : (fun x : UnitAddTorus (Fin N) ↦ φ (Function.update x k s j)) =
          fun x ↦ φ (x j) := by
        ext x
        simp [Function.update_of_ne hjk]
      rw [hfun]
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ μ) j
      rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable
        hφ.aestronglyMeasurable]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : 1 ≤ N := Nat.succ_le_of_lt (Fin.pos k)
    rw [Nat.cast_sub hN, Nat.cast_one]

/-- Exact centering identity for the rescaled effective one-coordinate observable of an
empirical average observable. -/
theorem effectiveOneCoordObservable_empiricalObservable_sub_mean {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) (N : ℕ) (k : Fin N) (μ : Measure UnitAddCircle)
    [IsProbabilityMeasure μ] (s : UnitAddCircle) :
    (N : ℝ) * (effectiveOneCoordObservable (empiricalObservable φ) N k μ s -
        ∫ r, effectiveOneCoordObservable (empiricalObservable φ) N k μ r ∂μ) =
      φ s - ∫ r, φ r ∂μ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have hfun : (fun r ↦ effectiveOneCoordObservable (empiricalObservable φ) N k μ r) =
      fun r ↦ (N : ℝ)⁻¹ * (φ r + ((N : ℝ) - 1) * ∫ y, φ y ∂μ) := by
    ext r
    exact effectiveOneCoordObservable_empiricalObservable hφ N k μ r
  have hint_φ : Integrable φ μ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ r, effectiveOneCoordObservable (empiricalObservable φ) N k μ r ∂μ) =
      ∫ r, φ r ∂μ := by
    rw [hfun, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint_φ (integrable_const _)]
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul]
    field_simp [hN_ne]
    ring
  rw [hmean, effectiveOneCoordObservable_empiricalObservable hφ N k μ s]
  field_simp [hN_ne]
  ring

/-- Every empirical average observable of a continuous circle function has a uniform limiting
one-coordinate fluctuation, equal to the centered observable `s ↦ φ s - ∫ r, φ r ∂μ`. -/
theorem hasLimitingOneCoordFluctuation_empiricalObservable {φ : UnitAddCircle → ℝ}
    (hφ : Continuous φ) :
    HasLimitingOneCoordFluctuation (empiricalObservable φ) := by
  intro μ _
  refine ⟨fun s ↦ φ s - ∫ r, φ r ∂μ, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN s
  have hN_pos : 0 < N := hN
  have hfun : (fun r ↦ effectiveOneCoordObservable₀ (empiricalObservable φ) N μ r) =
      fun r ↦ effectiveOneCoordObservable (empiricalObservable φ) N ⟨0, hN_pos⟩ μ r := by
    ext r
    exact effectiveOneCoordObservable₀_of_pos _ hN_pos μ r
  rw [Real.dist_eq, effectiveOneCoordObservable₀_of_pos _ hN_pos, hfun,
    effectiveOneCoordObservable_empiricalObservable_sub_mean hφ N ⟨0, hN_pos⟩ μ s, sub_self,
    abs_zero]
  exact hε

/-! ### Local Basin of Attraction on `UnitAddCircle.CircleCk 1` -/

/-- A self-map `ℱ` on `UnitAddCircle.CircleCk 1` has a local exponential basin of attraction at
`μStar` if all nearby smooth probability densities converge to `μStar` at a uniform exponential
rate under iteration of `ℱ`. -/
def HasLocalBasinOfAttraction
    (ℱ : UnitAddCircle.CircleCk 1 → UnitAddCircle.CircleCk 1)
    (μStar : UnitAddCircle.CircleCk 1) : Prop :=
  ∃ ε > 0, ∃ C > 0, ∃ γ > 0,
    ∀ μ ∈ UnitAddCircle.CircleCk.probDensities 1,
      ‖μ - μStar‖ ≤ ε →
      ∀ t : ℕ, ‖ℱ^[t] μ - μStar‖ ≤ C * Real.exp (-γ * t) * ‖μ - μStar‖

/-- Definitional characterization of `Dynamics.HasLocalBasinOfAttraction`. -/
theorem hasLocalBasinOfAttraction_def
    (ℱ : UnitAddCircle.CircleCk 1 → UnitAddCircle.CircleCk 1)
    (μStar : UnitAddCircle.CircleCk 1) :
    HasLocalBasinOfAttraction ℱ μStar ↔
      ∃ ε > 0, ∃ C > 0, ∃ γ > 0,
        ∀ μ ∈ UnitAddCircle.CircleCk.probDensities 1,
          ‖μ - μStar‖ ≤ ε →
          ∀ t : ℕ, ‖ℱ^[t] μ - μStar‖ ≤ C * Real.exp (-γ * t) * ‖μ - μStar‖ := by
  rfl

/-- Any operator having a local basin of attraction at a smooth probability density `μStar`
fixes `μStar`. -/
theorem HasLocalBasinOfAttraction.fixedPoint
    {ℱ : UnitAddCircle.CircleCk 1 → UnitAddCircle.CircleCk 1}
    {μStar : UnitAddCircle.CircleCk 1}
    (hB : HasLocalBasinOfAttraction ℱ μStar)
    (hμStar : μStar ∈ UnitAddCircle.CircleCk.probDensities 1) :
    ℱ μStar = μStar := by
  rcases hB with ⟨ε, hε, C, _, γ, _, hbound⟩
  have h1 := hbound μStar hμStar (by simpa using hε.le) 1
  simp only [Function.iterate_one, sub_self, norm_zero, mul_zero] at h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h1)

/-- If `ℱ` has a local basin of attraction at `μStar`, then there is `ε > 0` such that every
smooth probability density within distance `ε` of `μStar` converges to `μStar` under iteration.
-/
theorem HasLocalBasinOfAttraction.tendsto_iterate
    {ℱ : UnitAddCircle.CircleCk 1 → UnitAddCircle.CircleCk 1}
    {μStar : UnitAddCircle.CircleCk 1}
    (hB : HasLocalBasinOfAttraction ℱ μStar) :
    ∃ ε > 0, ∀ μ ∈ UnitAddCircle.CircleCk.probDensities 1,
      ‖μ - μStar‖ ≤ ε → Tendsto (fun t : ℕ ↦ ℱ^[t] μ) atTop (𝓝 μStar) := by
  rcases hB with ⟨ε, hε, C, _, γ, hγ, hbound⟩
  refine ⟨ε, hε, fun μ hμ hdist ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : Tendsto (fun t : ℕ ↦ C * Real.exp (-γ * (t : ℝ)) * ‖μ - μStar‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ -γ * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun t : ℕ ↦ Real.exp (-γ * (t : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul C).mul_const ‖μ - μStar‖
  exact squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ hbound μ hμ hdist t) hexp

/-- Every contracting affine relaxation `μ ↦ (1 - α) • μStar + α • μ` with `0 ≤ α < 1` has
a local exponential basin of attraction at `μStar`. -/
theorem hasLocalBasinOfAttraction_affineContraction (μStar : UnitAddCircle.CircleCk 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    HasLocalBasinOfAttraction (fun μ ↦ (1 - α) • μStar + α • μ) μStar := by
  let ℱ : UnitAddCircle.CircleCk 1 → UnitAddCircle.CircleCk 1 :=
    fun μ ↦ (1 - α) • μStar + α • μ
  have hiter : ∀ (t : ℕ) (μ : UnitAddCircle.CircleCk 1),
      ℱ^[t] μ - μStar = (α ^ t) • (μ - μStar) := by
    intro t
    induction t with
    | zero => intro μ; simp
    | succ t ih =>
      intro μ
      rw [Function.iterate_succ_apply']
      have hstep : ℱ (ℱ^[t] μ) - μStar = α • (ℱ^[t] μ - μStar) := by
        simp only [ℱ, sub_smul, one_smul, smul_sub]
        abel
      rw [hstep, ih μ, smul_smul, pow_succ']
  let β : ℝ := (α + 1) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < 1 := by dsimp [β]; linarith
  have hα_le_β : α ≤ β := by dsimp [β]; linarith
  let γ : ℝ := -Real.log β
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hβ_pos hβ_lt)
  refine ⟨1, zero_lt_one, 1, zero_lt_one, γ, hγ_pos, fun μ _ _ t ↦ ?_⟩
  rw [hiter t μ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0 t), one_mul]
  have hpow : α ^ t ≤ Real.exp (-γ * (t : ℝ)) := by
    have hexp_eq : Real.exp (-γ * (t : ℝ)) = β ^ t := by
      have : -γ * (t : ℝ) = (t : ℝ) * Real.log β := by dsimp [γ]; ring
      rw [this, Real.exp_nat_mul, Real.exp_log hβ_pos]
    rw [hexp_eq]
    exact pow_le_pow_left₀ hα0 hα_le_β t
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

/-- Non-vacuity witness: the constant operator sending every density to the uniform density
`UnitAddCircle.CircleCk.one 1` has a local exponential basin of attraction at
`UnitAddCircle.CircleCk.one 1`. -/
theorem hasLocalBasinOfAttraction_const_one :
    HasLocalBasinOfAttraction (fun _ ↦ UnitAddCircle.CircleCk.one 1)
      (UnitAddCircle.CircleCk.one 1) := by
  have h := hasLocalBasinOfAttraction_affineContraction (UnitAddCircle.CircleCk.one 1)
    (le_refl (0 : ℝ)) zero_lt_one
  simpa using h

end Dynamics

end

end
