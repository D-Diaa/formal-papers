/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.RepresentationTheory.Reductive.CasselmanWallach.AnalyticMatrixCoeff

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# Fréchet Lie Derivatives, Rapid-Decay Fréchet Spaces, and Banach Obstructions

This module develops smooth-vector Lie algebra actions, automatic Fréchet continuity, and ODE
integration on general (non-Banach) locally convex Fréchet spaces, together with polynomial-weight
rapid-decay Fréchet spaces `RapidDecayFrechet`, explicit non-normability theorems, and the
Banach-vs-Fréchet obstruction for unbounded $K$-types on `Circle` ($S^1$), proved unconditionally
under standard Lean axioms:

1. **Fréchet directional Lie derivative**: `HasFrechetLieDeriv` and `frechetLieDeriv` defined via
   difference-quotient limits in arbitrary Hausdorff locally convex spaces, existence and uniqueness
   on every Lie smooth vector in complete polynormable spaces
   (`exists_hasFrechetLieDeriv_of_isLieSmoothVector`), agreement with `smoothLieDeriv` on Banach
   spaces (`frechetLieDeriv_eq_smoothLieDeriv`), and `ℂ`-linearity (`frechetLieDerivLinearMap`).
2. **Automatic Fréchet continuity and ODE integration**: closed-graph proof via local Banach
   completions and compact-interval equicontinuity (`isClosed_graph_frechetLieDeriv`), automatic
   Fréchet continuity via De Wilde's closed graph theorem (`continuous_frechetLieDeriv`,
   `frechetLieDerivCLM`) yielding explicit seminorm bounds `p_m (dπ(X) v) ≤ C * p_k v`
   (`exists_seminorm_bound_frechetLieDeriv`), Fréchet ODE integration along one-parameter subgroups
   (`intertwines_lieExp_of_intertwines_frechetLieDeriv`), and Fréchet Lie-to-group lifting
   (`contGKIntertwiner_lift_frechet`).
3. **Rapid-decay Fréchet spaces and non-normability**: `polyWeightMatrix`, `RapidDecayFrechet`,
   `rapidDecaySeminorm`, density of finitely supported vectors
   (`dense_rapidDecayFiniteSupportSubmodule`), and explicit non-normability theorems for both
   `RapidDecayFrechet` with unbounded weights (`not_normable_rapidDecayFrechet`) and infinite
   products `J → ℂ` (`not_normable_pi_infinite`).
4. **Banach-vs-Fréchet obstruction**: every jointly continuous smooth Banach representation of
   `Circle` has uniformly bounded winding weights (`banach_smooth_circle_bounded_weights`), so no
   Banach space carries a smooth representation realizing all winding characters $n \in \mathbb{Z}$
   (`no_banach_smooth_circle_all_winding_types`).

## References

* W. Casselman, *Canonical extensions of Harish-Chandra modules to representations of $G$*,
  Canad. J. Math. 41 (1989), 385–438, MR1013462, Zbl 0684.22007.
* N. R. Wallach, *Real Reductive Groups II*, Pure and Applied Mathematics 132-II, Academic Press,
  Boston, 1992, Chapter 11, ISBN 0-12-732961-7, MR1170566, Zbl 0785.22001.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, New York,
  1967, MR225131.
-/

public section

open Filter Manifold MeasureTheory Set TopologicalGroup Topology
open scoped BigOperators ContDiff NNReal Uniformity
open _root_.ContRepresentation
open scoped _root_.ContRepresentation PaperLib.ContRepresentation

namespace PaperLib.RepresentationTheory.Reductive.CasselmanWallach

/-! ### 1. Fréchet Directional Lie Derivative on Locally Convex Spaces -/

section FrechetLieDeriv

/-- `w : V` is the **Fréchet directional Lie derivative** of `v : V` along `X` for a continuous
complex representation `π : ContRepresentation ℂ G V` if the difference quotients
`t⁻¹ • (π (lieExp (t • X)) v - v)` converge to `w` as `t → 0` (`t ≠ 0`) in the topology of `V`. -/
@[expose] def HasFrechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    (π : ContRepresentation ℂ G V) (v w : V) : Prop :=
  let _ := cs
  Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) v - v)) (𝓝[≠] (0 : ℝ)) (𝓝 w)

/-- Uniqueness of the Fréchet directional Lie derivative in any Hausdorff space `V`. -/
theorem hasFrechetLieDeriv_unique {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [Module ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    {X : let _ := cs; LeftInvariantDerivation (𝓡 d) G}
    {π : ContRepresentation ℂ G V} {v w₁ w₂ : V}
    (h₁ : HasFrechetLieDeriv cs X π v w₁) (h₂ : HasFrechetLieDeriv cs X π v w₂) :
    w₁ = w₂ :=
  tendsto_nhds_unique h₁ h₂

/-- The **Fréchet directional Lie derivative** `frechetLieDeriv cs X π v` defined as the limit of
the difference quotients along `𝓝[≠] 0`. -/
@[expose] noncomputable def frechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    (π : ContRepresentation ℂ G V) (v : V) : V :=
  let _ := cs
  limUnder (𝓝[≠] (0 : ℝ)) (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) v - v))

/-- Whenever `HasFrechetLieDeriv cs X π v w` holds in a Hausdorff space, `frechetLieDeriv` equals
`w`. -/
theorem frechetLieDeriv_eq_of_hasFrechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [Module ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    {X : let _ := cs; LeftInvariantDerivation (𝓡 d) G}
    {π : ContRepresentation ℂ G V} {v w : V}
    (h : HasFrechetLieDeriv cs X π v w) :
    frechetLieDeriv cs X π v = w :=
  h.limUnder_eq

private lemma contDiff_localCompletion_orbit_lieExp {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    {q : Seminorm ℂ V} (hq : Continuous q) (g : G) :
    let _ := cs
    ContDiff ℝ ∞ (fun t : ℝ ↦
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (g * lieExp (t • X)) v))) := by
  let _ := cs
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ ↦ g * lieExp (t • X)) :=
    contMDiff_const.mul ((contMDiff_lieExp (I := 𝓡 d) (G := G)).comp
      (contMDiff_id.smul contMDiff_const))
  exact contMDiff_iff_contDiff.mp ((hv.contMDiff hq).comp hcurve)

/-- Pushing `HasFrechetLieDeriv` into the local Banach completion `RestrictScalars ℝ ℂ
q.LocalCompletion` of any continuous seminorm `q` gives `HasDerivAt` at `0`. -/
theorem HasFrechetLieDeriv.hasDerivAt_localCompletion {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    {X : let _ := cs; LeftInvariantDerivation (𝓡 d) G}
    {π : ContRepresentation ℂ G V} {v w : V}
    (h : HasFrechetLieDeriv cs X π v w) {q : Seminorm ℂ V} (hq : Continuous q) :
    let _ := cs
    HasDerivAt
      (fun t : ℝ ↦ (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (t • X)) v)))
      ((RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion w)) 0 := by
  let _ := cs
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Continuous (fun x : V ↦
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion x)) :=
    Seminorm.continuous_toLocalCompletion hq
  have ht := (hcont.tendsto w).comp h
  refine ht.congr fun t ↦ ?_
  simp only [Function.comp_def, zero_add, zero_smul, lieExp_zero, map_one, one_apply_eq_self,
    map_smul, map_sub]
  rfl

/-- **Existence of Fréchet Directional Lie Derivative**: on any complete polynormable complex
space (in particular, any Fréchet space), every Lie smooth vector admits a Fréchet directional Lie
derivative along every `X ∈ 𝔤`. -/
theorem exists_hasFrechetLieDeriv_of_isLieSmoothVector {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    ∃ w : V, HasFrechetLieDeriv cs X π v w := by
  let _ := cs
  let D : ℝ → V := fun t ↦ ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) v - v)
  have hne : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
  have hcauchy : Cauchy (Filter.map D (𝓝[≠] (0 : ℝ))) := by
    rw [cauchy_map_iff]
    refine ⟨hne, ?_⟩
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨q, hq_cont, hq_ball⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ V).mem_iff.mp hW
    have hcd := contDiff_localCompletion_orbit_lieExp X hv hq_cont 1
    simp only [one_mul] at hcd
    let φ : ℝ → RestrictScalars ℝ ℂ q.LocalCompletion := fun t ↦
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (t • X)) v))
    have hd : HasDerivAt φ (deriv φ 0) 0 := (hcd.differentiable (by simp) 0).hasDerivAt
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ t - φ 0)) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv φ 0)) := by
      simpa only [zero_add] using hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (φ t - φ 0) - deriv φ 0‖ < 1 / 2 := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hsl) (1 / 2) (by norm_num)
    filter_upwards [Filter.prod_mem_prod hnear hnear] with p hp
    refine hWU ?_
    refine hq_ball ?_
    rw [Seminorm.mem_ball_zero]
    have hnorm : q (D p.2 - D p.1) =
        ‖p.2⁻¹ • (φ p.2 - φ 0) - p.1⁻¹ • (φ p.1 - φ 0)‖ := by
      rw [← q.norm_toLocalCompletion (D p.2 - D p.1)]
      change ‖(RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
          (q.toLocalCompletion (D p.2 - D p.1))‖ = _
      congr 1
      simp only [D, φ, map_sub, map_smul, zero_smul, lieExp_zero, map_one, one_apply_eq_self]
      rfl
    rw [hnorm]
    calc ‖p.2⁻¹ • (φ p.2 - φ 0) - p.1⁻¹ • (φ p.1 - φ 0)‖
        = ‖(p.2⁻¹ • (φ p.2 - φ 0) - deriv φ 0) - (p.1⁻¹ • (φ p.1 - φ 0) - deriv φ 0)‖ := by
          congr 1; abel
      _ ≤ ‖p.2⁻¹ • (φ p.2 - φ 0) - deriv φ 0‖ + ‖p.1⁻¹ • (φ p.1 - φ 0) - deriv φ 0‖ :=
          norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hp.2 hp.1
      _ = 1 := by norm_num
  exact CompleteSpace.complete hcauchy

/-- On a complete Hausdorff polynormable space, `frechetLieDeriv cs X π v` satisfies
`HasFrechetLieDeriv` for every Lie smooth vector `v`. -/
theorem hasFrechetLieDeriv_frechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    HasFrechetLieDeriv cs X π v (frechetLieDeriv cs X π v) := by
  obtain ⟨w, hw⟩ := exists_hasFrechetLieDeriv_of_isLieSmoothVector X hv
  rwa [frechetLieDeriv_eq_of_hasFrechetLieDeriv hw]

/-- On a complex Banach space, `frechetLieDeriv` coincides with `smoothLieDeriv` on every Lie
smooth vector. -/
theorem frechetLieDeriv_eq_smoothLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} {v : V}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    frechetLieDeriv cs X π v = smoothLieDeriv (cs := cs) X π v := by
  let _ := cs
  have hcd : ContDiff ℝ ∞ (fun t : ℝ ↦ π (lieExp (t • X)) v) := by
    simpa only [one_mul] using contDiff_orbit_lieExp X hv 1
  have hd : HasDerivAt (fun t : ℝ ↦ π (lieExp (t • X)) v) (smoothLieDeriv X π v) 0 :=
    (hcd.differentiable (by simp) 0).hasDerivAt
  have hsl : HasFrechetLieDeriv cs X π v (smoothLieDeriv X π v) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd
    refine h1.congr fun t ↦ ?_
    simp only [zero_add, zero_smul, lieExp_zero, map_one, one_apply_eq_self]
    exact (Complex.coe_smul t⁻¹ _).symm
  exact frechetLieDeriv_eq_of_hasFrechetLieDeriv hsl

/-- Any continuous `G`-intertwiner between smooth representations intertwines `frechetLieDeriv`. -/
theorem map_frechetLieDeriv_of_contIntertwining {d : ℕ} {G V₁ V₂ : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V₁] [UniformSpace V₁] [IsUniformAddGroup V₁] [Module ℂ V₁]
    [PolynormableSpace ℂ V₁] [T2Space V₁] [CompleteSpace V₁]
    [AddCommGroup V₂] [TopologicalSpace V₂] [IsTopologicalAddGroup V₂] [T2Space V₂] [Module ℂ V₂]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (f : π₁ →ⁱL π₂) {v : V₁}
    (hv : let _ := cs; PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v) :
    f (frechetLieDeriv cs X π₁ v) = frechetLieDeriv cs X π₂ (f v) := by
  let _ := cs
  have h1 := hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X hv
  have h2 : HasFrechetLieDeriv cs X π₂ (f v) (f (frechetLieDeriv cs X π₁ v)) := by
    have ht := (f.toContinuousLinearMap.continuous.tendsto _).comp h1
    refine ht.congr fun t ↦ ?_
    change f (((t⁻¹ : ℝ) : ℂ) • (π₁ (lieExp (t • X)) v - v)) =
      ((t⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (t • X)) (f v) - f v)
    rw [map_smul, map_sub, f.isIntertwining]
  exact (frechetLieDeriv_eq_of_hasFrechetLieDeriv h2).symm

/-- The Fréchet derived Lie operator `dπ(X)` bundled as a `ℂ`-linear map on a complete Hausdorff
polynormable space whose vectors are all Lie smooth. -/
@[expose] noncomputable def frechetLieDerivLinearMap {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V}
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    V →ₗ[ℂ] V where
  toFun := frechetLieDeriv cs X π
  map_add' u w := by
    let _ := cs
    have hu := hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm u)
    have hw := hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm w)
    have hadd : HasFrechetLieDeriv cs X π (u + w)
        (frechetLieDeriv cs X π u + frechetLieDeriv cs X π w) := by
      refine (hu.add hw).congr fun t ↦ ?_
      change ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) u - u) +
          ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) w - w) =
        ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) (u + w) - (u + w))
      rw [map_add, ← smul_add]
      congr 1
      abel
    exact frechetLieDeriv_eq_of_hasFrechetLieDeriv hadd
  map_smul' c u := by
    let _ := cs
    have hu := hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm u)
    have hcs : ContinuousSMul ℂ V := (PolynormableSpace.withSeminorms ℂ V).continuousSMul
    have hsmul : HasFrechetLieDeriv cs X π (c • u) (c • frechetLieDeriv cs X π u) := by
      refine (tendsto_const_nhds.smul hu).congr fun t ↦ ?_
      change c • (((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) u - u)) =
        ((t⁻¹ : ℝ) : ℂ) • (π (lieExp (t • X)) (c • u) - c • u)
      rw [map_smul, ← smul_sub, smul_comm]
    exact frechetLieDeriv_eq_of_hasFrechetLieDeriv hsmul

@[simp]
theorem frechetLieDerivLinearMap_apply {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G) [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V}
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    (v : V) :
    frechetLieDerivLinearMap cs X hsm v = frechetLieDeriv cs X π v :=
  rfl

end FrechetLieDeriv

/-! ### 2. Automatic Fréchet Continuity and Fréchet ODE Integration -/

section FrechetClosedGraphAndODE

open scoped ComplexOrder

private lemma exists_seminorm_bound_Icc_lieExp {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    {q : Seminorm ℂ V} (hq : Continuous q) :
    let _ := cs
    ∃ (r : Seminorm ℂ V) (C : ℝ), Continuous r ∧ 0 < C ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, q (π (lieExp (t • X)) v) ≤ C * r v := by
  let _ := cs
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let F : ℝ × V → ℝ := fun p ↦ q (π (lieExp (p.1 • X)) p.2)
  have hF_cont : Continuous F :=
    hq.comp ((ContRepresentation.isJointlyContinuous_iff.mp hπ).comp
      (((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
        (continuous_fst.smul continuous_const)).prodMk continuous_snd))
  have hopen : IsOpen (F ⁻¹' Set.Iio (1 : ℝ)) := isOpen_Iio.preimage hF_cont
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : V)} : Set V) ⊆ F ⁻¹' Set.Iio (1 : ℝ) := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    simp [F]
  obtain ⟨U, W, _, hW_open, hIcc_U, h0_W, hUW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  obtain ⟨r, hr_cont, hr_ball⟩ :=
    (PolynormableSpace.hasBasis_zero_ball ℂ V).mem_iff.mp
      (hW_open.mem_nhds (h0_W (Set.mem_singleton (0 : V))))
  refine ⟨r, 2, hr_cont, two_pos, fun t ht v ↦ ?_⟩
  by_cases hrv : r v = 0
  · have hq0 : q (π (lieExp (t • X)) v) = 0 := by
      by_contra hne
      have hpos : 0 < q (π (lieExp (t • X)) v) :=
        lt_of_le_of_ne (apply_nonneg q _) (Ne.symm hne)
      let c : ℂ := ((1 / q (π (lieExp (t • X)) v) : ℝ) : ℂ)
      have hcv : c • v ∈ W := hr_ball <| by
        rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hrv, mul_zero]; exact zero_lt_one
      have hlt : F (t, c • v) < 1 := hUW ⟨hIcc_U ht, hcv⟩
      simp only [F, map_smul, map_smul_eq_mul, c, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel hpos.ne'] at hlt
      exact lt_irrefl 1 hlt
    rw [hq0, hrv, mul_zero]
  · have hrv_pos : 0 < r v := lt_of_le_of_ne (apply_nonneg r v) (Ne.symm hrv)
    let c : ℂ := (((1 / (2 * r v)) : ℝ) : ℂ)
    have hcv : c • v ∈ W := hr_ball <| by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have heq : 1 / (2 * r v) * r v = 1 / 2 := by field_simp [hrv_pos.ne']
      rw [heq]; norm_num
    have hlt : F (t, c • v) < 1 := hUW ⟨hIcc_U ht, hcv⟩
    simp only [F, map_smul, map_smul_eq_mul, c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * r v))] at hlt
    have hdiv : q (π (lieExp (t • X)) v) / (2 * r v) < 1 := by
      have heq : q (π (lieExp (t • X)) v) / (2 * r v) =
          (2 * r v)⁻¹ * q (π (lieExp (t • X)) v) := by
        rw [div_eq_inv_mul]
      rw [heq]
      simpa only [one_div] using hlt
    exact ((div_lt_one (by positivity : (0 : ℝ) < 2 * r v)).mp hdiv).le

private lemma eq_of_forall_continuous_seminorm_sub_eq_zero {V : Type*}
    [AddCommGroup V] [TopologicalSpace V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] {a b : V}
    (h : ∀ q : Seminorm ℂ V, Continuous q → q (a - b) = 0) : a = b := by
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hmem : ({a - b}ᶜ : Set V) ∈ 𝓝 (0 : V) :=
    (isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.mpr hsub.symm))
  obtain ⟨q, hq_cont, hq_ball⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ V).mem_iff.mp hmem
  have hin : a - b ∈ q.ball 0 1 := by
    rw [Seminorm.mem_ball_zero, h q hq_cont]
    exact zero_lt_one
  exact hq_ball hin rfl

private lemma hasDerivAt_localCompletion_orbit_t {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V}
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    {q : Seminorm ℂ V} (hq : Continuous q) (v : V) (t : ℝ) :
    let _ := cs
    HasDerivAt
      (fun s : ℝ ↦ (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (s • X)) v)))
      ((RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (t • X)) (frechetLieDeriv cs X π v)))) t := by
  let _ := cs
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : Continuous (fun x : V ↦
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (t • X)) x))) :=
    (Seminorm.continuous_toLocalCompletion hq).comp (π (lieExp (t • X))).continuous
  have ht := (hcont.tendsto (frechetLieDeriv cs X π v)).comp
    (hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm v))
  refine ht.congr fun h ↦ ?_
  change (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
      (q.toLocalCompletion (π (lieExp (t • X))
        (((h⁻¹ : ℝ) : ℂ) • (π (lieExp (h • X)) v - v)))) =
    h⁻¹ • ((RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp ((t + h) • X)) v)) -
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
        (q.toLocalCompletion (π (lieExp (t • X)) v)))
  rw [map_smul, map_sub, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    ← map_mul, ← lieExp_add_smul, map_smul, map_sub]
  rfl

/-- **Closed Graph Property of the Fréchet Derived Lie Action**: on any jointly continuous smooth
representation of a real Lie group on a complete Hausdorff polynormable complex space, the graph of
`frechetLieDerivLinearMap cs X hsm` is closed in `V × V`. -/
theorem isClosed_graph_frechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [PolynormableSpace ℂ V] [T2Space V] [CompleteSpace V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    IsClosed ((frechetLieDerivLinearMap cs X hsm).graph : Set (V × V)) := by
  let _ := cs
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, y⟩ hxy
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff]
  change y = frechetLieDeriv cs X π x
  symm
  apply eq_of_forall_continuous_seminorm_sub_eq_zero
  intro q hq
  have _ : CompleteSpace (RestrictScalars ℝ ℂ q.LocalCompletion) :=
    inferInstanceAs (CompleteSpace q.LocalCompletion)
  let ιq : V → RestrictScalars ℝ ℂ q.LocalCompletion := fun v ↦
    (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion v)
  have hιq_cont : Continuous ιq := Seminorm.continuous_toLocalCompletion hq
  have hcd_q : ∀ w : V, ContDiff ℝ ∞ (fun t : ℝ ↦ ιq (π (lieExp (t • X)) w)) := fun w ↦ by
    simpa only [one_mul] using contDiff_localCompletion_orbit_lieExp X (hsm w) hq 1
  obtain ⟨r, C, hr_cont, hC_pos, hbd⟩ := exists_seminorm_bound_Icc_lieExp X hπ hq
  have hftc : ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ιq (π (lieExp (h • X)) x) - ιq x = ∫ t in (0 : ℝ)..h, ιq (π (lieExp (t • X)) y) := by
    intro h hh
    have hftc_v : ∀ v : V,
        ιq (π (lieExp (h • X)) v) - ιq v =
          ∫ t in (0 : ℝ)..h, ιq (π (lieExp (t • X)) (frechetLieDeriv cs X π v)) := fun v ↦ by
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun s : ℝ ↦ ιq (π (lieExp (s • X)) v))
            (ιq (π (lieExp (t • X)) (frechetLieDeriv cs X π v))) t := fun t _ ↦
        hasDerivAt_localCompletion_orbit_t X hsm hq v t
      have hint : IntervalIntegrable
          (fun t : ℝ ↦ ιq (π (lieExp (t • X)) (frechetLieDeriv cs X π v))) volume 0 h :=
        (hcd_q _).continuous.intervalIntegrable 0 h
      simpa [zero_smul, lieExp_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint).symm
    have hcont_lhs : Continuous (fun p : V × V ↦ ιq (π (lieExp (h • X)) p.1) - ιq p.1) :=
      (hιq_cont.comp ((π (lieExp (h • X))).continuous.comp continuous_fst)).sub
        (hιq_cont.comp continuous_fst)
    have hcont_rhs : Continuous (fun p : V × V ↦
        ∫ t in (0 : ℝ)..h, ιq (π (lieExp (t • X)) p.2)) := by
      rw [continuous_iff_continuousAt]
      intro p₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hnb : {p : V × V | r (p.2 - p₀.2) < ε / (C * h)} ∈ 𝓝 p₀ := by
        have hopen : IsOpen ((fun p : V × V ↦ r (p.2 - p₀.2)) ⁻¹' Set.Iio (ε / (C * h))) :=
          isOpen_Iio.preimage (hr_cont.comp (continuous_snd.sub continuous_const))
        refine hopen.mem_nhds ?_
        change r (p₀.2 - p₀.2) < ε / (C * h)
        rw [sub_self, map_zero]
        exact div_pos hε (mul_pos hC_pos hh.1)
      filter_upwards [hnb] with p hp
      rw [dist_eq_norm,
        ← intervalIntegral.integral_sub ((hcd_q p.2).continuous.intervalIntegrable 0 h)
          ((hcd_q p₀.2).continuous.intervalIntegrable 0 h)]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) h,
          ‖ιq (π (lieExp (t • X)) p.2) - ιq (π (lieExp (t • X)) p₀.2)‖ ≤
            C * r (p.2 - p₀.2) := fun t ht ↦ by
        rw [Set.uIoc_of_le hh.1.le] at ht
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans hh.2⟩
        have heq : ιq (π (lieExp (t • X)) p.2) - ιq (π (lieExp (t • X)) p₀.2) =
            ιq (π (lieExp (t • X)) (p.2 - p₀.2)) := by
          simp only [ιq, map_sub]
        rw [heq]
        change ‖q.toLocalCompletion (π (lieExp (t • X)) (p.2 - p₀.2))‖ ≤ C * r (p.2 - p₀.2)
        rw [q.norm_toLocalCompletion]
        exact hbd t htI (p.2 - p₀.2)
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [sub_zero, abs_of_pos hh.1] at hint_le
      calc ‖∫ t in (0 : ℝ)..h, (ιq (π (lieExp (t • X)) p.2) - ιq (π (lieExp (t • X)) p₀.2))‖
          ≤ C * r (p.2 - p₀.2) * h := hint_le
        _ = C * h * r (p.2 - p₀.2) := by ring
        _ < C * h * (ε / (C * h)) := mul_lt_mul_of_pos_left hp (mul_pos hC_pos hh.1)
        _ = ε := mul_div_cancel₀ ε (mul_pos hC_pos hh.1).ne'
    have hcl : IsClosed {p : V × V | ιq (π (lieExp (h • X)) p.1) - ιq p.1 =
        ∫ t in (0 : ℝ)..h, ιq (π (lieExp (t • X)) p.2)} :=
      isClosed_eq hcont_lhs hcont_rhs
    have hsub : ((frechetLieDerivLinearMap cs X hsm).graph : Set (V × V)) ⊆
        {p : V × V | ιq (π (lieExp (h • X)) p.1) - ιq p.1 =
          ∫ t in (0 : ℝ)..h, ιq (π (lieExp (t • X)) p.2)} := by
      rintro ⟨v, w⟩ hvw
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hvw
      change w = frechetLieDeriv cs X π v at hvw
      rw [hvw]
      exact hftc_v v
    exact (hcl.closure_subset_iff.mpr hsub) hxy
  have hslope_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (ιq (π (lieExp (h • X)) x) - ιq x))
      (𝓝[>] (0 : ℝ)) (𝓝 (ιq y)) := by
    have hder := intervalIntegral.integral_hasDerivAt_right
      ((hcd_q y).continuous.intervalIntegrable 0 0)
      (hcd_q y).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hcd_q y).continuous.continuousAt
    have hts := (hasDerivAt_iff_tendsto_slope_zero.mp hder).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
    simp only [zero_add, intervalIntegral.integral_same, sub_zero, zero_smul, lieExp_zero,
      map_one, one_apply_eq_self] at hts
    refine hts.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh
    rw [hftc h hh]
  have hslope_x : Tendsto (fun h : ℝ ↦ h⁻¹ • (ιq (π (lieExp (h • X)) x) - ιq x))
      (𝓝[>] (0 : ℝ)) (𝓝 (ιq (frechetLieDeriv cs X π x))) := by
    have hd := (hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm x)).hasDerivAt_localCompletion
      hq
    have hts := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
    simpa only [zero_add, zero_smul, lieExp_zero, map_one, one_apply_eq_self] using hts
  have heq : ιq (frechetLieDeriv cs X π x) = ιq y := tendsto_nhds_unique hslope_x hslope_y
  change q (frechetLieDeriv cs X π x - y) = 0
  rw [← q.norm_toLocalCompletion, map_sub, norm_eq_zero, sub_eq_zero]
  exact (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm.injective heq

/-- **Automatic Fréchet Continuity of the Derived Lie Action**: on any smooth jointly continuous
representation `π` of a real Lie group `G` on a complex **Fréchet space** `V` (NOT required to be
Banach!), every derived Lie algebra operator `dπ(X)` is automatically Fréchet-continuous by
De Wilde's closed graph theorem. -/
theorem continuous_frechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [hFr : IsFrechetSpace ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    Continuous (frechetLieDeriv cs X π) := by
  have _ : T2Space V := hFr.t2Space
  have _ : CompleteSpace V := hFr.completeSpace
  have _ : FirstCountableTopology V := hFr.firstCountableTopology
  have _ : BaireSpace V := hFr.baireSpace
  have _ : ContinuousSMul ℂ V := (PolynormableSpace.withSeminorms ℂ V).continuousSMul
  have _ : LocallyConvexSpace ℝ V := hFr.locallyConvexSpace
  have _ : WebbedSpace ℂ V := WebbedSpace.of_complete_firstCountable_polynormable
  exact (frechetLieDerivLinearMap cs X hsm).continuous_of_isClosed_graph_webbed
    (isClosed_graph_frechetLieDeriv X hπ hsm)

/-- The Fréchet derived Lie operator `dπ(X)` bundled as a continuous linear operator `V →L[ℂ] V`
on any smooth jointly continuous Fréchet representation. -/
@[expose] noncomputable def frechetLieDerivCLM {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [hFr : IsFrechetSpace ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v) :
    V →L[ℂ] V :=
  have _ : T2Space V := hFr.t2Space
  have _ : CompleteSpace V := hFr.completeSpace
  { toLinearMap := frechetLieDerivLinearMap cs X hsm
    cont := continuous_frechetLieDeriv X hπ hsm }

@[simp]
theorem frechetLieDerivCLM_apply {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [hFr : IsFrechetSpace ℂ V]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    (v : V) :
    frechetLieDerivCLM X hπ hsm v = frechetLieDeriv cs X π v :=
  rfl

/-- **Explicit Fréchet Seminorm Continuity Bound**: for any smooth jointly continuous Fréchet
representation whose topology is generated by a monotone sequence of seminorms `p : ℕ →
Seminorm ℂ V`, each derived operator `dπ(X)` satisfies `∀ m, ∃ k C, 0 ≤ C ∧ ∀ v, p m (dπ(X) v) ≤
C * p k v`. -/
theorem exists_seminorm_bound_frechetLieDeriv {d : ℕ} {G V : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [IsFrechetSpace ℂ V]
    {p : ℕ → Seminorm ℂ V} (hp_mono : Monotone p) (hp : WithSeminorms p)
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π : ContRepresentation ℂ G V} (hπ : π.IsJointlyContinuous)
    (hsm : let _ := cs; ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π v)
    (m : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v : V, p m (frechetLieDeriv cs X π v) ≤ C * p k v := by
  let D : V →L[ℂ] V := frechetLieDerivCLM X hπ hsm
  have hq : Continuous ((p m).comp D.toLinearMap) :=
    (hp.continuous_seminorm m).comp D.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hp ((p m).comp D.toLinearMap) hq
  let k : ℕ := s.sup id
  refine ⟨k, (C : ℝ), C.coe_nonneg, fun v ↦ ?_⟩
  have hsup : (s.sup p) v ≤ p k v :=
    Seminorm.finset_sup_apply_le (apply_nonneg (p k) v) fun i hi ↦
      hp_mono (Finset.le_sup (f := id) hi) v
  exact (hC v).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)

/-- **Fréchet ODE Integration of Infinitesimal Intertwiners**: on ANY two complete Hausdorff
polynormable complex spaces `V₁, V₂` (NOT required to be Banach!), if a continuous linear map
`T : V₁ →L[ℂ] V₂` intertwines `frechetLieDeriv cs X` between smooth representations `π₁, π₂` with
`π₂` jointly continuous, then `T` intertwines the entire one-parameter subgroup
`t ↦ lieExp (t • X)`. -/
theorem intertwines_lieExp_of_intertwines_frechetLieDeriv {d : ℕ} {G V₁ V₂ : Type*}
    [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V₁] [UniformSpace V₁] [IsUniformAddGroup V₁] [Module ℂ V₁]
    [PolynormableSpace ℂ V₁] [T2Space V₁] [CompleteSpace V₁]
    [AddCommGroup V₂] [UniformSpace V₂] [IsUniformAddGroup V₂] [Module ℂ V₂]
    [PolynormableSpace ℂ V₂] [T2Space V₂] [CompleteSpace V₂]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G)
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w : V₂, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    (T : V₁ →L[ℂ] V₂)
    (hT : ∀ v : V₁, T (frechetLieDeriv cs X π₁ v) = frechetLieDeriv cs X π₂ (T v))
    (t : ℝ) (v : V₁) :
    let _ := cs
    T (π₁ (lieExp (t • X)) v) = π₂ (lieExp (t • X)) (T v) := by
  let _ := cs
  let γ : ℝ → V₂ := fun s ↦ π₂ (lieExp (-s • X)) (T (π₁ (lieExp (s • X)) v))
  have hslope0 : ∀ s : ℝ,
      Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) • (γ (s + h) - γ s)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    intro s
    let u : V₁ := π₁ (lieExp (s • X)) v
    have h1 : Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) • (T (π₁ (lieExp (h • X)) u) - T u))
        (𝓝[≠] (0 : ℝ)) (𝓝 (T (frechetLieDeriv cs X π₁ u))) := by
      have ht := (T.continuous.tendsto _).comp
        (hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm₁ u))
      refine ht.congr fun h ↦ ?_
      change T (((h⁻¹ : ℝ) : ℂ) • (π₁ (lieExp (h • X)) u - u)) = _
      rw [map_smul, map_sub]
    have h2 : Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (-h • X)) (T u) - T u))
        (𝓝[≠] (0 : ℝ)) (𝓝 (-frechetLieDeriv cs X π₂ (T u))) := by
      have hneg_tend : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact neg_ne_zero.mpr hh
      have hbase := (hasFrechetLieDeriv_frechetLieDeriv (cs := cs) X (hsm₂ (T u))).comp hneg_tend
      refine hbase.neg.congr fun h ↦ ?_
      change -((((-h)⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (-h • X)) (T u) - T u)) = _
      rw [inv_neg, Complex.ofReal_neg, neg_smul, neg_neg]
    have h_exp_cont : Tendsto (fun h : ℝ ↦ lieExp (-h • X)) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : G)) := by
      have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
        finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
      have hc : Continuous fun h : ℝ ↦ lieExp (-h • X) :=
        (contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
          (continuous_neg.smul continuous_const)
      simpa [zero_smul, lieExp_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1_act : Tendsto
        (fun h : ℝ ↦ π₂ (lieExp (-h • X))
          (((h⁻¹ : ℝ) : ℂ) • (T (π₁ (lieExp (h • X)) u) - T u)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (T (frechetLieDeriv cs X π₁ u))) := by
      have hpair := h_exp_cont.prodMk_nhds h1
      have hact := ((ContRepresentation.isJointlyContinuous_iff.mp hπ₂).tendsto
        (1, T (frechetLieDeriv cs X π₁ u))).comp hpair
      simpa only [Function.comp_def, map_one, one_apply_eq_self] using hact
    have hsum : Tendsto
        (fun h : ℝ ↦ π₂ (lieExp (-s • X))
          (π₂ (lieExp (-h • X)) (((h⁻¹ : ℝ) : ℂ) • (T (π₁ (lieExp (h • X)) u) - T u)) +
            ((h⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (-h • X)) (T u) - T u)))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hinner := h1_act.add h2
      rw [hT u, add_neg_cancel] at hinner
      simpa only [Function.comp_def, map_zero] using
        ((π₂ (lieExp (-s • X))).continuous.tendsto 0).comp hinner
    refine hsum.congr' (Eventually.of_forall fun h ↦ ?_)
    have hstep1 : lieExp ((s + h) • X) = lieExp (h • X) * lieExp (s • X) := by
      rw [add_comm, lieExp_add_smul]
    have hstep2 : lieExp (-(s + h) • X) = lieExp (-s • X) * lieExp (-h • X) := by
      rw [neg_add, lieExp_add_smul]
    change π₂ (lieExp (-s • X))
        (π₂ (lieExp (-h • X)) (((h⁻¹ : ℝ) : ℂ) • (T (π₁ (lieExp (h • X)) u) - T u)) +
          ((h⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (-h • X)) (T u) - T u)) =
      ((h⁻¹ : ℝ) : ℂ) • (π₂ (lieExp (-(s + h) • X)) (T (π₁ (lieExp ((s + h) • X)) v)) -
        π₂ (lieExp (-s • X)) (T (π₁ (lieExp (s • X)) v)))
    rw [hstep1, hstep2]
    have hπ1 : π₁ (lieExp (h • X) * lieExp (s • X)) v = π₁ (lieExp (h • X)) u := by
      rw [map_mul]; rfl
    rw [hπ1, map_add, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    rw [map_mul]
    change π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T (π₁ (lieExp (h • X)) u) - T u)) +
        π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T u) - T u) =
      π₂ (lieExp (-s • X)) (π₂ (lieExp (-h • X)) (T (π₁ (lieExp (h • X)) u))) -
        π₂ (lieExp (-s • X)) (T u)
    rw [map_sub, map_sub, map_sub]
    abel
  have hconst : γ t = γ 0 := by
    apply eq_of_forall_continuous_seminorm_sub_eq_zero
    intro q hq
    let γq : ℝ → RestrictScalars ℝ ℂ q.LocalCompletion := fun s ↦
      (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion (γ s))
    have hder0 : ∀ s : ℝ, HasDerivAt γq 0 s := fun s ↦ by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hcont : Continuous (fun w : V₂ ↦
          (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm (q.toLocalCompletion w)) :=
        Seminorm.continuous_toLocalCompletion hq
      have ht := (hcont.tendsto 0).comp (hslope0 s)
      rw [map_zero] at ht
      refine ht.congr fun h ↦ ?_
      change (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm
          (q.toLocalCompletion (((h⁻¹ : ℝ) : ℂ) • (γ (s + h) - γ s))) =
        h⁻¹ • (γq (s + h) - γq s)
      simp only [γq, map_smul, map_sub]
      rfl
    have hq_const : γq t = γq 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hder0 s).differentiableAt)
        (fun s ↦ (hder0 s).deriv) t 0
    change q (γ t - γ 0) = 0
    rw [← q.norm_toLocalCompletion, map_sub, norm_eq_zero, sub_eq_zero]
    exact (RestrictScalars.addEquiv ℝ ℂ q.LocalCompletion).symm.injective hq_const
  have h0 : γ 0 = T v := by simp [γ]
  rw [h0] at hconst
  calc T (π₁ (lieExp (t • X)) v)
      = π₂ (lieExp (t • X)) (π₂ (lieExp (-t • X)) (T (π₁ (lieExp (t • X)) v))) := by
        change T (π₁ (lieExp (t • X)) v) =
          (π₂ (lieExp (t • X)) * π₂ (lieExp (-t • X))) (T (π₁ (lieExp (t • X)) v))
        rw [← map_mul, ← lieExp_add_smul, add_neg_cancel, zero_smul, lieExp_zero,
          map_one, one_apply_eq_self]
    _ = π₂ (lieExp (t • X)) (T v) := by
        change π₂ (lieExp (t • X)) (γ t) = π₂ (lieExp (t • X)) (T v)
        rw [hconst]

/-- **General Fréchet Lie-to-Group Lifting**: if `G` is a smooth real Lie group generated by
`ιK(K)` and `exp(𝔤)`, `π₁, π₂` are smooth jointly continuous Fréchet representations of `G` on
`V₁, V₂`, and `T : V₁ →L[ℂ] V₂` intertwines `ιK(K)` and `frechetLieDeriv cs X` on a dense subspace
`W₁ ≤ V₁`, then `T` intertwines the entire group `G`. -/
theorem contGKIntertwiner_lift_frechet {d : ℕ} {K G V₁ V₂ : Type*}
    [Monoid K] [Group G] [TopologicalSpace G] [T2Space G]
    [AddCommGroup V₁] [UniformSpace V₁] [IsUniformAddGroup V₁] [Module ℂ V₁]
    [Module ℝ V₁] [IsScalarTower ℝ ℂ V₁] [hFr₁ : IsFrechetSpace ℂ V₁]
    [AddCommGroup V₂] [UniformSpace V₂] [IsUniformAddGroup V₂] [Module ℂ V₂]
    [Module ℝ V₂] [IsScalarTower ℝ ℂ V₂] [hFr₂ : IsFrechetSpace ℂ V₂]
    {cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G} [let _ := cs; LieGroup (𝓡 d) ∞ G]
    (ιK : K →* G)
    (hgen : let _ := cs
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) = ⊤)
    {π₁ : ContRepresentation ℂ G V₁} {π₂ : ContRepresentation ℂ G V₂}
    (hπ₁ : π₁.IsJointlyContinuous) (hπ₂ : π₂.IsJointlyContinuous)
    (hsm₁ : let _ := cs; ∀ v : V₁, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₁ v)
    (hsm₂ : let _ := cs; ∀ w : V₂, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 d) π₂ w)
    {W₁ : Submodule ℂ V₁} (hW₁ : Dense (W₁ : Set V₁))
    (T : V₁ →L[ℂ] V₂)
    (hK : ∀ (k : K), ∀ w ∈ W₁, T (π₁ (ιK k) w) = π₂ (ιK k) (T w))
    (h𝔤 : ∀ (X : let _ := cs; LeftInvariantDerivation (𝓡 d) G), ∀ w ∈ W₁,
      T (frechetLieDeriv cs X π₁ w) = frechetLieDeriv cs X π₂ (T w)) :
    ∀ (g : G) (v : V₁), T (π₁ g v) = π₂ g (T v) := by
  let _ := cs
  have _ : T2Space V₁ := hFr₁.t2Space
  have _ : CompleteSpace V₁ := hFr₁.completeSpace
  have _ : T2Space V₂ := hFr₂.t2Space
  have _ : CompleteSpace V₂ := hFr₂.completeSpace
  let H : Subgroup G :=
    { carrier := {x : G | T ∘L π₁ x = π₂ x ∘L T}
      mul_mem' := fun {a b} ha hb ↦ by
        ext v
        change T (π₁ (a * b) v) = π₂ (a * b) (T v)
        rw [map_mul, map_mul]
        change T (π₁ a (π₁ b v)) = π₂ a (π₂ b (T v))
        rw [show T (π₁ a (π₁ b v)) = π₂ a (T (π₁ b v)) from congrArg (· (π₁ b v)) ha,
          show T (π₁ b v) = π₂ b (T v) from congrArg (· v) hb]
      one_mem' := by ext v; simp
      inv_mem' := fun {a} ha ↦ by
        ext v
        change T (π₁ a⁻¹ v) = π₂ a⁻¹ (T v)
        have hstep := congrArg (· (π₁ a⁻¹ v)) ha
        change T (π₁ a (π₁ a⁻¹ v)) = π₂ a (T (π₁ a⁻¹ v)) at hstep
        have hleft : π₁ a (π₁ a⁻¹ v) = v := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            mul_inv_cancel, map_one, one_apply_eq_self]
        rw [hleft] at hstep
        have hinv := congrArg (π₂ a⁻¹) hstep
        have hright : π₂ a⁻¹ (π₂ a (T (π₁ a⁻¹ v))) = T (π₁ a⁻¹ v) := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            inv_mul_cancel, map_one, one_apply_eq_self]
        exact (hinv.trans hright).symm }
  have hsub :
      Subgroup.closure (Set.range ιK ∪ Set.range (lieExp (I := 𝓡 d) (G := G))) ≤ H := by
    rw [Subgroup.closure_le]
    rintro x (⟨k, rfl⟩ | ⟨X, rfl⟩)
    · have hcl : {v : V₁ | T (π₁ (ιK k) v) = π₂ (ιK k) (T v)} = Set.univ :=
        Set.eq_univ_of_univ_subset
          (hW₁.closure_eq ▸ (isClosed_eq (T.continuous.comp (π₁ (ιK k)).continuous)
            ((π₂ (ιK k)).continuous.comp T.continuous)).closure_subset_iff.mpr
            fun w hw ↦ hK k w hw)
      exact ContinuousLinearMap.ext fun v ↦ Set.eq_univ_iff_forall.mp hcl v
    · let D₁ := frechetLieDerivCLM X hπ₁ hsm₁
      let D₂ := frechetLieDerivCLM X hπ₂ hsm₂
      have hcl : {v : V₁ | T (D₁ v) = D₂ (T v)} = Set.univ :=
        Set.eq_univ_of_univ_subset
          (hW₁.closure_eq ▸ (isClosed_eq (T.continuous.comp D₁.continuous)
            (D₂.continuous.comp T.continuous)).closure_subset_iff.mpr
            fun w hw ↦ h𝔤 X w hw)
      have hD_all : ∀ v : V₁, T (frechetLieDeriv cs X π₁ v) = frechetLieDeriv cs X π₂ (T v) :=
        fun v ↦ Set.eq_univ_iff_forall.mp hcl v
      ext v
      change T (π₁ (lieExp X) v) = π₂ (lieExp X) (T v)
      have h1 := intertwines_lieExp_of_intertwines_frechetLieDeriv X hπ₂ hsm₁ hsm₂ T hD_all 1 v
      simpa only [one_smul] using h1
  intro g v
  exact congrArg (· v) (hsub (hgen ▸ Subgroup.mem_top g))

end FrechetClosedGraphAndODE

/-! ### 3. Rapid-Decay Fréchet Spaces and Explicit Non-Normability -/

section RapidDecayFrechet

/-- Polynomial weight Köthe matrix `A j k = (w j) ^ k` associated to a weight `w : J → ℝ`. -/
@[expose] def polyWeightMatrix {J : Type*} (w : J → ℝ) (j : J) (k : ℕ) : ℝ :=
  (w j) ^ k

@[simp]
theorem polyWeightMatrix_apply {J : Type*} (w : J → ℝ) (j : J) (k : ℕ) :
    polyWeightMatrix w j k = (w j) ^ k :=
  rfl

/-- For any weight `w : J → ℝ` bounded below by `1`, `polyWeightMatrix w` is a Köthe matrix. -/
theorem isKotheMatrix_polyWeightMatrix {J : Type*} {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) :
    KotheSeqSpace.IsKotheMatrix (polyWeightMatrix w) :=
  ⟨fun j k ↦ pow_nonneg (zero_le_one.trans (hw j)) k,
   fun j _ _ hkm ↦ pow_le_pow_right₀ (hw j) hkm,
   fun j ↦ ⟨0, by simp [polyWeightMatrix]⟩⟩

/-- Valid Köthe parameters for `polyWeightMatrix w` at `p = 1` whenever `∀ j, 1 ≤ w j`. -/
theorem validParams_polyWeightMatrix_one {J : Type*} {w : J → ℝ} (hw : ∀ j, 1 ≤ w j) :
    KotheSeqSpace.ValidParams (polyWeightMatrix w) 1 :=
  ⟨isKotheMatrix_polyWeightMatrix hw, Or.inr le_rfl⟩

/-- The **rapid-decay Fréchet space** $\mathcal{S}(J, w)$ of complex sequences `a : J → ℂ` with
rapid polynomial decay $\sum_{j \in J} |a_j| w(j)^m < \infty$ for all $m \in \mathbb{N}$, realized
as the $\ell^1$-Köthe Fréchet space `KotheSeqSpace ℂ (polyWeightMatrix w) 1`. -/
abbrev RapidDecayFrechet (J : Type*) (w : J → ℝ) : Type _ :=
  KotheSeqSpace ℂ (polyWeightMatrix w) 1

/-- The `m`-th rapid-decay seminorm $p_m(a) = \sum_{j \in J} |a_j| w(j)^m$ on
`RapidDecayFrechet J w`. -/
@[expose] noncomputable def rapidDecaySeminorm {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] (m : ℕ) :
    Seminorm ℂ (RapidDecayFrechet J w) :=
  KotheSeqSpace.seminorm ℂ (polyWeightMatrix w) 1 m

/-- Explicit series formula for `rapidDecaySeminorm`. -/
theorem rapidDecaySeminorm_eq_tsum {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] (m : ℕ) (a : RapidDecayFrechet J w) :
    rapidDecaySeminorm m a = ∑' j : J, ‖a j‖ * (w j) ^ m := by
  simpa [rapidDecaySeminorm, polyWeightMatrix] using
    KotheSeqSpace.seminorm_eq_tsum (𝕜 := ℂ) (A := polyWeightMatrix w) (p := 1) le_rfl m a

/-- Exact seminorm value on a single coordinate vector `single j c`. -/
@[simp]
theorem rapidDecaySeminorm_single {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] (m : ℕ) (j : J) (c : ℂ) :
    rapidDecaySeminorm m (KotheSeqSpace.single (A := polyWeightMatrix w) (p := 1) j c) =
      ‖c‖ * (w j) ^ m := by
  simp [rapidDecaySeminorm, polyWeightMatrix]

/-- The rapid-decay seminorms generate the topology of `RapidDecayFrechet J w`. -/
theorem withSeminorms_rapidDecayFrechet {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] :
    WithSeminorms (rapidDecaySeminorm (J := J) (w := w)) :=
  KotheSeqSpace.withSeminorms ℂ (polyWeightMatrix w) 1

/-- The `ℂ`-submodule of finitely supported sequences inside `RapidDecayFrechet J w`. -/
@[expose] def rapidDecayFiniteSupportSubmodule {J : Type*} (w : J → ℝ)
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] :
    Submodule ℂ (RapidDecayFrechet J w) where
  carrier := {a | (Function.support (a : J → ℂ)).Finite}
  zero_mem' := by
    have h0 : ((0 : RapidDecayFrechet J w) : J → ℂ) = 0 :=
      funext fun j ↦ KotheSeqSpace.coe_zero j
    simp [h0]
  add_mem' {a b} ha hb := (ha.union hb).subset fun j hj ↦ by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have ha0 : a j = 0 := by simpa [Function.mem_support] using hnot.1
    have hb0 : b j = 0 := by simpa [Function.mem_support] using hnot.2
    exact hj (by simp [ha0, hb0])
  smul_mem' c {a} ha := ha.subset fun j hj ↦ by
    intro ha0
    exact hj (by simp [ha0])

/-- Membership characterization for `rapidDecayFiniteSupportSubmodule`. -/
@[simp]
theorem mem_rapidDecayFiniteSupportSubmodule {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] {a : RapidDecayFrechet J w} :
    a ∈ rapidDecayFiniteSupportSubmodule w ↔ (Function.support (a : J → ℂ)).Finite :=
  Iff.rfl

/-- The finitely supported subspace is dense in `RapidDecayFrechet J w`. -/
theorem dense_rapidDecayFiniteSupportSubmodule {J : Type*} {w : J → ℝ}
    [KotheSeqSpace.ValidParams (polyWeightMatrix w) 1] :
    Dense (rapidDecayFiniteSupportSubmodule w : Set (RapidDecayFrechet J w)) := by
  classical
  intro a
  refine mem_closure_of_tendsto (KotheSeqSpace.hasSum_single a) (Eventually.of_forall fun s ↦ ?_)
  change (Function.support ((∑ j ∈ s,
    KotheSeqSpace.single (A := polyWeightMatrix w) (p := 1) j (a j) :
      RapidDecayFrechet J w) : J → ℂ)).Finite
  refine s.finite_toSet.subset fun i hi ↦ ?_
  by_contra hnot
  have hnot' : i ∉ s := Finset.mem_coe.not.mp hnot
  apply hi
  rw [KotheSeqSpace.coe_sum]
  exact Finset.sum_eq_zero fun j hj ↦
    KotheSeqSpace.single_apply_ne (fun h ↦ hnot' (by rwa [h])) _

/-- **Non-Normability of Rapid-Decay Fréchet Spaces**: whenever the weight `w : J → ℝ` is unbounded
(`∀ M, ∃ j, M < w j`), no single seminorm generates the topology of `RapidDecayFrechet J w`; in
particular, `RapidDecayFrechet J w` is a genuine non-Banach Fréchet space. -/
theorem not_normable_rapidDecayFrechet {J : Type*} {w : J → ℝ} (hw : ∀ j, 1 ≤ w j)
    (hunb : ∀ M : ℝ, ∃ j : J, M < w j) :
    let _ : KotheSeqSpace.ValidParams (polyWeightMatrix w) 1 := validParams_polyWeightMatrix_one hw
    ¬ ∃ q : Seminorm ℂ (RapidDecayFrechet J w), WithSeminorms (fun _ : Unit ↦ q) := by
  let _ : KotheSeqSpace.ValidParams (polyWeightMatrix w) 1 := validParams_polyWeightMatrix_one hw
  dsimp only
  rintro ⟨q, hq⟩
  have hq_cont : Continuous q := hq.continuous_seminorm ()
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous withSeminorms_rapidDecayFrechet q hq_cont
  let k : ℕ := s.sup id
  have hq_le : ∀ a : RapidDecayFrechet J w, q a ≤ (C : ℝ) * rapidDecaySeminorm k a := fun a ↦ by
    have hsup : (s.sup (rapidDecaySeminorm (J := J) (w := w))) a ≤ rapidDecaySeminorm k a :=
      Seminorm.finset_sup_apply_le (apply_nonneg (rapidDecaySeminorm k) a) fun i hi ↦
        KotheSeqSpace.monotone_seminorm (Finset.le_sup (f := id) hi) a
    exact (hC a).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
  have hpk1_cont : Continuous (rapidDecaySeminorm (J := J) (w := w) (k + 1)) :=
    withSeminorms_rapidDecayFrechet.continuous_seminorm (k + 1)
  obtain ⟨t, D, _, hD⟩ := Seminorm.bound_of_continuous hq (rapidDecaySeminorm (k + 1)) hpk1_cont
  have hpk1_le : ∀ a : RapidDecayFrechet J w, rapidDecaySeminorm (k + 1) a ≤ (D : ℝ) * q a := by
    intro a
    have hsup : (t.sup (fun _ : Unit ↦ q)) a ≤ q a :=
      Seminorm.finset_sup_apply_le (apply_nonneg q a) fun _ _ ↦ le_rfl
    exact (hD a).trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)
  obtain ⟨j, hj⟩ := hunb ((D : ℝ) * (C : ℝ))
  let ej : RapidDecayFrechet J w := KotheSeqSpace.single (A := polyWeightMatrix w) (p := 1) j 1
  have h1 : (w j) ^ (k + 1) ≤ (D : ℝ) * ((C : ℝ) * (w j) ^ k) := by
    have hstep := (hpk1_le ej).trans (mul_le_mul_of_nonneg_left (hq_le ej) D.coe_nonneg)
    simpa [ej] using hstep
  have hwk_pos : 0 < (w j) ^ k := pow_pos (lt_of_lt_of_le zero_lt_one (hw j)) k
  rw [pow_succ', ← mul_assoc] at h1
  have hle : w j ≤ (D : ℝ) * (C : ℝ) := le_of_mul_le_mul_right h1 hwk_pos
  linarith

/-- **Non-Normability of Infinite Complex Products**: for any infinite index type `J` (in
particular `ℤ → ℂ`), no single seminorm generates the product topology on `J → ℂ`, so `J → ℂ` is a
genuine non-Banach Fréchet space when `J` is countably infinite. -/
theorem not_normable_pi_infinite {J : Type*} [Infinite J] :
    ¬ ∃ q : Seminorm ℂ (J → ℂ), WithSeminorms (fun _ : Unit ↦ q) := by
  classical
  rintro ⟨q, hq⟩
  have hpi := withSeminorms_pi (fun _ : J ↦ norm_withSeminorms ℂ ℂ)
  have hq_cont : Continuous q := hq.continuous_seminorm ()
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hpi q hq_cont
  let sJ : Finset J := s.image Sigma.fst
  obtain ⟨j₀, hj₀⟩ := Infinite.exists_notMem_finset sJ
  let e : J → ℂ := Pi.single j₀ 1
  have hqe0 : q e = 0 := by
    have hsup0 : (s.sup (SeminormFamily.sigma fun i : J ↦
        SeminormFamily.comp (fun _ : Unit ↦ normSeminorm ℂ ℂ) (LinearMap.proj (R := ℂ) i))) e =
        0 := by
      refine le_antisymm (Seminorm.finset_sup_apply_le le_rfl fun i hi ↦ ?_) (apply_nonneg _ e)
      have hne : i.1 ≠ j₀ := fun hEq ↦ hj₀ (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
      change ‖e i.1‖ ≤ 0
      simp [e, Pi.single_eq_of_ne hne]
    exact le_antisymm ((hC e).trans (by simp [hsup0])) (apply_nonneg q e)
  let pj₀ : Seminorm ℂ (J → ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.proj (R := ℂ) j₀)
  have hpj₀_cont : Continuous pj₀ := continuous_norm.comp (continuous_apply j₀)
  obtain ⟨t, D, _, hD⟩ := Seminorm.bound_of_continuous hq pj₀ hpj₀_cont
  have hle : pj₀ e ≤ (D : ℝ) * q e := by
    have hsup : (t.sup (fun _ : Unit ↦ q)) e ≤ q e :=
      Seminorm.finset_sup_apply_le (apply_nonneg q e) fun _ _ ↦ le_rfl
    exact (hD e).trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg)
  rw [hqe0, mul_zero] at hle
  have h1 : pj₀ e = 1 := by change ‖Pi.single (M := fun _ : J ↦ ℂ) j₀ (1 : ℂ) j₀‖ = 1; simp
  linarith

end RapidDecayFrechet

/-! ### 4. Banach-vs-Fréchet Obstruction for Unbounded `K`-Types -/

section BanachObstruction

private lemma hasDerivAt_zpow_circle {γ : ℝ → ℂ} {c : ℂ} (hγ : HasDerivAt γ c 0)
    (h0 : γ 0 = 1) (n : ℤ) : HasDerivAt (fun t : ℝ ↦ (γ t) ^ n) ((n : ℂ) * c) 0 := by
  have hz := hasDerivAt_zpow n (γ 0) (Or.inl (by simp [h0]))
  have h1 : HasDerivAt (fun t : ℝ ↦ (γ t) ^ n) (((n : ℂ) * (γ 0) ^ (n - 1)) * c) 0 := by
    simpa [Function.comp_def, mul_comm] using
      (hz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hγ
  simpa [h0] using h1

private lemma exists_nontrivial_circle_generator :
    have _ := finrank_real_complex_fact'
    ∃ X : LeftInvariantDerivation (𝓡 1) Circle,
      ContDiff ℝ ∞ (fun t : ℝ ↦ ((lieExp (I := 𝓡 1) (G := Circle) (t • X) : Circle) : ℂ)) ∧
      deriv (fun t : ℝ ↦ ((lieExp (I := 𝓡 1) (G := Circle) (t • X) : Circle) : ℂ)) 0 ≠ 0 := by
  have _ := finrank_real_complex_fact'
  have hgen : Subgroup.closure (Set.range (1 : Unit →* Circle) ∪
      Set.range (lieExp (I := 𝓡 1) (G := Circle))) = ⊤ :=
    subgroup_closure_k_lieExp_eq_top (1 : Unit →* Circle) fun g ↦
      ⟨(), by rw [map_one, inv_one, one_mul, PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  have hexX : ∃ X : LeftInvariantDerivation (𝓡 1) Circle,
      lieExp (I := 𝓡 1) (G := Circle) X ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Set.range (1 : Unit →* Circle) ∪
        Set.range (lieExp (I := 𝓡 1) (G := Circle)) ⊆ {1} := by
      rintro g (⟨u, rfl⟩ | ⟨X, rfl⟩)
      · exact Set.mem_singleton_iff.mpr (map_one _)
      · exact hall X
    have htop : Subgroup.closure ({1} : Set Circle) = ⊤ :=
      top_unique (hgen ▸ Subgroup.closure_mono hsub)
    have hmem : (-1 : Circle) ∈ Subgroup.closure ({1} : Set Circle) := by rw [htop]; trivial
    rw [Subgroup.closure_singleton_one, Subgroup.mem_bot] at hmem
    have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hmem
    norm_num at hcoe
  obtain ⟨X, hXne⟩ := hexX
  let γ : ℝ → ℂ := fun t ↦ ((lieExp (I := 𝓡 1) (G := Circle) (t • X) : Circle) : ℂ)
  have hsm1 :=
    (PaperLib.ContRepresentation.isCasselmanWallach_circleWindingRep 1).isLieSmoothVector 1
  have horb_eq : (fun t : ℝ ↦ PaperLib.ContRepresentation.circleWindingRep 1
      (lieExp (I := 𝓡 1) (G := Circle) (t • X)) (1 : ℂ)) = γ := funext fun t ↦ by
    simp [PaperLib.ContRepresentation.circleWindingRep_apply, γ]
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have h1 := contDiff_orbit_lieExp X hsm1 1
    simp only [one_mul, horb_eq] at h1
    exact h1
  refine ⟨X, hγ_cd, fun hc0 ↦ ?_⟩
  have hderiv0 : ∀ t : ℝ, deriv γ t = 0 := fun t ↦ by
    have h1 := iteratedDeriv_orbit_lieExp X hsm1 1 t
    rw [iteratedDeriv_one, horb_eq, Function.iterate_one,
      PaperLib.ContRepresentation.circleWindingRep_apply] at h1
    rw [h1]
    have hsm_eq : smoothLieDeriv X (PaperLib.ContRepresentation.circleWindingRep 1) 1 =
        deriv γ 0 := by
      change deriv (fun t : ℝ ↦
        (PaperLib.ContRepresentation.circleWindingRep 1)
          (lieExp (I := 𝓡 1) (G := Circle) (t • X)) (1 : ℂ)) 0 = deriv γ 0
      rw [horb_eq]
    rw [hsm_eq, hc0, mul_zero]
  have h1 : ((lieExp (I := 𝓡 1) (G := Circle) X : Circle) : ℂ) = 1 := by
    simpa [γ, one_smul, zero_smul, lieExp_zero] using
      is_const_of_deriv_eq_zero (hγ_cd.differentiable (by simp)) hderiv0 1 0
  exact hXne (Subtype.ext h1)

/-- **Banach-vs-Fréchet Obstruction Theorem**: on any complex **Banach** space `V`, every jointly
continuous smooth representation `π` of `Circle` (`∀ v, IsLieSmoothVector (𝓡 1) π v`) has
uniformly bounded winding weights: there exists `B : ℝ` such that `Hom_{S¹}(χ_n, π) = 0` for all
`|n| > B`. -/
theorem banach_smooth_circle_bounded_weights {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ Circle V} (hπ : π.IsJointlyContinuous)
    (hsm : have _ := finrank_real_complex_fact'
      ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 1) π v) :
    ∃ B : ℝ, ∀ n : ℤ, B < |(n : ℝ)| →
      Subsingleton (Representation.IntertwiningMap
        (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation π.toRepresentation) := by
  have _ := finrank_real_complex_fact'
  obtain ⟨X, hγ_cd, hc_ne⟩ := exists_nontrivial_circle_generator
  let γ : ℝ → ℂ := fun t ↦ ((lieExp (I := 𝓡 1) (G := Circle) (t • X) : Circle) : ℂ)
  let c : ℂ := deriv γ 0
  let D : V →L[ℂ] V := smoothLieDerivCLM X hπ hsm
  refine ⟨‖D‖ / ‖c‖, fun n hn ↦ ⟨fun f₁ f₂ ↦ ?_⟩⟩
  suffices hzero : ∀ f : Representation.IntertwiningMap
      (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation π.toRepresentation,
      f = 0 by
    rw [hzero f₁, hzero f₂]
  intro f
  let v : V := f 1
  have horb : ∀ t : ℝ, π (lieExp (I := 𝓡 1) (G := Circle) (t • X)) v = (γ t) ^ n • v := fun t ↦ by
    have hv := congrArg (fun g ↦ g (1 : ℂ))
      (f.isIntertwining' (lieExp (I := 𝓡 1) (G := Circle) (t • X)))
    simp only [LinearMap.comp_apply, ContRepresentation.toRepresentation_apply,
      PaperLib.ContRepresentation.circleWindingRep_apply, mul_one] at hv
    have hsmf : f ((γ t) ^ n) = (γ t) ^ n • v := by
      simpa [v, smul_eq_mul] using map_smul f ((γ t) ^ n) (1 : ℂ)
    exact (hsmf.symm.trans hv).symm
  have hdv : D v = ((n : ℂ) * c) • v := by
    have hpow := hasDerivAt_zpow_circle ((hγ_cd.differentiable (by simp) 0).hasDerivAt)
      (by simp [zero_smul, lieExp_zero]) n
    have hsm' := ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt 0 hpow
    change deriv (fun t : ℝ ↦ π (lieExp (I := 𝓡 1) (G := Circle) (t • X)) v) 0 =
      ((n : ℂ) * c) • v
    rw [show (fun t : ℝ ↦ π (lieExp (I := 𝓡 1) (G := Circle) (t • X)) v) =
      fun t ↦ (γ t) ^ n • v from funext horb]
    exact hsm'.deriv
  have hv0 : v = 0 := by
    by_contra hvn
    have hnorm : |(n : ℝ)| * ‖c‖ * ‖v‖ ≤ ‖D‖ * ‖v‖ := by
      have h1 : ‖D v‖ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
      rw [hdv, norm_smul, norm_mul, Complex.norm_intCast] at h1
      simpa [mul_assoc] using h1
    linarith [(le_div_iff₀ (norm_pos_iff.mpr hc_ne)).mpr
      (le_of_mul_le_mul_right hnorm (norm_pos_iff.mpr hvn))]
  ext
  exact hv0

/-- **Non-Existence of Banach Smooth Globalizations for Unbounded `K`-Types**: no complex Banach
space can carry a jointly continuous smooth (in particular, Casselman–Wallach) representation of
`Circle` realizing all winding characters $n \in \mathbb{Z}$ with nonzero multiplicity. -/
theorem no_banach_smooth_circle_all_winding_types :
    ¬ ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : CompleteSpace V)
      (π : ContRepresentation ℂ Circle V),
      π.IsJointlyContinuous ∧
      (have _ := finrank_real_complex_fact'
       ∀ v : V, PaperLib.ContRepresentation.IsLieSmoothVector (𝓡 1) π v) ∧
      ∀ n : ℤ, Nontrivial (Representation.IntertwiningMap
        (PaperLib.ContRepresentation.circleWindingRep n).toRepresentation π.toRepresentation) := by
  rintro ⟨V, _, _, _, π, hπ, hsm, hall⟩
  obtain ⟨B, hB⟩ := banach_smooth_circle_bounded_weights hπ hsm
  let n : ℤ := ⌈max B 0⌉ + 1
  have hn : B < |(n : ℝ)| := by
    have h2 : max B 0 ≤ (⌈max B 0⌉ : ℝ) := Int.le_ceil _
    have h3 : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) ≤ (⌈max B 0⌉ : ℝ) := (le_max_right B 0).trans h2
      push_cast [n]
      linarith
    rw [abs_of_pos h3]
    push_cast [n]
    linarith [le_max_left B 0]
  have _ := hB n hn
  have _ := hall n
  exact not_subsingleton_iff_nontrivial.mpr (hall n) (hB n hn)

end BanachObstruction

end PaperLib.RepresentationTheory.Reductive.CasselmanWallach
