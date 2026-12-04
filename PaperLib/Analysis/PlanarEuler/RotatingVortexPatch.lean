/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Holder.LogLipschitz
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Analysis.PlanarEuler.BiotSavartKernel
public import PaperLib.Geometry.ComplexGeometricAnalysis.LocalHolderSpaces
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Steady Rotating Planar Euler Weak Solutions, Rankine Vortices, and Admissible Patches

Reusable planar Euler domain geometry, within-domain perpendicular gradient operator, $C^{1,1}$
boundary normal bridges, closed dihedral-symmetric subspaces of Hölder and log-Lipschitz function
spaces, steady rotating weak solutions (`IsSteadyRotatingEulerWeakSol`), the explicit Rankine
vortex family, and nondegenerate admissible steady rotating vortex patches
(`IsAdmissibleRotatingVortexPatch`).
-/

public section
noncomputable section
namespace PlanarEuler

open Complex EuclideanGeometry Filter InnerProductSpace LogLipschitz MeasureTheory Metric Set
open TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.PDE (DomainCkHolderSpace)
open scoped ENNReal Gradient NNReal Real RealInnerProductSpace Topology

/-! ### 1. Within-Domain Gradient Helpers and Perpendicular Gradient -/
section GradWithin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `s ∈ 𝓝 x`, `gradientWithin f s x` equals `gradient f x`. -/
theorem gradientWithin_eq_gradient_of_mem_nhds {s : Set E} {f : E → ℝ} {x : E} (hs : s ∈ 𝓝 x) :
    gradientWithin f s x = gradient f x := by
  change (InnerProductSpace.toDual ℝ E).symm (fderivWithin ℝ f s x) =
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)
  rw [fderivWithin_of_mem_nhds hs]

/-- On an open set `s`, `gradientWithin f s x = gradient f x` at every `x ∈ s`. -/
theorem gradientWithin_eq_gradient_of_isOpen {s : Set E} {f : E → ℝ} {x : E}
    (hs : IsOpen s) (hx : x ∈ s) : gradientWithin f s x = gradient f x :=
  gradientWithin_eq_gradient_of_mem_nhds (hs.mem_nhds hx)

/-- Identification of `gradientWithin` via a `HasFDerivWithinAt` derivative at a unique-diff
point. -/
theorem gradientWithin_eq_of_hasFDerivWithinAt {s : Set E} {f : E → ℝ} {f' : StrongDual ℝ E}
    {x : E} (hs : UniqueDiffWithinAt ℝ s x) (hf : HasFDerivWithinAt f f' s x) :
    gradientWithin f s x = (InnerProductSpace.toDual ℝ E).symm f' := by
  change (InnerProductSpace.toDual ℝ E).symm (fderivWithin ℝ f s x) = _
  rw [hf.fderivWithin hs]

/-- Within-domain rotated gradient `∇_s^⊥ f(x) = J(gradientWithin f s x)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def perpGradWithin (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (gradientWithin f s x)

/-- Definitional equality for `PlanarEuler.perpGradWithin`. -/
theorem perpGradWithin_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGradWithin f s x = EuclideanSpace.rotQuarterFinTwoₗᵢ (gradientWithin f s x) := by rfl

/-- First coordinate `-∂₂f` of `PlanarEuler.perpGradWithin`. -/
@[simp, grind =] theorem perpGradWithin_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGradWithin f s x 0 = -gradientWithin f s x 1 := by rfl

/-- Second coordinate `∂₁f` of `PlanarEuler.perpGradWithin`. -/
@[simp, grind =] theorem perpGradWithin_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGradWithin f s x 1 = gradientWithin f s x 0 := by rfl

/-- On `Set.univ`, `perpGradWithin` coincides with `TauCeti.PDE.perpGrad2D`. -/
@[simp] theorem perpGradWithin_univ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : perpGradWithin f Set.univ x = perpGrad2D f x := by
  rw [perpGradWithin_def, gradientWithin_univ, perpGrad2D_def]

/-- When `s ∈ 𝓝 x`, `perpGradWithin f s x` equals `TauCeti.PDE.perpGrad2D f x`. -/
theorem perpGradWithin_eq_perpGrad2D_of_mem_nhds {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ 𝓝 x) :
    perpGradWithin f s x = perpGrad2D f x := by
  rw [perpGradWithin_def, gradientWithin_eq_gradient_of_mem_nhds hs, perpGrad2D_def]

/-- On an open set `s`, `perpGradWithin f s x = perpGrad2D f x` for every `x ∈ s`. -/
theorem perpGradWithin_eq_perpGrad2D_of_isOpen {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hs : IsOpen s) (hx : x ∈ s) : perpGradWithin f s x = perpGrad2D f x :=
  perpGradWithin_eq_perpGrad2D_of_mem_nhds (hs.mem_nhds hx)

/-- Orthogonality of `perpGradWithin` and `gradientWithin`. -/
theorem inner_perpGradWithin_self (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpGradWithin f s x, gradientWithin f s x⟫_ℝ = 0 := by
  rw [perpGradWithin_def]
  exact EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_self (gradientWithin f s x)

/-- Symmetrized orthogonality of `gradientWithin` and `perpGradWithin`. -/
theorem inner_gradientWithin_perpGradWithin_self (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪gradientWithin f s x, perpGradWithin f s x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perpGradWithin_self]

end GradWithin

/-! ### 2. Planar and Disk Fluid Domains -/
section FluidDomains

/-- Open fluid domain `B(0, R)` for finite `R` and `ℝ²` when `R = ⊤`. -/
def fluidOpenDomain (R : WithTop ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithTop.recTopCoe Set.univ (fun r ↦ Metric.ball 0 r) R

/-- Definitional equality for `PlanarEuler.fluidOpenDomain`. -/
theorem fluidOpenDomain_def (R : WithTop ℝ) :
    fluidOpenDomain R = WithTop.recTopCoe Set.univ (fun r ↦ Metric.ball 0 r) R := by rfl

/-- Evaluation of `fluidOpenDomain` at `R = ⊤`. -/
@[simp, grind =] theorem fluidOpenDomain_top :
    fluidOpenDomain (⊤ : WithTop ℝ) = Set.univ := by rfl

/-- Evaluation of `fluidOpenDomain` at finite `r : ℝ`. -/
@[simp, grind =] theorem fluidOpenDomain_coe (r : ℝ) :
    fluidOpenDomain (r : WithTop ℝ) = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by rfl

/-- Closed fluid domain `\overline{B(0, R)}` for finite `R` and `ℝ²` when `R = ⊤`. -/
def fluidClosedDomain (R : WithTop ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithTop.recTopCoe Set.univ (fun r ↦ Metric.closedBall 0 r) R

/-- Definitional equality for `PlanarEuler.fluidClosedDomain`. -/
theorem fluidClosedDomain_def (R : WithTop ℝ) :
    fluidClosedDomain R =
      WithTop.recTopCoe Set.univ (fun r ↦ Metric.closedBall 0 r) R := by rfl

/-- Evaluation of `fluidClosedDomain` at `R = ⊤`. -/
@[simp, grind =] theorem fluidClosedDomain_top :
    fluidClosedDomain (⊤ : WithTop ℝ) = Set.univ := by rfl

/-- Evaluation of `fluidClosedDomain` at finite `r : ℝ`. -/
@[simp, grind =] theorem fluidClosedDomain_coe (r : ℝ) :
    fluidClosedDomain (r : WithTop ℝ) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by rfl

/-- Fluid boundary `∂B(0, R)` for finite `R` and `∅` when `R = ⊤`. -/
def fluidBoundary (R : WithTop ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithTop.recTopCoe (∅ : Set (EuclideanSpace ℝ (Fin 2))) (fun r ↦ Metric.sphere 0 r) R

/-- Definitional equality for `PlanarEuler.fluidBoundary`. -/
theorem fluidBoundary_def (R : WithTop ℝ) :
    fluidBoundary R =
      WithTop.recTopCoe (∅ : Set (EuclideanSpace ℝ (Fin 2))) (fun r ↦ Metric.sphere 0 r) R := by
  rfl

/-- Evaluation of `fluidBoundary` at `R = ⊤`. -/
@[simp, grind =] theorem fluidBoundary_top :
    fluidBoundary (⊤ : WithTop ℝ) = ∅ := by rfl

/-- Evaluation of `fluidBoundary` at finite `r : ℝ`. -/
@[simp, grind =] theorem fluidBoundary_coe (r : ℝ) :
    fluidBoundary (r : WithTop ℝ) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by rfl

/-- `fluidOpenDomain R` is open for every `R : WithTop ℝ`. -/
theorem isOpen_fluidOpenDomain (R : WithTop ℝ) : IsOpen (fluidOpenDomain R) := by
  cases R with
  | top => simp [isOpen_univ]
  | coe r => simp [Metric.isOpen_ball]

/-- `fluidClosedDomain R` is closed for every `R : WithTop ℝ`. -/
theorem isClosed_fluidClosedDomain (R : WithTop ℝ) : IsClosed (fluidClosedDomain R) := by
  cases R with
  | top => simp [isClosed_univ]
  | coe r => simp [Metric.isClosed_closedBall]

/-- Inclusion `fluidOpenDomain R ⊆ fluidClosedDomain R`. -/
theorem fluidOpenDomain_subset_fluidClosedDomain (R : WithTop ℝ) :
    fluidOpenDomain R ⊆ fluidClosedDomain R := by
  cases R with
  | top => simp
  | coe r => simp [Metric.ball_subset_closedBall]

/-- Closure of `fluidOpenDomain R` when `0 < R`. -/
theorem closure_fluidOpenDomain {R : WithTop ℝ} (hR : 0 < R) :
    closure (fluidOpenDomain R) = fluidClosedDomain R := by
  cases R with
  | top => simp
  | coe r =>
    have hr : (0 : ℝ) < r := WithTop.coe_lt_coe.mp hR
    simpa using closure_ball (0 : EuclideanSpace ℝ (Fin 2)) hr.ne'

/-- Frontier of `fluidOpenDomain R` when `0 < R`. -/
theorem frontier_fluidOpenDomain {R : WithTop ℝ} (hR : 0 < R) :
    frontier (fluidOpenDomain R) = fluidBoundary R := by
  cases R with
  | top => simp
  | coe r =>
    have hr : (0 : ℝ) < r := WithTop.coe_lt_coe.mp hR
    simpa using frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hr.ne'

/-- Measurability of `fluidOpenDomain R`. -/
theorem measurableSet_fluidOpenDomain (R : WithTop ℝ) : MeasurableSet (fluidOpenDomain R) :=
  (isOpen_fluidOpenDomain R).measurableSet

/-- Measurability of `fluidClosedDomain R`. -/
theorem measurableSet_fluidClosedDomain (R : WithTop ℝ) : MeasurableSet (fluidClosedDomain R) :=
  (isClosed_fluidClosedDomain R).measurableSet

/-- The boundary `fluidClosedDomain R \ fluidOpenDomain R` has zero Lebesgue measure. -/
theorem volume_fluidClosedDomain_diff_fluidOpenDomain (R : WithTop ℝ) :
    volume (fluidClosedDomain R \ fluidOpenDomain R) = 0 := by
  cases R with
  | top => simp
  | coe r =>
    rw [fluidClosedDomain_coe, fluidOpenDomain_coe, Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume 0 r

/-- Restricting Lebesgue measure to `fluidClosedDomain R` agrees with restricting to
`fluidOpenDomain R`. -/
theorem measure_restrict_fluidClosedDomain (R : WithTop ℝ) :
    volume.restrict (fluidClosedDomain R) = volume.restrict (fluidOpenDomain R) := by
  refine Measure.restrict_congr_set
    (ae_eq_set.mpr ⟨volume_fluidClosedDomain_diff_fluidOpenDomain R, ?_⟩)
  rw [Set.sdiff_eq_empty.mpr (fluidOpenDomain_subset_fluidClosedDomain R), measure_empty]

/-- Every `fluidOpenDomain R` has `m`-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_fluidOpenDomain (m : ℕ) (R : WithTop ℝ) :
    HasDihedralSymmetry m (fluidOpenDomain R) := by
  cases R with
  | top => exact hasDihedralSymmetry_univ m
  | coe r => exact hasDihedralSymmetry_ball_zero m r

/-- Every `fluidClosedDomain R` has `m`-fold dihedral symmetry. -/
theorem hasDihedralSymmetry_fluidClosedDomain (m : ℕ) (R : WithTop ℝ) :
    HasDihedralSymmetry m (fluidClosedDomain R) := by
  cases R with
  | top => exact hasDihedralSymmetry_univ m
  | coe r => exact hasDihedralSymmetry_closedBall_zero m r

end FluidDomains

/-! ### 3. Bridge Between `HasCkHolderDefiningBoundary` and Canonical Outer Normals -/
section DefiningBoundaryBridge

/-- Negating a `HasCkHolderDefiningBoundary` local defining function yields an
`EuclideanGeometry.IsLocalDefiningFun` witness at every boundary point. -/
theorem isLocalDefiningFun_neg_of_hasCkHolderDefiningBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ k φ ∧ φ z = 0 ∧ 1 ≤ ‖gradient φ z‖ ∧
      (∀ m : ℕ, m ≤ k → ∀ x ∈ Metric.ball z r₀, ‖iteratedFDeriv ℝ m φ x‖ ≤ M) ∧
      (0 < γ → ∀ x ∈ Metric.ball z r₀, ∀ y ∈ Metric.ball z r₀,
        ‖iteratedFDeriv ℝ k φ x - iteratedFDeriv ℝ k φ y‖ ≤ M * ‖x - y‖ ^ γ) ∧
      Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | 0 < φ x} ∧
      frontier Ω ∩ Metric.ball z r₀ = {x ∈ Metric.ball z r₀ | φ x = 0} ∧
      IsLocalDefiningFun (k : WithTop ℕ∞) Ω (Metric.ball z r₀) (-φ) z := by
  obtain ⟨φ, hcd, hφz, hgrad, hbd, hhol, hΩ, hfr⟩ :=
    (hasCkHolderDefiningBoundary_iff.mp h).2.2.2.2.2.2 z hz
  have hgrad_ne : gradient φ z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hgrad)
  refine ⟨φ, hcd, hφz, hgrad, hbd, hhol, hΩ, hfr, ?_⟩
  refine isLocalDefiningFun_neg_of_pos_on_domain Metric.isOpen_ball
    (Metric.mem_ball_self h.radius_pos) hcd.contDiffOn hgrad_ne fun x hx ↦ ?_
  constructor
  · intro hxΩ
    have hmem : x ∈ Ω ∩ Metric.ball z r₀ := ⟨hxΩ, hx⟩
    rw [hΩ] at hmem
    exact hmem.2
  · intro hpos
    have hmem : x ∈ {y ∈ Metric.ball z r₀ | 0 < φ y} := ⟨hx, hpos⟩
    rw [← hΩ] at hmem
    exact hmem.1

/-- Uniform `C^{k,γ}` defining boundary regularity implies
`EuclideanGeometry.HasSmoothBoundary k`. -/
theorem hasSmoothBoundary_of_hasCkHolderDefiningBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    HasSmoothBoundary (k : WithTop ℕ∞) Ω := by
  refine ⟨h.isOpen, fun z hz ↦ ?_⟩
  obtain ⟨φ, _, _, _, _, _, _, _, hdef⟩ :=
    isLocalDefiningFun_neg_of_hasCkHolderDefiningBoundary h hz
  exact ⟨hz, Metric.ball z r₀, -φ, hdef⟩

/-- At any boundary point of a domain satisfying `HasCkHolderDefiningBoundary`, the canonical
outer unit normal `boundaryOuterNormal Ω z` equals `-inwardUnitNormal Ω z`. -/
theorem boundaryOuterNormal_eq_neg_inwardUnitNormal
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    boundaryOuterNormal Ω z = -inwardUnitNormal Ω z := by
  obtain ⟨φ, hcd, hφz, hgrad, _, _, hΩ, hfr, hdef⟩ :=
    isLocalDefiningFun_neg_of_hasCkHolderDefiningBoundary h hz
  have hk1 : (1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    exact_mod_cast h.one_le_order
  have hgrad_ne : gradient φ z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hgrad)
  have hφ1 : ContDiffOn ℝ 1 φ (Metric.ball z r₀) :=
    (hcd.of_le (by exact_mod_cast h.one_le_order)).contDiffOn
  rw [boundaryOuterNormal_eq_of_isLocalDefiningFun h.isOpen hz (hdef.of_le hk1),
    inwardUnitNormal_eq_of_localDefining h.radius_pos hφ1 hφz hgrad_ne hΩ hfr,
    TauCeti.gradient_neg, norm_neg, smul_neg]

/-- Continuity of `boundaryOuterNormal Ω` along `frontier Ω` under
`HasCkHolderDefiningBoundary`. -/
theorem continuousOn_boundaryOuterNormal_of_hasCkHolderDefiningBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω) :
    ContinuousOn (boundaryOuterNormal Ω) (frontier Ω) := by
  refine (h.continuousOn_inwardUnitNormal.neg).congr fun z hz ↦ ?_
  exact boundaryOuterNormal_eq_neg_inwardUnitNormal h hz

/-- Unit norm of `boundaryOuterNormal Ω` along `frontier Ω` under
`HasCkHolderDefiningBoundary`. -/
theorem norm_boundaryOuterNormal_of_hasCkHolderDefiningBoundary
    {d k : ℕ} {γ r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasCkHolderDefiningBoundary k γ r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier Ω) :
    ‖boundaryOuterNormal Ω z‖ = 1 := by
  rw [boundaryOuterNormal_eq_neg_inwardUnitNormal h hz, norm_neg, h.norm_inwardUnitNormal hz]

end DefiningBoundaryBridge

/-! ### 4. Closed Dihedral-Symmetric Submodules of Function Spaces -/
section DihedralSubspaces

universe v

private lemma reflectAxis1_mem_closure_iff {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    {x : EuclideanSpace ℝ (Fin 2)} :
    reflectAxis1 x ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) :=
  hU.closure.reflectAxis1_mem_iff x

private lemma rot_mem_closure_iff {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    {x : EuclideanSpace ℝ (Fin 2)} :
    rot2Dₗᵢ (2 * Real.pi / m) x ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x ∈ closure (U : Set (EuclideanSpace ℝ (Fin 2))) :=
  hU.closure.rot_mem_iff x

private def closureMap_reflectAxis1 {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    closure (U : Set (EuclideanSpace ℝ (Fin 2))) →
      closure (U : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun x ↦ ⟨reflectAxis1 x.1, (reflectAxis1_mem_closure_iff hU).mpr x.2⟩

private lemma continuous_closureMap_reflectAxis1 {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    Continuous (closureMap_reflectAxis1 hU) :=
  (reflectAxis1.continuous.comp continuous_subtype_val).subtype_mk _

private def closureMap_rot {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    closure (U : Set (EuclideanSpace ℝ (Fin 2))) →
      closure (U : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun x ↦ ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (rot_mem_closure_iff hU).mpr x.2⟩

private lemma continuous_closureMap_rot {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    Continuous (closureMap_rot hU) :=
  ((rot2Dₗᵢ (2 * Real.pi / m)).continuous.comp continuous_subtype_val).subtype_mk _

private lemma continuous_dihedral_closure_of_open {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    {F : Type v} [TopologicalSpace F] [T2Space F]
    {g : closure (U : Set (EuclideanSpace ℝ (Fin 2))) → F} (hg : Continuous g)
    (hopen : ∀ y : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
      y.1 ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) →
      g (closureMap_reflectAxis1 hU y) = g y ∧ g (closureMap_rot hU y) = g y) :
    ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
      g (closureMap_reflectAxis1 hU x) = g x ∧ g (closureMap_rot hU x) = g x := by
  have hdense := PaperLib.PDE.dense_open_in_closure (U : Set (EuclideanSpace ℝ (Fin 2)))
  have hrefl_cl : IsClosed {x : closure (U : Set (EuclideanSpace ℝ (Fin 2))) |
      g (closureMap_reflectAxis1 hU x) = g x} :=
    isClosed_eq (hg.comp (continuous_closureMap_reflectAxis1 hU)) hg
  have hrot_cl : IsClosed {x : closure (U : Set (EuclideanSpace ℝ (Fin 2))) |
      g (closureMap_rot hU x) = g x} :=
    isClosed_eq (hg.comp (continuous_closureMap_rot hU)) hg
  intro x
  exact ⟨hrefl_cl.closure_subset (closure_mono (fun y hy ↦ (hopen y hy).1) (hdense x)),
    hrot_cl.closure_subset (closure_mono (fun y hy ↦ (hopen y hy).2) (hdense x))⟩

/-- Closed `ℝ`-submodule of `DomainCkHolderSpace k α U F` consisting of `m`-fold
dihedral-symmetric functions (`C^{k,α}_{(m)}(\overline{U})`). -/
def dihedralSymmetricCkHolderSubmodule (m k : ℕ) (α : ℝ≥0)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (DomainCkHolderSpace k α U F) where
  carrier := {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
    f (closureMap_reflectAxis1 hU x) = f x ∧ f (closureMap_rot hU x) = f x}
  zero_mem' x := by simp [DomainCkHolderSpace.coe_zero]
  add_mem' hf hg x := by
    simp only [DomainCkHolderSpace.coe_add, Pi.add_apply, (hf x).1, (hf x).2,
      (hg x).1, (hg x).2, true_and]
  smul_mem' c f hf x := by
    simp only [DomainCkHolderSpace.coe_smul, Pi.smul_apply, (hf x).1, (hf x).2, true_and]

/-- Definitional carrier equality for `dihedralSymmetricCkHolderSubmodule`. -/
theorem dihedralSymmetricCkHolderSubmodule_def (m k : ℕ) (α : ℝ≥0)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (dihedralSymmetricCkHolderSubmodule m k α U hU F : Set (DomainCkHolderSpace k α U F)) =
      {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x} := by
  rfl

/-- Membership characterization in `dihedralSymmetricCkHolderSubmodule`. -/
@[simp] theorem mem_dihedralSymmetricCkHolderSubmodule_iff {m k : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainCkHolderSpace k α U F} :
    f ∈ dihedralSymmetricCkHolderSubmodule m k α U hU F ↔
      ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x := by
  rfl

/-- Characterization of `dihedralSymmetricCkHolderSubmodule` via `IsDihedralSymmetricFunOn`
on the open domain `U`. -/
theorem mem_dihedralSymmetricCkHolderSubmodule_iff_on_open {m k : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainCkHolderSpace k α U F} :
    f ∈ dihedralSymmetricCkHolderSubmodule m k α U hU F ↔
      IsDihedralSymmetricFunOn m (U : Set (EuclideanSpace ℝ (Fin 2))) f.toAmbientFun := by
  have hcont : Continuous (f : closure (U : Set (EuclideanSpace ℝ (Fin 2))) → F) := by
    have hcontOn := continuousOn_iff_continuous_domRestrict.mp f.continuousOn_closure
    refine hcontOn.congr fun x ↦ ?_
    rw [Set.domRestrict_apply, f.toAmbientFun_of_mem x.2, DomainCkHolderSpace.toFun_eq_coe]
  rw [mem_dihedralSymmetricCkHolderSubmodule_iff, isDihedralSymmetricFunOn_iff]
  constructor
  · intro hf x hx
    have h1 := (hf ⟨x, subset_closure hx⟩).1
    have h2 := (hf ⟨x, subset_closure hx⟩).2
    have hrx : reflectAxis1 x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hU.reflectAxis1_mem_iff x).mpr hx
    have hqx : rot2Dₗᵢ (2 * Real.pi / m) x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hU.rot_mem_iff x).mpr hx
    rw [f.toAmbientFun_of_mem (subset_closure hrx), f.toAmbientFun_of_mem (subset_closure hqx),
      f.toAmbientFun_of_mem (subset_closure hx)]
    exact ⟨h1, h2⟩
  · intro hf
    refine continuous_dihedral_closure_of_open hU hcont fun y hy ↦ ?_
    have hval := hf y.1 hy
    rwa [f.toAmbientFun_of_mem (subset_closure ((hU.reflectAxis1_mem_iff y.1).mpr hy)),
      f.toAmbientFun_of_mem (subset_closure ((hU.rot_mem_iff y.1).mpr hy)),
      f.toAmbientFun_of_mem (subset_closure hy)] at hval

/-- `dihedralSymmetricCkHolderSubmodule` is a closed subspace of
`DomainCkHolderSpace k α U F`. -/
theorem isClosed_dihedralSymmetricCkHolderSubmodule (m k : ℕ) (α : ℝ≥0)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed
      (dihedralSymmetricCkHolderSubmodule m k α U hU F : Set (DomainCkHolderSpace k α U F)) := by
  have heval (x : closure (U : Set (EuclideanSpace ℝ (Fin 2)))) :
      Continuous (fun f : DomainCkHolderSpace k α U F ↦ f x) := by
    refine continuous_iff_continuousAt.mpr fun f ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {g} hgf ↦ ?_⟩
    rw [dist_eq_norm] at hgf ⊢
    rw [show g x - f x = (g - f) x by
      rw [← DomainCkHolderSpace.toFun_eq_coe, ← DomainCkHolderSpace.toFun_eq_coe]
      change g.toFun x - f.toFun x = (g - f).toFun x
      have hsub := DomainCkHolderSpace.coe_add (g - f) f
      have hpt := congrFun hsub x
      simp only [sub_add_cancel, Pi.add_apply] at hpt
      exact (eq_sub_of_add_eq hpt.symm).symm]
    exact ((g - f).norm_apply_le x).trans_lt hgf
  rw [dihedralSymmetricCkHolderSubmodule_def]
  simp_rw [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun x ↦
    (isClosed_eq (heval _) (heval _)).inter (isClosed_eq (heval _) (heval _))

/-- Completeness of `dihedralSymmetricCkHolderSubmodule` when `F` is complete. -/
instance instCompleteSpaceDihedralSymmetricCkHolderSubmodule {m k : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (dihedralSymmetricCkHolderSubmodule m k α U hU F) :=
  (isClosed_dihedralSymmetricCkHolderSubmodule m k α U hU F).completeSpace_coe

/-- Closed `ℝ`-submodule of `DomainLogLipSpace U F` consisting of `m`-fold dihedral-symmetric
functions (`LL_{(m)}(\overline{U})`). -/
def dihedralSymmetricLogLipSubmodule (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (DomainLogLipSpace U F) where
  carrier := {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
    f (closureMap_reflectAxis1 hU x) = f x ∧ f (closureMap_rot hU x) = f x}
  zero_mem' x := by simp [LogLipSpace.zero_apply]
  add_mem' hf hg x := by
    simp only [LogLipSpace.add_apply, (hf x).1, (hf x).2, (hg x).1, (hg x).2, true_and]
  smul_mem' c f hf x := by
    simp only [LogLipSpace.smul_apply, (hf x).1, (hf x).2, true_and]

/-- Definitional carrier equality for `dihedralSymmetricLogLipSubmodule`. -/
theorem dihedralSymmetricLogLipSubmodule_def (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (dihedralSymmetricLogLipSubmodule m U hU F : Set (DomainLogLipSpace U F)) =
      {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x} := by rfl

/-- Membership characterization in `dihedralSymmetricLogLipSubmodule`. -/
@[simp] theorem mem_dihedralSymmetricLogLipSubmodule_iff {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainLogLipSpace U F} :
    f ∈ dihedralSymmetricLogLipSubmodule m U hU F ↔
      ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x := by rfl

/-- Characterization of `dihedralSymmetricLogLipSubmodule` by symmetry on the open set `U`. -/
theorem mem_dihedralSymmetricLogLipSubmodule_iff_on_open {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainLogLipSpace U F} :
    f ∈ dihedralSymmetricLogLipSubmodule m U hU F ↔
      ∀ x (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))),
        f ⟨reflectAxis1 x, subset_closure ((hU.reflectAxis1_mem_iff x).mpr hx)⟩ =
          f ⟨x, subset_closure hx⟩ ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x, subset_closure ((hU.rot_mem_iff x).mpr hx)⟩ =
          f ⟨x, subset_closure hx⟩ := by
  have hcont : Continuous (f : closure (U : Set (EuclideanSpace ℝ (Fin 2))) → F) :=
    f.toBoundedContinuousFunction.continuous
  constructor
  · intro hf x hx; exact hf ⟨x, subset_closure hx⟩
  · intro hf
    exact continuous_dihedral_closure_of_open hU hcont fun y hy ↦ hf y.1 hy

/-- `dihedralSymmetricLogLipSubmodule` is closed in `DomainLogLipSpace U F`. -/
theorem isClosed_dihedralSymmetricLogLipSubmodule (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (dihedralSymmetricLogLipSubmodule m U hU F : Set (DomainLogLipSpace U F)) := by
  have heval (x : closure (U : Set (EuclideanSpace ℝ (Fin 2)))) :
      Continuous (fun f : DomainLogLipSpace U F ↦ f x) := by
    convert (LogLipSpace.evalCLM (X := closure (U : Set (EuclideanSpace ℝ (Fin 2))))
      (F := F) x).continuous using 1
    ext f
    exact (LogLipSpace.evalCLM_apply x f).symm
  rw [dihedralSymmetricLogLipSubmodule_def]
  simp_rw [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun x ↦
    (isClosed_eq (heval _) (heval _)).inter (isClosed_eq (heval _) (heval _))

/-- Completeness of `dihedralSymmetricLogLipSubmodule` when `F` is complete. -/
instance instCompleteSpaceDihedralSymmetricLogLipSubmodule {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (dihedralSymmetricLogLipSubmodule m U hU F) :=
  (isClosed_dihedralSymmetricLogLipSubmodule m U hU F).completeSpace_coe

/-- Closed `ℝ`-submodule of `DomainLogLipOneSpace U F` consisting of `m`-fold dihedral-symmetric
functions (`LL¹_{(m)}(\overline{U})`). -/
def dihedralSymmetricDomainLogLipOneSubmodule (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (DomainLogLipOneSpace U F) where
  carrier := {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
    f (closureMap_reflectAxis1 hU x) = f x ∧ f (closureMap_rot hU x) = f x}
  zero_mem' x := by simp [DomainLogLipOneSpace.zero_apply]
  add_mem' hf hg x := by
    simp only [DomainLogLipOneSpace.add_apply, (hf x).1, (hf x).2, (hg x).1, (hg x).2, true_and]
  smul_mem' c f hf x := by
    simp only [DomainLogLipOneSpace.smul_apply, (hf x).1, (hf x).2, true_and]

/-- Definitional carrier equality for `dihedralSymmetricDomainLogLipOneSubmodule`. -/
theorem dihedralSymmetricDomainLogLipOneSubmodule_def (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (dihedralSymmetricDomainLogLipOneSubmodule m U hU F : Set (DomainLogLipOneSpace U F)) =
      {f | ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x} := by rfl

/-- Membership characterization in `dihedralSymmetricDomainLogLipOneSubmodule`. -/
@[simp] theorem mem_dihedralSymmetricDomainLogLipOneSubmodule_iff {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainLogLipOneSpace U F} :
    f ∈ dihedralSymmetricDomainLogLipOneSubmodule m U hU F ↔
      ∀ x : closure (U : Set (EuclideanSpace ℝ (Fin 2))),
        f ⟨reflectAxis1 x.1, (hU.closure.reflectAxis1_mem_iff x.1).mpr x.2⟩ = f x ∧
        f ⟨rot2Dₗᵢ (2 * Real.pi / m) x.1, (hU.closure.rot_mem_iff x.1).mpr x.2⟩ = f x := by rfl

/-- Characterization of `dihedralSymmetricDomainLogLipOneSubmodule` via
`IsDihedralSymmetricFunOn` on the open domain `U`. -/
theorem mem_dihedralSymmetricDomainLogLipOneSubmodule_iff_on_open {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : DomainLogLipOneSpace U F} :
    f ∈ dihedralSymmetricDomainLogLipOneSubmodule m U hU F ↔
      IsDihedralSymmetricFunOn m (U : Set (EuclideanSpace ℝ (Fin 2))) f.toAmbientFun := by
  have hcont : Continuous (f : closure (U : Set (EuclideanSpace ℝ (Fin 2))) → F) := by
    have hcontOn := continuousOn_iff_continuous_domRestrict.mp f.continuousOn_closure
    refine hcontOn.congr fun x ↦ ?_
    rw [Set.domRestrict_apply, f.toAmbientFun_of_mem x.2, DomainLogLipOneSpace.toFun_eq_coe]
  rw [mem_dihedralSymmetricDomainLogLipOneSubmodule_iff, isDihedralSymmetricFunOn_iff]
  constructor
  · intro hf x hx
    have h1 := (hf ⟨x, subset_closure hx⟩).1
    have h2 := (hf ⟨x, subset_closure hx⟩).2
    have hrx : reflectAxis1 x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hU.reflectAxis1_mem_iff x).mpr hx
    have hqx : rot2Dₗᵢ (2 * Real.pi / m) x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (hU.rot_mem_iff x).mpr hx
    rw [f.toAmbientFun_of_mem (subset_closure hrx), f.toAmbientFun_of_mem (subset_closure hqx),
      f.toAmbientFun_of_mem (subset_closure hx)]
    exact ⟨h1, h2⟩
  · intro hf
    refine continuous_dihedral_closure_of_open hU hcont fun y hy ↦ ?_
    have hval := hf y.1 hy
    rwa [f.toAmbientFun_of_mem (subset_closure ((hU.reflectAxis1_mem_iff y.1).mpr hy)),
      f.toAmbientFun_of_mem (subset_closure ((hU.rot_mem_iff y.1).mpr hy)),
      f.toAmbientFun_of_mem (subset_closure hy)] at hval

/-- `dihedralSymmetricDomainLogLipOneSubmodule` is closed in `DomainLogLipOneSpace U F`. -/
theorem isClosed_dihedralSymmetricDomainLogLipOneSubmodule (m : ℕ)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2))))
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (dihedralSymmetricDomainLogLipOneSubmodule m U hU F :
      Set (DomainLogLipOneSpace U F)) := by
  have heval (x : closure (U : Set (EuclideanSpace ℝ (Fin 2)))) :
      Continuous (fun f : DomainLogLipOneSpace U F ↦ f x) := by
    refine continuous_iff_continuousAt.mpr fun f ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {g} hgf ↦ ?_⟩
    rw [dist_eq_norm] at hgf ⊢
    rw [show g x - f x = (g - f) x by
      have hpt := congrFun (congrArg DFunLike.coe
        (congrArg DomainLogLipOneSpace.toBoundedContinuousFunction (sub_add_cancel g f))) x
      simp only [DomainLogLipOneSpace.toBoundedContinuousFunction_apply,
        DomainLogLipOneSpace.add_apply] at hpt
      exact (eq_sub_of_add_eq hpt).symm]
    have hle : ‖(g - f) x‖ ≤ ‖g - f‖ := by
      rw [← DomainLogLipOneSpace.toBoundedContinuousFunction_apply, DomainLogLipOneSpace.norm_eq]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    exact hle.trans_lt hgf
  rw [dihedralSymmetricDomainLogLipOneSubmodule_def]
  simp_rw [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun x ↦
    (isClosed_eq (heval _) (heval _)).inter (isClosed_eq (heval _) (heval _))

/-- Completeness of `dihedralSymmetricDomainLogLipOneSubmodule` when `F` is complete. -/
instance instCompleteSpaceDihedralSymmetricDomainLogLipOneSubmodule {m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {hU : HasDihedralSymmetry m (U : Set (EuclideanSpace ℝ (Fin 2)))}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (dihedralSymmetricDomainLogLipOneSubmodule m U hU F) :=
  (isClosed_dihedralSymmetricDomainLogLipOneSubmodule m U hU F).completeSpace_coe

end DihedralSubspaces

/-! ### 5. Steady Rotating Weak Solutions to the 2D Euler System -/
section WeakSolutions

/-- Steady rotating weak solutions `(Ω, Ψ, ω)` to the 2D incompressible Euler equations on
`fluidClosedDomain R` (`R ∈ (0, ∞]`): `Ψ ∈ C¹(\overline{B(0, R)})`,
`ω ∈ (L¹ ∩ L^∞)(\overline{B(0, R)})`, the Biot–Savart gradient law holds a.e., the weak transport
identity holds for all `f ∈ C¹_c(\overline{B(0, R)})`, and no-penetration holds on `∂B(0, R)`. -/
structure IsSteadyRotatingEulerWeakSol (R : WithTop ℝ) (Ω : ℝ)
    (Ψ ω : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  radius_pos : 0 < R
  contDiff_stream : ContDiffOn ℝ 1 Ψ (fluidClosedDomain R)
  integrable_vorticity : IntegrableOn ω (fluidClosedDomain R) volume
  memLp_infty_vorticity : MemLp ω ⊤ (volume.restrict (fluidClosedDomain R))
  grad_eq_ae : ∀ᵐ x ∂(volume.restrict (fluidClosedDomain R)),
    gradientWithin Ψ (fluidClosedDomain R) x =
      -Ω • x - ∫ y in fluidOpenDomain R,
        ω y • EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel R x y)
  weak_transport : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiffOn ℝ 1 f (fluidClosedDomain R) →
    HasCompactSupport (Set.indicator (fluidClosedDomain R) f) →
    ∫ y in fluidOpenDomain R,
      ω y * ⟪perpGradWithin Ψ (fluidClosedDomain R) y,
        gradientWithin f (fluidClosedDomain R) y⟫_ℝ = 0
  no_penetration : ∀ x ∈ fluidBoundary R,
    ⟪perpGradWithin Ψ (fluidClosedDomain R) x, ‖x‖⁻¹ • x⟫_ℝ = 0

/-- Expanded equivalence for `IsSteadyRotatingEulerWeakSol`. -/
theorem isSteadyRotatingEulerWeakSol_iff {R : WithTop ℝ} {Ω : ℝ}
    {Ψ ω : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsSteadyRotatingEulerWeakSol R Ω Ψ ω ↔
      0 < R ∧
      ContDiffOn ℝ 1 Ψ (fluidClosedDomain R) ∧
      IntegrableOn ω (fluidClosedDomain R) volume ∧
      MemLp ω ⊤ (volume.restrict (fluidClosedDomain R)) ∧
      (∀ᵐ x ∂(volume.restrict (fluidClosedDomain R)),
        gradientWithin Ψ (fluidClosedDomain R) x =
          -Ω • x - ∫ y in fluidOpenDomain R,
            ω y • EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel R x y)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 1 f (fluidClosedDomain R) →
        HasCompactSupport (Set.indicator (fluidClosedDomain R) f) →
        ∫ y in fluidOpenDomain R,
          ω y * ⟪perpGradWithin Ψ (fluidClosedDomain R) y,
            gradientWithin f (fluidClosedDomain R) y⟫_ℝ = 0) ∧
      (∀ x ∈ fluidBoundary R,
        ⟪perpGradWithin Ψ (fluidClosedDomain R) x, ‖x‖⁻¹ • x⟫_ℝ = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Simplified characterization of `IsSteadyRotatingEulerWeakSol ⊤ Ω Ψ ω` on the whole plane. -/
theorem isSteadyRotatingEulerWeakSol_top_iff {Ω : ℝ} {Ψ ω : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsSteadyRotatingEulerWeakSol ⊤ Ω Ψ ω ↔
      ContDiff ℝ 1 Ψ ∧
      Integrable ω volume ∧
      MemLp ω ⊤ volume ∧
      (∀ᵐ x ∂volume, gradient Ψ x =
        -Ω • x - ∫ y, ω y • EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y)) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 1 f → HasCompactSupport f →
        ∫ y, ω y * ⟪perpGrad2D Ψ y, gradient f y⟫_ℝ = 0) := by
  constructor
  · intro h
    refine ⟨contDiffOn_univ.mp h.contDiff_stream, integrableOn_univ.mp h.integrable_vorticity,
      ?_, ?_, ?_⟩
    · simpa [fluidClosedDomain_top] using h.memLp_infty_vorticity
    · simpa [fluidClosedDomain_top, fluidOpenDomain_top, gradientWithin_univ] using h.grad_eq_ae
    · intro f hf hfc
      simpa [fluidClosedDomain_top, fluidOpenDomain_top, gradientWithin_univ,
        perpGradWithin_univ] using h.weak_transport f (contDiffOn_univ.mpr hf) (by simpa using hfc)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨WithTop.coe_lt_top (0 : ℝ), contDiffOn_univ.mpr h1, integrableOn_univ.mpr h2,
      by simpa [fluidClosedDomain_top] using h3,
      by simpa [fluidClosedDomain_top, fluidOpenDomain_top, gradientWithin_univ] using h4,
      fun f hf hfc ↦ ?_, fun x hx ↦ by simp [fluidBoundary_top] at hx⟩
    simpa [fluidClosedDomain_top, fluidOpenDomain_top, gradientWithin_univ,
      perpGradWithin_univ] using h5 f (contDiffOn_univ.mp hf) (by simpa using hfc)

end WeakSolutions

/-! ### 6. The Explicit Rankine Vortex Family -/
section RankineVortices

/-- Radial profile `φ(t) = (1/4)(t - 1)` for `t ≤ 1` and `(1/4) log t` for `t > 1`. -/
def rankineRadialPhi (t : ℝ) : ℝ :=
  if t ≤ 1 then (4 : ℝ)⁻¹ * (t - 1) else (4 : ℝ)⁻¹ * Real.log t

/-- Definitional equality for `rankineRadialPhi`. -/
theorem rankineRadialPhi_def :
    rankineRadialPhi = fun t ↦ if t ≤ 1 then (4 : ℝ)⁻¹ * (t - 1) else (4 : ℝ)⁻¹ * Real.log t :=
  by rfl

/-- Pointwise evaluation of `rankineRadialPhi`. -/
@[simp, grind =] theorem rankineRadialPhi_apply (t : ℝ) :
    rankineRadialPhi t = if t ≤ 1 then (4 : ℝ)⁻¹ * (t - 1) else (4 : ℝ)⁻¹ * Real.log t := by rfl

/-- Derivative profile `φ'(t) = 1/4` for `t ≤ 1` and `(4 t)⁻¹` for `t > 1`. -/
def rankineRadialPhiDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 then (4 : ℝ)⁻¹ else (4 : ℝ)⁻¹ * t⁻¹

/-- Definitional equality for `rankineRadialPhiDeriv`. -/
theorem rankineRadialPhiDeriv_def :
    rankineRadialPhiDeriv = fun t ↦ if t ≤ 1 then (4 : ℝ)⁻¹ else (4 : ℝ)⁻¹ * t⁻¹ := by rfl

/-- Pointwise evaluation of `rankineRadialPhiDeriv`. -/
@[simp, grind =] theorem rankineRadialPhiDeriv_apply (t : ℝ) :
    rankineRadialPhiDeriv t = if t ≤ 1 then (4 : ℝ)⁻¹ else (4 : ℝ)⁻¹ * t⁻¹ := by rfl

/-- Everywhere differentiability of `rankineRadialPhi` across `t = 1`. -/
theorem hasDerivAt_rankineRadialPhi (t : ℝ) :
    HasDerivAt rankineRadialPhi (rankineRadialPhiDeriv t) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hev : rankineRadialPhi =ᶠ[𝓝 t] fun s ↦ (4 : ℝ)⁻¹ * (s - 1) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp only [rankineRadialPhi_apply, hs.le, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ (4 : ℝ)⁻¹ * (s - 1)) ((4 : ℝ)⁻¹) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (4 : ℝ)⁻¹
    simpa [rankineRadialPhiDeriv_apply, hlt.le] using hd.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt rankineRadialPhi (4 : ℝ)⁻¹ (Set.Iic 1) 1 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ (4 : ℝ)⁻¹ * (s - 1)) (4 : ℝ)⁻¹ (Set.Iic 1) 1 := by
        simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (4 : ℝ)⁻¹).hasDerivWithinAt
      exact hd.congr (fun s hs ↦ by simp only [rankineRadialPhi_apply, mem_Iic.mp hs, ↓reduceIte])
        (by simp)
    have hright : HasDerivWithinAt rankineRadialPhi (4 : ℝ)⁻¹ (Set.Ici 1) 1 := by
      have hd : HasDerivWithinAt (fun s : ℝ ↦ (4 : ℝ)⁻¹ * Real.log s)
          ((4 : ℝ)⁻¹ * (1 : ℝ)⁻¹) (Set.Ici 1) 1 :=
        ((Real.hasDerivAt_log one_ne_zero).const_mul (4 : ℝ)⁻¹).hasDerivWithinAt
      rw [inv_one, mul_one] at hd
      refine hd.congr (fun s hs ↦ ?_) (by simp)
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs1
      · simp
      · simp [rankineRadialPhi_apply, hs1.not_ge]
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [rankineRadialPhiDeriv_apply] using hunion
  · have hev : rankineRadialPhi =ᶠ[𝓝 t] fun s ↦ (4 : ℝ)⁻¹ * Real.log s := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp only [rankineRadialPhi_apply, (mem_Ioi.mp hs).not_ge, ↓reduceIte]
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one hgt).ne'
    have hd : HasDerivAt (fun s : ℝ ↦ (4 : ℝ)⁻¹ * Real.log s) ((4 : ℝ)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul (4 : ℝ)⁻¹
    simpa [rankineRadialPhiDeriv_apply, hgt.not_ge] using hd.congr_of_eventuallyEq hev

/-- Continuity of `rankineRadialPhiDeriv` on all of `ℝ`. -/
theorem continuous_rankineRadialPhiDeriv : Continuous rankineRadialPhiDeriv := by
  have h1 : ContinuousOn (fun _ : ℝ ↦ (4 : ℝ)⁻¹) {t : ℝ | t ≤ 1} := continuousOn_const
  have h2 : ContinuousOn (fun t : ℝ ↦ (4 : ℝ)⁻¹ * t⁻¹) {t : ℝ | 1 ≤ t} := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ ?_)
    exact (lt_of_lt_of_le zero_lt_one ht).ne'
  have hcont : Continuous (fun t : ℝ ↦ if t ≤ 1 then (4 : ℝ)⁻¹ else (4 : ℝ)⁻¹ * t⁻¹) :=
    continuous_if_le continuous_id continuous_const h1 h2 fun t ht ↦ by
      simp only [ht, inv_one, mul_one]
  simpa [rankineRadialPhiDeriv_def] using hcont

/-- `rankineRadialPhi` is `C¹` on all of `ℝ`. -/
theorem contDiff_rankineRadialPhi : ContDiff ℝ 1 rankineRadialPhi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_rankineRadialPhi t).differentiableAt, ?_⟩
  rw [show deriv rankineRadialPhi = rankineRadialPhiDeriv from
    funext fun t ↦ (hasDerivAt_rankineRadialPhi t).deriv]
  exact continuous_rankineRadialPhiDeriv

/-- Relative stream function for the Rankine circular vortex `B(0, 1)` at angular velocity `Ω`,
normalized to vanish on `∂B(0, 1)`. -/
def rankineStreamFn (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rankineRadialPhi (‖x‖ ^ 2) - (Ω / 2) * (‖x‖ ^ 2 - 1)

/-- Definitional equality for `PlanarEuler.rankineStreamFn`. -/
theorem rankineStreamFn_def (Ω : ℝ) :
    rankineStreamFn Ω = fun x ↦ rankineRadialPhi (‖x‖ ^ 2) - (Ω / 2) * (‖x‖ ^ 2 - 1) := by rfl

/-- Pointwise evaluation of `PlanarEuler.rankineStreamFn`. -/
@[simp, grind =] theorem rankineStreamFn_apply (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rankineStreamFn Ω x = rankineRadialPhi (‖x‖ ^ 2) - (Ω / 2) * (‖x‖ ^ 2 - 1) := by rfl

/-- Explicit Newtonian convolution formula for `rankineStreamFn`. -/
theorem rankineStreamFn_eq_diskPoissonOpOn (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rankineStreamFn Ω x =
      diskPoissonOpOn 0 (Metric.ball 0 1) (fun _ ↦ 1) x - (Ω / 2) * ‖x‖ ^ 2 - (-(Ω / 2)) := by
  rw [rankineStreamFn_apply, rankineRadialPhi_apply, diskPoissonOpOn_apply]
  have hint : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      diskNewtonianKernel 0 x y * 1 =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, planarNewtonianKernelPos (x - y) := by
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    rw [mul_one, diskNewtonianKernel_zero]
  rw [hint, integral_ball_zero_one_planarNewtonianKernelPos]
  have hsq : ‖x‖ ^ 2 ≤ 1 ↔ ‖x‖ ≤ 1 := sq_le_one_iff₀ (norm_nonneg x)
  by_cases h1 : ‖x‖ ^ 2 ≤ 1 <;> by_cases h2 : ‖x‖ ≤ 1
  · simp only [h1, h2, ↓reduceIte]; ring
  · exact absurd (hsq.mp h1) h2
  · exact absurd (hsq.mpr h2) h1
  · simp only [h1, h2, ↓reduceIte]; rw [Real.log_pow]; push_cast; ring

/-- `rankineStreamFn Ω` vanishes on the unit circle `‖x‖ = 1`. -/
theorem rankineStreamFn_eq_zero_of_norm_eq_one (Ω : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = 1) : rankineStreamFn Ω x = 0 := by
  simp [rankineStreamFn_apply, rankineRadialPhi_apply, hx]

/-- `rankineStreamFn Ω` is everywhere `C¹`. -/
theorem contDiff_rankineStreamFn (Ω : ℝ) : ContDiff ℝ 1 (rankineStreamFn Ω) := by
  have hnorm_sq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).of_le (by exact_mod_cast le_top)
  exact (contDiff_rankineRadialPhi.comp hnorm_sq).sub
    (contDiff_const.mul (hnorm_sq.sub contDiff_const))

/-- Exact gradient of `rankineStreamFn Ω` at every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_rankineStreamFn (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (rankineStreamFn Ω)
      (if ‖x‖ ≤ 1 then (1 / 2 - Ω) • x else ((2 * ‖x‖ ^ 2)⁻¹ - Ω) • x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq.congr_fderiv (by ext v; simp [two_smul])
  have hphi := (hasDerivAt_rankineRadialPhi (‖x‖ ^ 2)).comp_hasFDerivAt x hsq
  have hquad := (hsq.sub_const 1).const_mul (Ω / 2)
  have htot := hphi.sub hquad
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsq_iff : ‖x‖ ^ 2 ≤ 1 ↔ ‖x‖ ≤ 1 := sq_le_one_iff₀ (norm_nonneg x)
  simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    toDual_apply_apply, rankineRadialPhiDeriv_apply]
  by_cases hx : ‖x‖ ≤ 1
  · have hx2 : ‖x‖ ^ 2 ≤ 1 := hsq_iff.mpr hx
    simp only [hx, hx2, ↓reduceIte, real_inner_smul_left]
    ring
  · have hx2 : ¬ ‖x‖ ^ 2 ≤ 1 := fun h ↦ hx (hsq_iff.mp h)
    have hxn : ‖x‖ ≠ 0 := by linarith [not_le.mp hx]
    simp only [hx, hx2, ↓reduceIte, real_inner_smul_left]
    field_simp [hxn]
    ring

/-- Gradient formula for `rankineStreamFn Ω`. -/
theorem gradient_rankineStreamFn (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (rankineStreamFn Ω) x =
      if ‖x‖ ≤ 1 then (1 / 2 - Ω) • x else ((2 * ‖x‖ ^ 2)⁻¹ - Ω) • x :=
  (hasGradientAt_rankineStreamFn Ω x).gradient

/-- Radial invariance gives `m`-fold dihedral symmetry of `rankineStreamFn Ω`. -/
theorem isDihedralSymmetricFun_rankineStreamFn (m : ℕ) (Ω : ℝ) :
    IsDihedralSymmetricFun m (rankineStreamFn Ω) :=
  isDihedralSymmetricFun_of_norm_eq (fun _ _ h ↦ by simp [rankineStreamFn_apply, h]) m

private lemma polarCoord_indicator_ball_real {R : ℝ} (g : ℂ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Complex.polarCoord.target) :
    (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q ↦ g (Complex.polarCoord.symm q)) p := by
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
  by_cases h : p.1 < R
  · have hm : p ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, h⟩, hp.2⟩
    rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact h),
      Set.indicator_of_mem hm]
  · have hn' : p ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h' ↦ h h'.1.2
    rw [Set.indicator_of_notMem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact h),
      Set.indicator_of_notMem hn']

private lemma integral_ball_zero_one_polar_real {g : ℂ → ℝ} (hg : Continuous g) :
    ∫ w in Metric.ball (0 : ℂ) 1, g w =
      ∫ r in (0 : ℝ)..1, r • ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
  let S := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hS : S ⊆ Complex.polarCoord.target := Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
  have hpc : Continuous Complex.polarCoord.symm := by
    rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p ↦ (p.1 : ℂ) * Complex.exp
      ((p.2 : ℂ) * Complex.I) from funext fun p ↦ by
        simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]]; fun_prop
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)) :=
    continuous_fst.smul (hg.comp hpc)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    exact (hcont_prod.continuousOn.integrableOn_compact hK).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [show ∫ w in Metric.ball (0 : ℂ) 1, g w = ∫ p in S, p.1 • g (Complex.polarCoord.symm p) by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet,
        ← Complex.integral_comp_polarCoord_symm, ← Set.inter_eq_left.mpr hS,
        ← Measure.restrict_restrict hSm, ← integral_indicator hSm]
      refine setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rw [polarCoord_indicator_ball_real g hp]; by_cases hmem : p ∈ S <;> simp [S, hmem],
    Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hpc_eq : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q = circleMap 0 q.1 q.2 := fun q ↦ by
    rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
    push_cast
    rfl
  simp_rw [hpc_eq]
  rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := (show Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) from
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift; rw [hshift]

/-- Integrating `⟪J(y), ∇f(y)⟫` over the unit disk `B(0, 1)` vanishes for every `f ∈ C¹(ℝ²)`. -/
theorem integral_ball_zero_one_inner_rotQuarter_gradient_eq_zero
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ y, gradient f y⟫_ℝ = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ y, gradient f y⟫_ℝ
  have hg_cont : Continuous g :=
    (EuclideanSpace.rotQuarterFinTwoₗᵢ.continuous).inner
      ((hf.continuous_gradient (by simp)).comp continuous_id)
  have hchg := (measurePreserving_euclideanFinTwoEquivComplex.setIntegral_preimage_emb
    euclideanFinTwoEquivComplex.toHomeomorph.measurableEmbedding
    (fun w : ℂ ↦ g (euclideanFinTwoEquivComplex.symm w)) (Metric.ball 0 1)).symm
  rw [show euclideanFinTwoEquivComplex ⁻¹' Metric.ball (0 : ℂ) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 by
    ext y
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
      norm_euclideanFinTwoEquivComplex]] at hchg
  change ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g y = 0
  have hchg' : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, g y =
      ∫ w in Metric.ball (0 : ℂ) 1, g (euclideanFinTwoEquivComplex.symm w) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hchg.symm
  rw [hchg']
  have hgc : Continuous (fun w : ℂ ↦ g (euclideanFinTwoEquivComplex.symm w)) :=
    hg_cont.comp euclideanFinTwoEquivComplex.symm.continuous
  rw [integral_ball_zero_one_polar_real hgc]
  have hinner : ∀ r : ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (euclideanFinTwoEquivComplex.symm (circleMap 0 r θ)) = 0 := by
    intro r
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
      euclideanFinTwoEquivComplex.symm (circleMap 0 r θ)
    have hcm_eq : circleMap 0 r =
        fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := funext fun θ ↦ by
      simp [circleMap]
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (EuclideanSpace.rotQuarterFinTwoₗᵢ (γ θ)) θ := by
      intro θ
      have hcm : HasDerivAt (circleMap 0 r) (Complex.I * circleMap 0 r θ) θ := by
        rw [hcm_eq]
        have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I) * (1 * Complex.I)) θ :=
          (Complex.hasDerivAt_exp _).comp θ
            (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
        convert hexp.const_mul (r : ℂ) using 1
        simp
        ring
      have hcomp :=
        (euclideanFinTwoEquivComplex.symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt θ hcm
      refine hcomp.congr_deriv ?_
      apply euclideanFinTwoEquivComplex.injective
      change euclideanFinTwoEquivComplex
        (euclideanFinTwoEquivComplex.symm (Complex.I * circleMap 0 r θ)) =
        euclideanFinTwoEquivComplex (EuclideanSpace.rotQuarterFinTwoₗᵢ (γ θ))
      rw [LinearIsometryEquiv.apply_symm_apply, euclideanFinTwoEquivComplex_rotQuarterFinTwoₗᵢ,
        LinearIsometryEquiv.apply_symm_apply]
    have hderiv_comp : ∀ θ : ℝ, HasDerivAt (fun t ↦ f (γ t)) (g (γ θ)) θ := fun θ ↦ by
      have hfdiff := (hf.differentiable (by simp)) (γ θ)
      have hfgrad : HasGradientAt f (gradient f (γ θ)) (γ θ) := hfdiff.hasGradientAt
      have hd := (hasGradientAt_iff_hasFDerivAt.mp hfgrad).comp_hasDerivAt θ (hγ_deriv θ)
      refine hd.congr_deriv ?_
      change ⟪gradient f (γ θ), EuclideanSpace.rotQuarterFinTwoₗᵢ (γ θ)⟫_ℝ = g (γ θ)
      exact (real_inner_comm (gradient f (γ θ)) (EuclideanSpace.rotQuarterFinTwoₗᵢ (γ θ))).symm
    have hcont_gγ : Continuous (fun θ : ℝ ↦ g (γ θ)) := hgc.comp (continuous_circleMap 0 r)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv_comp θ)
      (hcont_gγ.intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : γ (2 * Real.pi) = γ 0 := by simp [γ, circleMap]
    rw [h2pi, sub_self]
  simp_rw [smul_eq_mul, hinner, mul_zero, intervalIntegral.integral_zero]

/-- For every angular velocity `Ω : ℝ`, the Rankine vortex `(Ω, rankineStreamFn Ω, 1_{B(0, 1)})`
is a steady rotating weak solution to the planar Euler equations (`R = ⊤`). -/
theorem rankineVortexWeakSol (Ω : ℝ) :
    IsSteadyRotatingEulerWeakSol ⊤ Ω (rankineStreamFn Ω)
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ 1)) := by
  rw [isSteadyRotatingEulerWeakSol_top_iff]
  refine ⟨contDiff_rankineStreamFn Ω, ?_, ?_, ?_, ?_⟩
  · exact (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)).integrable_indicator
      Metric.isOpen_ball.measurableSet
  · refine memLp_top_of_bound
      ((measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable) 1
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hy]
  · filter_upwards with x
    rw [gradient_rankineStreamFn Ω x]
    have hint : ∫ y : EuclideanSpace ℝ (Fin 2),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ)) y •
          EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          EuclideanSpace.rotQuarterFinTwoₗᵢ (biotSavartKernel ⊤ x y) := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; ext y; by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [hy]
    rw [hint, integral_ball_zero_one_biotSavartKernel_top_perp]
    by_cases hx : ‖x‖ ≤ 1 <;> simp only [hx, ↓reduceIte] <;> module
  · intro f hf _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1)
      fun y hy ↦ by simp [hy]]
    have hcongr : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ)) y *
          ⟪perpGrad2D (rankineStreamFn Ω) y, gradient f y⟫_ℝ =
        (1 / 2 - Ω) * ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ y, gradient f y⟫_ℝ := fun y hy ↦ by
      have hyn : ‖y‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le
      rw [Set.indicator_of_mem hy, one_mul, perpGrad2D_def, gradient_rankineStreamFn]
      simp only [hyn, ↓reduceIte, map_smul, inner_smul_left, conj_trivial]
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hcongr,
      integral_const_mul, integral_ball_zero_one_inner_rotQuarter_gradient_eq_zero hf, mul_zero]

end RankineVortices

/-! ### 7. Admissible Steady Rotating Vortex Patches -/
section AdmissiblePatches

/-- Definition of an admissible (nondegenerate) steady rotating vortex patch tuple
`(Ψ, Ω, c, U_tilde, m)`:
1. `m ≥ 1` and `U_tilde` is a nonempty, open, bounded, simply connected planar domain with `m`-fold
   dihedral symmetry and $C^{1,1}$ boundary;
2. `Ψ ∈ C^{1,1}_{loc}(ℝ²)` vanishes on `Σ = ∂U_tilde` with strictly positive outward normal
   derivative `min_Σ (ν · ∇Ψ) > 0`;
3. `Ψ(x) = (N * 1_{U_tilde})(x) - (Ω / 2)‖x‖² - c` everywhere on `ℝ²`;
4. The linearized boundary operator `φ ↦ φ + ∫_Σ N(x - y) (φ(y)/(ν(y)·∇Ψ(y))) dℋ¹(y)` has
   trivial kernel among continuous `m`-fold dihedral-symmetric functions on `Σ`. -/
structure IsAdmissibleRotatingVortexPatch (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Ω c : ℝ) (U_tilde : Set (EuclideanSpace ℝ (Fin 2))) (m : ℕ) : Prop where
  m_pos : 0 < m
  locally_c11_stream : LocallyContDiffHolderOn 1 1 Ψ Set.univ
  nonempty_domain : U_tilde.Nonempty
  isOpen_domain : IsOpen U_tilde
  isBounded_domain : Bornology.IsBounded U_tilde
  simplyConnected_domain : SimplyConnectedSpace ↥U_tilde
  dihedral_domain : HasDihedralSymmetry m U_tilde
  boundary_c11 : ∃ r₀ M : ℝ, HasCkHolderDefiningBoundary 1 1 r₀ M U_tilde
  zero_on_boundary : ∀ x ∈ frontier U_tilde, Ψ x = 0
  normal_deriv_pos : ∃ μ : ℝ, 0 < μ ∧
    ∀ x ∈ frontier U_tilde, μ ≤ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ
  stream_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
    Ψ x = diskPoissonOpOn 0 U_tilde (fun _ ↦ 1) x - (Ω / 2) * ‖x‖ ^ 2 - c
  nondegenerate : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContinuousOn φ (frontier U_tilde) →
    IsDihedralSymmetricFunOn m (frontier U_tilde) φ →
    (∀ x ∈ frontier U_tilde,
      φ x + ∫ y in frontier U_tilde,
        planarNewtonianKernelPos (x - y) *
          (φ y / ⟪boundaryOuterNormal U_tilde y, gradient Ψ y⟫_ℝ)
        ∂(Measure.hausdorffMeasure 1) = 0) →
    ∀ x ∈ frontier U_tilde, φ x = 0

/-- Expanded equivalence for `IsAdmissibleRotatingVortexPatch`. -/
theorem isAdmissibleRotatingVortexPatch_iff {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} :
    IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m ↔
      0 < m ∧
      LocallyContDiffHolderOn 1 1 Ψ Set.univ ∧
      U_tilde.Nonempty ∧
      IsOpen U_tilde ∧
      Bornology.IsBounded U_tilde ∧
      SimplyConnectedSpace ↥U_tilde ∧
      HasDihedralSymmetry m U_tilde ∧
      (∃ r₀ M : ℝ, HasCkHolderDefiningBoundary 1 1 r₀ M U_tilde) ∧
      (∀ x ∈ frontier U_tilde, Ψ x = 0) ∧
      (∃ μ : ℝ, 0 < μ ∧
        ∀ x ∈ frontier U_tilde, μ ≤ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        Ψ x = diskPoissonOpOn 0 U_tilde (fun _ ↦ 1) x - (Ω / 2) * ‖x‖ ^ 2 - c) ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn φ (frontier U_tilde) →
        IsDihedralSymmetricFunOn m (frontier U_tilde) φ →
        (∀ x ∈ frontier U_tilde,
          φ x + ∫ y in frontier U_tilde,
            planarNewtonianKernelPos (x - y) *
              (φ y / ⟪boundaryOuterNormal U_tilde y, gradient Ψ y⟫_ℝ)
            ∂(Measure.hausdorffMeasure 1) = 0) →
        ∀ x ∈ frontier U_tilde, φ x = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
     h.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- An admissible stream function belongs to `C¹(ℝ²)`. -/
theorem IsAdmissibleRotatingVortexPatch.contDiff_stream
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    ContDiff ℝ 1 Ψ := by
  have hfd := (locallyContDiffHolderOn_succ_iff_fderiv isOpen_univ).mp h.locally_c11_stream
  have hcont := (locallyContDiffHolderOn_zero_iff).mp hfd.2
  rw [contDiff_one_iff_fderiv]
  exact ⟨differentiableOn_univ.mp hfd.1, continuousOn_univ.mp hcont.1⟩

/-- Continuity of `gradient Ψ` on `ℝ²` for an admissible stream function `Ψ`. -/
theorem IsAdmissibleRotatingVortexPatch.continuous_gradient_stream
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    Continuous (gradient Ψ) :=
  h.contDiff_stream.continuous_gradient (by simp)

/-- `HasSmoothBoundary 1 U_tilde` for an admissible patch domain `U_tilde`. -/
theorem IsAdmissibleRotatingVortexPatch.hasSmoothBoundary
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    HasSmoothBoundary 1 U_tilde := by
  obtain ⟨r₀, M, hbd⟩ := h.boundary_c11
  exact_mod_cast hasSmoothBoundary_of_hasCkHolderDefiningBoundary hbd

/-- Compactness of the boundary `Σ = frontier U_tilde` of an admissible patch. -/
theorem IsAdmissibleRotatingVortexPatch.isCompact_frontier
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    IsCompact (frontier U_tilde) :=
  isCompact_frontier_of_isBounded h.isBounded_domain

/-- Nonemptiness of the boundary `Σ = frontier U_tilde` of an admissible patch. -/
theorem IsAdmissibleRotatingVortexPatch.nonempty_frontier
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    (frontier U_tilde).Nonempty :=
  nonempty_frontier_of_isOpen_isBounded h.isOpen_domain h.isBounded_domain h.nonempty_domain

/-- Continuity of the canonical outward unit normal on `frontier U_tilde`. -/
theorem IsAdmissibleRotatingVortexPatch.continuousOn_boundaryOuterNormal
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    ContinuousOn (boundaryOuterNormal U_tilde) (frontier U_tilde) := by
  obtain ⟨r₀, M, hbd⟩ := h.boundary_c11
  exact continuousOn_boundaryOuterNormal_of_hasCkHolderDefiningBoundary hbd

/-- Continuity of `x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ` along
`frontier U_tilde`. -/
theorem IsAdmissibleRotatingVortexPatch.continuousOn_normalDeriv
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    ContinuousOn (fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) (frontier U_tilde) :=
  h.continuousOn_boundaryOuterNormal.inner h.continuous_gradient_stream.continuousOn

/-- Equivalence between `∃ μ > 0, ∀ x ∈ Σ, μ ≤ ν(x)·∇Ψ(x)` and `0 < sInf ((ν·∇Ψ) '' Σ)`. -/
theorem IsAdmissibleRotatingVortexPatch.min_inner_pos_iff
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    (∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ frontier U_tilde, μ ≤ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) ↔
      0 < sInf ((fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) '' frontier U_tilde) := by
  have himg_ne : ((fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) ''
      frontier U_tilde).Nonempty := h.nonempty_frontier.image _
  have himg_cp : IsCompact ((fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) ''
      frontier U_tilde) := h.isCompact_frontier.image_of_continuousOn h.continuousOn_normalDeriv
  obtain ⟨y, hy, hymin⟩ := himg_cp.sInf_mem himg_ne
  constructor
  · rintro ⟨μ, hμ, hle⟩
    rw [← hymin]
    exact lt_of_lt_of_le hμ (hle y hy)
  · intro hsInf
    refine ⟨sInf ((fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) '' frontier U_tilde),
      hsInf, fun x hx ↦ ?_⟩
    exact csInf_le himg_cp.bddBelow ⟨x, hx, rfl⟩

/-- Positivity of the boundary minimum `sInf ((ν · ∇Ψ) '' frontier U_tilde)`. -/
theorem IsAdmissibleRotatingVortexPatch.sInf_normalDeriv_pos
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    0 < sInf ((fun x ↦ ⟪boundaryOuterNormal U_tilde x, gradient Ψ x⟫_ℝ) '' frontier U_tilde) :=
  h.min_inner_pos_iff.mp h.normal_deriv_pos

/-- Automatic `m`-fold dihedral symmetry of the stream function `Ψ` of any admissible patch. -/
theorem IsAdmissibleRotatingVortexPatch.isDihedralSymmetricFun_stream
    {Ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω c : ℝ} {U_tilde : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} (h : IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde m) :
    IsDihedralSymmetricFun m Ψ := by
  have hpoiss : IsDihedralSymmetricFun m (diskPoissonOpOn 0 U_tilde (fun _ ↦ 1)) :=
    isDihedralSymmetricFun_diskPoissonOpOn h.isOpen_domain.nullMeasurableSet h.dihedral_domain
      (isDihedralSymmetricFunOn_iff.mpr fun _ _ ↦ ⟨rfl, rfl⟩)
  have hrad : IsDihedralSymmetricFun m (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Ω / 2) * ‖x‖ ^ 2) :=
    isDihedralSymmetricFun_of_norm_eq (fun _ _ hxy ↦ by simp [hxy]) m
  rw [isDihedralSymmetricFun_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [h.stream_eq, h.stream_eq, hpoiss.reflectAxis1_eq x, hrad.reflectAxis1_eq x]
  · rw [h.stream_eq, h.stream_eq, hpoiss.rot_eq x, hrad.rot_eq x]

/-- Non-degenerate positive witness for `IsSteadyRotatingEulerWeakSol`: the unit-disk Rankine
vortex at angular velocity `Ω = 0`. -/
theorem exists_isSteadyRotatingEulerWeakSol_witness :
    ∃ (Ω : ℝ) (Ψ ω : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSteadyRotatingEulerWeakSol ⊤ Ω Ψ ω ∧ ω ≠ 0 := by
  refine ⟨0, rankineStreamFn 0,
    Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ 1),
    rankineVortexWeakSol 0, ?_⟩
  intro hzero
  have h1 : (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ))) 0 =
    1 :=
    Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one) _
  rw [hzero] at h1
  norm_num at h1

/-- Negative witness for `IsSteadyRotatingEulerWeakSol`: non-positive radius `R = 0` violates
`IsSteadyRotatingEulerWeakSol`. -/
theorem not_isSteadyRotatingEulerWeakSol_zero_radius
    (Ω : ℝ) (Ψ ω : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ¬ IsSteadyRotatingEulerWeakSol (0 : WithTop ℝ) Ω Ψ ω := by
  intro h
  exact lt_irrefl (0 : WithTop ℝ) h.radius_pos

/-- Negative witness for `IsAdmissibleRotatingVortexPatch`: a non-positive symmetry fold `m = 0`
cannot form an admissible patch. -/
theorem not_isAdmissibleRotatingVortexPatch_zero_fold
    (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω c : ℝ) (U_tilde : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsAdmissibleRotatingVortexPatch Ψ Ω c U_tilde 0 := by
  intro h
  exact Nat.lt_irrefl 0 h.m_pos

/-- Negative witness for `IsAdmissibleRotatingVortexPatch`: a radial Rankine vortex at `Ω = 1`
has outward normal derivative `-1/2 < 0` on `∂B(0, 1)` and hence fails admissibility for every `c`
and `m`. -/
theorem not_isAdmissibleRotatingVortexPatch_rankine_one
    (c : ℝ) (m : ℕ) :
    ¬ IsAdmissibleRotatingVortexPatch (rankineStreamFn 1) 1 c
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) m := by
  intro h
  obtain ⟨μ, hμ, hle⟩ := h.normal_deriv_pos
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_fr : x₀ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]
    exact hx₀_norm
  have hnu : boundaryOuterNormal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) x₀ = x₀ := by
    rw [boundaryOuterNormal_ball (0 : EuclideanSpace ℝ (Fin 2)) one_pos hx₀_fr]
    simp [x₀]
  have hgrad : gradient (rankineStreamFn 1) x₀ = (-(1 / 2 : ℝ)) • x₀ := by
    rw [gradient_rankineStreamFn 1 x₀]
    simp only [hx₀_norm.le, ↓reduceIte]
    norm_num
  have hμle := hle x₀ hx₀_fr
  rw [hnu, hgrad, inner_smul_right, real_inner_self_eq_norm_sq, hx₀_norm] at hμle
  linarith

end AdmissiblePatches

end PlanarEuler
end
