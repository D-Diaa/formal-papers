/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
public import PaperLib.Geometry.Group.AcylindricalBoundary
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local

import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Radial Collar Flows, Ball-Exterior Deformation Retractions, and Boundary Stabilizers

This module bridges radial collar flows on `TauCeti.EuclideanHalfSpace.normalRay` and
`TauCeti.ballExterior` (`TauCeti.Geometry.Manifold.Boundary.Collar.Local`,
`TauCeti.Geometry.Manifold.Boundary.BallExterior`, `TauCeti.Analysis.Normed.Module.Ball.Retraction`)
with strong deformation retracts (`TauCeti.IsStrongDeformationRetract` in
`PaperLib.AlgebraicTopology.Homotopy.MappingTelescope`) and isometric group actions on Gromov
boundaries (`PaperLib.MulAction.IsNonelementary`,
`PaperLib.MulAction.boundaryPointwiseStabilizer`,
`PaperLib.MulAction.limitSetPointwiseStabilizer` in
`PaperLib.Geometry.Group.AcylindricalBoundary`):

1. **Radial collar flows and strong deformation retractions**: defines the contraction flow
   `normalRayFlow` and retraction homotopy `normalRayRetractHomotopy` on `EuclideanHalfSpace 1`
   and `normalIioOpens ε`, the radial exterior flow `ballExteriorRadialFlow` and homotopy
   `ballExteriorRetractHomotopy` via `TauCeti.radialRetraction`, proves
   `ballExterior_radialDeformationRetract_sphere`, its homeomorphic and bicollar-shell extensions,
   homotopy equivalence `ballExterior_radialHomotopyEquiv_sphere`, and equivariance with
   `LinearIsometryEquiv.unitSphereDiffHom`.
2. **Boundary action, normality, monotonicity, and stabilizers**: constructs the boundary action
   homomorphism `gromovBoundaryActionHom`, proves `boundaryPointwiseStabilizer_normalSubgroup` and
   `limitSetStabilizer_contains_boundaryStabilizer`, proves basepoint invariance via
   `Metric.gromovBoundaryChangeBasepoint` and subgroup monotonicity for
   `PaperLib.MulAction.IsNonelementary` and pointwise stabilizers, defines subset stabilizers
   `boundarySubsetStabilizer`, and combines coboundedness and acylindricity to establish
   finiteness and maximal finite normality.
3. **Non-vacuity and sharpness witnesses**: concrete realizations on `EuclideanSpace ℝ (Fin 2)` and
   `Equiv.Perm (Fin 2)` acting isometrically on `ℝ`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff ContinuousMap

namespace Topology.HalfSpaceBicollarOrientInterop

/-! ### 1. Radial Flows & Strong Deformation Retractions on Normal Collars and Ball Exteriors -/

section RadialFlowAndRetraction

open scoped unitInterval

/-- Radial contraction flow along `TauCeti.EuclideanHalfSpace.normalRay` scaling the normal
coordinate by `Real.exp (-t)`. -/
def normalRayFlow (t : ℝ) (y : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  TauCeti.EuclideanHalfSpace.normalRay (Real.exp (-t) * y.1 0)

/-- Explicit defining formula for `normalRayFlow`. -/
theorem normalRayFlow_def (t : ℝ) (y : EuclideanHalfSpace 1) :
    normalRayFlow t y = TauCeti.EuclideanHalfSpace.normalRay (Real.exp (-t) * y.1 0) := (rfl)

/-- Normal coordinate evaluation of `normalRayFlow`. -/
@[simp, grind =]
theorem normalRayFlow_coe_apply (t : ℝ) (y : EuclideanHalfSpace 1) :
    (normalRayFlow t y).1 0 = Real.exp (-t) * y.1 0 := by
  rw [normalRayFlow_def, TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
    max_eq_left (mul_nonneg (Real.exp_pos (-t)).le y.2)]

/-- At time `t = 0`, `normalRayFlow` is the identity on `EuclideanHalfSpace 1`. -/
@[simp]
theorem normalRayFlow_zero (y : EuclideanHalfSpace 1) : normalRayFlow 0 y = y := by
  rw [normalRayFlow_def, neg_zero, Real.exp_zero, one_mul,
    TauCeti.EuclideanHalfSpace.normalRay_normalCoord]

/-- `normalRayFlow` preserves the boundary of `EuclideanHalfSpace 1` at all times. -/
theorem normalRayFlow_of_mem_boundary (t : ℝ) {y : EuclideanHalfSpace 1}
    (hy : y ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1)) :
    normalRayFlow t y = y := by
  have hy0 : y.1 0 = 0 := by
    rwa [TauCeti.boundary_euclideanHalfSpace 0] at hy
  rw [normalRayFlow_def, hy0, mul_zero, TauCeti.EuclideanHalfSpace.normalRay_zero]
  exact (TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr hy0).symm

/-- For nonnegative flow time `0 ≤ t` and `ε > 0`, `normalRayFlow t` preserves `normalIio ε`. -/
theorem normalRayFlow_mem_normalIio {ε t : ℝ} (ht : 0 ≤ t) {y : EuclideanHalfSpace 1}
    (hy : y ∈ TauCeti.EuclideanHalfSpace.normalIio ε) :
    normalRayFlow t y ∈ TauCeti.EuclideanHalfSpace.normalIio ε := by
  rw [TauCeti.EuclideanHalfSpace.mem_normalIio, normalRayFlow_coe_apply]
  rw [TauCeti.EuclideanHalfSpace.mem_normalIio] at hy
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact lt_of_le_of_lt (mul_le_of_le_one_left y.2 hexp) hy

/-- As `t → +∞`, `normalRayFlow t y` converges to the origin `0 ∈ EuclideanHalfSpace 1`. -/
theorem tendsto_normalRayFlow_atTop (y : EuclideanHalfSpace 1) :
    Tendsto (fun t : ℝ ↦ normalRayFlow t y) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t : ℝ ↦ Real.exp (-t) * y.1 0) atTop (𝓝 (0 * y.1 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (y.1 0)
  rw [zero_mul] at hmul
  have hcont := TauCeti.EuclideanHalfSpace.continuous_normalRay.continuousAt.tendsto.comp hmul
  simpa only [Function.comp_def, normalRayFlow_def, TauCeti.EuclideanHalfSpace.normalRay_zero]
    using hcont

/-- Straight-line retraction homotopy on `EuclideanHalfSpace 1` collapsing the normal coordinate to
the boundary `0`. -/
def normalRayRetractHomotopy : C(I × EuclideanHalfSpace 1, EuclideanHalfSpace 1) where
  toFun p := TauCeti.EuclideanHalfSpace.normalRay ((1 - (p.1 : ℝ)) * p.2.1 0)
  continuous_toFun := by
    refine TauCeti.EuclideanHalfSpace.continuous_normalRay.comp ?_
    have h1 : Continuous (fun p : I × EuclideanHalfSpace 1 ↦ 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous (fun p : I × EuclideanHalfSpace 1 ↦ p.2.1 0) := by
      have hy : Continuous (fun y : EuclideanHalfSpace 1 ↦ y.1 0) := by fun_prop
      exact hy.comp continuous_snd
    exact h1.mul h2

/-- Evaluation of `normalRayRetractHomotopy`. -/
@[simp, grind =]
theorem normalRayRetractHomotopy_apply (s : I) (y : EuclideanHalfSpace 1) :
    normalRayRetractHomotopy (s, y) =
      TauCeti.EuclideanHalfSpace.normalRay ((1 - (s : ℝ)) * y.1 0) := (rfl)

/-- The boundary `{0}` is a strong deformation retract of `EuclideanHalfSpace 1`. -/
theorem isStrongDeformationRetract_boundary_halfSpace1 :
    TauCeti.IsStrongDeformationRetract
      ((𝓡∂ 1).boundary (EuclideanHalfSpace 1)) := by
  rw [TauCeti.isStrongDeformationRetract_iff_exists_homotopy]
  refine ⟨normalRayRetractHomotopy, ?_, ?_, ?_⟩
  · intro y
    simp [TauCeti.EuclideanHalfSpace.normalRay_normalCoord]
  · intro y
    simp [TauCeti.boundary_euclideanHalfSpace 0]
  · intro t y hy
    have hy0 : y.1 0 = 0 := by rwa [TauCeti.boundary_euclideanHalfSpace 0] at hy
    rw [normalRayRetractHomotopy_apply, hy0, mul_zero, TauCeti.EuclideanHalfSpace.normalRay_zero]
    exact (TauCeti.EuclideanHalfSpace.eq_zero_iff.mpr hy0).symm

/-- For every `ε > 0`, the origin singleton `{normalIioOpensZero hε}` is a strong deformation
retract of the open normal collar `normalIioOpens ε`. -/
theorem isStrongDeformationRetract_zero_normalIioOpens {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsStrongDeformationRetract
      ({TauCeti.EuclideanHalfSpace.normalIioOpensZero hε} :
        Set (TauCeti.EuclideanHalfSpace.normalIioOpens ε)) := by
  rw [TauCeti.isStrongDeformationRetract_iff_exists_homotopy]
  have hmem : ∀ p : I × TauCeti.EuclideanHalfSpace.normalIioOpens ε,
      normalRayRetractHomotopy (p.1, p.2.1) ∈ TauCeti.EuclideanHalfSpace.normalIioOpens ε := by
    intro ⟨s, y⟩
    rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens, normalRayRetractHomotopy_apply,
      TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
      max_eq_left (mul_nonneg (sub_nonneg.mpr s.2.2) y.1.2)]
    have hy : y.1.1 0 < ε := TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp y.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left y.1.2 (sub_le_self _ s.2.1)) hy
  refine ⟨⟨fun p ↦ ⟨normalRayRetractHomotopy (p.1, p.2.1), hmem p⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine (normalRayRetractHomotopy.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · intro y
    apply Subtype.ext
    simp [TauCeti.EuclideanHalfSpace.normalRay_normalCoord]
  · intro y
    rw [Set.mem_singleton_iff]
    apply Subtype.ext
    simp
  · intro s y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    apply Subtype.ext
    simp

/-- Radial contraction flow on a normed space `E` shrinking every exterior point exponentially
toward `TauCeti.radialRetraction r`. -/
def ballExteriorRadialFlow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r t : ℝ) (x : E) : E :=
  Real.exp (-t) • x + (1 - Real.exp (-t)) • TauCeti.radialRetraction r x

/-- Explicit defining formula for `ballExteriorRadialFlow`. -/
theorem ballExteriorRadialFlow_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r t : ℝ) (x : E) :
    ballExteriorRadialFlow r t x =
      Real.exp (-t) • x + (1 - Real.exp (-t)) • TauCeti.radialRetraction r x := (rfl)

/-- At `t = 0`, `ballExteriorRadialFlow` is the identity. -/
@[simp]
theorem ballExteriorRadialFlow_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : E) :
    ballExteriorRadialFlow r 0 x = x := by
  simp [ballExteriorRadialFlow_def]

/-- Inside the closed ball `‖x‖ ≤ r`, `ballExteriorRadialFlow` fixes `x`. -/
theorem ballExteriorRadialFlow_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (t : ℝ) {x : E} (hx : ‖x‖ ≤ r) :
    ballExteriorRadialFlow r t x = x := by
  rw [ballExteriorRadialFlow_def, TauCeti.radialRetraction_of_norm_le hx, ← add_smul,
    add_sub_cancel, one_smul]

/-- Explicit exterior formula: when `r ≤ ‖x‖`, `ballExteriorRadialFlow r t x` lies along the ray
through `x` with convex combination of `1` and `r / ‖x‖`. -/
theorem ballExteriorRadialFlow_of_le_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (t : ℝ) {x : E} (hx : r ≤ ‖x‖) :
    ballExteriorRadialFlow r t x =
      (Real.exp (-t) + (1 - Real.exp (-t)) * (r / ‖x‖)) • x := by
  rw [ballExteriorRadialFlow_def, TauCeti.radialRetraction_of_le_norm hx, smul_smul, ← add_smul]

/-- For `r > 0` and `t ≥ 0`, `ballExteriorRadialFlow r t` preserves the exterior
`TauCeti.ballExterior (id : E → E) r`. -/
theorem ballExteriorRadialFlow_mem_ballExterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {x : E}
    (hx : x ∈ TauCeti.ballExterior (id : E → E) r) :
    ballExteriorRadialFlow r t x ∈ TauCeti.ballExterior (id : E → E) r := by
  rw [TauCeti.ballExterior_id, Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hx ⊢
  rw [ballExteriorRadialFlow_of_le_norm t hx]
  have hexp0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hnx : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hcoeff : 0 ≤ Real.exp (-t) + (1 - Real.exp (-t)) * (r / ‖x‖) := by positivity
  rw [norm_smul, Real.norm_of_nonneg hcoeff, add_mul, mul_assoc, div_mul_cancel₀ _ hnx.ne']
  nlinarith

/-- As `t → +∞`, `ballExteriorRadialFlow r t x` converges to `TauCeti.radialRetraction r x`. -/
theorem tendsto_ballExteriorRadialFlow_atTop {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (r : ℝ) (x : E) :
    Tendsto (fun t : ℝ ↦ ballExteriorRadialFlow r t x) atTop (𝓝 (TauCeti.radialRetraction r x))
      := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t) • x) atTop (𝓝 ((0 : ℝ) • x)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x
  have h2 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) • TauCeti.radialRetraction r x) atTop
      (𝓝 ((1 - (0 : ℝ)) • TauCeti.radialRetraction r x)) :=
    (tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero).smul_const _
  simpa only [ballExteriorRadialFlow_def, zero_smul, sub_zero, one_smul, zero_add] using h1.add h2

/-- Evaluation of `ballExteriorRadialFlow r t` on the outer sphere bicollar `sphereBicollar id r`:
for `0 ≤ a`, it rescales along the same unit direction `u`. -/
theorem ballExteriorRadialFlow_sphereBicollar_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (t : ℝ) (u : sphere (0 : E) 1) {a : ℝ} (ha : 0 ≤ a) :
    ballExteriorRadialFlow r t (TauCeti.sphereBicollar (id : E → E) r (u, a)) =
      (r * (Real.exp (-t) * Real.exp a + (1 - Real.exp (-t)))) • (u : E) := by
  have hle : r ≤ ‖TauCeti.sphereBicollar (id : E → E) r (u, a)‖ := by
    rw [TauCeti.sphereBicollar_apply, id_eq, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (mul_pos hr (Real.exp_pos a)).le]
    exact le_mul_of_one_le_right hr.le (Real.one_le_exp_iff.mpr ha)
  rw [ballExteriorRadialFlow_of_le_norm t hle, TauCeti.sphereBicollar_apply, id_eq, norm_smul,
    norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (mul_pos hr (Real.exp_pos a)).le,
    smul_smul]
  congr 1
  have hpos : 0 < r * Real.exp a := mul_pos hr (Real.exp_pos a)
  field_simp [hr.ne', (Real.exp_pos a).ne']

/-- Equivariance of `ballExteriorRadialFlow` under any linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] E`. -/
theorem ballExteriorRadialFlow_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E) (r t : ℝ) (x : E) :
    e (ballExteriorRadialFlow r t x) = ballExteriorRadialFlow r t (e x) := by
  simp only [ballExteriorRadialFlow_def, map_add, map_smul, TauCeti.radialRetraction_def,
    e.norm_map]

/-- Equivariance of `TauCeti.sphereBicollar (id : E → E) r` under
`LinearIsometryEquiv.unitSphereDiffHom`. -/
theorem sphereBicollar_unitSphereDiffHom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω) (e : E ≃ₗᵢ[ℝ] E) (r : ℝ)
    (u : sphere (0 : E) 1) (t : ℝ) :
    TauCeti.sphereBicollar (id : E → E) r
        (LinearIsometryEquiv.unitSphereDiffHom (E := E) (n := n) k e u, t) =
      e (TauCeti.sphereBicollar (id : E → E) r (u, t)) := by
  simp [TauCeti.sphereBicollar_apply, LinearIsometryEquiv.unitSphereDiffHom_apply,
    LinearIsometryEquiv.coe_unitSphereDiffeomorph_apply, map_smul]

/-- Continuous straight-line homotopy on `E` from the identity to `TauCeti.radialRetraction r`. -/
def ballExteriorRetractHomotopy {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) : C(I × E, E) where
  toFun p := (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • TauCeti.radialRetraction r p.2
  continuous_toFun := by
    have hs1 : Continuous (fun p : I × E ↦ 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hs2 : Continuous (fun p : I × E ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hret : Continuous (TauCeti.radialRetraction (E := E) r) :=
      (TauCeti.lipschitzWith_radialRetraction hr).continuous
    exact (hs1.smul continuous_snd).add (hs2.smul (hret.comp continuous_snd))

/-- Evaluation of `ballExteriorRetractHomotopy`. -/
@[simp, grind =]
theorem ballExteriorRetractHomotopy_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (s : I) (x : E) :
    ballExteriorRetractHomotopy hr (s, x) =
      (1 - (s : ℝ)) • x + (s : ℝ) • TauCeti.radialRetraction r x := (rfl)

/-- For `r > 0`, `ballExteriorRetractHomotopy` leaves `TauCeti.ballExterior (id : E → E) r`
invariant for all `s ∈ I`. -/
theorem ballExteriorRetractHomotopy_mem_ballExterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (s : I) {x : E}
    (hx : x ∈ TauCeti.ballExterior (id : E → E) r) :
    ballExteriorRetractHomotopy hr.le (s, x) ∈ TauCeti.ballExterior (id : E → E) r := by
  rw [TauCeti.ballExterior_id, Set.mem_compl_iff, mem_ball_zero_iff, not_lt] at hx ⊢
  rw [ballExteriorRetractHomotopy_apply, TauCeti.radialRetraction_of_le_norm hx, smul_smul,
    ← add_smul]
  have hnx : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hcoeff : 0 ≤ (1 - (s : ℝ)) + (s : ℝ) * (r / ‖x‖) := by
    have := s.2.1
    have := s.2.2
    positivity
  rw [norm_smul, Real.norm_of_nonneg hcoeff, add_mul, mul_assoc, div_mul_cancel₀ _ hnx.ne']
  nlinarith [s.2.1, s.2.2, hx]

/-- **Radial strong deformation retraction of the Euclidean ball exterior**: for any normed space
`E` and `r > 0`, the bounding sphere `sphere (0 : E) r` is a strong deformation retract of
`TauCeti.ballExterior (id : E → E) r`. -/
theorem ballExterior_radialDeformationRetract_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    TauCeti.IsStrongDeformationRetract
      (Subtype.val ⁻¹' (sphere (0 : E) r) : Set (TauCeti.ballExterior (id : E → E) r)) := by
  rw [TauCeti.isStrongDeformationRetract_iff_exists_homotopy]
  refine ⟨⟨fun p ↦ ⟨ballExteriorRetractHomotopy hr.le (p.1, p.2.1),
      ballExteriorRetractHomotopy_mem_ballExterior hr p.1 p.2.2⟩,
    ((ballExteriorRetractHomotopy hr.le).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    simp
  · intro x
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
    have hx : r ≤ ‖(x : E)‖ := by
      simpa [TauCeti.mem_ballExterior, TauCeti.ballExterior_id] using x.2
    simp [TauCeti.norm_radialRetraction hr.le (x : E), hx]
  · intro s x hx
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm] at hx
    apply Subtype.ext
    simp [TauCeti.radialRetraction_of_norm_le hx.le, ← add_smul]

/-- The sphere `sphere (0 : E) r` is homotopy equivalent to
`TauCeti.ballExterior (id : E → E) r`. -/
theorem ballExterior_radialHomotopyEquiv_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) :
    Nonempty ((Subtype.val ⁻¹' (sphere (0 : E) r) :
      Set (TauCeti.ballExterior (id : E → E) r)) ≃ₕ TauCeti.ballExterior (id : E → E) r) :=
  (ballExterior_radialDeformationRetract_sphere hr).nonempty_homotopyEquiv

/-- Transporting along any homeomorphism `φ : E ≃ₜ X`, `φ '' sphere (0 : E) r` is a strong
deformation retract of `TauCeti.ballExterior φ r`. -/
theorem ballExterior_homeomorph_radialDeformationRetract_sphere {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] (φ : E ≃ₜ X)
    {r : ℝ} (hr : 0 < r) :
    TauCeti.IsStrongDeformationRetract
      (Subtype.val ⁻¹' (φ '' sphere (0 : E) r) : Set (TauCeti.ballExterior φ r)) := by
  rw [TauCeti.isStrongDeformationRetract_iff_exists_homotopy]
  have hmem : ∀ p : I × TauCeti.ballExterior φ r,
      φ (ballExteriorRetractHomotopy hr.le (p.1, φ.symm p.2.1)) ∈ TauCeti.ballExterior φ r := by
    intro ⟨s, x⟩
    have hx_id : φ.symm (x : X) ∈ TauCeti.ballExterior (id : E → E) r := by
      have hx := x.2
      rw [TauCeti.mem_ballExterior] at hx ⊢
      intro hmem'
      apply hx
      rcases hmem' with ⟨y, hy, hy_eq⟩
      exact ⟨y, hy, (φ.symm_apply_eq.mp hy_eq.symm).symm⟩
    have hres := ballExteriorRetractHomotopy_mem_ballExterior hr s hx_id
    rw [TauCeti.mem_ballExterior] at hres ⊢
    intro hbad
    apply hres
    rcases hbad with ⟨y, hy, hy_eq⟩
    exact ⟨y, hy, φ.injective hy_eq⟩
  refine ⟨⟨fun p ↦ ⟨φ (ballExteriorRetractHomotopy hr.le (p.1, φ.symm p.2.1)), hmem p⟩,
    (φ.continuous.comp ((ballExteriorRetractHomotopy hr.le).continuous.comp
      (continuous_fst.prodMk (φ.continuous_symm.comp
        (continuous_subtype_val.comp continuous_snd))))).subtype_mk _⟩,
    ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    simp
  · intro x
    rw [Set.mem_preimage]
    refine ⟨TauCeti.radialRetraction r (φ.symm (x : X)), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, TauCeti.norm_radialRetraction hr.le]
      have hx : r ≤ ‖φ.symm (x : X)‖ := by
        have hx' := x.2
        rw [TauCeti.mem_ballExterior] at hx'
        by_contra hlt
        push Not at hlt
        exact hx' ⟨φ.symm (x : X), mem_ball_zero_iff.mpr hlt, φ.apply_symm_apply _⟩
      exact min_eq_right hx
    · simp
  · intro s x hx
    rw [Set.mem_preimage] at hx
    rcases hx with ⟨y, hy, hy_eq⟩
    apply Subtype.ext
    have hsymm : φ.symm (x : X) = y := φ.symm_apply_eq.mpr hy_eq.symm
    have hnorm : ‖y‖ = r := mem_sphere_zero_iff_norm.mp hy
    simp [hsymm, TauCeti.radialRetraction_of_norm_le hnorm.le, ← add_smul, hy_eq]

/-- For every open embedding `φ : E → X` and `r > 0`, the outer half-collar shell
`TauCeti.sphereBicollar φ r '' (univ ×ˢ Ici 0)` inside `TauCeti.ballExterior φ r` strongly
deformation-retracts onto the boundary sphere `φ '' sphere (0 : E) r`. -/
theorem sphereBicollar_outerHalf_deformationRetract {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {φ : E → X} (hφ : IsOpenEmbedding φ)
    {r : ℝ} (hr : 0 < r) :
    let S := TauCeti.sphereBicollar φ r '' (Set.univ ×ˢ Set.Ici (0 : ℝ))
    TauCeti.IsStrongDeformationRetract (Subtype.val ⁻¹' (φ '' sphere (0 : E) r) : Set S) := by
  intro S
  have hbic := hφ.isBicollar_sphereBicollar hr
  let e : ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)) ≃ₜ S :=
    hbic.isOpenEmbedding.isEmbedding.homeomorphImage (Set.univ ×ˢ Set.Ici (0 : ℝ))
  have hcol : ∀ (s : I) (q : ↥(Set.univ ×ˢ Set.Ici (0 : ℝ))),
      ((q.1.1, (1 - (s : ℝ)) * q.1.2) : sphere (0 : E) 1 × ℝ) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    intro s q
    exact ⟨Set.mem_univ _, mul_nonneg (sub_nonneg.mpr s.2.2) q.2.2⟩
  let H0 : I × ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)) → ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    fun p ↦ ⟨(p.2.1.1, (1 - (p.1 : ℝ)) * p.2.1.2), hcol p.1 p.2⟩
  have hH0 : Continuous H0 := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  let H : C(I × S, S) :=
    ⟨fun p ↦ e (H0 (p.1, e.symm p.2)),
      e.continuous.comp (hH0.comp (continuous_fst.prodMk (e.continuous_symm.comp continuous_snd)))⟩
  rw [TauCeti.isStrongDeformationRetract_iff_exists_homotopy]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro y
    have h0 : H0 (0, e.symm y) = e.symm y := by
      ext <;> simp [H0]
    dsimp [H]
    rw [h0, e.apply_symm_apply]
  · intro y
    rw [Set.mem_preimage]
    dsimp [H]
    have he_val : ∀ q : ↥(Set.univ ×ˢ Set.Ici (0 : ℝ)),
        (e q : X) = TauCeti.sphereBicollar φ r q.1 := fun _ ↦ rfl
    rw [he_val]
    have h1 : (H0 (1, e.symm y)).1 = ((e.symm y).1.1, (0 : ℝ)) := by
      ext <;> simp [H0]
    rw [h1, hbic.apply_zero]
    refine ⟨r • ((e.symm y).1.1 : E), ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere _, mul_one,
      Real.norm_of_nonneg hr.le]
  · intro s y hy
    rw [Set.mem_preimage] at hy
    rcases hy with ⟨v, hv, hv_eq⟩
    have hy_val : (e (e.symm y) : X) = (y : X) := congrArg Subtype.val (e.apply_symm_apply y)
    have hsp : TauCeti.sphereBicollar φ r (e.symm y).1 = (y : X) := hy_val
    have hv_norm : ‖v‖ = r := mem_sphere_zero_iff_norm.mp hv
    have ht0 : (e.symm y).1.2 = 0 := by
      have harg : (r * Real.exp (e.symm y).1.2) • ((e.symm y).1.1 : E) = v := by
        apply hφ.injective
        rw [← TauCeti.sphereBicollar_apply φ r (e.symm y).1, hsp, hv_eq]
      have hnorm : r * Real.exp (e.symm y).1.2 = r := by
        have hn := congrArg norm harg
        rw [norm_smul, norm_eq_of_mem_sphere _, mul_one,
          Real.norm_of_nonneg (mul_pos hr (Real.exp_pos _)).le, hv_norm] at hn
        exact hn
      have hexp : Real.exp (e.symm y).1.2 = 1 := mul_left_cancel₀ hr.ne' (by simpa using hnorm)
      exact Real.exp_injective (hexp.trans Real.exp_zero.symm)
    have hfix : H0 (s, e.symm y) = e.symm y := by
      apply Subtype.ext
      ext <;> simp [H0, ht0]
    dsimp [H]
    rw [hfix, e.apply_symm_apply]

end RadialFlowAndRetraction

/-! ### 2. Boundary Action Homomorphism, Normality, and Stabilizer Inclusion -/

section BoundaryActionAndStabilizers

variable (G : Type*) {X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X] [Metric.IsGromovHyperbolic X]

/-- Scoped subgroup inheritance of `IsIsometricSMul` for subgroups of `G` acting on `X`. -/
scoped instance instIsIsometricSMulSubgroup (H : Subgroup G) : IsIsometricSMul H X :=
  ⟨fun h ↦ isometry_smul X (h : G)⟩

/-- Group homomorphism realizing the isometric action of `G` on `Metric.GromovBoundary o` inside
`Equiv.Perm (Metric.GromovBoundary o)`. -/
def gromovBoundaryActionHom (o : X) : G →* Equiv.Perm (Metric.GromovBoundary o) :=
  MulAction.toPermHom G (Metric.GromovBoundary o)

/-- Explicit defining formula for `gromovBoundaryActionHom`. -/
theorem gromovBoundaryActionHom_def (o : X) :
    gromovBoundaryActionHom G o = MulAction.toPermHom G (Metric.GromovBoundary o) := (rfl)

/-- Action evaluation of `gromovBoundaryActionHom`. -/
@[simp, grind =]
theorem gromovBoundaryActionHom_apply (o : X) (g : G) (ξ : Metric.GromovBoundary o) :
    gromovBoundaryActionHom G o g ξ = g • ξ := (rfl)

/-- The kernel of `gromovBoundaryActionHom G o` is
`PaperLib.MulAction.boundaryPointwiseStabilizer G o`. -/
@[simp]
theorem ker_gromovBoundaryActionHom (o : X) :
    (gromovBoundaryActionHom G o).ker = PaperLib.MulAction.boundaryPointwiseStabilizer G o := by
  ext g
  simp [MonoidHom.mem_ker, Equiv.ext_iff,
    PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff]

/-- **Normality of the pointwise boundary stabilizer**:
`PaperLib.MulAction.boundaryPointwiseStabilizer G o` is a normal subgroup of `G`. -/
theorem boundaryPointwiseStabilizer_normalSubgroup (o : X) :
    (PaperLib.MulAction.boundaryPointwiseStabilizer G o).Normal := by
  rw [← ker_gromovBoundaryActionHom G o]
  infer_instance

/-- **Limit-set stabilizer contains the boundary stabilizer**: every element fixing the entire
Gromov boundary `Metric.GromovBoundary o` pointwise also fixes `MulAction.limitSet G o`
pointwise. -/
theorem limitSetStabilizer_contains_boundaryStabilizer (o : X) :
    PaperLib.MulAction.boundaryPointwiseStabilizer G o ≤
      PaperLib.MulAction.limitSetPointwiseStabilizer G o :=
  PaperLib.MulAction.boundaryPointwiseStabilizer_le_limitSetPointwiseStabilizer (G := G) o

private lemma gromovBoundaryChangeBasepoint_smul (o o' : X) (g : G)
    (ξ : Metric.GromovBoundary o) :
    Metric.gromovBoundaryChangeBasepoint o o' (g • ξ) =
      g • Metric.gromovBoundaryChangeBasepoint o o' ξ := by
  induction ξ using Metric.GromovBoundary.ind with
  | h u hu =>
    rw [MulAction.smul_gromovBoundary_mk, Metric.gromovBoundaryChangeBasepoint_mk,
      Metric.gromovBoundaryChangeBasepoint_mk, MulAction.smul_gromovBoundary_mk]

/-- Pointwise boundary stabilizers are independent of the choice of basepoint `o : X`. -/
theorem boundaryPointwiseStabilizer_basepoint_eq (o o' : X) :
    PaperLib.MulAction.boundaryPointwiseStabilizer G o =
      PaperLib.MulAction.boundaryPointwiseStabilizer G o' := by
  ext g
  simp only [PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff]
  constructor
  · intro h ξ
    have hh := h (Metric.gromovBoundaryChangeBasepoint o' o ξ)
    rw [← gromovBoundaryChangeBasepoint_smul G o' o g ξ] at hh
    have h' := congrArg (Metric.gromovBoundaryChangeBasepoint o o') hh
    simpa only [← Metric.gromovBoundaryChangeBasepoint_symm o' o,
      Homeomorph.symm_apply_apply] using h'
  · intro h ξ
    have hh := h (Metric.gromovBoundaryChangeBasepoint o o' ξ)
    rw [← gromovBoundaryChangeBasepoint_smul G o o' g ξ] at hh
    have h' := congrArg (Metric.gromovBoundaryChangeBasepoint o' o) hh
    simpa only [← Metric.gromovBoundaryChangeBasepoint_symm o o',
      Homeomorph.symm_apply_apply] using h'

private lemma gromovBoundaryChangeBasepoint_mem_limitSet {o o' : X}
    {ξ : Metric.GromovBoundary o} (hξ : ξ ∈ MulAction.limitSet G o) :
    Metric.gromovBoundaryChangeBasepoint o o' ξ ∈ MulAction.limitSet G o' := by
  obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hξ
  obtain ⟨hv, hmk⟩ := Metric.tendsto_inl_inr_iff.mp hu
  have hequiv : Metric.GromovSeqEquiv o' (fun n ↦ u n • o) (fun n ↦ u n • o') := by
    rw [Metric.gromovSeqEquiv_iff]
    intro M
    obtain ⟨N, hN⟩ := (hv.changeBasepoint o') (M + dist o o')
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have htri1 : dist o' (u n • o) ≤ dist o' (u n • o') + dist (u n • o') (u n • o) :=
      dist_triangle _ _ _
    have htri2 : dist (u m • o) (u n • o') ≤ dist (u m • o) (u n • o) + dist (u n • o) (u n • o') :=
      dist_triangle _ _ _
    have hd1 : dist (u n • o') (u n • o) = dist o' o := dist_smul (u n) o' o
    have hd2 : dist (u n • o) (u n • o') = dist o o' := dist_smul (u n) o o'
    have hmn := hN m hm n hn
    dsimp only at hmn
    rw [Metric.gromovProduct_eq] at hmn ⊢
    rw [dist_comm o' o] at hd1
    linarith
  have hv' : Metric.IsGromovSeq o' (fun n ↦ u n • o') := hequiv.isGromovSeq_right
  refine MulAction.mem_limitSet_iff_exists_seq.mpr ⟨u, ?_⟩
  have hmk_eq : Metric.GromovBoundary.mk (fun n ↦ u n • o') hv' =
      Metric.gromovBoundaryChangeBasepoint o o' ξ := by
    rw [← hmk, Metric.gromovBoundaryChangeBasepoint_mk]
    exact ((Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr hequiv).symm
  rw [← hmk_eq]
  exact Metric.tendsto_inl_mk hv'

/-- Pointwise limit-set stabilizers are independent of the choice of basepoint `o : X`. -/
theorem limitSetPointwiseStabilizer_basepoint_eq (o o' : X) :
    PaperLib.MulAction.limitSetPointwiseStabilizer G o =
      PaperLib.MulAction.limitSetPointwiseStabilizer G o' := by
  ext g
  simp only [PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff]
  constructor
  · intro h ξ hξ
    have hξ' : Metric.gromovBoundaryChangeBasepoint o' o ξ ∈ MulAction.limitSet G o :=
      gromovBoundaryChangeBasepoint_mem_limitSet G hξ
    have hh := h _ hξ'
    rw [← gromovBoundaryChangeBasepoint_smul G o' o g ξ] at hh
    have h' := congrArg (Metric.gromovBoundaryChangeBasepoint o o') hh
    simpa only [← Metric.gromovBoundaryChangeBasepoint_symm o' o,
      Homeomorph.symm_apply_apply] using h'
  · intro h ξ hξ
    have hξ' : Metric.gromovBoundaryChangeBasepoint o o' ξ ∈ MulAction.limitSet G o' :=
      gromovBoundaryChangeBasepoint_mem_limitSet G hξ
    have hh := h _ hξ'
    rw [← gromovBoundaryChangeBasepoint_smul G o o' g ξ] at hh
    have h' := congrArg (Metric.gromovBoundaryChangeBasepoint o' o) hh
    simpa only [← Metric.gromovBoundaryChangeBasepoint_symm o o',
      Homeomorph.symm_apply_apply] using h'

/-- Non-elementarity (`PaperLib.MulAction.IsNonelementary`) is invariant under change of
basepoint. -/
theorem isNonelementary_basepoint_iff (o o' : X) :
    PaperLib.MulAction.IsNonelementary G o ↔ PaperLib.MulAction.IsNonelementary G o' := by
  simp only [PaperLib.MulAction.isNonelementary_iff]
  have hinj : Function.Injective (Metric.gromovBoundaryChangeBasepoint o o') :=
    (Metric.gromovBoundaryChangeBasepoint o o').injective
  have hinj' : Function.Injective (Metric.gromovBoundaryChangeBasepoint o' o) :=
    (Metric.gromovBoundaryChangeBasepoint o' o).injective
  constructor
  · intro h
    have himg : (Metric.gromovBoundaryChangeBasepoint o o' '' MulAction.limitSet G o).Infinite :=
      h.image hinj.injOn
    refine himg.mono ?_
    rintro η ⟨ξ, hξ, rfl⟩
    exact gromovBoundaryChangeBasepoint_mem_limitSet G hξ
  · intro h
    have himg : (Metric.gromovBoundaryChangeBasepoint o' o '' MulAction.limitSet G o').Infinite :=
      h.image hinj'.injOn
    refine himg.mono ?_
    rintro ξ ⟨η, hη, rfl⟩
    exact gromovBoundaryChangeBasepoint_mem_limitSet G hη

variable {G}

omit [IsIsometricSMul G X] in
/-- Limit sets are monotone with respect to subgroup inclusion `H ≤ K`. -/
theorem limitSet_mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) (o : X) :
    MulAction.limitSet H o ⊆ MulAction.limitSet K o := by
  intro ξ hξ
  obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hξ
  exact MulAction.mem_limitSet_iff_exists_seq.mpr
    ⟨fun n ↦ ⟨(u n : G), hHK (u n).2⟩, hu⟩

omit [IsIsometricSMul G X] in
/-- Non-elementarity passes upward along subgroup inclusions `H ≤ K`. -/
theorem isNonelementary_mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) {o : X}
    (hH : PaperLib.MulAction.IsNonelementary H o) :
    PaperLib.MulAction.IsNonelementary K o :=
  hH.infinite_limitSet.mono (limitSet_mono_subgroup hHK o)

private lemma smul_gromovBoundary_subgroup (H : Subgroup G) (o : X) (h : H)
    (p : Metric.GromovBoundary o) :
    @HSMul.hSMul H (Metric.GromovBoundary o) (Metric.GromovBoundary o)
      (@instHSMul _ _
        (@MulAction.instMulActionGromovBoundary H X _ _ _
          (instIsIsometricSMulSubgroup G H) _ o).toSemigroupAction.toSMul)
      h p = (h : G) • p := by
  induction p using Metric.GromovBoundary.ind with
  | h u hu =>
    rw [@MulAction.smul_gromovBoundary_mk H X _ _ _ (instIsIsometricSMulSubgroup G H) _ o h u hu,
      @MulAction.smul_gromovBoundary_mk G X _ _ _ _ _ o (h : G) u hu]
    rfl

/-- Restricting `PaperLib.MulAction.boundaryPointwiseStabilizer G o` to a subgroup `H` equals
`PaperLib.MulAction.boundaryPointwiseStabilizer H o`. -/
theorem boundaryPointwiseStabilizer_subgroupOf (H : Subgroup G) (o : X) :
    (PaperLib.MulAction.boundaryPointwiseStabilizer G o).subgroupOf H =
      PaperLib.MulAction.boundaryPointwiseStabilizer H o := by
  ext h
  rw [Subgroup.mem_subgroupOf, PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff,
    PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff]
  simp_rw [smul_gromovBoundary_subgroup H o h]

/-- Pointwise limit-set stabilizers are antitone under subgroup restriction: if `H ≤ K`, elements
of `H` fixing `limitSet K o` pointwise fix `limitSet H o` pointwise. -/
theorem limitSetPointwiseStabilizer_mono_subgroup {H K : Subgroup G} (hHK : H ≤ K) (o : X) :
    (PaperLib.MulAction.limitSetPointwiseStabilizer K o).comap (Subgroup.inclusion hHK) ≤
      PaperLib.MulAction.limitSetPointwiseStabilizer H o := by
  intro h hh
  rw [Subgroup.mem_comap, PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff] at hh
  rw [PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff]
  intro p hp
  have hK := hh p (limitSet_mono_subgroup hHK o hp)
  rw [smul_gromovBoundary_subgroup K o (Subgroup.inclusion hHK h) p] at hK
  rwa [smul_gromovBoundary_subgroup H o h p]

variable (G) in
/-- Pointwise stabilizer in `G` of an arbitrary boundary subset
`S : Set (Metric.GromovBoundary o)`. -/
def boundarySubsetStabilizer (o : X) (S : Set (Metric.GromovBoundary o)) : Subgroup G where
  carrier := {g : G | ∀ p ∈ S, g • p = p}
  one_mem' _ _ := one_smul G _
  mul_mem' {a b} ha hb p hp := by rw [mul_smul, hb p hp, ha p hp]
  inv_mem' {a} ha p hp := by
    have h := ha p hp
    conv_lhs => rw [← h]
    exact inv_smul_smul a p

variable (G) in
/-- Explicit defining formula for `boundarySubsetStabilizer`. -/
theorem boundarySubsetStabilizer_def (o : X) (S : Set (Metric.GromovBoundary o)) :
    (boundarySubsetStabilizer G o S : Set G) = {g : G | ∀ p ∈ S, g • p = p} := (rfl)

/-- Membership criterion for `boundarySubsetStabilizer`. -/
@[simp, grind =]
theorem mem_boundarySubsetStabilizer_iff {o : X} {S : Set (Metric.GromovBoundary o)} {g : G} :
    g ∈ boundarySubsetStabilizer G o S ↔ ∀ p ∈ S, g • p = p := Iff.rfl

/-- `boundarySubsetStabilizer` is antitone in the subset `S`. -/
theorem boundarySubsetStabilizer_antitone {o : X} {S T : Set (Metric.GromovBoundary o)}
    (hST : S ⊆ T) :
    boundarySubsetStabilizer G o T ≤ boundarySubsetStabilizer G o S :=
  fun _ hg p hp ↦ hg p (hST hp)

variable (G) in
/-- Stabilizer of `Set.univ` equals `PaperLib.MulAction.boundaryPointwiseStabilizer G o`. -/
@[simp]
theorem boundarySubsetStabilizer_univ (o : X) :
    boundarySubsetStabilizer G o Set.univ =
      PaperLib.MulAction.boundaryPointwiseStabilizer G o := by
  ext g
  simp [PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff]

variable (G) in
/-- Stabilizer of `MulAction.limitSet G o` equals
`PaperLib.MulAction.limitSetPointwiseStabilizer G o`. -/
@[simp]
theorem boundarySubsetStabilizer_limitSet (o : X) :
    boundarySubsetStabilizer G o (MulAction.limitSet G o) =
      PaperLib.MulAction.limitSetPointwiseStabilizer G o := by
  ext g
  simp [PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff]

/-- When `G` acts coboundedly on `X`, the pointwise limit-set stabilizer equals the pointwise
boundary stabilizer. -/
theorem limitSetPointwiseStabilizer_eq_boundaryPointwiseStabilizer_of_cobounded (o : X)
    (hcob : ∃ D : ℝ, ∀ x : X, ∃ g : G, dist (g • o) x ≤ D) :
    PaperLib.MulAction.limitSetPointwiseStabilizer G o =
      PaperLib.MulAction.boundaryPointwiseStabilizer G o := by
  apply le_antisymm _ (limitSetStabilizer_contains_boundaryStabilizer G o)
  rw [← boundarySubsetStabilizer_limitSet G o, ← boundarySubsetStabilizer_univ G o,
    MulAction.limitSet_eq_univ_of_cobounded hcob]

/-- For a non-elementary acylindrical action on a geodesic Gromov hyperbolic space,
`PaperLib.MulAction.boundaryPointwiseStabilizer G o` is finite. -/
theorem finite_boundaryPointwiseStabilizer_of_isNonelementary [TauCeti.IsGeodesicSpace X]
    [MulAction.IsAcylindrical G X] {o : X} (hG : PaperLib.MulAction.IsNonelementary G o) :
    Finite (PaperLib.MulAction.boundaryPointwiseStabilizer G o) := by
  have := PaperLib.MulAction.IsAcylindrical.finite_limitSetPointwiseStabilizer (G := G) hG
  exact Finite.of_injective
    (Subgroup.inclusion (limitSetStabilizer_contains_boundaryStabilizer G o))
    (Subgroup.inclusion_injective _)

/-- When a non-elementary acylindrical action on a geodesic Gromov hyperbolic space is also
cobounded, a normal subgroup `K ◁ G` is finite if and only if it lies in
`PaperLib.MulAction.boundaryPointwiseStabilizer G o`. -/
theorem finite_normal_iff_le_boundaryPointwiseStabilizer_of_cobounded [TauCeti.IsGeodesicSpace X]
    [MulAction.IsAcylindrical G X] {o : X} (hG : PaperLib.MulAction.IsNonelementary G o)
    (hcob : ∃ D : ℝ, ∀ x : X, ∃ g : G, dist (g • o) x ≤ D)
    (K : Subgroup G) [K.Normal] :
    Finite K ↔ K ≤ PaperLib.MulAction.boundaryPointwiseStabilizer G o := by
  rw [← limitSetPointwiseStabilizer_eq_boundaryPointwiseStabilizer_of_cobounded o hcob]
  exact PaperLib.MulAction.IsAcylindrical.finite_normal_iff_le_limitSetPointwiseStabilizer hG K

end BoundaryActionAndStabilizers

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the unit ball exterior
strongly deformation-retracts onto the unit circle and is homotopy equivalent to it. -/
theorem ballExterior_radialDeformationRetract_witness_fin2 :
    let B := TauCeti.ballExterior (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1
    let S : Set B := Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    TauCeti.IsStrongDeformationRetract S ∧ Nonempty (S ≃ₕ B) :=
  ⟨ballExterior_radialDeformationRetract_sphere one_pos,
   ballExterior_radialHomotopyEquiv_sphere one_pos⟩

/-- Sharpness witness for `limitSetStabilizer_contains_boundaryStabilizer`:
`Equiv.Perm (Fin 2)` acting isometrically on `ℝ` via sign reflection `x ↦ ε(σ) * x` has empty
limit set, so `limitSetPointwiseStabilizer = ⊤`, while `Equiv.swap 0 1` exchanges `+∞` and `-∞` in
`Metric.GromovBoundary (0 : ℝ)`, giving strict inequality
`boundaryPointwiseStabilizer < limitSetPointwiseStabilizer`. -/
theorem boundaryStabilizer_strict_lt_limitSetStabilizer_witness :
    ∃ (m : MulAction (Equiv.Perm (Fin 2)) ℝ)
      (hm : @IsIsometricSMul (Equiv.Perm (Fin 2)) ℝ _ m.toSMul),
      @PaperLib.MulAction.boundaryPointwiseStabilizer (Equiv.Perm (Fin 2)) ℝ _ _ m hm
          inferInstance (0 : ℝ) <
        @PaperLib.MulAction.limitSetPointwiseStabilizer (Equiv.Perm (Fin 2)) ℝ _ _ m hm
          inferInstance (0 : ℝ) := by
  let m : MulAction (Equiv.Perm (Fin 2)) ℝ :=
    { smul := fun σ x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * x
      one_smul := fun x ↦ by
        change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℝ) * x = x
        rw [map_one, Units.val_one, Int.cast_one, one_mul]
      mul_smul := fun σ τ x ↦ by
        change ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) * x =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * x)
        rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc] }
  have hm : @IsIsometricSMul (Equiv.Perm (Fin 2)) ℝ _ m.toSMul :=
    ⟨fun σ ↦ isometry_iff_dist_eq.mpr fun x y ↦ by
      change dist (((Equiv.Perm.sign σ : ℤ) : ℝ) * x) (((Equiv.Perm.sign σ : ℤ) : ℝ) * y) =
        dist x y
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h]⟩
  refine ⟨m, hm, lt_of_le_of_ne ?_ ?_⟩
  · exact @limitSetStabilizer_contains_boundaryStabilizer (Equiv.Perm (Fin 2)) ℝ _ _ m hm
      inferInstance (0 : ℝ)
  · intro heq
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hmem_lim :
        σ ∈ PaperLib.MulAction.limitSetPointwiseStabilizer (Equiv.Perm (Fin 2)) (0 : ℝ) := by
      rw [PaperLib.MulAction.mem_limitSetPointwiseStabilizer_iff]
      intro p hp
      exfalso
      obtain ⟨u, hu⟩ := MulAction.mem_limitSet_iff_exists_seq.mp hp
      have h0 : ∀ n : ℕ, u n • (0 : ℝ) = 0 := fun n ↦ by
        change ((Equiv.Perm.sign (u n) : ℤ) : ℝ) * 0 = 0
        ring
      have hconst : Tendsto (fun _ : ℕ ↦ Metric.GromovCompactification.inl (0 : ℝ) 0) atTop
          (𝓝 (Metric.GromovCompactification.inr (0 : ℝ) p)) := by
        simpa only [h0] using hu
      have hconst' : Tendsto (fun _ : ℕ ↦ Metric.GromovCompactification.inl (0 : ℝ) 0) atTop
          (𝓝 (Metric.GromovCompactification.inl (0 : ℝ) 0)) := tendsto_const_nhds
      exact Metric.GromovCompactification.inl_ne_inr (0 : ℝ) p (tendsto_nhds_unique hconst' hconst)
    rw [← heq] at hmem_lim
    rw [PaperLib.MulAction.mem_boundaryPointwiseStabilizer_iff] at hmem_lim
    have hpos := hmem_lim Metric.posInfReal
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
      have : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
      simp [this]
    have hpos_mk : Metric.posInfReal =
        Metric.GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) Metric.isGromovSeq_nat_real := rfl
    have hneg_mk : Metric.negInfReal =
        Metric.GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) Metric.isGromovSeq_neg_nat_real := rfl
    have hneg_act : σ • Metric.posInfReal = Metric.negInfReal := by
      rw [hpos_mk, hneg_mk, MulAction.smul_gromovBoundary_mk,
        Metric.GromovBoundary.mk_eq_mk_iff, Metric.gromovSeqEquiv_iff]
      have hseq : ∀ n : ℕ, σ • (n : ℝ) = -(n : ℝ) := fun n ↦ by
        change ((Equiv.Perm.sign σ : ℤ) : ℝ) * (n : ℝ) = -(n : ℝ)
        rw [hsign, neg_one_mul]
      simpa only [hseq] using Metric.isGromovSeq_iff.mp Metric.isGromovSeq_neg_nat_real
    rw [hneg_act] at hpos
    exact Metric.posInfReal_ne_negInfReal hpos.symm

end Witnesses

end Topology.HalfSpaceBicollarOrientInterop

end
