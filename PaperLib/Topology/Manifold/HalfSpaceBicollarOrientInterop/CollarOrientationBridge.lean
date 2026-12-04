/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Prod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Boundary.Collar.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Collar.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Half-Space Boundary Collars, Sphere Bicollars, and Orientation Transport

This module bridges Euclidean half-space boundary-normal coordinates
(`TauCeti.Geometry.Manifold.Boundary.Model`), local product collar charts
(`TauCeti.Geometry.Manifold.Boundary.Collar.Local`), sphere bicollars and ball exteriors
(`TauCeti.Geometry.Manifold.Boundary.BallExterior`), and global orientation preservation, reversal,
and `Diffeomorph.orientationPreservingSubgroup` (`TauCeti.Geometry.Manifold.Orientation.Preserving`,
`Boundary.InducedOrientation`):

1. **Outward-first boundary-normal orientation**: identifies boundary membership and outwardness
   through `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv` and `TauCeti.euclideanFinConsEquiv`,
   constructs the outward-first / inward-first basis `boundaryNormalConsBasis`, and proves
   `boundaryNormalEquiv_outwardFirst_sign` equating the orientation sign of the ambient cons-basis
   to `Orientation.halfSpaceBoundaryOrientation`.
2. **Normal ray and `homeomorphNormalIio` boundary slice**: gives the exact boundary-slice
   characterizations for `TauCeti.EuclideanHalfSpace.normalRay`, `normalIio`, `normalIioOpens`,
   and `homeomorphNormalIio`, including `homeomorphNormalIio_boundarySlice_simp` on
   `TauCeti.IsProductCollarChart.homeomorphProd` and `collarDiffeomorph`.
3. **Collar extensions and orientation-preserving subgroup conjugation**: defines `collarExtension`
   on `M × normalIioOpens ε` and `halfSpaceCollarExtension` on `EuclideanHalfSpace (n + 1)`, proves
   `collarExtension_isOrientationPreserving_iff`, `orientationReversing_squared_mem_preserving`,
   and conjugation isomorphism `orientationPreservingCongrOfReversing` for orientation-reversing
   diffeomorphisms.
4. **Sphere bicollar normal reflection and spherical inversion**: defines the smooth normal
   reflection `sphereBicollarNormalReflection` on `sphere (0 : E) 1 × ℝ`, proves
   `sphereBicollar_reflection_reversesOrientation`, lifts `TauCeti.sphereBicollar id r` to the
   smooth diffeomorphism `sphereBicollarDiffeomorph` onto `({0}ᶜ : Opens E)`, proves orientation
   reversal of `sphereInversion`, and links `Topology.IsOpenEmbedding.ballExteriorChartedSpace`
   with `frontier (TauCeti.ballExterior φ r)`.
5. **Non-vacuity and sharpness witnesses**: concrete realizations on `EuclideanSpace ℝ (Fin 2)` and
   `ℝ × normalIioOpens 1`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Set Filter Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace Topology.HalfSpaceBicollarOrientInterop

/-! ### 1. Euclidean Half-Space Boundary-Normal Splitting & Outward-First Orientation -/

section BoundaryNormalOrientation

/-- A point `euclideanHalfSpaceBoundaryNormalEquiv n (x, r)` lies in the boundary hyperplane
`euclideanHalfSpaceBoundary n` if and only if its normal coordinate `r` is zero. -/
@[scoped grind =]
theorem boundaryNormalEquiv_mem_boundary_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r) ∈
      TauCeti.euclideanHalfSpaceBoundary n ↔ r = 0 := by
  rw [TauCeti.mem_euclideanHalfSpaceBoundary,
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- A point `euclideanFinConsEquiv hk (r, v)` lies in `euclideanHalfSpaceBoundary n` if and only if
its normal coordinate `r` is zero. -/
@[scoped grind =]
theorem euclideanFinConsEquiv_mem_boundary_iff {k n : ℕ} (hk : k = n)
    (r : ℝ) (v : Fin k → ℝ) :
    TauCeti.euclideanFinConsEquiv hk (r, v) ∈ TauCeti.euclideanHalfSpaceBoundary n ↔ r = 0 := by
  rw [TauCeti.mem_euclideanHalfSpaceBoundary, TauCeti.euclideanFinConsEquiv_apply_zero]

/-- `TauCeti.euclideanFinConsEquiv` is `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv` applied to
the reindexed tangential vector and the normal coordinate. -/
theorem euclideanFinConsEquiv_eq_boundaryNormalEquiv {k n : ℕ} (hk : k = n)
    (r : ℝ) (v : Fin k → ℝ) :
    TauCeti.euclideanFinConsEquiv hk (r, v) =
      TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ v (Fin.cast hk.symm i)), r) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Decomposition of `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r)` into tangential
parametrization plus normal multiple. -/
theorem boundaryNormalEquiv_eq_boundaryParam_add_smul {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r) =
      TauCeti.euclideanHalfSpaceBoundaryParam n x + r • EuclideanSpace.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- At any boundary point `p` of the standard half-space `EuclideanHalfSpace (n + 1)`, the tangent
vector `euclideanHalfSpaceBoundaryNormalEquiv n (x, r)` points outward if and only if `r < 0`. -/
theorem boundaryNormalEquiv_isOutwardPointing_iff {n : ℕ}
    {p : EuclideanHalfSpace (n + 1)}
    (hp : p ∈ (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    TauCeti.IsOutwardPointing (n := n) p
        (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r)) ↔ r < 0 := by
  let v : TangentSpace (𝓡∂ (n + 1)) p := TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r)
  change TauCeti.IsOutwardPointing (n := n) p v ↔ r < 0
  rw [TauCeti.isOutwardPointing_iff, and_iff_right hp, mfderiv_extChartAt_self]
  change (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x, r)) 0 < 0 ↔ r < 0
  simp

private lemma linearIndependent_boundaryNormalCons {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ
      (Fin.cons (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r))
        (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (b i, 0))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg0 : g 0 = 0 := by
    have h0 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) hg
    rw [map_zero, map_sum, Fin.sum_univ_succ] at h0
    simp only [map_smul, Fin.cons_zero, Fin.cons_succ, EuclideanSpace.coe_proj,
      TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hr
  have hgs : ∀ j : Fin n, g j.succ = 0 := by
    have hsum : ∑ j : Fin n, g j.succ • b j = 0 := by
      apply TauCeti.euclideanHalfSpaceBoundaryParam_injective n
      rw [map_zero, map_sum]
      have h1 := hg
      rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp only [Fin.cons_succ,
          TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero_eq_boundaryParam,
          map_smul]).trans h1
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ g j.succ) hsum
  intro i
  exact Fin.cases hg0 hgs i

/-- Basis of `EuclideanSpace ℝ (Fin (n + 1))` formed by prepending a normal-transverse vector
`euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r)` (`r ≠ 0`) to the boundary embedding of a basis
`b` of `EuclideanSpace ℝ (Fin n)`. -/
def boundaryNormalConsBasis {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_boundaryNormalCons b x₀ hr)
    (by simp)

/-- Explicit definition of `boundaryNormalConsBasis`. -/
theorem boundaryNormalConsBasis_def {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    ⇑(boundaryNormalConsBasis b x₀ hr) =
      Fin.cons (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r))
        (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (b i, 0)) := by
  rw [boundaryNormalConsBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The zeroth vector of `boundaryNormalConsBasis` is the supplied normal-transverse vector. -/
@[simp]
theorem boundaryNormalConsBasis_zero {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    boundaryNormalConsBasis b x₀ hr 0 =
      TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r) := by
  have h := congrFun (boundaryNormalConsBasis_def b x₀ hr) 0
  simpa using h

/-- The positive-index vectors of `boundaryNormalConsBasis` are the boundary-parametrized basis
vectors. -/
@[simp]
theorem boundaryNormalConsBasis_succ {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) (i : Fin n) :
    boundaryNormalConsBasis b x₀ hr i.succ = TauCeti.euclideanHalfSpaceBoundaryParam n (b i) := by
  have h := congrFun (boundaryNormalConsBasis_def b x₀ hr) i.succ
  simpa using h

/-- Standard-basis determinant of `boundaryNormalConsBasis`: it factors as `r` times the
determinant of the tangential basis `b`. -/
theorem det_boundaryNormalConsBasis {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (boundaryNormalConsBasis b x₀ hr) =
      r * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b := by
  have hcons : (⇑(boundaryNormalConsBasis b x₀ hr) : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      Fin.cons (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r))
        (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryParam n (b i)) := by
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  rw [hcons, EuclideanSpace.det_cons_boundary,
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]

/-- Outward-first orientation equivalence for `boundaryNormalConsBasis`: when `r < 0`, the
ambient cons-basis is positively oriented for `o` if and only if the tangential basis `b` is
positively oriented for `Orientation.halfSpaceBoundaryOrientation o`. -/
theorem boundaryNormalEquiv_outwardFirst_orientation_iff {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r < 0) :
    (boundaryNormalConsBasis b x₀ hr.ne).orientation = o ↔
      b.orientation = Orientation.halfSpaceBoundaryOrientation o := by
  have hcons : (⇑(boundaryNormalConsBasis b x₀ hr.ne) :
        Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      Fin.cons (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n (x₀, r))
        (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryParam n (b i)) := by
    ext i j
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  exact (Orientation.halfSpaceBoundaryOrientation_spec o
    (by simpa using hr) b (boundaryNormalConsBasis b x₀ hr.ne) hcons).symm

/-- **Outward-first boundary-normal orientation sign**: for any orientation `o` on `ℝⁿ⁺¹`,
tangential basis `b` of `ℝⁿ`, and outward normal coordinate `r < 0`, the orientation sign of
`boundaryNormalConsBasis b x₀ hr.ne` relative to `o` equals the orientation sign of `b` relative to
`Orientation.halfSpaceBoundaryOrientation o`. -/
theorem boundaryNormalEquiv_outwardFirst_sign {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r < 0) :
    Orientation.signBasis o (boundaryNormalConsBasis b x₀ hr.ne) =
      Orientation.signBasis (Orientation.halfSpaceBoundaryOrientation o) b := by
  have hiff := boundaryNormalEquiv_outwardFirst_orientation_iff o b x₀ hr
  rcases (boundaryNormalConsBasis b x₀ hr.ne).orientation_eq_or_eq_neg o with h | h
  · have hb : b.orientation = Orientation.halfSpaceBoundaryOrientation o := hiff.mp h.symm
    rw [← hb, Orientation.signBasis_orientation, h, Orientation.signBasis_orientation]
  · have hbne : Orientation.halfSpaceBoundaryOrientation o ≠ b.orientation := fun h' ↦ by
      have hpos : (boundaryNormalConsBasis b x₀ hr.ne).orientation = o := hiff.mpr h'.symm
      rw [← hpos] at h
      exact Module.Ray.ne_neg_self _ h
    have hb : Orientation.halfSpaceBoundaryOrientation o = -b.orientation :=
      (b.orientation_ne_iff_eq_neg _).mp hbne
    rw [hb, Orientation.signBasis_neg, Orientation.signBasis_orientation, h,
      Orientation.signBasis_neg, Orientation.signBasis_orientation]

/-- Inward-first counterpart: when `0 < r`, prepending `euclideanHalfSpaceBoundaryNormalEquiv n
(x₀, r)` negates the outward-first boundary orientation sign. -/
theorem boundaryNormalEquiv_inwardFirst_sign {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Orientation.signBasis o (boundaryNormalConsBasis b x₀ hr.ne') =
      -Orientation.signBasis (Orientation.halfSpaceBoundaryOrientation o) b := by
  have hdet : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (boundaryNormalConsBasis b x₀ hr.ne') =
      -((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne)) := by
    rw [det_boundaryNormalConsBasis, det_boundaryNormalConsBasis]
    ring
  have hflip : (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne).orientation =
      -(boundaryNormalConsBasis b x₀ hr.ne').orientation := by
    rcases (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne).orientation_eq_or_eq_neg
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation with h | h
    · have hdet_pos : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne) :=
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation_eq_iff_det_pos _).mp h
      have hdet_neg : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (boundaryNormalConsBasis b x₀ hr.ne') < 0 := by linarith
      have h2 := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation_eq_neg_iff_det_neg
        _).mpr hdet_neg
      rw [← h, h2]
    · have hdet_neg : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne) < 0 :=
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation_eq_neg_iff_det_neg _).mp h
      have hdet_pos : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (boundaryNormalConsBasis b x₀ hr.ne') := by linarith
      have h2 := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation_eq_iff_det_pos
        _).mpr hdet_pos
      have h3 : (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne).orientation =
          -(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by
        rw [h, neg_neg]
      rw [h3, h2]
  rw [← boundaryNormalEquiv_outwardFirst_sign o b x₀ (neg_lt_zero.mpr hr)]
  rcases (boundaryNormalConsBasis b x₀ (neg_lt_zero.mpr hr).ne).orientation_eq_or_eq_neg o with
      h | h
  · have ho : o = -(boundaryNormalConsBasis b x₀ hr.ne').orientation := by
      rw [h, hflip]
    rw [h]
    nth_rw 1 [← h]
    rw [ho, Orientation.signBasis_neg, Orientation.signBasis_orientation,
      Orientation.signBasis_orientation]
  · have hpos : (boundaryNormalConsBasis b x₀ hr.ne').orientation = o := by
      have hflip' := congrArg Neg.neg hflip
      rw [neg_neg] at hflip'
      rw [← hflip', ← h]
    nth_rw 1 [← hpos]
    rw [Orientation.signBasis_orientation, h, Orientation.signBasis_neg,
      Orientation.signBasis_orientation, neg_neg]

end BoundaryNormalOrientation

/-! ### 2. Normal Ray, `normalIio`, and `homeomorphNormalIio` Boundary Slice -/

section NormalRayAndCollarSlice

/-- A point on the inward normal ray lies in the boundary of `EuclideanHalfSpace 1` if and only
if the parameter `r ≤ 0`. -/
theorem normalRay_mem_boundary_iff (r : ℝ) :
    TauCeti.EuclideanHalfSpace.normalRay r ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ r ≤ 0 := by
  rw [TauCeti.boundary_euclideanHalfSpace 0]
  simp [TauCeti.EuclideanHalfSpace.normalRay_coe_apply]

/-- A point on the inward normal ray lies in `normalIio ε` if and only if `r < ε` and `0 < ε`. -/
theorem normalRay_mem_normalIio_iff {ε r : ℝ} :
    TauCeti.EuclideanHalfSpace.normalRay r ∈ TauCeti.EuclideanHalfSpace.normalIio ε ↔
      r < ε ∧ 0 < ε := by
  rw [TauCeti.EuclideanHalfSpace.mem_normalIio, TauCeti.EuclideanHalfSpace.normalRay_coe_apply,
    max_lt_iff]

/-- `TauCeti.EuclideanHalfSpace.homeomorphNormalIio` maps the origin `0` of `normalIio ε` to the
left endpoint `0` of `[0, ε)`. -/
theorem homeomorphNormalIio_zero {ε : ℝ} (hε : 0 < ε) :
    TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε
        ⟨0, TauCeti.EuclideanHalfSpace.zero_mem_normalIio hε⟩ =
      ⟨0, Set.left_mem_Ico.mpr hε⟩ := by
  ext
  simp

/-- The inverse of `TauCeti.EuclideanHalfSpace.homeomorphNormalIio` maps the left endpoint `0` of
`[0, ε)` to the origin of `normalIio ε`. -/
@[scoped simp]
theorem homeomorphNormalIio_symm_zero {ε : ℝ} (h : (0 : ℝ) ∈ Set.Ico 0 ε) :
    (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).symm ⟨0, h⟩ =
      ⟨0, TauCeti.EuclideanHalfSpace.zero_mem_normalIio (Set.left_mem_Ico.mp h)⟩ := by
  apply (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).injective
  rw [Homeomorph.apply_symm_apply]
  exact (homeomorphNormalIio_zero (Set.left_mem_Ico.mp h)).symm

/-- Under `homeomorphNormalIio ε`, a point has real coordinate `0` if and only if its ambient point
lies on the boundary of `EuclideanHalfSpace 1`. -/
theorem homeomorphNormalIio_eq_zero_iff {ε : ℝ}
    (t : ↥(TauCeti.EuclideanHalfSpace.normalIio ε)) :
    (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε t : ℝ) = 0 ↔
      (t : EuclideanHalfSpace 1) ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) := by
  rw [TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio, TauCeti.boundary_euclideanHalfSpace 0]
  rfl

/-- **Boundary-slice `simp` bridge**: for any product collar chart `φ` with local product
homeomorphism `h.homeomorphProd` and any boundary point `y` in `φ.source`, reading the normal
component through `TauCeti.EuclideanHalfSpace.homeomorphNormalIio` evaluates to `0 ∈ [0, ε)`. -/
@[scoped simp]
theorem homeomorphNormalIio_boundarySlice_simp {n : ℕ} {k : WithTop ℕ∞} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (h : TauCeti.IsProductCollarChart k φ V ε) {y : ↥φ.source}
    (hy : (y : M) ∈ (𝓡∂ (n + 1)).boundary M) :
    TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε (h.homeomorphProd y).2 =
      ⟨0, Set.left_mem_Ico.mpr h.height_pos⟩ := by
  ext
  rw [TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio, h.coe_homeomorphProd_snd y]
  exact (h.mem_boundary_iff y y.2).mp hy

/-- Boundary membership in a product collar chart is equivalent to vanishing of the
`homeomorphNormalIio`-coordinate of `h.homeomorphProd y`. -/
theorem homeomorphNormalIio_boundarySlice_iff {n : ℕ} {k : WithTop ℕ∞} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1)}
    {V : Set (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (h : TauCeti.IsProductCollarChart k φ V ε) (y : ↥φ.source) :
    (y : M) ∈ (𝓡∂ (n + 1)).boundary M ↔
      (TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε (h.homeomorphProd y).2 : ℝ) = 0 := by
  rw [TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio, h.coe_homeomorphProd_snd y]
  exact h.mem_boundary_iff y y.2

/-- Applying `collarDiffeomorph` at the `homeomorphNormalIio` zero slice recovers the boundary
parametrization `TauCeti.EuclideanHalfSpace.boundaryParam`. -/
theorem collarDiffeomorph_boundarySlice_eq {n : ℕ} {k : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n
        (x, ((TauCeti.EuclideanHalfSpace.homeomorphNormalIio ε).symm
          ⟨0, Set.left_mem_Ico.mpr hε⟩ : EuclideanHalfSpace 1)) =
      TauCeti.EuclideanHalfSpace.boundaryParam n x := by
  rw [homeomorphNormalIio_symm_zero,
    TauCeti.EuclideanHalfSpace.collarDiffeomorph_apply_zero_eq_boundaryParam]

end NormalRayAndCollarSlice

/-! ### 3. Collar Extensions & Orientation-Preserving / Reversing Conjugation -/

section CollarExtensionAndSubgroups

/-- Standard orientation on the one-dimensional half-space `EuclideanHalfSpace 1` and its open
normal segment `normalIioOpens ε`, restricted from the model orientation of `EuclideanSpace ℝ
(Fin 1)`. -/
def normalIioOpensOrientation (ε : ℝ) :
    Manifold.Orientation (𝓡∂ 1) (TauCeti.EuclideanHalfSpace.normalIioOpens ε) (Fin 1) :=
  (Manifold.Orientation.model (I := 𝓡∂ 1)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)).restrict
    (TauCeti.EuclideanHalfSpace.normalIioOpens ε)

/-- Explicit definition of `normalIioOpensOrientation`. -/
theorem normalIioOpensOrientation_def (ε : ℝ) :
    normalIioOpensOrientation ε =
      (Manifold.Orientation.model (I := 𝓡∂ 1)
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)).restrict
        (TauCeti.EuclideanHalfSpace.normalIioOpens ε) := (rfl)

/-- Collar extension of a `C^k` diffeomorphism `f : M ≃ₘ^k⟮I, J⟯ N` to the product collar
`M × normalIioOpens ε ≃ₘ^k⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ N × normalIioOpens ε`. -/
def collarExtension {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ∞ω} (ε : ℝ) (f : M ≃ₘ^k⟮I, J⟯ N) :
    (M × TauCeti.EuclideanHalfSpace.normalIioOpens ε)
      ≃ₘ^k⟮I.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯
      (N × TauCeti.EuclideanHalfSpace.normalIioOpens ε) :=
  f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (TauCeti.EuclideanHalfSpace.normalIioOpens ε) k)

/-- Explicit product definition of `collarExtension`. -/
theorem collarExtension_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ∞ω} (ε : ℝ) (f : M ≃ₘ^k⟮I, J⟯ N) :
    collarExtension ε f =
      f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (TauCeti.EuclideanHalfSpace.normalIioOpens ε) k) :=
  (rfl)

/-- Evaluation of `collarExtension` on points. -/
@[simp, grind =]
theorem collarExtension_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ∞ω} (ε : ℝ) (f : M ≃ₘ^k⟮I, J⟯ N)
    (p : M × TauCeti.EuclideanHalfSpace.normalIioOpens ε) :
    collarExtension ε f p = (f p.1, p.2) := (rfl)

/-- `collarExtension` commutes with diffeomorphism inversion. -/
@[simp]
theorem collarExtension_symm {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ∞ω} (ε : ℝ) (f : M ≃ₘ^k⟮I, J⟯ N) :
    (collarExtension ε f).symm = collarExtension ε f.symm := by
  ext p <;> rfl

/-- `collarExtension` sends the group identity to `1`. -/
@[simp]
theorem collarExtension_one {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} (ε : ℝ) :
    collarExtension ε (1 : M ≃ₘ^k⟮I, I⟯ M) = 1 := by
  ext p <;> rfl

/-- `collarExtension` respects composition / group multiplication. -/
@[simp]
theorem collarExtension_mul {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} (ε : ℝ) (g f : M ≃ₘ^k⟮I, I⟯ M) :
    collarExtension ε (g * f) = collarExtension ε g * collarExtension ε f := by
  ext p <;> rfl

/-- Bundled group homomorphism embedding `Diff I M k` into `Diff (I.prod (𝓡∂ 1)) (M ×
normalIioOpens ε) k` by collar extension. -/
def collarExtensionHom {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} (ε : ℝ) :
    TauCeti.Diff I M k →*
      TauCeti.Diff (I.prod (𝓡∂ 1)) (M × TauCeti.EuclideanHalfSpace.normalIioOpens ε) k where
  toFun := collarExtension ε
  map_one' := collarExtension_one ε
  map_mul' := collarExtension_mul ε

/-- Applying `collarExtensionHom` yields `collarExtension`. -/
@[simp, grind =]
theorem collarExtensionHom_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {k : ℕ∞ω} (ε : ℝ) (f : TauCeti.Diff I M k) :
    collarExtensionHom ε f = collarExtension ε f := (rfl)

private lemma isOrientationPreservingAt_prodCongr_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N]
    {F G₁ G₂ P₁ P₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G₁] {K₁ : ModelWithCorners ℝ F G₁} [TopologicalSpace P₁]
    [ChartedSpace G₁ P₁] [IsManifold K₁ 1 P₁]
    [TopologicalSpace G₂] {K₂ : ModelWithCorners ℝ F G₂} [TopologicalSpace P₂]
    [ChartedSpace G₂ P₂] [IsManifold K₂ 1 P₂]
    {m₁ m₂ : ℕ} {k : ℕ∞ω} (hk : k ≠ 0)
    {o : Manifold.Orientation I M (Fin m₁)} {o' : Manifold.Orientation J N (Fin m₁)}
    {q : Manifold.Orientation K₁ P₁ (Fin m₂)} {q' : Manifold.Orientation K₂ P₂ (Fin m₂)}
    {f : M ≃ₘ^k⟮I, J⟯ N} {g : P₁ ≃ₘ^k⟮K₁, K₂⟯ P₂}
    (x : M) (y : P₁) (hg : q.IsOrientationPreservingAt q' g y) :
    (o.prod q).IsOrientationPreservingAt (o'.prod q') (f.prodCongr g) (x, y) ↔
      o.IsOrientationPreservingAt o' f x := by
  refine ⟨fun hprod ↦ ?_, fun hf ↦ hf.prodMap (p := (x, y)) hg⟩
  have hf_or : o.IsOrientationPreservingAt o' f x ∨ o.IsOrientationReversingAt o' f x :=
    Orientation.isOrientationPreservingAt_or_isOrientationReversingAt o o' f x
      (f.mfderivToContinuousLinearEquiv hk x) (f.mfderivToContinuousLinearEquiv_coe hk)
  rcases hf_or with hf | hf
  · exact hf
  · exfalso
    have hrev : (o.prod q).IsOrientationReversingAt (o'.prod q') (f.prodCongr g) (x, y) := by
      have hf' : o.IsOrientationPreservingAt (-o') f x :=
        (Orientation.isOrientationPreservingAt_neg_right o o' f x).mpr hf
      have hprod' := hf'.prodMap (p := (x, y)) hg
      rw [TauCeti.Manifold.Orientation.prod_neg_left] at hprod'
      exact (Orientation.isOrientationPreservingAt_neg_right
        (o.prod q) (o'.prod q') (f.prodCongr g) (x, y)).mp hprod'
    exact Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
      (o.prod q) (o'.prod q') (f.prodCongr g) (x, y) ⟨hprod, hrev⟩

/-- **Collar extension orientation-preservation equivalence**: for any positive collar height
`0 < ε` and `k ≠ 0`, the collar extension `collarExtension ε f` preserves the product orientation
on `M × normalIioOpens ε` everywhere if and only if `f` preserves orientations on `M` everywhere. -/
theorem collarExtension_isOrientationPreserving_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {m : ℕ} {k : ℕ∞ω} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (o : Manifold.Orientation I M (Fin m)) (o' : Manifold.Orientation J N (Fin m))
    (f : M ≃ₘ^k⟮I, J⟯ N) :
    (∀ p, (o.prod (normalIioOpensOrientation ε)).IsOrientationPreservingAt
        (o'.prod (normalIioOpensOrientation ε)) (collarExtension ε f) p) ↔
      ∀ x, o.IsOrientationPreservingAt o' f x := by
  have hid (y : TauCeti.EuclideanHalfSpace.normalIioOpens ε) :
      (normalIioOpensOrientation ε).IsOrientationPreservingAt (normalIioOpensOrientation ε)
        (Diffeomorph.refl (𝓡∂ 1) (TauCeti.EuclideanHalfSpace.normalIioOpens ε) k) y := by
    simp
  constructor
  · intro hprod x
    exact (isOrientationPreservingAt_prodCongr_iff hk x
      (TauCeti.EuclideanHalfSpace.normalIioOpensZero hε)
      (hid (TauCeti.EuclideanHalfSpace.normalIioOpensZero hε))).mp
      (hprod (x, TauCeti.EuclideanHalfSpace.normalIioOpensZero hε))
  · intro hf p
    exact (isOrientationPreservingAt_prodCongr_iff hk p.1 p.2 (hid p.2)).mpr (hf p.1)

/-- Dual reversal equivalence: `collarExtension ε f` reverses the product orientation everywhere if
and only if `f` reverses orientations everywhere. -/
theorem collarExtension_isOrientationReversing_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {m : ℕ} {k : ℕ∞ω} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (o : Manifold.Orientation I M (Fin m)) (o' : Manifold.Orientation J N (Fin m))
    (f : M ≃ₘ^k⟮I, J⟯ N) :
    (∀ p, (o.prod (normalIioOpensOrientation ε)).IsOrientationReversingAt
        (o'.prod (normalIioOpensOrientation ε)) (collarExtension ε f) p) ↔
      ∀ x, o.IsOrientationReversingAt o' f x := by
  have h := collarExtension_isOrientationPreserving_iff hk hε o (-o') f
  simpa only [Orientation.isOrientationPreservingAt_neg_right,
    TauCeti.Manifold.Orientation.prod_neg_left] using h

/-- Collar extension embeds `Diffeomorph.orientationPreservingSubgroup` into the collar's
orientation-preserving subgroup. -/
theorem collarExtension_mem_orientationPreservingSubgroup_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {m : ℕ} {k : ℕ∞ω} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (o : Manifold.Orientation I M (Fin m)) (f : TauCeti.Diff I M k) :
    collarExtension ε f ∈
        Diffeomorph.orientationPreservingSubgroup hk (o.prod (normalIioOpensOrientation ε)) ↔
      f ∈ Diffeomorph.orientationPreservingSubgroup hk o := by
  simp only [Diffeomorph.mem_orientationPreservingSubgroup_iff]
  exact collarExtension_isOrientationPreserving_iff hk hε o o f

/-- Standard half-space collar extension of a `C^k` diffeomorphism `f` of `ℝⁿ` along
`TauCeti.EuclideanHalfSpace.collarDiffeomorph n`. -/
def halfSpaceCollarExtension {n : ℕ} {k : ℕ∞ω}
    (f : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) :
    EuclideanHalfSpace (n + 1) ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ EuclideanHalfSpace (n + 1) :=
  (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n).symm.trans
    ((f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) k)).trans
      (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n))

/-- Explicit defining formula for `halfSpaceCollarExtension`. -/
theorem halfSpaceCollarExtension_def {n : ℕ} {k : ℕ∞ω}
    (f : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) :
    halfSpaceCollarExtension f =
      (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n).symm.trans
        ((f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) k)).trans
          (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n)) := (rfl)

/-- On the boundary hyperplane parametrized by `TauCeti.EuclideanHalfSpace.boundaryParam n`,
`halfSpaceCollarExtension f` acts as `f` on tangential coordinates. -/
@[simp]
theorem halfSpaceCollarExtension_apply_boundaryParam {n : ℕ} {k : ℕ∞ω}
    (f : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceCollarExtension f (TauCeti.EuclideanHalfSpace.boundaryParam n x) =
      TauCeti.EuclideanHalfSpace.boundaryParam n (f x) := by
  simp only [halfSpaceCollarExtension, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.coe_prodCongr, Diffeomorph.coe_refl]
  have hsymm :
      (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n).symm
          (TauCeti.EuclideanHalfSpace.boundaryParam n x) =
        (x, (0 : EuclideanHalfSpace 1)) := by
    apply (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n).toEquiv.injective
    change (TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n)
        ((TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n).symm
          (TauCeti.EuclideanHalfSpace.boundaryParam n x)) =
      TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n (x, (0 : EuclideanHalfSpace 1))
    rw [Diffeomorph.apply_symm_apply,
      TauCeti.EuclideanHalfSpace.collarDiffeomorph_apply_zero_eq_boundaryParam]
  rw [hsymm]
  exact TauCeti.EuclideanHalfSpace.collarDiffeomorph_apply_zero_eq_boundaryParam n (f x)

/-- Reading `halfSpaceCollarExtension f` at any boundary point `(y : EuclideanHalfSpace (n + 1))`
preserves the ambient half-space orientation at `y` if and only if `f` preserves the model
orientation on `ℝⁿ` at `boundaryProj n y`, equivalently preserving `TauCeti.boundaryOrientation`. -/
theorem halfSpaceCollarExtension_isOrientationPreserving_iff {n : ℕ} {k : ℕ∞ω} (hk : k ≠ 0)
    (o : Manifold.Orientation (𝓡∂ (n + 1)) (EuclideanHalfSpace (n + 1)) (Fin (n + 1)))
    (o_base : Manifold.Orientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) (Fin n))
    (f : EuclideanSpace ℝ (Fin n) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    (y : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    o.IsOrientationPreservingAt o (halfSpaceCollarExtension f) (y : EuclideanHalfSpace (n + 1)) ↔
      o_base.IsOrientationPreservingAt o_base f
        (TauCeti.EuclideanHalfSpace.boundaryProj n y) := by
  let oH : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1) (Fin 1) :=
    Manifold.Orientation.model (I := 𝓡∂ 1)
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp)
  let Φ := TauCeti.EuclideanHalfSpace.collarDiffeomorph (k := k) n
  let F := f.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) k)
  have hc_pres : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1,
      (o_base.prod oH).IsOrientationPreservingAt o Φ p ∨
        (o_base.prod oH).IsOrientationReversingAt o Φ p := fun p ↦
    Orientation.isOrientationPreservingAt_or_isOrientationReversingAt _ _ _ p
      (Φ.mfderivToContinuousLinearEquiv hk p) (Φ.mfderivToContinuousLinearEquiv_coe hk)
  let q : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1 :=
    Φ.symm (y : EuclideanHalfSpace (n + 1))
  have hq1 : q.1 = TauCeti.EuclideanHalfSpace.boundaryProj n y :=
    TauCeti.EuclideanHalfSpace.collarDiffeomorph_symm_apply_fst n y
  have hy_eq : (y : EuclideanHalfSpace (n + 1)) = Φ q := (Φ.apply_symm_apply y).symm
  have hid : oH.IsOrientationPreservingAt oH (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) k)
      q.2 := by
    simp
  have hF_iff : (o_base.prod oH).IsOrientationPreservingAt (o_base.prod oH) F q ↔
      o_base.IsOrientationPreservingAt o_base f (TauCeti.EuclideanHalfSpace.boundaryProj n y) := by
    rw [← hq1]
    exact isOrientationPreservingAt_prodCongr_iff hk q.1 q.2 hid
  rw [← hF_iff]
  have hF_eq : (o_base.prod oH).IsOrientationPreservingAt (o_base.prod oH) F q ↔
      o.IsOrientationPreservingAt o (halfSpaceCollarExtension f)
        (y : EuclideanHalfSpace (n + 1)) := by
    rcases hc_pres q with hΦq | hΦq <;> rcases hc_pres (F q) with hΦFq | hΦFq
    · have hsymm : o.IsOrientationPreservingAt (o_base.prod oH) Φ.symm
          (y : EuclideanHalfSpace (n + 1)) := by
        have h' : (o_base.prod oH).IsOrientationPreservingAt o Φ
            (Φ.symm (y : EuclideanHalfSpace (n + 1))) := hΦq
        exact h'.diffeomorph_symm hk
      constructor
      · intro hF
        exact (hΦFq.comp hF).comp hsymm
      · intro hExt
        have hcomp1 : (o_base.prod oH).IsOrientationPreservingAt o (⇑Φ ∘ ⇑F) q := by
          have h1 : ⇑(halfSpaceCollarExtension f) ∘ ⇑Φ = ⇑Φ ∘ ⇑F := by
            ext z; simp [halfSpaceCollarExtension, Φ, F]
          rw [← h1]
          have hExt' : o.IsOrientationPreservingAt o (halfSpaceCollarExtension f) (Φ q) := by
            rwa [← hy_eq]
          exact hExt'.comp hΦq
        exact hΦFq.of_comp hcomp1 (F.mdifferentiable hk q)
    · exfalso
      have hconn : ∀ a b : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1,
          (o_base.prod oH).orientationSign o Φ a = (o_base.prod oH).orientationSign o Φ b := by
        intro a b
        have hloc : IsLocallyConstant (fun z ↦ (o_base.prod oH).orientationSign o Φ z) :=
          (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
            Orientation.eventually_orientationSign_eq
              (Φ.contMDiffAt.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk))
              (Φ.isInvertible_mfderiv hk)
        exact hloc.apply_eq_of_preconnectedSpace a b
      have h1 := Orientation.orientationSign_of_isOrientationPreservingAt hΦq
      have h2 := Orientation.orientationSign_of_isOrientationReversingAt hΦFq
      linarith [hconn q (F q)]
    · exfalso
      have hconn : ∀ a b : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1,
          (o_base.prod oH).orientationSign o Φ a = (o_base.prod oH).orientationSign o Φ b := by
        intro a b
        have hloc : IsLocallyConstant (fun z ↦ (o_base.prod oH).orientationSign o Φ z) :=
          (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
            Orientation.eventually_orientationSign_eq
              (Φ.contMDiffAt.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk))
              (Φ.isInvertible_mfderiv hk)
        exact hloc.apply_eq_of_preconnectedSpace a b
      have h1 := Orientation.orientationSign_of_isOrientationReversingAt hΦq
      have h2 := Orientation.orientationSign_of_isOrientationPreservingAt hΦFq
      linarith [hconn q (F q)]
    · have hΦq' : (o_base.prod oH).IsOrientationPreservingAt (-o) Φ q :=
        (Orientation.isOrientationPreservingAt_neg_right _ _ _ _).mpr hΦq
      have hΦFq' : (o_base.prod oH).IsOrientationPreservingAt (-o) Φ (F q) :=
        (Orientation.isOrientationPreservingAt_neg_right _ _ _ _).mpr hΦFq
      have hsymm : (-o).IsOrientationPreservingAt (o_base.prod oH) Φ.symm
          (y : EuclideanHalfSpace (n + 1)) := by
        have h' : (o_base.prod oH).IsOrientationPreservingAt (-o) Φ
            (Φ.symm (y : EuclideanHalfSpace (n + 1))) := hΦq'
        exact h'.diffeomorph_symm hk
      have hneg_eq : (-o).IsOrientationPreservingAt (-o) (halfSpaceCollarExtension f)
          (y : EuclideanHalfSpace (n + 1)) ↔
          o.IsOrientationPreservingAt o (halfSpaceCollarExtension f)
            (y : EuclideanHalfSpace (n + 1)) := by
        rw [Orientation.isOrientationPreservingAt_neg_left,
          Orientation.isOrientationReversingAt_neg_right]
      rw [← hneg_eq]
      constructor
      · intro hF
        exact (hΦFq'.comp hF).comp hsymm
      · intro hExt
        have hcomp1 : (o_base.prod oH).IsOrientationPreservingAt (-o) (⇑Φ ∘ ⇑F) q := by
          have h1 : ⇑(halfSpaceCollarExtension f) ∘ ⇑Φ = ⇑Φ ∘ ⇑F := by
            ext z; simp [halfSpaceCollarExtension, Φ, F]
          rw [← h1]
          have hExt' : (-o).IsOrientationPreservingAt (-o) (halfSpaceCollarExtension f) (Φ q) := by
            rwa [← hy_eq]
          exact hExt'.comp hΦq'
        exact hΦFq'.of_comp hcomp1 (F.mdifferentiable hk q)
  exact hF_eq.symm

/-- **Squared orientation-reversing diffeomorphism**: the square `f ^ 2` of any globally
orientation-reversing $C^n$ ($n \ne 0$) self-diffeomorphism `f` belongs to
`Diffeomorph.orientationPreservingSubgroup hn o`. -/
theorem orientationReversing_squared_mem_preserving {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    (o : Manifold.Orientation I M ι) {f : TauCeti.Diff I M n}
    (hf : ∀ x : M, o.IsOrientationReversingAt o f x) :
    f ^ 2 ∈ Diffeomorph.orientationPreservingSubgroup hn o := by
  rw [Diffeomorph.mem_orientationPreservingSubgroup_iff, sq]
  intro x
  rw [Diffeomorph.coe_mul]
  exact (hf (f x)).comp (hf x)

/-- Product of two globally orientation-reversing self-diffeomorphisms lies in
`Diffeomorph.orientationPreservingSubgroup`. -/
theorem orientationReversing_mul_mem_preserving {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    (o : Manifold.Orientation I M ι) {g f : TauCeti.Diff I M n}
    (hg : ∀ x : M, o.IsOrientationReversingAt o g x)
    (hf : ∀ x : M, o.IsOrientationReversingAt o f x) :
    g * f ∈ Diffeomorph.orientationPreservingSubgroup hn o := by
  rw [Diffeomorph.mem_orientationPreservingSubgroup_iff]
  intro x
  rw [Diffeomorph.coe_mul]
  exact (hg (f x)).comp (hf x)

/-- Conjugation by a globally orientation-reversing diffeomorphism `e : M ≃ₘ^n⟮I, J⟯ N` also
preserves global orientation preservation. -/
theorem isOrientationPreserving_diffCongr_of_reversing {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : ∀ x : M, o.IsOrientationReversingAt o' e x)
    (φ : TauCeti.Diff I M n) :
    (∀ y : N, o'.IsOrientationPreservingAt o' (Diffeomorph.diffCongr e φ) y) ↔
      ∀ x : M, o.IsOrientationPreservingAt o φ x := by
  have he_symm : ∀ y : N, o'.IsOrientationReversingAt o e.symm y := fun y ↦ by
    have h1 : o.IsOrientationPreservingAt (-o') e (e.symm y) :=
      (Orientation.isOrientationPreservingAt_neg_right _ _ _ _).mpr (he (e.symm y))
    exact (Orientation.isOrientationPreservingAt_neg_left _ _ _ _).mp (h1.diffeomorph_symm hn)
  constructor
  · intro h x
    have h' : o.IsOrientationPreservingAt o
        (Diffeomorph.diffCongr e.symm (Diffeomorph.diffCongr e φ)) x := by
      rw [Diffeomorph.diffCongr_apply]
      have hsymm_eq : e.symm.symm = e := Diffeomorph.ext fun _ ↦ rfl
      rw [hsymm_eq, Diffeomorph.coe_trans, Diffeomorph.coe_trans]
      have hcomp1 : o.IsOrientationReversingAt o' (⇑(Diffeomorph.diffCongr e φ) ∘ ⇑e) x :=
        (h (e x)).comp_reversing (he x)
      exact Orientation.IsOrientationReversingAt.comp
        (f := ⇑(Diffeomorph.diffCongr e φ) ∘ ⇑e) (x := x)
        (he_symm ((Diffeomorph.diffCongr e φ) (e x))) hcomp1
    rwa [← Diffeomorph.diffCongr_symm, MulEquiv.symm_apply_apply] at h'
  · intro h y
    rw [Diffeomorph.diffCongr_apply, Diffeomorph.coe_trans, Diffeomorph.coe_trans]
    have hcomp1 : o'.IsOrientationReversingAt o (⇑φ ∘ ⇑e.symm) y :=
      (h (e.symm y)).comp_reversing (he_symm y)
    exact Orientation.IsOrientationReversingAt.comp
      (f := ⇑φ ∘ ⇑e.symm) (x := y) (he (φ (e.symm y))) hcomp1

/-- Conjugation isomorphism `orientationPreservingSubgroup hn o ≃* orientationPreservingSubgroup
hn o'` induced by a globally orientation-reversing diffeomorphism `e`. -/
def orientationPreservingCongrOfReversing {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : ∀ x : M, o.IsOrientationReversingAt o' e x) :
    Diffeomorph.orientationPreservingSubgroup hn o ≃*
      Diffeomorph.orientationPreservingSubgroup hn o' where
  toFun φ := ⟨Diffeomorph.diffCongr e φ.1,
    (Diffeomorph.mem_orientationPreservingSubgroup_iff).mpr
      ((isOrientationPreserving_diffCongr_of_reversing hn he φ.1).mpr
        ((Diffeomorph.mem_orientationPreservingSubgroup_iff).mp φ.2))⟩
  invFun ψ := ⟨Diffeomorph.diffCongr e.symm ψ.1,
    (Diffeomorph.mem_orientationPreservingSubgroup_iff).mpr (by
      have he_symm : ∀ y : N, o'.IsOrientationReversingAt o e.symm y := fun y ↦ by
        have h1 : o.IsOrientationPreservingAt (-o') e (e.symm y) :=
          (Orientation.isOrientationPreservingAt_neg_right _ _ _ _).mpr (he (e.symm y))
        exact (Orientation.isOrientationPreservingAt_neg_left _ _ _ _).mp (h1.diffeomorph_symm hn)
      exact (isOrientationPreserving_diffCongr_of_reversing hn he_symm ψ.1).mpr
        ((Diffeomorph.mem_orientationPreservingSubgroup_iff).mp ψ.2))⟩
  left_inv φ := Subtype.ext <| by
    change Diffeomorph.diffCongr e.symm (Diffeomorph.diffCongr e φ.1) = φ.1
    rw [← Diffeomorph.diffCongr_symm, MulEquiv.symm_apply_apply]
  right_inv ψ := Subtype.ext <| by
    change Diffeomorph.diffCongr e (Diffeomorph.diffCongr e.symm ψ.1) = ψ.1
    rw [← Diffeomorph.diffCongr_symm, MulEquiv.apply_symm_apply]
  map_mul' φ₁ φ₂ := Subtype.ext <| map_mul (Diffeomorph.diffCongr e) φ₁.1 φ₂.1

/-- Evaluation of `orientationPreservingCongrOfReversing` on elements. -/
@[simp, grind =]
theorem coe_orientationPreservingCongrOfReversing_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : ∀ x : M, o.IsOrientationReversingAt o' e x)
    (φ : Diffeomorph.orientationPreservingSubgroup hn o) :
    (orientationPreservingCongrOfReversing hn he φ : TauCeti.Diff J N n) =
      Diffeomorph.diffCongr e φ.1 := (rfl)

/-- Pointwise evaluation of `orientationPreservingCongrOfReversing`. -/
theorem orientationPreservingCongrOfReversing_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] {ι : Type*} [Fintype ι] {n : ℕ∞ω} (hn : n ≠ 0)
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation J N ι}
    {e : M ≃ₘ^n⟮I, J⟯ N} (he : ∀ x : M, o.IsOrientationReversingAt o' e x)
    (φ : Diffeomorph.orientationPreservingSubgroup hn o) (y : N) :
    ((orientationPreservingCongrOfReversing hn he φ : TauCeti.Diff J N n) y) =
      e (φ.1 (e.symm y)) := by
  rw [coe_orientationPreservingCongrOfReversing_apply, Diffeomorph.diffCongr_apply_apply]

end CollarExtensionAndSubgroups

/-! ### 4. Sphere Bicollar Normal Reflection, Spherical Inversion & Ball Exterior -/

section SphereBicollarReflectionAndBallExterior

private def realNegDiffeomorph (k : ℕ∞ω) : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

private lemma isOrientationReversingAt_realNeg (k : ℕ∞ω)
    (oR : Manifold.Orientation 𝓘(ℝ) ℝ (Fin 1)) (t : ℝ) :
    oR.IsOrientationReversingAt oR (realNegDiffeomorph k) t := by
  apply TauCeti.Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg
  have hd : HasFDerivAt (fun x : ℝ ↦ -x) (-ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).neg
  change (fderiv ℝ (fun x : ℝ ↦ -x) t).det < 0
  rw [hd.fderiv]
  simp

/-- Normal coordinate reflection `(u, t) ↦ (u, -t)` on the sphere bicollar parameter space
`sphere (0 : E) 1 × ℝ`. -/
def sphereBicollarNormalReflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω) :
    (sphere (0 : E) 1 × ℝ) ≃ₘ^k⟮(𝓡 n).prod 𝓘(ℝ), (𝓡 n).prod 𝓘(ℝ)⟯ (sphere (0 : E) 1 × ℝ) :=
  (Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) k).prodCongr (realNegDiffeomorph k)

/-- Evaluation of `sphereBicollarNormalReflection`: fixes the sphere coordinate and negates the
normal coordinate. -/
@[simp, grind =]
theorem sphereBicollarNormalReflection_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω)
    (q : sphere (0 : E) 1 × ℝ) :
    sphereBicollarNormalReflection E n k q = (q.1, -q.2) := (rfl)

/-- `sphereBicollarNormalReflection` is an involution. -/
@[simp]
theorem sphereBicollarNormalReflection_symm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω) :
    (sphereBicollarNormalReflection E n k).symm = sphereBicollarNormalReflection E n k := by
  refine Diffeomorph.ext fun q ↦ (sphereBicollarNormalReflection E n k).injective ?_
  change sphereBicollarNormalReflection E n k ((sphereBicollarNormalReflection E n k).symm q) =
    sphereBicollarNormalReflection E n k (sphereBicollarNormalReflection E n k q)
  rw [Diffeomorph.apply_symm_apply]
  ext <;> simp

/-- The square of `sphereBicollarNormalReflection` is the identity `1`. -/
@[simp]
theorem sphereBicollarNormalReflection_sq (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω) :
    sphereBicollarNormalReflection E n k ^ 2 = 1 := by
  ext q <;> simp [sq]

/-- Composing `TauCeti.sphereBicollar φ r` with `sphereBicollarNormalReflection` produces the
reflected bicollar of the radius-`r` sphere. -/
theorem isBicollar_sphereBicollar_comp_reflection {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    [TopologicalSpace X] {φ : E → X} (hφ : IsOpenEmbedding φ) {r : ℝ} (hr : 0 < r) (k : ℕ∞ω) :
    TauCeti.IsBicollar (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E)))
      (TauCeti.sphereBicollar φ r ∘ sphereBicollarNormalReflection E n k) := by
  have hbic := hφ.isBicollar_sphereBicollar hr
  exact hbic.comp_prodMap_id_neg

/-- Under the reflected sphere bicollar, the ball exterior pulls back to the nonpositive half
`univ ×ˢ Iic 0`. -/
theorem preimage_sphereBicollar_reflection_ballExterior {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {φ : E → X} (hφ : Function.Injective φ) {r : ℝ} (hr : 0 < r) (k : ℕ∞ω) :
    (TauCeti.sphereBicollar φ r ∘ sphereBicollarNormalReflection E n k) ⁻¹'
        TauCeti.ballExterior φ r =
      Set.univ ×ˢ Set.Iic 0 := by
  ext ⟨u, t⟩
  simp only [Function.comp_apply, sphereBicollarNormalReflection_apply, Set.mem_preimage,
    TauCeti.mem_ballExterior, TauCeti.sphereBicollar_apply, hφ.mem_set_image,
    mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one, Set.mem_prod,
    Set.mem_univ, Set.mem_Iic, true_and, not_lt,
    Real.norm_of_nonneg (mul_pos hr (Real.exp_pos (-t))).le]
  rw [le_mul_iff_one_le_right hr, Real.one_le_exp_iff, Left.nonneg_neg_iff]

/-- **Sphere bicollar reflection orientation reversal**: on `sphere (0 : E) 1 × ℝ` equipped with
any product orientation `oS.prod oR`, the normal reflection `sphereBicollarNormalReflection E n k`
globally reverses orientation at every point. -/
theorem sphereBicollar_reflection_reversesOrientation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ∞ω)
    (oS : Manifold.Orientation (𝓡 n) (sphere (0 : E) 1) (Fin n))
    (oR : Manifold.Orientation 𝓘(ℝ) ℝ (Fin 1)) (q : sphere (0 : E) 1 × ℝ) :
    (oS.prod oR).IsOrientationReversingAt (oS.prod oR)
      (sphereBicollarNormalReflection E n k) q := by
  have hid : oS.IsOrientationPreservingAt oS (Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) k) q.1 := by
    simp
  have hneg : oR.IsOrientationPreservingAt (-oR) (realNegDiffeomorph k) q.2 :=
    (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right oR oR
      (realNegDiffeomorph k) q.2).mpr (isOrientationReversingAt_realNeg k oR q.2)
  have hprod := hid.prodMap hneg
  rw [TauCeti.Manifold.Orientation.prod_neg_right] at hprod
  exact (TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_right
    (oS.prod oR) (oS.prod oR) (sphereBicollarNormalReflection E n k) q).mp hprod

/-- The square of `sphereBicollarNormalReflection` belongs to
`Diffeomorph.orientationPreservingSubgroup`. -/
theorem sphereBicollarNormalReflection_sq_mem_preserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {k : ℕ∞ω} (hk : k ≠ 0)
    (oS : Manifold.Orientation (𝓡 n) (sphere (0 : E) 1) (Fin n))
    (oR : Manifold.Orientation 𝓘(ℝ) ℝ (Fin 1)) :
    sphereBicollarNormalReflection E n k ^ 2 ∈
      Diffeomorph.orientationPreservingSubgroup hk (oS.prod oR) :=
  orientationReversing_squared_mem_preserving hk (oS.prod oR)
    (sphereBicollar_reflection_reversesOrientation k oS oR)

/-- The canonical sphere bicollar `TauCeti.sphereBicollar id r` (`r > 0`) upgraded to a `C^k`
diffeomorphism from `sphere (0 : E) 1 × ℝ` onto the punctured space `({0}ᶜ : Opens E)`. -/
def sphereBicollarDiffeomorph (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (r : ℝ) (hr : 0 < r) (k : ℕ∞ω) :
    (sphere (0 : E) 1 × ℝ) ≃ₘ^k⟮(𝓡 n).prod 𝓘(ℝ), 𝓘(ℝ, E)⟯
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) where
  toFun q := ⟨TauCeti.sphereBicollar id r q, by
    change TauCeti.sphereBicollar id r q ≠ 0
    simp [TauCeti.sphereBicollar_apply, hr.ne', ne_zero_of_mem_unit_sphere q.1]⟩
  invFun x :=
    (⟨NormedSpace.normalize (x : E),
      mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩,
     Real.log (‖(x : E)‖ / r))
  left_inv q := by
    have hpos : 0 < r * Real.exp q.2 := mul_pos hr (Real.exp_pos q.2)
    have hnorm : ‖(r * Real.exp q.2) • (q.1 : E)‖ = r * Real.exp q.2 := by
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_of_nonneg hpos.le]
    ext
    · simp [TauCeti.sphereBicollar_apply, NormedSpace.normalize_smul_of_pos hpos,
        NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere q.1)]
    · simp [TauCeti.sphereBicollar_apply, hnorm, mul_div_cancel_left₀ _ hr.ne']
  right_inv x := by
    apply Subtype.ext
    have hx : (x : E) ≠ 0 := x.2
    have hpos : 0 < ‖(x : E)‖ / r := div_pos (norm_pos_iff.mpr hx) hr
    simp only [TauCeti.sphereBicollar_apply, id_eq, Real.exp_log hpos]
    have hmul : r * (‖(x : E)‖ / r) = ‖(x : E)‖ := by field_simp [hr.ne']
    rw [hmul, NormedSpace.norm_smul_normalize]
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    have hs : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) k
        (fun q : sphere (0 : E) 1 × ℝ ↦ (q.1 : E)) :=
      contMDiff_coe_sphere.comp contMDiff_fst
    have ht : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ) k
        (fun q : sphere (0 : E) 1 × ℝ ↦ r * Real.exp q.2) :=
      contMDiff_const.mul ((Real.contDiff_exp.contMDiff).comp contMDiff_snd)
    have hmul : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E) k
        (fun q : sphere (0 : E) 1 × ℝ ↦ (r * Real.exp q.2) • (q.1 : E)) := ht.smul hs
    simpa [Function.comp_def, TauCeti.sphereBicollar_apply] using hmul
  contMDiff_invFun := by
    have h1 : ContMDiff 𝓘(ℝ, E) (𝓡 n) k
        (fun x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) ↦
          (⟨NormedSpace.normalize (x : E),
            mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩ :
            sphere (0 : E) 1)) :=
      TauCeti.contMDiff_normalize_sphere
    have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k
        (fun x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) ↦
          Real.log (‖(x : E)‖ / r)) := by
      intro x
      have hx : (x : E) ≠ 0 := x.2
      have hnorm : ContDiffAt ℝ k (fun y : E ↦ ‖y‖) (x : E) :=
        contDiffAt_id.norm ℝ hx
      have hdiv : ContDiffAt ℝ k (fun y : E ↦ ‖y‖ / r) (x : E) :=
        hnorm.div_const r
      have hpos : ‖(x : E)‖ / r ≠ 0 := (div_pos (norm_pos_iff.mpr hx) hr).ne'
      have hcomp : ContDiffAt ℝ k (fun y : E ↦ Real.log (‖y‖ / r)) (x : E) :=
        hdiv.log hpos
      exact hcomp.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
    exact h1.prodMk h2

/-- Coercion of `sphereBicollarDiffeomorph` to `E` is `TauCeti.sphereBicollar id r`. -/
@[simp, grind =]
theorem sphereBicollarDiffeomorph_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (hr : 0 < r) (k : ℕ∞ω) (q : sphere (0 : E) 1 × ℝ) :
    (sphereBicollarDiffeomorph E n r hr k q : E) = TauCeti.sphereBicollar id r q := (rfl)

/-- Inverse of `sphereBicollarDiffeomorph` computes normalized direction and logarithmic radius. -/
@[simp]
theorem sphereBicollarDiffeomorph_symm_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (hr : 0 < r) (k : ℕ∞ω)
    (x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E)) :
    (sphereBicollarDiffeomorph E n r hr k).symm x =
      (⟨NormedSpace.normalize (x : E),
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩,
       Real.log (‖(x : E)‖ / r)) := (rfl)

/-- Spherical inversion across `sphere (0 : E) r` on `({0}ᶜ : Opens E)`, defined by conjugating
`sphereBicollarNormalReflection` along `sphereBicollarDiffeomorph`. -/
def sphereInversion (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (r : ℝ) (hr : 0 < r) (k : ℕ∞ω) :
    TauCeti.Diff 𝓘(ℝ, E) (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) k :=
  Diffeomorph.diffCongr (sphereBicollarDiffeomorph E n r hr k)
    (sphereBicollarNormalReflection E n k)

/-- Explicit ambient coordinate formula for `sphereInversion`: `x ↦ (r ^ 2 / ‖x‖ ^ 2) • x`. -/
@[simp, grind =]
theorem coe_sphereInversion_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (r : ℝ) (hr : 0 < r) (k : ℕ∞ω)
    (x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E)) :
    (sphereInversion E n r hr k x : E) = (r ^ 2 / ‖(x : E)‖ ^ 2) • (x : E) := by
  have hx : (x : E) ≠ 0 := x.2
  have hnorm : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpos : 0 < ‖(x : E)‖ / r := div_pos (norm_pos_iff.mpr hx) hr
  simp only [sphereInversion, Diffeomorph.diffCongr_apply_apply,
    sphereBicollarDiffeomorph_apply, sphereBicollarNormalReflection_apply,
    TauCeti.sphereBicollar_apply, id_eq]
  change (r * Real.exp (-Real.log (‖(x : E)‖ / r))) • (NormedSpace.normalize (x : E)) = _
  rw [Real.exp_neg, Real.exp_log hpos]
  calc
    (r * (‖(x : E)‖ / r)⁻¹) • NormedSpace.normalize (x : E)
        = (r ^ 2 / ‖(x : E)‖ ^ 2) • (‖(x : E)‖ • NormedSpace.normalize (x : E)) := by
          rw [smul_smul]
          congr 1
          field_simp [hr.ne', hnorm]
    _ = (r ^ 2 / ‖(x : E)‖ ^ 2) • (x : E) := by
          rw [NormedSpace.norm_smul_normalize]

/-- `sphereInversion` is an involution (`sphereInversion ^ 2 = 1`). -/
@[simp]
theorem sphereInversion_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (r : ℝ) (hr : 0 < r) (k : ℕ∞ω) :
    sphereInversion E n r hr k ^ 2 = 1 := by
  rw [sphereInversion, sq, ← map_mul, ← sq, sphereBicollarNormalReflection_sq, map_one]

/-- Spherical inversion fixes `sphere (0 : E) r` pointwise. -/
theorem sphereInversion_apply_of_mem_sphere (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (hr : 0 < r) (k : ℕ∞ω)
    {x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E)}
    (hx : (x : E) ∈ sphere (0 : E) r) :
    sphereInversion E n r hr k x = x := by
  apply Subtype.ext
  rw [coe_sphereInversion_apply]
  have hnx : ‖(x : E)‖ = r := mem_sphere_zero_iff_norm.mp hx
  rw [hnx, div_self (pow_ne_zero 2 hr.ne'), one_smul]

/-- Spherical inversion carries the punctured interior `closedBall 0 r \ {0}` onto `ballExterior id
r`. -/
theorem sphereInversion_preimage_ballExterior (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (hr : 0 < r) (k : ℕ∞ω) :
    sphereInversion E n r hr k ⁻¹' (Subtype.val ⁻¹' TauCeti.ballExterior (id : E → E) r) =
      Subtype.val ⁻¹' closedBall 0 r := by
  ext x
  have hnorm_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.2
  simp only [Set.mem_preimage, TauCeti.ballExterior_id, Set.mem_compl_iff,
    mem_ball_zero_iff, not_lt, mem_closedBall_zero_iff, coe_sphereInversion_apply,
    norm_smul, Real.norm_of_nonneg (div_nonneg (sq_nonneg r) (sq_nonneg ‖(x : E)‖))]
  have hsimp : r ^ 2 / ‖(x : E)‖ ^ 2 * ‖(x : E)‖ = r ^ 2 / ‖(x : E)‖ := by
    field_simp [hnorm_pos.ne']
  rw [hsimp, le_div_iff₀ hnorm_pos]
  constructor
  · intro h
    nlinarith [hr, hnorm_pos]
  · intro h
    nlinarith [hr, hnorm_pos]

/-- `sphereInversion` globally reverses the restricted orientation `oE.restrict _` on `({0}ᶜ :
Opens E)` for every ambient orientation `oE` on `E`. -/
theorem isOrientationReversing_sphereInversion (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (r : ℝ) (hr : 0 < r) {k : ℕ∞ω} (hk : k ≠ 0)
    (oE : Manifold.Orientation 𝓘(ℝ, E) E (Fin (n + 1))) :
    let oU := oE.restrict (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E)
    ∀ x, oU.IsOrientationReversingAt oU (sphereInversion E n r hr k) x := by
  intro oU x
  let Φ := sphereBicollarDiffeomorph E n r hr k
  let q := Φ.symm x
  let R := sphereBicollarNormalReflection E n k
  let oS : Manifold.Orientation (𝓡 n) (sphere (0 : E) 1) (Fin n) :=
    (_root_.Orientation.map (Fin (n + 1))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).toLinearEquiv
      (oE.orientationAt (0 : E))).sphereOrientation
  let oR : Manifold.Orientation 𝓘(ℝ) ℝ (Fin 1) := Manifold.Orientation.real
  have hconn : (oS.prod oR).orientationSign oU Φ q =
      (oS.prod oR).orientationSign oU Φ (R q) := by
    have hcont : Continuous (fun t : ℝ ↦ (q.1, t)) := continuous_const.prodMk continuous_id
    have hloc : IsLocallyConstant
        (fun t : ℝ ↦ (oS.prod oR).orientationSign oU Φ (q.1, t)) :=
      ((IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
        Orientation.eventually_orientationSign_eq
          (Φ.contMDiffAt.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk))
          (Φ.isInvertible_mfderiv hk)).comp_continuous hcont
    exact hloc.apply_eq_of_preconnectedSpace q.2 (-q.2)
  have hΦ_or : (oS.prod oR).IsOrientationPreservingAt oU Φ q ∨
      (oS.prod oR).IsOrientationReversingAt oU Φ q :=
    Orientation.isOrientationPreservingAt_or_isOrientationReversingAt (oS.prod oR) oU Φ q
      (Φ.mfderivToContinuousLinearEquiv hk q) (Φ.mfderivToContinuousLinearEquiv_coe hk)
  have hrev_R : (oS.prod oR).IsOrientationReversingAt (oS.prod oR) R q :=
    sphereBicollar_reflection_reversesOrientation k oS oR q
  have hcomp_eq : ⇑(sphereInversion E n r hr k) = (⇑Φ ∘ ⇑R) ∘ ⇑Φ.symm := by
    ext z
    simp [sphereInversion, Diffeomorph.diffCongr_apply_apply, Φ, R]
  rcases hΦ_or with hΦq | hΦq
  · have hΦRq : (oS.prod oR).IsOrientationPreservingAt oU Φ (R q) := by
      rw [← Orientation.orientationSign_eq_one_iff, ← hconn,
        Orientation.orientationSign_eq_one_iff]
      exact hΦq
    have hsymm : oU.IsOrientationPreservingAt (oS.prod oR) Φ.symm x := by
      have h' : (oS.prod oR).IsOrientationPreservingAt oU Φ (Φ.symm x) := hΦq
      exact h'.diffeomorph_symm hk
    rw [hcomp_eq]
    have hcomp1 : (oS.prod oR).IsOrientationReversingAt oU (⇑Φ ∘ ⇑R) (Φ.symm x) :=
      hΦRq.comp_reversing hrev_R
    exact Orientation.IsOrientationReversingAt.comp_preserving
      (f := ⇑Φ.symm) (x := x) hcomp1 hsymm
  · have hΦRq : (oS.prod oR).IsOrientationReversingAt oU Φ (R q) := by
      rw [← Orientation.orientationSign_eq_neg_one_iff, ← hconn,
        Orientation.orientationSign_eq_neg_one_iff]
      exact hΦq
    have hsymm : oU.IsOrientationReversingAt (oS.prod oR) Φ.symm x := by
      have h1 : (oS.prod oR).IsOrientationPreservingAt (-oU) Φ (Φ.symm x) :=
        (Orientation.isOrientationPreservingAt_neg_right _ _ _ _).mpr hΦq
      exact (Orientation.isOrientationPreservingAt_neg_left _ _ _ _).mp (h1.diffeomorph_symm hk)
    rw [hcomp_eq]
    have h1 : (oS.prod oR).IsOrientationPreservingAt oU (⇑Φ ∘ ⇑R) (Φ.symm x) :=
      hΦRq.comp hrev_R
    exact Orientation.IsOrientationPreservingAt.comp_reversing
      (f := ⇑Φ.symm) (x := x) h1 hsymm

/-- For any open embedding `φ : E → X` of a finite-dimensional inner product space into a Hausdorff
manifold and `r > 0`, the manifold boundary of `Topology.IsOpenEmbedding.ballExteriorChartedSpace`
coincides with the topological frontier `frontier (TauCeti.ballExterior φ r)`. -/
theorem ballExteriorChartedSpace_boundary_eq_frontier {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    {φ : E → X} (hφ : IsOpenEmbedding φ) {r : ℝ} (hr : 0 < r) :
    @ModelWithCorners.boundary _ _ _ _ _ _ _ (𝓡∂ (n + 1)) (TauCeti.ballExterior φ r) _
        (hφ.ballExteriorChartedSpace (n := n) hr) =
      Subtype.val ⁻¹' frontier (TauCeti.ballExterior φ r) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ n
  rw [hφ.boundary_ballExteriorChartedSpace hr, hφ.frontier_ballExterior hr.ne']

end SphereBicollarReflectionAndBallExterior

/-! ### 5. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:
outward-first normal (`r = -1`) gives `signBasis = +1` relative to `halfSpaceBoundaryOrientation`,
while inward-first (`r = 1`) reverses to `-1`. -/
theorem boundaryNormalEquiv_outwardFirst_witness_fin2 :
    let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    Orientation.signBasis o (boundaryNormalConsBasis b 0 (by norm_num : (-1 : ℝ) ≠ 0)) =
        Orientation.signBasis (Orientation.halfSpaceBoundaryOrientation o) b ∧
      Orientation.signBasis o (boundaryNormalConsBasis b 0 (by norm_num : (1 : ℝ) ≠ 0)) =
        -Orientation.signBasis (Orientation.halfSpaceBoundaryOrientation o) b :=
  ⟨boundaryNormalEquiv_outwardFirst_sign _ _ 0 (by norm_num),
   boundaryNormalEquiv_inwardFirst_sign _ _ 0 (by norm_num)⟩

/-- Concrete collar-extension and spherical-inversion orientation witnesses on
`ℝ × normalIioOpens 1` and `EuclideanSpace ℝ (Fin 2)`: collar extension of negation reverses
product orientation while its square lies in `Diffeomorph.orientationPreservingSubgroup`, and
`sphereInversion` reverses the restricted Euclidean orientation on `{0}ᶜ`. -/
theorem collarExtension_reversing_witness :
    let oR := Manifold.Orientation.real
    let oCol := oR.prod (normalIioOpensOrientation 1)
    let oE2 : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
      Manifold.Orientation.model (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)
    let oU := oE2.restrict (⟨{0}ᶜ, isOpen_compl_singleton⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (∃ f : TauCeti.Diff 𝓘(ℝ) ℝ ∞,
      (∀ p, oCol.IsOrientationReversingAt oCol (collarExtension 1 f) p) ∧
        collarExtension 1 f ^ 2 ∈
          Diffeomorph.orientationPreservingSubgroup (by simp : (∞ : ℕ∞ω) ≠ 0) oCol) ∧
      (∀ x, oU.IsOrientationReversingAt oU
        (@sphereInversion (EuclideanSpace ℝ (Fin 2)) _ _ 1 ⟨by simp⟩ 1 one_pos ∞) x) := by
  refine ⟨⟨realNegDiffeomorph ∞, ?_, ?_⟩, ?_⟩
  · exact (collarExtension_isOrientationReversing_iff (by simp) one_pos Manifold.Orientation.real
      Manifold.Orientation.real (realNegDiffeomorph ∞)).mpr
      (isOrientationReversingAt_realNeg ∞ Manifold.Orientation.real)
  · exact orientationReversing_squared_mem_preserving (by simp) _
      ((collarExtension_isOrientationReversing_iff (by simp) one_pos Manifold.Orientation.real
        Manifold.Orientation.real (realNegDiffeomorph ∞)).mpr
        (isOrientationReversingAt_realNeg ∞ Manifold.Orientation.real))
  · exact @isOrientationReversing_sphereInversion (EuclideanSpace ℝ (Fin 2)) _ _ _ 1 ⟨by simp⟩ 1
      one_pos ∞ (by simp) _

end Witnesses

end Topology.HalfSpaceBicollarOrientInterop

end
