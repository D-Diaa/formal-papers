/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.HopfLift
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Covering
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SL2Tilde.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sol.Basic

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Geometry.Manifold.Riemannian.ModelGeometry.SimplyConnected
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Topology.Homotopy.Covering

/-!
# Four-Dimensional Geometric Manifolds and Model Spaces

This module formalizes the nineteen closed-realizable four-dimensional model geometries in the
Filipkiewicz--Wall--Hillman classification, extending `TauCeti.ModelGeometry`. We construct the
five analytic left-invariant Riemannian 4-space models (`Nil4`, `Sol4Zero`, `Sol4One`,
`Sol4mn p`, `ComplexHyp2`), assemble `PaperLib.LowDimTopology.FourDimGeometry` with its uniform
manifold, Riemannian, dimension-four, and simple-connectedness instances, define
`PaperLib.LowDimTopology.HasGeometricStructure4D`, and prove basic classification properties
and finiteness of `FundamentalGroup M x` for compact geometries.

## Main declarations

* `PaperLib.LowDimTopology.Sol4Param`: integer parameters `(m, n)` and distinct positive
  eigenvalues `λ₁ < λ₂ < λ₃` of `t³ - m t² + n t - 1 = 0`.
* `PaperLib.LowDimTopology.Nil4`, `PaperLib.LowDimTopology.Sol4Zero`,
  `PaperLib.LowDimTopology.Sol4One`, `PaperLib.LowDimTopology.Sol4mn`,
  `PaperLib.LowDimTopology.ComplexHyp2`: the five new analytic Riemannian 4-space models.
* `PaperLib.LowDimTopology.FourDimGeometry`: the 19 closed-realizable 4D geometries.
* `PaperLib.LowDimTopology.HasGeometricStructure4D`: geometric structures on `FourDimGeometry`.
* `PaperLib.LowDimTopology.FourDimGeometry.IsCompact`,
  `PaperLib.LowDimTopology.FourDimGeometry.IsAspherical`,
  `PaperLib.LowDimTopology.FourDimGeometry.IsSolvableOrVirtuallyAbelian`,
  `PaperLib.LowDimTopology.FourDimGeometry.IsHyperbolic`,
  `PaperLib.LowDimTopology.FourDimGeometry.tableAmenableCategory`: classification predicates and
  amenable category table values.
* `PaperLib.LowDimTopology.HasGeometricStructure4D.finite_fundamentalGroup_of_isCompact`:
  finiteness of `FundamentalGroup M x` for spaces modeled on a compact 4D geometry.

## References

* J. A. Hillman, *Four-manifolds, geometries and knots*, Geom. Topol. Monogr. 5, Geometry &
  Topology Publications, Coventry (2002), doi:10.48550/arxiv.math/0212142.
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. 15 (1983), no. 5, 401–487,
  doi:10.1112/blms/15.5.401.
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Princeton Math. Ser. 35,
  Princeton Univ. Press (1997), doi:10.1515/9781400865321.
* C. T. C. Wall, *Geometric structures on compact complex analytic surfaces*, Topology 25 (1986),
  no. 2, 119–153, doi:10.1016/0040-9383(86)90035-2.
-/

public section

noncomputable section

open Bundle Manifold Metric Module Real Topology
open scoped ContDiff Manifold TauCeti

namespace PaperLib

namespace LowDimTopology

/-! ### 1. Coordinate Functionals and Norm Bound on `ℝ × ℝ × ℝ × ℝ` -/

private def xL : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private def yL : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private def zL : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def wL : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private theorem norm_mul_self_le_sq4 (v : ℝ × ℝ × ℝ × ℝ) :
    ‖v‖ * ‖v‖ ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
  have hv : ‖v‖ ≤ √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2) := by
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩⟩ <;>
      refine Real.abs_le_sqrt ?_ <;>
      nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2.1, sq_nonneg v.2.2.2]
  exact (mul_self_le_mul_self (norm_nonneg v) hv).trans (Real.mul_self_sqrt (by positivity)).le

private theorem isCoercive_diag4 (a₁ a₂ a₃ c : ℝ) (hc : 0 < c) (hc₁ : c ≤ a₁) (hc₂ : c ≤ a₂)
    (hc₃ : c ≤ a₃) (hc₄ : c ≤ 1) (f : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hf : ∀ v, f v v = a₁ * v.1 ^ 2 + a₂ * v.2.1 ^ 2 + a₃ * v.2.2.1 ^ 2 + v.2.2.2 ^ 2) :
    IsCoercive f := by
  refine ⟨c, hc, fun v ↦ ?_⟩
  have hv := norm_mul_self_le_sq4 v
  rw [hf, mul_assoc]
  calc c * (‖v‖ * ‖v‖) ≤ c * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hv hc.le
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right hc₁ (sq_nonneg v.1),
          mul_le_mul_of_nonneg_right hc₂ (sq_nonneg v.2.1),
          mul_le_mul_of_nonneg_right hc₃ (sq_nonneg v.2.2.1),
          mul_le_mul_of_nonneg_right hc₄ (sq_nonneg v.2.2.2)]

private theorem isCoercive_shear4 (d₁ d₂ d₃ c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hc₁ : c ≤ d₁) (hc₂ : c ≤ d₂) (hc₃ : c ≤ d₃) (hc₄ : c ≤ 1)
    (ξ : ℝ × ℝ × ℝ × ℝ → ℝ) (hξ : ∀ v, ξ v ^ 2 ≤ M * (v.1 ^ 2 + v.2.1 ^ 2))
    (f : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ)
    (hf : ∀ v, f v v = d₁ * v.1 ^ 2 + d₂ * v.2.1 ^ 2 + d₃ * (v.2.2.1 - ξ v) ^ 2 + v.2.2.2 ^ 2) :
    IsCoercive f := by
  refine ⟨c / (2 + 2 * M), by positivity, fun v ↦ ?_⟩
  have hquad : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 ≤
      (2 + 2 * M) * (v.1 ^ 2 + v.2.1 ^ 2 + (v.2.2.1 - ξ v) ^ 2) := by
    nlinarith [hξ v, sq_nonneg (v.2.2.1 - 2 * ξ v), sq_nonneg v.1, sq_nonneg v.2.1,
      sq_nonneg (v.2.2.1 - ξ v)]
  have hv := norm_mul_self_le_sq4 v
  rw [hf, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hmul : c * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2) ≤
      (2 + 2 * M) * (d₁ * v.1 ^ 2 + d₂ * v.2.1 ^ 2 + d₃ * (v.2.2.1 - ξ v) ^ 2 + v.2.2.2 ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hquad hc.le,
      mul_le_mul_of_nonneg_right (show 0 ≤ d₁ - c by linarith)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 * M) (sq_nonneg v.1)),
      mul_le_mul_of_nonneg_right (show 0 ≤ d₂ - c by linarith)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 * M) (sq_nonneg v.2.1)),
      mul_le_mul_of_nonneg_right (show 0 ≤ d₃ - c by linarith)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 2 * M) (sq_nonneg (v.2.2.1 - ξ v))),
      mul_le_mul_of_nonneg_right (show 0 ≤ 2 + 2 * M - c by linarith) (sq_nonneg v.2.2.2)]
  calc c * (‖v‖ * ‖v‖) ≤ c * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2) :=
        mul_le_mul_of_nonneg_left hv hc.le
    _ ≤ _ := by linear_combination hmul

/-! ### 2. Parameters for `Sol⁴_{m,n}` -/

/-- Parameters for the solvable 4-dimensional Lie geometry `Sol⁴_{m,n}`: integers `m ≠ n` and
three distinct positive real roots `lam₁ < lam₂ < lam₃` of `t³ - m t² + n t - 1 = 0`. -/
@[ext]
structure Sol4Param where
  /-- Quadratic coefficient of the characteristic cubic `t³ - m t² + n t - 1`. -/
  m : ℤ
  /-- Linear coefficient of the characteristic cubic `t³ - m t² + n t - 1`. -/
  n : ℤ
  /-- Distinctness `m ≠ n`, excluding the `1`-eigenvalue degeneracy `Sol³ × ℝ`. -/
  m_ne_n : m ≠ n
  /-- Smallest positive eigenvalue. -/
  lam₁ : ℝ
  /-- Middle positive eigenvalue. -/
  lam₂ : ℝ
  /-- Largest positive eigenvalue. -/
  lam₃ : ℝ
  /-- Positivity of `lam₁`. -/
  lam₁_pos : 0 < lam₁
  /-- Strict ordering `lam₁ < lam₂`. -/
  lam₁_lt_lam₂ : lam₁ < lam₂
  /-- Strict ordering `lam₂ < lam₃`. -/
  lam₂_lt_lam₃ : lam₂ < lam₃
  /-- `lam₁` is a root of `t³ - m t² + n t - 1 = 0`. -/
  root₁ : lam₁ ^ 3 - (m : ℝ) * lam₁ ^ 2 + (n : ℝ) * lam₁ - 1 = 0
  /-- `lam₂` is a root of `t³ - m t² + n t - 1 = 0`. -/
  root₂ : lam₂ ^ 3 - (m : ℝ) * lam₂ ^ 2 + (n : ℝ) * lam₂ - 1 = 0
  /-- `lam₃` is a root of `t³ - m t² + n t - 1 = 0`. -/
  root₃ : lam₃ ^ 3 - (m : ℝ) * lam₃ ^ 2 + (n : ℝ) * lam₃ - 1 = 0

namespace Sol4Param

/-- Positivity of the middle eigenvalue `lam₂`. -/
theorem lam₂_pos (p : Sol4Param) : 0 < p.lam₂ := p.lam₁_pos.trans p.lam₁_lt_lam₂
/-- Positivity of the largest eigenvalue `lam₃`. -/
theorem lam₃_pos (p : Sol4Param) : 0 < p.lam₃ := p.lam₂_pos.trans p.lam₂_lt_lam₃
/-- Non-unit middle eigenvalue `lam₂ ≠ 1`, since `m ≠ n`. -/
theorem lam₂_ne_one (p : Sol4Param) : p.lam₂ ≠ 1 := fun h1 ↦
  p.m_ne_n (Int.cast_injective (α := ℝ) (by have hr := p.root₂; rw [h1] at hr; linarith))

/-- First metric exponent `r₁ = log lam₁`. -/
def r₁ (p : Sol4Param) : ℝ := Real.log p.lam₁
/-- Second metric exponent `r₂ = log lam₂`. -/
def r₂ (p : Sol4Param) : ℝ := Real.log p.lam₂
/-- Third metric exponent `r₃ = log lam₃`. -/
def r₃ (p : Sol4Param) : ℝ := Real.log p.lam₃

/-- Definitional equation for `r₁`. -/
theorem r₁_def (p : Sol4Param) : p.r₁ = Real.log p.lam₁ := (rfl)
/-- Definitional equation for `r₂`. -/
theorem r₂_def (p : Sol4Param) : p.r₂ = Real.log p.lam₂ := (rfl)
/-- Definitional equation for `r₃`. -/
theorem r₃_def (p : Sol4Param) : p.r₃ = Real.log p.lam₃ := (rfl)

/-- Non-vanishing of `r₂`, distinguishing `Sol⁴_{m,n}` from `Sol³ × ℝ`. -/
theorem r₂_ne_zero (p : Sol4Param) : p.r₂ ≠ 0 := by
  rw [r₂_def, Real.log_ne_zero]
  exact ⟨p.lam₂_pos.ne', p.lam₂_ne_one, by linarith [p.lam₂_pos]⟩

/-- Strict monotonicity `r₁ < r₂`. -/
theorem r₁_lt_r₂ (p : Sol4Param) : p.r₁ < p.r₂ :=
  Real.log_lt_log p.lam₁_pos p.lam₁_lt_lam₂
/-- Strict monotonicity `r₂ < r₃`. -/
theorem r₂_lt_r₃ (p : Sol4Param) : p.r₂ < p.r₃ :=
  Real.log_lt_log p.lam₂_pos p.lam₂_lt_lam₃

/-- Vieta's product relation `lam₁ * lam₂ * lam₃ = 1` for the three distinct roots of
`t³ - m t² + n t - 1 = 0`. -/
theorem lam₁_mul_lam₂_mul_lam₃ (p : Sol4Param) : p.lam₁ * p.lam₂ * p.lam₃ = 1 := by
  have h12 : p.lam₂ - p.lam₁ ≠ 0 := sub_ne_zero.mpr p.lam₁_lt_lam₂.ne'
  have h23 : p.lam₃ - p.lam₂ ≠ 0 := sub_ne_zero.mpr p.lam₂_lt_lam₃.ne'
  have h13 : p.lam₃ - p.lam₁ ≠ 0 := sub_ne_zero.mpr (p.lam₁_lt_lam₂.trans p.lam₂_lt_lam₃).ne'
  have q12 : p.lam₂ ^ 2 + p.lam₂ * p.lam₁ + p.lam₁ ^ 2 -
      (p.m : ℝ) * (p.lam₂ + p.lam₁) + p.n = 0 :=
    mul_left_cancel₀ h12 (by linear_combination p.root₂ - p.root₁)
  have q23 : p.lam₃ ^ 2 + p.lam₃ * p.lam₂ + p.lam₂ ^ 2 -
      (p.m : ℝ) * (p.lam₃ + p.lam₂) + p.n = 0 :=
    mul_left_cancel₀ h23 (by linear_combination p.root₃ - p.root₂)
  have hm : p.lam₁ + p.lam₂ + p.lam₃ - p.m = 0 :=
    mul_left_cancel₀ h13 (by linear_combination q23 - q12)
  linear_combination p.root₁ - p.lam₁ * q12 + p.lam₁ * p.lam₂ * hm

/-- The sum of the metric exponents vanishes: `r₁ + r₂ + r₃ = 0`. -/
theorem r₁_add_r₂_add_r₃ (p : Sol4Param) : p.r₁ + p.r₂ + p.r₃ = 0 := by
  rw [r₁_def, r₂_def, r₃_def, ← Real.log_mul p.lam₁_pos.ne' p.lam₂_pos.ne',
    ← Real.log_mul (mul_pos p.lam₁_pos p.lam₂_pos).ne' p.lam₃_pos.ne',
    p.lam₁_mul_lam₂_mul_lam₃, Real.log_one]

/-- Non-vacuity witness for `Sol4Param`, given by the cubic `t³ - 6 t² + 7 t - 1 = 0`. -/
instance : Nonempty Sol4Param := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 - 6 * t ^ 2 + 7 * t - 1
  have hfc : Continuous f := by fun_prop
  have h1 : (0 : ℝ) ∈ Set.Icc (f (1 / 10 : ℝ)) (f (1 / 2 : ℝ)) := by norm_num [f]
  have h2 : (0 : ℝ) ∈ Set.Icc (f 2) (f 1) := by norm_num [f]
  have h3 : (0 : ℝ) ∈ Set.Icc (f 2) (f 5) := by norm_num [f]
  obtain ⟨a, ha, r1⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2) hfc.continuousOn h1
  obtain ⟨b, hb, r2⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hfc.continuousOn h2
  obtain ⟨c, hc, r3⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 5) hfc.continuousOn h3
  have ha_pos : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbc : b < c :=
    (lt_of_le_of_ne hb.2 fun h ↦ by subst h; norm_num [f] at r2).trans_le hc.1
  exact ⟨⟨6, 7, by decide, a, b, c, ha_pos, hab, hbc, by simpa [f] using r1, by simpa [f] using r2,
    by simpa [f] using r3⟩⟩
end Sol4Param
/-! ### 3. The Five New Four-Dimensional Model Spaces -/
/-! #### 3.1 `Nil4` -/

/-- The four-dimensional nilpotent Lie model geometry `Nil⁴` on `ℝ⁴`, carrying the left-invariant
metric `dx² + (dy - w dx)² + (dz - w dy + (w² / 2) dx)² + dw²`. -/
def Nil4 : Type := ℝ × ℝ × ℝ × ℝ

namespace Nil4

/-- The global coordinate equivalence of `Nil4` with `ℝ⁴`. -/
def toProd : Nil4 ≃ ℝ × ℝ × ℝ × ℝ := Equiv.refl _

instance : TopologicalSpace Nil4 := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))
instance : T2Space Nil4 := inferInstanceAs (T2Space (ℝ × ℝ × ℝ × ℝ))
instance : ContractibleSpace Nil4 := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ × ℝ))
instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) Nil4 :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω Nil4 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ))

/-- Construct a point of `Nil4` from coordinates `(x, y, z, w)`. -/
def mk (x y z w : ℝ) : Nil4 := toProd.symm (x, y, z, w)

/-- First coordinate of a point of `Nil4`. -/
def x (p : Nil4) : ℝ := (toProd p).1
/-- Second coordinate of a point of `Nil4`. -/
def y (p : Nil4) : ℝ := (toProd p).2.1
/-- Third coordinate of a point of `Nil4`. -/
def z (p : Nil4) : ℝ := (toProd p).2.2.1
/-- Fourth coordinate of a point of `Nil4`. -/
def w (p : Nil4) : ℝ := (toProd p).2.2.2

@[simp] theorem x_mk (a b c d : ℝ) : (mk a b c d).x = a := (rfl)
@[simp] theorem y_mk (a b c d : ℝ) : (mk a b c d).y = b := (rfl)
@[simp] theorem z_mk (a b c d : ℝ) : (mk a b c d).z = c := (rfl)
@[simp] theorem w_mk (a b c d : ℝ) : (mk a b c d).w = d := (rfl)
@[simp] theorem toProd_mk (a b c d : ℝ) : toProd (mk a b c d) = (a, b, c, d) := (rfl)
@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)
@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)
@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2.1 := (rfl)
@[simp] theorem w_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).w = r.2.2.2 := (rfl)

/-- A point of `Nil4` is determined by its four coordinates. -/
@[ext]
theorem ext {p q : Nil4} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) (hw : p.w = q.w) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

@[simp] theorem mk_x_y_z_w (p : Nil4) : mk p.x p.y p.z p.w = p := (rfl)

/-- The global coordinate diffeomorphism of `Nil4` with `ℝ⁴`. -/
def toProdDiffeomorph : Nil4 ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

private def form (t : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  xL.smulRight xL + (yL - t • xL).smulRight (yL - t • xL) +
    (zL - t • yL + ((2⁻¹ : ℝ) * t ^ 2) • xL).smulRight
      (zL - t • yL + ((2⁻¹ : ℝ) * t ^ 2) • xL) +
    wL.smulRight wL

private theorem form_apply (t : ℝ) (v u : ℝ × ℝ × ℝ × ℝ) :
    form t v u = v.1 * u.1 + (v.2.1 - t * v.1) * (u.2.1 - t * u.1) +
      (v.2.2.1 - t * v.2.1 + t ^ 2 / 2 * v.1) * (u.2.2.1 - t * u.2.1 + t ^ 2 / 2 * u.1) +
      v.2.2.2 * u.2.2.2 := by simp [form, xL, yL, zL, wL, div_eq_inv_mul]; ring

private theorem contDiff_form : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.2.2.2 := by
  have hw : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2 := wL.contDiff
  have h₂ : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ yL - r.2.2.2 • xL :=
    contDiff_const.sub (hw.smul contDiff_const)
  have h₃ : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦
      zL - r.2.2.2 • yL + ((2⁻¹ : ℝ) * r.2.2.2 ^ 2) • xL :=
    (contDiff_const.sub (hw.smul contDiff_const)).add
      ((contDiff_const.mul (hw.pow 2)).smul contDiff_const)
  exact ((contDiff_const.add (h₂.smulRight h₂)).add (h₃.smulRight h₃)).add contDiff_const

private theorem isCoercive_form (t : ℝ) : IsCoercive (form t) := by
  refine ⟨(3 + 3 * t ^ 2 + t ^ 4)⁻¹, by positivity, fun v ↦ ?_⟩
  have hv := norm_mul_self_le_sq4 v
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), form_apply]
  set u₁ := v.1; set u₂ := v.2.1 - t * v.1; set u₃ := v.2.2.1 - t * v.2.1 + t ^ 2 / 2 * v.1
  have hu₂ : v.2.1 = u₂ + t * u₁ := by ring
  have hu₃ : v.2.2.1 = u₃ + t * u₂ + t ^ 2 / 2 * u₁ := by ring
  have h₂ : v.2.1 ^ 2 ≤ 2 * u₂ ^ 2 + 2 * t ^ 2 * u₁ ^ 2 := by
    rw [hu₂]; nlinarith [sq_nonneg (u₂ - t * u₁)]
  have h₃ : v.2.2.1 ^ 2 ≤ 3 * u₃ ^ 2 + 3 * t ^ 2 * u₂ ^ 2 + 3 / 4 * t ^ 4 * u₁ ^ 2 := by
    rw [hu₃]; nlinarith [sq_nonneg (u₃ - t * u₂), sq_nonneg (u₃ - t ^ 2 / 2 * u₁),
      sq_nonneg (t * u₂ - t ^ 2 / 2 * u₁)]
  have ht4 : 0 ≤ t ^ 4 := by positivity
  nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, sq_nonneg v.2.2.2, sq_nonneg t,
    mul_nonneg (sq_nonneg t) (sq_nonneg u₃), mul_nonneg (sq_nonneg t) (sq_nonneg v.2.2.2),
    mul_nonneg ht4 (sq_nonneg u₂), mul_nonneg ht4 (sq_nonneg u₃),
    mul_nonneg ht4 (sq_nonneg v.2.2.2)]

/-- The analytic Riemannian metric of `Nil4`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
      (fun p : Nil4 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  TauCeti.coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.2.2.2) contDiff_form
    (fun r v u ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.2.2.2

@[simp]
theorem riemannianMetric_inner (p : Nil4) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v u =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1 +
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 -
            p.w * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 -
            p.w * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1) +
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.1 -
            p.w * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 +
            p.w ^ 2 / 2 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.1 -
            p.w * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 +
            p.w ^ 2 / 2 * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1) +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v u).trans (form_apply _ _ _)

instance : RiemannianBundle (fun p : Nil4 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
    (fun p : Nil4 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ × ℝ)
    (fun p : Nil4 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Definitional equation for the Riemannian inner product on `Nil4`. -/
theorem inner_def (p : Nil4) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    inner ℝ v u = riemannianMetric.inner p v u := (rfl)

end Nil4

/-! #### 3.2 `Sol4Zero` -/

/-- The solvable 4-dimensional Lie model geometry `Sol⁴₀` on `ℝ⁴`, carrying the left-invariant
metric `e^{2w}(dx² + dy²) + e^{-4w} dz² + dw²`. -/
def Sol4Zero : Type := ℝ × ℝ × ℝ × ℝ

namespace Sol4Zero

/-- The global coordinate equivalence of `Sol4Zero` with `ℝ⁴`. -/
def toProd : Sol4Zero ≃ ℝ × ℝ × ℝ × ℝ := Equiv.refl _

instance : TopologicalSpace Sol4Zero := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))
instance : T2Space Sol4Zero := inferInstanceAs (T2Space (ℝ × ℝ × ℝ × ℝ))
instance : ContractibleSpace Sol4Zero := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ × ℝ))
instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) Sol4Zero :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω Sol4Zero :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ))

/-- Construct a point of `Sol4Zero` from coordinates `(x, y, z, w)`. -/
def mk (x y z w : ℝ) : Sol4Zero := toProd.symm (x, y, z, w)

/-- First coordinate of a point of `Sol4Zero`. -/
def x (p : Sol4Zero) : ℝ := (toProd p).1
/-- Second coordinate of a point of `Sol4Zero`. -/
def y (p : Sol4Zero) : ℝ := (toProd p).2.1
/-- Third coordinate of a point of `Sol4Zero`. -/
def z (p : Sol4Zero) : ℝ := (toProd p).2.2.1
/-- Fourth coordinate of a point of `Sol4Zero`. -/
def w (p : Sol4Zero) : ℝ := (toProd p).2.2.2

@[simp] theorem x_mk (a b c d : ℝ) : (mk a b c d).x = a := (rfl)
@[simp] theorem y_mk (a b c d : ℝ) : (mk a b c d).y = b := (rfl)
@[simp] theorem z_mk (a b c d : ℝ) : (mk a b c d).z = c := (rfl)
@[simp] theorem w_mk (a b c d : ℝ) : (mk a b c d).w = d := (rfl)
@[simp] theorem toProd_mk (a b c d : ℝ) : toProd (mk a b c d) = (a, b, c, d) := (rfl)
@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)
@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)
@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2.1 := (rfl)
@[simp] theorem w_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).w = r.2.2.2 := (rfl)

/-- A point of `Sol4Zero` is determined by its four coordinates. -/
@[ext]
theorem ext {p q : Sol4Zero} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) (hw : p.w = q.w) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

@[simp] theorem mk_x_y_z_w (p : Sol4Zero) : mk p.x p.y p.z p.w = p := (rfl)

/-- The global coordinate diffeomorphism of `Sol4Zero` with `ℝ⁴`. -/
def toProdDiffeomorph : Sol4Zero ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

private def form (t : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (2 * t) • xL).smulRight xL + (exp (2 * t) • yL).smulRight yL +
    (exp (-4 * t) • zL).smulRight zL + wL.smulRight wL

private theorem form_apply (t : ℝ) (v u : ℝ × ℝ × ℝ × ℝ) :
    form t v u = exp (2 * t) * v.1 * u.1 + exp (2 * t) * v.2.1 * u.2.1 +
      exp (-4 * t) * v.2.2.1 * u.2.2.1 + v.2.2.2 * u.2.2.2 := by
  simp [form, xL, yL, zL, wL]

private theorem contDiff_form : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.2.2.2 := by
  have hw : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2 := wL.contDiff
  have ha : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * r.2.2.2) • xL).smulRight xL :=
    (((contDiff_const.mul hw).exp).smul_const xL).smulRight contDiff_const
  have hb : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * r.2.2.2) • yL).smulRight yL :=
    (((contDiff_const.mul hw).exp).smul_const yL).smulRight contDiff_const
  have hc : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (-4 * r.2.2.2) • zL).smulRight zL :=
    (((contDiff_const.mul hw).exp).smul_const zL).smulRight contDiff_const
  exact ((ha.add hb).add hc).add contDiff_const

private theorem isCoercive_form (t : ℝ) : IsCoercive (form t) :=
  isCoercive_diag4 (exp (2 * t)) (exp (2 * t)) (exp (-4 * t)) (exp (-4 * |t|)) (exp_pos _)
    (exp_le_exp.2 (by linarith [neg_abs_le t, abs_nonneg t]))
    (exp_le_exp.2 (by linarith [neg_abs_le t, abs_nonneg t]))
    (exp_le_exp.2 (by linarith [le_abs_self t]))
    (exp_le_one_iff.2 (by linarith [abs_nonneg t]))
    (form t) fun v ↦ by rw [form_apply]; ring

/-- The analytic Riemannian metric of `Sol4Zero`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
      (fun p : Sol4Zero ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  TauCeti.coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.2.2.2) contDiff_form
    (fun r v u ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.2.2.2

@[simp]
theorem riemannianMetric_inner (p : Sol4Zero) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v u =
      exp (2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1 +
        exp (2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 +
        exp (-4 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v u).trans (form_apply _ _ _)

instance : RiemannianBundle (fun p : Sol4Zero ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
    (fun p : Sol4Zero ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ × ℝ)
    (fun p : Sol4Zero ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Definitional equation for the Riemannian inner product on `Sol4Zero`. -/
theorem inner_def (p : Sol4Zero) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    inner ℝ v u = riemannianMetric.inner p v u := (rfl)

end Sol4Zero

/-! #### 3.3 `Sol4One` -/

/-- The solvable 4-dimensional Lie model geometry `Sol⁴₁` on `ℝ⁴`, carrying the left-invariant
metric `e^{-2w} dx² + e^{2w} dy² + (dz - x dy)² + dw²`. -/
def Sol4One : Type := ℝ × ℝ × ℝ × ℝ

namespace Sol4One

/-- The global coordinate equivalence of `Sol4One` with `ℝ⁴`. -/
def toProd : Sol4One ≃ ℝ × ℝ × ℝ × ℝ := Equiv.refl _

instance : TopologicalSpace Sol4One := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))
instance : T2Space Sol4One := inferInstanceAs (T2Space (ℝ × ℝ × ℝ × ℝ))
instance : ContractibleSpace Sol4One := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ × ℝ))
instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) Sol4One :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω Sol4One :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ))

/-- Construct a point of `Sol4One` from coordinates `(x, y, z, w)`. -/
def mk (x y z w : ℝ) : Sol4One := toProd.symm (x, y, z, w)

/-- First coordinate of a point of `Sol4One`. -/
def x (p : Sol4One) : ℝ := (toProd p).1
/-- Second coordinate of a point of `Sol4One`. -/
def y (p : Sol4One) : ℝ := (toProd p).2.1
/-- Third coordinate of a point of `Sol4One`. -/
def z (p : Sol4One) : ℝ := (toProd p).2.2.1
/-- Fourth coordinate of a point of `Sol4One`. -/
def w (p : Sol4One) : ℝ := (toProd p).2.2.2

@[simp] theorem x_mk (a b c d : ℝ) : (mk a b c d).x = a := (rfl)
@[simp] theorem y_mk (a b c d : ℝ) : (mk a b c d).y = b := (rfl)
@[simp] theorem z_mk (a b c d : ℝ) : (mk a b c d).z = c := (rfl)
@[simp] theorem w_mk (a b c d : ℝ) : (mk a b c d).w = d := (rfl)
@[simp] theorem toProd_mk (a b c d : ℝ) : toProd (mk a b c d) = (a, b, c, d) := (rfl)
@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)
@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)
@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2.1 := (rfl)
@[simp] theorem w_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).w = r.2.2.2 := (rfl)

/-- A point of `Sol4One` is determined by its four coordinates. -/
@[ext]
theorem ext {p q : Sol4One} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) (hw : p.w = q.w) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

@[simp] theorem mk_x_y_z_w (p : Sol4One) : mk p.x p.y p.z p.w = p := (rfl)

/-- The global coordinate diffeomorphism of `Sol4One` with `ℝ⁴`. -/
def toProdDiffeomorph : Sol4One ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

private def form (s t : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (-2 * t) • xL).smulRight xL + (exp (2 * t) • yL).smulRight yL +
    (zL - s • yL).smulRight (zL - s • yL) + wL.smulRight wL

private theorem form_apply (s t : ℝ) (v u : ℝ × ℝ × ℝ × ℝ) :
    form s t v u = exp (-2 * t) * v.1 * u.1 + exp (2 * t) * v.2.1 * u.2.1 +
      (v.2.2.1 - s * v.2.1) * (u.2.2.1 - s * u.2.1) + v.2.2.2 * u.2.2.2 := by
  simp [form, xL, yL, zL, wL]

private theorem contDiff_form : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.1 r.2.2.2 := by
  have hx : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 := xL.contDiff
  have hw : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2 := wL.contDiff
  have ha : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (-2 * r.2.2.2) • xL).smulRight xL :=
    (((contDiff_const.mul hw).exp).smul_const xL).smulRight contDiff_const
  have hb : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * r.2.2.2) • yL).smulRight yL :=
    (((contDiff_const.mul hw).exp).smul_const yL).smulRight contDiff_const
  have hL : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ zL - r.1 • yL :=
    contDiff_const.sub (hx.smul contDiff_const)
  exact ((ha.add hb).add (hL.smulRight hL)).add contDiff_const

private theorem isCoercive_form (s t : ℝ) : IsCoercive (form s t) :=
  isCoercive_shear4 (exp (-2 * t)) (exp (2 * t)) 1 (exp (-2 * |t|)) (s ^ 2)
    (exp_pos _) (sq_nonneg s)
    (exp_le_exp.2 (by linarith [le_abs_self t]))
    (exp_le_exp.2 (by linarith [neg_abs_le t]))
    (exp_le_one_iff.2 (by linarith [abs_nonneg t]))
    (exp_le_one_iff.2 (by linarith [abs_nonneg t]))
    (fun v ↦ s * v.2.1) (fun v ↦ by nlinarith [sq_nonneg (s * v.1)]) (form s t)
    fun v ↦ by rw [form_apply]; ring

/-- The analytic Riemannian metric of `Sol4One`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
      (fun p : Sol4One ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  TauCeti.coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.1 r.2.2.2) contDiff_form
    (fun r v u ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.1 r.2.2.2

@[simp]
theorem riemannianMetric_inner (p : Sol4One) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v u =
      exp (-2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1 +
        exp (2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 +
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.1 -
            p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.1 -
            p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1) +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v u).trans (form_apply _ _ _ _)

instance : RiemannianBundle (fun p : Sol4One ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
    (fun p : Sol4One ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ × ℝ)
    (fun p : Sol4One ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Definitional equation for the Riemannian inner product on `Sol4One`. -/
theorem inner_def (p : Sol4One) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    inner ℝ v u = riemannianMetric.inner p v u := (rfl)

end Sol4One

/-! #### 3.4 `Sol4mn` -/

/-- The solvable 4-dimensional Lie model geometry `Sol⁴_{m,n}` on `ℝ⁴` associated to
`p : Sol4Param`, carrying the left-invariant metric
`e^{2 r₁ w} dx² + e^{2 r₂ w} dy² + e^{2 r₃ w} dz² + dw²` with `rᵢ = log p.lamᵢ`. -/
def Sol4mn (_p : Sol4Param) : Type := ℝ × ℝ × ℝ × ℝ

namespace Sol4mn

variable {p : Sol4Param}

/-- The global coordinate equivalence of `Sol4mn p` with `ℝ⁴`. -/
def toProd : Sol4mn p ≃ ℝ × ℝ × ℝ × ℝ := Equiv.refl _

instance : TopologicalSpace (Sol4mn p) := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))
instance : T2Space (Sol4mn p) := inferInstanceAs (T2Space (ℝ × ℝ × ℝ × ℝ))
instance : ContractibleSpace (Sol4mn p) := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ × ℝ))
instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) (Sol4mn p) :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (Sol4mn p) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ))

/-- Construct a point of `Sol4mn p` from coordinates `(x, y, z, w)`. -/
def mk (p : Sol4Param) (x y z w : ℝ) : Sol4mn p := toProd.symm (x, y, z, w)

/-- First coordinate of a point of `Sol4mn p`. -/
def x (q : Sol4mn p) : ℝ := (toProd q).1
/-- Second coordinate of a point of `Sol4mn p`. -/
def y (q : Sol4mn p) : ℝ := (toProd q).2.1
/-- Third coordinate of a point of `Sol4mn p`. -/
def z (q : Sol4mn p) : ℝ := (toProd q).2.2.1
/-- Fourth coordinate of a point of `Sol4mn p`. -/
def w (q : Sol4mn p) : ℝ := (toProd q).2.2.2

@[simp] theorem x_mk (p : Sol4Param) (a b c d : ℝ) : (mk p a b c d).x = a := (rfl)
@[simp] theorem y_mk (p : Sol4Param) (a b c d : ℝ) : (mk p a b c d).y = b := (rfl)
@[simp] theorem z_mk (p : Sol4Param) (a b c d : ℝ) : (mk p a b c d).z = c := (rfl)
@[simp] theorem w_mk (p : Sol4Param) (a b c d : ℝ) : (mk p a b c d).w = d := (rfl)
@[simp] theorem toProd_mk (p : Sol4Param) (a b c d : ℝ) :
    toProd (mk p a b c d) = (a, b, c, d) := (rfl)
@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r : Sol4mn p).x = r.1 := (rfl)
@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r : Sol4mn p).y = r.2.1 := (rfl)
@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r : Sol4mn p).z = r.2.2.1 := (rfl)
@[simp] theorem w_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r : Sol4mn p).w = r.2.2.2 := (rfl)

/-- A point of `Sol4mn p` is determined by its four coordinates. -/
@[ext]
theorem ext {q₁ q₂ : Sol4mn p} (hx : q₁.x = q₂.x) (hy : q₁.y = q₂.y)
    (hz : q₁.z = q₂.z) (hw : q₁.w = q₂.w) : q₁ = q₂ :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

@[simp] theorem mk_x_y_z_w (q : Sol4mn p) : mk p q.x q.y q.z q.w = q := (rfl)

/-- The global coordinate diffeomorphism of `Sol4mn p` with `ℝ⁴`. -/
def toProdDiffeomorph (p : Sol4Param) :
    Sol4mn p ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph (p : Sol4Param) : ⇑(toProdDiffeomorph p) = toProd := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm (p : Sol4Param) :
    ⇑(toProdDiffeomorph p).symm = toProd.symm := (rfl)

private def form (p : Sol4Param) (t : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (2 * p.r₁ * t) • xL).smulRight xL + (exp (2 * p.r₂ * t) • yL).smulRight yL +
    (exp (2 * p.r₃ * t) • zL).smulRight zL + wL.smulRight wL

private theorem form_apply (p : Sol4Param) (t : ℝ) (v u : ℝ × ℝ × ℝ × ℝ) :
    form p t v u = exp (2 * p.r₁ * t) * v.1 * u.1 + exp (2 * p.r₂ * t) * v.2.1 * u.2.1 +
      exp (2 * p.r₃ * t) * v.2.2.1 * u.2.2.1 + v.2.2.2 * u.2.2.2 := by
  simp [form, xL, yL, zL, wL]

private theorem contDiff_form (p : Sol4Param) :
    ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ form p r.2.2.2 := by
  have hw : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2 := wL.contDiff
  have ha : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * p.r₁ * r.2.2.2) • xL).smulRight xL :=
    (((contDiff_const.mul hw).exp).smul_const xL).smulRight contDiff_const
  have hb : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * p.r₂ * r.2.2.2) • yL).smulRight yL :=
    (((contDiff_const.mul hw).exp).smul_const yL).smulRight contDiff_const
  have hc : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * p.r₃ * r.2.2.2) • zL).smulRight zL :=
    (((contDiff_const.mul hw).exp).smul_const zL).smulRight contDiff_const
  exact ((ha.add hb).add hc).add contDiff_const

private theorem isCoercive_form (p : Sol4Param) (t : ℝ) : IsCoercive (form p t) := by
  set M := |p.r₁| + |p.r₂| + |p.r₃|
  have hM : ∀ r : ℝ, |r| ≤ M → -2 * M * |t| ≤ 2 * r * t := fun r hr ↦ by
    have h1 : -(|r| * |t|) ≤ r * t := by simpa [abs_mul] using neg_abs_le (r * t)
    have h2 : |r| * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hr (abs_nonneg t)
    linarith
  exact isCoercive_diag4 (exp (2 * p.r₁ * t)) (exp (2 * p.r₂ * t)) (exp (2 * p.r₃ * t))
    (exp (-2 * M * |t|)) (exp_pos _)
    (exp_le_exp.2 (hM p.r₁ (by linarith [abs_nonneg p.r₂, abs_nonneg p.r₃])))
    (exp_le_exp.2 (hM p.r₂ (by linarith [abs_nonneg p.r₁, abs_nonneg p.r₃])))
    (exp_le_exp.2 (hM p.r₃ (by linarith [abs_nonneg p.r₁, abs_nonneg p.r₂])))
    (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [abs_nonneg p.r₁, abs_nonneg p.r₂, abs_nonneg p.r₃]) (abs_nonneg t)))
    (form p t) fun v ↦ by rw [form_apply]; ring

/-- The analytic Riemannian metric of `Sol4mn p`. -/
def riemannianMetric (p : Sol4Param) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
      (fun q : Sol4mn p ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :=
  TauCeti.coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ × ℝ ↦ form p r.2.2.2) (contDiff_form p)
    (fun r v u ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form p r.2.2.2

@[simp]
theorem riemannianMetric_inner (q : Sol4mn p) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :
    (riemannianMetric p).inner q v u =
      exp (2 * p.r₁ * q.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q u).1 +
        exp (2 * p.r₂ * q.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q u).2.1 +
        exp (2 * p.r₃ * q.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q v).2.2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q u).2.2.1 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q v).2.2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q u).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd q) v u).trans (form_apply _ _ _ _)

instance : RiemannianBundle (fun q : Sol4mn p ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :=
  ⟨(riemannianMetric p).toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
    (fun q : Sol4mn p ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric p)
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ × ℝ)
    (fun q : Sol4mn p ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :=
  Bundle.instIsContinuousRiemannianBundle (riemannianMetric p).toContinuousRiemannianMetric

/-- Definitional equation for the Riemannian inner product on `Sol4mn p`. -/
theorem inner_def (q : Sol4mn p) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q) :
    inner ℝ v u = (riemannianMetric p).inner q v u := (rfl)

end Sol4mn

/-! #### 3.5 `ComplexHyp2` -/

/-- Complex hyperbolic 2-space `ℂℍ²` in Siegel/horospherical coordinates on `ℝ⁴`, carrying the
Bergman metric `e^{2w}(dx² + dy²) + e^{4w}(dz - (x dy - y dx))² + dw²`. -/
def ComplexHyp2 : Type := ℝ × ℝ × ℝ × ℝ

namespace ComplexHyp2
/-- The global coordinate equivalence of `ComplexHyp2` with `ℝ⁴`. -/
def toProd : ComplexHyp2 ≃ ℝ × ℝ × ℝ × ℝ := Equiv.refl _
instance : TopologicalSpace ComplexHyp2 := inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))
instance : T2Space ComplexHyp2 := inferInstanceAs (T2Space (ℝ × ℝ × ℝ × ℝ))
instance : ContractibleSpace ComplexHyp2 := inferInstanceAs (ContractibleSpace (ℝ × ℝ × ℝ × ℝ))
instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) ComplexHyp2 :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))
instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω ComplexHyp2 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ))
/-- Construct a point of `ComplexHyp2` from coordinates `(x, y, z, w)`. -/
def mk (x y z w : ℝ) : ComplexHyp2 := toProd.symm (x, y, z, w)
/-- First coordinate of a point of `ComplexHyp2`. -/
def x (p : ComplexHyp2) : ℝ := (toProd p).1
/-- Second coordinate of a point of `ComplexHyp2`. -/
def y (p : ComplexHyp2) : ℝ := (toProd p).2.1
/-- Third coordinate of a point of `ComplexHyp2`. -/
def z (p : ComplexHyp2) : ℝ := (toProd p).2.2.1
/-- Fourth coordinate of a point of `ComplexHyp2`. -/
def w (p : ComplexHyp2) : ℝ := (toProd p).2.2.2

@[simp] theorem x_mk (a b c d : ℝ) : (mk a b c d).x = a := (rfl)
@[simp] theorem y_mk (a b c d : ℝ) : (mk a b c d).y = b := (rfl)
@[simp] theorem z_mk (a b c d : ℝ) : (mk a b c d).z = c := (rfl)
@[simp] theorem w_mk (a b c d : ℝ) : (mk a b c d).w = d := (rfl)
@[simp] theorem toProd_mk (a b c d : ℝ) : toProd (mk a b c d) = (a, b, c, d) := (rfl)
@[simp] theorem x_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).x = r.1 := (rfl)
@[simp] theorem y_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).y = r.2.1 := (rfl)
@[simp] theorem z_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).z = r.2.2.1 := (rfl)
@[simp] theorem w_toProd_symm (r : ℝ × ℝ × ℝ × ℝ) : (toProd.symm r).w = r.2.2.2 := (rfl)

/-- A point of `ComplexHyp2` is determined by its four coordinates. -/
@[ext]
theorem ext {p q : ComplexHyp2} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) (hw : p.w = q.w) : p = q :=
  toProd.injective (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

@[simp] theorem mk_x_y_z_w (p : ComplexHyp2) : mk p.x p.y p.z p.w = p := (rfl)

/-- The global coordinate diffeomorphism of `ComplexHyp2` with `ℝ⁴`. -/
def toProdDiffeomorph :
    ComplexHyp2 ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ × ℝ) where
  toEquiv := toProd
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph : ⇑toProdDiffeomorph = toProd := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm : ⇑toProdDiffeomorph.symm = toProd.symm := (rfl)

private def form (a b t : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (exp (2 * t) • xL).smulRight xL + (exp (2 * t) • yL).smulRight yL +
    (exp (4 * t) • (zL - (a • yL - b • xL))).smulRight (zL - (a • yL - b • xL)) +
    wL.smulRight wL

private theorem form_apply (a b t : ℝ) (v u : ℝ × ℝ × ℝ × ℝ) :
    form a b t v u = exp (2 * t) * v.1 * u.1 + exp (2 * t) * v.2.1 * u.2.1 +
      exp (4 * t) * (v.2.2.1 - (a * v.2.1 - b * v.1)) *
        (u.2.2.1 - (a * u.2.1 - b * u.1)) +
      v.2.2.2 * u.2.2.2 := by
  simp [form, xL, yL, zL, wL]

private theorem contDiff_form :
    ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.1 r.2.1 r.2.2.2 := by
  have hx : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.1 := xL.contDiff
  have hy : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.1 := yL.contDiff
  have hw : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2 := wL.contDiff
  have ha : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * r.2.2.2) • xL).smulRight xL :=
    (((contDiff_const.mul hw).exp).smul_const xL).smulRight contDiff_const
  have hb : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ (exp (2 * r.2.2.2) • yL).smulRight yL :=
    (((contDiff_const.mul hw).exp).smul_const yL).smulRight contDiff_const
  have hL : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦ zL - (r.1 • yL - r.2.1 • xL) :=
    contDiff_const.sub ((hx.smul contDiff_const).sub (hy.smul contDiff_const))
  have hc : ContDiff ℝ ω fun r : ℝ × ℝ × ℝ × ℝ ↦
      (exp (4 * r.2.2.2) • (zL - (r.1 • yL - r.2.1 • xL))).smulRight
        (zL - (r.1 • yL - r.2.1 • xL)) :=
    (((contDiff_const.mul hw).exp).smul hL).smulRight hL
  exact ((ha.add hb).add hc).add contDiff_const

private theorem isCoercive_form (a b t : ℝ) : IsCoercive (form a b t) :=
  isCoercive_shear4 (exp (2 * t)) (exp (2 * t)) (exp (4 * t)) (exp (-4 * |t|)) (a ^ 2 + b ^ 2)
    (exp_pos _) (by positivity)
    (exp_le_exp.2 (by linarith [neg_abs_le t, abs_nonneg t]))
    (exp_le_exp.2 (by linarith [neg_abs_le t, abs_nonneg t]))
    (exp_le_exp.2 (by linarith [neg_abs_le t, abs_nonneg t]))
    (exp_le_one_iff.2 (by linarith [abs_nonneg t]))
    (fun v ↦ a * v.2.1 - b * v.1)
    (fun v ↦ by nlinarith [sq_nonneg (a * v.1 + b * v.2.1)]) (form a b t)
    fun v ↦ by rw [form_apply]; ring

/-- The analytic Bergman Riemannian metric of `ComplexHyp2`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
      (fun p : ComplexHyp2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  TauCeti.coerciveRiemannianMetric (fun r : ℝ × ℝ × ℝ × ℝ ↦ form r.1 r.2.1 r.2.2.2) contDiff_form
    (fun r v u ↦ by rw [form_apply, form_apply]; ring) fun r ↦ isCoercive_form r.1 r.2.1 r.2.2.2

@[simp]
theorem riemannianMetric_inner (p : ComplexHyp2) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    riemannianMetric.inner p v u =
      exp (2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1 +
        exp (2 * p.w) * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 +
        exp (4 * p.w) * ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.1 -
            (p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.1 -
              p.y * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).1)) *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.1 -
            (p.x * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.1 -
              p.y * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).1)) +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p v).2.2.2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p u).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v u).trans (form_apply _ _ _ _ _)

instance : RiemannianBundle (fun p : ComplexHyp2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩
instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ × ℝ)
    (fun p : ComplexHyp2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric
instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ × ℝ)
    (fun p : ComplexHyp2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- Definitional equation for the Riemannian inner product on `ComplexHyp2`. -/
theorem inner_def (p : ComplexHyp2) (v u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p) :
    inner ℝ v u = riemannianMetric.inner p v u := (rfl)

end ComplexHyp2

/-! ### 4. The Nineteen Closed-Realizable 4D Model Geometries -/

/-- The nineteen closed-realizable four-dimensional model geometries in the
Filipkiewicz--Wall--Hillman classification. -/
inductive FourDimGeometry
  /-- The round four-sphere `S⁴`. -/
  | s4
  /-- Complex projective plane `ℂP²` with the Fubini--Study metric. -/
  | cp2
  /-- Product `S² × S²`. -/
  | s2ProdS2
  /-- Product `S² × ℝ²`. -/
  | s2ProdR2
  /-- Product `S³ × ℝ`. -/
  | s3ProdR
  /-- Four-dimensional nilpotent Lie geometry `Nil⁴`. -/
  | nil4
  /-- Solvable Lie geometry `Sol⁴_{m,n}` parameterized by `p : Sol4Param`. -/
  | sol4mn (p : Sol4Param)
  /-- Solvable Lie geometry `Sol⁴₀`. -/
  | sol4Zero
  /-- Solvable Lie geometry `Sol⁴₁`. -/
  | sol4One
  /-- Product `Sol³ × ℝ`. -/
  | sol3ProdR
  /-- Product `Nil³ × ℝ`. -/
  | nil3ProdR
  /-- Euclidean four-space `ℝ⁴`. -/
  | r4
  /-- Product `S² × ℍ²`. -/
  | s2ProdH2
  /-- Product `ℍ² × ℝ²`. -/
  | h2ProdR2
  /-- Product `SL₂ℝ~ × ℝ`. -/
  | sl2TildeProdR
  /-- Product `ℍ³ × ℝ`. -/
  | h3ProdR
  /-- Real hyperbolic four-space `ℍ⁴`. -/
  | h4
  /-- Complex hyperbolic two-space `ℂℍ²`. -/
  | ch2
  /-- Product `ℍ² × ℍ²`. -/
  | h2ProdH2

namespace FourDimGeometry

/-- The concrete Riemannian manifold underlying a four-dimensional model geometry. -/
abbrev Space : FourDimGeometry → Type
  | .s4 => Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
  | .cp2 => TauCeti.ComplexProjectiveSpace 2
  | .s2ProdS2 =>
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  | .s2ProdR2 =>
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)
  | .s3ProdR => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ
  | .nil4 => Nil4
  | .sol4mn p => Sol4mn p
  | .sol4Zero => Sol4Zero
  | .sol4One => Sol4One
  | .sol3ProdR => TauCeti.Sol × ℝ
  | .nil3ProdR => TauCeti.Nil × ℝ
  | .r4 => EuclideanSpace ℝ (Fin 4)
  | .s2ProdH2 =>
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × TauCeti.UpperHalfSpace ℝ
  | .h2ProdR2 => TauCeti.UpperHalfSpace ℝ × EuclideanSpace ℝ (Fin 2)
  | .sl2TildeProdR => TauCeti.SL2Tilde × ℝ
  | .h3ProdR => TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2)) × ℝ
  | .h4 => TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 3))
  | .ch2 => ComplexHyp2
  | .h2ProdH2 => TauCeti.UpperHalfSpace ℝ × TauCeti.UpperHalfSpace ℝ

/-- The four-dimensional real normed vector space modeling tangent spaces of `G.Space`. -/
abbrev ModelSpace : FourDimGeometry → Type
  | .s4 => EuclideanSpace ℝ (Fin 4)
  | .cp2 => Fin 2 → ℂ
  | .s2ProdS2 => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | .s2ProdR2 => EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | .s3ProdR => EuclideanSpace ℝ (Fin 3) × ℝ
  | .nil4 => ℝ × ℝ × ℝ × ℝ
  | .sol4mn _ => ℝ × ℝ × ℝ × ℝ
  | .sol4Zero => ℝ × ℝ × ℝ × ℝ
  | .sol4One => ℝ × ℝ × ℝ × ℝ
  | .sol3ProdR => (ℝ × ℝ × ℝ) × ℝ
  | .nil3ProdR => (ℝ × ℝ × ℝ) × ℝ
  | .r4 => EuclideanSpace ℝ (Fin 4)
  | .s2ProdH2 => EuclideanSpace ℝ (Fin 2) × WithLp 2 (ℝ × ℝ)
  | .h2ProdR2 => WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)
  | .sl2TildeProdR => (ℝ × ℝ × ℝ) × ℝ
  | .h3ProdR => WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ
  | .h4 => WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)
  | .ch2 => ℝ × ℝ × ℝ × ℝ
  | .h2ProdH2 => WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)

instance (G : FourDimGeometry) : NormedAddCommGroup G.ModelSpace := by cases G <;> infer_instance

instance (G : FourDimGeometry) : NormedSpace ℝ G.ModelSpace := by cases G <;> infer_instance

instance (G : FourDimGeometry) : FiniteDimensional ℝ G.ModelSpace := by cases G <;> infer_instance

/-- The topological chart target space for `G.Space`, using `ModelProd` on products. -/
abbrev ChartSpace : FourDimGeometry → Type
  | .s2ProdS2 => ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  | .s2ProdR2 => ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  | .s3ProdR => ModelProd (EuclideanSpace ℝ (Fin 3)) ℝ
  | .sol3ProdR => ModelProd (ℝ × ℝ × ℝ) ℝ
  | .nil3ProdR => ModelProd (ℝ × ℝ × ℝ) ℝ
  | .s2ProdH2 => ModelProd (EuclideanSpace ℝ (Fin 2)) (WithLp 2 (ℝ × ℝ))
  | .h2ProdR2 => ModelProd (WithLp 2 (ℝ × ℝ)) (EuclideanSpace ℝ (Fin 2))
  | .sl2TildeProdR => ModelProd (ℝ × ℝ × ℝ) ℝ
  | .h3ProdR => ModelProd (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) ℝ
  | .h2ProdH2 => ModelProd (WithLp 2 (ℝ × ℝ)) (WithLp 2 (ℝ × ℝ))
  | G => G.ModelSpace

instance (G : FourDimGeometry) : TopologicalSpace G.ChartSpace := by cases G <;> infer_instance

/-- The boundaryless model with corners for `G.Space`. -/
abbrev model (G : FourDimGeometry) : ModelWithCorners ℝ G.ModelSpace G.ChartSpace :=
  match G with
  | .s4 => 𝓡 4
  | .cp2 => 𝓘(ℝ, Fin 2 → ℂ)
  | .s2ProdS2 => (𝓡 2).prod (𝓡 2)
  | .s2ProdR2 => (𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  | .s3ProdR => (𝓡 3).prod 𝓘(ℝ, ℝ)
  | .nil4 => 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
  | .sol4mn _ => 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
  | .sol4Zero => 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
  | .sol4One => 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
  | .sol3ProdR => 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ)
  | .nil3ProdR => 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ)
  | .r4 => 𝓡 4
  | .s2ProdH2 => (𝓡 2).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
  | .h2ProdR2 => 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
  | .sl2TildeProdR => 𝓘(ℝ, ℝ × ℝ × ℝ).prod 𝓘(ℝ, ℝ)
  | .h3ProdR => 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)).prod 𝓘(ℝ, ℝ)
  | .h4 => 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ))
  | .ch2 => 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
  | .h2ProdH2 => 𝓘(ℝ, WithLp 2 (ℝ × ℝ)).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))

instance (G : FourDimGeometry) : TopologicalSpace G.Space := by cases G <;> infer_instance

instance (G : FourDimGeometry) : Nonempty G.Space := by
  cases G with
  | s4 => exact NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  | cp2 => exact ⟨TauCeti.ComplexProjectiveSpace.mk 2
      ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  | s2ProdS2 =>
      have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
      infer_instance
  | s2ProdR2 =>
      have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
      infer_instance
  | s3ProdR =>
      have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
      infer_instance
  | nil4 => exact ⟨Nil4.mk 0 0 0 0⟩
  | sol4mn p => exact ⟨Sol4mn.mk p 0 0 0 0⟩
  | sol4Zero => exact ⟨Sol4Zero.mk 0 0 0 0⟩
  | sol4One => exact ⟨Sol4One.mk 0 0 0 0⟩
  | sol3ProdR => exact ⟨(TauCeti.Sol.mk 0 0 0, 0)⟩
  | nil3ProdR => exact ⟨(TauCeti.Nil.mk 0 0 0, 0)⟩
  | r4 => infer_instance
  | s2ProdH2 =>
      have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
      exact ⟨(Classical.arbitrary _, TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp))⟩
  | h2ProdR2 =>
      exact ⟨(TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp), 0)⟩
  | sl2TildeProdR => exact ⟨(TauCeti.SL2Tilde.mk 0 0 0, 0)⟩
  | h3ProdR =>
      exact ⟨(TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp), 0)⟩
  | h4 => exact ⟨TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp)⟩
  | ch2 => exact ⟨ComplexHyp2.mk 0 0 0 0⟩
  | h2ProdH2 =>
      exact ⟨(TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp),
        TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp))⟩

instance (G : FourDimGeometry) : T2Space G.Space := by cases G <;> infer_instance

instance (G : FourDimGeometry) : ChartedSpace G.ChartSpace G.Space := by
  cases G <;> infer_instance

instance (G : FourDimGeometry) : LocallyCompactSpace G.Space := by
  have : LocallyCompactSpace G.ChartSpace := by
    cases G with
    | s2ProdS2 | s2ProdR2 => exact inferInstanceAs
        (LocallyCompactSpace (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    | s3ProdR => exact inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin 3) × ℝ))
    | sol3ProdR | nil3ProdR | sl2TildeProdR =>
        exact inferInstanceAs (LocallyCompactSpace ((ℝ × ℝ × ℝ) × ℝ))
    | s2ProdH2 =>
        exact inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin 2) × WithLp 2 (ℝ × ℝ)))
    | h2ProdR2 =>
        exact inferInstanceAs (LocallyCompactSpace (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)))
    | h3ProdR => exact inferInstanceAs
        (LocallyCompactSpace (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    | h2ProdH2 => exact inferInstanceAs (LocallyCompactSpace (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))
    | _ => infer_instance
  exact ChartedSpace.locallyCompactSpace G.ChartSpace G.Space

instance (G : FourDimGeometry) : LocallyPathConnectedSpace G.Space := by
  have : LocallyPathConnectedSpace G.ChartSpace := by
    cases G with
    | s2ProdS2 | s2ProdR2 => exact inferInstanceAs
        (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    | s3ProdR => exact inferInstanceAs (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3) × ℝ))
    | sol3ProdR | nil3ProdR | sl2TildeProdR =>
        exact inferInstanceAs (LocallyPathConnectedSpace ((ℝ × ℝ × ℝ) × ℝ))
    | s2ProdH2 => exact inferInstanceAs
        (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2) × WithLp 2 (ℝ × ℝ)))
    | h2ProdR2 => exact inferInstanceAs
        (LocallyPathConnectedSpace (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)))
    | h3ProdR => exact inferInstanceAs
        (LocallyPathConnectedSpace (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    | h2ProdH2 =>
        exact inferInstanceAs (LocallyPathConnectedSpace (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)))
    | _ => infer_instance
  exact ChartedSpace.locallyPathConnectedSpace G.ChartSpace G.Space

instance (G : FourDimGeometry) : IsManifold G.model ω G.Space := by
  cases G with
  | cp2 =>
      apply isManifold_of_contDiffOn
      intro e e' he he'
      obtain ⟨k, rfl⟩ := (TauCeti.ComplexProjectiveSpace.mem_atlas_iff e).1 he
      obtain ⟨l, rfl⟩ := (TauCeti.ComplexProjectiveSpace.mem_atlas_iff e').1 he'
      simpa using
        (TauCeti.ComplexProjectiveSpace.contDiffOn_affineChart_transition k l ω).restrict_scalars ℝ
  | _ => infer_instance

instance (G : FourDimGeometry) : G.model.Boundaryless := by cases G <;> infer_instance

instance (G : FourDimGeometry) :
    RiemannianBundle (fun x : G.Space ↦ TangentSpace G.model x) := by
  cases G <;> infer_instance

instance (G : FourDimGeometry) :
    IsContMDiffRiemannianBundle G.model ∞ G.ModelSpace
      (fun x : G.Space ↦ TangentSpace G.model x) := by
  cases G with
  | cp2 => exact TauCeti.ComplexProjectiveSpace.instIsContMDiffRiemannianBundle 2
  | nil4 =>
      exact inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (ℝ × ℝ × ℝ × ℝ) (fun p : Nil4 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p))
  | sol4mn p =>
      exact inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (ℝ × ℝ × ℝ × ℝ) (fun q : Sol4mn p ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) q))
  | sol4Zero =>
      exact inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (ℝ × ℝ × ℝ × ℝ) (fun p : Sol4Zero ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p))
  | sol4One =>
      exact inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (ℝ × ℝ × ℝ × ℝ) (fun p : Sol4One ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p))
  | ch2 =>
      exact inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (ℝ × ℝ × ℝ × ℝ) (fun p : ComplexHyp2 ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) p))
  | s2ProdS2 | s2ProdR2 | s3ProdR | sol3ProdR | nil3ProdR
  | s2ProdH2 | h2ProdR2 | sl2TildeProdR | h3ProdR | h2ProdH2 =>
      exact TauCeti.Manifold.instIsContMDiffRiemannianBundleProd
  | _ => infer_instance

instance (G : FourDimGeometry) :
    IsContinuousRiemannianBundle G.ModelSpace (fun x : G.Space ↦ TangentSpace G.model x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := G.model) (n := ∞)

/-- Every model geometry in `FourDimGeometry` has real dimension four. -/
@[simp]
theorem finrank_modelSpace (G : FourDimGeometry) : finrank ℝ G.ModelSpace = 4 := by
  cases G with
  | s4 | r4 => simp
  | cp2 => simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  | s2ProdS2 | s2ProdR2 | s3ProdR | nil4 | sol4mn _ | sol4Zero | sol4One
  | ch2 | sol3ProdR | nil3ProdR | sl2TildeProdR => simp [Module.finrank_prod]
  | s2ProdH2 | h2ProdR2 | h2ProdH2 =>
      simp [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq]
  | h3ProdR =>
      simp [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).finrank_eq]
  | h4 =>
      exact (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3) × ℝ)).finrank_eq.trans
        (by simp [Module.finrank_prod])

/-- Every four-dimensional model space `G.Space` is simply connected. -/
instance instSimplyConnectedSpace (G : FourDimGeometry) : SimplyConnectedSpace G.Space := by
  cases G with
  | s4 => exact TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by decide)
  | s2ProdS2 | s2ProdR2 | s2ProdH2 =>
      have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
      infer_instance
  | s3ProdR =>
      have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by decide)
      infer_instance
  | _ => infer_instance

end FourDimGeometry

/-! ### 5. Geometric Structures Modeled on a 4D Geometry -/

/-- A topological space `M` has a **four-dimensional geometric structure** modeled on `G` if `M`
is homeomorphic to the orbit space `G.Space / Γ` of a subgroup `Γ ≤ Isom G.model G.Space` acting
freely and properly discontinuously on `G.Space`. -/
def HasGeometricStructure4D (M : Type*) [TopologicalSpace M] (G : FourDimGeometry) : Prop :=
  ∃ Γ : Subgroup (TauCeti.Isom G.model G.Space),
    ProperlyDiscontinuousSMul Γ G.Space ∧ IsCancelSMul Γ G.Space ∧
      Nonempty (M ≃ₜ MulAction.orbitRel.Quotient Γ G.Space)

/-- Definitional characterization of `HasGeometricStructure4D`. -/
theorem hasGeometricStructure4D_def (M : Type*) [TopologicalSpace M] (G : FourDimGeometry) :
    HasGeometricStructure4D M G ↔ ∃ Γ : Subgroup (TauCeti.Isom G.model G.Space),
      ProperlyDiscontinuousSMul Γ G.Space ∧ IsCancelSMul Γ G.Space ∧
        Nonempty (M ≃ₜ MulAction.orbitRel.Quotient Γ G.Space) :=
  (Iff.rfl)

/-- An orbit space of a free, properly discontinuous action of isometries of `G.Space` has a
geometric structure modeled on `G`. -/
theorem hasGeometricStructure4D_quotient {G : FourDimGeometry}
    (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space] [IsCancelSMul Γ G.Space] :
    HasGeometricStructure4D (MulAction.orbitRel.Quotient Γ G.Space) G :=
  ⟨Γ, ‹_›, ‹_›, ⟨Homeomorph.refl _⟩⟩

/-- Having a 4D geometric structure modeled on `G` is invariant under homeomorphism. -/
theorem hasGeometricStructure4D_iff_of_homeomorph {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] {G : FourDimGeometry} (e : M ≃ₜ N) :
    HasGeometricStructure4D M G ↔ HasGeometricStructure4D N G :=
  ⟨fun ⟨Γ, hΓ, hfree, ⟨f⟩⟩ ↦ ⟨Γ, hΓ, hfree, ⟨e.symm.trans f⟩⟩,
    fun ⟨Γ, hΓ, hfree, ⟨f⟩⟩ ↦ ⟨Γ, hΓ, hfree, ⟨e.trans f⟩⟩⟩

/-- A quotient map from `G.Space` onto `M` whose fibers are the orbits of a free, properly
discontinuous subgroup of isometries induces a 4D geometric structure on `M`. -/
theorem hasGeometricStructure4D_of_isQuotientMap {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} (Γ : Subgroup (TauCeti.Isom G.model G.Space))
    [ProperlyDiscontinuousSMul Γ G.Space] [IsCancelSMul Γ G.Space]
    {f : G.Space → M} (hf : IsQuotientMap f)
    (hfib : ∀ x y, f x = f y ↔ MulAction.orbitRel Γ G.Space x y) :
    HasGeometricStructure4D M G := by
  let q : MulAction.orbitRel.Quotient Γ G.Space → M :=
    Quotient.lift f fun x y hxy ↦ (hfib x y).2 hxy
  have hq : IsHomeomorph q := isHomeomorph_iff_isQuotientMap_injective.2
    ⟨isQuotientMap_quotient_mk'.of_comp_isQuotientMap hf, fun x y ↦
      Quotient.inductionOn₂ x y fun x y hxy ↦ Quotient.sound ((hfib x y).1 hxy)⟩
  exact ⟨Γ, ‹_›, ‹_›, ⟨(hq.homeomorph q).symm⟩⟩

/-- Characterization of `HasGeometricStructure4D` in terms of quotient maps from `G.Space`. -/
theorem hasGeometricStructure4D_iff_exists_isQuotientMap {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} :
    HasGeometricStructure4D M G ↔ ∃ Γ : Subgroup (TauCeti.Isom G.model G.Space),
      ProperlyDiscontinuousSMul Γ G.Space ∧ IsCancelSMul Γ G.Space ∧
        ∃ f : G.Space → M, IsQuotientMap f ∧
          ∀ x y, f x = f y ↔ MulAction.orbitRel Γ G.Space x y := by
  constructor
  · rintro ⟨Γ, hΓ, hfree, ⟨e⟩⟩
    refine ⟨Γ, hΓ, hfree, e.symm ∘ Quotient.mk _,
      e.symm.isQuotientMap.comp isQuotientMap_quotient_mk', fun x y ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e.symm.injective.eq_iff, Quotient.eq]
  · rintro ⟨Γ, hΓ, hfree, f, hf, hfib⟩
    exact hasGeometricStructure4D_of_isQuotientMap Γ hf hfib

/-- Every model space `G.Space` has a geometric structure modeled on `G`. -/
theorem hasGeometricStructure4D_space (G : FourDimGeometry) :
    HasGeometricStructure4D G.Space G :=
  have : IsCancelSMul (⊥ : Subgroup (TauCeti.Isom G.model G.Space)) G.Space :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ _ _ ↦ Subsingleton.elim γ 1
  hasGeometricStructure4D_of_isQuotientMap ⊥ .id fun x y ↦ by
    rw [MulAction.orbitRel_apply]
    refine ⟨fun (h : x = y) ↦ h ▸ MulAction.mem_orbit_self x, ?_⟩
    rintro ⟨γ, rfl⟩
    simp [Subsingleton.elim γ 1]

/-- A 4D geometric structure is equivalently a quotient covering map `G.Space → M` for a subgroup
`Γ ≤ Isom G.model G.Space` acting properly discontinuously. -/
theorem hasGeometricStructure4D_iff_exists_isQuotientCoveringMap {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} :
    HasGeometricStructure4D M G ↔ ∃ Γ : Subgroup (TauCeti.Isom G.model G.Space),
      ProperlyDiscontinuousSMul Γ G.Space ∧
        ∃ p : G.Space → M, IsQuotientCoveringMap p Γ := by
  rw [hasGeometricStructure4D_iff_exists_isQuotientMap]
  constructor
  · rintro ⟨Γ, hΓ, hfree, p, hp, hfib⟩
    exact ⟨Γ, hΓ, p, hp.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      (fun {x y} ↦ hfib x y)⟩
  · rintro ⟨Γ, hΓ, p, hp⟩
    exact ⟨Γ, hΓ, hp.isCancelSMul, p, hp.toIsQuotientMap,
      fun x y ↦ hp.apply_eq_iff_mem_orbit⟩

/-- A space with a 4D geometric structure is locally path connected. -/
theorem HasGeometricStructure4D.locallyPathConnectedSpace {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} (h : HasGeometricStructure4D M G) :
    LocallyPathConnectedSpace M := by
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure4D_iff_exists_isQuotientCoveringMap.mp h
  exact hp.toIsQuotientMap.locallyPathConnectedSpace

/-- A space with a 4D geometric structure is semilocally simply connected. -/
theorem HasGeometricStructure4D.semilocallySimplyConnectedSpace {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} (h : HasGeometricStructure4D M G) :
    TauCeti.SemilocallySimplyConnectedSpace M := by
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure4D_iff_exists_isQuotientCoveringMap.mp h
  exact TauCeti.SemilocallySimplyConnectedSpace.of_isCoveringMap hp.isCoveringMap hp.surjective

/-! ### 6. Classification Predicates, Table Invariants, and Compact-Geometry `π₁` Finiteness -/

namespace FourDimGeometry

/-- Whether the four-dimensional model space `G.Space` is compact (`S⁴`, `ℂP²`, `S² × S²`). -/
def IsCompact : FourDimGeometry → Prop
  | .s4 | .cp2 | .s2ProdS2 => True
  | _ => False

/-- Characterization of `FourDimGeometry.IsCompact` as a finite disjunction. -/
theorem isCompact_def (G : FourDimGeometry) :
    G.IsCompact ↔ (G = .s4 ∨ G = .cp2 ∨ G = .s2ProdS2) := by
  cases G <;> simp [IsCompact]

@[simp] theorem isCompact_s4 : IsCompact .s4 := trivial
@[simp] theorem isCompact_cp2 : IsCompact .cp2 := trivial
@[simp] theorem isCompact_s2ProdS2 : IsCompact .s2ProdS2 := trivial

/-- If `G.IsCompact`, then its model space `G.Space` is compact. -/
theorem compactSpace_space_of_isCompact {G : FourDimGeometry} (h : G.IsCompact) :
    CompactSpace G.Space := by
  cases G with
  | s4 => exact isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  | cp2 => infer_instance
  | s2ProdS2 =>
      have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      infer_instance
  | _ => cases h

/-- Whether the four-dimensional model geometry `G` is aspherical (contractible model space). -/
def IsAspherical : FourDimGeometry → Prop
  | .s4 | .cp2 | .s2ProdS2 | .s2ProdR2 | .s3ProdR | .s2ProdH2 => False
  | _ => True

/-- Characterization of `FourDimGeometry.IsAspherical` by excluded geometries. -/
theorem isAspherical_def (G : FourDimGeometry) :
    G.IsAspherical ↔
      ¬(G = .s4 ∨ G = .cp2 ∨ G = .s2ProdS2 ∨ G = .s2ProdR2 ∨ G = .s3ProdR ∨ G = .s2ProdH2) := by
  cases G <;> simp [IsAspherical]

/-- If `G.IsAspherical`, then its model space `G.Space` is contractible. -/
theorem contractibleSpace_space_of_isAspherical {G : FourDimGeometry} (h : G.IsAspherical) :
    ContractibleSpace G.Space := by
  cases G with
  | s4 | cp2 | s2ProdS2 | s2ProdR2 | s3ProdR | s2ProdH2 => cases h
  | nil4 | sol4mn _ | sol4Zero | sol4One | sol3ProdR | nil3ProdR | r4
  | h2ProdR2 | sl2TildeProdR | h3ProdR | h4 | ch2 | h2ProdH2 => infer_instance

/-- Whether every closed manifold modeled on `G` has solvable or virtually abelian fundamental
group (`S² × ℝ²`, `S³ × ℝ`, `Nil⁴`, `Sol⁴_{m,n}`, `Sol⁴₀`, `Sol⁴₁`, `Sol³ × ℝ`, `Nil³ × ℝ`,
`ℝ⁴`). -/
def IsSolvableOrVirtuallyAbelian : FourDimGeometry → Prop
  | .s2ProdR2 | .s3ProdR | .nil4 | .sol4mn _ | .sol4Zero | .sol4One
  | .sol3ProdR | .nil3ProdR | .r4 => True
  | _ => False

/-- Characterization of `FourDimGeometry.IsSolvableOrVirtuallyAbelian`. -/
theorem isSolvableOrVirtuallyAbelian_def (G : FourDimGeometry) :
    G.IsSolvableOrVirtuallyAbelian ↔
      (G = .s2ProdR2 ∨ G = .s3ProdR ∨ G = .nil4 ∨ (∃ p, G = .sol4mn p) ∨ G = .sol4Zero ∨
        G = .sol4One ∨ G = .sol3ProdR ∨ G = .nil3ProdR ∨ G = .r4) := by
  cases G <;> simp [IsSolvableOrVirtuallyAbelian]

/-- Whether `G` is one of the two rank-one hyperbolic four-geometries (`ℍ⁴`, `ℂℍ²`). -/
def IsHyperbolic : FourDimGeometry → Prop
  | .h4 | .ch2 => True
  | _ => False

/-- Characterization of `FourDimGeometry.IsHyperbolic` as `ℍ⁴` or `ℂℍ²`. -/
theorem isHyperbolic_def (G : FourDimGeometry) :
    G.IsHyperbolic ↔ (G = .h4 ∨ G = .ch2) := by
  cases G <;> simp [IsHyperbolic]

@[simp] theorem isHyperbolic_h4 : IsHyperbolic .h4 := trivial
@[simp] theorem isHyperbolic_ch2 : IsHyperbolic .ch2 := trivial

/-- Expected amenable category (`1`, `3`, `4`, or `5`) of closed four-manifolds modeled on `G`. -/
def tableAmenableCategory : FourDimGeometry → ℕ
  | .s4 | .cp2 | .s2ProdS2 | .s2ProdR2 | .s3ProdR | .nil4 | .sol4mn _
  | .sol4Zero | .sol4One | .sol3ProdR | .nil3ProdR | .r4 => 1
  | .s2ProdH2 | .h2ProdR2 | .sl2TildeProdR => 3
  | .h3ProdR => 4
  | .h4 | .ch2 | .h2ProdH2 => 5

/-- Unfolding formula for `FourDimGeometry.tableAmenableCategory`. -/
theorem tableAmenableCategory_def (G : FourDimGeometry) :
    G.tableAmenableCategory = match G with
      | .s4 | .cp2 | .s2ProdS2 | .s2ProdR2 | .s3ProdR | .nil4 | .sol4mn _
      | .sol4Zero | .sol4One | .sol3ProdR | .nil3ProdR | .r4 => 1
      | .s2ProdH2 | .h2ProdR2 | .sl2TildeProdR => 3
      | .h3ProdR => 4
      | .h4 | .ch2 | .h2ProdH2 => 5 := (rfl)
@[simp] theorem tableAmenableCategory_s4 : tableAmenableCategory .s4 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_cp2 : tableAmenableCategory .cp2 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_s2ProdS2 : tableAmenableCategory .s2ProdS2 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_s2ProdR2 : tableAmenableCategory .s2ProdR2 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_s3ProdR : tableAmenableCategory .s3ProdR = 1 := (rfl)
@[simp] theorem tableAmenableCategory_nil4 : tableAmenableCategory .nil4 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_sol4mn (p : Sol4Param) :
    tableAmenableCategory (.sol4mn p) = 1 := (rfl)
@[simp] theorem tableAmenableCategory_sol4Zero : tableAmenableCategory .sol4Zero = 1 := (rfl)
@[simp] theorem tableAmenableCategory_sol4One : tableAmenableCategory .sol4One = 1 := (rfl)
@[simp] theorem tableAmenableCategory_sol3ProdR : tableAmenableCategory .sol3ProdR = 1 := (rfl)
@[simp] theorem tableAmenableCategory_nil3ProdR : tableAmenableCategory .nil3ProdR = 1 := (rfl)
@[simp] theorem tableAmenableCategory_r4 : tableAmenableCategory .r4 = 1 := (rfl)
@[simp] theorem tableAmenableCategory_s2ProdH2 : tableAmenableCategory .s2ProdH2 = 3 := (rfl)
@[simp] theorem tableAmenableCategory_h2ProdR2 : tableAmenableCategory .h2ProdR2 = 3 := (rfl)
@[simp] theorem tableAmenableCategory_sl2TildeProdR :
    tableAmenableCategory .sl2TildeProdR = 3 := (rfl)
@[simp] theorem tableAmenableCategory_h3ProdR : tableAmenableCategory .h3ProdR = 4 := (rfl)
@[simp] theorem tableAmenableCategory_h4 : tableAmenableCategory .h4 = 5 := (rfl)
@[simp] theorem tableAmenableCategory_ch2 : tableAmenableCategory .ch2 = 5 := (rfl)
@[simp] theorem tableAmenableCategory_h2ProdH2 : tableAmenableCategory .h2ProdH2 = 5 := (rfl)

/-- Every 4D geometry has table amenable category at least `1`. -/
theorem one_le_tableAmenableCategory (G : FourDimGeometry) : 1 ≤ G.tableAmenableCategory := by
  cases G <;> simp

/-- Every 4D geometry has table amenable category at most `5`. -/
theorem tableAmenableCategory_le_five (G : FourDimGeometry) : G.tableAmenableCategory ≤ 5 := by
  cases G <;> simp

/-- No 4D geometry has table amenable category `2`. -/
theorem tableAmenableCategory_ne_two (G : FourDimGeometry) : G.tableAmenableCategory ≠ 2 := by
  cases G <;> simp

/-- Table amenable category equals `1` iff `G` is compact or solvable/virtually abelian. -/
theorem tableAmenableCategory_eq_one_iff (G : FourDimGeometry) :
    G.tableAmenableCategory = 1 ↔ G.IsCompact ∨ G.IsSolvableOrVirtuallyAbelian := by
  cases G <;> simp [IsCompact, IsSolvableOrVirtuallyAbelian]

/-- Hyperbolic 4D geometries (`ℍ⁴` and `ℂℍ²`) have table amenable category `5`. -/
theorem tableAmenableCategory_eq_five_of_isHyperbolic {G : FourDimGeometry}
    (h : G.IsHyperbolic) : G.tableAmenableCategory = 5 := by
  cases G <;> simp_all [IsHyperbolic]
end FourDimGeometry

/-- A space modeled on a compact 4D geometry is compact. -/
theorem HasGeometricStructure4D.compactSpace_of_isCompact {M : Type*} [TopologicalSpace M]
    {G : FourDimGeometry} (h : HasGeometricStructure4D M G) (hG : G.IsCompact) :
    CompactSpace M := by
  have := FourDimGeometry.compactSpace_space_of_isCompact hG
  obtain ⟨Γ, _, p, hp⟩ := hasGeometricStructure4D_iff_exists_isQuotientCoveringMap.mp h
  exact hp.surjective.compactSpace hp.continuous

/-- **Finiteness of the fundamental group for compact 4D geometries.** Any space `M` carrying a
geometric structure modeled on a compact geometry `G` (`S⁴`, `ℂP²`, `S² × S²`) has finite
fundamental group `FundamentalGroup M x` at every basepoint `x : M`. -/
theorem HasGeometricStructure4D.finite_fundamentalGroup_of_isCompact {M : Type*}
    [TopologicalSpace M] {G : FourDimGeometry}
    (h : HasGeometricStructure4D M G) (hG : G.IsCompact) (x : M) :
    Finite (FundamentalGroup M x) := by
  have hcomp : CompactSpace G.Space := FourDimGeometry.compactSpace_space_of_isCompact hG
  obtain ⟨Γ, hΓ, p, hp⟩ := hasGeometricStructure4D_iff_exists_isQuotientCoveringMap.mp h
  obtain ⟨e, he⟩ := hp.surjective x
  have hfinΓ : Finite Γ := by
    have hfin := hΓ.finite_disjoint_inter_image (isCompact_singleton (x := e)) isCompact_univ
    have huniv : {γ : Γ | ((γ • ·) '' ({e} : Set G.Space) ∩ Set.univ).Nonempty} = Set.univ := by
      ext γ; simp
    rw [huniv] at hfin
    exact Set.finite_univ_iff.mp hfin
  have hfib : Finite (p ⁻¹' {x}) := by
    have hsub : p ⁻¹' {x} ⊆ Set.range (fun γ : Γ ↦ γ • e) := fun y hy ↦
      (hp.apply_eq_iff_mem_orbit (e₁ := y) (e₂ := e)).mp (hy.trans he.symm)
    exact ((Set.finite_range _).subset hsub).to_subtype
  exact Finite.of_equiv _ (hp.isCoveringMap.fundamentalGroupEquivFiber ⟨e, he⟩).symm

end LowDimTopology

end PaperLib

end
