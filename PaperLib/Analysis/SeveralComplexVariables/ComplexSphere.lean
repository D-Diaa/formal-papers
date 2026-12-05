/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Complex Unit Ball, Unit Sphere, and Canonical `U(d)`-Invariant Measure

This file introduces the open complex unit ball
`PaperLib.SeveralComplexVariables.ComplexUnitBall d`, the complex unit sphere
`PaperLib.SeveralComplexVariables.ComplexUnitSphere d`, the isometric action of
`Matrix.unitaryGroup (Fin d) ℂ` on `EuclideanSpace ℂ (Fin d)`, `ComplexUnitBall d`, and
`ComplexUnitSphere d`, and the canonical `U(d)`-invariant Borel probability measure
`PaperLib.SeveralComplexVariables.complexSphereMeasure d` on `ComplexUnitSphere d` (`[NeZero d]`),
together with its uniqueness among `U(d)`-invariant finite Borel measures, polynomial-in-radius
lower ball bounds, full topological support, and explicit `d = 2` non-vacuity and sharpness
witnesses, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SeveralComplexVariables.ComplexUnitBall`,
  `PaperLib.SeveralComplexVariables.ComplexUnitSphere`,
  `PaperLib.SeveralComplexVariables.baseSpherePt`,
  `PaperLib.SeveralComplexVariables.instNonemptyComplexUnitSphere`: open complex unit ball and
  unit sphere in `EuclideanSpace ℂ (Fin d)`.
* `PaperLib.SeveralComplexVariables.unitaryVecEquiv`,
  `PaperLib.SeveralComplexVariables.unitaryActVec`,
  `PaperLib.SeveralComplexVariables.unitaryActBall`,
  `PaperLib.SeveralComplexVariables.unitaryActSphere`: isometric `U(d)` actions.
* `PaperLib.SeveralComplexVariables.complexSphereMeasure`,
  `PaperLib.SeveralComplexVariables.swapUnitaryTwo`: canonical `U(d)`-invariant Borel probability
  measure and `d = 2` swap unitary matrix.

## Main results

* `PaperLib.SeveralComplexVariables.mem_complexUnitBall_iff`,
  `PaperLib.SeveralComplexVariables.exists_unitaryActSphere_eq`: ball membership and
  transitivity of `U(d)` on `ComplexUnitSphere d` for `[NeZero d]`.
* `PaperLib.SeveralComplexVariables.isProbabilityMeasure_complexSphereMeasure`,
  `PaperLib.SeveralComplexVariables.map_unitaryActSphere_complexSphereMeasure`,
  `PaperLib.SeveralComplexVariables.eq_smul_complexSphereMeasure_of_unitaryInvariant`:
  existence and uniqueness of the canonical `U(d)`-invariant Borel probability measure.
* `PaperLib.SeveralComplexVariables.exists_lower_bound_complexSphereMeasure_ball`,
  `PaperLib.SeveralComplexVariables.complexSphereMeasure_ball_pos`,
  `PaperLib.SeveralComplexVariables.instIsOpenPosMeasureComplexSphereMeasure`,
  `PaperLib.SeveralComplexVariables.support_complexSphereMeasure`: quantitative ball lower bound
  `c * r ^ (2 * d)`, strict positivity on balls, and full support.
* `PaperLib.SeveralComplexVariables.unitaryActSphere_swapUnitaryTwo_baseSpherePt`,
  `PaperLib.SeveralComplexVariables.not_map_dirac_baseSpherePt_eq`,
  `PaperLib.SeveralComplexVariables.dirac_baseSpherePt_ne_smul_complexSphereMeasure`: explicit
  `d = 2` non-vacuity and sharpness witnesses.

## References

* L. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*,
  American Mathematical Society, 1963, `doi:10.1090/mmono/006`.
* S. G. Krantz, *Function Theory of Several Complex Variables*, American Mathematical Society, 2001,
  `doi:10.1090/chel/340`.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Complex unit ball, complex unit sphere, and `U(d)` isometric action -/

section BallAndSphere

/-- The open complex unit ball $\mathbb{B}_d = \{z \in \mathbb{C}^d : \|z\| < 1\}$ inside
`EuclideanSpace ℂ (Fin d)`, inheriting the subtype topology and metric. -/
abbrev ComplexUnitBall (d : ℕ) : Type :=
  { z : EuclideanSpace ℂ (Fin d) // ‖z‖ < 1 }

/-- A vector in `EuclideanSpace ℂ (Fin d)` lies in the range of `ComplexUnitBall d` if and only
if its Euclidean norm is strictly less than `1`. -/
theorem mem_complexUnitBall_iff {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    z ∈ Set.range ((↑) : ComplexUnitBall d → EuclideanSpace ℂ (Fin d)) ↔ ‖z‖ < 1 :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩

/-- Every point of `ComplexUnitBall d` has ambient Euclidean norm strictly less than `1`. -/
theorem ComplexUnitBall.norm_lt_one {d : ℕ} (z : ComplexUnitBall d) :
    ‖(z : EuclideanSpace ℂ (Fin d))‖ < 1 := z.2

/-- Extensionality for points of `ComplexUnitBall d` via their ambient Euclidean coordinates. -/
@[ext]
theorem ComplexUnitBall.ext {d : ℕ} {z w : ComplexUnitBall d}
    (h : (z : EuclideanSpace ℂ (Fin d)) = w) : z = w := Subtype.ext h

/-- The complex unit sphere $\partial \mathbb{B}_d = \{z \in \mathbb{C}^d : \|z\| = 1\}$ as the
unit metric sphere in `EuclideanSpace ℂ (Fin d)`. -/
abbrev ComplexUnitSphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1

/-- Every point of `ComplexUnitSphere d` has ambient Euclidean norm equal to `1`. -/
theorem ComplexUnitSphere.norm_eq_one {d : ℕ} (z : ComplexUnitSphere d) :
    ‖(z : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2

/-- Extensionality for points of `ComplexUnitSphere d` via their ambient Euclidean coordinates. -/
@[ext]
theorem ComplexUnitSphere.ext {d : ℕ} {z w : ComplexUnitSphere d}
    (h : (z : EuclideanSpace ℂ (Fin d)) = w) : z = w := Subtype.ext h

/-- The canonical base point $e_0 = (1, 0, \dots, 0)$ on `ComplexUnitSphere d` for `d ≠ 0`. -/
def baseSpherePt (d : ℕ) [NeZero d] : ComplexUnitSphere d :=
  ⟨EuclideanSpace.single (0 : Fin d) (1 : ℂ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩

/-- Definitional formula for the ambient vector of `baseSpherePt d`. -/
theorem coe_baseSpherePt (d : ℕ) [NeZero d] :
    (baseSpherePt d : EuclideanSpace ℂ (Fin d)) = EuclideanSpace.single (0 : Fin d) (1 : ℂ) := by
  rfl

/-- Coordinate formula for `baseSpherePt d`. -/
@[simp]
theorem baseSpherePt_apply (d : ℕ) [NeZero d] (i : Fin d) :
    (baseSpherePt d : EuclideanSpace ℂ (Fin d)) i = if i = 0 then 1 else 0 := by
  rw [coe_baseSpherePt, EuclideanSpace.single, PiLp.single_apply]

/-- For positive complex dimension `[NeZero d]`, `ComplexUnitSphere d` is inhabited by
`baseSpherePt d`. -/
instance instNonemptyComplexUnitSphere (d : ℕ) [NeZero d] : Nonempty (ComplexUnitSphere d) :=
  ⟨baseSpherePt d⟩

example (d : ℕ) : TopologicalSpace (ComplexUnitBall d) × MetricSpace (ComplexUnitBall d) :=
  ⟨inferInstance, inferInstance⟩

example (d : ℕ) : MetricSpace (ComplexUnitSphere d) := inferInstance

example (d : ℕ) : CompactSpace (ComplexUnitSphere d) ∧
    SecondCountableTopology (ComplexUnitSphere d) ∧ BorelSpace (ComplexUnitSphere d) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end BallAndSphere

section UnitaryAction

variable {d : ℕ}

/-- The `ℂ`-linear isometric equivalence of `EuclideanSpace ℂ (Fin d)` induced by multiplication by
a unitary matrix `u : Matrix.unitaryGroup (Fin d) ℂ`. -/
def unitaryVecEquiv (u : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearEquiv.isometryOfInner
    { toLinearMap :=
        { toFun := fun z ↦ WithLp.toLp 2 ((u : Matrix (Fin d) (Fin d) ℂ).mulVecLin z.ofLp)
          map_add' := fun z w ↦ by
            ext i
            change ((u : Matrix (Fin d) (Fin d) ℂ) *ᵥ (z.ofLp + w.ofLp)) i = _
            rw [Matrix.mulVec_add]; rfl
          map_smul' := fun c z ↦ by
            ext i
            change ((u : Matrix (Fin d) (Fin d) ℂ) *ᵥ (c • z.ofLp)) i = _
            rw [Matrix.mulVec_smul]; rfl }
      invFun := fun z ↦
        WithLp.toLp 2 (((u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ).mulVecLin z.ofLp)
      left_inv := fun z ↦ by
        ext i
        have hu : ((u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
            (u : Matrix (Fin d) (Fin d) ℂ) = 1 := by
          rw [← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, Matrix.UnitaryGroup.one_val]
        change ((((u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((u : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp)) i) = z.ofLp i
        rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      right_inv := fun z ↦ by
        ext i
        have hu : (u : Matrix (Fin d) (Fin d) ℂ) *
            ((u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
          rw [← Matrix.UnitaryGroup.mul_val, mul_inv_cancel, Matrix.UnitaryGroup.one_val]
        change (((u : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (((u⁻¹ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp)) i) =
          z.ofLp i
        rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] }
    (fun z w ↦ by
      let U : Matrix (Fin d) (Fin d) ℂ := u
      have hU : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self u
      calc ⟪WithLp.toLp 2 (U *ᵥ z.ofLp), WithLp.toLp 2 (U *ᵥ w.ofLp)⟫_ℂ
          = (U *ᵥ w.ofLp) ⬝ᵥ star (U *ᵥ z.ofLp) := by rw [EuclideanSpace.inner_eq_star_dotProduct]
        _ = star (U *ᵥ z.ofLp) ⬝ᵥ (U *ᵥ w.ofLp) := dotProduct_comm _ _
        _ = (star z.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ w.ofLp) := by rw [Matrix.star_mulVec]
        _ = star z.ofLp ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ w.ofLp)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star z.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ w.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = star z.ofLp ⬝ᵥ w.ofLp := by rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mulVec]
        _ = ⟪z, w⟫_ℂ := by rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct])

/-- Unfolding formula for `unitaryVecEquiv`. -/
theorem unitaryVecEquiv_def (u : Matrix.unitaryGroup (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    unitaryVecEquiv u z = WithLp.toLp 2 ((u : Matrix (Fin d) (Fin d) ℂ).mulVecLin z.ofLp) := by
  rfl

/-- Coordinate evaluation of `unitaryVecEquiv`. -/
@[simp] theorem unitaryVecEquiv_apply (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    unitaryVecEquiv u z i = ∑ j : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) i j * z j := by rfl

/-- Inverse of `unitaryVecEquiv u` is `unitaryVecEquiv u⁻¹`. -/
@[simp] theorem unitaryVecEquiv_symm (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (unitaryVecEquiv u).symm = unitaryVecEquiv u⁻¹ := LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The identity matrix in `U(d)` induces the identity linear isometry equivalence. -/
@[simp] theorem unitaryVecEquiv_one :
    unitaryVecEquiv (1 : Matrix.unitaryGroup (Fin d) ℂ) = LinearIsometryEquiv.refl ℂ _ := by
  ext z i; change ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp) i = z.ofLp i; simp

/-- Composition of `unitaryVecEquiv` respects matrix multiplication in `U(d)`. -/
@[simp] theorem unitaryVecEquiv_mul (u v : Matrix.unitaryGroup (Fin d) ℂ) :
    unitaryVecEquiv (u * v) = (unitaryVecEquiv v).trans (unitaryVecEquiv u) := by
  ext z i
  change ((u * v : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp) i =
    ((u : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((v : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Explicit isometric action of `u : Matrix.unitaryGroup (Fin d) ℂ` on
`EuclideanSpace ℂ (Fin d)`. -/
def unitaryActVec (u : Matrix.unitaryGroup (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) := unitaryVecEquiv u z

/-- Definitional unfolding of `unitaryActVec`. -/
theorem unitaryActVec_def (u : Matrix.unitaryGroup (Fin d) ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    unitaryActVec u z = unitaryVecEquiv u z := by rfl

/-- Coordinate formula for `unitaryActVec`. -/
@[simp] theorem unitaryActVec_apply (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    unitaryActVec u z i = ∑ j : Fin d, (u : Matrix (Fin d) (Fin d) ℂ) i j * z j := by rfl

/-- The identity matrix in `U(d)` acts trivially on `EuclideanSpace ℂ (Fin d)`. -/
@[simp] theorem unitaryActVec_one (z : EuclideanSpace ℂ (Fin d)) :
    unitaryActVec (1 : Matrix.unitaryGroup (Fin d) ℂ) z = z := by simp [unitaryActVec_def]

/-- Multiplicativity: `unitaryActVec (u * v) z = unitaryActVec u (unitaryActVec v z)`. -/
@[simp] theorem unitaryActVec_mul (u v : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) :
    unitaryActVec (u * v) z = unitaryActVec u (unitaryActVec v z) := by simp [unitaryActVec_def]

/-- `unitaryActVec u⁻¹` is the left inverse of `unitaryActVec u`. -/
@[simp] theorem unitaryActVec_inv_cancel (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : unitaryActVec u⁻¹ (unitaryActVec u z) = z := by
  rw [← unitaryActVec_mul, inv_mul_cancel, unitaryActVec_one]

/-- `unitaryActVec u` is the left inverse of `unitaryActVec u⁻¹`. -/
@[simp] theorem unitaryActVec_cancel_inv (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : unitaryActVec u (unitaryActVec u⁻¹ z) = z := by
  rw [← unitaryActVec_mul, mul_inv_cancel, unitaryActVec_one]

/-- Unitary matrices preserve the Euclidean norm on `EuclideanSpace ℂ (Fin d)`. -/
@[simp] theorem norm_unitaryActVec (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : ‖unitaryActVec u z‖ = ‖z‖ := (unitaryVecEquiv u).norm_map z

/-- Unitary matrices preserve the Hermitian inner product on `EuclideanSpace ℂ (Fin d)`. -/
@[simp] theorem inner_unitaryActVec (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z w : EuclideanSpace ℂ (Fin d)) :
    ⟪unitaryActVec u z, unitaryActVec u w⟫_ℂ = ⟪z, w⟫_ℂ := (unitaryVecEquiv u).inner_map_map z w

/-- For each `u : Matrix.unitaryGroup (Fin d) ℂ`, `unitaryActVec u` is an isometry. -/
theorem isometry_unitaryActVec (u : Matrix.unitaryGroup (Fin d) ℂ) : Isometry (unitaryActVec u) :=
  (unitaryVecEquiv u).isometry

/-- Continuity of `unitaryActVec u` for fixed `u`. -/
@[fun_prop] theorem continuous_unitaryActVec (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Continuous (unitaryActVec u) := (isometry_unitaryActVec u).continuous

/-- Joint continuity of `(u, z) ↦ unitaryActVec u z` on `U(d) × ℂ^d`. -/
@[fun_prop]
theorem continuous_unitaryActVec_prod :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × EuclideanSpace ℂ (Fin d) ↦
      unitaryActVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℂ)).comp ?_
  change Continuous fun p : Matrix.unitaryGroup (Fin d) ℂ × EuclideanSpace ℂ (Fin d) ↦
    (p.1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ p.2.ofLp
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- Isometric action of `Matrix.unitaryGroup (Fin d) ℂ` on `ComplexUnitBall d`. -/
def unitaryActBall (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitBall d) :
    ComplexUnitBall d := ⟨unitaryActVec u z.1, by simpa using z.2⟩

/-- Definitional unfolding of `unitaryActBall`. -/
theorem unitaryActBall_def (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitBall d) :
    unitaryActBall u z = ⟨unitaryActVec u z.1, by simpa using z.2⟩ := by rfl

/-- Ambient vector coercion of `unitaryActBall`. -/
@[simp] theorem coe_unitaryActBall (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitBall d) :
    (unitaryActBall u z : EuclideanSpace ℂ (Fin d)) = unitaryActVec u z.1 := by rfl

/-- The identity unitary matrix acts trivially on `ComplexUnitBall d`. -/
@[simp] theorem unitaryActBall_one (z : ComplexUnitBall d) :
    unitaryActBall (1 : Matrix.unitaryGroup (Fin d) ℂ) z = z :=
  ComplexUnitBall.ext (unitaryActVec_one z.1)

/-- Multiplicativity of `unitaryActBall`. -/
@[simp] theorem unitaryActBall_mul (u v : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitBall d) :
    unitaryActBall (u * v) z = unitaryActBall u (unitaryActBall v z) :=
  ComplexUnitBall.ext (unitaryActVec_mul u v z.1)

/-- `unitaryActBall u⁻¹` cancels `unitaryActBall u`. -/
@[simp] theorem unitaryActBall_inv_cancel (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : ComplexUnitBall d) : unitaryActBall u⁻¹ (unitaryActBall u z) = z :=
  ComplexUnitBall.ext (unitaryActVec_inv_cancel u z.1)

/-- `unitaryActBall u` cancels `unitaryActBall u⁻¹`. -/
@[simp] theorem unitaryActBall_cancel_inv (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : ComplexUnitBall d) : unitaryActBall u (unitaryActBall u⁻¹ z) = z :=
  ComplexUnitBall.ext (unitaryActVec_cancel_inv u z.1)

/-- For each `u : Matrix.unitaryGroup (Fin d) ℂ`, `unitaryActBall u` is an isometry of
`ComplexUnitBall d`. -/
theorem isometry_unitaryActBall (u : Matrix.unitaryGroup (Fin d) ℂ) : Isometry (unitaryActBall u) :=
  Isometry.of_dist_eq fun z w ↦ (isometry_unitaryActVec u).dist_eq z.1 w.1

/-- Continuity of `unitaryActBall u` for fixed `u`. -/
@[fun_prop] theorem continuous_unitaryActBall (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Continuous (unitaryActBall u) := (isometry_unitaryActBall u).continuous

/-- Measurability of `unitaryActBall u` for fixed `u`. -/
@[fun_prop] theorem measurable_unitaryActBall (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Measurable (unitaryActBall u) := (continuous_unitaryActBall u).measurable

/-- Joint continuity of `(u, z) ↦ unitaryActBall u z` on `U(d) × ComplexUnitBall d`. -/
@[fun_prop] theorem continuous_unitaryActBall_prod :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × ComplexUnitBall d ↦
      unitaryActBall p.1 p.2) :=
  Continuous.subtype_mk (continuous_unitaryActVec_prod.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- Isometric action of `Matrix.unitaryGroup (Fin d) ℂ` on `ComplexUnitSphere d`. -/
def unitaryActSphere (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitSphere d) :
    ComplexUnitSphere d :=
  ⟨unitaryActVec u z.1, by
    rw [mem_sphere_zero_iff_norm, norm_unitaryActVec]; exact ComplexUnitSphere.norm_eq_one z⟩

/-- Definitional unfolding of `unitaryActSphere`. -/
theorem unitaryActSphere_def (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitSphere d) :
    unitaryActSphere u z = ⟨unitaryActVec u z.1, by
      rw [mem_sphere_zero_iff_norm, norm_unitaryActVec]
      exact ComplexUnitSphere.norm_eq_one z⟩ := by rfl

/-- Ambient vector coercion of `unitaryActSphere`. -/
@[simp] theorem coe_unitaryActSphere (u : Matrix.unitaryGroup (Fin d) ℂ) (z : ComplexUnitSphere d) :
    (unitaryActSphere u z : EuclideanSpace ℂ (Fin d)) = unitaryActVec u z.1 := by rfl

/-- The identity unitary matrix acts trivially on `ComplexUnitSphere d`. -/
@[simp] theorem unitaryActSphere_one (z : ComplexUnitSphere d) :
    unitaryActSphere (1 : Matrix.unitaryGroup (Fin d) ℂ) z = z :=
  ComplexUnitSphere.ext (unitaryActVec_one z.1)

/-- Multiplicativity of `unitaryActSphere`. -/
@[simp] theorem unitaryActSphere_mul (u v : Matrix.unitaryGroup (Fin d) ℂ)
    (z : ComplexUnitSphere d) :
    unitaryActSphere (u * v) z = unitaryActSphere u (unitaryActSphere v z) :=
  ComplexUnitSphere.ext (unitaryActVec_mul u v z.1)

/-- `unitaryActSphere u⁻¹` cancels `unitaryActSphere u`. -/
@[simp] theorem unitaryActSphere_inv_cancel (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : ComplexUnitSphere d) : unitaryActSphere u⁻¹ (unitaryActSphere u z) = z :=
  ComplexUnitSphere.ext (unitaryActVec_inv_cancel u z.1)

/-- `unitaryActSphere u` cancels `unitaryActSphere u⁻¹`. -/
@[simp] theorem unitaryActSphere_cancel_inv (u : Matrix.unitaryGroup (Fin d) ℂ)
    (z : ComplexUnitSphere d) : unitaryActSphere u (unitaryActSphere u⁻¹ z) = z :=
  ComplexUnitSphere.ext (unitaryActVec_cancel_inv u z.1)

/-- For each `u : Matrix.unitaryGroup (Fin d) ℂ`, `unitaryActSphere u` is an isometry of
`ComplexUnitSphere d`. -/
theorem isometry_unitaryActSphere (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Isometry (unitaryActSphere u) :=
  Isometry.of_dist_eq fun z w ↦ (isometry_unitaryActVec u).dist_eq z.1 w.1

/-- Continuity of `unitaryActSphere u` for fixed `u`. -/
@[fun_prop] theorem continuous_unitaryActSphere (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Continuous (unitaryActSphere u) := (isometry_unitaryActSphere u).continuous

/-- Measurability of `unitaryActSphere u` for fixed `u`. -/
@[fun_prop] theorem measurable_unitaryActSphere (u : Matrix.unitaryGroup (Fin d) ℂ) :
    Measurable (unitaryActSphere u) := (continuous_unitaryActSphere u).measurable

/-- Joint continuity of `(u, z) ↦ unitaryActSphere u z` on `U(d) × ComplexUnitSphere d`. -/
@[fun_prop] theorem continuous_unitaryActSphere_prod :
    Continuous (fun p : Matrix.unitaryGroup (Fin d) ℂ × ComplexUnitSphere d ↦
      unitaryActSphere p.1 p.2) :=
  Continuous.subtype_mk (continuous_unitaryActVec_prod.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _

/-- Preimage of a metric ball on `ComplexUnitSphere d` under `unitaryActSphere u` is the
metric ball around `unitaryActSphere u⁻¹ w` of the same radius. -/
theorem preimage_unitaryActSphere_ball (u : Matrix.unitaryGroup (Fin d) ℂ)
    (w : ComplexUnitSphere d) (r : ℝ) :
    unitaryActSphere u ⁻¹' Metric.ball w r = Metric.ball (unitaryActSphere u⁻¹ w) r := by
  ext z
  simp only [mem_preimage, Metric.mem_ball]
  rw [← (isometry_unitaryActSphere u).dist_eq z (unitaryActSphere u⁻¹ w),
    unitaryActSphere_cancel_inv]

/-- For positive dimension `[NeZero d]`, every point `w : ComplexUnitSphere d` lies in the
`U(d)`-orbit of `baseSpherePt d`. -/
theorem exists_unitaryActSphere_baseSpherePt_eq [NeZero d] (w : ComplexUnitSphere d) :
    ∃ u : Matrix.unitaryGroup (Fin d) ℂ, unitaryActSphere u (baseSpherePt d) = w := by
  let s : Set (Fin d) := {(0 : Fin d)}
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun _ ↦ (w : EuclideanSpace ℂ (Fin d))
  have hv : Orthonormal ℂ (s.domRestrict v) :=
    orthonormal_subsingleton_iff.mpr fun _ ↦ ComplexUnitSphere.norm_eq_one w
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hv
  let e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  let U : Matrix (Fin d) (Fin d) ℂ := e.toBasis.toMatrix b.toBasis
  refine ⟨⟨U, e.toMatrix_orthonormalBasis_mem_unitary b⟩, ComplexUnitSphere.ext ?_⟩
  ext i
  rw [coe_unitaryActSphere, unitaryActVec_apply]
  have hrow : ∑ j : Fin d, U i j * (baseSpherePt d : EuclideanSpace ℂ (Fin d)) j = U i 0 := by
    simp [baseSpherePt_apply]
  rw [hrow]
  have hb0 : b 0 = (w : EuclideanSpace ℂ (Fin d)) := hb 0 (Set.mem_singleton 0)
  change e.repr (b 0) i = (w : EuclideanSpace ℂ (Fin d)) i
  rw [hb0, EuclideanSpace.basisFun_repr]

/-- **Transitivity of the `U(d)`-action on `ComplexUnitSphere d`**: for `[NeZero d]` and any
`z w : ComplexUnitSphere d`, there exists `u : Matrix.unitaryGroup (Fin d) ℂ` such that
`unitaryActSphere u z = w`. -/
theorem exists_unitaryActSphere_eq [NeZero d] (z w : ComplexUnitSphere d) :
    ∃ u : Matrix.unitaryGroup (Fin d) ℂ, unitaryActSphere u z = w := by
  obtain ⟨u₁, hu₁⟩ := exists_unitaryActSphere_baseSpherePt_eq z
  obtain ⟨u₂, hu₂⟩ := exists_unitaryActSphere_baseSpherePt_eq w
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  rw [unitaryActSphere_mul, ← hu₁, unitaryActSphere_inv_cancel, hu₂]

end UnitaryAction

/-! ### Canonical `U(d)`-invariant probability measure on `∂𝔹_d` and uniqueness -/

section ComplexSphereMeasure

/-- The canonical `U(d)`-invariant Borel probability measure on `ComplexUnitSphere d`, defined as
the pushforward of normalized Haar measure on `Matrix.unitaryGroup (Fin d) ℂ` along the orbit map
`u ↦ unitaryActSphere u (baseSpherePt d)`. -/
def complexSphereMeasure (d : ℕ) [NeZero d] : Measure (ComplexUnitSphere d) :=
  (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)).map
    (fun u ↦ unitaryActSphere u (baseSpherePt d))

/-- Definitional unfolding of `complexSphereMeasure`. -/
theorem complexSphereMeasure_def (d : ℕ) [NeZero d] :
    complexSphereMeasure d =
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)).map
        (fun u ↦ unitaryActSphere u (baseSpherePt d)) := by rfl

private theorem continuous_orbit_baseSpherePt (d : ℕ) [NeZero d] :
    Continuous (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
      unitaryActSphere u (baseSpherePt d)) :=
  continuous_unitaryActSphere_prod.comp (continuous_id.prodMk continuous_const)

/-- `complexSphereMeasure d` is a Borel probability measure on `ComplexUnitSphere d`. -/
instance isProbabilityMeasure_complexSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (complexSphereMeasure d) := by
  rw [complexSphereMeasure_def]; infer_instance

/-- `complexSphereMeasure d` is invariant under the action of every unitary matrix
`u : Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem map_unitaryActSphere_complexSphereMeasure {d : ℕ} [NeZero d]
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    (complexSphereMeasure d).map (unitaryActSphere u) = complexSphereMeasure d := by
  let φ : Matrix.unitaryGroup (Fin d) ℂ → ComplexUnitSphere d :=
    fun v ↦ unitaryActSphere v (baseSpherePt d)
  have hφ : Measurable φ := (continuous_orbit_baseSpherePt d).measurable
  have hcomp : unitaryActSphere u ∘ φ = φ ∘ (u * ·) :=
    funext fun v ↦ (unitaryActSphere_mul u v (baseSpherePt d)).symm
  rw [complexSphereMeasure_def, Measure.map_map (measurable_unitaryActSphere u) hφ, hcomp,
    ← Measure.map_map hφ (measurable_const_mul u),
    map_mul_left_eq_self (TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)) u]

/-- Pushing `complexSphereMeasure d` forward along `unitaryActSphere u` is measure-preserving. -/
theorem measurePreserving_unitaryActSphere_complexSphereMeasure {d : ℕ} [NeZero d]
    (u : Matrix.unitaryGroup (Fin d) ℂ) :
    MeasurePreserving (unitaryActSphere u) (complexSphereMeasure d) (complexSphereMeasure d) :=
  ⟨measurable_unitaryActSphere u, map_unitaryActSphere_complexSphereMeasure u⟩

/-- **Uniqueness of `U(d)`-invariant measures on `ComplexUnitSphere d`**: every finite Borel
measure `ν` on `ComplexUnitSphere d` invariant under `unitaryActSphere u` for all `u ∈ U(d)`
equals `(ν Set.univ) • complexSphereMeasure d`. -/
theorem eq_smul_complexSphereMeasure_of_unitaryInvariant {d : ℕ} [NeZero d]
    (ν : Measure (ComplexUnitSphere d)) [IsFiniteMeasure ν]
    (hν : ∀ u : Matrix.unitaryGroup (Fin d) ℂ, ν.map (unitaryActSphere u) = ν) :
    ν = (ν Set.univ) • complexSphereMeasure d := by
  have hfin : IsFiniteMeasure ((ν Set.univ) • complexSphereMeasure d) := ⟨by simp⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let μG : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
    TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)
  let I : ComplexUnitSphere d → ℝ := fun z ↦ ∫ u : Matrix.unitaryGroup (Fin d) ℂ,
    f (unitaryActSphere u z) ∂μG
  have hI_const : ∀ z : ComplexUnitSphere d, I z = I (baseSpherePt d) := fun z ↦ by
    obtain ⟨v, hv⟩ := exists_unitaryActSphere_baseSpherePt_eq z
    dsimp [I]; rw [← hv]
    have hcomp : (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦
        f (unitaryActSphere u (unitaryActSphere v (baseSpherePt d)))) =
        fun u ↦ f (unitaryActSphere (u * v) (baseSpherePt d)) := by
      ext u; rw [unitaryActSphere_mul]
    rw [hcomp]
    exact integral_mul_right_eq_self
      (fun u : Matrix.unitaryGroup (Fin d) ℂ ↦ f (unitaryActSphere u (baseSpherePt d))) v
  have hI_eq_mu : I (baseSpherePt d) = ∫ w, f w ∂complexSphereMeasure d := by
    dsimp [I]; rw [complexSphereMeasure_def]
    exact (integral_map (continuous_orbit_baseSpherePt d).aemeasurable
      f.continuous.aestronglyMeasurable).symm
  have hcont_prod : Continuous (Function.uncurry fun (z : ComplexUnitSphere d)
      (u : Matrix.unitaryGroup (Fin d) ℂ) ↦ f (unitaryActSphere u z)) :=
    f.continuous.comp (continuous_unitaryActSphere_prod.comp continuous_swap)
  have hswap : ∫ z, I z ∂ν =
      ∫ u : Matrix.unitaryGroup (Fin d) ℂ, (∫ z, f (unitaryActSphere u z) ∂ν) ∂μG :=
    integral_integral_swap_of_hasCompactSupport hcont_prod (HasCompactSupport.of_compactSpace _)
  have h_lhs : ∫ z, I z ∂ν = ∫ z, f z ∂((ν Set.univ) • complexSphereMeasure d) := by
    have hfun : I = fun _ ↦ ∫ w, f w ∂complexSphereMeasure d := by ext z; rw [hI_const z, hI_eq_mu]
    rw [hfun, integral_const, integral_smul_measure, Measure.real, smul_eq_mul]
  have h_rhs : ∫ u : Matrix.unitaryGroup (Fin d) ℂ, (∫ z, f (unitaryActSphere u z) ∂ν) ∂μG =
      ∫ z, f z ∂ν := by
    have hinner : ∀ u : Matrix.unitaryGroup (Fin d) ℂ,
        ∫ z, f (unitaryActSphere u z) ∂ν = ∫ z, f z ∂ν := fun u ↦ by
      calc ∫ z, f (unitaryActSphere u z) ∂ν
          = ∫ z, f z ∂(ν.map (unitaryActSphere u)) :=
              (integral_map (measurable_unitaryActSphere u).aemeasurable
                f.continuous.aestronglyMeasurable).symm
        _ = ∫ z, f z ∂ν := by rw [hν u]
    simp_rw [hinner]; simp [μG]
  rw [← h_lhs, hswap, h_rhs]

end ComplexSphereMeasure

/-! ### Quantitative ball lower bound, positivity on balls, and full support -/

section BallBoundsAndSupport

private def sphereRealCoord {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (k : Fin d ⊕ Fin d) : ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) k

private lemma dist_sq_eq_sum_sphereRealCoord {d : ℕ} (z w : EuclideanSpace ℂ (Fin d)) :
    dist z w ^ 2 = ∑ k : Fin d ⊕ Fin d, (sphereRealCoord z k - sphereRealCoord w k) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [sphereRealCoord, Sum.elim_inl, Sum.elim_inr, Complex.sub_re, Complex.sub_im]; ring

private lemma abs_sphereRealCoord_le_one {d : ℕ} (z : ComplexUnitSphere d)
    (k : Fin d ⊕ Fin d) : |sphereRealCoord (z : EuclideanSpace ℂ (Fin d)) k| ≤ 1 := by
  have hcoord : ∀ i : Fin d, ‖(z : EuclideanSpace ℂ (Fin d)) i‖ ≤ 1 := fun i ↦
    (PiLp.norm_apply_le (z : EuclideanSpace ℂ (Fin d)) i).trans (ComplexUnitSphere.norm_eq_one z).le
  rcases k with i | i
  · exact (Complex.abs_re_le_norm ((z : EuclideanSpace ℂ (Fin d)) i)).trans (hcoord i)
  · exact (Complex.abs_im_le_norm ((z : EuclideanSpace ℂ (Fin d)) i)).trans (hcoord i)

private lemma exists_subinterval_mem_Icc {m : ℕ} (hm : 0 < m) {t : ℝ} (ht1 : -1 ≤ t)
    (ht2 : t ≤ 1) :
    ∃ j : Fin m, -1 + 2 * (j : ℝ) / m ≤ t ∧ t ≤ -1 + 2 * ((j : ℝ) + 1) / m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_, ?_⟩
    · have hle : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      have hle2 : 2 * ((m - 1 : ℕ) : ℝ) / m ≤ 2 := by rw [div_le_iff₀ hm_pos]; linarith
      linarith
    · have hcast : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [Nat.cast_sub hm, Nat.cast_one]; ring
      rw [Fin.val_mk, hcast, mul_div_cancel_right₀ _ hm_pos.ne']; norm_num
  · let s : ℝ := (t + 1) * m / 2
    have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (by linarith) hm_pos.le) two_pos.le
    have hsm : s < m := by dsimp [s]; nlinarith
    let j0 : ℕ := Nat.floor s
    refine ⟨⟨j0, (Nat.floor_lt hs0).mpr hsm⟩, ?_, ?_⟩
    · have hfl : (j0 : ℝ) ≤ s := Nat.floor_le hs0
      have hdiv : 2 * (j0 : ℝ) / m ≤ t + 1 := by
        rw [div_le_iff₀ hm_pos]; dsimp [s] at hfl; linarith
      change -1 + 2 * (j0 : ℝ) / m ≤ t; linarith
    · have hfl : s < (j0 : ℝ) + 1 := Nat.lt_floor_add_one s
      have hdiv : t + 1 < 2 * ((j0 : ℝ) + 1) / m := by
        rw [lt_div_iff₀ hm_pos]; dsimp [s] at hfl; linarith
      change t ≤ -1 + 2 * ((j0 : ℝ) + 1) / m; linarith

private lemma dist_lt_of_sphereRealCoord_cube {d m : ℕ} [NeZero d] (hm : 0 < m)
    {r : ℝ} (hr : 0 < r) (hm_lower : 4 * (d : ℝ) / r < (m : ℝ)) {w w0 : ComplexUnitSphere d}
    (hdiff : ∀ k : Fin d ⊕ Fin d,
      |sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k -
        sphereRealCoord (w0 : EuclideanSpace ℂ (Fin d)) k| ≤ 2 / (m : ℝ)) : dist w w0 < r := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Subtype.dist_eq, ← sq_lt_sq₀ dist_nonneg hr.le, dist_sq_eq_sum_sphereRealCoord]
  have hsum_le : ∑ k : Fin d ⊕ Fin d, (sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k -
      sphereRealCoord (w0 : EuclideanSpace ℂ (Fin d)) k) ^ 2 ≤
      (2 * (d : ℝ)) * (2 / (m : ℝ)) ^ 2 := by
    calc ∑ k : Fin d ⊕ Fin d, (sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k -
          sphereRealCoord (w0 : EuclideanSpace ℂ (Fin d)) k) ^ 2
        ≤ ∑ _k : Fin d ⊕ Fin d, (2 / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdiff k) 2
      _ = (2 * (d : ℝ)) * (2 / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, Fintype.card_sum, two_mul]
  have h2divm : 2 / (m : ℝ) < r / (2 * (d : ℝ)) := by
    rw [div_lt_div_iff₀ hm_pos (by positivity)]
    have hm_mul : 4 * (d : ℝ) < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm_lower
    linarith
  have hlt1 : (2 * (d : ℝ)) * (2 / (m : ℝ)) ^ 2 < (2 * (d : ℝ)) * (r / (2 * (d : ℝ))) ^ 2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2divm (by positivity) two_ne_zero) (by positivity)
  have hle2 : (2 * (d : ℝ)) * (r / (2 * (d : ℝ))) ^ 2 ≤ r ^ 2 := by
    rw [show (2 * (d : ℝ)) * (r / (2 * (d : ℝ))) ^ 2 = r ^ 2 / (2 * (d : ℝ)) by field_simp]
    exact div_le_self (sq_nonneg r) (by linarith)
  exact hsum_le.trans_lt (hlt1.trans_le hle2)

/-- **Polynomial-in-radius lower bound for balls under `complexSphereMeasure`**: for `[NeZero d]`,
there exists a constant `c > 0` such that `ENNReal.ofReal (c * r ^ (2 * d)) ≤ complexSphereMeasure d
(Metric.ball z r)` for every `z : ComplexUnitSphere d` and every `0 < r ≤ 2`. -/
theorem exists_lower_bound_complexSphereMeasure_ball (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : ComplexUnitSphere d) {r : ℝ}, 0 < r → r ≤ 2 →
      ENNReal.ofReal (c * r ^ (2 * d)) ≤ complexSphereMeasure d (Metric.ball z r) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let c : ℝ := ((6 * (d : ℝ)) ^ (2 * d))⁻¹
  refine ⟨c, by positivity, fun z r hr hr2 ↦ ?_⟩
  let m : ℕ := Nat.floor (4 * (d : ℝ) / r) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_lower : 4 * (d : ℝ) / r < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (4 * (d : ℝ) / r)
  have hm_upper : (m : ℝ) ≤ 6 * (d : ℝ) / r := by
    have hfl : (Nat.floor (4 * (d : ℝ) / r) : ℝ) ≤ 4 * (d : ℝ) / r := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) / r := by rw [le_div_iff₀ hr]; linarith
    have hcast : (m : ℝ) = (Nat.floor (4 * (d : ℝ) / r) : ℝ) + 1 := by simp [m]
    have hsum : 4 * (d : ℝ) / r + 2 * (d : ℝ) / r = 6 * (d : ℝ) / r := by ring
    linarith
  let cube : (Fin d ⊕ Fin d → Fin m) → Set (ComplexUnitSphere d) := fun α ↦
    { w : ComplexUnitSphere d | ∀ k : Fin d ⊕ Fin d,
      -1 + 2 * (α k : ℝ) / m ≤ sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k ∧
      sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k ≤ -1 + 2 * ((α k : ℝ) + 1) / m }
  have hcover : (Set.univ : Set (ComplexUnitSphere d)) ⊆ ⋃ α, cube α := fun w _ ↦ by
    have hmem : ∀ k : Fin d ⊕ Fin d, ∃ j : Fin m,
        -1 + 2 * (j : ℝ) / m ≤ sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k ∧
        sphereRealCoord (w : EuclideanSpace ℂ (Fin d)) k ≤ -1 + 2 * ((j : ℝ) + 1) / m :=
      fun k ↦ exists_subinterval_mem_Icc hm_pos (abs_le.mp (abs_sphereRealCoord_le_one w k)).1
        (abs_le.mp (abs_sphereRealCoord_le_one w k)).2
    choose α hα using hmem; exact Set.mem_iUnion.mpr ⟨α, hα⟩
  have hcube_le : ∀ α,
      complexSphereMeasure d (cube α) ≤ complexSphereMeasure d (Metric.ball z r) := fun α ↦ by
    rcases (cube α).eq_empty_or_nonempty with hemp | ⟨w0, hw0⟩
    · simp [hemp]
    · have hsub : cube α ⊆ Metric.ball w0 r := fun w hw ↦ by
        refine Metric.mem_ball.mpr (dist_lt_of_sphereRealCoord_cube hm_pos hr hm_lower fun k ↦ ?_)
        have hw_k := hw k; have hw0_k := hw0 k
        have hwidth : (-1 + 2 * ((α k : ℝ) + 1) / m) - (-1 + 2 * (α k : ℝ) / m) =
            2 / (m : ℝ) := by ring
        rw [abs_le]; constructor <;> linarith
      obtain ⟨u, hu⟩ := exists_unitaryActSphere_eq z w0
      have hball_eq : complexSphereMeasure d (Metric.ball w0 r) =
          complexSphereMeasure d (Metric.ball z r) := by
        rw [← hu]; nth_rw 1 [← map_unitaryActSphere_complexSphereMeasure u]
        rw [Measure.map_apply (measurable_unitaryActSphere u) measurableSet_ball,
          preimage_unitaryActSphere_ball, unitaryActSphere_inv_cancel]
      exact (measure_mono hsub).trans_eq hball_eq
  have huniv_le : (1 : ℝ≥0∞) ≤
      ((m ^ (2 * d) : ℕ) : ℝ≥0∞) * complexSphereMeasure d (Metric.ball z r) := by
    calc (1 : ℝ≥0∞) = complexSphereMeasure d Set.univ := measure_univ.symm
      _ ≤ complexSphereMeasure d (⋃ α, cube α) := measure_mono hcover
      _ ≤ ∑' α : (Fin d ⊕ Fin d → Fin m), complexSphereMeasure d (cube α) := measure_iUnion_le cube
      _ = ∑ α : (Fin d ⊕ Fin d → Fin m), complexSphereMeasure d (cube α) := tsum_fintype _
      _ ≤ ∑ _α : (Fin d ⊕ Fin d → Fin m), complexSphereMeasure d (Metric.ball z r) :=
          Finset.sum_le_sum fun α _ ↦ hcube_le α
      _ = ((m ^ (2 * d) : ℕ) : ℝ≥0∞) * complexSphereMeasure d (Metric.ball z r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, two_mul]
  have hpow_ne_zero : ((m ^ (2 * d) : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos hm_pos (2 * d)).ne'
  have hinv_le : (((m ^ (2 * d) : ℕ) : ℝ≥0∞))⁻¹ ≤ complexSphereMeasure d (Metric.ball z r) := by
    calc ((m ^ (2 * d) : ℕ) : ℝ≥0∞)⁻¹ = ((m ^ (2 * d) : ℕ) : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
      _ ≤ ((m ^ (2 * d) : ℕ) : ℝ≥0∞)⁻¹ *
            (((m ^ (2 * d) : ℕ) : ℝ≥0∞) * complexSphereMeasure d (Metric.ball z r)) := by gcongr
      _ = complexSphereMeasure d (Metric.ball z r) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpow_ne_zero (ENNReal.natCast_ne_top _), one_mul]
  have hreal_le : c * r ^ (2 * d) ≤ ((m : ℝ) ^ (2 * d))⁻¹ := by
    have hm_pow : (m : ℝ) ^ (2 * d) ≤ (6 * (d : ℝ)) ^ (2 * d) / r ^ (2 * d) := by
      have := pow_le_pow_left₀ hm_real_pos.le hm_upper (2 * d); rwa [div_pow] at this
    rw [show c * r ^ (2 * d) = ((6 * (d : ℝ)) ^ (2 * d) / r ^ (2 * d))⁻¹ by
      dsimp [c]; rw [inv_div, div_eq_mul_inv, mul_comm]]
    exact inv_anti₀ (pow_pos hm_real_pos (2 * d)) hm_pow
  calc ENNReal.ofReal (c * r ^ (2 * d))
      ≤ ENNReal.ofReal (((m : ℝ) ^ (2 * d))⁻¹) := ENNReal.ofReal_le_ofReal hreal_le
    _ = (((m ^ (2 * d) : ℕ) : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (pow_pos hm_real_pos (2 * d)), ← Nat.cast_pow,
          ENNReal.ofReal_natCast]
    _ ≤ complexSphereMeasure d (Metric.ball z r) := hinv_le

/-- Every nonempty open metric ball on `ComplexUnitSphere d` (`[NeZero d]`) has strictly
positive `complexSphereMeasure d` measure. -/
theorem complexSphereMeasure_ball_pos (d : ℕ) [NeZero d] (z : ComplexUnitSphere d) {r : ℝ}
    (hr : 0 < r) : 0 < complexSphereMeasure d (Metric.ball z r) := by
  obtain ⟨c, hc, hbound⟩ := exists_lower_bound_complexSphereMeasure_ball d
  by_cases hr2 : r ≤ 2
  · exact (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hr (2 * d)))).trans_le (hbound z hr hr2)
  · exact (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos two_pos (2 * d)))).trans_le
      ((hbound z two_pos le_rfl).trans (measure_mono (Metric.ball_subset_ball (le_of_not_ge hr2))))

/-- `complexSphereMeasure d` assigns strictly positive measure to every nonempty open
subset of `ComplexUnitSphere d`. -/
instance instIsOpenPosMeasureComplexSphereMeasure (d : ℕ) [NeZero d] :
    (complexSphereMeasure d).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    exact ((complexSphereMeasure_ball_pos d z hr).trans_le (measure_mono hball)).ne'

/-- `complexSphereMeasure d` has full topological support equal to `Set.univ`. -/
@[simp] theorem support_complexSphereMeasure (d : ℕ) [NeZero d] :
    (complexSphereMeasure d).support = Set.univ := Measure.support_eq_univ

end BallBoundsAndSupport

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Explicit swap matrix on `ℂ²` sending `(z₀, z₁) ↦ (z₁, z₀)`, as an element of `U(2)`. -/
def swapUnitaryTwo : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ if i ≠ j then (1 : ℂ) else 0), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]⟩

/-- Coordinate evaluation of `swapUnitaryTwo`. -/
@[simp] theorem swapUnitaryTwo_apply (i j : Fin 2) :
    (swapUnitaryTwo : Matrix (Fin 2) (Fin 2) ℂ) i j = if i ≠ j then 1 else 0 := by rfl

/-- Explicit `d = 2` non-vacuity witness: `swapUnitaryTwo` maps `baseSpherePt 2` (`e₀`) to the
second standard basis vector `e₁` on `ComplexUnitSphere 2`, and `e₀ ≠ e₁`. -/
theorem unitaryActSphere_swapUnitaryTwo_baseSpherePt :
    let e1 : ComplexUnitSphere 2 := ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℂ), by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
    unitaryActSphere swapUnitaryTwo (baseSpherePt 2) = e1 ∧ baseSpherePt 2 ≠ e1 := by
  refine ⟨ComplexUnitSphere.ext ?_, fun h ↦ ?_⟩
  · ext i; fin_cases i <;> simp [unitaryActVec_apply, EuclideanSpace.single]
  · have h0 := congrArg (fun z : ComplexUnitSphere 2 ↦ (z : EuclideanSpace ℂ (Fin 2)) 0) h
    simp [EuclideanSpace.single] at h0

/-- Sharpness witness for `U(d)`-invariance: the Dirac mass `Measure.dirac (baseSpherePt 2)`
is not invariant under `unitaryActSphere swapUnitaryTwo`. -/
theorem not_map_dirac_baseSpherePt_eq :
    (Measure.dirac (baseSpherePt 2)).map (unitaryActSphere swapUnitaryTwo) ≠
      Measure.dirac (baseSpherePt 2) := by
  intro h
  have heq := congrArg (fun μ : Measure (ComplexUnitSphere 2) ↦ μ {baseSpherePt 2}) h
  obtain ⟨h_eq, h_ne⟩ := unitaryActSphere_swapUnitaryTwo_baseSpherePt
  have hne : unitaryActSphere swapUnitaryTwo (baseSpherePt 2) ≠ baseSpherePt 2 := h_eq ▸ h_ne.symm
  have hmem : baseSpherePt 2 ∉ unitaryActSphere swapUnitaryTwo ⁻¹' {baseSpherePt 2} := by
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne
  have hm_pre : MeasurableSet (unitaryActSphere swapUnitaryTwo ⁻¹' {baseSpherePt 2}) :=
    (measurableSet_singleton (baseSpherePt 2)).preimage (measurable_unitaryActSphere _)
  rw [Measure.map_apply (measurable_unitaryActSphere _) (measurableSet_singleton _),
    Measure.dirac_apply' _ hm_pre, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem hmem, Set.indicator_of_mem (Set.mem_singleton _)] at heq
  exact zero_ne_one heq

/-- Sharpness witness for `eq_smul_complexSphereMeasure_of_unitaryInvariant`: dropping the
`U(2)`-invariance hypothesis allows finite Borel measures
`ν ≠ (ν Set.univ) • complexSphereMeasure 2`, witnessed by `ν = Measure.dirac (baseSpherePt 2)`. -/
theorem dirac_baseSpherePt_ne_smul_complexSphereMeasure :
    Measure.dirac (baseSpherePt 2) ≠
      (Measure.dirac (baseSpherePt 2) Set.univ) • complexSphereMeasure 2 := by
  intro h
  let e1 : ComplexUnitSphere 2 := ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℂ), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.single, PiLp.norm_single, norm_one]⟩
  let B : Set (ComplexUnitSphere 2) := Metric.ball e1 (1 / 2)
  have heval := congrArg (fun μ : Measure (ComplexUnitSphere 2) ↦ μ B) h
  have hdist : 1 ≤ dist (baseSpherePt 2) e1 := by
    have hsq : (1 : ℝ) ≤ dist (baseSpherePt 2) e1 ^ 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      have h0 : dist ((baseSpherePt 2 : EuclideanSpace ℂ (Fin 2)) 0)
          ((e1 : EuclideanSpace ℂ (Fin 2)) 0) = 1 := by simp [e1, EuclideanSpace.single]
      rw [h0]
      linarith [sq_nonneg (dist ((baseSpherePt 2 : EuclideanSpace ℂ (Fin 2)) 1)
        ((e1 : EuclideanSpace ℂ (Fin 2)) 1))]
    nlinarith [dist_nonneg (x := baseSpherePt 2) (y := e1)]
  have hnotmem : baseSpherePt 2 ∉ B := by rw [Metric.mem_ball, not_lt]; linarith
  have hdirac_zero : Measure.dirac (baseSpherePt 2) B = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_ball, Set.indicator_of_notMem hnotmem]
  have hsmul_pos : 0 < ((Measure.dirac (baseSpherePt 2) Set.univ) • complexSphereMeasure 2) B := by
    rw [measure_univ (μ := Measure.dirac (baseSpherePt 2)), one_smul]
    exact complexSphereMeasure_ball_pos 2 e1 (by norm_num)
  rw [hdirac_zero] at heval; exact hsmul_pos.ne heval

end Witnesses

end PaperLib.SeveralComplexVariables
