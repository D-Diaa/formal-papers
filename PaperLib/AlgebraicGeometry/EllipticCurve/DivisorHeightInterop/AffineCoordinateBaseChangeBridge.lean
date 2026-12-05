/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EllipticCurve.CMFiltration
public import PaperLib.AlgebraicGeometry.EllipticCurve.CanonicalHeightCount
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Isogeny

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Affine Coordinate Ring Base Change, Canonical Heights, and CM Filtration Interoperability

This module bridges the affine coordinate-ring base-change API, Weierstrass invariants, Néron–Tate
canonical heights, complex-multiplication (CM) endomorphisms, local-field formal-group filtrations,
and Northcott bounded-height counting on elliptic curves under standard Lean axioms.

## Main declarations

* `AlgebraicGeometry.EllipticDivisorInterop.coordinateRing_baseChange_tensorEquiv`: canonical
  `A`-algebra equivalence `(A ⊗[R] W.CoordinateRing) ≃ₐ[A] (W⁄A).CoordinateRing`, together with
  evaluation rules on generators, compatibility with involution `conj`, `CoordinateRing.basis`,
  `Algebra.trace`, `Algebra.norm`, `XClass`/`YClass`, self-base-change, scalar towers, and transfer
  of `IsIntegrallyClosed` and `IsDedekindDomain` across field extensions.
* `AlgebraicGeometry.EllipticDivisorInterop.discriminant_jInvariant_baseChange_eq`: base-change
  compatibility of the discriminant `Δ`, the `j`-invariant, the `bᵢ`/`cᵢ` invariants, `Δ'`,
  `VariableChange`, scalar towers, and `WeierstrassCurve.Affine.pointMap`.
* `AlgebraicGeometry.EllipticDivisorInterop.canonicalHeight_parallelogram_pairing`: polarization
  and nonnegativity of the Néron–Tate pairing, quadratic expansion of `a • P + b • Q`,
  Cauchy–Schwarz, the triangle inequality for `√ĥ`, Gram positive semidefiniteness, torsion-radical
  characterization via `Northcott`, and dual-isogeny adjointness.
* `AlgebraicGeometry.EllipticDivisorInterop.cmEndomorphism_height_scaling`: degree determination
  for endomorphisms satisfying `φ² - b • φ + c • 1 = 0` with `b² - 4 c ≤ 0`, canonical-height
  scaling `(φ.pointMap P).canonicalHeight = c * P.canonicalHeight`, multiplicative scaling, and
  preservation of local-field formal-group filtrations and `filtrationVal`.
* `AlgebraicGeometry.EllipticDivisorInterop.boundedHeight_northcott_count_mono`: Northcott
  finiteness and monotonicity of canonical-height sublevel sets, naïve-versus-canonical counting
  sandwiches, isogeny-image height containment, and coset-bound monotonicity.
* Concrete non-vacuity witnesses on `y² = x³ - x` (`TauCeti.CurveX3SubX.curve`).
-/

public section

open Polynomial _root_.WeierstrassCurve
open scoped TensorProduct Polynomial.Bivariate

namespace AlgebraicGeometry.EllipticDivisorInterop

/-! ### Section 1: Affine Coordinate Ring Base Change -/

section CoordinateRingBaseChange

open scoped WeierstrassCurve.Affine

universe u v w

variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)
  (A : Type v) [CommRing A] [Algebra R A]

/-- The canonical ring homomorphism `W.CoordinateRing →+* (W⁄A).CoordinateRing` induced by
`algebraMap R A`, aligned with the affine base-change spelling `W⁄A`. -/
noncomputable def coordinateRingBaseChangeMap : W.CoordinateRing →+* (W⁄A).CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.map W (algebraMap R A)

/-- `coordinateRingBaseChangeMap` is definitionally `CoordinateRing.map W (algebraMap R A)`. -/
theorem coordinateRingBaseChangeMap_def :
    (coordinateRingBaseChangeMap W A :
        W.CoordinateRing →+* (W.map (algebraMap R A)).CoordinateRing) =
      WeierstrassCurve.Affine.CoordinateRing.map W (algebraMap R A) := by
  rfl

/-- `coordinateRingBaseChangeMap` maps base constants along `algebraMap R A`. -/
@[simp]
theorem coordinateRingBaseChangeMap_algebraMap (r : R) :
    coordinateRingBaseChangeMap W A (algebraMap R W.CoordinateRing r) =
      algebraMap A (W⁄A).CoordinateRing (algebraMap R A r) :=
  WeierstrassCurve.Affine.CoordinateRing.map_algebraMap W (algebraMap R A) r

/-- `coordinateRingBaseChangeMap` preserves the `X`-coordinate generator. -/
@[simp]
theorem coordinateRingBaseChangeMap_of_X :
    coordinateRingBaseChangeMap W A (AdjoinRoot.of W.polynomial X) =
      AdjoinRoot.of (W⁄A).polynomial X :=
  WeierstrassCurve.Affine.CoordinateRing.map_of_X W (algebraMap R A)

/-- `coordinateRingBaseChangeMap` preserves the `Y`-coordinate generator. -/
@[simp]
theorem coordinateRingBaseChangeMap_root :
    coordinateRingBaseChangeMap W A (AdjoinRoot.root W.polynomial) =
      AdjoinRoot.root (W⁄A).polynomial :=
  WeierstrassCurve.Affine.CoordinateRing.map_root W (algebraMap R A)

/-- `coordinateRingBaseChangeMap` maps `XClass W x` to `XClass (W⁄A) (algebraMap R A x)`. -/
@[simp]
theorem coordinateRingBaseChangeMap_XClass (x : R) :
    coordinateRingBaseChangeMap W A (WeierstrassCurve.Affine.CoordinateRing.XClass W x) =
      WeierstrassCurve.Affine.CoordinateRing.XClass (W⁄A) (algebraMap R A x) :=
  WeierstrassCurve.Affine.CoordinateRing.map_XClass W (algebraMap R A) x

/-- `coordinateRingBaseChangeMap` maps `YClass W y` to `YClass (W⁄A) (y.map _)`. -/
@[simp]
theorem coordinateRingBaseChangeMap_YClass (y : R[X]) :
    coordinateRingBaseChangeMap W A (WeierstrassCurve.Affine.CoordinateRing.YClass W y) =
      WeierstrassCurve.Affine.CoordinateRing.YClass (W⁄A) (y.map (algebraMap R A)) :=
  WeierstrassCurve.Affine.CoordinateRing.map_YClass W (algebraMap R A) y

/-- `coordinateRingBaseChangeMap` is semilinear over `R[X] → A[X]`. -/
theorem coordinateRingBaseChangeMap_smul (p : R[X]) (z : W.CoordinateRing) :
    coordinateRingBaseChangeMap W A (p • z) =
      p.map (algebraMap R A) • coordinateRingBaseChangeMap W A z :=
  WeierstrassCurve.Affine.CoordinateRing.map_smul (W' := W) (algebraMap R A) p z

/-- `coordinateRingBaseChangeMap` commutes with `CoordinateRing.mk`. -/
theorem coordinateRingBaseChangeMap_mk (p : R[X][Y]) :
    coordinateRingBaseChangeMap W A (WeierstrassCurve.Affine.CoordinateRing.mk W p) =
      WeierstrassCurve.Affine.CoordinateRing.mk (W⁄A)
        (p.map (Polynomial.mapRingHom (algebraMap R A))) :=
  WeierstrassCurve.Affine.CoordinateRing.map_mk (W' := W) (algebraMap R A) p

private noncomputable def coordBaseChangeToFun :
    (A ⊗[R] W.CoordinateRing) →ₐ[A] (W⁄A).CoordinateRing :=
  let g : W.CoordinateRing →ₐ[R] (W⁄A).CoordinateRing :=
    { toRingHom := coordinateRingBaseChangeMap W A
      commutes' := fun r ↦ by
        simp only [RingHom.toFun_eq_coe, coordinateRingBaseChangeMap_algebraMap,
          IsScalarTower.algebraMap_apply R A (W⁄A).CoordinateRing] }
  Algebra.TensorProduct.lift (Algebra.ofId A (W⁄A).CoordinateRing) g (fun _ _ ↦ mul_comm _ _)

private noncomputable def coordBaseChangePolyHom :
    A[X] →ₐ[A] A ⊗[R] W.CoordinateRing :=
  Polynomial.aeval ((1 : A) ⊗ₜ[R] AdjoinRoot.of W.polynomial X)

private theorem coordBaseChangePolyHom_comp_map :
    (coordBaseChangePolyHom W A).toRingHom.comp (Polynomial.mapRingHom (algebraMap R A)) =
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := W.CoordinateRing)).toRingHom.comp
        (AdjoinRoot.of W.polynomial) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [coordBaseChangePolyHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.algebraMap_self, RingHom.id_apply, ← mul_one (algebraMap R A r),
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    congr 1
  · simp only [coordBaseChangePolyHom, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
      Algebra.TensorProduct.includeRight_apply]

private theorem coordBaseChange_eval₂_eq_zero :
    (W⁄A).polynomial.eval₂ (coordBaseChangePolyHom W A)
      ((1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial) = 0 := by
  have hpoly : (W⁄A).polynomial =
      W.polynomial.map (Polynomial.mapRingHom (algebraMap R A)) :=
    WeierstrassCurve.Affine.map_polynomial W (algebraMap R A)
  rw [hpoly, Polynomial.eval₂_map]
  change W.polynomial.eval₂
    ((coordBaseChangePolyHom W A).toRingHom.comp (Polynomial.mapRingHom (algebraMap R A)))
    ((1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial) = 0
  rw [coordBaseChangePolyHom_comp_map]
  have hr : ((1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial) =
      (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := W.CoordinateRing)).toRingHom
        (AdjoinRoot.root W.polynomial) := rfl
  rw [hr, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

private noncomputable def coordBaseChangeInvFun :
    (W⁄A).CoordinateRing →ₐ[A] A ⊗[R] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom (W⁄A).polynomial (coordBaseChangePolyHom W A)
    ((1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial) (coordBaseChange_eval₂_eq_zero W A)

private theorem coordBaseChangeToFun_tmul (a : A) (z : W.CoordinateRing) :
    coordBaseChangeToFun W A (a ⊗ₜ[R] z) =
      algebraMap A (W⁄A).CoordinateRing a * coordinateRingBaseChangeMap W A z :=
  Algebra.TensorProduct.lift_tmul (Algebra.ofId A (W⁄A).CoordinateRing) _
    (fun _ _ ↦ mul_comm _ _) a z

private theorem coordBaseChange_right_inv :
    (coordBaseChangeToFun W A).comp (coordBaseChangeInvFun W A) =
      AlgHom.id A (W⁄A).CoordinateRing := by
  apply AlgHom.toRingHom_injective
  apply WeierstrassCurve.Affine.CoordinateRing.ringHom_ext
  · intro a
    simp only [AlgHom.comp_toRingHom, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.commutes]
  · change coordBaseChangeToFun W A (coordBaseChangeInvFun W A
        (AdjoinRoot.of (W⁄A).polynomial X)) = AdjoinRoot.of (W⁄A).polynomial X
    rw [coordBaseChangeInvFun, AdjoinRoot.liftAlgHom_of, coordBaseChangePolyHom, Polynomial.aeval_X,
      coordBaseChangeToFun_tmul, map_one, one_mul, coordinateRingBaseChangeMap_of_X]
  · change coordBaseChangeToFun W A (coordBaseChangeInvFun W A
        (AdjoinRoot.root (W⁄A).polynomial)) = AdjoinRoot.root (W⁄A).polynomial
    rw [coordBaseChangeInvFun, AdjoinRoot.liftAlgHom_root,
      coordBaseChangeToFun_tmul, map_one, one_mul, coordinateRingBaseChangeMap_root]

private theorem coordBaseChange_left_inv :
    (coordBaseChangeInvFun W A).comp (coordBaseChangeToFun W A) =
      AlgHom.id A (A ⊗[R] W.CoordinateRing) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply AlgHom.toRingHom_injective
    apply WeierstrassCurve.Affine.CoordinateRing.ringHom_ext
    · intro r
      change coordBaseChangeInvFun W A (coordBaseChangeToFun W A
          ((1 : A) ⊗ₜ[R] algebraMap R W.CoordinateRing r)) =
        (1 : A) ⊗ₜ[R] algebraMap R W.CoordinateRing r
      rw [coordBaseChangeToFun_tmul, map_one, one_mul, coordinateRingBaseChangeMap_algebraMap,
        AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, ← mul_one (algebraMap R A r), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    · change coordBaseChangeInvFun W A (coordBaseChangeToFun W A
          ((1 : A) ⊗ₜ[R] AdjoinRoot.of W.polynomial X)) =
        (1 : A) ⊗ₜ[R] AdjoinRoot.of W.polynomial X
      rw [coordBaseChangeToFun_tmul, map_one, one_mul, coordinateRingBaseChangeMap_of_X,
        coordBaseChangeInvFun, AdjoinRoot.liftAlgHom_of, coordBaseChangePolyHom, Polynomial.aeval_X]
    · change coordBaseChangeInvFun W A (coordBaseChangeToFun W A
          ((1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial)) =
        (1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial
      rw [coordBaseChangeToFun_tmul, map_one, one_mul, coordinateRingBaseChangeMap_root,
        coordBaseChangeInvFun, AdjoinRoot.liftAlgHom_root]

/-- **Base-change tensor-product equivalence for affine Weierstrass coordinate rings.**
For any commutative ring `R`, affine Weierstrass curve `W` over `R`, and `R`-algebra `A`,
there is a canonical `A`-algebra isomorphism
`(A ⊗[R] W.CoordinateRing) ≃ₐ[A] (W⁄A).CoordinateRing`
sending `a ⊗ₜ[R] z` to `algebraMap A _ a * CoordinateRing.map W (algebraMap R A) z`. -/
@[nolint defsWithUnderscore]
noncomputable def coordinateRing_baseChange_tensorEquiv :
    (A ⊗[R] W.CoordinateRing) ≃ₐ[A] (W⁄A).CoordinateRing :=
  AlgEquiv.ofAlgHom (coordBaseChangeToFun W A) (coordBaseChangeInvFun W A)
    (coordBaseChange_right_inv W A) (coordBaseChange_left_inv W A)

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on pure tensors. -/
@[simp]
theorem coordinateRing_baseChange_tensorEquiv_tmul (a : A) (z : W.CoordinateRing) :
    coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z) =
      algebraMap A (W⁄A).CoordinateRing a * coordinateRingBaseChangeMap W A z :=
  coordBaseChangeToFun_tmul W A a z

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on pure tensors in the
`CoordinateRing.map` spelling. -/
theorem coordinateRing_baseChange_tensorEquiv_tmul_map (a : A) (z : W.CoordinateRing) :
    coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z) =
      algebraMap A (W.map (algebraMap R A)).CoordinateRing a *
        WeierstrassCurve.Affine.CoordinateRing.map W (algebraMap R A) z :=
  coordBaseChangeToFun_tmul W A a z

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on `1 ⊗ₜ z`. -/
theorem coordinateRing_baseChange_tensorEquiv_one_tmul (z : W.CoordinateRing) :
    coordinateRing_baseChange_tensorEquiv W A ((1 : A) ⊗ₜ[R] z) =
      coordinateRingBaseChangeMap W A z := by
  simp only [coordinateRing_baseChange_tensorEquiv_tmul, map_one, one_mul]

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on `a ⊗ₜ 1`. -/
theorem coordinateRing_baseChange_tensorEquiv_tmul_one (a : A) :
    coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] (1 : W.CoordinateRing)) =
      algebraMap A (W⁄A).CoordinateRing a := by
  simp only [coordinateRing_baseChange_tensorEquiv_tmul, map_one, mul_one]

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on `a ⊗ₜ X`. -/
theorem coordinateRing_baseChange_tensorEquiv_tmul_of_X (a : A) :
    coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] AdjoinRoot.of W.polynomial X) =
      algebraMap A (W⁄A).CoordinateRing a * AdjoinRoot.of (W⁄A).polynomial X := by
  simp only [coordinateRing_baseChange_tensorEquiv_tmul, coordinateRingBaseChangeMap_of_X]

/-- Evaluation of `coordinateRing_baseChange_tensorEquiv` on `a ⊗ₜ Y`. -/
theorem coordinateRing_baseChange_tensorEquiv_tmul_root (a : A) :
    coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] AdjoinRoot.root W.polynomial) =
      algebraMap A (W⁄A).CoordinateRing a * AdjoinRoot.root (W⁄A).polynomial := by
  simp only [coordinateRing_baseChange_tensorEquiv_tmul, coordinateRingBaseChangeMap_root]

/-- Evaluation of `(coordinateRing_baseChange_tensorEquiv W A).symm` on constants in `A`. -/
theorem coordinateRing_baseChange_tensorEquiv_symm_algebraMap (a : A) :
    (coordinateRing_baseChange_tensorEquiv W A).symm
        (algebraMap A (W⁄A).CoordinateRing a) =
      a ⊗ₜ[R] (1 : W.CoordinateRing) := by
  rw [AlgEquiv.symm_apply_eq, coordinateRing_baseChange_tensorEquiv_tmul_one]

/-- Evaluation of `(coordinateRing_baseChange_tensorEquiv W A).symm` on the `X`-generator. -/
@[simp]
theorem coordinateRing_baseChange_tensorEquiv_symm_of_X :
    (coordinateRing_baseChange_tensorEquiv W A).symm (AdjoinRoot.of (W⁄A).polynomial X) =
      (1 : A) ⊗ₜ[R] AdjoinRoot.of W.polynomial X := by
  rw [AlgEquiv.symm_apply_eq, coordinateRing_baseChange_tensorEquiv_tmul_of_X, map_one, one_mul]

/-- Evaluation of `(coordinateRing_baseChange_tensorEquiv W A).symm` on the `Y`-generator. -/
@[simp]
theorem coordinateRing_baseChange_tensorEquiv_symm_root :
    (coordinateRing_baseChange_tensorEquiv W A).symm (AdjoinRoot.root (W⁄A).polynomial) =
      (1 : A) ⊗ₜ[R] AdjoinRoot.root W.polynomial := by
  rw [AlgEquiv.symm_apply_eq, coordinateRing_baseChange_tensorEquiv_tmul_root, map_one, one_mul]

/-- `coordinateRing_baseChange_tensorEquiv` carries `1 ⊗ₜ XClass W x` to `XClass (W⁄A) x`. -/
theorem coordinateRing_baseChange_tensorEquiv_one_tmul_XClass (x : R) :
    coordinateRing_baseChange_tensorEquiv W A
        ((1 : A) ⊗ₜ[R] WeierstrassCurve.Affine.CoordinateRing.XClass W x) =
      WeierstrassCurve.Affine.CoordinateRing.XClass (W⁄A) (algebraMap R A x) := by
  rw [coordinateRing_baseChange_tensorEquiv_one_tmul, coordinateRingBaseChangeMap_XClass]

/-- `coordinateRing_baseChange_tensorEquiv` carries `1 ⊗ₜ YClass W y` to
`YClass (W⁄A) (y.map _)`. -/
theorem coordinateRing_baseChange_tensorEquiv_one_tmul_YClass (y : R[X]) :
    coordinateRing_baseChange_tensorEquiv W A
        ((1 : A) ⊗ₜ[R] WeierstrassCurve.Affine.CoordinateRing.YClass W y) =
      WeierstrassCurve.Affine.CoordinateRing.YClass (W⁄A) (y.map (algebraMap R A)) := by
  rw [coordinateRing_baseChange_tensorEquiv_one_tmul, coordinateRingBaseChangeMap_YClass]

/-- Action of `coordinateRing_baseChange_tensorEquiv` on the `R[X]`-basis element `0` (`1`). -/
theorem coordinateRing_baseChange_tensorEquiv_basis_zero (a : A) :
    coordinateRing_baseChange_tensorEquiv W A
        (a ⊗ₜ[R] WeierstrassCurve.Affine.CoordinateRing.basis W 0) =
      (C a) • WeierstrassCurve.Affine.CoordinateRing.basis (W⁄A) 0 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.basis_zero,
    WeierstrassCurve.Affine.CoordinateRing.basis_zero,
    coordinateRing_baseChange_tensorEquiv_tmul_one,
    WeierstrassCurve.Affine.CoordinateRing.smul,
    WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap, mul_one,
    IsScalarTower.algebraMap_apply A A[X] (W⁄A).CoordinateRing, Polynomial.algebraMap_eq]

/-- Action of `coordinateRing_baseChange_tensorEquiv` on the `R[X]`-basis element `1` (`mk W Y`). -/
theorem coordinateRing_baseChange_tensorEquiv_basis_one (a : A) :
    coordinateRing_baseChange_tensorEquiv W A
        (a ⊗ₜ[R] WeierstrassCurve.Affine.CoordinateRing.basis W 1) =
      (C a) • WeierstrassCurve.Affine.CoordinateRing.basis (W⁄A) 1 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.basis_one,
    WeierstrassCurve.Affine.CoordinateRing.basis_one,
    WeierstrassCurve.Affine.CoordinateRing.smul,
    WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply A A[X] (W⁄A).CoordinateRing]
  simpa only [WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.mk_X] using
    coordinateRing_baseChange_tensorEquiv_tmul_root W A a

/-- Action of `coordinateRing_baseChange_tensorEquiv` on an `R[X]`-basis decomposition
`p • 1 + q • mk W Y`. -/
theorem coordinateRing_baseChange_tensorEquiv_smul_basis (a : A) (p q : R[X]) :
    coordinateRing_baseChange_tensorEquiv W A
        (a ⊗ₜ[R] (p • (1 : W.CoordinateRing) +
          q • WeierstrassCurve.Affine.CoordinateRing.mk W Y)) =
      (C a * p.map (algebraMap R A)) • (1 : (W⁄A).CoordinateRing) +
        (C a * q.map (algebraMap R A)) •
          WeierstrassCurve.Affine.CoordinateRing.mk (W⁄A) Y := by
  rw [coordinateRing_baseChange_tensorEquiv_tmul, map_add, coordinateRingBaseChangeMap_smul,
    coordinateRingBaseChangeMap_smul, map_one, coordinateRingBaseChangeMap_mk,
    Polynomial.map_X, mul_add]
  have hmul (r : A[X]) (u : (W⁄A).CoordinateRing) :
      algebraMap A (W⁄A).CoordinateRing a * (r • u) = (C a * r) • u := by
    rw [WeierstrassCurve.Affine.CoordinateRing.smul,
      WeierstrassCurve.Affine.CoordinateRing.smul,
      WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
      WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap, map_mul, mul_assoc,
      IsScalarTower.algebraMap_apply A A[X] (W⁄A).CoordinateRing, Polynomial.algebraMap_eq]
  rw [hmul, hmul]

/-- Compatibility of `coordinateRing_baseChange_tensorEquiv` with the hyperelliptic involution
`CoordinateRing.conj`. -/
theorem conj_coordinateRing_baseChange_tensorEquiv_tmul (a : A) (z : W.CoordinateRing) :
    WeierstrassCurve.Affine.CoordinateRing.conj (W⁄A)
        (coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z)) =
      coordinateRing_baseChange_tensorEquiv W A
        (a ⊗ₜ[R] WeierstrassCurve.Affine.CoordinateRing.conj W z) := by
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
  rw [coordinateRing_baseChange_tensorEquiv_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.conj_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.conj_smul_basis,
    coordinateRing_baseChange_tensorEquiv_tmul, coordinateRingBaseChangeMap_mk]
  have hneg : (W.negPolynomial).map (Polynomial.mapRingHom (algebraMap R A)) =
      (W⁄A).negPolynomial := by
    simp only [WeierstrassCurve.Affine.negPolynomial, Polynomial.map_sub, Polynomial.map_neg,
      Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_add,
      Polynomial.map_mul, WeierstrassCurve.Affine.baseChange,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, hneg,
    Polynomial.coe_mapRingHom]
  have ha : algebraMap A (W⁄A).CoordinateRing a =
      WeierstrassCurve.Affine.CoordinateRing.mk (W⁄A) (C (C a)) := by
    rw [WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
      IsScalarTower.algebraMap_apply A A[X] (W⁄A).CoordinateRing, Polynomial.algebraMap_eq]
  rw [ha, ← map_mul]
  congr 1
  simp only [Polynomial.C_mul, mul_add, mul_assoc]

/-- Base-change compatibility of `Algebra.trace` on `W.CoordinateRing` over `R[X]`. -/
theorem trace_coordinateRing_baseChange_tensorEquiv_tmul (a : A) (z : W.CoordinateRing) :
    Algebra.trace A[X] (W⁄A).CoordinateRing
        (coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z)) =
      C a * (Algebra.trace R[X] W.CoordinateRing z).map (algebraMap R A) := by
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
  rw [coordinateRing_baseChange_tensorEquiv_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.trace_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.trace_smul_basis,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
  change 2 * (C a * p.map (algebraMap R A)) -
      C a * q.map (algebraMap R A) * (C (algebraMap R A W.a₁) * X + C (algebraMap R A W.a₃)) = _
  ring

/-- Base-change compatibility of `Algebra.trace` on `1 ⊗ₜ z`. -/
theorem trace_coordinateRing_baseChange_tensorEquiv_one_tmul (z : W.CoordinateRing) :
    Algebra.trace A[X] (W⁄A).CoordinateRing
        (coordinateRing_baseChange_tensorEquiv W A ((1 : A) ⊗ₜ[R] z)) =
      (Algebra.trace R[X] W.CoordinateRing z).map (algebraMap R A) := by
  rw [trace_coordinateRing_baseChange_tensorEquiv_tmul, map_one, one_mul]

/-- Base-change compatibility of `Algebra.norm` on `W.CoordinateRing` over `R[X]`. -/
theorem norm_coordinateRing_baseChange_tensorEquiv_tmul (a : A) (z : W.CoordinateRing) :
    Algebra.norm A[X] (coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z)) =
      C (a ^ 2) * (Algebra.norm R[X] z).map (algebraMap R A) := by
  obtain ⟨p, q, rfl⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
  rw [coordinateRing_baseChange_tensorEquiv_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis,
    WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, map_pow]
  change (C a * p.map (algebraMap R A)) ^ 2 -
      C a * p.map (algebraMap R A) * (C a * q.map (algebraMap R A)) *
        (C (algebraMap R A W.a₁) * X + C (algebraMap R A W.a₃)) -
      (C a * q.map (algebraMap R A)) ^ 2 *
        (X ^ 3 + C (algebraMap R A W.a₂) * X ^ 2 + C (algebraMap R A W.a₄) * X +
          C (algebraMap R A W.a₆)) = _
  ring

/-- Base-change compatibility of `Algebra.norm` on `1 ⊗ₜ z`. -/
theorem norm_coordinateRing_baseChange_tensorEquiv_one_tmul (z : W.CoordinateRing) :
    Algebra.norm A[X] (coordinateRing_baseChange_tensorEquiv W A ((1 : A) ⊗ₜ[R] z)) =
      (Algebra.norm R[X] z).map (algebraMap R A) := by
  rw [norm_coordinateRing_baseChange_tensorEquiv_tmul, one_pow, map_one, one_mul]

/-- Self-base-change compatibility: when `A = R`, `coordinateRing_baseChange_tensorEquiv W R`
agrees on pure tensors with scalar multiplication `r • z` (mapped via `algebraMap R R`). -/
theorem coordinateRing_baseChange_tensorEquiv_self_tmul (r : R) (z : W.CoordinateRing) :
    coordinateRing_baseChange_tensorEquiv W R (r ⊗ₜ[R] z) =
      coordinateRingBaseChangeMap W R (r • z) := by
  rw [coordinateRing_baseChange_tensorEquiv_tmul, Algebra.smul_def, map_mul,
    coordinateRingBaseChangeMap_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]

/-- Scalar-tower transitivity for affine Weierstrass curves: `(W⁄A)⁄B = W⁄B`. -/
theorem affine_baseChange_tower_eq
    (B : Type w) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    (W⁄A)⁄B = W⁄B :=
  (WeierstrassCurve.map_map W (algebraMap R A) (algebraMap A B)).trans
    (by rw [← IsScalarTower.algebraMap_eq R A B]; rfl)

/-- Tower transitivity of `coordinateRing_baseChange_tensorEquiv` along `R → A → B`:
composing the two-stage base change agrees with the direct base change from `R` to `B`. -/
theorem coordinateRing_baseChange_tensorEquiv_tower_tmul
    (B : Type w) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (b : B) (a : A) (z : W.CoordinateRing) :
    coordinateRing_baseChange_tensorEquiv (W⁄A) B
        (b ⊗ₜ[A] coordinateRing_baseChange_tensorEquiv W A (a ⊗ₜ[R] z)) =
      ((affine_baseChange_tower_eq W A B).symm ▸
        coordinateRing_baseChange_tensorEquiv W B
          ((b * algebraMap A B a) ⊗ₜ[R] z) : ((W⁄A)⁄B).CoordinateRing) := by
  have hcomp : (algebraMap A B).comp (algebraMap R A) = algebraMap R B :=
    (IsScalarTower.algebraMap_eq R A B).symm
  rw [coordinateRing_baseChange_tensorEquiv_tmul, coordinateRing_baseChange_tensorEquiv_tmul,
    map_mul, coordinateRingBaseChangeMap_algebraMap, ← mul_assoc, ← map_mul]
  have hmap : coordinateRingBaseChangeMap (W⁄A) B (coordinateRingBaseChangeMap W A z) =
      WeierstrassCurve.Affine.CoordinateRing.map W
        ((algebraMap A B).comp (algebraMap R A)) z :=
    WeierstrassCurve.Affine.CoordinateRing.map_map W (algebraMap R A) (algebraMap A B) z
  have hrec : ∀ {f₁ f₂ : R →+* B} (hf : f₁ = f₂),
      algebraMap B (W.map f₁).CoordinateRing (b * algebraMap A B a) *
          WeierstrassCurve.Affine.CoordinateRing.map W f₁ z =
        (congrArg W.map hf.symm ▸
          (algebraMap B (W.map f₂).CoordinateRing (b * algebraMap A B a) *
            WeierstrassCurve.Affine.CoordinateRing.map W f₂ z) :
          (W.map f₁).CoordinateRing) := by
    rintro f₁ _ rfl; rfl
  rw [hmap, coordinateRing_baseChange_tensorEquiv_tmul]
  exact hrec hcomp

private theorem isDedekindDomain_of_ringEquiv {S T : Type*} [CommRing S] [CommRing T]
    [IsDedekindDomain S] (e : S ≃+* T) : IsDedekindDomain T := by
  have : Nontrivial T := e.symm.surjective.nontrivial
  have : NoZeroDivisors T := ⟨fun {x y} hxy ↦ by
    have h0 : e.symm x * e.symm y = 0 := by rw [← map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact Or.inl (by simpa using congrArg e hx)
    · exact Or.inr (by simpa using congrArg e hy)⟩
  have : IsDomain T := {}
  have : IsNoetherianRing T := isNoetherianRing_of_surjective S T e.toRingHom e.surjective
  have : IsIntegrallyClosed T := IsIntegrallyClosed.of_equiv e
  have : Ring.DimensionLEOne T := by
    refine ⟨fun {p} hp hprime ↦ ?_⟩
    have hcomap_ne : p.comap e.toRingHom ≠ ⊥ := fun hbot ↦ by
      apply hp
      rw [eq_bot_iff]
      intro b hb
      have h0 : e.symm b = 0 := by
        have hmem : e.symm b ∈ p.comap e.toRingHom := by
          change e (e.symm b) ∈ p
          rwa [e.apply_symm_apply]
        rwa [hbot, Ideal.mem_bot] at hmem
      have : b = 0 := by simpa using congrArg e h0
      rw [this]
      exact Ideal.zero_mem _
    have : (p.comap e.toRingHom).IsPrime := Ideal.IsPrime.comap e.toRingHom
    have hmax : (p.comap e.toRingHom).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime hcomap_ne inferInstance
    have hmap : Ideal.map e.toRingHom (p.comap e.toRingHom) = p :=
      Ideal.map_comap_of_surjective e.toRingHom e.surjective p
    rw [← hmap]
    exact Ideal.map_isMaximal_of_equiv e
  exact {}

/-- Across any field extension `L / K` of an elliptic curve `W`, both the base-changed coordinate
ring `(W⁄L).CoordinateRing` and its tensor-product model `L ⊗[K] W.CoordinateRing` are integrally
closed Dedekind domains. -/
theorem isIntegrallyClosed_and_isDedekindDomain_baseChange
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic] :
    IsIntegrallyClosed (W⁄L).CoordinateRing ∧
      IsDedekindDomain (W⁄L).CoordinateRing ∧
      IsIntegrallyClosed (L ⊗[K] W.CoordinateRing) ∧
      IsDedekindDomain (L ⊗[K] W.CoordinateRing) := by
  have : (W⁄L).IsElliptic := inferInstance
  have hIC : IsIntegrallyClosed (W⁄L).CoordinateRing := inferInstance
  have hDD : IsDedekindDomain (W⁄L).CoordinateRing := inferInstance
  let e : (W⁄L).CoordinateRing ≃+* (L ⊗[K] W.CoordinateRing) :=
    (coordinateRing_baseChange_tensorEquiv W L).symm.toRingEquiv
  exact ⟨hIC, hDD, IsIntegrallyClosed.of_equiv e, isDedekindDomain_of_ringEquiv e⟩

end CoordinateRingBaseChange

/-! ### Section 2: Discriminant, `j`-Invariant, Variable Change, and Point-Map Compatibility -/

section DiscriminantAndPointMapBaseChange

universe u v w

/-- **Base-change invariance of the discriminant and `j`-invariant** of an elliptic Weierstrass
curve over any commutative ring homomorphism `algebraMap R A`. -/
theorem discriminant_jInvariant_baseChange_eq
    {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (A : Type v) [CommRing A] [Algebra R A] :
    (W⁄A).Δ = algebraMap R A W.Δ ∧ (W⁄A).j = algebraMap R A W.j :=
  ⟨WeierstrassCurve.map_Δ W (algebraMap R A), WeierstrassCurve.map_j W (algebraMap R A)⟩

/-- Base-change compatibility of the six classical Weierstrass invariants
`b₂, b₄, b₆, b₈, c₄, c₆`. -/
theorem invariants_baseChange_eq
    {R : Type u} [CommRing R] (W : WeierstrassCurve R)
    (A : Type v) [CommRing A] [Algebra R A] :
    (W⁄A).b₂ = algebraMap R A W.b₂ ∧
      (W⁄A).b₄ = algebraMap R A W.b₄ ∧
      (W⁄A).b₆ = algebraMap R A W.b₆ ∧
      (W⁄A).b₈ = algebraMap R A W.b₈ ∧
      (W⁄A).c₄ = algebraMap R A W.c₄ ∧
      (W⁄A).c₆ = algebraMap R A W.c₆ :=
  ⟨WeierstrassCurve.map_b₂ W (algebraMap R A), WeierstrassCurve.map_b₄ W (algebraMap R A),
    WeierstrassCurve.map_b₆ W (algebraMap R A), WeierstrassCurve.map_b₈ W (algebraMap R A),
    WeierstrassCurve.map_c₄ W (algebraMap R A), WeierstrassCurve.map_c₆ W (algebraMap R A)⟩

/-- Base-change compatibility of the unit discriminant `Δ'` and its inverse. -/
theorem Δ'_baseChange_eq
    {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (A : Type v) [CommRing A] [Algebra R A] :
    (W⁄A).Δ' = Units.map (algebraMap R A) W.Δ' ∧
      ((W⁄A).Δ' : A) = algebraMap R A (W.Δ' : R) :=
  ⟨WeierstrassCurve.map_Δ' W (algebraMap R A), WeierstrassCurve.coe_map_Δ' W (algebraMap R A)⟩

/-- Compatibility of `WeierstrassCurve.VariableChange` with base change, and invariance of `j`
under variable change followed by base change. -/
theorem variableChange_baseChange_eq
    {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (C : WeierstrassCurve.VariableChange R)
    (A : Type v) [CommRing A] [Algebra R A] :
    C.baseChange A • (W⁄A) = (C • W)⁄A ∧ ((C • W)⁄A).j = algebraMap R A W.j := by
  refine ⟨WeierstrassCurve.map_variableChange W C (algebraMap R A), ?_⟩
  rw [(discriminant_jInvariant_baseChange_eq (C • W) A).2, WeierstrassCurve.variableChange_j]

/-- Scalar-tower transitivity of Weierstrass curve base change: `(W⁄A)⁄B = W⁄B`. -/
theorem baseChange_tower_eq
    {R : Type u} [CommRing R] (W : WeierstrassCurve R)
    (A : Type v) [CommRing A] [Algebra R A]
    (B : Type w) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    (W⁄A)⁄B = W⁄B := by
  change (W.map (algebraMap R A)).map (algebraMap A B) = W.map (algebraMap R B)
  rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq R A B]

/-- Base-change compatibility of the affine equation and nonsingularity over a field extension. -/
theorem equation_and_nonsingular_baseChange_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (x y : K) :
    ((W⁄L).toAffine.Equation (algebraMap K L x) (algebraMap K L y) ↔ W.toAffine.Equation x y) ∧
      ((W⁄L).toAffine.Nonsingular (algebraMap K L x) (algebraMap K L y) ↔
        W.toAffine.Nonsingular x y) :=
  ⟨W.toAffine.map_equation (algebraMap K L).injective x y,
    W.toAffine.map_nonsingular (algebraMap K L).injective x y⟩

/-- Injectivity of the base-change point homomorphism `W.toAffine.pointMap L : W(K) →+ W(L)`
along any field extension `L / K`. -/
theorem pointMap_baseChange_injective
    {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K) :
    Function.Injective (W.toAffine.pointMap L) := by
  classical
  intro P Q hPQ
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero,
      WeierstrassCurve.Affine.pointMap_some] at hPQ
    exact absurd hPQ.symm (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero,
      WeierstrassCurve.Affine.pointMap_some] at hPQ
    exact absurd hPQ (WeierstrassCurve.Affine.Point.some_ne_zero _)
  · simp only [WeierstrassCurve.Affine.pointMap_some] at hPQ
    injection hPQ with hx hy
    have hx' : x₁ = x₂ := (algebraMap K L).injective hx
    have hy' : y₁ = y₂ := (algebraMap K L).injective hy
    subst hx'; subst hy'; rfl

/-- Compatibility of `pointMap` with `xCoord` and `yCoord` over a field extension `L / K`. -/
theorem pointMap_baseChange_coords
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    (W.toAffine.pointMap L P).xCoord = algebraMap K L P.xCoord ∧
      (W.toAffine.pointMap L P).yCoord = algebraMap K L P.yCoord := by
  classical
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← WeierstrassCurve.Affine.Point.zero_def, map_zero,
      WeierstrassCurve.Affine.Point.xCoord_zero, WeierstrassCurve.Affine.Point.yCoord_zero,
      and_self]
  · simp only [WeierstrassCurve.Affine.pointMap_some,
      WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some,
      and_self]

end DiscriminantAndPointMapBaseChange

/-! ### Section 3: Canonical Height Parallelogram Law, Néron–Tate Pairing, and Adjointness -/

section CanonicalHeightAndPairing

variable {K : Type*} [Field K] [DecidableEq K] [NumberField K]

/-- **Polarization and positive semidefiniteness of the Néron–Tate height pairing.**
For any elliptic curve `W` over a number field `K` and points `P, Q ∈ W(K)`,
`⟨P, Q⟩ = (ĥ(P + Q) - ĥ(P - Q)) / 4` and `0 ≤ ⟨P, P⟩`. -/
theorem canonicalHeight_parallelogram_pairing
    (W : WeierstrassCurve K) [W.IsElliptic] (P Q : W.toAffine.Point) :
    WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q =
        ((P + Q).canonicalHeight - (P - Q).canonicalHeight) / 4 ∧
      0 ≤ WeierstrassCurve.Affine.neronTatePairing W.toAffine P P := by
  constructor
  · have hpar := WeierstrassCurve.Affine.Point.canonicalHeight_parallelogram_law P Q
    rw [WeierstrassCurve.Affine.neronTatePairing_apply]
    linarith
  · rw [WeierstrassCurve.Affine.neronTatePairing_self]
    exact WeierstrassCurve.Affine.Point.canonicalHeight_nonneg P

/-- Quadratic expansion of the canonical height on a two-point `ℤ`-linear combination
`a • P + b • Q`. -/
theorem canonicalHeight_zsmul_add_zsmul
    (W : WeierstrassCurve K) [W.IsElliptic] (a b : ℤ) (P Q : W.toAffine.Point) :
    (a • P + b • Q).canonicalHeight =
      (a : ℝ) ^ 2 * P.canonicalHeight +
        2 * (a : ℝ) * (b : ℝ) * WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q +
        (b : ℝ) ^ 2 * Q.canonicalHeight := by
  rw [← WeierstrassCurve.Affine.neronTatePairing_self (W := W.toAffine) (a • P + b • Q)]
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    WeierstrassCurve.Affine.neronTatePairing_self,
    WeierstrassCurve.Affine.neronTatePairing_comm (W := W.toAffine) Q P]
  ring

/-- **Cauchy–Schwarz inequality for the Néron–Tate height pairing.** -/
theorem neronTatePairing_sq_le
    (W : WeierstrassCurve K) [W.IsElliptic] (P Q : W.toAffine.Point) :
    (WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q) ^ 2 ≤
      P.canonicalHeight * Q.canonicalHeight := by
  set hP : ℝ := P.canonicalHeight
  set hQ : ℝ := Q.canonicalHeight
  set B : ℝ := WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q
  have hquad_rat : ∀ q : ℚ, 0 ≤ (q : ℝ) ^ 2 * hP + 2 * (q : ℝ) * B + hQ := by
    intro q
    have hden_pos : (0 : ℝ) < (q.den : ℝ) ^ 2 := by positivity
    have hnonneg : 0 ≤ (q.num • P + (q.den : ℤ) • Q).canonicalHeight :=
      WeierstrassCurve.Affine.Point.canonicalHeight_nonneg _
    rw [canonicalHeight_zsmul_add_zsmul] at hnonneg
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hden0 : (q.den : ℝ) ≠ 0 := by positivity
    have hid : (q : ℝ) ^ 2 * hP + 2 * (q : ℝ) * B + hQ =
        ((q.num : ℝ) ^ 2 * hP + 2 * (q.num : ℝ) * (q.den : ℝ) * B + (q.den : ℝ) ^ 2 * hQ) /
          (q.den : ℝ) ^ 2 := by
      rw [hq]
      field_simp [hden0]
    rw [hid]
    exact div_nonneg (by simpa [hP, hQ, B] using hnonneg) hden_pos.le
  have hquad_real : ∀ t : ℝ, 0 ≤ t ^ 2 * hP + 2 * t * B + hQ := by
    have hclosed : IsClosed {t : ℝ | 0 ≤ t ^ 2 * hP + 2 * t * B + hQ} :=
      isClosed_le continuous_const (by fun_prop)
    intro t
    have hmem : t ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_eq]
      trivial
    exact hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hquad_rat q) hmem
  have hP0 : 0 ≤ hP := WeierstrassCurve.Affine.Point.canonicalHeight_nonneg P
  rcases hP0.eq_or_lt with hPeq | hPlt
  · have hB0 : B = 0 := by
      by_contra hne
      have hneg := hquad_real (-(hQ + 1) / (2 * B))
      rw [← hPeq, mul_zero, zero_add] at hneg
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : 2 * (-(hQ + 1) / (2 * B)) * B + hQ = -1 := by
        field_simp [h2B]
        ring
      linarith
    rw [hB0, ← hPeq]
    norm_num
  · have hmin := hquad_real (-B / hP)
    have hcalc : (-B / hP) ^ 2 * hP + 2 * (-B / hP) * B + hQ =
        (hP * hQ - B ^ 2) / hP := by
      field_simp [hPlt.ne']
      ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ hP * hQ - B ^ 2 := (div_nonneg_iff.mp hmin).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hPlt))
    linarith

/-- **Triangle inequality for the canonical-height seminorm `P ↦ √(P.canonicalHeight)`.** -/
theorem sqrt_canonicalHeight_add_le
    (W : WeierstrassCurve K) [W.IsElliptic] (P Q : W.toAffine.Point) :
    Real.sqrt (P + Q).canonicalHeight ≤
      Real.sqrt P.canonicalHeight + Real.sqrt Q.canonicalHeight := by
  have hP := WeierstrassCurve.Affine.Point.canonicalHeight_nonneg P
  have hQ := WeierstrassCurve.Affine.Point.canonicalHeight_nonneg Q
  have hCS := neronTatePairing_sq_le W P Q
  have hB_le : WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q ≤
      Real.sqrt P.canonicalHeight * Real.sqrt Q.canonicalHeight := by
    have hsq : (Real.sqrt P.canonicalHeight * Real.sqrt Q.canonicalHeight) ^ 2 =
        P.canonicalHeight * Q.canonicalHeight := by
      rw [mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
    have hprod_nonneg : 0 ≤ Real.sqrt P.canonicalHeight * Real.sqrt Q.canonicalHeight :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q -
      Real.sqrt P.canonicalHeight * Real.sqrt Q.canonicalHeight)]
  have hexp : (P + Q).canonicalHeight =
      P.canonicalHeight + 2 * WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q +
        Q.canonicalHeight := by
    have h := canonicalHeight_zsmul_add_zsmul W 1 1 P Q
    simpa only [one_zsmul, Int.cast_one, one_pow, one_mul, mul_one] using h
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  rw [hexp]
  have hrhs : (Real.sqrt P.canonicalHeight + Real.sqrt Q.canonicalHeight) ^ 2 =
      P.canonicalHeight + 2 * (Real.sqrt P.canonicalHeight * Real.sqrt Q.canonicalHeight) +
        Q.canonicalHeight := by
    nlinarith [Real.sq_sqrt hP, Real.sq_sqrt hQ]
  linarith

/-- Gram-matrix identity: the canonical height of a finite `ℤ`-linear combination equals the
associated Néron–Tate Gram quadratic form. -/
theorem canonicalHeight_sum_zsmul_eq_gram
    {ι : Type*} (W : WeierstrassCurve K) [W.IsElliptic]
    (s : Finset ι) (c : ι → ℤ) (P : ι → W.toAffine.Point) :
    (∑ i ∈ s, c i • P i).canonicalHeight =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i : ℝ) * (c j : ℝ) * WeierstrassCurve.Affine.neronTatePairing W.toAffine (P i) (P j)
          := by
  calc
    (∑ i ∈ s, c i • P i).canonicalHeight
      = WeierstrassCurve.Affine.neronTatePairing W.toAffine
          (∑ i ∈ s, c i • P i) (∑ j ∈ s, c j • P j) :=
        (WeierstrassCurve.Affine.neronTatePairing_self _).symm
    _ = ∑ j ∈ s, WeierstrassCurve.Affine.neronTatePairing W.toAffine
          (∑ i ∈ s, c i • P i) (c j • P j) := map_sum _ _ _
    _ = ∑ j ∈ s, ∑ i ∈ s, WeierstrassCurve.Affine.neronTatePairing W.toAffine
          (c i • P i) (c j • P j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum, LinearMap.sum_apply]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          (c i : ℝ) * (c j : ℝ) *
            WeierstrassCurve.Affine.neronTatePairing W.toAffine (P i) (P j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
        ring

/-- Positive semidefiniteness of the Néron–Tate Gram form on finite `ℤ`-linear combinations. -/
theorem neronTatePairing_gram_nonneg
    {ι : Type*} (W : WeierstrassCurve K) [W.IsElliptic]
    (s : Finset ι) (c : ι → ℤ) (P : ι → W.toAffine.Point) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (c i : ℝ) * (c j : ℝ) * WeierstrassCurve.Affine.neronTatePairing W.toAffine (P i) (P j) := by
  rw [← canonicalHeight_sum_zsmul_eq_gram]
  exact WeierstrassCurve.Affine.Point.canonicalHeight_nonneg _

/-- **Torsion-radical characterization of the Néron–Tate pairing** via Northcott's theorem:
`⟨P, P⟩ = 0` if and only if `P` is a torsion point. -/
theorem neronTatePairing_self_eq_zero_iff_isOfFinAddOrder
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    WeierstrassCurve.Affine.neronTatePairing W.toAffine P P = 0 ↔ IsOfFinAddOrder P := by
  rw [WeierstrassCurve.Affine.neronTatePairing_self]
  exact WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder P

/-- **Dual-isogeny adjointness of the Néron–Tate height pairing:**
for every morphism `φ : Hom W₁.toAffine W₂.toAffine` between elliptic curves over a number field
`K`, `⟨φ(P), Q⟩_{W₂} = ⟨P, φ̂(Q)⟩_{W₁}`. -/
theorem neronTatePairing_pointMap_eq_dual
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) (Q : W₂.toAffine.Point) :
    WeierstrassCurve.Affine.neronTatePairing W₂.toAffine (φ.pointMap P) Q =
      WeierstrassCurve.Affine.neronTatePairing W₁.toAffine P (φ.dual.pointMap Q) := by
  rcases TauCeti.Isogeny.Hom.eq_zero_or_exists_ofIsogeny φ with rfl | ⟨ψ, rfl⟩
  · simp only [TauCeti.Isogeny.Hom.zero_pointMap, TauCeti.Isogeny.Hom.dual_zero,
      map_zero, LinearMap.zero_apply]
  · have hdeg_ne : ((TauCeti.Isogeny.Hom.ofIsogeny ψ).degree : ℝ) ≠ 0 := by
      rw [TauCeti.Isogeny.Hom.degree_ofIsogeny]
      exact_mod_cast ψ.degree_ne_zero
    apply mul_left_cancel₀ hdeg_ne
    calc
      ((TauCeti.Isogeny.Hom.ofIsogeny ψ).degree : ℝ) *
          WeierstrassCurve.Affine.neronTatePairing W₂.toAffine
            ((TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap P) Q
        = WeierstrassCurve.Affine.neronTatePairing W₂.toAffine
            ((TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap P)
            ((TauCeti.Isogeny.Hom.ofIsogeny ψ).degree • Q) := by
          rw [map_nsmul, nsmul_eq_mul]
      _ = WeierstrassCurve.Affine.neronTatePairing W₂.toAffine
            ((TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap P)
            ((TauCeti.Isogeny.Hom.ofIsogeny ψ).pointMap
              ((TauCeti.Isogeny.Hom.ofIsogeny ψ).dual.pointMap Q)) := by
          rw [TauCeti.Isogeny.Hom.pointMap_dual_pointMap]
      _ = ((TauCeti.Isogeny.Hom.ofIsogeny ψ).degree : ℝ) *
            WeierstrassCurve.Affine.neronTatePairing W₁.toAffine P
              ((TauCeti.Isogeny.Hom.ofIsogeny ψ).dual.pointMap Q) := by
          exact TauCeti.Isogeny.Hom.neronTatePairing_pointMap _ P _

end CanonicalHeightAndPairing

/-! ### Section 4: CM Endomorphism Degree, Height Scaling, and Local-Field Filtration Bridge -/

section CMEndomorphismAndFiltration

/-- **Degree determination for quadratic CM endomorphisms over any field `F`.**
If `φ : End(W)` satisfies `φ² - b • φ + c • 1 = 0` with `b, c ∈ ℤ` and `b² - 4 c ≤ 0`, then
`(φ.degree : ℤ) = c` and `0 ≤ c`. -/
theorem cmEndomorphism_degree_eq
    {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    (φ.degree : ℤ) = c ∧ 0 ≤ c := by
  have hdeg : (φ.degree : ℤ) = c := by
    rcases eq_or_lt_of_le hdisc with heq | hlt
    · have hsq_eq : ((2 : ℤ) • φ - b • 1) * ((2 : ℤ) • φ - b • 1) = 0 := by
        have h1 : ((2 : ℤ) • φ - b • 1) * ((2 : ℤ) • φ - b • 1) =
            (4 : ℤ) • (φ ^ 2 - b • φ + c • 1) := by
          have hb2 : b * b = 4 * c := by nlinarith
          have h4b : (4 : ℤ) * b = 2 * b + 2 * b := by ring
          calc
            ((2 : ℤ) • φ - b • 1) * ((2 : ℤ) • φ - b • 1)
              = ((2 : ℤ) • φ) * ((2 : ℤ) • φ) - ((2 : ℤ) • φ) * (b • 1) -
                  (b • 1) * ((2 : ℤ) • φ) + (b • 1) * (b • 1) := by
                rw [sub_mul, mul_sub, mul_sub]; abel
            _ = (4 : ℤ) • (φ * φ) - (2 * b) • φ - (b * 2) • φ + (b * b) • 1 := by
                have h22 : (2 : ℤ) * 2 = 4 := by norm_num
                simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul, h22]
                rw [mul_comm b 2]
            _ = (4 : ℤ) • (φ ^ 2 - b • φ + c • 1) := by
                rw [sq, smul_add, smul_sub, smul_smul, smul_smul, hb2, mul_comm b 2, h4b, add_smul]
                abel
        rw [h1, hφ, smul_zero]
      have h2φ : (2 : ℤ) • φ = b • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) :=
        sub_eq_zero.mp (mul_self_eq_zero.mp hsq_eq)
      have hform := congrArg (TauCeti.Isogeny.Hom.degreeForm W.toAffine W.toAffine) h2φ
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul,
        TauCeti.Isogeny.Hom.degreeForm_apply, TauCeti.Isogeny.Hom.degreeForm_apply] at hform
      have hdeg1 : ((1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine).degree : ℤ) = 1 := by
        rw [TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.degree_id, Nat.cast_one]
      rw [hdeg1, smul_eq_mul, smul_eq_mul, mul_one] at hform
      linarith
    · set t : ℤ :=
        QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦ (h.degree : ℤ))
          φ 1
      set d : ℤ := (φ.degree : ℤ)
      have hchar : φ ^ 2 = t • φ - d • 1 := by
        rw [sq]
        exact TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree φ
      have hlin : (t - b) • φ = (d - c) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
        have hsub : (φ ^ 2 - b • φ + c • 1) - (φ ^ 2 - t • φ + d • 1) = 0 := by
          rw [hφ, hchar]
          abel
        have hrew : (φ ^ 2 - b • φ + c • 1) - (φ ^ 2 - t • φ + d • 1) =
            (t - b) • φ - (d - c) • 1 := by
          rw [sub_smul, sub_smul]
          abel
        rw [hrew] at hsub
        exact sub_eq_zero.mp hsub
      have hquad : ((d - c) ^ 2 - b * (t - b) * (d - c) + c * (t - b) ^ 2) •
          (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
        have hscale : ((t - b) ^ 2) • (φ ^ 2 - b • φ + c • 1) = 0 := by
          rw [hφ, smul_zero]
        have hexp : ((t - b) ^ 2) • (φ ^ 2 - b • φ + c • 1) =
            ((t - b) • φ) * ((t - b) • φ) - (b * (t - b)) • ((t - b) • φ) +
              (c * (t - b) ^ 2) • 1 := by
          rw [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
            smul_smul, smul_smul, sq, sq]
          have h1 : (t - b) * (t - b) * b = b * (t - b) * (t - b) := by ring
          have h2 : (t - b) * (t - b) * c = c * ((t - b) * (t - b)) := by ring
          rw [h1, h2]
        rw [hexp, hlin, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_smul] at hscale
        rw [add_smul, sub_smul, sq]
        simpa only [mul_assoc] using hscale
      have hscalar : (d - c) ^ 2 - b * (t - b) * (d - c) + c * (t - b) ^ 2 = 0 := by
        have hcast :
            (((d - c) ^ 2 - b * (t - b) * (d - c) + c * (t - b) ^ 2 : ℤ) :
              TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
          simpa only [zsmul_one] using hquad
        exact Int.cast_eq_zero.mp hcast
      have ht_eq : t = b := by
        nlinarith [sq_nonneg (2 * (d - c) - b * (t - b)), sq_nonneg (t - b)]
      rw [ht_eq, sub_self, zero_smul] at hlin
      have hdc : d - c = 0 := by
        have hcast : ((d - c : ℤ) : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
          simpa only [zsmul_one] using hlin.symm
        exact Int.cast_eq_zero.mp hcast
      linarith
  exact ⟨hdeg, hdeg ▸ Nat.cast_nonneg _⟩

/-- **Trace determination for quadratic CM endomorphisms over any field `F`.** -/
theorem cmEndomorphism_trace_eq
    {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦ (h.degree : ℤ))
      φ 1 = b := by
  have ⟨hdeg, _⟩ := cmEndomorphism_degree_eq W φ hdisc hφ
  set t : ℤ :=
    QuadraticMap.polar (fun h : TauCeti.Isogeny.Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) φ 1
  have hchar : φ ^ 2 = t • φ - (φ.degree : ℤ) • 1 := by
    rw [sq]
    exact TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree φ
  rw [hdeg] at hchar
  have htb : (t - b) • φ = 0 := by
    rw [sub_smul]
    have h1 : φ ^ 2 - b • φ + c • 1 = 0 := hφ
    rw [hchar] at h1
    have h2 : t • φ - c • 1 - b • φ + c • 1 = t • φ - b • φ := by abel
    rwa [h2] at h1
  rcases eq_or_ne φ 0 with rfl | hφ0
  · have hc0 : c = 0 := by
      simpa only [TauCeti.Isogeny.Hom.degree_zero, Nat.cast_zero] using hdeg.symm
    have hb0 : b = 0 := by nlinarith
    rw [hb0]
    simp only [t, QuadraticMap.polar, zero_add, sub_self, TauCeti.Isogeny.Hom.degree_zero,
      Nat.cast_zero, sub_zero]
  · have hcast : ((t - b : ℤ) : TauCeti.Isogeny.Hom W.toAffine W.toAffine) * φ = 0 := by
      simpa only [zsmul_eq_mul] using htb
    have htb0 : ((t - b : ℤ) : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 :=
      (mul_eq_zero.mp hcast).resolve_right hφ0
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp htb0)

section NumberFieldCMHeightScaling

variable {K : Type*} [Field K] [DecidableEq K] [NumberField K]

/-- **Canonical-height scaling under a CM endomorphism:** if `φ² - b • φ + c • 1 = 0` with
`b² - 4 c ≤ 0`, then `ĥ(φ(P)) = c · ĥ(P)` for every `P ∈ W(K)`. -/
theorem cmEndomorphism_height_scaling
    (W : WeierstrassCurve K) [W.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0)
    (P : W.toAffine.Point) :
    (φ.pointMap P).canonicalHeight = (c : ℝ) * P.canonicalHeight := by
  have ⟨hdeg, _⟩ := cmEndomorphism_degree_eq W φ hdisc hφ
  rw [TauCeti.Isogeny.Hom.canonicalHeight_pointMap]
  have hcast : (φ.degree : ℝ) = (c : ℝ) := by exact_mod_cast hdeg
  rw [hcast]

/-- Néron–Tate pairing scaling under a CM endomorphism. -/
theorem cmEndomorphism_pairing_scaling
    (W : WeierstrassCurve K) [W.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0)
    (P Q : W.toAffine.Point) :
    WeierstrassCurve.Affine.neronTatePairing W.toAffine (φ.pointMap P) (φ.pointMap Q) =
      (c : ℝ) * WeierstrassCurve.Affine.neronTatePairing W.toAffine P Q := by
  have ⟨hdeg, _⟩ := cmEndomorphism_degree_eq W φ hdisc hφ
  rw [TauCeti.Isogeny.Hom.neronTatePairing_pointMap]
  have hcast : (φ.degree : ℝ) = (c : ℝ) := by exact_mod_cast hdeg
  rw [hcast]

/-- Canonical-height scaling under iterates `φ ^ n` of a CM endomorphism. -/
theorem cmEndomorphism_pow_height_scaling
    (W : WeierstrassCurve K) [W.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine) {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0)
    (n : ℕ) (P : W.toAffine.Point) :
    ((φ ^ n).pointMap P).canonicalHeight = (c : ℝ) ^ n * P.canonicalHeight := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_pointMap, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.comp_pointMap,
      ih (φ.pointMap P), cmEndomorphism_height_scaling W φ hdisc hφ, pow_succ]
    ring

/-- Multiplicative canonical-height scaling under composition of isogenies. -/
theorem comp_isogeny_height_scaling
    (W₁ W₂ W₃ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] [W₃.IsElliptic]
    (ψ : TauCeti.Isogeny.Hom W₂.toAffine W₃.toAffine)
    (φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine)
    (P : W₁.toAffine.Point) :
    ((ψ.comp φ).pointMap P).canonicalHeight =
      (ψ.degree : ℝ) * (φ.degree : ℝ) * P.canonicalHeight := by
  rw [TauCeti.Isogeny.Hom.comp_pointMap, TauCeti.Isogeny.Hom.canonicalHeight_pointMap,
    TauCeti.Isogeny.Hom.canonicalHeight_pointMap, mul_assoc]

/-- Multiplicative canonical-height scaling under products in `End(W)`. -/
theorem mul_endomorphism_height_scaling
    (W : WeierstrassCurve K) [W.IsElliptic]
    (φ ψ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (P : W.toAffine.Point) :
    ((φ * ψ).pointMap P).canonicalHeight =
      (φ.degree : ℝ) * (ψ.degree : ℝ) * P.canonicalHeight := by
  rw [TauCeti.Isogeny.Hom.mul_def]
  exact comp_isogeny_height_scaling W W W φ ψ P

end NumberFieldCMHeightScaling

section LocalFieldCMFiltrationBridge

open IsLocalRing ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- Right topological-group uniform space on the valuation ring `𝒪[K]`. -/
noncomputable local instance instUniformSpaceValuationRingInterop : UniformSpace 𝒪[K] :=
  IsTopologicalAddGroup.rightUniformSpace 𝒪[K]

local instance instIsUniformAddGroupValuationRingInterop : IsUniformAddGroup 𝒪[K] :=
  isUniformAddGroup_of_addCommGroup

noncomputable local instance instIsLinearTopologyValuationRingInterop :
    IsLinearTopology 𝒪[K] 𝒪[K] :=
  (TauCeti.isAdic_maximalIdeal K).isLinearTopology

local instance instFactIsAdicMaximalIdealInterop : Fact (IsAdic 𝓂[K]) :=
  ⟨TauCeti.isAdic_maximalIdeal K⟩

/-- Any endomorphism with an integral formal power series preserves every filtration subgroup
`W.localFieldFiltration n` for `n ≥ 1`. -/
theorem hasIntegralFormalSeries_maps_localFieldFiltration
    [DecidableEq K] (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (φ : TauCeti.Isogeny.Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : W.HasIntegralFormalSeries φ) {n : ℕ} (hn : n ≠ 0)
    {P : (W.baseChange K).toAffine.Point} (hP : P ∈ W.localFieldFiltration (K := K) n) :
    φ.pointMap P ∈ W.localFieldFiltration (K := K) n := by
  rw [W.mem_localFieldFiltration_pos_iff hn] at hP ⊢
  obtain ⟨t, ht_pow, rfl⟩ := hP
  have ht : t ∈ 𝓂[K] := Ideal.pow_le_self hn ht_pow
  have hEt : PowerSeries.HasEval t :=
    (TauCeti.isAdic_maximalIdeal K).isTopologicallyNilpotent_of_mem ht
  obtain ⟨u, hu⟩ := PowerSeries.exists_aeval_eq_mul_of_constantCoeff_eq_zero hEt
    (W.constantCoeff_integralFormalSeries hφ)
  have hs_eq : PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (W.integralFormalSeries hφ) = t * u := by
    simpa only [PowerSeries.coe_aeval, Algebra.algebraMap_self] using hu
  refine ⟨PowerSeries.eval₂ (RingHom.id 𝒪[K]) t (W.integralFormalSeries hφ), ?_, ?_⟩
  · rw [hs_eq]
    exact Ideal.mul_mem_right u (𝓂[K] ^ n) ht_pow
  · exact (W.pointMap_formalPointLocalField_eq φ hφ ht).symm

/-- Any endomorphism with an integral formal power series is non-decreasing for `filtrationVal`
on all of `W(K)`. -/
theorem hasIntegralFormalSeries_filtrationVal_le
    [DecidableEq K] (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (φ : TauCeti.Isogeny.Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    (hφ : W.HasIntegralFormalSeries φ) (P : (W.baseChange K).toAffine.Point) :
    W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P) := by
  by_cases hP1 : P ∈ W.localFieldFiltration (K := K) 1
  · rcases eq_or_ne (W.filtrationVal P) ⊤ with htop | hntop
    · have hP0 : P = 0 := W.filtrationVal_eq_top_iff.mp htop
      rw [hP0, TauCeti.Isogeny.Hom.pointMap_zero]
    · lift W.filtrationVal P to ℕ using hntop with n hn
      have hn0 : n ≠ 0 := by
        intro h0
        have h1 : (1 : ℕ∞) ≤ (n : ℕ∞) := hn ▸ W.one_le_filtrationVal_iff.mpr hP1
        rw [h0] at h1
        norm_cast at h1
      have hPn : P ∈ W.localFieldFiltration (K := K) n :=
        (W.le_filtrationVal_iff_mem_localFieldFiltration hn0).mp hn.le
      exact (W.le_filtrationVal_iff_mem_localFieldFiltration hn0).mpr
        (hasIntegralFormalSeries_maps_localFieldFiltration W φ hφ hn0 hPn)
  · rw [W.filtrationVal_of_notMem hP1]
    exact OrderBot.bot_le _

/-- **CM endomorphisms preserve the local-field formal-group filtration:** over a char-0
nonarchimedean local field `K`, any CM endomorphism `φ` with `φ² - b • φ + c • 1 = 0`
(`b² - 4 c ≤ 0`) has an integral formal series over `𝒪[K]`, preserves `W.localFieldFiltration n`
for all `n ≥ 1`, and satisfies `W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P)` on `E_1(K)`. -/
theorem cmEndomorphism_hasIntegralFormalSeries_and_filtration
    [DecidableEq K] (W : WeierstrassCurve 𝒪[K]) [(W.baseChange K).IsElliptic]
    (φ : TauCeti.Isogeny.Hom (W.baseChange K).toAffine (W.baseChange K).toAffine)
    {b c : ℤ} (hdisc : b ^ 2 - 4 * c ≤ 0) (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    W.HasIntegralFormalSeries φ ∧
      (∀ n : ℕ, 1 ≤ n → ∀ P ∈ W.localFieldFiltration (K := K) n,
        φ.pointMap P ∈ W.localFieldFiltration (K := K) n) ∧
      (∀ P ∈ W.localFieldFiltration (K := K) 1,
        W.filtrationVal P ≤ W.filtrationVal (φ.pointMap P)) := by
  have hint : W.HasIntegralFormalSeries φ :=
    W.hasIntegralFormalSeries_of_quadratic_le_zero hdisc φ hφ
  exact ⟨hint,
    fun n hn P hP ↦ hasIntegralFormalSeries_maps_localFieldFiltration W φ hint (by omega) hP,
    fun P _ ↦ hasIntegralFormalSeries_filtrationVal_le W φ hint P⟩

end LocalFieldCMFiltrationBridge

end CMEndomorphismAndFiltration

/-! ### Section 5: Bounded-Height Northcott Finiteness, Sandwiches, and Monotonicity -/

section BoundedHeightNorthcott

variable {K : Type*} [Field K] [DecidableEq K] [NumberField K]

/-- **Northcott finiteness and monotonicity of canonical-height sublevel counts:**
for `T₁ ≤ T₂`, both `{P | ĥ(P) ≤ T₁}` and `{P | ĥ(P) ≤ T₂}` are finite and
`#{P | ĥ(P) ≤ T₁} ≤ #{P | ĥ(P) ≤ T₂}`. -/
theorem boundedHeight_northcott_count_mono
    (W : WeierstrassCurve K) [W.IsElliptic] {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    {P : W.toAffine.Point | P.canonicalHeight ≤ T₁}.Finite ∧
      {P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.Finite ∧
      {P : W.toAffine.Point | P.canonicalHeight ≤ T₁}.ncard ≤
        {P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.ncard := by
  have hfin₁ : {P : W.toAffine.Point | P.canonicalHeight ≤ T₁}.Finite :=
    Northcott.finite_le (h := WeierstrassCurve.Affine.Point.canonicalHeight (W := W.toAffine)) T₁
  have hfin₂ : {P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.Finite :=
    Northcott.finite_le (h := WeierstrassCurve.Affine.Point.canonicalHeight (W := W.toAffine)) T₂
  have hsub : {P : W.toAffine.Point | P.canonicalHeight ≤ T₁} ⊆
      {P : W.toAffine.Point | P.canonicalHeight ≤ T₂} := fun _ hP ↦ le_trans hP hT
  exact ⟨hfin₁, hfin₂, Set.ncard_le_ncard hsub hfin₂⟩

/-- **Naïve-versus-canonical height sublevel counting sandwich** for any explicit height-difference
bound `|ĥ(P) - h(P)| ≤ D`. -/
theorem naiveHeight_canonicalHeight_ncard_sandwich
    (W : WeierstrassCurve K) [W.IsElliptic] {D : ℝ} (T : ℝ)
    (hD : ∀ P : W.toAffine.Point, |P.canonicalHeight - P.naiveHeight| ≤ D) :
    {P : W.toAffine.Point | P.canonicalHeight ≤ T - D}.ncard ≤
        {P : W.toAffine.Point | P.naiveHeight ≤ T}.ncard ∧
      {P : W.toAffine.Point | P.naiveHeight ≤ T}.ncard ≤
        {P : W.toAffine.Point | P.canonicalHeight ≤ T + D}.ncard := by
  have hsub₁ : {P : W.toAffine.Point | P.canonicalHeight ≤ T - D} ⊆
      {P : W.toAffine.Point | P.naiveHeight ≤ T} := by
    intro P hP
    have h := (abs_le.mp (hD P)).1
    change P.canonicalHeight ≤ T - D at hP
    change P.naiveHeight ≤ T
    linarith
  have hsub₂ : {P : W.toAffine.Point | P.naiveHeight ≤ T} ⊆
      {P : W.toAffine.Point | P.canonicalHeight ≤ T + D} := by
    intro P hP
    have h := (abs_le.mp (hD P)).2
    change P.naiveHeight ≤ T at hP
    change P.canonicalHeight ≤ T + D
    linarith
  have hfin_hi : {P : W.toAffine.Point | P.canonicalHeight ≤ T + D}.Finite :=
    Northcott.finite_le (h := WeierstrassCurve.Affine.Point.canonicalHeight (W := W.toAffine))
      (T + D)
  have hfin_naive : {P : W.toAffine.Point | P.naiveHeight ≤ T}.Finite := hfin_hi.subset hsub₂
  exact ⟨Set.ncard_le_ncard hsub₁ hfin_naive, Set.ncard_le_ncard hsub₂ hfin_hi⟩

/-- Existential naïve-versus-canonical height sublevel counting sandwich for any elliptic curve
over a number field `K`. -/
theorem exists_naiveHeight_canonicalHeight_ncard_sandwich
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ,
      {P : W.toAffine.Point | P.canonicalHeight ≤ T - D}.ncard ≤
          {P : W.toAffine.Point | P.naiveHeight ≤ T}.ncard ∧
        {P : W.toAffine.Point | P.naiveHeight ≤ T}.ncard ≤
          {P : W.toAffine.Point | P.canonicalHeight ≤ T + D}.ncard := by
  obtain ⟨D, hD⟩ := WeierstrassCurve.Affine.Point.abs_canonicalHeight_sub_naiveHeight_le
    (W := W.toAffine)
  exact ⟨D, le_trans (abs_nonneg _) (hD 0),
    fun T ↦ naiveHeight_canonicalHeight_ncard_sandwich W T hD⟩

/-- **Isogeny-image containment on canonical-height sublevel sets:** any morphism
`φ : Hom W₁.toAffine W₂.toAffine` maps `{P | ĥ(P) ≤ T}` into `{Q | ĥ(Q) ≤ deg(φ) · T}`. -/
theorem isogeny_image_boundedHeight_subset
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) (T : ℝ) :
    φ.pointMap '' {P : W₁.toAffine.Point | P.canonicalHeight ≤ T} ⊆
      {Q : W₂.toAffine.Point | Q.canonicalHeight ≤ (φ.degree : ℝ) * T} := by
  rintro Q ⟨P, hP, rfl⟩
  change (φ.pointMap P).canonicalHeight ≤ (φ.degree : ℝ) * T
  rw [TauCeti.Isogeny.Hom.canonicalHeight_pointMap]
  exact mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)

/-- **Isogeny-image cardinality bounds on canonical-height sublevel sets.** -/
theorem isogeny_image_boundedHeight_ncard_le
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : TauCeti.Isogeny.Hom W₁.toAffine W₂.toAffine) (T : ℝ) :
    (φ.pointMap '' {P : W₁.toAffine.Point | P.canonicalHeight ≤ T}).ncard ≤
        {Q : W₂.toAffine.Point | Q.canonicalHeight ≤ (φ.degree : ℝ) * T}.ncard ∧
      (φ.pointMap '' {P : W₁.toAffine.Point | P.canonicalHeight ≤ T}).ncard ≤
        {P : W₁.toAffine.Point | P.canonicalHeight ≤ T}.ncard := by
  have hfin₁ : {P : W₁.toAffine.Point | P.canonicalHeight ≤ T}.Finite :=
    Northcott.finite_le (h := WeierstrassCurve.Affine.Point.canonicalHeight (W := W₁.toAffine)) T
  have hfin₂ : {Q : W₂.toAffine.Point | Q.canonicalHeight ≤ (φ.degree : ℝ) * T}.Finite :=
    Northcott.finite_le (h := WeierstrassCurve.Affine.Point.canonicalHeight (W := W₂.toAffine))
      ((φ.degree : ℝ) * T)
  exact ⟨Set.ncard_le_ncard (isogeny_image_boundedHeight_subset W₁ W₂ φ T) hfin₂,
    Set.ncard_image_le hfin₁⟩

/-- The zero canonical-height sublevel set is exactly the torsion set, and for any `0 ≤ T` its
cardinality bounds `{P | ĥ(P) ≤ T}.ncard` from below. -/
theorem torsion_eq_boundedHeight_zero_and_ncard_le
    (W : WeierstrassCurve K) [W.IsElliptic] {T : ℝ} (hT : 0 ≤ T) :
    {P : W.toAffine.Point | IsOfFinAddOrder P} =
        {P : W.toAffine.Point | P.canonicalHeight ≤ 0} ∧
      {P : W.toAffine.Point | IsOfFinAddOrder P}.ncard ≤
        {P : W.toAffine.Point | P.canonicalHeight ≤ T}.ncard := by
  have heq : {P : W.toAffine.Point | IsOfFinAddOrder P} =
      {P : W.toAffine.Point | P.canonicalHeight ≤ 0} := by
    ext P
    simp only [Set.mem_ofPred_eq]
    rw [← WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder]
    exact ⟨fun h ↦ h.le,
      fun h ↦ le_antisymm h (WeierstrassCurve.Affine.Point.canonicalHeight_nonneg P)⟩
  exact ⟨heq, heq ▸ (boundedHeight_northcott_count_mono W hT).2.2⟩

/-- **Coset-bound monotonicity** linking `boundedHeight_northcott_count_mono` with the
standard-Lean-axioms coset-packing upper bound from `CanonicalHeightCount`. -/
theorem boundedHeight_coset_bound_mono
    (W : WeierstrassCurve K) [W.IsElliptic] {δ T₁ T₂ : ℝ}
    (hδ : 0 < δ) (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂)
    (hgap : ∀ P : W.toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight) :
    ({P : W.toAffine.Point | P.canonicalHeight ≤ T₁}.ncard : ℝ) ≤
        ({P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.ncard : ℝ) ∧
      ({P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.ncard : ℝ) ≤
        (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt (T₂ / δ)) ^ Module.finrank ℤ W.toAffine.Point ∧
      (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt (T₁ / δ)) ^ Module.finrank ℤ W.toAffine.Point ≤
        (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℝ) *
          (1 + 2 * Real.sqrt (T₂ / δ)) ^ Module.finrank ℤ W.toAffine.Point := by
  have hmono : ({P : W.toAffine.Point | P.canonicalHeight ≤ T₁}.ncard : ℝ) ≤
      ({P : W.toAffine.Point | P.canonicalHeight ≤ T₂}.ncard : ℝ) := by
    exact_mod_cast (boundedHeight_northcott_count_mono W hT).2.2
  have hT₂ : 0 ≤ T₂ := le_trans hT₁ hT
  have hbound₂ := (WeierstrassCurve.finite_and_ncard_canonicalHeight_le W hδ hT₂ hgap).2
  have hsqrt : Real.sqrt (T₁ / δ) ≤ Real.sqrt (T₂ / δ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hT hδ.le)
  have hpow : (1 + 2 * Real.sqrt (T₁ / δ)) ^ Module.finrank ℤ W.toAffine.Point ≤
      (1 + 2 * Real.sqrt (T₂ / δ)) ^ Module.finrank ℤ W.toAffine.Point := by
    gcongr
  exact ⟨hmono, hbound₂, mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)⟩

end BoundedHeightNorthcott

/-! ### Section 6: Concrete Non-Vacuity Witnesses on `y² = x³ - x` -/

section ConcreteWitnesses

/-- Non-vacuity witness for coordinate-ring base change on `y² = x³ - x` from `ℤ` to `ℚ`:
`coordinateRing_baseChange_tensorEquiv` identifies `ℚ ⊗[ℤ] ℤ[W]` with `(W⁄ℚ).CoordinateRing`
and carries `1 ⊗ₜ X` and `1 ⊗ₜ Y` to the coordinate generators of `W⁄ℚ`. -/
theorem curveX3SubX_baseChange_coordinateRing_witness :
    (TauCeti.CurveX3SubX.curve ℤ)⁄ℚ = TauCeti.CurveX3SubX.curve ℚ ∧
      (TauCeti.CurveX3SubX.curve ℚ)⁄ℝ = TauCeti.CurveX3SubX.curve ℝ ∧
      coordinateRing_baseChange_tensorEquiv (TauCeti.CurveX3SubX.curve ℤ).toAffine ℚ
          ((1 : ℚ) ⊗ₜ[ℤ] AdjoinRoot.of (TauCeti.CurveX3SubX.curve ℤ).toAffine.polynomial X) =
        AdjoinRoot.of ((TauCeti.CurveX3SubX.curve ℤ).toAffine⁄ℚ).toAffine.polynomial X := by
  refine ⟨TauCeti.CurveX3SubX.map_curve (algebraMap ℤ ℚ),
    TauCeti.CurveX3SubX.map_curve (algebraMap ℚ ℝ), ?_⟩
  rw [coordinateRing_baseChange_tensorEquiv_tmul_of_X, map_one, one_mul]

/-- Non-vacuity witness for `discriminant_jInvariant_baseChange_eq` on `y² = x³ - x`:
`Δ = 64` and `j = 1728` over `ℚ`, preserved under base change `ℚ → ℝ`. -/
theorem curveX3SubX_discriminant_jInvariant_witness :
    (TauCeti.CurveX3SubX.curve ℚ).Δ = 64 ∧
      (TauCeti.CurveX3SubX.curve ℚ).j = 1728 ∧
      ((TauCeti.CurveX3SubX.curve ℚ)⁄ℝ).Δ = 64 ∧
      ((TauCeti.CurveX3SubX.curve ℚ)⁄ℝ).j = 1728 := by
  have hΔQ : (TauCeti.CurveX3SubX.curve ℚ).Δ = 64 := TauCeti.CurveX3SubX.Δ_curve ℚ
  have hc4Q : (TauCeti.CurveX3SubX.curve ℚ).c₄ = 48 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      TauCeti.CurveX3SubX.curve_a₁, TauCeti.CurveX3SubX.curve_a₂,
      TauCeti.CurveX3SubX.curve_a₃, TauCeti.CurveX3SubX.curve_a₄]
    norm_num
  have hjQ : (TauCeti.CurveX3SubX.curve ℚ).j = 1728 := by
    rw [WeierstrassCurve.j_eq, hΔQ, hc4Q]
    norm_num
  obtain ⟨hΔR, hjR⟩ := discriminant_jInvariant_baseChange_eq (TauCeti.CurveX3SubX.curve ℚ) ℝ
  rw [hΔQ] at hΔR
  rw [hjQ] at hjR
  exact ⟨hΔQ, hjQ, by simpa using hΔR, by simpa using hjR⟩

/-- Non-vacuity witness for `cmEndomorphism_degree_eq` and `cmEndomorphism_height_scaling` on
`y² = x³ - x` over `ℚ`: the multiplication-by-`2` endomorphism `φ = 2 • 1` satisfies
`φ² - 4 • φ + 4 • 1 = 0` (`4² - 4 · 4 = 0 ≤ 0`), has degree `4`, and scales canonical heights by
`4`. -/
theorem curveX3SubX_mulByTwo_cmEndomorphism_witness :
    let φ : TauCeti.Isogeny.Hom (TauCeti.CurveX3SubX.curve ℚ).toAffine
        (TauCeti.CurveX3SubX.curve ℚ).toAffine := (2 : ℤ) • 1
    φ ^ 2 - (4 : ℤ) • φ + (4 : ℤ) • 1 = 0 ∧
      (φ.degree : ℤ) = 4 ∧
      ∀ P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point,
        (φ.pointMap P).canonicalHeight = 4 * P.canonicalHeight := by
  intro φ
  have hφ : φ ^ 2 - (4 : ℤ) • φ + (4 : ℤ) • 1 = 0 := by
    change ((2 : ℤ) • (1 : TauCeti.Isogeny.Hom _ _)) ^ 2 -
        (4 : ℤ) • ((2 : ℤ) • 1) + (4 : ℤ) • 1 = 0
    rw [sq, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, smul_smul]
    norm_num
  have hdisc : (4 : ℤ) ^ 2 - 4 * 4 ≤ 0 := by norm_num
  have hdeg := (cmEndomorphism_degree_eq (TauCeti.CurveX3SubX.curve ℚ) φ hdisc hφ).1
  refine ⟨hφ, hdeg, fun P ↦ ?_⟩
  simpa using cmEndomorphism_height_scaling (TauCeti.CurveX3SubX.curve ℚ) φ hdisc hφ P

/-- Non-vacuity witness for `canonicalHeight_parallelogram_pairing` and
`boundedHeight_northcott_count_mono` on `y² = x³ - x` over `ℚ`: the four `2`-torsion points
`0, (0, 0), (1, 0), (-1, 0)` have vanishing height and pairing, giving at least `4` points of
canonical height at most `T` for every `T ≥ 0`. -/
theorem curveX3SubX_torsion_height_count_witness {T : ℝ} (hT : 0 ≤ T) :
    WeierstrassCurve.Affine.neronTatePairing (TauCeti.CurveX3SubX.curve ℚ).toAffine
        (TauCeti.CurveX3SubX.pointZero ℚ) (TauCeti.CurveX3SubX.pointOne ℚ) = 0 ∧
      4 ≤ {P : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point | P.canonicalHeight ≤ T}.ncard := by
  have htZ : IsOfFinAddOrder (TauCeti.CurveX3SubX.pointZero ℚ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, by decide, ?_⟩
    have hneg : -TauCeti.CurveX3SubX.pointZero ℚ = TauCeti.CurveX3SubX.pointZero ℚ :=
      (TauCeti.CurveX3SubX.neg_eq_self_iff _).mpr (Or.inr (Or.inl rfl))
    rw [two_nsmul, ← sub_eq_zero]
    simpa [sub_eq_add_neg, hneg] using add_neg_cancel (TauCeti.CurveX3SubX.pointZero ℚ)
  have htO : IsOfFinAddOrder (TauCeti.CurveX3SubX.pointOne ℚ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, by decide, ?_⟩
    have hneg : -TauCeti.CurveX3SubX.pointOne ℚ = TauCeti.CurveX3SubX.pointOne ℚ :=
      (TauCeti.CurveX3SubX.neg_eq_self_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    rw [two_nsmul]
    simpa [hneg] using add_neg_cancel (TauCeti.CurveX3SubX.pointOne ℚ)
  have htN : IsOfFinAddOrder (TauCeti.CurveX3SubX.pointNegOne ℚ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, by decide, ?_⟩
    have hneg : -TauCeti.CurveX3SubX.pointNegOne ℚ = TauCeti.CurveX3SubX.pointNegOne ℚ :=
      (TauCeti.CurveX3SubX.neg_eq_self_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rw [two_nsmul]
    simpa [hneg] using add_neg_cancel (TauCeti.CurveX3SubX.pointNegOne ℚ)
  constructor
  · exact WeierstrassCurve.Affine.neronTatePairing_eq_zero_of_isOfFinAddOrder_left htZ _
  · set S₀ : Set (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point :=
      {P | P.canonicalHeight ≤ 0}
    set F : Set (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point :=
      {0, TauCeti.CurveX3SubX.pointZero ℚ, TauCeti.CurveX3SubX.pointOne ℚ,
        TauCeti.CurveX3SubX.pointNegOne ℚ}
    have hsub : F ⊆ S₀ := by
      rintro P (rfl | rfl | rfl | rfl)
      · simp [S₀]
      · exact (WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htZ).le
      · exact (WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htO).le
      · exact (WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder htN).le
    have hcardF : F.ncard = 4 := by
      have h0Z : (0 : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ≠
          TauCeti.CurveX3SubX.pointZero ℚ :=
        (TauCeti.CurveX3SubX.pointZero_ne_zero (K := ℚ)).symm
      have h0O : (0 : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ≠
          TauCeti.CurveX3SubX.pointOne ℚ :=
        (TauCeti.CurveX3SubX.pointOne_ne_zero (K := ℚ)).symm
      have h0N : (0 : (TauCeti.CurveX3SubX.curve ℚ).toAffine.Point) ≠
          TauCeti.CurveX3SubX.pointNegOne ℚ :=
        (TauCeti.CurveX3SubX.pointNegOne_ne_zero (K := ℚ)).symm
      have hZO := TauCeti.CurveX3SubX.pointZero_ne_pointOne (K := ℚ)
      have hZN := TauCeti.CurveX3SubX.pointZero_ne_pointNegOne (K := ℚ)
      have hON := TauCeti.CurveX3SubX.pointOne_ne_pointNegOne (K := ℚ)
      simp only [F]
      rw [Set.ncard_insert_of_notMem (by simp [h0Z, h0O, h0N]),
        Set.ncard_insert_of_notMem (by simp [hZO, hZN]),
        Set.ncard_insert_of_notMem (by simp [hON]),
        Set.ncard_singleton]
    obtain ⟨hfin₀, _, hmono⟩ := boundedHeight_northcott_count_mono (TauCeti.CurveX3SubX.curve ℚ) hT
    exact le_trans (hcardF ▸ Set.ncard_le_ncard hsub hfin₀) hmono

end ConcreteWitnesses

end AlgebraicGeometry.EllipticDivisorInterop

end
