/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Coordinate Bijection, Cardinality, and Pro-$p$ Structure of Upper-Unitriangular Matrix Groups

For a finite linearly ordered index type `ι` and a ring `R`, every upper-unitriangular matrix in
`TauCeti.upperUnitriangularGroup ι R` is uniquely determined by its entries strictly above the
diagonal. This module records the resulting coordinate bijection, cardinality formula, finite
`p`-group property over `ZMod p`, and pro-`p` structure. All results in this module are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.UpperUnitriangularGroup.upperUnitriangularGroupEquivFun`: bijection between
  `TauCeti.upperUnitriangularGroup ι R` and strictly upper-triangular coordinate functions
  `{ ij : ι × ι // ij.1 < ij.2 } → R`.

## Main results

* `PaperLib.UpperUnitriangularGroup.natCard_upperUnitriangularGroup`: cardinality identity
  `Nat.card (upperUnitriangularGroup ι R) = (Nat.card R) ^ Nat.card { ij : ι × ι // ij.1 < ij.2 }`.
* `PaperLib.UpperUnitriangularGroup.isPGroup_upperUnitriangularGroup_zmod`:
  `TauCeti.upperUnitriangularGroup ι (ZMod p)` is a finite `p`-group for prime `p`.
* `PaperLib.UpperUnitriangularGroup.isProP_upperUnitriangularGroup_zmod`:
  `TauCeti.upperUnitriangularGroup ι (ZMod p)` is a pro-`p` group for any topological space
  structure on it when `Fact p.Prime` holds.

## References

* A. J. Hahn and O. T. O'Meara, *The Classical Groups and K-Theory*, Springer-Verlag, Berlin
  (1989), `doi:10.1007/978-3-662-13152-7`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin (2010),
  `doi:10.1007/978-3-642-01642-4`.

## Tags

upper-unitriangular group, unipotent matrix group, p-group, pro-p group
-/

public section

namespace PaperLib.UpperUnitriangularGroup

open TauCeti

/-- `upperUnitriangularGroup ι R` is equivalent as a type to functions on strictly upper-triangular
coordinate pairs `{ ij : ι × ι // ij.1 < ij.2 } → R`. -/
@[expose] noncomputable def upperUnitriangularGroupEquivFun
    (ι : Type*) [Fintype ι] [LinearOrder ι] (R : Type*) [Ring R] :
    upperUnitriangularGroup ι R ≃ ({ ij : ι × ι // ij.1 < ij.2 } → R) where
  toFun g ij := ((g : GL ι R) : Matrix ι ι R) ij.1.1 ij.1.2
  invFun f :=
    { val := Matrix.IsUpperUnitriangular.toGL (M := Matrix.of fun i j ↦
        if i = j then 1 else if hij : i < j then f ⟨(i, j), hij⟩ else 0)
        ((Matrix.isUpperUnitriangular_def _).2 ⟨fun i j hji ↦ by
            have hne : i ≠ j := hji.ne'
            have hnot : ¬ i < j := not_lt_of_gt hji
            simp [hne, hnot],
          fun i ↦ by simp⟩)
      property := TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _ }
  left_inv g := by
    apply TauCeti.UpperUnitriangularGroup.ext
    intro i j hij
    simp [Matrix.IsUpperUnitriangular.coe_toGL, hij.ne, hij]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [Matrix.IsUpperUnitriangular.coe_toGL, hij.ne, hij]

/-- Evaluation of `upperUnitriangularGroupEquivFun` on a strictly upper-triangular coordinate. -/
@[simp] theorem upperUnitriangularGroupEquivFun_apply
    {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [Ring R]
    (g : upperUnitriangularGroup ι R) (ij : { ij : ι × ι // ij.1 < ij.2 }) :
    upperUnitriangularGroupEquivFun ι R g ij = ((g : GL ι R) : Matrix ι ι R) ij.1.1 ij.1.2 :=
  rfl

/-- Strictly upper-triangular entry of the inverse of `upperUnitriangularGroupEquivFun`. -/
@[simp] theorem upperUnitriangularGroupEquivFun_symm_apply
    {ι : Type*} [Fintype ι] [LinearOrder ι] {R : Type*} [Ring R]
    (f : { ij : ι × ι // ij.1 < ij.2 } → R) {i j : ι} (hij : i < j) :
    (((upperUnitriangularGroupEquivFun ι R).symm f : GL ι R) : Matrix ι ι R) i j =
      f ⟨(i, j), hij⟩ := by
  simp [upperUnitriangularGroupEquivFun, Matrix.IsUpperUnitriangular.coe_toGL, hij.ne, hij]

/-- Cardinality of `upperUnitriangularGroup ι R` over a finite ring `R` equals
`(Nat.card R) ^ Nat.card { ij : ι × ι // ij.1 < ij.2 }`. -/
theorem natCard_upperUnitriangularGroup
    (ι : Type*) [Fintype ι] [LinearOrder ι] (R : Type*) [Ring R] :
    Nat.card (upperUnitriangularGroup ι R) =
      (Nat.card R) ^ Nat.card { ij : ι × ι // ij.1 < ij.2 } := by
  rw [Nat.card_congr (upperUnitriangularGroupEquivFun ι R), Nat.card_fun]

/-- Over `ZMod p` with `Fact p.Prime`, `upperUnitriangularGroup ι (ZMod p)` is a finite `p`-group.
-/
theorem isPGroup_upperUnitriangularGroup_zmod
    (ι : Type*) [Fintype ι] [LinearOrder ι] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (upperUnitriangularGroup ι (ZMod p)) := by
  have : Finite (upperUnitriangularGroup ι (ZMod p)) :=
    Finite.of_equiv _ (upperUnitriangularGroupEquivFun ι (ZMod p)).symm
  refine IsPGroup.iff_card.mpr ⟨Nat.card { ij : ι × ι // ij.1 < ij.2 }, ?_⟩
  rw [natCard_upperUnitriangularGroup, Nat.card_zmod]

/-- `upperUnitriangularGroup ι (ZMod p)` is a pro-`p` group for any topological space structure on
it when `Fact p.Prime` holds. -/
theorem isProP_upperUnitriangularGroup_zmod
    (ι : Type*) [Fintype ι] [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    [TopologicalSpace (upperUnitriangularGroup ι (ZMod p))] :
    IsProP p (upperUnitriangularGroup ι (ZMod p)) :=
  (isPGroup_upperUnitriangularGroup_zmod ι p).isProP

end PaperLib.UpperUnitriangularGroup
